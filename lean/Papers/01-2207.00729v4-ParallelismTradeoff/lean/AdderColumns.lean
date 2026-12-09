import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IntegerAdderPlacement
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformColumns

namespace Threshold.Layout.Adder
open SharedDNF.Embedding (address block offset)
open FloatAccumulator (width magnitudeWidth)
open ContributionRows (branchBase orStart)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (headSpan)

abbrev radixBits (n : Nat) := n.log2+1
abbrev totals (n : Nat) := n*2^radixBits n+1

/-- Padding, the two inequalities and their equality test, followed by the
gate selecting the totals for the current and previous radix columns. -/
inductive ColumnGate (n w : Nat) where
  | zero (c : Fin n)
  | bound (dir : Direction) (c : Fin n) (t : Fin w) (v : Fin (totals n))
  | equal (c : Fin n) (t : Fin w) (v : Fin (totals n))
  | neighbors (c : Fin n) (t : Fin w) (v prev : Fin (totals n))

def bankWidth (n w : Nat) := n*(w*totals n)

def ColumnGate.index : ColumnGate n w → Nat
  | .zero c => c.val
  | .bound dir c t v => n+(match dir with | .atLeast => 0 | .atMost => bankWidth n w)+(address c (address t v)).val
  | .equal c t v => n+2*bankWidth n w+(address c (address t v)).val
  | .neighbors c t v prev => n+3*bankWidth n w+(address c (address t (address v prev))).val

def countWire (n w dataBase base copy col slot : Nat) :=
  let repeats := 2^radixBits n-1
  let tok := slot/repeats
  let bit := radixBits n*col+(slot%repeats+1).log2
  if bit<w then dataBase+((n*w)*copy+(w*tok+bit)) else base+copy

def columnSpec (dataBase base : Nat) : ColumnGate n w → Row
  | .zero _ => ⟨.atLeast,1,0,Fin.elim0⟩
  | .bound dir c t v => ⟨dir,v.val,n*(2^radixBits n-1),fun j => countWire n w dataBase base c.val t.val j.val⟩
  | .equal c t v =>
    let i := (address c (address t v)).val
    ⟨.atLeast,2,2,fun j => if j.val=0 then base+n+i else base+n+bankWidth n w+i⟩
  | .neighbors c t v prev =>
    let bank := base+n+2*bankWidth n w
    ⟨.atLeast,2,2,fun j => bank+((w*totals n)*c.val+
      (if j.val=0 then totals n*t.val+v.val else totals n*(t.val-1)+prev.val))⟩

private def zeroBank (n w : Nat) : Net (n*w) 1 := .bank fun _ => Gate.orGate []
def front (n w : Nat) := ((Net.wires id).fork (zeroBank n w)).parallel n
theorem front_size (n w : Nat) : (front n w).size=n := by simp [front,zeroBank,Net.parallel,Net.size]

private def pad (n w : Nat) (u : Fin (n*(w*radixBits n))) : Fin (n*w+1) :=
  if h : (offset u).val<w then Fin.castAdd 1 (address (block u) ⟨_,h⟩) else Fin.natAdd (n*w) 0
def padding (n w : Nat) := (Net.wires (pad n w)).parallel n
private def dataWire (dataBase : Nat) (x : Fin (n*(n*w))) := dataBase+x.val

private theorem padded_source (n w dataBase base : Nat) (c : Fin n) (t : Fin w) (j : Fin (n*(2^radixBits n-1))) :
    let a := front n w
    let wire := output (padding n w) (base+a.size) (output a base (dataWire dataBase))
    wire (address c (IntegerAdder.columnSource t j))=countWire n w dataBase base c.val t.val j.val := by
  let tok := block j
  let b := IntegerAdder.repeatedBit (offset j)
  let bit := address t b
  let wire := output (front n w) base (dataWire dataBase)
  change wire (address (block (address c _)) (pad n w (offset (address c _))))=_
  simp only [SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
  change wire (address c (pad n w (address tok bit)))=_
  unfold pad
  simp only [SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
  by_cases h : bit.val<w
  · rw [dite_eq_left h]
    change output (((Net.wires id).fork (zeroBank n w)).parallel n) base _ (address c (Fin.castAdd 1 _))=_
    rw [parallel_fork_left]
    simp only [Net.parallel,output,Function.comp_apply,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,id_eq]
    change dataBase+((n*w)*c.val+(w*tok.val+bit.val))=_
    unfold countWire
    exact (ite_eq_left h).symm
  · rw [dite_eq_right h]
    change output (((Net.wires id).fork (zeroBank n w)).parallel n) base _ (address c (Fin.natAdd _ 0))=_
    rw [parallel_fork_right]
    change base+0+(address c (0 : Fin 1)).val=_
    change base+0+(address c (0 : Fin 1)).val=(if bit.val<w then _ else base+c.val)
    rw [ite_eq_right h]; simp [address]

private def threshold (n w : Nat) (dir : Direction) (u : Fin (w*totals n)) : Gate (n*(w*radixBits n)) :=
  ⟨dir,(offset u).val,IntegerAdder.columnWires n (radixBits n) (block u)⟩

private def both (n w : Nat) :=
  ((Net.bank (threshold n w .atLeast)).fork (.bank (threshold n w .atMost))).parallel n

private def equality (n w : Nat) :=
  (Net.bank fun u : Fin (w*totals n) => Gate.andGate [Fin.castAdd (w*totals n) u,Fin.natAdd (w*totals n) u]).parallel n

private theorem count_rows (n w dataBase base : Nat) (c : Fin n) (t : Fin w) (v : Fin (totals n)) :
    let a := front n w
    let wire := output (padding n w) (base+a.size) (output a base (dataWire dataBase))
    let C := (IntegerAdder.counts n w (radixBits n) (totals n)).parallel n
    ∀ g ∈ [ColumnGate.bound .atLeast c t v,.bound .atMost c t v,.equal c t v],
      ∃ j : Fin C.size, n+j.val=g.index ∧ row C (base+n) wire j=columnSpec dataBase base g := by
  intro a wire C
  let lo := (Net.bank (threshold n w .atLeast)).parallel n
  let hi := (Net.bank (threshold n w .atMost)).parallel n
  let pair := both n w
  let eq := equality n w
  let bit := address t v
  let g := address c bit
  have N : pair.size=2*bankWidth n w := by simp [pair,both,Net.parallel,Net.size,bankWidth,Nat.two_mul]
  have rows (dir : Direction) (base' : Nat) :
      row ((Net.bank (threshold n w dir)).parallel n) base' wire g=columnSpec dataBase base (.bound dir c t v) := by
    rw [parallel_bank_row]
    simp only [bit,threshold,SharedDNF.Embedding.offset_address,SharedDNF.Embedding.block_address,IntegerAdder.columnWires_indexed,ofFn_row]
    refine Row.eq_of_fields rfl rfl rfl ?_
    intro u z e
    change wire (address c (IntegerAdder.columnSource t u))=countWire n w dataBase base c.val t.val z.val
    exact (padded_source n w dataBase base c t u).trans (congrArg (countWire n w dataBase base c.val t.val) e)
  intro kind mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · let j := (((g.castAdd hi.size).castAdd 0).castAdd eq.size)
    refine ⟨j,by simp [j,ColumnGate.index,g,bit],?_⟩
    exact (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (rows .atLeast _)))
  · let j := (((Fin.natAdd lo.size g).castAdd 0).castAdd eq.size)
    refine ⟨j,by change n+(lo.size+g.val)=_; simp [lo,Net.parallel,Net.size,ColumnGate.index,bankWidth,g,bit,Nat.add_assoc],?_⟩
    exact (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans ((Fin.addCases_right ..).trans (rows .atMost _)))
  · refine ⟨Fin.natAdd pair.size g,by change n+(pair.size+g.val)=_; rw [N,←Nat.add_assoc]; rfl,?_⟩
    have atGate : row C (base+n) wire (Fin.natAdd pair.size g)=row eq (base+n+pair.size) (output pair (base+n) wire) g := Fin.addCases_right ..
    rw [atGate]
    dsimp only [eq,equality,g]
    rw [parallel_bank_row]
    refine Row.eq_of_fields rfl rfl rfl ?_
    intro u z e
    have lt : u.val<2 := u.isLt
    rcases (show u.val=0 ∨ u.val=1 by omega) with h|h <;>
      simp only [Row.ofGate,Gate.andGate,List.get_eq_getElem,←e,h,List.getElem_cons_zero,List.getElem_cons_succ,Function.comp_apply,
        pair,both,Net.parallel,output,Net.size,columnSpec,bankWidth,bit,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,Fin.addCases_left,Fin.addCases_right,ite_true,Nat.one_ne_zero,ite_false]

theorem local_row (n w dataBase base : Nat) (gate : ColumnGate n w) :
    let C := (IntegerAdder.sumNet n w w).parallel n
    ∃ j : Fin C.size, j.val=gate.index ∧ row C base (dataWire dataBase) j=columnSpec dataBase base gate := by
  let k := radixBits n
  let M := totals n
  let pre := front n w
  let padNet := padding n w
  let counts := (IntegerAdder.counts n w k M).parallel n
  let pairs := (IntegerAdder.pairs w M).parallel n
  let carry := (IntegerAdder.carryFlags w M (2^k)).seq ((IteratedAddition.carryCircuit w).seq (IntegerAdder.bothPolarities w))
  let digits := (IntegerAdder.digitBank w k M 0).fork (IntegerAdder.digitBank w k M 1)
  let last := ((carry.fork digits).seq (IntegerAdder.selectDigits w k)).parallel n
  let trim := (Net.wires fun b : Fin w => (⟨b.val,Nat.lt_of_lt_of_le b.isLt (Nat.le_mul_of_pos_right w (Nat.zero_lt_succ _))⟩ : Fin (w*k))).parallel n
  let adder := counts.seq (pairs.seq last)
  let C := pre.seq (padNet.seq (adder.seq trim))
  let wr := output padNet (base+pre.size) (output pre base (dataWire dataBase))
  have sz : pre.size=n := front_size n w
  have core (t : Fin adder.size) :
      let g := Fin.natAdd pre.size (Fin.natAdd padNet.size (t.castAdd trim.size))
      row C base (dataWire dataBase) g=row adder (base+n) wr t := by
    dsimp only
    have eq : row C base (dataWire dataBase) (Fin.natAdd pre.size (Fin.natAdd padNet.size (t.castAdd trim.size)))=
        row adder (base+pre.size+padNet.size) wr t := (Fin.addCases_right ..).trans ((Fin.addCases_right ..).trans (Fin.addCases_left ..))
    rw [eq,sz]; rfl
  have place (kind : ColumnGate n w) (t : Fin adder.size) (num : n+t.val=kind.index) (ok : row adder (base+n) wr t=columnSpec dataBase base kind) :
      ∃ j : Fin C.size, j.val=kind.index ∧ row C base (dataWire dataBase) j=columnSpec dataBase base kind := by
    refine ⟨_,?_,(core t).trans ok⟩
    change pre.size+(0+t.val)=_
    rw [sz,Nat.zero_add,num]
  have count (c : Fin n) (t : Fin w) (v : Fin M) (kind) (mem : kind ∈ [ColumnGate.bound .atLeast c t v,.bound .atMost c t v,.equal c t v]) :
      ∃ j : Fin C.size, j.val=kind.index ∧ row C base (dataWire dataBase) j=columnSpec dataBase base kind := by
    obtain ⟨x,num,ok⟩ := count_rows n w dataBase base c t v kind mem
    exact place kind (x.castAdd (pairs.seq last).size) num ((Fin.addCases_left ..).trans ok)
  change ∃ j : Fin C.size, _ ∧ row C base (dataWire dataBase) j=_
  cases gate with
  | zero c =>
    let i := address c (0 : Fin 1)
    let g := (Fin.natAdd 0 i).castAdd 0
    let j := g.castAdd (padNet.seq (adder.seq trim)).size
    refine ⟨j,by simp [j,g,i,address,ColumnGate.index],?_⟩
    have eq : row C base (dataWire dataBase) j=row ((zeroBank n w).parallel n) base (dataWire dataBase) i :=
      (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_right ..))
    rw [eq]; simp only [i,zeroBank,parallel_bank_row]
    exact Row.eq_of_fields rfl rfl rfl (fun j => j.elim0)
  | bound dir c t v => cases dir <;> exact count c t v _ (by simp)
  | equal c t v => exact count c t v _ (by simp)
  | neighbors c t v prev =>
    let inner := address t (address v prev)
    let j := address c inner
    let x := Fin.natAdd counts.size (j.castAdd last.size)
    have countSize : counts.size=3*bankWidth n w := by
      simp only [counts,IntegerAdder.counts,Net.parallel,Net.size,bankWidth,M,Nat.add_zero]
      omega
    apply place _ x
    · change n+(counts.size+j.val)=_; rw [countSize,←Nat.add_assoc]; rfl
    · have rowEq : row adder (base+n) wr x = row pairs (base+n+counts.size) (output counts (base+n) wr) j :=
        (Fin.addCases_right ..).trans (Fin.addCases_left ..)
      rw [rowEq]
      simp only [pairs,IntegerAdder.pairs,j,parallel_bank_row,inner,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro u z eq
      have bound : u.val<2 := u.isLt
      rcases (show u.val=0 ∨ u.val=1 by omega) with h|h <;>
        simp only [Row.ofGate,Gate.andGate,List.get_eq_getElem,←eq,h,List.getElem_cons_zero,List.getElem_cons_succ,Function.comp_apply,
          counts,IntegerAdder.counts,Net.parallel,output,Net.size,columnSpec,ite_true,ite_false,Nat.one_ne_zero,Nat.add_zero,
          bankWidth,Nat.two_mul,M,address] <;> rfl

theorem full_column (stage : SumBank.Stage) (neg : Bool) (hs : s≠0) (φ : Word k → Nat → Word (width s))
    (op : Arithmetic (width s)) (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (gate : ColumnGate n (magnitudeWidth n s+1)) :
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let dataBase := orStart (branchBase neg n s base) n (width s)
    ∃ u : Fin full.size, n*k+1+u.val=start neg n s base+gate.index ∧
      netRow full u=columnSpec dataBase (start neg n s base) gate := by
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let dataBase := orStart (branchBase neg n s base) n (width s)
  obtain ⟨j,num,ok⟩ := local_row n (magnitudeWidth n s+1) dataBase (start neg n s base) gate
  obtain ⟨u,loc,actual⟩ := full_row stage neg hs φ op before L after head j
  exact ⟨u,loc.trans (congrArg (start neg n s base+·) num),actual.trans ok⟩

#print axioms full_column
end Threshold.Layout.Adder
