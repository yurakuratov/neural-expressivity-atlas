import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderProjectionScan

namespace Threshold.Layout.Adder
open SharedDNF.Embedding (address block offset)
open SharedDNF (Word)
open FloatAccumulator (width magnitudeWidth)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (headSpan)

def carryNet (n w : Nat) :=
  (IntegerAdder.carryFlags w (totals n) (2^radixBits n)).seq ((IteratedAddition.carryCircuit w).seq (IntegerAdder.bothPolarities w))
def digitNets (n w : Nat) := (IntegerAdder.digitBank w (radixBits n) (totals n) 0).fork (IntegerAdder.digitBank w (radixBits n) (totals n) 1)
def tailNet (n w : Nat) := (((carryNet n w).fork (digitNets n w)).seq (IntegerAdder.selectDigits w (radixBits n))).parallel n

def pairsOffset (n w : Nat) := n+3*bankWidth n w
def tailOffset (n w : Nat) := pairsOffset n w+n*(w*(totals n*totals n))

/-- All gates after the neighboring totals have consecutive addresses.
The input wire at port x is exactly the x-th gate of the pair bank. -/
theorem tail_row (n w base : Nat) (wire : Fin (n*(n*w)) → Nat) (j : Fin (tailNet n w).size) :
    let C := (IntegerAdder.sumNet n w w).parallel n
    ∃ u : Fin C.size, u.val=tailOffset n w+j.val ∧
      row C base wire u=row (tailNet n w) (base+tailOffset n w) (fun x => base+pairsOffset n w+x.val) j := by
  let a := front n w
  let b := padding n w
  let c := (IntegerAdder.counts n w (radixBits n) (totals n)).parallel n
  let g := (IntegerAdder.pairs w (totals n)).parallel n
  let t := tailNet n w
  let trim := (Net.wires fun bit : Fin w => (⟨bit.val,Nat.lt_of_lt_of_le bit.isLt (Nat.le_mul_of_pos_right w (Nat.zero_lt_succ _))⟩ : Fin (w*radixBits n))).parallel n
  let C := a.seq (b.seq ((c.seq (g.seq t)).seq trim))
  let x := Fin.natAdd c.size (Fin.natAdd g.size j)
  let u := Fin.natAdd a.size (Fin.natAdd b.size (x.castAdd trim.size))
  have sa : a.size=n := front_size n w
  have sc : c.size=3*bankWidth n w := by
    simp only [c,IntegerAdder.counts,Net.parallel,Net.size,bankWidth,Nat.add_zero]; omega
  have sg : g.size=n*(w*(totals n*totals n)) := rfl
  have bp : base+a.size+b.size+c.size=base+pairsOffset n w := by
    change base+a.size+0+c.size=_; simp [sa,sc,pairsOffset,Nat.add_assoc]
  have bt : base+a.size+b.size+c.size+g.size=base+tailOffset n w := by rw [bp,sg,Nat.add_assoc]; rfl
  refine ⟨u,?_,?_⟩
  · change a.size+(0+(c.size+(g.size+j.val)))=_; simp [sa,sc,sg,tailOffset,pairsOffset,Nat.add_assoc]
  · let w0 := output c (base+a.size+b.size) (output b (base+a.size) (output a base wire))
    have atGate : row C base wire u=row t (base+a.size+b.size+c.size+g.size)
        (output g (base+a.size+b.size+c.size) w0) j :=
      (Fin.addCases_right ..).trans ((Fin.addCases_right ..).trans ((Fin.addCases_left ..).trans
        ((Fin.addCases_right ..).trans (Fin.addCases_right ..))))
    change row C base wire u=_
    rw [atGate,bp,sg,Nat.add_assoc]; rfl

namespace Projection

inductive Gate (n w : Nat) where
  | flag (inc : Bool) (c : Fin n) (t : Fin w)
  | digit (inc : Bool) (c : Fin n) (t : Fin w) (b : Fin (radixBits n))

def Gate.kind : Gate n w → Kind | .flag .. => .flag | .digit .. => .digit
def Gate.col : Gate n w → Nat | .flag _ _ t | .digit _ _ t _ => t.val
def Gate.bit : Gate n w → Nat | .flag .. => 0 | .digit _ _ _ b => b.val
def Gate.bias : Gate n w → Nat | .flag a .. | .digit a .. => a.toNat
def Gate.copy : Gate n w → Nat | .flag _ c _ | .digit _ c _ _ => c.val
def Gate.origin (g : Gate n w) (base : Nat) :=
  base+pairsOffset n w+(w*(totals n*totals n))*g.copy+(totals n*totals n)*g.col

def carrySpan (n w : Nat) := n*w+ n*w + n*(w*w) + n*w + n*w

def Gate.index : Gate n w → Nat
  | .flag inc c t => (if inc then n*w else 0)+(address c t).val
  | .digit inc c t b => carrySpan n w+(if inc then n*(w*radixBits n) else 0)+(address c (address t b)).val

theorem tail_projection (n w base : Nat) (g : Gate n w) :
    ∃ j : Fin (tailNet n w).size, j.val=g.index ∧
      row (tailNet n w) (base+tailOffset n w) (fun x => base+pairsOffset n w+x.val) j =
        spec g.kind (totals n) (2^radixBits n) g.col g.bit g.bias (g.origin base) := by
  let t := base+tailOffset n w
  let pairs := base+pairsOffset n w
  let wire := fun x : Fin (n*(w*(totals n*totals n))) => pairs+x.val
  let C := (carryNet n w).parallel n
  let D := (digitNets n w).parallel n
  let sel := (IntegerAdder.selectDigits w (radixBits n)).parallel n
  let F := (IntegerAdder.carryFlags w (totals n) (2^radixBits n)).parallel n
  let P := ((IteratedAddition.carryCircuit w).seq (IntegerAdder.bothPolarities w)).parallel n
  let G (i : Nat) := (IntegerAdder.flagBank w (totals n) (2^radixBits n) i).parallel n
  let V (i : Nat) := (IntegerAdder.digitBank w (radixBits n) (totals n) i).parallel n
  have sizeC : C.size=carrySpan n w := by
    simp only [C,carryNet,IntegerAdder.carryFlags,IntegerAdder.flagBank,IntegerAdder.project,IteratedAddition.carryCircuit,
      IntegerAdder.bothPolarities,Net.parallel,Net.size,carrySpan]; omega
  have carry (j : Fin F.size) :
      let i := (((j.castAdd P.size).castAdd D.size).castAdd 0).castAdd sel.size
      row (tailNet n w) t wire i=row F t wire j :=
    (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_left ..)))
  have digits (j : Fin D.size) :
      let i := ((Fin.natAdd C.size j).castAdd 0).castAdd sel.size
      row (tailNet n w) t wire i=row D (t+C.size) wire j :=
    (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_right ..))
  cases g with
  | flag inc c col =>
    let u := address c col
    have atG (i s : Nat) : row (G i) s wire u=
        spec .flag (totals n) (2^radixBits n) col 0 i (pairs+(w*(totals n*totals n))*c.val+(totals n*totals n)*col.val) :=
      project_row .flag n (totals n) _ i pairs id (fun _ => 0) c col s
    cases inc with
    | false =>
      let j := (u.castAdd (G 1).size).castAdd 0
      refine ⟨_,by change u.val=0+u.val; omega,(carry j).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (atG 0 _)))⟩
    | true =>
      let j := (Fin.natAdd (G 0).size u).castAdd 0
      refine ⟨_,rfl,(carry j).trans ((Fin.addCases_left ..).trans ((Fin.addCases_right ..).trans (atG 1 _)))⟩
  | digit inc c col b =>
    let u := address c (address col b)
    have atV (i s : Nat) : row (V i) s wire u=
        spec .digit (totals n) (2^radixBits n) col b i (pairs+(w*(totals n*totals n))*c.val+(totals n*totals n)*col.val) := by
      simpa only [SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address] using!
        project_row .digit n (totals n) (2^radixBits n) i pairs block (fun x : Fin (w*radixBits n) => (offset x).val) c (address col b) s
    cases inc with
    | false =>
      let j := (u.castAdd (V 1).size).castAdd 0
      refine ⟨_,?_,(digits j).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (atV 0 _)))⟩
      change C.size+u.val=carrySpan n w+0+u.val; simp [sizeC]
    | true =>
      let j := (Fin.natAdd (V 0).size u).castAdd 0
      refine ⟨_,?_,(digits j).trans ((Fin.addCases_left ..).trans ((Fin.addCases_right ..).trans (atV 1 _)))⟩
      change C.size+(n*(w*radixBits n)+u.val)=carrySpan n w+n*(w*radixBits n)+u.val
      rw [sizeC,Nat.add_assoc]

theorem full_projection (stage : SumBank.Stage) (neg : Bool) (hs : s≠0) (φ : Word k → Nat → Word (width s))
    (op : Arithmetic (width s)) (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (g : Gate n (magnitudeWidth n s+1)) :
    let w := magnitudeWidth n s+1
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let body := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let base := start neg n s body
    ∃ u : Fin full.size, n*k+1+u.val=base+tailOffset n w+g.index ∧
      netRow full u=spec g.kind (totals n) (2^radixBits n) g.col g.bit g.bias (g.origin base) := by
  intro w full prior body base
  obtain ⟨j,ij,proj⟩ := tail_projection n w base g
  obtain ⟨v,iv,tail⟩ := tail_row n w base (fun x => ContributionRows.orStart (ContributionRows.branchBase neg n s body) n (width s)+x.val) j
  obtain ⟨u,iu,actual⟩ := full_row stage neg hs φ op before L after head v
  refine ⟨u,?_,actual.trans (tail.trans proj)⟩
  change n*k+1+u.val=base+v.val at iu
  rw [iu,iv,ij,Nat.add_assoc]

#print axioms full_projection
end Projection
end Threshold.Layout.Adder
