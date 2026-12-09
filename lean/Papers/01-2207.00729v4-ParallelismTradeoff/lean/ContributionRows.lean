import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumBankRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformLookup

/-! Locate the output gates of every signed-contribution lookup in either
floating-point sum inside the full transformer. -/
namespace Threshold.Layout.ContributionRows
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset)
open FloatAccumulator (width magnitudeWidth contributionBit)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (headSpan)

def lookup (n s w : Nat) (negate : Bool) :=
  Net.ofDNF (SharedDNF.Embedding.circuit n (fun x _ (j : Fin w) => contributionBit (s := s) negate x j.val))

def positive (n s : Nat) :=
  let m := magnitudeWidth n s
  let sign : Net (m+1) 1 := .wires fun _ => Fin.last m
  (FloatAccumulator.sumCircuit n s (m+1) false).seq (sign.fork (FloatTruncation.circuit (m+1) s false))

def branchBase (negate : Bool) (n s base : Nat) :=
  if negate then base+n*(positive n s).size else base

def firstTerm (base n p copy token : Nat) :=
  base+n*(n*p) + ((n*2^p)*copy+2^p*token)

def gateAddr (base n p w copy token col : Nat) :=
  base+n*(n*p)+n*(n*2^p)+(n*w)*copy+(w*token+col)

def spec (negate : Bool) (s col origin : Nat) :=
  Row.selected (2^width s) (fun t => contributionBit negate (SharedDNF.wordAt (width s) t) col) (origin+·)

private theorem seq_last (a : Net k l) (b : Net l m) (j : Fin b.size) :
    row (a.seq b) base wire (Fin.natAdd a.size j)=row b (base+a.size) (output a base wire) j :=
  Fin.addCases_right ..

private theorem lookup_row (n s w : Nat) (negate : Bool) (copy tok : Fin n) (col : Fin w)
    (base : Nat) (wire : Fin (n*(n*width s)) → Nat) :
    ∃ g : Fin ((lookup n s w negate).parallel n).size,
      base+g.val=gateAddr base n (width s) w copy tok col ∧
      row ((lookup n s w negate).parallel n) base wire g=spec negate s col (firstTerm base n (width s) copy tok) := by
  let p := width s
  let outBit := address copy (address tok col)
  let j := Fin.natAdd ((0+n*(n*p))+0) (Fin.natAdd (n*(n*2^p)) outBit)
  refine ⟨j,?_,?_⟩
  · simp only [p,gateAddr,j,Fin.val_natAdd,outBit,address,Nat.zero_add,Nat.add_zero,Nat.add_assoc] <;> rfl
  · let keep := fun t => contributionBit negate (SharedDNF.wordAt p t) col.val
    let src := fun i : Fin (2^p) => address copy (address tok i)
    let origin := firstTerm base n p copy tok
    have selected := selected_ofGate keep src (origin+·)
      (fun t => base+n*(n*p)+t.val) (by intro t; simp [src,origin,firstTerm,address,Nat.add_assoc])
    let C := SharedDNF.Embedding.circuit n (fun x _ (i : Fin w) => contributionBit (s := s) negate x i.val)
    let front := ((Net.wires id).fork (Net.bank fun i => Gate.notGate (C.negInput i))).parallel n
    let terms := (Net.bank fun t => Gate.andGate ((C.termInputs t).map Net.literalPort)).parallel n
    let outs := (Net.bank fun i => Gate.orGate (C.outputInputs i)).parallel n
    change row (front.seq (terms.seq outs)) base wire (Fin.natAdd front.size (Fin.natAdd terms.size outBit)) = _
    rw [seq_last,seq_last]
    symm
    apply selected.trans
    simp only [outs,terms,front,C,Net.parallel,row,output,
      Net.size,Net.inBlock,SharedDNF.Embedding.circuit,SharedDNF.compileRows,Gate.orGate,
      outBit,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,
      List.map_map,Nat.add_zero,Nat.zero_add]
    rfl

private theorem seq_first (a : Net k l) (b : Net l m) (j : Fin a.size) :
    row (a.seq b) base wire (j.castAdd b.size)=row a base wire j := Fin.addCases_left ..

set_option maxHeartbeats 1200000 in
theorem signed_lookup_row (n s : Nat) (negate : Bool)
    (g : Fin ((lookup n s (magnitudeWidth n s+1) negate).parallel n).size)
    (base : Nat) (wire : Fin (n*(n*width s)) → Nat) :
    let w := magnitudeWidth n s+1
    let loc := branchBase negate n s base
    ∃ j : Fin ((FloatSumCircuit.signedCircuit n s).parallel n).size,
      base+j.val=loc+g.val ∧ row ((FloatSumCircuit.signedCircuit n s).parallel n) base wire j=
        row ((lookup n s w negate).parallel n) loc wire g := by
  let p := width s
  let w := magnitudeWidth n s+1
  let pos := positive n s
  let neg := (FloatAccumulator.sumCircuit n s w true).seq (FloatTruncation.circuit w s true)
  let pair := (pos.parallel n).fork (neg.parallel n)
  let endNet := (FloatSumCircuit.choose p).parallel n
  let sign : Net w 1 := .wires fun _ => Fin.last (magnitudeWidth n s)
  let posEnd := (sign.fork (FloatTruncation.circuit w s false)).parallel n
  let adder := (IntegerAdder.sumNet n w w).parallel n
  have inPair (t : Fin pair.size) :
      row ((FloatSumCircuit.signedCircuit n s).parallel n) base wire ((t.castAdd 0).castAdd endNet.size)
        = row pair base wire t :=
    (Fin.addCases_left ..).trans (Fin.addCases_left ..)
  have posSize := (Net.parallel_cost n pos).1
  cases negate with
  | false =>
    let k := g.castAdd ((IntegerAdder.sumNet n w w).parallel n).size
    let i := k.castAdd posEnd.size
    let t : Fin pair.size := (i : Fin (pos.parallel n).size).castAdd (neg.parallel n).size
    refine ⟨(t.castAdd 0).castAdd endNet.size,rfl,?_⟩
    rw [inPair]
    have left : row pair base wire t=row (pos.parallel n) base wire i := Fin.addCases_left ..
    rw [left]
    exact (seq_first ((FloatAccumulator.sumCircuit n s w false).parallel n) posEnd k).trans
      (seq_first (lookup n s w false |>.parallel n) adder g)
  | true =>
    let k := g.castAdd ((IntegerAdder.sumNet n w w).parallel n).size
    let i := k.castAdd ((FloatTruncation.circuit w s true).parallel n).size
    let t : Fin pair.size := Fin.natAdd (pos.parallel n).size i
    refine ⟨(t.castAdd 0).castAdd endNet.size,?_,?_⟩
    · change base+((pos.parallel n).size+g.val)=_
      rw [←Nat.add_assoc,posSize]; rfl
    · rw [inPair]
      have right : row pair base wire t=row (neg.parallel n) (base+(pos.parallel n).size) wire i := Fin.addCases_right ..
      rw [right]
      have loc : branchBase true n s base = base+(pos.parallel n).size := by rw [posSize]; rfl
      rw [loc]
      exact (seq_first ((FloatAccumulator.sumCircuit n s w true).parallel n)
        ((FloatTruncation.circuit w s true).parallel n) k).trans
          (seq_first (lookup n s w true |>.parallel n) adder g)

theorem full_lookup_row (stage : SumBank.Stage) (negate : Bool) (posPrec : s≠0)
    (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (g : Fin ((lookup n s (magnitudeWidth n s+1) negate).parallel n).size) :
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let loc := branchBase negate n s base
    ∃ u : Fin full.size, n*k+1+u.val=loc+g.val ∧ netRow full u=
      row ((lookup n s (magnitudeWidth n s+1) negate).parallel n) loc (fun x => base-(n*n)*width s+x.val) g := by
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let wr := fun (x : Fin (n*(n*width s))) => base-(n*n)*width s+x.val
  have localRow := signed_lookup_row n s negate g base wr
  have bank : SumBank.Bank n s=(FloatSumCircuit.signedCircuit n s).parallel n := by simp [SumBank.Bank,FloatSumCircuit.circuit,posPrec]
  rw [←bank] at localRow
  obtain ⟨j,num,gate⟩ := localRow
  obtain ⟨u,loc,atRow⟩ := SumBank.full_row stage φ op before L after head j
  exact ⟨u,loc.trans num,atRow.trans gate⟩

theorem full_row (stage : SumBank.Stage) (negate : Bool) (posPrec : s≠0)
    (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (copy tok : Fin n) (col : Fin (magnitudeWidth n s+1)) :
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let loc := branchBase negate n s base
    ∃ u : Fin full.size, n*k+1+u.val=gateAddr loc n (width s) (magnitudeWidth n s+1) copy tok col ∧
      netRow full u=spec negate s col (firstTerm loc n (width s) copy tok) := by
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  obtain ⟨g,addr,gate⟩ := lookup_row n s (magnitudeWidth n s+1) negate copy tok col (branchBase negate n s base)
    (fun x => base-(n*n)*width s+x.val)
  obtain ⟨u,num,actual⟩ := full_lookup_row stage negate posPrec φ op before L after head g
  exact ⟨u,num.trans addr,actual.trans gate⟩

#print axioms full_row
end Threshold.Layout.ContributionRows
