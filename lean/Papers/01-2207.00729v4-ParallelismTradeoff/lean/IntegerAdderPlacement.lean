import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TruncationRows

/-! Locate the padded integer adder of either signed branch and resolve its
input ports to the corresponding contribution ORs in the complete circuit. -/
namespace Threshold.Layout.Adder
open SharedDNF (Word)
open SharedDNF.Embedding (address)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (headSpan)
open FloatAccumulator (width magnitudeWidth)
open ContributionRows (lookup positive branchBase orStart)

def start (neg : Bool) (n s base : Nat) :=
  orStart (branchBase neg n s base) n (width s)+n*(n*(magnitudeWidth n s+1))

private theorem lookup_size (n s w : Nat) (neg : Bool) :
    ((lookup n s w neg).parallel n).size=n*(n*width s)+n*(n*2^width s)+n*(n*w) := by
  rw [(Net.parallel_cost ..).1,lookup,Net.ofDNF_size,SharedDNF.Embedding.circuit_size]
  simp only [Nat.mul_add]

private theorem lookup_port (n s w base : Nat) (neg : Bool) (wire : Fin (n*(n*width s)) → Nat) (x : Fin (n*(n*w))) :
    output ((lookup n s w neg).parallel n) base wire x=orStart base n (width s)+x.val := by
  simp [lookup,Net.ofDNF,Net.parallel,output,Net.size,SharedDNF.Embedding.circuit,SharedDNF.compileRows,
    orStart,Nat.add_assoc]

private theorem signed_row (n s base : Nat) (neg : Bool) (wire : Fin (n*(n*width s)) → Nat)
    (g : Fin ((IntegerAdder.sumNet n (magnitudeWidth n s+1) (magnitudeWidth n s+1)).parallel n).size) :
    let w := magnitudeWidth n s+1
    let A := (IntegerAdder.sumNet n w w).parallel n
    let loc := branchBase neg n s base
    let C := (FloatSumCircuit.signedCircuit n s).parallel n
    ∃ j : Fin C.size, base+j.val=start neg n s base+g.val ∧ row C base wire j=
      row A (start neg n s base) (fun x => orStart loc n (width s)+x.val) g := by
  let w := magnitudeWidth n s+1
  let loc := branchBase neg n s base
  let D := (lookup n s w neg).parallel n
  let A := (IntegerAdder.sumNet n w w).parallel n
  let a := Fin.natAdd D.size g
  let P := (positive n s).parallel n
  let N := (SumSelection.negative n s).parallel n
  let T := (FloatSumCircuit.choose (width s)).parallel n
  let C := (FloatSumCircuit.signedCircuit n s).parallel n
  have pair (t : Fin (P.fork N).size) : row C base wire ((t.castAdd 0).castAdd T.size)=row (P.fork N) base wire t :=
    (Fin.addCases_left ..).trans (Fin.addCases_left ..)
  have begin : loc+D.size=start neg n s base := by rw [lookup_size]; simp [start,loc,orStart,w,Nat.add_assoc]
  have atA : row (D.seq A) loc wire a=row A (start neg n s base) (fun x => orStart loc n (width s)+x.val) g := by
    have port : output D loc wire=fun x => orStart loc n (width s)+x.val := funext (lookup_port n s w loc neg wire)
    exact (Fin.addCases_right ..).trans (by rw [begin,port])
  cases neg with
  | false =>
    let sign : Net w 1 := .wires fun _ => Fin.last (magnitudeWidth n s)
    let endP := (sign.fork (FloatTruncation.circuit w s false)).parallel n
    let t := ((a.castAdd endP.size : Fin P.size).castAdd N.size)
    refine ⟨(t.castAdd 0).castAdd T.size,?_,?_⟩
    · change base+(D.size+g.val)=_; rw [←Nat.add_assoc,←begin]; rfl
    · exact (pair t).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans atA))
  | true =>
    let endN := (FloatTruncation.circuit w s true).parallel n
    let t := Fin.natAdd P.size (a.castAdd endN.size : Fin N.size)
    have org : base+P.size=loc := by rw [(Net.parallel_cost ..).1]; rfl
    refine ⟨(t.castAdd 0).castAdd T.size,?_,?_⟩
    · change base+(P.size+(D.size+g.val))=_
      rw [←Nat.add_assoc,org,←Nat.add_assoc,begin]
    · rw [pair]
      have right : row (P.fork N) base wire t=row N (base+P.size) wire (a.castAdd endN.size) := Fin.addCases_right ..
      rw [right,org]
      exact (Fin.addCases_left ..).trans atA

theorem full_row (stage : SumBank.Stage) (neg : Bool) (hs : s≠0) (φ : Word k → Nat → Word (width s))
    (op : Arithmetic (width s)) (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (g : Fin ((IntegerAdder.sumNet n (magnitudeWidth n s+1) (magnitudeWidth n s+1)).parallel n).size) :
    let w := magnitudeWidth n s+1
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let loc := branchBase neg n s base
    ∃ u : Fin full.size, n*k+1+u.val=start neg n s base+g.val ∧ netRow full u=
      row ((IntegerAdder.sumNet n w w).parallel n) (start neg n s base) (fun x => orStart loc n (width s)+x.val) g := by
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  have placed := signed_row n s base neg (fun x => base-(n*n)*width s+x.val) g
  have eq : SumBank.Bank n s=(FloatSumCircuit.signedCircuit n s).parallel n := by simp [SumBank.Bank,FloatSumCircuit.circuit,hs]
  dsimp only at placed
  rw [←eq] at placed
  obtain ⟨j,num,actual⟩ := placed
  obtain ⟨u,pos,atRow⟩ := SumBank.full_row stage φ op before L after head j
  exact ⟨u,pos.trans num,atRow.trans actual⟩

#print axioms full_row
end Threshold.Layout.Adder
