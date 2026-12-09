import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionAddress
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumOutputReader

/-! The NOT and AND gates preceding the contribution ORs. Both signs read
the same matrix, but each sign has its own bank of negations. -/
namespace Threshold.Layout.ContributionRows
open FloatAccumulator (width magnitudeWidth contributionBit)
open SharedDNF.Embedding (address block offset)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (headSpan)

inductive LiteralGate (n p : Nat) where
  | negation (copy : Fin n) (input : Fin (n*p))
  | term (copy : Fin n) (input : Fin (n*2^p))

namespace LiteralGate
def index : LiteralGate n p → Nat
  | .negation c i => (address c i).val
  | .term c t => n*(n*p)+(address c t).val

def spec (base origin : Nat) : LiteralGate n p → Row
  | .negation c i => ⟨.atMost,0,1,fun _ => base-(n*n)*p+(address c i).val⟩
  | .term c t => ⟨.atLeast,p,p,fun b =>
    let i := address c (address (block t) b)
    (if SharedDNF.wordAt p (offset t).val b then base-(n*n)*p else origin)+i.val⟩
end LiteralGate

private theorem literal_lookup_row (n s w base origin : Nat) (negate : Bool) (gate : LiteralGate n (width s)) :
    let C := (lookup n s w negate).parallel n
    ∃ g : Fin C.size, g.val=gate.index ∧
      row C origin (fun i => base-(n*n)*width s+i.val) g=gate.spec base origin := by
  let p := width s
  let φ := fun (x : Word p) (_ : Nat) (i : Fin w) => contributionBit (s := s) negate x i.val
  let C := SharedDNF.Embedding.circuit n φ
  let front := ((Net.wires id).fork (Net.bank fun i => Gate.notGate (C.negInput i))).parallel n
  let terms := (Net.bank fun t => Gate.andGate ((C.termInputs t).map Net.literalPort)).parallel n
  let outs := (Net.bank fun i => Gate.orGate (C.outputInputs i)).parallel n
  let wire := fun (i : Fin (n*(n*p))) => base-(n*n)*p+i.val
  change ∃ g : Fin (front.seq (terms.seq outs)).size, _ ∧ row _ origin wire g=_
  cases gate with
  | negation c i =>
    let a := address c i
    let j := ((Fin.natAdd 0 a).castAdd 0).castAdd (terms.seq outs).size
    refine ⟨j,by simp [j,LiteralGate.index,a],?_⟩
    have atFront : row (front.seq (terms.seq outs)) origin wire j = row front origin wire ((Fin.natAdd 0 a).castAdd 0) := Fin.addCases_left ..
    rw [atFront]
    simp only [front,Net.parallel,row,Net.size,Fin.addCases_left,Fin.addCases_right,
      a,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
    refine Row.eq_of_fields rfl rfl rfl ?_
    intro u v _
    have z : u.val=0 := by have := u.isLt; change u.val<1 at this; omega
    simp [LiteralGate.spec,Row.ofGate,Net.inBlock,Gate.notGate,C,SharedDNF.Embedding.circuit,wire,p]
  | term c t =>
    let a := address c t
    let j := Fin.natAdd front.size (a.castAdd outs.size)
    refine ⟨j,by simp [j,LiteralGate.index,a,front,Net.size,Net.parallel,p,C,SharedDNF.Embedding.circuit],?_⟩
    have atTerm : row (front.seq (terms.seq outs)) origin wire j =
        row terms (origin+front.size) (output front origin wire) a :=
      (Fin.addCases_right ..).trans (Fin.addCases_left ..)
    rw [atTerm]
    simp only [terms,Net.parallel,row,a,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
    refine Row.eq_of_fields rfl
      (by simp [Gate.andGate,Row.ofGate,Net.inBlock,C,SharedDNF.Embedding.circuit,SharedDNF.compileRows,LiteralGate.spec,p,width,Nat.add_assoc])
      (by simp [Gate.andGate,Row.ofGate,Net.inBlock,C,SharedDNF.Embedding.circuit,SharedDNF.compileRows,LiteralGate.spec,p,width,Nat.add_assoc]) ?_
    intro u b same
    change Fin p at b
    simp only [Row.ofGate,Net.inBlock,Gate.andGate,C,SharedDNF.Embedding.circuit,SharedDNF.compileRows,
      List.get_eq_getElem,List.getElem_map,List.getElem_ofFn] 
    have bound : u.val<p := same ▸ b.isLt
    let bit : Fin p := ⟨u.val,bound⟩
    have eq : bit=b := Fin.ext same
    cases h : SharedDNF.wordAt (width s) (offset t).val b <;>
      simp [front,Net.parallel,output,Net.size,LiteralGate.spec,SharedDNF.literalFor,
        SharedDNF.Embedding.positionLiteral,Net.literalPort,show (⟨u.val,bound⟩ : Fin p)=b from eq,
        h,wire,C,SharedDNF.Embedding.circuit,p,-Fin.natAdd_eq_addNat]

/-- The abstract literal address and sources agree with gates of the full
stack, for either sign and either floating-point sum. -/
theorem full_literal_row (stage : SumBank.Stage) (negate : Bool) (posPrec : s≠0)
    (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (gate : LiteralGate n (width s)) :
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let loc := branchBase negate n s base
    ∃ u : Fin full.size, n*k+1+u.val=loc+gate.index ∧ netRow full u=gate.spec base loc := by
  obtain ⟨g,idx,literal⟩ := literal_lookup_row n s (magnitudeWidth n s+1) _ _ negate gate
  obtain ⟨u,addr,actual⟩ := full_lookup_row stage negate posPrec φ op before L after head g
  exact ⟨u,addr.trans (congrArg (_+·) idx),actual.trans literal⟩

#print axioms full_literal_row
end Threshold.Layout.ContributionRows
