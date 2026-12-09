import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WeightRows

/-! The two parallel float-sum stages in a head read consecutive words
from the preceding score or weight table. Locations are absolute gate
addresses in the transformer's serialized circuit. -/
namespace Threshold.Layout.SumBank
open SharedDNF (Word)
open SharedDNF.Embedding (block offset address)
open SharedDNF.AttentionHead (Arithmetic Score)
open SharedDNF.AttentionNormalization (rowSums)
open SharedDNF.Transformer (Layer)
open FloatAccumulator (width)
open ScoreWires (ScoreNet headSpan)

abbrev Bank (n s : Nat) := (FloatSumCircuit.circuit n s).parallel n

/-- Grouping a flattened matrix into rows changes only its type. -/
private theorem matrix_address (x : Fin (n*(n*p))) :
    (SharedDNF.AttentionScores.scoreBit (block x) (block (offset x)) (offset (offset x))).val=x.val := by
  change p*(n*(x.val/(n*p)) + (x.val%(n*p))/p) + (x.val%(n*p))%p=x.val
  rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod,←Nat.mul_assoc,Nat.mul_comm p n,Nat.div_add_mod]

private def matrixWire (n p base : Nat) (x : Fin (n*(n*p))) := base-(n*n)*p+x.val

private theorem arranged (n s base : Nat) (wire : Fin ((n*n)*width s) → Nat)
    (contiguous : ∀ j, wire j=base-(n*n)*width s+j.val) (g : Fin (Bank n s).size) :
    row (rowSums n s) base wire (Fin.natAdd 0 g) =
      row (Bank n s) base (matrixWire n (width s) base) g := by
  unfold rowSums
  simp only [row,Fin.addCases_right,Net.size,Nat.add_zero,output]
  congr 1
  funext x
  exact (contiguous _).trans (congrArg (base-(n*n)*width s+·) (matrix_address x))

inductive Stage where | normalizer | weighted
  deriving DecidableEq, Repr

def start (stage : Stage) (n s headBase : Nat) :=
  let p := width s
  let scoreEnd := headBase + Weight.scoreSize n p
  match stage with
  | .normalizer => scoreEnd
  | .weighted => scoreEnd + n*(FloatSumCircuit.circuit n s).size + (n*n)*((p+(p+p))+2^(p+(p+p))+p)

private theorem seqLeft (a : Net l m) (b : Net m o) (j : Fin a.size) :
    row (a.seq b) base wire (j.castAdd b.size) = row a base wire j := Fin.addCases_left ..
private theorem seqRight (a : Net l m) (b : Net m o) (j : Fin b.size) :
    row (a.seq b) base wire (Fin.natAdd a.size j) = row b (base+a.size) (output a base wire) j := Fin.addCases_right ..
private theorem forkRight (a : Net l m) (b : Net l o) (j : Fin b.size) :
    row (a.fork b) base wire (Fin.natAdd a.size j) = row b (base+a.size) wire j := Fin.addCases_right ..

/-- The same bank reader can be used for normalization and for the final
weighted sum. Only the beginning address differs. -/
private theorem head_row (stage : Stage) (op : Arithmetic (width s)) (f : Score (width s))
    (base : Nat) (wire : Fin (n*width s) → Nat) (g : Fin (Bank n s).size) :
    let head := SharedDNF.AttentionHead.circuit n s op f
    let origin := start stage n s base
    ∃ t : Fin head.size, base+t.val=origin+g.val ∧ row head base wire t =
      row (Bank n s) origin (matrixWire n (width s) origin) g := by
  let p := width s
  let score := ScoreNet n f
  let saved := (Net.wires (id : Fin (n*p) → _)).fork score
  let pick := Net.wires (Fin.natAdd (n*p) : Fin ((n*n)*p) → _)
  let ctx := Weight.ctx n f
  let weight := Net.lookup (SharedDNF.AttentionHead.weightPorts n p) (SharedDNF.AttentionHead.weight op)
  let inputGate := Fin.natAdd 0 g
  have scoreEq : score.size=Weight.scoreSize n p :=
    (Net.ofDNF_size _).trans (SharedDNF.AttentionScores.circuit_size ..)
  cases stage with
  | normalizer =>
    let t : Fin ctx.size := Fin.natAdd saved.size (Fin.natAdd 0 (Fin.natAdd pick.size inputGate))
    refine ⟨t.castAdd (weight.seq (rowSums n s)).size,?_,?_⟩
    · change base+(saved.size+(0+(0+(0+g.val))))=base+Weight.scoreSize n p+g.val
      simp [saved,Net.size,scoreEq,Nat.add_assoc]
    · have inputEq (j) : output pick (base+saved.size) (output saved base wire) j =
          base+saved.size-(n*n)*width s+j.val := by
        simp only [pick,saved,output,Fin.addCases_right,Net.size,Nat.zero_add,Nat.add_zero,Function.comp_apply]
        exact (ScoreWires.dnf_tail (SharedDNF.AttentionScores.circuit n f) base wire).2 j
      have eq : start .normalizer n s base=base+saved.size := by simp [start,saved,Net.size,scoreEq,p]
      rw [eq]
      change row (ctx.seq (weight.seq (rowSums n s))) base wire (t.castAdd _) = _
      rw [seqLeft]
      let passthrough := Net.wires (id : Fin (n*p+(n*n)*p) → _)
      change row (saved.seq (passthrough.fork (pick.seq (rowSums n s)))) _ _ (Fin.natAdd saved.size _) = _
      rw [seqRight]
      exact (forkRight passthrough (pick.seq (rowSums n s)) (Fin.natAdd pick.size inputGate)).trans ((seqRight pick (rowSums n s) inputGate).trans (by
        simpa only [passthrough, pick, Net.size, Nat.add_zero] using arranged n s (base+saved.size) _ inputEq g))
  | weighted =>
    let t := Fin.natAdd ctx.size (Fin.natAdd weight.size inputGate)
    have cost := (Net.lookup_cost (r := n*n) (SharedDNF.AttentionHead.weightPorts n p) (SharedDNF.AttentionHead.weight op)).2
    have org : start .weighted n s base = base+ctx.size+weight.size := by
      rw [Weight.context_size,cost]; simp only [start,p,Nat.add_assoc]
    refine ⟨t,?_,?_⟩
    · rw [org]; change base+(ctx.size+(weight.size+(0+g.val)))=_; omega
    · let v := output ctx base wire
      have cont (j) : output weight (base+ctx.size) v j = base+ctx.size+weight.size-(n*n)*width s+j.val := by
        unfold weight Net.lookup
        simp only [output,Net.size,Nat.zero_add,Nat.add_zero]
        exact (ScoreWires.dnf_tail _ _ _).2 j
      rw [org]
      change row (ctx.seq (weight.seq (rowSums n s))) _ _ (Fin.natAdd ctx.size (Fin.natAdd weight.size inputGate)) = _
      rw [seqRight,seqRight]
      exact arranged n s (base+ctx.size+weight.size) _ cont g

theorem full_row (stage : Stage) (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (i : Fin L.heads) (g : Fin (Bank n s).size) :
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := n*k+1+prior.size+i.val*headSpan n s
    let origin := start stage n s base
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    ∃ u : Fin full.size, n*k+1+u.val=origin+g.val ∧ netRow full u =
      row (Bank n s) origin (fun x => origin-(n*n)*width s+x.val) g := by
  obtain ⟨t,addr,gate⟩ := head_row stage op (L.score i) _ (output (SharedDNF.Transformer.circuit n φ op before) (n*k+1) Fin.val) g
  obtain ⟨u,num,atRow⟩ := ScoreWires.whole_head_row φ op before L after i t
  exact ⟨u,num.trans addr,atRow.trans gate⟩

#print axioms full_row
end Threshold.Layout.SumBank
