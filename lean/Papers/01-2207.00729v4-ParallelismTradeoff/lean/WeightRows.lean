import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ActivationRows

/-! Locate the lookup that computes divide-then-multiply for each ordered
pair of tokens. Its three operands come from different parts of the DAG. -/
namespace Threshold.Layout.Weight
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic Score)
open SharedDNF.AttentionNormalization (rowSums)
open FloatAccumulator (width)
open ScoreWires (headSpan ScoreNet)

def scoreSize (n p : Nat) := n*n*((p+p)+2^(p+p)+p)
private theorem score_size (f : Score p) : (ScoreNet n f).size=scoreSize n p :=
  (Net.ofDNF_size _).trans (SharedDNF.AttentionScores.circuit_size ..)

abbrev ctx (n : Nat) (f : Score (width s)) := SharedDNF.AttentionHead.context n s f
theorem context_size (f : Score (width s)) :
    (ctx n f).size = scoreSize n (width s)+n*(FloatSumCircuit.circuit n s).size := by
  simp only [ctx,SharedDNF.AttentionHead.context,Net.size,Nat.zero_add,(SharedDNF.AttentionNormalization.rowSums_cost ..).2
] at *
  rw [Net.ofDNF_size,SharedDNF.AttentionScores.circuit_size]; rfl

def source (n p prior scoreEnd normalEnd port : Nat) :=
  let pair := port/(p+(p+p))
  let arg := port%(p+(p+p))
  if arg<p then scoreEnd-(n*n)*p+(p*pair+arg)
  else if arg<p+p then normalEnd-n*p+(p*(pair/n)+(arg-p))
  else prior-n*p+(p*(pair%n)+(arg-p-p))

private def ctxWire (f : Score (width s)) (start : Nat) (wire : Fin (n*width s) → Nat)
    (pair : Fin (n*n)) (arg : Fin (width s+(width s+width s))) :=
  output (ctx n f) start wire (SharedDNF.AttentionHead.weightPorts n (width s) pair arg)

private theorem context_ports (f : Score (width s)) (prior start : Nat) (wire : Fin (n*width s) → Nat)
    (residual : ∀ j, wire j=prior-n*width s+j.val) (pair : Fin (n*n)) (arg : Fin (width s+(width s+width s))) :
    let p := width s
    let scoreEnd := start+scoreSize n p
    let normalEnd := scoreEnd+n*(FloatSumCircuit.circuit n s).size
    ctxWire f start wire pair arg =
      if arg.val<p then scoreEnd-(n*n)*p+(p*pair.val+arg.val)
      else if arg.val<p+p then normalEnd-n*p+(p*(pair.val/n)+(arg.val-p))
      else prior-n*p+(p*(pair.val%n)+(arg.val-p-p)) := by
  let p := width s
  let scores := ScoreNet n f
  let scoreEnd := start+scoreSize n p
  have scored := (ScoreWires.dnf_tail (SharedDNF.AttentionScores.circuit n f) start wire).2
  change ∀ j, output scores start wire j=start+scores.size-(n*n)*p+j.val at scored
  have size : scores.size=scoreSize n p := score_size f
  revert arg
  refine Fin.addCases (fun j => ?_) (fun rest => ?_)
  · simp only [ctxWire,ctx,SharedDNF.AttentionHead.context,SharedDNF.AttentionHead.weightPorts,Fin.addCases_left,
      Fin.addCases_right,output,Net.size,Nat.zero_add,Nat.add_zero,Fin.val_castAdd,Function.comp_apply,id_eq,ite_eq_left j.isLt]
    exact (scored (address pair j)).trans (by rw [size]; rfl)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) rest
    · have small := j.isLt
      simp only [ctxWire,ctx,SharedDNF.AttentionHead.context,SharedDNF.AttentionHead.weightPorts,Fin.addCases_left,
        Fin.addCases_right,output,Net.size,Nat.zero_add,Nat.add_zero,Fin.val_castAdd,Fin.val_natAdd]
      rw [ite_eq_right (by omega), ite_eq_left (by omega),Nat.add_sub_cancel_left]
      rw [(Activation.row_sum_outputs ..).2,(SharedDNF.AttentionNormalization.rowSums_cost ..).2]
      simp only [Net.ofDNF_size,SharedDNF.AttentionScores.circuit_size,scoreSize]
      rfl
    · simp only [ctxWire,ctx,SharedDNF.AttentionHead.context,SharedDNF.AttentionHead.weightPorts,Fin.addCases_left,
        Fin.addCases_right,output,Net.size,Nat.zero_add,Nat.add_zero,Fin.val_natAdd,
        Function.comp_apply,id_eq]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
      exact residual (address (offset pair) j)

abbrev Bank (n : Nat) (op : Arithmetic p) := LookupWires.Bank (n*n) (SharedDNF.AttentionHead.weight op)

theorem full_row (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (i : Fin L.heads) (g : Fin (Bank n op).size) :
    let C := SharedDNF.Transformer.circuit n φ op before
    let prior := n*k+1+C.size
    let scoreEnd := prior+i.val*headSpan n s+scoreSize n (width s)
    let origin := scoreEnd+n*(FloatSumCircuit.circuit n s).size
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    ∃ u : Fin full.size, n*k+1+u.val=origin+g.val ∧ netRow full u =
      row (Bank n op) origin (fun x => source n (width s) prior scoreEnd origin x.val) g := by
  let C := SharedDNF.Transformer.circuit n φ op before
  let prior := n*k+1+C.size
  let start := prior+i.val*headSpan n s
  let f := L.score i
  let wire := output C (n*k+1) Fin.val
  let select := Net.wires (fun x => SharedDNF.AttentionHead.weightPorts n (width s) (block x) (offset x))
  let v := (Fin.natAdd select.size g).castAdd (rowSums n s).size
  let t := Fin.natAdd (ctx n f).size v
  obtain ⟨u,num,atRow⟩ := ScoreWires.whole_head_row (n := n) φ op before L after i t
  let origin := start+(ctx n f).size
  have addr (x) : output select origin (output (ctx n f) start wire) x =
      source n (width s) prior (start+scoreSize n (width s)) (start+scoreSize n (width s)+n*(FloatSumCircuit.circuit n s).size) x.val :=
    context_ports f prior start wire (ScoreWires.transformer_tail φ op before (n*k+1) Fin.val).2 (block x) (offset x)
  have inner : row (SharedDNF.AttentionHead.circuit n s op f) start wire t =
      row (Bank n op) origin (output select origin (output (ctx n f) start wire)) g := by
    change row ((ctx n f).seq ((select.seq (Bank n op)).seq (rowSums n s))) start wire (Fin.natAdd _ v)=_
    rw [show row ((ctx n f).seq ((select.seq (Bank n op)).seq (rowSums n s))) start wire (Fin.natAdd _ v)=
        row ((select.seq (Bank n op)).seq (rowSums n s)) origin (output (ctx n f) start wire) v from Fin.addCases_right ..]
    rw [show row ((select.seq (Bank n op)).seq (rowSums n s)) origin (output (ctx n f) start wire) v =
      row (select.seq (Bank n op)) origin (output (ctx n f) start wire) (Fin.natAdd select.size g) from Fin.addCases_left ..]
    exact Fin.addCases_right ..
  refine ⟨u,?_,atRow.trans ?_⟩
  · 
    change n*k+1+u.val=start+t.val at num
    rw [num]; change start+((ctx n f).size+(0+g.val))=start+scoreSize n (width s)+_+g.val
    rw [context_size]; omega
  · change row (SharedDNF.AttentionHead.circuit n s op f) start wire t=_
    rw [inner,funext addr]; dsimp only [origin]; rw [context_size,Nat.add_assoc start]

#print axioms full_row
end Threshold.Layout.Weight
