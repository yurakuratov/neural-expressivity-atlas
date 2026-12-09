import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PointerProduct

/-! One evaluator for each depth bound, chosen independently of the circuit
and assignment. A residual identity layer supplies exact depth when needed. -/
namespace Threshold.Prefix
open SharedDNF (Word)

namespace DepthOne

/-- Materialize the fixed set of head fields once per token. A register
expression can read the same field many times. -/
private def evalFields (e : Threshold.Layout.Shape (Fin k)) (v : Fin k → Nat) :=
  let fields := Array.ofFn v
  e.value (fun i => fields[i.val]'(by simp [fields]))

private theorem eval_fields (e : Threshold.Layout.Shape (Fin k)) (v : Fin k → Nat) :
    evalFields e v=e.value v := by simp [evalFields]

/-- The activation is the total bounded register expression on raw head
fields. Its behavior on malformed inputs is determined by the same program. -/
def effectiveFirst (w : List Token) : FirstLayer :=
  ⟨Routing.initialCells w,(List.range w.length).map (fun t =>
    decide (evalFields PointerPrograms.flagFormula (PointerPrograms.activationInputs w t)≠0)),
   Routing.lengthValue (PositionAttention.precision w.length)
     (Routing.lengthHead w.length (PositionAttention.precision w.length))⟩

theorem effective_first (c : Circuit n g) (x : Word n) : effectiveFirst (cvp c x)=first (cvp c x) := by
  simp only [effectiveFirst,first,input_count,eval_fields]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [PointerPrograms.flag_value]
  cases PointerSlots.active (cvp c x) n (Routing.outputNode (cvp c x)) t <;> rfl

def effectiveReadout (s : FirstLayer) (q : Routing.Cell) :=
  decide (evalFields PointerPrograms.readoutFormula (PointerPrograms.readoutInputs s q)≠0)

theorem effective_classify (c : Circuit n (g+1)) (x : Word n) :
    let w := cvp c x
    let s := effectiveFirst w
    (s.rules.map (effectiveReadout s)).getLast?=run w := by
  intro w s
  change ((effectiveFirst w).rules.map (effectiveReadout (effectiveFirst w))).getLast?=
    ((first w).rules.map (second (first w))).getLast?
  rw [effective_first c x]
  apply congrArg List.getLast?
  apply List.map_congr_left
  intro q mem
  have hv := PointerPrograms.readout_value c x q mem
  rw [effectiveReadout,eval_fields,hv]
  cases second (first w) q <;> rfl

end DepthOne

/-- Typed stages record their dependency order. A residual identity copies its
own token, so it can be realized by a layer ignoring its attention outputs. -/
inductive EvaluationStack : Type → Type → Type 1 where
  | empty : EvaluationStack α α
  | first : EvaluationStack (List Token) DepthOne.FirstLayer
  | classifyFlags : EvaluationStack DepthOne.FirstLayer (List Bool)
  | route : EvaluationStack (List Token) (List Routing.Cell)
  | update : EvaluationStack (List Routing.Cell) (List Routing.Cell)
  | copyCells : EvaluationStack (List Routing.Cell) (List Routing.Cell)
  | append : EvaluationStack α β → EvaluationStack β γ → EvaluationStack α γ

def EvaluationStack.layers : EvaluationStack α β → Nat
  | .empty => 0
  | .append a b => a.layers+b.layers
  | .first | .classifyFlags | .route | .update | .copyCells => 1

def EvaluationStack.apply : EvaluationStack α β → α → β
  | .empty | .copyCells => id
  | .first => DepthOne.effectiveFirst
  | .classifyFlags => fun s => s.rules.map (DepthOne.effectiveReadout s)
  | .route => Routing.initialCells
  | .update => Routing.advance
  | .append a b => b.apply ∘ a.apply

private def repeatCells (op : EvaluationStack (List Routing.Cell) (List Routing.Cell)) :
    Nat → EvaluationStack (List Routing.Cell) (List Routing.Cell)
  | 0 => .empty
  | t+1 => .append (repeatCells op t) op

private theorem repeat_depth (op : EvaluationStack (List Routing.Cell) (List Routing.Cell))
    (h : op.layers=1) (n : Nat) : (repeatCells op n).layers=n := by
  induction n <;> simp_all [repeatCells,EvaluationStack.layers]

private theorem copies (n : Nat) (cs : List Routing.Cell) : (repeatCells .copyCells n).apply cs=cs := by
  induction n <;> simp_all [repeatCells,EvaluationStack.apply]

private theorem updates (n : Nat) (w : List Token) :
    (repeatCells .update n).apply (Routing.initialCells w)=Routing.states w n := by
  induction n <;> simp_all [repeatCells,EvaluationStack.apply,Routing.states]

structure EvaluationNetwork where
  State : Type
  stack : EvaluationStack (List Token) State
  readout : State → Option Bool

def EvaluationNetwork.run (net : EvaluationNetwork) := net.readout ∘ net.stack.apply

def prefixNetwork : Nat → EvaluationNetwork
  | 0 => ⟨_,.empty,Routing.rawOutput⟩
  | 1 => ⟨_,.append .first .classifyFlags,List.getLast?⟩
  | d+2 => ⟨_,.append (.append .route (repeatCells .update (d+3))) (repeatCells .copyCells d),
      fun cs => cs.getLast?.map Routing.Cell.answer⟩

theorem prefix_network_depth (d : Nat) : (prefixNetwork d).stack.layers=2*d := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
      change 1+(repeatCells .update (d+3)).layers+(repeatCells .copyCells d).layers=_
      rw [repeat_depth _ rfl,repeat_depth _ rfl]; omega

theorem prefix_network_solves (d : Nat) : SolvesCVP d (prefixNetwork d).run := by
  cases d with
  | zero => exact Routing.depth_zero
  | succ d =>
    cases d with
    | zero =>
      intro n g c x depth
      exact (DepthOne.effective_classify c x).trans (DepthOne.solves c x depth)
    | succ d =>
      intro n g c x bound
      change ((repeatCells .copyCells d).apply ((repeatCells .update (d+3)).apply
        (Routing.initialCells (cvp c x)))).getLast?.map Routing.Cell.answer=_
      rw [copies,updates]
      exact Routing.prefix_evaluator_correct c x bound

theorem prefix_instruction_family (d : Nat) : (prefixNetwork d).stack.layers=2*d ∧
    ∀ {g : Nat → Nat} (family : ∀ n, Circuit n (g n+1)),
      (∀ n, levels (family n) (Fin.last _)≤d) → ∀ n (x : Word n),
      (prefixNetwork d).run (encode (family n)++assignment x)=some (eval (family n) x (Fin.last _)) :=
  ⟨prefix_network_depth d,fun family h => instruction_following (prefix_network_solves d) family h⟩

/-- Theorem 3, on prefix-form threshold circuits and the specified
signed-magnitude attention arithmetic. The network depends only on d. -/
theorem theorem_three (d : Nat) :
    (prefixNetwork d).stack.layers=2*d ∧ SolvesCVP d (prefixNetwork d).run :=
  ⟨prefix_network_depth d,prefix_network_solves d⟩

#print axioms theorem_three
#print axioms prefix_network_depth
#print axioms prefix_network_solves
#print axioms prefix_instruction_family
end Threshold.Prefix
