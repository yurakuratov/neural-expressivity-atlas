import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixEvaluationLayer
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixRoutingLayer
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CircuitAdvice

/-! An advice-free evaluator on the paper's original prefix serialization.
One routing layer is followed by synchronous threshold updates. Logarithmic
field bounds for this construction are specified separately from depth. -/
namespace Threshold.Prefix.Routing
open SharedDNF (Word)

def routed (w : List Token) := (List.range w.length).map (attentionRole w)

def outputNode (w : List Token) :=
  countPrefix w.length w.length (fun j => isNode (raw w j))-1

/-- Routing heads and the global node count run together on the raw embedding. -/
def initialCells (w : List Token) := (List.range w.length).map fun p =>
  let (r,last) := decodeHeads (PositionAttention.precision w.length) p (raw w p) (observe w p)
  Cell.mk r last false false

theorem initial_roles (w : List Token) :
    initialCells w=image (routed w) (outputNode w) (fun _ => false) := by
  simp [initialCells,image,routed,decode_correct,List.map_map,Function.comp_def,outputNode]

def states (w : List Token) : Nat → List Cell
  | 0 => initialCells w
  | t+1 => advance (states w t)

/-- The last token retains a separate output component even when that token
also represents an argument occurrence. -/
def classify (rounds : Nat) (w : List Token) := (states w rounds).getLast?.map Cell.answer

private def values (rs : List Role) (last : Nat) : Nat → Nat → Bool
  | 0 => fun _ => false
  | d+1 => query (image rs last (values rs last d))

theorem states_image (w : List Token) (d : Nat) :
    states w d=image (routed w) (outputNode w) (values (routed w) (outputNode w) d) := by
  induction d with
  | zero => exact initial_roles w
  | succ d ih => rw [states,ih]; simp [advance,image,values,List.map_map,Function.comp_def]

theorem output_node (c : Circuit n (g+1)) (x : Word n) : outputNode (cvp c x)=g := by
  rw [outputNode,prefix_value _ _ (Nat.le_refl _) isNode,List.take_length,node_count]; rfl

private theorem values_correct (c : Circuit n g) (x : Word n) (d last : Nat) (j : Fin g)
    (ready : levels c j≤d) :
    values (roles c++assigned x) last (d+1) j.val=eval c x j := by
  induction d generalizing j with
  | zero =>
    rw [values,query_correct]
    have spec := node_spec c x j
    cases e : node c j with
    | input i => simp only [e] at spec; exact spec.1.symm
    | gate a => simp only [e,GateLevel] at spec; omega
  | succ d ih =>
    rw [values,query_correct]
    have spec := node_spec c x j
    cases e : node c j with
    | input i => simp only [e] at spec; exact spec.1.symm
    | gate a =>
      simp only [e] at spec
      have agree : a.inputs.countP (fun k => values (roles c++assigned x) last (d+1) k.val)=
          a.inputs.countP (eval c x) := by
        apply List.countP_congr
        intro k mem
        have dep := level_ge _ (List.mem_map_of_mem (f:=levels c) mem)
        have depth := spec.2
        unfold GateLevel at depth
        simp only [ih k (by omega)]
      rw [spec.1]
      simp only [nodeValue,Gate.eval,agree]

theorem prefix_evaluator_correct (c : Circuit n (g+1)) (x : Word n) (depth : levels c (Fin.last g)≤d) :
    classify (d+1) (cvp c x)=some (eval c x (Fin.last g)) := by
  rw [classify,states_image,output_node,routed,raw_layer_correct,image,List.getLast?_map]
  have number := node_count c x
  have nonempty : roles c++assigned x≠[] := by
    have cnt := List.countP_le_length (p:=isNode) (l:=cvp c x)
    have len := congrArg List.length (raw_layer_correct c x)
    simp only [List.length_map,List.length_range] at len
    intro nil; rw [nil] at len; simp only [List.length_nil] at len; omega
  cases h : (roles c++assigned x).getLast? with
  | none => exact False.elim (nonempty (List.getLast?_eq_none_iff.mp h))
  | some t =>
    exact congrArg some (values_correct c x d g (Fin.last g) depth)

theorem solves_prefix (d : Nat) : SolvesCVP d (classify (d+1)) := fun c x depth => prefix_evaluator_correct c x depth

/-- The circuit evaluation stack has one raw layer followed by the indicated
list of update layers. Each update computes both heads for each target. -/
structure Stack where
  updates : List Unit

def Stack.depth (net : Stack) := 1+net.updates.length
def Stack.run (net : Stack) (w : List Token) :=
  (net.updates.foldl (fun cs _ => advance cs) (initialCells w)).getLast?.map Cell.answer

def evaluator (d : Nat) : Stack := ⟨List.replicate (d+1) ()⟩

theorem evaluator_run (d : Nat) (w : List Token) :
    (evaluator d).run w=classify (d+1) w := by
  have loop (n : Nat) : (List.replicate n ()).foldl (fun cs _ => advance cs) (initialCells w)=states w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show List.replicate (n+1) ()=List.replicate n ()++[()] by exact (List.replicate_append_replicate (n:=n) (m:=1) (a:=())).symm, List.foldl_append,ih]
      rfl
  simp [evaluator,Stack.run,loop,classify]

theorem evaluator_depth (d : Nat) : (evaluator d).depth=d+2 := by
  simp [evaluator,Stack.depth]; omega

/-- At depth zero, the final node is a primary input. Its assignment is
the last raw token, which can be read directly from the embedding. -/
def rawOutput (w : List Token) := w.getLast?.map (fun t => t==.one)

theorem depth_zero : SolvesCVP 0 rawOutput := by
  intro n g c x h
  cases c with
  | inputs =>
    rw [rawOutput,List.getLast?_eq_getElem?]
    simp only [cvp,List.length_append,List.getElem?_append_right
      (show (encode (.inputs : Circuit (g+1) (g+1))).length≤
        (encode (.inputs : Circuit (g+1) (g+1))).length+(assignment x).length-1 by simp [assignment])]
    have idx : (encode (.inputs : Circuit (g+1) (g+1))).length+(assignment x).length-1-
        (encode (.inputs : Circuit (g+1) (g+1))).length=g := by simp [assignment]
    rw [idx,assignment,List.getElem?_ofFn,dite_eq_left (Nat.lt_succ_self _)]
    change some ((if x (Fin.last g) then Token.one else .zero)==.one)=some (x (Fin.last g))
    cases x (Fin.last g) <;> rfl
  | snoc c a legal =>
    simp [levels,appendValue,GateLevel] at h

theorem large_depth (d : Nat) (h : 2≤d) :
    SolvesCVP d (evaluator d).run ∧ (evaluator d).depth≤2*d := by
  constructor
  · intro n g c x depth; rw [evaluator_run]; exact prefix_evaluator_correct c x depth
  · rw [evaluator_depth]; omega

theorem follows_instructions {g : Nat → Nat} (family : ∀ n, Circuit n (g n+1))
    (depth : ∀ n, levels (family n) (Fin.last _)≤d) (n : Nat) (x : Word n) :
    (evaluator d).run (encode (family n)++assignment x)=some (eval (family n) x (Fin.last _)) := by
  rw [evaluator_run]; exact instruction_following (solves_prefix d) family depth n x

#print axioms depth_zero
#print axioms prefix_evaluator_correct
#print axioms large_depth
#print axioms follows_instructions
end Threshold.Prefix.Routing
