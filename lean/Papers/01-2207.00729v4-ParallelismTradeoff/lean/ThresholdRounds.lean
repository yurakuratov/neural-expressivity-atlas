import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdSerialization

/-! Two rounds per gate level once the ownership and decoded source of each
argument are available (§7). Fractions are compared by cross multiplication;
an empty fan-in has the semantics of a threshold on count zero. -/
namespace Threshold.Prefix
open SharedDNF (Word)

def GateLevel (a : Gate g) (levels : Fin g → Nat) : Nat :=
  (a.inputs.map levels).foldr max 0 + 1

def levels : Circuit n g → Fin g → Nat
  | .inputs => fun _ => 0
  | .snoc c a _ => appendValue (levels c) (GateLevel a (levels c))

inductive Node (n g : Nat) where
  | input (i : Fin n)
  | gate (a : Gate g)

def widen (a : Gate g) : Gate (g+1) := {a with inputs := a.inputs.map Fin.castSucc}

def liftNode : Node n g → Node n (g+1)
  | .input i => .input i
  | .gate a => .gate (widen a)

def node : Circuit n g → Fin g → Node n g
  | .inputs => Node.input
  | .snoc c a _ => appendValue (fun i => liftNode (node c i)) (.gate (widen a))

theorem level_ge (xs : List Nat) (h : i ∈ xs) : i ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hi) (Nat.le_max_right ..)

private theorem widen_eval (a : Gate g) (v : Word g) (b : Bool) :
    (widen a).eval (appendValue v b) = a.eval v := by
  simp only [Gate.eval, widen, List.countP_map, Function.comp_def, appendValue, Fin.lastCases_castSucc]

private theorem widen_level (a : Gate g) (v : Fin g → Nat) (b : Nat) :
    GateLevel (widen a) (appendValue v b) = GateLevel a v := by
  simp [GateLevel, widen, List.map_map, Function.comp_def, appendValue]

private theorem append_last (v : Fin g → α) (x : α) : appendValue v x (Fin.last g) = x :=
  Fin.lastCases_last ..
private theorem append_old (v : Fin g → α) (x : α) (j : Fin g) : appendValue v x j.castSucc = v j :=
  Fin.lastCases_castSucc ..

/-- Node descriptions use final-circuit addresses. Their fan-ins determine
both their denotation and the depth at which all predecessors are ready. -/
theorem node_spec (c : Circuit n g) (x : Word n) (i : Fin g) :
    match node c i with
    | .input j => eval c x i = x j ∧ levels c i = 0
    | .gate a => eval c x i = a.eval (eval c x) ∧ levels c i = GateLevel a (levels c) := by
  induction c with
  | inputs => exact ⟨rfl, rfl⟩
  | snoc c a _ ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [node, eval, levels, append_last, widen_eval, widen_level, and_self]
    · have old := ih j
      simp only [node, eval, levels, append_old]
      cases e : node c j with
      | input z => simpa only [e, liftNode] using old
      | gate b =>
        simp only [e] at old
        simpa only [liftNode, widen_eval, widen_level] using old

theorem node_arity (c : Circuit n g) (i : Fin g) :
    match node c i with
    | .input _ => True
    | .gate a => a.cutoff ≤ a.inputs.length ∧ a.inputs.length ≤ (encode c).length := by
  induction c with
  | inputs => trivial
  | snoc c a ha ih =>
    have len : (encode (c.snoc a ha)).length = (encode c).length + (encodeGate a).length := by
      simp [encode, gates, Nat.add_assoc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [node, append_last, widen, List.length_map, len, encodeGate, List.length_append,
        List.length_cons, List.length_replicate]
      omega
    · simp only [node, append_old]
      have old := ih j
      cases h : node c j with
      | input => trivial
      | gate a =>
        simp only [h] at old
        simp only [liftNode, widen, List.length_map, len]
        exact ⟨old.1, Nat.le_trans old.2 (Nat.le_add_right ..)⟩

/-- Read each source wire once per argument occurrence. -/
def arguments (c : Circuit n g) (v : Word g) (i : Fin g) : List Bool :=
  match node c i with
  | .input _ => []
  | .gate a => a.inputs.map v

def thresholdMean (dir : Direction) (count cutoff arity : Nat) : Bool :=
  match dir with
  | .atLeast => if arity = 0 then decide (cutoff ≤ count) else decide (cutoff * arity ≤ count * arity)
  | .atMost => if arity = 0 then decide (count ≤ cutoff) else decide (count * arity ≤ cutoff * arity)

theorem mean_eval (a : Gate g) (v : Word g) :
    thresholdMean a.direction ((a.inputs.map v).count true) a.cutoff a.inputs.length = a.eval v := by
  have counts : (a.inputs.map v).count true = a.inputs.countP v := by
    induction a.inputs with
    | nil => rfl
    | cons i xs ih => cases h : v i <;> simp_all []
  rw [counts]
  cases h : a.direction <;> by_cases empty : a.inputs.length = 0 <;>
    simp [thresholdMean, Gate.eval, h, empty] <;>
    rw [Nat.mul_le_mul_right_iff (Nat.pos_of_ne_zero empty)]

/-- Read each gate's own argument tokens, compare their mean with its encoded
cutoff fraction, and keep input ports anchored to the assignment. -/
def pool (c : Circuit n g) (x : Word n) (args : Fin g → List Bool) (i : Fin g) : Bool :=
  match node c i with
  | .input j => x j
  | .gate a => thresholdMean a.direction ((args i).count true) a.cutoff a.inputs.length

def rounds (c : Circuit n g) (x : Word n) : Nat → Word g
  | 0 => fun i => match node c i with
    | .input j => x j
    | .gate _ => false
  | d+1 => pool c x (arguments c (rounds c x d))

theorem rounds_correct (c : Circuit n g) (x : Word n) (d : Nat) (i : Fin g) (ready : levels c i ≤ d) :
    rounds c x d i = eval c x i := by
  have spec := node_spec c x i
  induction d generalizing i with
  | zero =>
    cases h : node c i with
    | input j => simp [rounds, h]; simp [h] at spec; exact spec.1.symm
    | gate a => simp [h, GateLevel] at spec; omega
  | succ d ih =>
    cases h : node c i with
    | input j => simp [rounds, pool, h]; simp [h] at spec; exact spec.1.symm
    | gate a =>
      simp only [h] at spec
      have agree : a.inputs.map (rounds c x d) = a.inputs.map (eval c x) := by
        apply List.map_congr_left
        intro j hj
        have lower := level_ge _ (List.mem_map_of_mem (f := levels c) hj)
        have hd := spec.2
        unfold GateLevel at hd
        exact ih j (by omega) (node_spec c x j)
      simpa only [rounds, pool, arguments, h, agree, mean_eval] using spec.1.symm

theorem rounds_readCVP (c : Circuit n (g+1)) (x : Word n) (ready : levels c (Fin.last g) ≤ d) :
    some (rounds c x d (Fin.last g)) = readCVP (cvp c x) := by
  rw [rounds_correct c x d _ ready, readCVP_last]

/-- Make a designated port the last node of a single-output prefix circuit.
Stop at that gate, or append an identity gate to the input prefix if the
chosen port is a primary input. Input numbering is preserved in both cases. -/
def focus : (c : Circuit n g) → Fin g → (k : Nat) × Circuit n (k+1)
  | .inputs, i => ⟨n, Circuit.inputs.snoc ⟨.atLeast, 1, [i]⟩ (Nat.le_refl _)⟩
  | .snoc c a h, i => Fin.lastCases ⟨_, c.snoc a h⟩ (focus c) i

theorem focus_last (c : Circuit n g) (a : Gate g) (h) :
    focus (c.snoc a h) (Fin.last g) = ⟨g, c.snoc a h⟩ := Fin.lastCases_last ..

theorem focus_old (c : Circuit n g) (a : Gate g) (h) (j : Fin g) :
    focus (c.snoc a h) j.castSucc = focus c j := Fin.lastCases_castSucc ..

theorem focus_spec (c : Circuit n g) (x : Word n) (i : Fin g) :
    let p := focus c i
    eval p.2 x (Fin.last p.1) = eval c x i ∧
      levels p.2 (Fin.last p.1) ≤ max 1 (levels c i) ∧ p.1+1 ≤ max (n+1) g := by
  induction c with
  | inputs =>
    simp [focus, eval, levels, appendValue, Gate.eval, GateLevel, List.countP_cons]
    cases x i <;> decide
  | @snoc g c a h ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [focus_last]
      exact ⟨rfl, Nat.le_max_right .., Nat.le_max_right ..⟩
    · rw [focus_old]
      have spec := ih j
      refine ⟨?_, ?_, Nat.le_trans spec.2.2 (by omega)⟩
      · simpa only [eval, appendValue, Fin.lastCases_castSucc] using spec.1
      · simpa only [levels, appendValue, Fin.lastCases_castSucc] using spec.2.1

#print axioms rounds_correct
#print axioms rounds_readCVP
end Threshold.Prefix
