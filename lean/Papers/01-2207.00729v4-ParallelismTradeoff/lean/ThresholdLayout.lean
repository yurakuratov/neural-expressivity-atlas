import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdRounds

/-! Local gate addresses for the series/parallel threshold networks in §5–6.
Number a network's gates consecutively beginning at `base`. The serial and
parallel layout has no nodes for fanout, port permutations or copy wires. -/
namespace Threshold.Layout
open SharedDNF (Word)

/-- Random access to the arguments of an addressed gate. -/
structure Row where
  direction : Direction
  cutoff : Nat
  arity : Nat
  source : Fin arity → Nat

theorem Row.eq_of_fields {r s : Row} (dir : r.direction = s.direction)
    (cut : r.cutoff = s.cutoff) (arity : r.arity = s.arity)
    (source : ∀ i j, i.val = j.val → r.source i = s.source j) : r = s := by
  cases r; cases s; cases dir; cases cut; cases arity
  congr 1
  exact funext (fun i => source i i rfl)

def Row.ofGate (a : Gate n) (wire : Fin n → Nat) : Row :=
  ⟨a.direction, a.cutoff, a.inputs.length, fun i => wire (a.inputs.get i)⟩

def Row.eval (a : Row) (mem : Nat → Bool) : Bool :=
  let c := (List.ofFn (mem ∘ a.source)).count true
  match a.direction with
  | .atLeast => decide (a.cutoff ≤ c)
  | .atMost => decide (c ≤ a.cutoff)

private theorem map_get (xs : List α) (f : α → β) :
    List.ofFn (fun i => f (xs.get i)) = xs.map f := by
  apply List.ext_getElem <;> simp

theorem count_true (xs : List α) (f : α → Bool) :
    (xs.map f).count true = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

theorem Row.eval_ofGate (a : Gate n) (wire : Fin n → Nat) (mem : Nat → Bool) :
    (Row.ofGate a wire).eval mem = a.eval (mem ∘ wire) := by
  unfold Row.eval Row.ofGate Gate.eval
  rw [show List.ofFn (mem ∘ fun i => wire (a.inputs.get i)) = a.inputs.map (mem ∘ wire)
    from map_get a.inputs (mem ∘ wire), count_true]
  rfl

def output : Net n m → Nat → (Fin n → Nat) → Fin m → Nat
  | .wires f, _, wire => wire ∘ f
  | .bank _, base, _ => fun i => base+i.val
  | .seq a b, base, wire => output b (base+a.size) (output a base wire)
  | .fork a b, base, wire => Fin.addCases (output a base wire) (output b (base+a.size) wire)

def row : (C : Net n m) → Nat → (Fin n → Nat) → Fin C.size → Row
  | .wires _, _, _, j => j.elim0
  | .bank gs, _, wire, j => Row.ofGate (gs j) wire
  | .seq a b, base, wire, j =>
    Fin.addCases (row a base wire) (row b (base+a.size) (output a base wire)) j
  | .fork a b, base, wire, j =>
    Fin.addCases (row a base wire) (row b (base+a.size) wire) j

theorem output_lt (C : Net n m) (h : ∀ i, wire i < base) (j : Fin m) :
    output C base wire j < base+C.size := by
  induction C generalizing base with
  | wires f => exact h (f j)
  | bank gs => exact Nat.add_lt_add_left j.isLt _
  | seq a b ia ib =>
    simpa [output, Net.size, Nat.add_assoc] using ib (ia h) j
  | fork a b ia ib =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [output, Fin.addCases_left, Net.size]; have := ia h i; omega
    · simp only [output, Fin.addCases_right, Net.size]
      have := ib (base := base+a.size) (wire := wire) (fun x => by have := h x; omega) i
      omega

def Row.AllSources (a : Row) (p : Nat → Prop) := ∀ u, p (a.source u)

theorem source_lt (C : Net n m) (h : ∀ i, wire i < base) (j : Fin C.size) :
    (row C base wire j).AllSources (· < base+j.val) := by
  induction C generalizing base with
  | wires => exact j.elim0
  | bank gs => intro u; exact Nat.lt_of_lt_of_le (h ((gs j).inputs.get u)) (Nat.le_add_right ..)
  | seq a b ia ib =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [row] using ia h i
    · simpa [row, Nat.add_assoc] using ib (output_lt a h) i
  | fork a b ia ib =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [row] using ia h i
    · simpa [row, Nat.add_assoc] using ib (base := base+a.size) (wire := wire)
        (fun u => by have := h u; omega) i

/-- An address valuation satisfying each local gate equation computes every
output, even if multiple ports read the same address. -/
theorem eval_output (C : Net n m) (mem : Nat → Bool)
    (h : ∀ j : Fin C.size, mem (base+j.val) = (row C base wire j).eval mem) :
    mem ∘ output C base wire = C.eval (mem ∘ wire) := by
  induction C generalizing base with
  | wires f => rfl
  | bank gs =>
    funext j
    exact (h j).trans (Row.eval_ofGate ..)
  | seq a b ia ib =>
    have left := ia (base := base) (wire := wire) (fun i => by simpa [row] using h (Fin.castAdd b.size i))
    have right := ib (base := base+a.size) (wire := output a base wire)
      (fun i => by simpa [row, Nat.add_assoc] using h (Fin.natAdd a.size i))
    exact right.trans (congrArg b.eval left)
  | fork a b ia ib =>
    have left := ia (base := base) (wire := wire) (fun i => by simpa [row] using h (Fin.castAdd b.size i))
    have right := ib (base := base+a.size) (wire := wire)
      (fun i => by simpa [row, Nat.add_assoc] using h (Fin.natAdd a.size i))
    funext j
    exact Fin.addCases (fun i => by simpa [output, Net.eval, Function.comp_def] using congrFun left i)
      (fun i => by simpa [output, Net.eval, Function.comp_def] using congrFun right i) j

/-- Any bank reached below the shared constant's level must already use
legal cutoffs. This permits a tight depth bound starting at level zero. -/
def Covered : Net n m → Nat → Nat → Prop
  | .wires _, _, _ => True
  | .bank gs, D, floor => floor ≤ D ∨ ∀ i, (gs i).cutoff ≤ (gs i).inputs.length
  | .seq a b, D, floor => Covered a D floor ∧ Covered b (D+a.depth) floor
  | .fork a b, D, floor => Covered a D floor ∧ Covered b D floor

theorem covered_of_le (C : Net n m) (h : floor ≤ D) : Covered C D floor := by
  induction C generalizing D with
  | wires => trivial
  | bank => exact Or.inl h
  | seq a b ia ib => exact ⟨ia h, ib (Nat.le_trans h (Nat.le_add_right ..))⟩
  | fork a b ia ib => exact ⟨ia h, ib h⟩

theorem covered_dnf (C : SharedDNF.Circuit n m) : Covered (Net.ofDNF C) 0 1 := by
  unfold Net.ofDNF
  refine ⟨⟨trivial, Or.inr (fun _ => Nat.zero_le _)⟩, covered_of_le _ ?_⟩
  exact Nat.le_refl 1

/-- If every gate level is bounded by one more than a bound on its
predecessors, the net's structural depth bounds all its addressed outputs.
`floor` allows for a global constant wire in the concrete serialization. -/
theorem levels_output (C : Net n m) (level : Nat → Nat)
    (inputs : ∀ i, level (wire i) ≤ D) (covered : Covered C D floor)
    (step : ∀ (j : Fin C.size) (b : Nat), (floor ≤ b ∨ (row C base wire j).cutoff ≤ (row C base wire j).arity) →
      ((row C base wire j).AllSources (fun s => level s ≤ b)) → level (base+j.val) ≤ b+1) :
    ∀ i, level (output C base wire i) ≤ D+C.depth := by
  induction C generalizing base D with
  | wires f => exact fun i => inputs (f i)
  | bank gs => exact fun i => step i D (covered.imp_right (fun ok => ok i)) (fun j => inputs ((gs i).inputs.get j))
  | seq a b ia ib =>
    have left := ia inputs covered.1 (base := base) (fun j t ht hu => by
      simpa [row] using step (Fin.castAdd b.size j) t (by simpa [row] using ht) (by simpa [row] using hu))
    have right := ib left covered.2 (base := base+a.size)
      (fun j t ht hu => by simpa [row, Nat.add_assoc] using step (Fin.natAdd a.size j) t (by simpa [row] using ht) (by simpa [row] using hu))
    simpa [output, Net.depth, Nat.add_assoc] using right
  | fork a b ia ib =>
    have left := ia inputs covered.1 (base := base) (fun j t ht hu => by
      simpa [row] using step (Fin.castAdd b.size j) t (by simpa [row] using ht) (by simpa [row] using hu))
    have right := ib inputs covered.2 (base := base+a.size) (fun j t ht hu => by
      simpa [row, Nat.add_assoc] using step (Fin.natAdd a.size j) t (by simpa [row] using ht) (by simpa [row] using hu))
    exact Fin.addCases (fun i => by simp only [output, Fin.addCases_left, Net.depth]; have := left i; omega)
      (fun i => by simp only [output, Fin.addCases_right, Net.depth]; have := right i; omega)

end Threshold.Layout
