import Std

/-!
# Parallel carries for iterated integer addition (Appendix A, Lemma 5)

Group the input bits into radix-`B` digits, with at most `B` summands.
The total of any one column then fits in two digits. Its high digit is routed
to the next column. Only a single carry bit per column remains, and all such
bits can be expressed independently by a disjunction of conjunctions.
-/
namespace IteratedAddition

def digit (B x t : Nat) := x / B ^ t % B
def column (B : Nat) (xs : List Nat) (t : Nat) := (xs.map (fun x => digit B x t)).sum
private def upper (B : Nat) (xs : List Nat) (t : Nat) := (xs.map (fun x => x / B ^ t)).sum

private theorem upper_split (B : Nat) (xs : List Nat) (t : Nat) :
    upper B xs t = column B xs t + B * upper B xs (t + 1) := by
  induction xs with
  | nil => simp [upper, column]
  | cons x xs ih =>
    change x / B ^ t + upper B xs t =
      digit B x t + column B xs t + B * (x / B ^ (t + 1) + upper B xs (t + 1))
    rw [ih, Nat.mul_add, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.mod_add_div (x / B ^ t) B
    unfold digit
    omega

private def serialCarry (B : Nat) (cols : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (cols t + serialCarry B cols t) / B

private theorem quotient (hB : 0 < B) (xs : List Nat) (t : Nat) :
    xs.sum / B ^ t = upper B xs t + serialCarry B (column B xs) t := by
  induction t with
  | zero => simp [upper, serialCarry]
  | succ t ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, upper_split B xs t]
    rw [show column B xs t + B * upper B xs (t + 1) + serialCarry B (column B xs) t =
      B * upper B xs (t + 1) + (column B xs t + serialCarry B (column B xs) t) by omega,
      Nat.mul_add_div hB]
    rfl

theorem column_le (hB : 0 < B) (xs : List Nat) (t : Nat) :
    column B xs t ≤ xs.length * (B - 1) := by
  induction xs with
  | nil => simp [column]
  | cons x xs ih =>
    change digit B x t + column B xs t ≤ (xs.length + 1) * (B - 1)
    have hd := Nat.mod_lt (x / B ^ t) hB
    unfold digit
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- High digit passed directly from the preceding column. -/
def previousHigh (B : Nat) (cols : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => cols t / B

def adjusted (B : Nat) (cols : Nat → Nat) (t : Nat) :=
  cols t % B + previousHigh B cols t

/-- A lower column generates a carry and every intervening column propagates it.
The quantifiers range only over the first `t` positions. -/
def Carry (B : Nat) (a : Nat → Nat) (t : Nat) : Prop :=
  ∃ i : Fin t, B ≤ a i ∧ ∀ j : Fin t, i.val < j.val → B ≤ a j + 1

instance (B : Nat) (a : Nat → Nat) (t : Nat) : Decidable (Carry B a t) :=
  decidable_of_iff ((List.finRange t).any (fun i => decide
    (B ≤ a i ∧ ∀ j : Fin t, i.val < j.val → B ≤ a j + 1)) = true)
    (by simp [Carry, List.finRange, List.mem_ofFn])

theorem carry_succ (B : Nat) (a : Nat → Nat) (t : Nat) :
    Carry B a (t + 1) ↔ B ≤ a t ∨ (B ≤ a t + 1 ∧ Carry B a t) := by
  constructor
  · rintro ⟨i, gen, prop⟩
    by_cases hi : i.val = t
    · exact Or.inl (hi ▸ gen)
    · have hit : i.val < t := by omega
      exact Or.inr ⟨prop ⟨t, by omega⟩ hit, ⟨⟨i.val, hit⟩, gen,
        fun j hj => prop ⟨j.val, by omega⟩ hj⟩⟩
  · rintro (gen | ⟨lastProp, i, gen, prop⟩)
    · exact ⟨⟨t, by omega⟩, gen, fun j hj => by have := j.isLt; dsimp at hj; omega⟩
    · refine ⟨⟨i.val, by omega⟩, gen, fun j hj => ?_⟩
      by_cases h : j.val = t
      · simpa [h] using lastProp
      · exact prop ⟨j.val, by omega⟩ hj

def carryBit (B : Nat) (a : Nat → Nat) (t : Nat) : Nat := if Carry B a t then 1 else 0

private theorem carryBit_le (B : Nat) (a : Nat → Nat) (t : Nat) : carryBit B a t ≤ 1 := by
  unfold carryBit; split <;> decide

private theorem carry_decomposition (hB : 0 < B) (cols : Nat → Nat)
    (small : ∀ t, cols t / B < B) (t : Nat) :
    serialCarry B cols t = previousHigh B cols t + carryBit B (adjusted B cols) t := by
  induction t with
  | zero =>
    have noCarry : ¬ Carry B (adjusted B cols) 0 := fun ⟨i, _⟩ => i.elim0
    simp [serialCarry, previousHigh, carryBit, noCarry]
  | succ t ih =>
    let a := adjusted B cols
    have high_lt : previousHigh B cols t < B := by
      cases t with
      | zero => exact hB
      | succ u => exact small u
    have adjBound : a t + carryBit B a t < B * 2 := by
      have := Nat.mod_lt (cols t) hB
      have := carryBit_le B a t
      change cols t % B + previousHigh B cols t + carryBit B a t < B * 2
      omega
    change (cols t + serialCarry B cols t) / B = cols t / B + carryBit B a (t + 1)
    rw [ih]
    have decomp : cols t + (previousHigh B cols t + carryBit B a t) =
        B * (cols t / B) + (a t + carryBit B a t) := by
      have := Nat.div_add_mod (cols t) B
      dsimp [a, adjusted]
      omega
    rw [decomp, Nat.mul_add_div hB]
    apply congrArg (cols t / B + ·)
    have upperBound := (Nat.div_lt_iff_lt_mul hB).mpr
      (show a t + carryBit B a t < 2 * B by omega)
    have lowerBound := Nat.le_div_iff_mul_le (x := 1) (y := a t + carryBit B a t) hB
    rw [Nat.one_mul] at lowerBound
    have test : B ≤ a t + carryBit B a t ↔ Carry B a (t + 1) := by
      rw [carry_succ]
      by_cases incoming : Carry B a t <;> simp [carryBit, incoming] <;> omega
    by_cases h : B ≤ a t + carryBit B a t
    · rw [show carryBit B a (t + 1) = 1 from ite_eq_left (test.mp h)]
      exact Nat.le_antisymm (by omega) (lowerBound.mpr h)
    · rw [show carryBit B a (t + 1) = 0 from ite_eq_right (fun c => h (test.mpr c))]
      exact Nat.div_eq_of_lt (by omega)

/-- An output digit using column totals and the parallel carry predicate. -/
def parallelDigit (B : Nat) (xs : List Nat) (t : Nat) :=
  let a := adjusted B (column B xs)
  (a t + carryBit B a t) % B

theorem parallelDigit_correct (hB : 0 < B) (xs : List Nat) (arity : xs.length ≤ B) (t : Nat) :
    parallelDigit B xs t = digit B xs.sum t := by
  have small (u : Nat) : column B xs u / B < B := by
    apply (Nat.div_lt_iff_lt_mul hB).mpr
    calc
      column B xs u ≤ xs.length * (B - 1) := column_le hB xs u
      _ ≤ B * (B - 1) := Nat.mul_le_mul_right _ arity
      _ < B * B := Nat.mul_lt_mul_of_pos_left (by omega) hB
  unfold digit
  rw [quotient hB, upper_split B xs t, carry_decomposition hB _ small]
  let cols := column B xs
  let a := adjusted B cols
  have hsplit := Nat.div_add_mod (cols t) B
  have rearrange : cols t + B * upper B xs (t + 1) + (previousHigh B cols t + carryBit B a t) =
      B * (cols t / B + upper B xs (t + 1)) + (a t + carryBit B a t) := by
    dsimp [a, adjusted]
    rw [Nat.mul_add]
    omega
  rw [rearrange, Nat.mul_add_mod]
  rfl

#print axioms parallelDigit_correct

end IteratedAddition
