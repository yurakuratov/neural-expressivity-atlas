module

public import Research.LanguageFamilies.Gated

@[expose] public section

/-! A normalized gated delta write which copies one bit of a row to another
column, exactly after nearest-value rounding to the codes 0 and 1. -/
namespace NNExpressivity.Families.DeltaCopy
open NumericDelta
noncomputable section

def dec : Bool → ℝ
  | true => 1
  | false => 0

def enc (x : ℝ) : Bool := decide (1/2 ≤ x)

theorem dec_true : dec true = 1 := rfl

theorem dec_false : dec false = 0 := rfl

theorem enc_true {x : ℝ} (h : 1/2 ≤ x) : enc x = true := by
  unfold enc
  exact decide_eq_true h

theorem enc_false {x : ℝ} (h : x < 1/2) : enc x = false := by
  unfold enc
  exact decide_eq_false (not_le.mpr h)

theorem dec_injective : Function.Injective dec := by
  intro a b h
  cases a <;> cases b
  · rfl
  · rw [dec_true, dec_false] at h
    exact absurd h (by norm_num)
  · rw [dec_true, dec_false] at h
    exact absurd h (by norm_num)
  · rfl

theorem dec_minimizes (x : ℝ) (t : Bool) :
    (dec (enc x) - x)^2 ≤ (dec t - x)^2 := by
  by_cases h : 1/2 ≤ x
  · rw [enc_true h]
    cases t
    · rw [dec_true, dec_false]
      nlinarith
    · exact le_rfl
  · have h' : x < 1/2 := not_le.mp h
    rw [enc_false h']
    cases t
    · exact le_rfl
    · rw [dec_true, dec_false]
      nlinarith

variable {k : ℕ}

def instruction (α : ℝ) (s t : Fin k) : DeltaNet.Write (Fin k) (Fin 1) :=
  ⟨fun i => (if i = s then -3/5 else 0) + (if i = t then 4/5 else 0), fun _ => 1/8, α, 19/20⟩

theorem key_source (α : ℝ) {s t : Fin k} (hne : s ≠ t) :
    (instruction α s t).key s = -3/5 := by
  simp [instruction, hne]

theorem key_target (α : ℝ) {s t : Fin k} (hne : s ≠ t) :
    (instruction α s t).key t = 4/5 := by
  simp [instruction, hne.symm]

theorem key_other (α : ℝ) {s t i : Fin k} (his : i ≠ s) (hit : i ≠ t) :
    (instruction α s t).key i = 0 := by
  simp [instruction, his, hit]

/-- Pairing with the key is a sum of two singleton sums. -/
theorem key_read (y : Fin k → ℝ) (α : ℝ) (s t : Fin k) :
    ∑ i, y i * (instruction α s t).key i = -3/5 * y s + 4/5 * y t := by
  simp only [instruction, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem norm (α : ℝ) (s t : Fin k) (hne : s ≠ t) :
    squaredNorm (instruction α s t).key = 1 := by
  unfold squaredNorm
  simp only [pow_two]
  rw [key_read (instruction α s t).key α s t, key_source α hne, key_target α hne]
  norm_num

theorem step_apply (α : ℝ) (s t : Fin k) (y : Fin k → ℝ) (i : Fin k) :
    DeltaNet.step (fun (_ : Fin 1) j => y j) (instruction α s t) 0 i =
      α * y i + 19/20 * (1/8 - α * (-3/5 * y s + 4/5 * y t)) * (instruction α s t).key i := by
  have h : ∑ j, (α * y j) * (instruction α s t).key j =
      -3/5 * (α * y s) + 4/5 * (α * y t) := key_read (fun j => α * y j) α s t
  change α * y i + 19/20 * (1/8 - ∑ j, (α * y j) * (instruction α s t).key j) *
    (instruction α s t).key i = _
  rw [h]
  ring

theorem step_target (α : ℝ) {s t : Fin k} (hne : s ≠ t) (y : Fin k → ℝ) :
    DeltaNet.step (fun (_ : Fin 1) j => y j) (instruction α s t) 0 t =
      α * (57/125 * y s + 49/125 * y t) + 19/200 := by
  rw [step_apply α s t y t, key_target α hne]
  ring

theorem step_source (α : ℝ) {s t : Fin k} (hne : s ≠ t) (y : Fin k → ℝ) :
    DeltaNet.step (fun (_ : Fin 1) j => y j) (instruction α s t) 0 s =
      α * (329/500 * y s + 57/125 * y t) - 57/800 := by
  rw [step_apply α s t y s, key_source α hne]
  ring

theorem step_other (α : ℝ) {s t i : Fin k} (his : i ≠ s) (hit : i ≠ t) (y : Fin k → ℝ) :
    DeltaNet.step (fun (_ : Fin 1) j => y j) (instruction α s t) 0 i = α * y i := by
  rw [step_apply α s t y i, key_other α his hit]
  ring

theorem code_target {α : ℝ} (ha : 99/100 ≤ α) (ha' : α ≤ 1) (a b : Bool) :
    enc (α * (57/125 * dec a + 49/125 * dec b) + 19/200) = a := by
  cases a
  · apply enc_false
    cases b <;> simp only [dec_true, dec_false] <;> linarith
  · apply enc_true
    cases b <;> simp only [dec_true, dec_false] <;> linarith

theorem code_source {α : ℝ} (ha : 99/100 ≤ α) (ha' : α ≤ 1) (a b : Bool) :
    enc (α * (329/500 * dec a + 57/125 * dec b) - 57/800) = a := by
  cases a
  · apply enc_false
    cases b <;> simp only [dec_true, dec_false] <;> linarith
  · apply enc_true
    cases b <;> simp only [dec_true, dec_false] <;> linarith

theorem code_other {α : ℝ} (ha : 99/100 ≤ α) (a : Bool) : enc (α * dec a) = a := by
  cases a
  · apply enc_false
    rw [dec_false]
    linarith
  · apply enc_true
    rw [dec_true]
    linarith

/-- One rounded write copies bit s to column t and preserves all other bits. -/
theorem copy (α : ℝ) (ha : 99/100 ≤ α) (ha' : α ≤ 1) (s t : Fin k) (hne : s ≠ t)
    (x : Fin k → Bool) (i : Fin k) :
    enc (DeltaNet.step (fun (_ : Fin 1) j => dec (x j)) (instruction α s t) 0 i) =
    if i = t then x s else x i := by
  by_cases hit : i = t
  · rw [ite_eq_left hit, hit]
    have h := step_target α hne (fun j => dec (x j))
    exact Eq.trans (congrArg enc h) (code_target ha ha' (x s) (x t))
  · rw [ite_eq_right hit]
    by_cases his : i = s
    · rw [his]
      have h := step_source α hne (fun j => dec (x j))
      exact Eq.trans (congrArg enc h) (code_source ha ha' (x s) (x t))
    · have h := step_other α his hit (fun j => dec (x j))
      exact Eq.trans (congrArg enc h) (code_other ha (x i))

end
end NNExpressivity.Families.DeltaCopy
