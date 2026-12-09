module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
open Finset
noncomputable section
namespace Saturated.Rational

def prime (i : Nat) := Nat.nth Nat.Prime i

/-- Enough for O(log i)-bit denominators; no asymptotic inverse of π is required. -/
theorem prime_polynomial (i : Nat) : prime i ≤ (8*(i+1))^2 := by
  let a := 8*(i+1)
  have ha : 8 ≤ a := by dsimp [a]; omega
  have hN : 4 ≤ a^2 := by nlinarith
  have h := Chebyshev.pi_ge_of_four_le hN
  have pos : 0 < Real.log ((a^2 : Nat) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a^2))
  have lower := (div_le_iff₀ pos).mp h
  push_cast at lower
  rw [Real.log_pow] at lower
  have hl := Real.log_le_sub_one_of_pos (show 0 < (a:ℝ) by positivity)
  have half : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  by_contra! bad
  have c := Nat.monotone_primeCounting' (show a^2+1 ≤ prime i by exact bad)
  change (a^2).primeCounting ≤ (Nat.nth Nat.Prime i).primeCounting' at c
  rw [Nat.primeCounting'_nth_eq] at c
  have ai : (a:ℝ) = 8*((i:ℝ)+1) := by simp [a]
  have cr : ((a^2).primeCounting : ℝ) ≤ i := by exact_mod_cast c
  have e := mul_le_mul_of_nonneg_right cr (show 0 ≤ 2*Real.log (a:ℝ) by positivity)
  have e' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(i:ℝ) by positivity)
  have ab := mul_lt_mul_of_pos_left half (show 0 < (a:ℝ)^2 by positivity)
  rw [ai] at lower e e' ab
  norm_num at lower
  nlinarith

theorem prime_embedding_bits (i : Nat) : (prime i).size ≤ 2*(i.size+3)+1 := by
  have base : 8*(i+1) ≤ 2^(i.size+3) := by
    rw [pow_add]; have := Nat.lt_size_self i; omega
  have bound := (prime_polynomial i).trans (Nat.pow_le_pow_left base 2)
  rw [← pow_mul, Nat.mul_comm (i.size+3)] at bound
  apply Nat.size_le.mpr
  exact Nat.lt_of_le_of_lt bound (Nat.pow_lt_pow_succ (by decide))

private def p (j : Fin n) := prime j.val
private def weight (j : Fin n) := ∏ t ∈ (univ.erase j), p t
private def code (x : Fin n → Bool) : ℚ :=
  ∑ i, (x i).toNat / (p i : ℚ)

private theorem distinct_primes {i j : Fin n} (h : i ≠ j) : ¬p i ∣ p j := by
  intro divides
  have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mp divides
  exact h (Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq))

private theorem support (x : Fin n → Bool) (j : Fin n) :
    p j ∣ ∑ i, (x i).toNat * weight i ↔ x j = false := by
  have other : p j ∣ ∑ i ∈ univ.erase j, (x i).toNat * weight i := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p (mem_erase.mpr
      ⟨(ne_of_mem_erase hi).symm,mem_univ _⟩)) _
  have main : ¬ p j ∣ weight j := by
    intro hd
    obtain ⟨i,hi,div⟩ := ((Nat.prime_iff.mp (Nat.prime_nth_prime j.val)).dvd_finsetProd_iff p).mp hd
    exact distinct_primes (ne_of_mem_erase hi).symm div
  rw [← sum_erase_add _ _ (mem_univ j),Nat.dvd_add_right other]
  cases x j <;> simp [main]

private theorem clear_denominators (x : Fin n → Bool) :
    code x * (∏ i : Fin n, p i : Nat) = ((∑ i, (x i).toNat * weight i : Nat) : ℚ) := by
  unfold code
  rw [Finset.sum_mul,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have nz : (p i : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_nth_prime i.val).ne_zero
  have fact : weight i * p i = ∏ j : Fin n, p j := prod_erase_mul _ _ (mem_univ i)
  rw [← fact,Nat.cast_mul,Nat.cast_mul]
  field_simp

private theorem code_injective : Function.Injective (@code n) := by
  intro x y h
  have e := congrArg (fun t : ℚ => t*(∏ i : Fin n, p i : Nat)) h
  simp only [clear_denominators] at e
  have e' : (∑ i, (x i).toNat * weight i) = ∑ i, (y i).toNat * weight i := by exact_mod_cast e
  funext j
  have eq := (support x j).symm.trans (e' ▸ support y j)
  simpa using eq

/-- A fixed two-coordinate embedding. The second coordinate marks position one.
Its uniform average reveals 1/n, including for an all-zero word. -/
def embedding (bit : Bool) (i : Nat) : ℚ × ℚ :=
  (bit.toNat / (prime i : ℚ), if i=0 then 1 else 0)

def pooled (xs : List Bool) : ℚ × ℚ :=
  ((∑ i : Fin xs.length, (embedding (xs.get i) i.val).1) / xs.length,
   (∑ i : Fin xs.length, (embedding (xs.get i) i.val).2) / xs.length)

private theorem pooled_eq (xs : List Bool) (h : 0 < xs.length) :
    pooled xs = (code xs.get / xs.length, (1:ℚ) / xs.length) := by
  have marker : (∑ i : Fin xs.length, (if i.val=0 then (1:ℚ) else 0)) = 1 := by
    let first : Fin xs.length := ⟨0,h⟩
    simp only [show ∀ i : Fin xs.length, i.val=0 ↔ i=first from fun i => @Fin.ext_iff _ i first |>.symm]
    simp
  exact Prod.ext rfl (congrArg (fun u : ℚ => u/xs.length) marker)

theorem length_aware_injective : Function.Injective pooled := by
  intro x y eq
  have empty : (pooled []).2 = 0 := by simp [pooled]
  by_cases hx : x.length = 0
  · have xx := List.length_eq_zero_iff.mp hx
    subst x
    by_contra ne
    have pos : 0 < y.length := List.length_pos_iff.mpr (Ne.symm ne)
    have h := congrArg Prod.snd eq
    rw [pooled_eq y pos] at h
    rw [empty] at h
    change (0:ℚ) = 1 / y.length at h
    exact (ne_of_gt (by positivity : (0:ℚ)<1/y.length)) h.symm
  have hy : 0 < y.length := by
    by_contra! hh
    have yy := List.length_eq_zero_iff.mp (by omega : y.length=0)
    subst y
    rw [pooled_eq x (by omega)] at eq
    have h := congrArg Prod.snd eq
    rw [empty] at h
    change 1/(x.length:ℚ)=0 at h
    have xpos : 0 < (x.length:ℚ) := by exact_mod_cast (by omega : 0 < x.length)
    exact (ne_of_gt (by positivity : (0:ℚ) < 1/x.length)) h
  rw [pooled_eq x (by omega), pooled_eq y hy] at eq
  have len : x.length = y.length := by
    have h := congrArg Prod.snd eq
    simpa using h
  apply List.ext_get len
  intro j h1 h2
  let yy : Fin x.length → Bool := fun i => y.get (Fin.cast len i)
  have same : code x.get = code yy := by
    have h := congrArg Prod.fst eq
    have cast_code {n m : Nat} (e : n=m) (v : Fin m → Bool) : code (fun j => v (Fin.cast e j)) = code v := by subst m; rfl
    have cy : code yy = code y.get := cast_code len y.get
    change code x.get / x.length = code y.get / y.length at h
    rw [← cy] at h
    have hn : (x.length : ℚ) = y.length := by exact_mod_cast len
    rw [← hn] at h
    exact (div_left_inj₀ (by exact_mod_cast hx : (x.length:ℚ) ≠ 0)).mp h
  exact congrFun (code_injective same) ⟨j,h1⟩

/-- One exact rational average plus a two-valued local activation for every
language, including uncomputable languages. Empty input uses an explicit
decision convention. The affine classifier reads the Boolean-valued activation. -/
theorem rational_universality (L : List Bool → Prop) :
    (∀ i, (prime i).size ≤ 2*(i.size+3)+1) ∧
    ∃ activate : ℚ × ℚ → Bool, ∀ xs, activate (pooled xs) = true ↔ L xs := by
  classical
  refine ⟨prime_embedding_bits, fun v => decide (∃ w, pooled w = v ∧ L w),fun xs => ?_⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨w,e,hw⟩; exact length_aware_injective e ▸ hw
  · exact fun h => ⟨xs,rfl,h⟩

#print axioms prime_polynomial
#print axioms prime_embedding_bits
#print axioms length_aware_injective
#print axioms rational_universality
end Saturated.Rational
end
end
