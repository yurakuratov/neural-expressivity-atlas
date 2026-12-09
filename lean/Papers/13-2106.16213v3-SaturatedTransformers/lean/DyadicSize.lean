import Papers.«13-2106.16213v3-SaturatedTransformers».lean.SaturatedMajority
import Core.LegacyRat

namespace Saturated

def bits (n : Nat) := n.log2 + 1

def pairSize (p : Int) (q : Nat) := 2 * max (bits p.natAbs) (bits q) + 1

def Dyadic.size (x : Dyadic) := pairSize x.numerator x.denominator

variable {x : Dyadic} {xs : List Dyadic}

def maxPlaces : List Dyadic → Nat
  | [] => 0
  | x::xs => max x.places (maxPlaces xs)

def aligned (k : Nat) (x : Dyadic) : Int := x.numerator * ((2^(k-x.places) : Nat) : Int)

def dyadicSum (xs : List Dyadic) : Dyadic :=
  ⟨(xs.map (aligned (maxPlaces xs))).sum, maxPlaces xs⟩

/-- Alignment preserves the signed fraction by cross multiplication. -/
theorem aligned_exact (h : x.places ≤ k) :
    aligned k x * x.denominator = x.numerator * ((2^k : Nat) : Int) := by
  simp only [aligned,Dyadic.denominator,Int.mul_assoc, ← Int.natCast_mul,
    ← Nat.pow_add, Nat.sub_add_cancel h]

private theorem field_bounds (h : x.size ≤ z) :
    x.numerator.natAbs < 2^z ∧ x.places + 1 ≤ z := by
  unfold Dyadic.size pairSize bits Dyadic.denominator at h
  rw [Nat.log2_two_pow] at h
  have b : x.numerator.natAbs.log2 + 1 ≤ z := by omega
  exact ⟨Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) b), by omega⟩

private theorem places_bound (h : ∀ x ∈ xs, x.size ≤ z) : maxPlaces xs ≤ z := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨Nat.le_of_succ_le (field_bounds (h x (by simp))).2,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem aligned_bound (hk : k ≤ z) (h : x.size ≤ z) :
    (aligned k x).natAbs ≤ 2^(z+z) := by
  rw [aligned,Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_of_lt (field_bounds h).1)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem sum_bound (hk : k ≤ z) (h : ∀ x ∈ xs, x.size ≤ z) :
    ((xs.map (aligned k)).sum).natAbs ≤ xs.length * 2^(z+z) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Nat.add_comm (_ * _)]
    exact Nat.add_le_add (aligned_bound hk (h x (by simp))) (ih fun y hy => h y (by simp [hy]))

theorem dyadic_sum_size (xs : List Dyadic) (h : ∀ x ∈ xs, x.size ≤ z) :
    (dyadicSum xs).size ≤ 4*z + 2*xs.length.log2 + 3 := by
  have hk := places_bound h
  have bound := sum_bound hk h
  have lt : ((xs.map (aligned (maxPlaces xs))).sum).natAbs < 2^(xs.length.log2+1+(z+z)) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _))
  let p := ((xs.map (aligned (maxPlaces xs))).sum).natAbs
  have num : p.log2 ≤ xs.length.log2 + (z+z) := by
    by_cases zero : p = 0
    · simp [zero,Nat.log2_zero]
    · have := (Nat.log2_lt zero).2 lt
      omega
  have den : (2^(maxPlaces xs)).log2 = maxPlaces xs := Nat.log2_two_pow
  change 2 * max (p.log2+1) ((2^maxPlaces xs).log2+1) + 1 ≤ _
  rw [den]
  omega

theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases zero : a = 0
  · simp [zero,Nat.log2_zero]
  · exact (Nat.le_log2 (by omega : b ≠ 0)).2 (Nat.le_trans (Nat.log2_self_le zero) h)

private theorem reduced_bounds (p : Int) (q : Nat) (hq : q ≠ 0) :
    (Std.Internal.mkRat p q).num.natAbs ≤ p.natAbs ∧ (Std.Internal.mkRat p q).den ≤ q := by
  simp only [Std.Internal.mkRat,beq_iff_eq,ite_eq_right hq,Std.Internal.Rat.normalize]
  split
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact ⟨Int.natAbs_tdiv_le_natAbs ..,Nat.div_le_self ..⟩

/-- Lemma 1 with a single universal c = 2, including the reduced fraction.
The integer logarithm rounds down. Inputs store the denominator itself. -/
theorem lemma_one_dyadic_sum (xs : List Dyadic) (hn : xs ≠ []) (h : ∀ x ∈ xs, x.size ≤ z) :
    let s := dyadicSum xs
    let reduced := Std.Internal.mkRat s.numerator s.denominator
    pairSize reduced.num reduced.den ≤ 4*2*z + 2*xs.length.log2 + 1 := by
  let s := dyadicSum xs
  obtain ⟨a,b⟩ := reduced_bounds s.numerator s.denominator (Nat.ne_of_gt (Nat.two_pow_pos _))
  have smaller : pairSize (Std.Internal.mkRat s.numerator s.denominator).num
      (Std.Internal.mkRat s.numerator s.denominator).den ≤ s.size := by
    simp only [Dyadic.size, pairSize, bits]
    have a' := log_mono a
    have b' := log_mono b
    omega
  have raw := dyadic_sum_size xs h
  have hz : 0 < z := by
    cases xs with
    | nil => contradiction
    | cons x xs => have := (field_bounds (h x (by simp))).2; omega
  exact Nat.le_trans smaller (by change (dyadicSum xs).size ≤ _; omega)

#print axioms aligned_exact
#print axioms dyadic_sum_size
#print axioms lemma_one_dyadic_sum
end Saturated
