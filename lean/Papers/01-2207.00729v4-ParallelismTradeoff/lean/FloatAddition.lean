import Std

/-!
# Appendix A, Definitions 13–15 and Lemma 4

Write `q = p/2`. All comparisons are in exact integer units of `2^Imin`, so
relative error is unchanged. An exponent offset `t` represents `Imin + t`.
The parameter `limit` is the largest signed field value and `Imin = -limit`.
This makes the printed bound and the signed-magnitude bit convention independently testable.
-/
namespace FloatAddition

structure GridFloat where
  mantissa : Int
  exponentOffset : Nat
  deriving Repr, DecidableEq

/-- Definition 13 in units of the least positive grid value. -/
def encode (x : GridFloat) : Int := x.mantissa * (2 ^ x.exponentOffset : Nat)

def signedSize (z : Int) : Nat := z.natAbs.log2 + 2

def dropBits (q : Nat) (z : Int) : Nat := signedSize z - q

/-- Right shift on sign and magnitude, discarding low magnitude bits. -/
def mantissa (q : Nat) (z : Int) : Int := z.tdiv ((2 ^ dropBits q z : Nat) : Int)

/-- Definition 14, including the paper's positive saturation on overflow. -/
def truncate (q limit : Nat) (z : Int) : GridFloat :=
  let m := mantissa q z
  let t := signedSize z - signedSize m
  if t ≤ 2 * limit then ⟨m, t⟩ else ⟨limit, 2 * limit⟩

/-- Definition 15 performs one truncation after the exact integer sum. -/
def iteratedSum (q limit : Nat) (xs : List GridFloat) : GridFloat :=
  truncate q limit (xs.map encode).sum

def maxGridValue (limit : Nat) : Nat := limit * 2 ^ (2 * limit)

/-- Cross-multiplied form of `|z - z'| ≤ 2^(2-q) |z|`, including zero. -/
def WithinError (q : Nat) (z z' : Int) : Prop :=
  (z - z').natAbs * 2 ^ q ≤ 4 * z.natAbs

/-- Literal numeric range from the printed appendix. The witness is positive,
so either arithmetic or magnitude right shift gives exactly the same result. -/
theorem printed_range_counterexample :
    let q := 4
    let limit := 2 ^ q - 1
    let x : GridFloat := ⟨8, 2 * limit⟩
    x.mantissa.natAbs ≤ limit ∧ x.exponentOffset ≤ 2 * limit ∧
    (encode x).natAbs ≤ maxGridValue limit ∧
    truncate q limit (encode x) = ⟨15, 30⟩ ∧
    ¬ WithinError q (encode x) (encode (truncate q limit (encode x))) := by
  have zbits : signedSize (8589934592 : Int) = 35 := by
    change (2 ^ 33 : Nat).log2 + 2 = 35
    rw [Nat.log2_two_pow]
  have mbits : signedSize (4 : Int) = 4 := by
    change (2 ^ 2 : Nat).log2 + 2 = 4
    rw [Nat.log2_two_pow]
  have output : truncate 4 15 8589934592 = ⟨15, 30⟩ := by
    simp only [truncate, mantissa, dropBits, zbits]
    change (if 35 - signedSize 4 ≤ 30 then _ else _) = _
    rw [mbits]
    decide
  change _ ∧ _ ∧ _ ∧ truncate 4 15 8589934592 = _ ∧
    ¬ WithinError 4 8589934592 (encode (truncate 4 15 8589934592))
  rw [output]
  unfold WithinError
  decide

/-- With one sign bit, the remaining `q-1` bits encode the magnitude. -/
def signedLimit (q : Nat) : Nat := 2 ^ (q - 1) - 1

theorem log2_div_pow {u d : Nat} (hu : u ≠ 0) (hd : d ≤ u.log2) :
    (u / 2 ^ d).log2 = u.log2 - d := by
  have base : 2 ^ d ≤ u := (Nat.le_log2 hu).mp hd
  have pos := Nat.pow_pos (by decide : 0 < 2) (n := d)
  have nz := Nat.ne_of_gt (Nat.div_pos base pos)
  apply Nat.le_antisymm
  · have upper : u / 2 ^ d < 2 ^ (u.log2 - d + 1) := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [← Nat.pow_add, show u.log2 - d + 1 + d = u.log2 + 1 by omega]
      exact Nat.lt_log2_self
    have := (Nat.log2_lt nz).mpr upper
    omega
  · apply (Nat.le_log2 nz).mpr
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel hd]
    exact Nat.log2_self_le hu

theorem exponent_offset {q : Nat} (hq : 2 ≤ q) (z : Int) :
    signedSize z - signedSize (mantissa q z) = dropBits q z := by
  by_cases hz : z = 0
  · simp [hz, signedSize, mantissa, dropBits, Nat.sub_eq_zero_of_le hq]
  have hu : z.natAbs ≠ 0 := by simpa using hz
  have hd : dropBits q z ≤ z.natAbs.log2 := by unfold dropBits signedSize; omega
  simp only [signedSize, mantissa, Int.natAbs_tdiv, Int.natAbs_natCast]
  change z.natAbs.log2 + 2 - ((z.natAbs / 2 ^ dropBits q z).log2 + 2) = dropBits q z
  rw [log2_div_pow hu hd]
  omega

private theorem drop_in_range {q : Nat} (hq : 2 ≤ q) {z : Int}
    (h : z.natAbs ≤ maxGridValue (signedLimit q)) :
    dropBits q z ≤ 2 * signedLimit q := by
  by_cases hz : z.natAbs = 0
  · simp [dropBits, signedSize, hz, Nat.sub_eq_zero_of_le hq]
  have hlim : signedLimit q < 2 ^ (q - 1) := by
    have := Nat.pow_pos (by decide : 0 < 2) (n := q - 1)
    unfold signedLimit
    omega
  have upper : z.natAbs < 2 ^ ((q - 1) + 2 * signedLimit q) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hlim (Nat.pow_pos (by decide) ..))
  have := (Nat.log2_lt hz).mpr upper
  unfold dropBits signedSize
  omega

private theorem truncation_error (q : Nat) (z : Int) :
    WithinError q z (encode ⟨mantissa q z, dropBits q z⟩) := by
  let d := dropBits q z
  change (z - z.tdiv ((2 ^ d : Nat) : Int) * ((2 ^ d : Nat) : Int)).natAbs * 2 ^ q ≤ _
  rw [Int.mul_comm (z.tdiv _), ← Int.tmod_def, Int.natAbs_tmod, Int.natAbs_natCast]
  by_cases hd : d = 0
  · simp [hd, Nat.mod_one]
  by_cases hz : z.natAbs = 0
  · simp [hz]
  · have sumExp : d + q = z.natAbs.log2 + 2 := by
      dsimp [d, dropBits, signedSize] at *
      omega
    have bound := Nat.mod_lt z.natAbs (Nat.pow_pos (by decide : 0 < 2) (n := d))
    calc
      _ ≤ 2 ^ d * 2 ^ q := Nat.mul_le_mul_right _ (Nat.le_of_lt bound)
      _ = 2 ^ z.natAbs.log2 * 4 := by rw [← Nat.pow_add, sumExp, Nat.pow_add]
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.log2_self_le hz)

/-- Both fields of the result fit even when the input overflows. -/
theorem truncate_fits {q : Nat} (hq : 2 ≤ q) (z : Int) :
    (truncate q (signedLimit q) z).mantissa.natAbs ≤ signedLimit q ∧
    (truncate q (signedLimit q) z).exponentOffset ≤ 2 * signedLimit q := by
  by_cases ht : signedSize z - signedSize (mantissa q z) ≤ 2 * signedLimit q
  · simp only [truncate, ite_eq_left ht]
    refine ⟨?_, ht⟩
    change (mantissa q z).natAbs ≤ signedLimit q
    simp only [mantissa, Int.natAbs_tdiv, Int.natAbs_natCast]
    change z.natAbs / 2 ^ dropBits q z ≤ 2 ^ (q - 1) - 1
    by_cases hz : z.natAbs = 0
    · simp [hz]
    have hd : dropBits q z ≤ z.natAbs.log2 := by unfold dropBits signedSize; omega
    have pos := Nat.pow_pos (by decide : 0 < 2) (n := dropBits q z)
    have hn := Nat.ne_of_gt (Nat.div_pos ((Nat.le_log2 hz).mp hd) pos)
    have logBound : (z.natAbs / 2 ^ dropBits q z).log2 < q - 1 := by
      rw [log2_div_pow hz hd]
      unfold dropBits signedSize
      omega
    have := (Nat.log2_lt hn).mp logBound
    omega
  · simp [truncate, ht]

/-- Lemma 4 for a signed-magnitude field of `q ≥ 2` bits, one of them the sign bit. -/
theorem lemma_four_signed_magnitude {q : Nat} (hq : 2 ≤ q) (x : GridFloat)
    (h : (encode x).natAbs ≤ maxGridValue (signedLimit q)) :
    WithinError q (encode x) (encode (truncate q (signedLimit q) (encode x))) := by
  simp only [truncate, exponent_offset hq, ite_eq_left (drop_in_range hq h)]
  exact truncation_error q (encode x)

/-- Definition 15's sum incurs only the final truncation error whenever in range.
The summands may have either sign and their exact sum may vanish. -/
theorem iteratedSum_error {q : Nat} (hq : 2 ≤ q) (xs : List GridFloat)
    (h : (xs.map encode).sum.natAbs ≤ maxGridValue (signedLimit q)) :
    WithinError q (xs.map encode).sum (encode (iteratedSum q (signedLimit q) xs)) := by
  simpa [iteratedSum, encode] using
    lemma_four_signed_magnitude hq ⟨(xs.map encode).sum, 0⟩ (by simpa [encode] using h)

#print axioms printed_range_counterexample
#print axioms lemma_four_signed_magnitude
#print axioms truncate_fits
#print axioms iteratedSum_error

end FloatAddition
