import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceNormalizedHead

/-! Compare signed floats using their compact fields. Exponent alignment only
constructs powers of two that fit the mantissa being divided. -/
namespace Threshold.Prefix.AdviceGrid
open FloatAddition (GridFloat)

def shiftQuot (n k : Nat) := if k≤n.log2 then n/2^k else 0

theorem shiftQuot_eq (n k : Nat) : shiftQuot n k=n/2^k := by
  unfold shiftQuot; split
  · rfl
  next h =>
    by_cases z : n=0
    · simp [z]
    · exact (Nat.div_eq_of_lt ((Nat.log2_lt z).mp (by omega))).symm

/-- In a guarded shift of a nonzero mantissa the divisor fits the mantissa. -/
theorem divisor_bound (h : k≤n.log2) : 2^k≤max 1 n := by
  by_cases z : n=0
  · simp_all
  · exact Nat.le_trans ((Nat.le_log2 z).mp h) (Nat.le_max_right ..)

def magnitudeLE (x a y b : Nat) :=
  if b≤a then decide (x≤shiftQuot y (a-b))
  else if x=0 then true else decide (shiftQuot (x-1) (b-a)<y)

theorem magnitudeLE_spec (x a y b : Nat) :
    magnitudeLE x a y b=decide (x*2^a≤y*2^b) := by
  unfold magnitudeLE
  split
  next h =>
    rw [decide_eq_decide,shiftQuot_eq,Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    conv => rhs; rw [show a=(a-b)+b by omega,Nat.pow_add,←Nat.mul_assoc,
      Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)]
  next h =>
    split
    next z => simp [z]
    next nz =>
      rw [decide_eq_decide,shiftQuot_eq,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      conv => rhs; rw [show b=(b-a)+a by omega,Nat.pow_add,←Nat.mul_assoc,
        Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)]
      omega

def floatLE (a b : GridFloat) :=
  if a.mantissa<0 then
    if b.mantissa<0 then magnitudeLE b.mantissa.natAbs b.exponentOffset a.mantissa.natAbs a.exponentOffset
    else true
  else if b.mantissa<0 then false
    else magnitudeLE a.mantissa.natAbs a.exponentOffset b.mantissa.natAbs b.exponentOffset

theorem floatLE_spec (a b : GridFloat) :
    floatLE a b=decide (FloatAddition.encode a≤FloatAddition.encode b) := by
  let A := (2^a.exponentOffset : Nat)
  let B := (2^b.exponentOffset : Nat)
  have pa : (0:Int)<A := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have pb : (0:Int)<B := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold floatLE FloatAddition.encode
  by_cases ha : a.mantissa<0 <;> by_cases hb : b.mantissa<0 <;>
    simp only [ha,hb,ite_true,ite_false,magnitudeLE_spec]
  · have lhs := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt ha)
    have rhs := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hb)
    rw [decide_eq_decide,←Int.ofNat_le,Int.natCast_mul,Int.natCast_mul,lhs,rhs,Int.neg_mul,Int.neg_mul,Int.neg_le_neg_iff]
  · have neg := Int.mul_neg_of_neg_of_pos ha pa
    have non := Int.mul_nonneg (Int.not_lt.mp hb) (Int.le_of_lt pb)
    exact (decide_eq_true (Int.le_trans (Int.le_of_lt neg) non)).symm
  · have non := Int.mul_nonneg (Int.not_lt.mp ha) (Int.le_of_lt pa)
    have neg := Int.mul_neg_of_neg_of_pos hb pb
    exact (decide_eq_false (Int.not_le.mpr (Int.lt_of_lt_of_le neg non))).symm
  · rw [decide_eq_decide,←Int.ofNat_le,Int.natCast_mul,Int.natCast_mul,Int.natAbs_of_nonneg (Int.not_lt.mp ha),
      Int.natAbs_of_nonneg (Int.not_lt.mp hb)]

theorem positive_iff (a : GridFloat) : 0<a.mantissa ↔ 0<FloatAddition.encode a := by
  have p : (0 : Int)<(2^a.exponentOffset : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  constructor
  · exact fun h => Int.mul_pos h p
  · intro h
    apply Classical.byContradiction; intro n
    have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp n) (Int.le_of_lt p)
    exact (Int.not_lt.mpr this) h

#print axioms floatLE_spec
end Threshold.Prefix.AdviceGrid
