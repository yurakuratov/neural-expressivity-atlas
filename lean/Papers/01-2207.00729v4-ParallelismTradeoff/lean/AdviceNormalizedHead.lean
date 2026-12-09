import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceEvaluator

/-! Binary similarity and a Boolean value coordinate in Definition 8.
Both reductions sum over every key, using Appendix A finite-precision
addition. A zero normalizer yields zero. -/
namespace Threshold.Prefix.AdviceGrid
open FloatAddition

/-- Score zero or one, with actual exponent zero. -/
def scoreFloat (b : Nat) (s : Bool) : GridFloat :=
  ⟨s.toNat,signedLimit (b+2)⟩

/-- Integer part of a nonnegative dyadic number, evaluated in its native
mantissa and exponent fields. -/
def unscale (E : Nat) (f : GridFloat) : Nat :=
  if f.exponentOffset≤E then f.mantissa.toNat/2^(E-f.exponentOffset)
  else f.mantissa.toNat*2^(f.exponentOffset-E)

theorem unscale_value (E : Nat) (f : GridFloat) :
    unscale E f=(FloatAddition.encode f).toNat/2^E := by
  let k := f.exponentOffset
  have val : (FloatAddition.encode f).toNat=f.mantissa.toNat*2^k := by
    cases h : f.mantissa with
    | ofNat a => unfold FloatAddition.encode; rw [h]; rfl
    | negSucc a =>
      have neg := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : Int.negSucc a≤0)
        (Int.natCast_nonneg (2^k))
      simp [FloatAddition.encode,h,k]; simpa [k] using neg
  rw [val]
  change (if k≤E then _ else _)=_
  split
  next h =>
    have eq : 2^E=2^k*2^(E-k) := by rw [←Nat.pow_add]; congr 1; omega
    change _=_/2^E
    rw [eq,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  next h =>
    have eq : 2^k=2^(k-E)*2^E := by rw [←Nat.pow_add]; congr 1; omega
    rw [eq,←Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

abbrev whole (b : Nat) := unscale (signedLimit (b+2))
theorem whole_value (b : Nat) (f : GridFloat) :
    whole b f=(FloatAddition.encode f).toNat/2^(signedLimit (b+2)) := unscale_value _ f

def normalizer (b : Nat) (xs : List α) (score : α → Bool) :=
  iteratedSum (b+2) (signedLimit (b+2)) (xs.map (fun j => scoreFloat b (score j)))

private theorem score_sum (xs : List α) (s : α → Bool) :
    ((xs.map (fun j => scoreFloat b (s j))).map FloatAddition.encode).sum =
      ((xs.countP s * 2^(signedLimit (b+2)) : Nat) : Int) := by
  induction xs with
  | nil => simp
  | cons j xs ih => cases h : s j <;>
      simp only [List.map_cons,List.sum_cons,ih,List.countP_cons,h] <;> simp [scoreFloat,FloatAddition.encode,Nat.add_mul,Int.add_comm]

theorem normalizer_encoded (xs : List α) (s : α → Bool) (fit : xs.length<2^b) :
    FloatAddition.encode (normalizer b xs s)=((xs.countP s*2^(signedLimit (b+2)) : Nat) : Int) := by
  have bound : xs.countP s<2^(b+2-1) := by
    have count := List.countP_le_length (p:=s) (l:=xs)
    rw [show b+2-1=b+1 by omega,Nat.pow_succ]; omega
  rw [normalizer,iteratedSum,score_sum,truncate_scaled_exact (by omega) bound (by omega)]

theorem normalizer_correct (xs : List α) (s : α → Bool) (fit : xs.length<2^b) :
    whole b (normalizer b xs s)=xs.countP s := by
  rw [whole_value,normalizer_encoded xs s fit]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

/-- Multiply the rounded normalized score by the projected Boolean value.
At both multiplications by a bit (mask and value), the operation is exact. -/
def normalizedHead (b : Nat) (xs : List α) (score value : α → Bool) : GridFloat :=
  let m := whole b (normalizer b xs score)
  iteratedSum (b+2) (signedLimit (b+2))
    (xs.map fun j => roundedBit b m (score j && value j))

private theorem masked_sum (xs : List α) (s v : α → Bool) :
    ((xs.map fun j => roundedBit b m (s j && v j)).map FloatAddition.encode).sum =
      ((((xs.filter s).map v).map (roundedBit b m)).map FloatAddition.encode).sum := by
  induction xs with
  | nil => rfl
  | cons j xs ih => cases h : s j <;> simp only [List.filter_cons,h,Bool.false_and,Bool.true_and,List.map_cons,List.sum_cons,ih] <;> simp [h,roundedBit,FloatAddition.encode] at * <;> first | exact ih | rfl

theorem normalizedHead_mean (N lo len : Nat) (v : Nat → Bool) :
    FloatAddition.encode (normalizedHead (bits N) (List.range N)
      (fun j => decide (lo≤j ∧ j<lo+len)) v)=mean N lo len v := by
  have fit : (List.range N).length<2^(bits N) := by simpa [bits] using (Nat.lt_log2_self (n:=N))
  unfold normalizedHead mean pooled
  rw [normalizer_correct _ _ fit]
  simp only [iteratedSum,masked_sum,keys,List.countP_eq_length_filter]

theorem normalizedHead_units (xs : List α) (s v : α → Bool) (fit : xs.length<2^b) :
    unscale (signedLimit (b+2)-b) (normalizedHead b xs s v) =
      (xs.filter s).countP v*(2^b/(xs.filter s).length) := by
  have pooledValue : FloatAddition.encode (normalizedHead b xs s v) =
      pooled b (xs.filter s).length ((xs.filter s).map v) := by
    unfold normalizedHead pooled
    rw [normalizer_correct _ _ fit]
    simp only [iteratedSum,masked_sum,List.countP_eq_length_filter]
  rw [unscale_value,pooledValue,pooled_exact (by simp),Threshold.Layout.count_true]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

#print axioms normalizer_correct
#print axioms normalizedHead_mean
end Threshold.Prefix.AdviceGrid
