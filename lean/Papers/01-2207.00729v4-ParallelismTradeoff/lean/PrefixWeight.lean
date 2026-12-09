import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DepthOneSpace

/-! A single rule for normalized weights suffices across the two-layer
evaluator. It retains b fractional bits for ordinary weights and keeps a
floating representation below the least positive fixed-point weight. -/
namespace Threshold.Prefix.BoundaryAttention
open FloatAddition (GridFloat truncate)
open PositionAttention (limit precision)
open AdviceGrid (unscale scoreFloat)
open Routing (unitsAt)
open Threshold.Layout (Shape)
open PointerPrograms (whenLE minimum value_le value_sub value_power)
open AdviceGrid.Local (div sub power)
open SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic (cappedPower)

private theorem units_truncate (b z : Nat) (bound : z≤2^(limit b)) :
    unitsAt b (truncate (b+2) (limit b) (z : Int))=z/2^(limit b-b) := by
  let E := limit b
  let d := FloatAddition.dropBits (b+2) (z : Int)
  have high : z.log2≤E := by
    by_cases h : z=0
    · simp [h]
    · have upper := Nat.lt_of_le_of_lt bound ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 (Nat.lt_succ_self E))
      have := (Nat.log2_lt h).2 upper
      omega
  have dlim : d≤E-b := by
    simp only [d,FloatAddition.dropBits,FloatAddition.signedSize,Int.natAbs_natCast]; omega
  simp only [unitsAt,truncate]; rw [FloatAddition.exponent_offset (by omega)]
  change unscale (E-b) (if d≤2*E then _ else _)=_
  rw [ite_eq_left (by omega)]
  change (if d≤E-b then (z/2^d)/2^(E-b-d) else _)=_
  rw [ite_eq_left dlim,Nat.div_div_eq_div_mul,←Nat.pow_add,Nat.add_sub_of_le dlim]

theorem binary_weight (xs : List α) (s : α → Bool) (fit : xs.length<2^b) (chosen : Bool) :
    FloatAddition.encode (normalizedWeight b (scoreFloat b chosen) (AdviceGrid.normalizer b xs s))=
      FloatAddition.encode (roundedBit b (xs.countP s) chosen) := by
  let E := limit b
  let m := xs.countP s
  have zn := AdviceGrid.normalizer_encoded xs s fit
  have denom : (FloatAddition.encode (AdviceGrid.normalizer b xs s)).toNat=m*2^E := by rw [zn]; rfl
  have fine : divide b (scoreFloat b chosen) (AdviceGrid.normalizer b xs s)=
      truncate (b+2) E ((chosen.toNat*2^E/m : Nat) : Int) := by
    unfold divide; rw [denom]
    change truncate _ _ ((((chosen.toNat*2^E)*2^E)/(m*2^E) : Nat) : Int)=_
    rw [Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  have cap := (roundedBit_fits b 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at cap
  change 2^b≤E at cap
  have be : b≤E := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) cap
  have zero : FloatAddition.encode (truncate (b+2) E 0)=0 := unit_exact b 0 (Nat.two_pow_pos _)
  unfold normalizedWeight; rw [fine]
  cases chosen with
  | false =>
    simp only [Bool.toNat_false,Nat.zero_mul,Nat.zero_div,Int.natCast_zero]
    rw [small_weight b (truncate (b+2) E 0) (by rw [zero]; decide),zero]; simp [roundedBit,FloatAddition.encode]
  | true =>
    simp only [Bool.toNat_true,Nat.one_mul]
    by_cases none : m=0
    · simp only [none,Nat.div_zero,Int.natCast_zero]
      rw [small_weight b (truncate (b+2) E 0) (by rw [zero]; decide),zero]
      change _=FloatAddition.encode (roundedBit b m true); simp [none,roundedBit,FloatAddition.encode]
    have pos := Nat.div_pos (Nat.le_of_lt (Nat.lt_of_le_of_lt (List.countP_le_length ..) fit) : m≤2^b)
      (Nat.pos_of_ne_zero none)
    have unit : unitsAt b (truncate (b+2) E ((2^E/m : Nat) : Int))=2^b/m := by
      rw [units_truncate b _ (Nat.div_le_self ..),Nat.div_div_eq_div_mul,Nat.mul_comm m,
        ←Nat.div_div_eq_div_mul,show 2^E=2^b*2^(E-b) by rw [←Nat.pow_add,Nat.add_sub_of_le be],
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [roundWeight,unit,ite_eq_right (Nat.ne_of_gt pos),Nat.min_eq_left (show 2^b/m≤limit b from Nat.le_trans (Nat.div_le_self ..) cap)]
    rfl

/-- Cap the extracted fixed-point unit count before shifting left. Even a
malformed exponent cannot require a large work tape in this conversion. -/
def unitsExpr (b E m off : Shape α) :=
  let fixed := sub E b
  let fac := power E (sub off fixed)
  whenLE off fixed (minimum E (div m (power m (sub fixed off))))
    (.ifZero m 0 (.ifZero fac E (minimum E (m*fac))))

theorem units_expr (b E m off : Shape α) (v : α → Nat) (fmt : E.value v=limit (b.value v)) :
    (unitsExpr b E m off).value v=min (limit (b.value v)) (unitsAt (b.value v) ⟨m.value v,off.value v⟩) := by
  let M := m.value v
  let L := limit (b.value v)
  let t := off.value v
  let s := L-b.value v
  have branch (i x y : Shape α) : (Shape.ifZero i x y).value v=(if i.value v=0 then x.value v else y.value v) := rfl
  rw [unitsExpr,value_le]
  rw [branch m,branch (power E _)]
  simp only [PointerPrograms.value_min,Shape.value_mul,value_sub,value_power,PointerPrograms.value_div,fmt]
  change (if t≤s then min L (M/cappedPower M (s-t)) else
    (if M=0 then 0 else if cappedPower L (t-s)=0 then L else min L (M*cappedPower L (t-s))))=
      min L (if t≤s then M/2^(s-t) else M*2^(t-s))
  by_cases h : t≤s
  · simp only [h,ite_true,cappedPower]; split <;> simp_all [Nat.div_eq_of_lt]
  · simp only [h,ite_false,cappedPower]
    by_cases z : M=0
    · simp [z]
    rw [ite_eq_right z]
    split
    next fit => simp []
    next bad =>
      have big := Nat.mul_le_mul_right (2^(t-s)) (show 1≤M by omega)
      simp only [Nat.one_mul] at big
      simp [Nat.min_eq_left (by omega : L≤M*2^(t-s))]

#print axioms binary_weight
#print axioms units_expr
end Threshold.Prefix.BoundaryAttention
