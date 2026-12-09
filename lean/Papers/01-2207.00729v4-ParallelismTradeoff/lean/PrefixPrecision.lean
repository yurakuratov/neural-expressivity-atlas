import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixEvaluator
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PolynomialAdvice

/-! Resource bounds and compact field arithmetic for the prefix evaluator.
Positions are projected as decaying dyadic values. Integer descriptors are
multiplied and rounded using just their significands and exponent offsets. -/
namespace Threshold.Prefix.PositionAttention
open FloatAddition (GridFloat signedLimit encode)
open AdviceGrid (FitsFormat bits)

def positionValue (b j : Nat) : GridFloat := ⟨1,limit b-gap b*j⟩

theorem position_product (N m j : Nat) (hj : j<N) :
    let b := precision N
    let p := positionValue b j
    let u := roundedBit b m true
    let y := contribution b m j
    FitsFormat b p ∧ FitsFormat b y ∧
      y.mantissa=u.mantissa*p.mantissa ∧
      y.exponentOffset+limit b=u.exponentOffset+p.exponentOffset := by
  intro b p u y
  have room := (precision_bounds N).2.2
  have bound := Nat.mul_le_mul_left (gap b) (Nat.le_of_lt hj)
  change b+gap b*N≤limit b at room
  have enough : b+gap b*j≤limit b := by omega
  have unit := (roundedBit_fits b m true).1
  have one : 1≤limit b := by
    have h := (roundedBit_fits b 1 true).1
    simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at h
    exact Nat.le_trans (Nat.two_pow_pos b) h
  change (Int.natAbs 1≤limit b ∧ limit b-gap b*j≤2*limit b) ∧
    ((Int.ofNat (2^b/m)).natAbs≤limit b ∧ limit b-b-gap b*j≤2*limit b) ∧ _ ∧ _
  exact ⟨⟨one,by omega⟩,⟨unit,by omega⟩,by simp [y,u,p,contribution,roundedBit,positionValue],
    by change limit b-b-gap b*j+limit b=limit b-b+(limit b-gap b*j); omega⟩

theorem limit_polynomial (N : Nat) : limit (precision N)≤32*((N+1)*(N+1)) := by
  have pow : 2^N.log2≤N+1 := by
    by_cases z : N=0
    · simp [z]
    · exact Nat.le_succ_of_le (Nat.log2_self_le z)
  have h := Nat.mul_le_mul pow pow
  have eq : precision N+2-1=N.log2+N.log2+5 := by unfold precision bits; omega
  simp only [limit,signedLimit,eq,Nat.pow_add]
  omega

theorem log_scaled (a k : Nat) (p : 0<a) : (a*2^k).log2=a.log2+k := by
  have nz := Nat.ne_of_gt (Nat.mul_pos p (Nat.two_pow_pos k))
  have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=a)) (Nat.two_pow_pos k)
  have lo := Nat.mul_le_mul_right (2^k) (Nat.log2_self_le (Nat.ne_of_gt p))
  rw [←Nat.pow_add,show a.log2+1+k=a.log2+k+1 by omega] at hi
  rw [←Nat.pow_add] at lo
  have := (Nat.log2_lt nz).mpr hi
  have := (Nat.le_log2 nz).mpr lo
  omega

/-- The same canonical pair of fields as Appendix A truncation of a·2^off.
The large integer a·2^off never occurs as a local intermediate here. -/
def compact (b a off : Nat) : GridFloat :=
  if a=0 then zero else
  let drop := a.log2+off-b
  let mant := if drop≤off then a*2^(off-drop) else a/2^(drop-off)
  if drop≤2*limit b then ⟨mant,drop⟩ else ⟨limit b,2*limit b⟩

theorem compact_correct (b a off : Nat) :
    compact b a off=FloatAddition.truncate (b+2) (limit b) ((a*2^off : Nat) : Int) := by
  by_cases z : a=0
  · simp [compact,z,zero,FloatAddition.truncate,FloatAddition.mantissa,FloatAddition.signedSize]
  let d := a.log2+off-b
  have drop : FloatAddition.dropBits (b+2) ((a*2^off : Nat) : Int)=d := by
    simp only [FloatAddition.dropBits,FloatAddition.signedSize,Int.natAbs_natCast,log_scaled a off (Nat.pos_of_ne_zero z)]
    omega
  simp only [FloatAddition.truncate]; rw [FloatAddition.exponent_offset (by omega : 2≤b+2),drop]
  unfold compact; rw [ite_eq_right z]
  dsimp only
  split
  next valid =>
    unfold FloatAddition.mantissa; rw [drop]
    apply congrArg (fun m : Int => GridFloat.mk m d)
    change ((if d≤off then a*2^(off-d) else a/2^(d-off) : Nat) : Int)=_
    by_cases h : d≤off
    · simp only [ite_eq_left h]
      change ((a*2^(off-d) : Nat) : Int)=((a*2^off)/2^d : Nat)
      rw [show 2^off=2^(off-d)*2^d by rw [←Nat.pow_add,Nat.sub_add_cancel h],
        ←Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · simp only [ite_eq_right h]
      change ((a/2^(d-off) : Nat) : Int)=((a*2^off)/2^d : Nat)
      rw [show 2^d=2^off*2^(d-off) by rw [←Nat.pow_add]; congr 1; omega,
        ←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  next invalid => rfl

theorem compact_weight (b m v : Nat) :
    compact b ((2^b/m)*v) (limit b-b) = weighted b m v := compact_correct .. 

theorem shift_bounds (b a off : Nat) :
    let d := a.log2+off-b
    off-d≤b ∧ d-off≤a.log2 := by dsimp only; omega

/-- The only variable powers used while aligning a nonzero mantissa are
bounded by the format unit or the original mantissa. -/
theorem alignment_space (b a off : Nat) (nz : a≠0) :
    let d := a.log2+off-b
    2^(off-d)≤2^b ∧ 2^(d-off)≤a := by
  have ⟨lo,hi⟩ := shift_bounds b a off
  exact ⟨Nat.pow_le_pow_right (by decide) lo,(Nat.le_log2 nz).mp hi⟩

#print axioms position_product
#print axioms compact_weight
#print axioms alignment_space
end Threshold.Prefix.PositionAttention
