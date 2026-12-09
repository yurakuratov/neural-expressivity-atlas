import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceNormalizedHead

/-! Two general-similarity heads for routing on an unpadded input.
A binary mask and a sentinel value recover an exact cardinality. A second
head projects a positional dyadic, whose leading bit identifies the first
selected key. Both use the Appendix A sum and compact signed fields. -/
namespace Threshold.Prefix.PositionAttention
open FloatAddition (GridFloat signedLimit)
open AdviceGrid (bits normalizer whole normalizer_correct)

/-- The squared length bound also separates adjacent reciprocal counts. -/
def precision (N : Nat) := 2*bits N+2
def gap (b : Nat) := b+1
def limit (b : Nat) := signedLimit (b+2)

theorem precision_bounds (N : Nat) :
    N*N<2^(precision N) ∧ N<2^(precision N) ∧
    precision N+gap (precision N)*N≤limit (precision N) := by
  let a := bits N
  let u := 2^a
  have hn : N<u := Nat.lt_log2_self
  have ha : a<u := Nat.lt_two_pow_self
  have up : 0<u := Nat.two_pow_pos _
  have sq : N*N<u*u := Nat.mul_lt_mul_of_lt_of_le hn (Nat.le_of_lt hn) up
  have fmt : 2^(precision N)=4*(u*u) := by
    simp only [precision,←show a=bits N from rfl,show 2*a+2=a+a+2 by omega,Nat.pow_add,u]
    omega
  have bound := Nat.mul_le_mul (show 2*a+3≤5*u by omega) (Nat.le_of_lt hn)
  have small := Nat.mul_le_mul_left u (show 1≤u from up)
  rw [Nat.mul_assoc 5] at bound
  have ext : limit (precision N)=8*(u*u)-1 := by
    rw [limit,signedLimit,show precision N+2-1=precision N+1 by omega,Nat.pow_succ,fmt]; omega
  rw [fmt,ext]
  change _ ∧ _ ∧ 2*a+2+(2*a+3)*N≤_
  omega

/-- Recover a count from the rounded contribution of one sentinel among
m selected keys. The precision is uniform over every m at this length. -/
theorem reciprocal_count (pos : 0<m) (fit : m≤N) :
    2^(precision N)/(2^(precision N)/m)=m := by
  let S := 2^(precision N)
  let u := S/m
  have sq := Nat.lt_of_le_of_lt (Nat.mul_le_mul fit fit) (precision_bounds N).1
  have large : m≤u := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_of_lt sq)
  have up : 0<u := Nat.lt_of_lt_of_le pos large
  have rem := Nat.mod_lt S pos
  have split := Nat.div_add_mod S m
  have lower : m≤S/u := (Nat.le_div_iff_mul_le up).mpr (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)
  have upper : S/u<m+1 := (Nat.div_lt_iff_lt_mul up).mpr (by
    rw [Nat.succ_mul]; change m*(S/m)+S%m=S at split; change S<m*(S/m)+u; omega)
  change S/u=m
  omega

/-- A positional value is 2^(-gap*j). Multiplying by the positive
rounded reciprocal has an exact mantissa and a representable exponent. -/
def contribution (b m j : Nat) : GridFloat :=
  ⟨(2^b/m : Nat),limit b-b-gap b*j⟩

def zero : GridFloat := ⟨0,0⟩

def positionalHead (b : Nat) (xs : List Nat) (score : Nat → Bool) : GridFloat :=
  let m := whole b (normalizer b xs score)
  FloatAddition.iteratedSum (b+2) (limit b)
    (xs.map fun j => if score j then contribution b m j else zero)

/-- The leading binary digit of a positive grid value can be read from its
two fields without expanding the exponent into an integer. -/
def firstPosition (b fallback : Nat) (f : GridFloat) :=
  if f.mantissa=0 then fallback
  else (limit b-(f.mantissa.natAbs.log2+f.exponentOffset))/gap b

private theorem leading_after_sum (b z : Nat) (hz : 0<z) (cap : z.log2≤limit b) :
    let f := FloatAddition.truncate (b+2) (limit b) (z : Int)
    f.mantissa≠0 ∧ f.mantissa.natAbs.log2+f.exponentOffset=z.log2 := by
  let shift := FloatAddition.dropBits (b+2) (z : Int)
  have low : shift≤z.log2 := by simp [shift,FloatAddition.dropBits,FloatAddition.signedSize]
  have dv : 0<z/2^shift := Nat.div_pos ((Nat.le_log2 (Nat.ne_of_gt hz)).mp low) (Nat.two_pow_pos _)
  dsimp only
  simp only [FloatAddition.truncate]; rw [FloatAddition.exponent_offset (by omega : 2≤b+2),
    ite_eq_left (show shift≤2*limit b by omega)]
  simp only [FloatAddition.mantissa,Int.natAbs_tdiv,Int.natAbs_natCast]
  change ((z : Int).tdiv (2^shift : Nat)≠0 ∧ (z/2^shift).log2+shift=z.log2)
  exact ⟨by intro eq; have := congrArg Int.natAbs eq; simp only [Int.natAbs_tdiv,Int.natAbs_natCast] at this; change z/2^shift=0 at this; omega,
    by rw [FloatAddition.log2_div_pow (Nat.ne_of_gt hz) low,Nat.sub_add_cancel low]⟩

private def units (b m j : Nat) := (2^b/m)*2^(limit b-b-gap b*j)

private theorem sum_units (b m : Nat) (xs : List Nat) (s : Nat → Bool) :
    ((xs.map fun j => if s j then contribution b m j else zero).map FloatAddition.encode).sum =
      (((xs.filter s).map (units b m)).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : s a <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,h,ite_true,ite_false,Bool.false_eq_true,
        ih,Int.natCast_add] <;> simp [zero,contribution,FloatAddition.encode,units]

private theorem sum_le (xs : List Nat) (f : Nat → Nat) (bound : ∀ j ∈ xs, f j≤v) :
    (xs.map f).sum≤xs.length*v := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*v)]
    exact Nat.add_le_add (bound j (by simp)) (ih (fun k h => bound k (by simp [h])))

private theorem member_le_sum (xs : List Nat) (h : j ∈ xs) : j≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons i xs ih => rcases List.mem_cons.mp h with rfl|mem <;> simp_all <;> omega

theorem first_selected (N : Nat) (xs : List Nat) (s : Nat → Bool)
    (len : xs.length≤N) (keys : ∀ j ∈ xs,j<N) (p : Nat) (hit : p ∈ xs.filter s)
    (least : ∀ j ∈ xs.filter s,p≤j) :
    firstPosition (precision N) N (positionalHead (precision N) xs s)=p := by
  let b := precision N
  let ys := xs.filter s
  let m := ys.length
  let U := 2^b/m
  let Z := (ys.map (units b m)).sum
  let exp := limit b-b-gap b*p
  have pos : 0<m := List.length_pos_of_mem hit
  have hi : m≤N := Nat.le_trans (List.length_filter_le ..) len
  have hp := keys p (List.mem_filter.mp hit).1
  have ⟨_,fits,space⟩ := precision_bounds N
  have off : b+gap b*p≤limit b := Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt hp)) _) space
  have up : 0<U := Nat.div_pos (Nat.le_trans hi (Nat.le_of_lt fits)) pos
  have low : 2^exp≤Z := by
    have elem := List.mem_map_of_mem (f:=units b m) hit
    have h := member_le_sum _ elem
    exact Nat.le_trans (by simpa [units,exp,U] using Nat.mul_le_mul_right (2^exp) up) h
  have high : Z≤2^(limit b-gap b*p) := by
    have bounds (j) (mem : j ∈ ys) : units b m j≤U*2^exp :=
      Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by decide)
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left (gap b) (least j mem)) _))
    have t := sum_le ys _ bounds
    have size : m*U≤2^b := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self .. 
    have scale := Nat.mul_le_mul_right (2^exp) size
    rw [←Nat.mul_assoc] at t
    rw [←Nat.pow_add,show b+exp=limit b-gap b*p by dsimp [exp]; omega] at scale
    exact Nat.le_trans t scale
  have nz : 0<Z := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) low
  have elo := (Nat.le_log2 (Nat.ne_of_gt nz)).mpr low
  have ehi : Z.log2≤limit b-gap b*p := by
    have h := (Nat.log2_lt (Nat.ne_of_gt nz)).mpr (Nat.lt_of_le_of_lt high (show 2^(limit b-gap b*p)<2^(limit b-gap b*p+1) by rw [Nat.pow_succ]; have := Nat.two_pow_pos (limit b-gap b*p); omega))
    omega
  have «meta» := leading_after_sum b Z nz (by omega)
  have count : xs.countP s=m := List.countP_eq_length_filter
  rw [positionalHead,normalizer_correct _ _ (Nat.lt_of_le_of_lt len fits),count,
    FloatAddition.iteratedSum,sum_units]
  change firstPosition b N (FloatAddition.truncate (b+2) (limit b) (Z : Int))=p
  rw [firstPosition,ite_eq_right «meta».1,«meta».2]
  have gp : 0<gap b := Nat.zero_lt_succ _
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul gp).mpr
    rw [Nat.succ_mul,Nat.mul_comm p]; dsimp [exp,gap] at elo ⊢; omega
  · apply (Nat.le_div_iff_mul_le gp).mpr; rw [Nat.mul_comm p]; omega

theorem first_empty (N : Nat) (xs : List Nat) (s : Nat → Bool)
    (empty : xs.filter s=[]) :
    firstPosition (precision N) N (positionalHead (precision N) xs s)=N := by
  rw [positionalHead,FloatAddition.iteratedSum,sum_units,empty]
  simp only [List.map_nil,List.sum_nil,Int.natCast_zero]
  simp [firstPosition,FloatAddition.truncate,FloatAddition.mantissa,FloatAddition.signedSize]

#print axioms first_selected
#print axioms reciprocal_count
end Threshold.Prefix.PositionAttention
