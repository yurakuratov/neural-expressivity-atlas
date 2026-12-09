import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.BoundaryAttention
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixSpace

/-! A bounded-field implementation of the nonnegative floating-point
division used by the assignment-window heads. The specification may form
an integer with exponentially many bits in the precision; the program
shifts only enough numerator bits to determine the returned mantissa. -/
namespace Threshold.Prefix.BoundaryAttention
open FloatAddition (GridFloat truncate)
open PositionAttention (limit compact compact_correct)
open Threshold.Layout (Shape)
open AdviceGrid.Local (sub div power boolIf leBit)
open PositionAttention.Local (FloatExpr truncateExpr truncate_expr_correct)

private theorem discard_low (b z k : Nat) (enough : 2^b≤z/2^k) :
    compact b (z/2^k) k=truncate (b+2) (limit b) (z : Int) := by
  let q := z/2^k
  have qpos : 0<q := Nat.lt_of_lt_of_le (Nat.two_pow_pos b) enough
  have prod : 2^k≤z := by simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp qpos
  have nz : z≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) prod)
  have kl := (Nat.le_log2 nz).2 prod
  have lq : q.log2=z.log2-k := FloatAddition.log2_div_pow nz kl
  have bq := (Nat.le_log2 (Nat.ne_of_gt qpos)).2 enough
  let d := z.log2-b
  have kd : k≤d := by change b≤q.log2 at bq; omega
  have ds : FloatAddition.dropBits (b+2) (z : Int)=d := by
    simp [FloatAddition.dropBits,FloatAddition.signedSize,d]
  rw [compact,ite_eq_right (Nat.ne_of_gt qpos)]
  change (if q.log2+k-b≤2*limit b then _ else _)=_
  rw [show q.log2+k-b=d by omega]; simp only [truncate]; rw [FloatAddition.exponent_offset (by omega),ds]
  split
  · congr 1
    change ((if d≤k then q*2^(k-d) else q/2^(d-k) : Nat) : Int)=_
    have eq : z/2^d=q/2^(d-k) := by
      rw [Nat.div_div_eq_div_mul,←Nat.pow_add, Nat.add_sub_of_le kd]
    change _=((z/2^(FloatAddition.dropBits (b+2) (z : Int)) : Nat) : Int)
    rw [ds,eq]
    by_cases e : d=k
    · simp [e]
    · rw [ite_eq_right (by omega)]
  · rfl

/-- Bounded numerator shift. The excess exponent is passed separately to
the same compact truncation used elsewhere in the evaluator. -/
def positiveQuotient (b a m s : Nat) :=
  let t := min s (b+1+m.log2)
  compact b (a*2^t/m) (s-t)

theorem positive_quotient (b a m s : Nat) :
    positiveQuotient b a m s=truncate (b+2) (limit b) ((a*2^s/m : Nat) : Int) := by
  unfold positiveQuotient
  by_cases h : s≤b+1+m.log2
  · simp [Nat.min_eq_left h,compact_correct]
  rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
  let t := b+1+m.log2
  let k := s-t
  have tk : t+k=s := Nat.add_sub_of_le (Nat.le_of_not_ge h)
  let z := a*2^s/m
  have eq : z/2^k=a*2^t/m := by
    dsimp only [z]
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm m,←Nat.div_div_eq_div_mul,←tk,Nat.pow_add,
      ←Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  by_cases bad : a=0 ∨ m=0
  · rcases bad with rfl|rfl <;> simp [compact_correct]
  have mpos : 0<m := by omega
  have large : 2^b*m≤a*2^t := by
    have u := Nat.lt_log2_self (n:=m)
    have major := Nat.mul_le_mul_left (2^b) (Nat.le_of_lt u)
    rw [←Nat.pow_add] at major
    have extra := Nat.mul_le_mul_right (2^t) (show 1≤a by omega)
    rw [Nat.one_mul] at extra
    exact Nat.le_trans (by simpa [t,Nat.add_assoc,Nat.add_comm 1] using major) extra
  change compact b (a*2^t/m) k=_
  rw [←eq]
  exact discard_low b z k (eq ▸ (Nat.le_div_iff_mul_le mpos).2 large)

def compactDivide (b a i m j : Nat) :=
  let off := i+limit b
  if j≤off then positiveQuotient b a m (off-j)
  else compact b (a/m/2^(j-off)) 0

theorem compact_divide (b a i m j : Nat) :
    compactDivide b a i m j=divide b ⟨a,i⟩ ⟨m,j⟩ := by
  have eq (u k : Nat) : (FloatAddition.encode ⟨(u : Int),k⟩).toNat=u*2^k := rfl
  rw [divide,eq,eq,Nat.mul_assoc,←Nat.pow_add]
  let off := i+limit b
  change compactDivide b a i m j=truncate _ _ ((a*2^off/(m*2^j) : Nat) : Int)
  dsimp only [compactDivide]
  split
  next h =>
    change j≤off at h
    rw [positive_quotient,show 2^off=2^(off-j)*2^j by rw [←Nat.pow_add,Nat.sub_add_cancel h],
      ←Nat.mul_assoc,Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  next h =>
    change ¬j≤off at h
    rw [compact_correct,Nat.pow_zero,Nat.mul_one,
      show 2^j=2^(j-off)*2^off by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)],
      ←Nat.mul_assoc,Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _),←Nat.div_div_eq_div_mul]

private def minimum (a b : Shape α) := boolIf (leBit a b) a b

private theorem choose (t u a b : Shape α) (v : α → Nat) :
    (boolIf (leBit t u) a b).value v=if t.value v≤u.value v then a.value v else b.value v := by
  rw [AdviceGrid.Local.boolIf_spec _ _ _ _ (AdviceGrid.Local.le_val t u)]; simp

/-- The formula has six inputs: precision, exponent limit, and the two
nonnegative significand/exponent pairs. Its powers have polynomial caps. -/
def quotientExpr (b E a i m j : Shape α) : FloatExpr α :=
  let off := i+E
  let s := sub off j
  let t := minimum s (b+1+m.log2)
  let numerator := a*power ((E+1)*(m+1)) t
  let small := div a m
  let q := boolIf (leBit j off) (div numerator m) (div small (power small (sub j off)))
  truncateExpr b q (sub s t) E

theorem quotient_expr (b E a i m j : Shape α) (v : α → Nat) (fmt : E.value v=limit (b.value v)) :
    (quotientExpr b E a i m j).value v=
      divide (b.value v) ⟨a.value v,i.value v⟩ ⟨m.value v,j.value v⟩ := by
  let B := b.value v
  let M := m.value v
  let A := a.value v
  let O := i.value v+limit B
  let J := j.value v
  let T := min (O-J) (B+1+M.log2)
  have capB : limit B+1=2^(B+1) := by
    simp only [limit,FloatAddition.signedLimit,show B+2-1=B+1 by omega]
    have := Nat.two_pow_pos (B+1); omega
  have capM : 2^M.log2≤M+1 := by
    by_cases h : M=0
    · simp [h]
    · exact Nat.le_succ_of_le (Nat.log2_self_le h)
  have room : 2^T≤(limit B+1)*(M+1) := by
    rw [capB]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_right ..))
      (by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ capM)
  have minVal (x y : Shape α) : (minimum x y).value v=min (x.value v) (y.value v) := by
    rw [minimum,choose]; split <;> omega
  rw [←compact_divide,quotientExpr,truncate_expr_correct _ _ _ _ _ fmt,choose]
  simp only [minVal,Shape.value_add,Shape.value_mul,fmt,
    show ∀ p q : Shape α,(sub p q).value v=p.value v-q.value v from fun _ _ => rfl,
    show ∀ p q : Shape α,(div p q).value v=p.value v/q.value v from fun _ _ => rfl,
    show ∀ p : Shape α,p.log2.value v=(p.value v).log2 from fun _ => rfl,
    show ∀ p q : Shape α,(power p q).value v=SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower (p.value v) (q.value v) from fun _ _ => rfl]
  let cp := SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower
  change compact B (if J≤O then A*cp ((limit B+1)*(M+1)) T/M else A/M/cp (A/M) (J-O))
    (O-J-T)=compactDivide B A (i.value v) M J
  dsimp only [compactDivide]
  by_cases h : J≤O
  · simp only [h,ite_eq_left,cp,SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower,room,
      ←show O=i.value v+limit B from rfl,positiveQuotient,T]
  · have ht : O-J=0 := by omega
    simp only [←show O=i.value v+limit B from rfl,h,ite_false,ht,Nat.zero_sub]
    unfold cp SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower
    split <;> simp_all [Nat.div_eq_of_lt]

def divideFields := quotientExpr (.var (0 : Fin 6)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def divisionProgram (exponent : Bool) := if exponent then divideFields.exponent else divideFields.magnitude

def divisionInputs (N : Nat) (x y : GridFloat) : Fin 6 → Nat :=
  fun k => [PositionAttention.precision N,limit (PositionAttention.precision N),x.mantissa.toNat,x.exponentOffset,
    y.mantissa.toNat,y.exponentOffset][k.val]!

theorem division_machine (exponent : Bool) : ∃ K, ∀ N (x y : GridFloat),
    AdviceGrid.FitsFormat (PositionAttention.precision N) x →
    AdviceGrid.FitsFormat (PositionAttention.precision N) y →
    0≤x.mantissa → 0≤y.mantissa →
    let z := divide (PositionAttention.precision N) x y
    Routing.Programs.FieldRun (divisionProgram exponent) (divisionInputs N x y)
      (if exponent then z.exponentOffset else z.mantissa.toNat) (K*(N.log2+2)) := by
  obtain ⟨K,execute⟩ := PositionAttention.Local.local_program (divisionProgram exponent) Routing.Programs.field_poly
  refine ⟨K,?_⟩
  intro N x y hx hy px py z
  let v := divisionInputs N x y
  have value := quotient_expr (.var (0 : Fin 6)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) v rfl
  change divideFields.value v=divide _ ⟨(x.mantissa.toNat : Int),x.exponentOffset⟩
    ⟨(y.mantissa.toNat : Int),y.exponentOffset⟩ at value
  rw [Int.toNat_of_nonneg px,Int.toNat_of_nonneg py] at value
  have val : (divisionProgram exponent).value v=(if exponent then z.exponentOffset else z.mantissa.toNat) := by
    cases exponent
    · exact congrArg (fun f : GridFloat => f.mantissa.toNat) value
    · exact congrArg GridFloat.exponentOffset value
  rw [←val]
  apply execute N
  obtain ⟨_,fb,fl⟩ := Routing.Programs.small N
  have fx := Routing.Programs.fields hx
  have fy := Routing.Programs.fields hy
  intro k
  let nums := [PositionAttention.precision N,limit (PositionAttention.precision N),x.mantissa.toNat,
    x.exponentOffset,y.mantissa.toNat,y.exponentOffset]
  have h : k.val<nums.length := k.isLt
  change nums[k.val]!≤_
  rw [getElem!_pos nums k.val h]
  have mem := List.getElem_mem h
  simp only [nums,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h <;> rw [h] <;> omega

#print axioms division_machine

#print axioms compact_divide
end Threshold.Prefix.BoundaryAttention
