import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixPrecision

/-! A general-similarity attention head for an assignment at a variable
offset. Large control scores determine the normalizer. Scores on the other
keys lie on the smallest positive grid. Exact division followed by
truncation gives a zero/one grid unit at an integer threshold. -/
namespace Threshold.Prefix.BoundaryAttention
open FloatAddition (GridFloat truncate iteratedSum dropBits)
open PositionAttention (limit)

theorem discard_tail (b D r : Nat) (pos : 0<D) (fit : D<2^(b+1))
    (tiny : r<2^(limit b-b)) :
    FloatAddition.encode (truncate (b+2) (limit b) ((D*2^(limit b)+r : Nat) : Int))=((D*2^(limit b) : Nat) : Int) := by
  let E := limit b
  let z := D*2^E+r
  let shift := dropBits (b+2) (z : Int)
  have power := Nat.two_pow_pos E
  have small : r<2^E := Nat.lt_of_lt_of_le tiny (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have low : 2^E≤z := by
    have := Nat.mul_le_mul_right (2^E) pos
    dsimp [z]; omega
  have upper : z<2^(b+1+E) := by
    have large := Nat.mul_le_mul_right (2^E) (show D+1≤2^(b+1) by omega)
    rw [Nat.succ_mul] at large
    rw [Nat.pow_add]; dsimp [z]; omega
  have nz : z≠0 := by omega
  have a := (Nat.le_log2 nz).mpr low
  have c := (Nat.log2_lt nz).mpr upper
  have sh : E-b≤shift ∧ shift≤E := by
    simp only [shift,FloatAddition.dropBits,FloatAddition.signedSize,Int.natAbs_natCast]; omega
  have rem : r<2^shift := Nat.lt_of_lt_of_le tiny (Nat.pow_le_pow_right (by decide) sh.1)
  let v := D*2^(E-shift)
  have factors : D*2^E=v*2^shift := by simp only [v,Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel sh.2]
  have quot : z/2^shift=v := by
    apply Nat.div_eq_of_lt_le
    · dsimp [z]; rw [factors]; omega
    · dsimp [z]; rw [factors,Nat.succ_mul]; omega
  change FloatAddition.encode (truncate (b+2) E (z : Int))=((D*2^E : Nat) : Int)
  simp only [truncate]; rw [FloatAddition.exponent_offset (by omega : 2≤b+2)]
  change FloatAddition.encode (if shift≤2*E then _ else _)=_
  rw [ite_eq_left (by omega)]
  change ((z/2^shift*2^shift : Nat) : Int)=_
  rw [quot,←factors]

inductive Key where
  | control (weight : Nat)
  | data (numerator value : Nat)
  deriving Repr

def Key.big : Key → Nat | .control d => d | .data .. => 0
def Key.small : Key → Nat | .control _ => 0 | .data a _ => a
def Key.value : Key → Nat | .control _ => 0 | .data _ v => v

def Key.score (b : Nat) : Key → GridFloat
  | .control d => ⟨d,limit b⟩
  | .data a _ => ⟨a,0⟩

def norm (b : Nat) (xs : List Key) := iteratedSum (b+2) (limit b) (xs.map (Key.score b))

theorem norm_value (b : Nat) (xs : List Key) (D : Nat) (mass : (xs.map Key.big).sum=D)
    (pos : 0<D) (fit : D<2^(b+1)) (small : (xs.map Key.small).sum<2^(limit b-b)) :
    FloatAddition.encode (norm b xs)=((D*2^(limit b) : Nat) : Int) := by
  have split (ys : List Key) : ((ys.map (Key.score b)).map FloatAddition.encode).sum=
      (((ys.map Key.big).sum*2^(limit b)+(ys.map Key.small).sum : Nat) : Int) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      cases y <;> simp only [List.map_cons,List.sum_cons,ih,Key.big,Key.small,Key.score,FloatAddition.encode] <;>
        simp only [Nat.zero_add,Nat.add_mul,Int.natCast_add,Int.natCast_mul,Nat.pow_zero,Int.natCast_one,Int.mul_one] <;> omega
  unfold norm iteratedSum
  rw [split,mass]
  exact discard_tail b D _ pos fit small

/-- Nonnegative division, rounded toward zero on the signed-magnitude grid.
Zero division is totalized by natural-number division. -/
def divide (b : Nat) (score z : GridFloat) :=
  truncate (b+2) (limit b) (((FloatAddition.encode score).toNat*2^(limit b)/(FloatAddition.encode z).toNat : Nat) : Int)

/-- On normalized weights at least one b-bit fractional unit, keep b
fractional bits. Smaller weights retain their floating-point representation.
This is one rounding rule for both ordinary and assignment-window heads. -/
def roundWeight (b : Nat) (f : GridFloat) : GridFloat :=
  let units := Routing.unitsAt b f
  if units=0 then f else ⟨(min units (limit b) : Nat),limit b-b⟩

def normalizedWeight (b : Nat) (score z : GridFloat) := roundWeight b (divide b score z)

theorem small_weight (b : Nat) (f : GridFloat) (small : (FloatAddition.encode f).toNat≤1) :
    roundWeight b f=f := by
  have cap := (roundedBit_fits b 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at cap
  change 2^b≤limit b at cap
  have := Nat.lt_two_pow_self (n:=b)
  have room := Nat.one_lt_two_pow (show limit b-b≠0 by omega)
  have zero : Routing.unitsAt b f=0 := by
    rw [Routing.unitsAt,AdviceGrid.unscale_value]
    exact Nat.div_eq_of_lt (by omega)
  simp [roundWeight,zero]

def weighted (b : Nat) (z : GridFloat) (k : Key) :=
  truncate (b+2) (limit b) (FloatAddition.encode (normalizedWeight b (k.score b) z)*(k.value : Int))

def head (b : Nat) (xs : List Key) :=
  let z := norm b xs
  iteratedSum (b+2) (limit b) (xs.map (weighted b z))

def Key.selected (D : Nat) : Key → Nat
  | .control _ => 0
  | .data a v => if D≤a then v else 0

theorem unit_exact (b v : Nat) (fit : v<2^(b+1)) :
    FloatAddition.encode (truncate (b+2) (limit b) (v : Int))=v := by
  simpa only [Nat.pow_zero,Nat.mul_one,show b+2-1=b+1 by omega] using
    (truncate_scaled_exact (q:=b+2) (limit:=limit b) (a:=v) (off:=0) (by omega)
      (by simpa only [show b+2-1=b+1 by omega] using fit) (by omega))

theorem weighted_value (b D : Nat) (k : Key) (h : FloatAddition.encode z=((D*2^(limit b) : Nat) : Int))
    (range : k.small<2*D) (fit : k.value<2^(b+1)) :
    FloatAddition.encode (weighted b z k)=k.selected D := by
  cases k with
  | control d =>
    simp only [weighted,Key.value,Int.natCast_zero,Int.mul_zero,Key.selected]
    exact unit_exact b 0 (Nat.two_pow_pos _)
  | data a v =>
    have rq : a/D=(if D≤a then 1 else 0) := by
      change a<2*D at range
      split
      next h => exact Nat.div_eq_of_lt_le (by omega) (by omega)
      next h => exact Nat.div_eq_of_lt (by omega)
    have eq : (FloatAddition.encode z).toNat=D*2^(limit b) := by rw [h]; rfl
    have val : FloatAddition.encode (divide b ((Key.data a v).score b) z)=(if D≤a then 1 else 0) := by
      unfold divide; rw [eq]
      rw [show (FloatAddition.encode ((Key.data a v).score b)).toNat=a by simp [Key.score,FloatAddition.encode]]
      change FloatAddition.encode (truncate (b+2) (limit b) ((a*2^(limit b)/(D*2^(limit b)) : Nat) : Int))=_
      rw [Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _),rq]
      split <;> apply unit_exact <;> first | exact Nat.two_pow_pos _ | exact Nat.one_lt_two_pow (by omega)
    have unchanged := small_weight b (divide b ((Key.data a v).score b) z) (by rw [val]; split <;> decide)
    simp only [weighted,normalizedWeight,unchanged,val,Key.value,Key.selected]
    split <;> simp only [Int.one_mul,Int.zero_mul] <;> apply unit_exact <;> first | exact fit | exact Nat.two_pow_pos _

/-- The same head that performs normalized finite-precision attention returns
the exact sum of the projected values whose small score clears the cutoff. -/
theorem head_value (b D : Nat) (xs : List Key) (mass : (xs.map Key.big).sum=D)
    (pos : 0<D) (fit : D<2^(b+1)) (tiny : (xs.map Key.small).sum<2^(limit b-b))
    (bounds : ∀ k∈xs,k.small<2*D ∧ k.value<2^(b+1))
    (out : (xs.map (Key.selected D)).sum<2^(b+1)) :
    FloatAddition.encode (head b xs)=(xs.map (Key.selected D)).sum := by
  have h := norm_value b xs D mass pos fit tiny
  have terms : (xs.map (weighted b (norm b xs))).map FloatAddition.encode=xs.map (fun k => ((k.selected D : Nat) : Int)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    exact weighted_value _ _ _ h (bounds k hk).1 (bounds k hk).2
  have cast (ys : List Key) : (ys.map (fun k => ((k.selected D : Nat) : Int))).sum=((ys.map (Key.selected D)).sum : Int) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih]
  simp only [head,iteratedSum,terms,cast,unit_exact _ _ out]

#print axioms discard_tail
#print axioms head_value
end Threshold.Prefix.BoundaryAttention
