import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdRounds
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatAddition

/-! Finite-precision comparison in the gate-pooling step (§7). Round 1/m
down to a binary fraction. Use the same rounded unit for threshold bits and
argument bits. This preserves ties as well as strict comparisons. -/
namespace Threshold.Prefix
open FloatAddition

/-- A nonnegative dyadic with an in-range mantissa and exponent is unchanged
in value by Appendix A's final truncation, including after normalization. -/
theorem truncate_scaled_exact {q limit a off : Nat} (hq : 2 ≤ q)
    (hm : a < 2^(q-1)) (he : off ≤ 2*limit) :
    let z : Nat := a * 2^off
    FloatAddition.encode (truncate q limit (z : Int)) = z := by
  intro z
  have small : z < 2^((q-1) + off) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
  have shift : dropBits q (z : Int) ≤ off := by
    by_cases hz : z = 0
    · simp [hz, dropBits, signedSize, Nat.sub_eq_zero_of_le hq]
    have hlog := (Nat.log2_lt hz).mpr small
    simp only [dropBits, signedSize, Int.natAbs_natCast]
    omega
  let d := dropBits q (z : Int)
  have divides : 2^d ∣ z :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 shift) (Nat.dvd_mul_left ..)
  simp only [truncate, exponent_offset hq, ite_eq_left (Nat.le_trans shift he), FloatAddition.encode]
  unfold mantissa
  change ((z / 2^d * 2^d : Nat) : Int) = z
  exact congrArg Int.ofNat (Nat.div_mul_cancel divides)

/-- For b fractional bits choose a signed field of b+2 bits. -/
def roundedBit (b m : Nat) (v : Bool) : GridFloat :=
  ⟨if v then (2^b / m : Nat) else 0, signedLimit (b+2) - b⟩

theorem roundedBit_fits (b m : Nat) (v : Bool) :
    let w := roundedBit b m v
    w.mantissa.natAbs ≤ signedLimit (b+2) ∧ w.exponentOffset + b = signedLimit (b+2) := by
  have power := Nat.two_pow_pos b
  have hb := Nat.lt_two_pow_self (n := b)
  have lim : 2^b ≤ signedLimit (b+2) := by
    simp only [signedLimit, show b+2-1 = b+1 by omega, Nat.pow_succ]; omega
  have hdiv := Nat.div_le_self (2^b) m
  cases v <;> simp [roundedBit, -Int.natCast_ediv, -Int.natCast_pow] <;> omega

private theorem rounded_sum (xs : List Bool) (b m : Nat) :
    ((xs.map (roundedBit b m)).map FloatAddition.encode).sum =
      (((xs.count true * (2^b/m) * 2^(signedLimit (b+2)-b) : Nat)) : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp [roundedBit, FloatAddition.encode, Nat.add_mul, Nat.succ_mul,
      Nat.add_comm] at * <;> exact ih

def pooled (b m : Nat) (xs : List Bool) : Int :=
  FloatAddition.encode (iteratedSum (b+2) (signedLimit (b+2)) (xs.map (roundedBit b m)))

theorem pooled_exact (hlen : xs.length = m) :
    pooled b m xs = ((xs.count true * (2^b/m) * 2^(signedLimit (b+2)-b) : Nat) : Int) := by
  have count_le : xs.count true ≤ m := hlen ▸ List.count_le_length
  have product : xs.count true * (2^b/m) ≤ 2^b :=
    Nat.le_trans (Nat.mul_le_mul_right _ count_le) (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)
  have bound : xs.count true * (2^b/m) < 2^(b+2-1) := by
    rw [show b+2-1 = b+1 by omega, Nat.pow_succ]
    have := Nat.two_pow_pos b; omega
  unfold pooled iteratedSum
  rw [rounded_sum]
  apply truncate_scaled_exact (by omega) bound
  omega

def finiteDecision (b : Nat) (a : Gate g) (xs : List Bool) : Bool :=
  let m := a.inputs.length
  let bits := List.replicate a.cutoff true ++ List.replicate (m-a.cutoff) false
  if m = 0 then thresholdMean a.direction 0 a.cutoff 0 else
    match a.direction with
    | .atLeast => decide (pooled b m bits ≤ pooled b m xs)
    | .atMost => decide (pooled b m xs ≤ pooled b m bits)

/-- Two rounded, finite-precision means produce the exact threshold decision
for every gate with arity up to 2^b. Zero arity uses its direct count. -/
theorem pooled_threshold (a : Gate g) (v : SharedDNF.Word g) (h : a.cutoff ≤ a.inputs.length)
    (fits : a.inputs.length ≤ 2^b) :
    finiteDecision b a (a.inputs.map v) = a.eval v := by
  unfold finiteDecision
  dsimp only
  have counts : (a.inputs.map v).count true = a.inputs.countP v := by
    induction a.inputs with
    | nil => rfl
    | cons i xs ih => cases hv : v i <;> simp_all []
  by_cases empty : a.inputs.length = 0
  · have nil := List.length_eq_zero_iff.mp empty
    cases hd : a.direction <;> simp [nil, Gate.eval, hd, thresholdMean]
  · rw [ite_eq_right empty]
    have pos := Nat.pos_of_ne_zero empty
    have len : (List.replicate a.cutoff true ++ List.replicate (a.inputs.length-a.cutoff) false).length =
        a.inputs.length := by simp; omega
    have factor : 0 < (2^b/a.inputs.length) * 2^(signedLimit (b+2)-b) :=
      Nat.mul_pos (Nat.div_pos fits pos) (Nat.two_pow_pos _)
    have mapped : (a.inputs.map v).length = a.inputs.length := by simp
    cases hd : a.direction <;> simp [pooled_exact len, pooled_exact mapped,
      List.count_append, List.count_replicate, counts, Gate.eval, hd, 
      Nat.mul_assoc, -Int.natCast_mul, Nat.mul_le_mul_right_iff factor]

/-- The argument-reading round is shared with the exact model. The gate
round uses a pair of Definition 15 sums and compares their encoded values. -/
def finiteRounds (b : Nat) (c : Circuit n g) (x : SharedDNF.Word n) : Nat → SharedDNF.Word g
  | 0 => rounds c x 0
  | d+1 => fun i =>
    let args := arguments c (finiteRounds b c x d) i
    match node c i with
    | .input j => x j
    | .gate a => finiteDecision b a args

private theorem finiteRounds_eq (c : Circuit n g) (x : SharedDNF.Word n)
    (fits : (encode c).length ≤ 2^b) (d : Nat) : finiteRounds b c x d = rounds c x d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext i
    have bounds := node_arity c i
    simp only [finiteRounds, ih, rounds, pool, arguments]
    cases h : node c i with
    | input => rfl
    | gate a =>
      simp only [h] at bounds
      exact (pooled_threshold a _ bounds.1 (Nat.le_trans bounds.2 fits)).trans (mean_eval a _).symm

theorem finiteRounds_readCVP (c : Circuit n (g+1)) (x : SharedDNF.Word n)
    (ready : levels c (Fin.last g) ≤ d) :
    let b := (cvp c x).length.log2 + 1
    some (finiteRounds b c x d (Fin.last g)) = readCVP (cvp c x) := by
  have fits : (encode c).length ≤ (cvp c x).length := by simp [cvp]
  dsimp only
  rw [finiteRounds_eq c x (Nat.le_trans fits (Nat.le_of_lt Nat.lt_log2_self))]
  exact rounds_readCVP c x ready

#print axioms finiteRounds_readCVP
#print axioms pooled_threshold
end Threshold.Prefix
