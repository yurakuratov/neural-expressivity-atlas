import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalAttention
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdRounds
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatAccumulator

/-! The embedding requirement of §7 under Appendix A scalar semantics,
and a logarithmic-width rounded coordinate with a verified inverse. -/
namespace Threshold.FractionalAttention
open Prefix
open FloatAccumulator (pack unpack limit)

/-- A coordinate specifies a grid and a float on it. Even the grid may
depend on every token of the input and on the selected position. -/
structure Coordinate where
  fractionalBits : Nat
  number : FloatAddition.GridFloat

def Coordinate.Exact (v : Coordinate) (i length : Nat) : Prop :=
  (length : Int)*FloatAddition.encode v.number=(i : Int)*2^v.fractionalBits

def ExactOnCircuits (d : Nat) (embed : (w : List Token) → Fin w.length → Coordinate) : Prop :=
  ∀ {n g} (c : Circuit n (g+1)) (x : SharedDNF.Word n), levels c (Fin.last g)≤d →
    ∀ i : Fin (cvp c x).length, (embed (cvp c x) i).Exact (i.val+1) (cvp c x).length

/-- Under exact dyadic scalar semantics the existential embedding requirement
of Lemma 3 already fails on a circuit of depth one. -/
theorem no_exact_float_embedding (depth : 1≤d) :
    ¬ ∃ embed, ExactOnCircuits d embed := by
  rintro ⟨embed,exactAll⟩
  let w := cvp nineTokenCircuit (fun _ => false)
  let i : Fin w.length := ⟨0,by decide⟩
  have level : levels nineTokenCircuit (Fin.last 3)=1 := by
    change Fin.lastCases (motive := fun _ : Fin 4 => Nat) 1 (fun _ => 0) (Fin.last 3)=1
    exact Fin.lastCases_last ..
  have exactAt := exactAll nineTokenCircuit (fun _ => false) (Nat.le_trans (Nat.le_of_eq level) depth) i
  let coord := embed w i
  have off := (fractional_position_off_grid coord.fractionalBits coord.number).2
  apply off
  change (_ : Int) * FloatAddition.encode coord.number=1*2^coord.fractionalBits at exactAt
  rwa [Int.one_mul] at exactAt

/-- The integer numerator of floor(i·2^b/N)/2^b, using one-based i
for tokens. The arithmetic also handles the zero endpoint. -/
def rounded (b n i : Nat) := i*2^b/n

theorem rounding_interval (nPos : 0<n) :
    n*rounded b n i≤i*2^b ∧ i*2^b<n*rounded b n i+n := by
  have eq := Nat.div_add_mod (i*2^b) n
  have rem := Nat.mod_lt (i*2^b) nPos
  unfold rounded; omega

/-- Decode by rounding the rescaled numerator up to an integer. -/
def recover (b n q : Nat) := (q*n+2^b-1)/2^b

theorem recover_rounded (nPos : 0<n) (enough : n≤2^b) :
    recover b n (rounded b n i)=i := by
  obtain ⟨lo,hi⟩ := rounding_interval (b := b) (i := i) nPos
  unfold recover
  rw [Nat.mul_comm (rounded b n i) n]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

def coordinateBits (n : Nat) := n.log2+1
def roundedFloat (n i : Nat) : FloatAddition.GridFloat :=
  let b := coordinateBits n
  ⟨rounded b n i,limit (b+1)-b⟩

/-- The rounded position fits two signed-magnitude fields of b+2 bits.
Its exact stored mantissa recovers i for every valid input position. -/
theorem packed_position (i : Fin n) :
    let b := coordinateBits n
    let word := pack (b+1) (roundedFloat n (i.val+1))
    unpack word=roundedFloat n (i.val+1) ∧ (unpack word).exponentOffset+b=limit (b+1) ∧
      recover b n (unpack word).mantissa.natAbs=i.val+1 := by
  intro b word
  have pos : 0<n := Nat.zero_lt_of_lt i.isLt
  have enough : n≤2^b := Nat.le_of_lt (Nat.lt_log2_self (n := n))
  have scale := Nat.two_pow_pos b
  have fits : rounded b n (i.val+1)≤2^b := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have small : (i.val+1)*2^b≤n*2^b := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul (2^b) n,Nat.mul_comm (2^b) n]
    omega
  have lim : 2^b ≤ limit (b+1) := by unfold limit; rw [Nat.pow_succ]; omega
  have field : unpack word=roundedFloat n (i.val+1) := by
    apply FloatAccumulator.unpack_pack
    · change rounded b n (i.val+1)≤limit (b+1)
      exact Nat.le_trans fits lim
    · change limit (b+1)-b≤2*limit (b+1)
      omega
  refine ⟨field,?_⟩
  rw [field]
  refine ⟨?_,recover_rounded pos enough⟩
  change limit (b+1)-b+b=limit (b+1)
  have := Nat.lt_two_pow_self (n := b)
  omega

#print axioms no_exact_float_embedding
#print axioms rounding_interval
#print axioms packed_position
end Threshold.FractionalAttention
