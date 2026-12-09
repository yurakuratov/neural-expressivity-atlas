module
public import Std
@[expose] public section
namespace Saturated
/-- Common-denominator representation used within one head. The exponent denotes the
denominator 2^places, which the paper stores explicitly. Within an attention sum
all winning positions have exactly the same scale; no intermediate rounding occurs. -/
structure Dyadic where
  numerator : Int
  places : Nat
  deriving DecidableEq, Repr

def Dyadic.denominator (x : Dyadic) : Nat := 2 ^ x.places

/-- Appendix A, for a positive integer n of bit length floor(log₂ n)+1. -/
def reciprocal (n : Nat) : Dyadic :=
  let bits := n.log2 + 1
  ⟨Int.ofNat (2^bits / n), bits⟩

theorem reciprocal_positive (hn : 0 < n) : 0 < (reciprocal n).numerator := by
  have pos := Nat.div_pos (Nat.le_of_lt (Nat.lt_log2_self (n := n))) hn
  change (0 : Int) < ↑(2^(n.log2 + 1) / n)
  omega

/-- A fixed one-layer subfamily. Scores use only the query and key tokens (one-hot
embeddings suffice), and value coordinates are binary. The local activation is
the identity. The fixed classifier tests the first coordinate minus the second. -/
structure BinaryHead where
  score : Bool → Bool → Nat
  value : Bool → Bool → Bool

/-- All maximizers, with multiplicity and in input order. -/
def winners (h : BinaryHead) (query : Bool) (xs : List Bool) : List Bool :=
  let highest := (xs.map (h.score query)).foldl max 0
  xs.filter fun b => h.score query b == highest

def weightedSum (scale : Dyadic) (v : Bool → Bool) : List Bool → Int
  | [] => 0
  | b :: bs => (if v b then scale.numerator else 0) + weightedSum scale v bs

def headOutput (h : BinaryHead) (query : Bool) (xs : List Bool) (coordinate : Bool) : Dyadic :=
  let selected := winners h query xs
  let scale := reciprocal selected.length
  ⟨weightedSum scale (h.value coordinate) selected, scale.places⟩

/-- Read the first position; reject the empty word, which has no first position.
All coordinates have the same positive denominator. -/
def accepts (h : BinaryHead) (xs : List Bool) : Bool :=
  match xs with
  | [] => false
  | q :: _ => decide ((headOutput h q xs false).numerator < (headOutput h q xs true).numerator)

def majorityHead : BinaryHead := ⟨fun _ _ => 1, fun c b => b == c⟩

private theorem tied (query : Bool) (xs : List Bool) : winners majorityHead query xs = xs := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    have ones : ∀ ys : List Bool, ((ys.map fun _ => (1:Nat)).foldl max 1) = 1 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons x xs ih => exact ih
    simp [winners,majorityHead,ones]

private theorem weighted_count (x : Dyadic) (b : Bool) (xs : List Bool) :
    weightedSum x (fun v => v == b) xs = ↑(xs.count b) * x.numerator := by
  induction xs with
  | nil => simp [weightedSum]
  | cons v vs ih =>
    rw [weightedSum, ih, List.count_cons]
    cases v <;> cases b <;> simp [Int.add_mul,Int.add_comm]

theorem majority_common_scale (xs : List Bool) (q b : Bool) :
    headOutput majorityHead q xs b =
      ⟨↑(xs.count b) * (reciprocal xs.length).numerator, (reciprocal xs.length).places⟩ := by
  simp only [headOutput, tied]
  exact congrArg (fun z => Dyadic.mk z _) (weighted_count _ b xs)

theorem one_head_strict_majority (xs : List Bool) :
    accepts majorityHead xs = decide (xs.count false < xs.count true) := by
  cases xs with
  | nil => decide
  | cons b bs =>
    have pos := reciprocal_positive (n := (b::bs).length) (by simp)
    simp only [accepts,majority_common_scale]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_right h (Int.le_of_lt pos)),
      fun h => Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr h) pos⟩

#print axioms reciprocal_positive
#print axioms majority_common_scale
#print axioms one_head_strict_majority
end Saturated
