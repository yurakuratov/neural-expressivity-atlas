import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdSerialization
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatAddition

/-! A check of the first-layer nearest-argument instruction in §7.
With exact dot products, repeated token types differ only in one evenly
spaced position coordinate. The obstruction concerns one head in the
specified first layer, on unrestricted (unmasked) saturated attention. -/
namespace Threshold.FractionalAttention
open Prefix

/-- Elementary scalar identities used below. They hold for exact real
arithmetic and for a common-denominator representation of rational scores. -/
structure ScoreLaws (S : Type) [Zero S] [Add S] [Mul S] [LT S] : Prop where
  add_zero : ∀ a : S, a + 0 = a
  assoc : ∀ a b c : S, (a+b)+c = a+(b+c)
  commute : ∀ a b : S, a+b = b+a
  distribute : ∀ a b c : S, a*(b+c) = a*b + a*c
  shift_lt : ∀ a b c : S, a < b → a+c < b+c
  asymmetric : ∀ a b : S, a < b → b < a → False

theorem integer_laws : ScoreLaws Int :=
  ⟨Int.add_zero, Int.add_assoc, Int.add_comm, Int.mul_add,
    fun _ _ c h => Int.add_lt_add_right h c, fun _ _ h1 h2 => by omega⟩

variable {S : Type} [Zero S] [Add S] [Mul S] [LT S]

/-- The unconstrained step specializes to 1/N for a string of N tokens.
Positions use the paper's one-based convention. -/
def position (step : S) : Nat → S
  | 0 => 0
  | i+1 => position step i + step

private theorem position_add (L : ScoreLaws S) (step : S) (i d : Nat) :
    position step (i+d) = position step i + position step d := by
  induction d with
  | zero => simp [position, L.add_zero]
  | succ d ih => rw [Nat.add_succ, position, ih, L.assoc]; rfl

/-- On a one-hot symbol the symbol columns of a linear key matrix select
exactly one coefficient. The final column multiplies the position. The query
is arbitrary, which includes every query produced by a linear Q matrix. -/
structure Head (S : Type) (d : Nat) where
  query : Fin d → S
  keySymbol : Fin d → Token → S
  keyPosition : Fin d → S

private def sum (terms : List S) := terms.foldr (· + ·) 0

def score (h : Head S d) (step : S) (sym : Token) (i : Nat) : S :=
  sum ((List.finRange d).map fun l =>
    h.query l * (h.keySymbol l sym + h.keyPosition l * position step i))

private theorem sum_add (L : ScoreLaws S) (xs : List α) (f g : α → S) :
    sum (xs.map fun i => f i + g i) = sum (xs.map f) + sum (xs.map g) := by
  induction xs with
  | nil => exact (L.add_zero _).symm
  | cons x xs ih =>
    simp only [List.map_cons, sum, List.foldr_cons] at ih ⊢
    rw [ih, L.assoc, ← L.assoc (g x), L.commute (g x) _, L.assoc, ← L.assoc (f x)]

theorem score_translate (L : ScoreLaws S) (h : Head S d) (step : S) (sym : Token) (i gap : Nat) :
    score h step sym (i+gap) = score h step sym i +
      sum ((List.finRange d).map fun l => h.query l * (h.keyPosition l * position step gap)) := by
  unfold score
  rw [← sum_add L]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [position_add L, L.distribute (h.keyPosition l), ← L.assoc, L.distribute]

/-- A legal circuit with three one-input gates. Each pointer reads input #1. -/
def exampleCircuit : Circuit 2 5 :=
  let a : Gate 2 := ⟨.atLeast, 1, [1]⟩
  let b : Gate 3 := ⟨.atLeast, 1, [1]⟩
  let c : Gate 4 := ⟨.atLeast, 1, [1]⟩
  ((Circuit.inputs.snoc a (by decide)).snoc b (by decide)).snoc c (by decide)

def exampleInput := cvp exampleCircuit (fun _ => false)

/-- Tokens 5, 9, 13 are ampersands and token 10 is the digit directly
following the middle one. All four checks index the actual CVP serialization. -/
theorem witness_tokens :
    exampleInput.length = 16 ∧ exampleInput[4]? = some .arg ∧ exampleInput[8]? = some .arg ∧
    exampleInput[9]? = some .one ∧ exampleInput[12]? = some .arg := by decide

def singletonWinner (scores : Fin n → S) (target : Fin n) :=
  ∀ j, j ≠ target → scores j < scores target

private def witnessScore (h : Head S d) (step : S) (i : Fin exampleInput.length) :=
  score h step exampleInput[i] (i.val+1)

/-- The first-layer instruction at token 10 asks for token 9 as its sole
winner. With fractional positions no exact linear-key dot-product head of
any dimension can have that winner on the serialized example. -/
theorem no_nearest_argument_head (L : ScoreLaws S) (h : Head S d) (step : S) :
    ¬ singletonWinner (witnessScore h step) ⟨8, by decide⟩ := by
  intro win
  have left : score h step .arg 5 < score h step .arg 9 := win ⟨4, by decide⟩ (by decide)
  have right : score h step .arg 13 < score h step .arg 9 := win ⟨12, by decide⟩ (by decide)
  let delta := sum ((List.finRange d).map fun l => h.query l * (h.keyPosition l * position step 4))
  have a : score h step .arg 9 = score h step .arg 5 + delta := score_translate L h step .arg 5 4
  have b : score h step .arg 13 = score h step .arg 9 + delta := score_translate L h step .arg 9 4
  have inc := L.shift_lt _ _ delta left
  rw [← a, ← b] at inc
  exact L.asymmetric _ _ inc right

/-- One gate reading input zero of a three-bit assignment gives a legal
nine-token CVP instance, even with positive arity and no repeated wires. -/
def nineTokenCircuit := Circuit.inputs.snoc (⟨.atLeast, 1, [0]⟩ : Gate 3) (by decide)
private def nineTokens := cvp nineTokenCircuit (fun _ => false)

private theorem two_pow_mod_three (e : Nat) :
    (2 : Int)^e % 3 = 1 ∨ (2 : Int)^e % 3 = 2 := by
  induction e with
  | zero => decide
  | succ e ih => rw [Int.pow_succ]; omega

/-- Under the Appendix A scalar interpretation, no choice of precision
represents the first fractional coordinate of this input exactly. The
encoded integer is in units of 2^(-limit), so equality to 1/N would give
N * encode(x) = 2^limit. -/
theorem fractional_position_off_grid (limit : Nat) (x : FloatAddition.GridFloat) :
    nineTokens.length = 9 ∧
      (nineTokens.length : Int) * FloatAddition.encode x ≠ 2^limit := by
  have length : nineTokens.length = 9 := by decide
  refine ⟨length, ?_⟩
  rw [length]
  have rem := two_pow_mod_three limit
  change 9 * FloatAddition.encode x ≠ 2^limit
  omega

#print axioms fractional_position_off_grid
#print axioms no_nearest_argument_head
end Threshold.FractionalAttention
