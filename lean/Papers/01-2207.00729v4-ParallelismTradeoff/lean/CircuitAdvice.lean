import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdRounds
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.NonuniformTC0

/-! The reductions in §7.1–2, parameterized by a circuit-value evaluator.
The evaluator receives the original finite-alphabet token sequence. Each
advice token costs three bits in a fixed injective alphabet encoding. -/
namespace Threshold.Prefix
open SharedDNF (Word)

def Simple : Circuit n g → Prop
  | .inputs => True
  | .snoc c a _ => Simple c ∧ a.inputs.Nodup

private theorem length_of_nodup_subset [DecidableEq α] (xs ys : List α) (nd : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub (by simp)
    have small := ih (ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy])))
    rw [List.length_erase_of_mem mem] at small
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]; omega

private theorem arity_le (a : Gate g) (h : a.inputs.Nodup) : a.inputs.length ≤ g := by
  have bound := length_of_nodup_subset a.inputs (List.finRange g) h (by
    intro i _; exact List.mem_ofFn.mpr ⟨i, rfl⟩)
  simpa using bound

private theorem pointers_length (xs : List (Fin g)) :
    (xs.flatMap (fun i => pointer i.val)).length ≤ xs.length * g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [pointer] at ih
    simp only [List.flatMap_cons, List.length_append, pointer, List.length_cons, List.length_replicate,
      Nat.succ_mul]
    omega

theorem encoding_length (c : Circuit n g) (hc : Simple c) (hB : g ≤ B) :
    (encode c).length ≤ g * (1 + B * (1+B)) := by
  induction c with
  | inputs =>
    simp only [encode, gates, List.append_nil, List.length_replicate]
    exact Nat.le_trans (Nat.le_refl _) (by rw [Nat.mul_add, Nat.mul_one]; omega)
  | @snoc g c a lim ih =>
    have prev := ih hc.1 (by omega)
    have arity := arity_le a hc.2
    have ptrs := pointers_length a.inputs
    have sum : a.cutoff + (a.inputs.length - a.cutoff) = a.inputs.length := by omega
    have gateBound : (encodeGate a).length ≤ 1 + B*(1+B) := by
      have h1 := Nat.mul_le_mul (Nat.le_trans arity (by omega : g ≤ B)) (by omega : g ≤ B)
      simp only [encodeGate, List.length_append, List.length_cons, List.length_replicate]
      rw [Nat.mul_add, Nat.mul_one]; omega
    change (List.replicate n Token.input ++ (gates c ++ encodeGate a)).length ≤ _
    rw [← List.append_assoc, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add prev gateBound

def tokenBits : Token → List Bool
  | .input => [false,false,false]
  | .dir .atLeast => [false,false,true]
  | .dir .atMost => [false,true,false]
  | .arg => [false,true,true]
  | .zero => [true,false,false]
  | .one => [true,false,true]

def unpack : List Bool → Option (List Token)
  | [] => some []
  | a :: b :: c :: tail => do
    let tok ← match a,b,c with
      | false,false,false => some Token.input
      | false,false,true => some (.dir .atLeast)
      | false,true,false => some (.dir .atMost)
      | false,true,true => some .arg
      | true,false,false => some .zero
      | true,false,true => some .one
      | true,true,_ => none
    return tok :: (← unpack tail)
  | _ => none

theorem unpack_bits (ts : List Token) : unpack (ts.flatMap tokenBits) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | dir d => cases d <;> simp [tokenBits, unpack, ih]
    | _ => simp [tokenBits, unpack, ih]

private theorem bits_length (ts : List Token) : (ts.flatMap tokenBits).length = 3*ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht : (tokenBits t).length = 3 := by cases t with
      | dir d => cases d <;> rfl
      | _ => rfl
    simp [ht, ih, Nat.mul_succ]; omega

def SolvesCVP (d : Nat) (run : List Token → Option Bool) :=
  ∀ {n g} (c : Circuit n (g+1)) (x : Word n), levels c (Fin.last g) ≤ d →
    run (cvp c x) = some (eval c x (Fin.last g))

theorem reference_solves (d : Nat) : SolvesCVP d readCVP := fun c x _ => readCVP_last c x

/-- The same evaluator works for every family at this depth without changing
its parameters. The family may depend arbitrarily on the input length. -/
theorem instruction_following {g : Nat → Nat} (solves : SolvesCVP d run) (family : ∀ n, Circuit n (g n+1))
    (depth : ∀ n, levels (family n) (Fin.last _) ≤ d) (n : Nat) (x : Word n) :
    run (encode (family n) ++ assignment x) = some (eval (family n) x (Fin.last _)) :=
  solves _ _ (depth n)

/-- Binary advice represents the finite-alphabet prefix. Unpacking groups
each three bits into one token before presenting the original paired input. -/
def runWithAdvice (run : List Token → Option Bool) (advice : List Bool) (x : Word n) : Option Bool := do
  let prefixTokens ← unpack advice
  run (prefixTokens ++ assignment x)

theorem polynomial_advice {g : Nat → Nat} (solves : SolvesCVP d run) (family : ∀ n, Circuit n (g n+1))
    (simple : ∀ n, Simple (family n)) (depth : ∀ n, levels (family n) (Fin.last _) ≤ d)
    (poly : Polynomial P) (size : ∀ n, g n+1 - n ≤ P n) :
    ∃ advice : Nat → List Bool, (∃ Q, Polynomial Q ∧ ∀ n, (advice n).length ≤ Q n) ∧
      ∀ n (x : Word n), runWithAdvice run (advice n) x = some (eval (family n) x (Fin.last _)) := by
  let total := fun n => n + P n
  have pt : Polynomial total := .plus .variable poly
  let perGate := fun n => 1 + total n * (1 + total n)
  have pg : Polynomial perGate := .plus (.constant 1) (.times pt (.plus (.constant 1) pt))
  refine ⟨fun n => (encode (family n)).flatMap tokenBits,
    ⟨fun n => 3 * (total n * perGate n), .times (.constant 3) (.times pt pg), ?_⟩, ?_⟩
  · intro n
    have htotal : g n+1 ≤ total n := by have := size n; dsimp [total]; omega
    rw [bits_length]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (encoding_length (family n) (simple n) htotal) (Nat.mul_le_mul_right _ htotal)
  · intro n x
    simpa [runWithAdvice, unpack_bits] using instruction_following solves family depth n x

#print axioms instruction_following
#print axioms polynomial_advice
end Threshold.Prefix
