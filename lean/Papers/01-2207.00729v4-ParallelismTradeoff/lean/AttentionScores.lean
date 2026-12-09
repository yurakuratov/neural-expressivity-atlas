import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.Embedding

/-!
# All-pairs scores in the inductive case of Theorem 1 (§5)

For one attention head, the previous layer supplies `n` states of `p` bits.
One parallel copy of the Lemma 1 lookup uses two states and emits a `q`-bit
score. The output stores ordered pairs in row-major order, including the diagonal.
-/

namespace SharedDNF.AttentionScores

open Embedding (address block offset token)

/-- Address output bit `b` of the score from query `i` and key `j`. -/
def scoreBit (i j : Fin n) (b : Fin q) : Fin ((n * n) * q) := address (address i j) b

def lookup (s : Word p → Word p → Word q) (w : Word (p + p)) : Word q :=
  s (fun b => w (Fin.castAdd p b)) (fun b => w (Fin.natAdd p b))

/-- The left half of a lookup reads the query state, the right half the key state. -/
def stateWire (a : Fin ((n * n) * (p + p))) : Fin (n * p) :=
  let pair := block a
  Fin.addCases (motive := fun _ => Fin (n * p))
    (address (block pair)) (address (offset pair)) (offset a)

/-- Parallel truth-table lookups connected directly to the previous layer's state bits. -/
def circuit (n : Nat) (s : Word p → Word p → Word q) : Circuit (n * p) ((n * n) * q) :=
  (Embedding.circuit (n * n) (fun w _ => lookup s w)).rewireInputs stateWire

/-- All output bits compute the specified score, even when both arguments read the same state. -/
theorem eval_score (s : Word p → Word p → Word q) (h : Word (n * p)) (i j : Fin n) (b : Fin q) :
    (circuit n s).eval h (scoreBit i j b) = s (token h i) (token h j) b := by
  simp only [circuit, Circuit.rewireInputs_eval, scoreBit, Embedding.eval_position]
  simp only [lookup, token, Function.comp_apply, stateWire, Embedding.block_address,
    Embedding.offset_address, Fin.addCases_left, Fin.addCases_right]
  rfl

theorem circuit_size (n : Nat) (s : Word p → Word p → Word q) :
    (circuit n s).size = n * n * ((p + p) + 2 ^ (p + p) + q) := by
  rw [circuit, Circuit.rewireInputs_size, Embedding.circuit_size]

/-- The first score stage of Theorem 1: correctness, exact gate count and added depth. -/
theorem all_pairs_scores (n : Nat) (s : Word p → Word p → Word q) :
    ∃ C : Circuit (n * p) ((n * n) * q),
      (∀ h i j b, C.eval h (scoreBit i j b) = s (token h i) (token h j) b) ∧
      C.size = n * n * ((p + p) + 2 ^ (p + p) + q) ∧ C.DepthAtMost 3 :=
  ⟨circuit n s, eval_score s, circuit_size n s, (circuit n s).depthAtMost_three⟩

/-- For fixed `c`, the entire score matrix uses polynomially many gates at log precision. -/
theorem poly_size (s : Word p → Word p → Word q)
    (hp : p ≤ c * n.log2) (hq : q ≤ c * n.log2) :
    (circuit n s).size ≤ n * n * (3 * (c * n) + n ^ (c + c)) := by
  rw [circuit_size]
  by_cases hn : n = 0
  · simp [hn]
  apply Nat.mul_le_mul_left
  have linear := Nat.mul_le_mul_left c (Nat.log2_le_self n)
  have rows : 2 ^ (p + p) ≤ n ^ (c + c) := by
    calc
      2 ^ (p + p) ≤ 2 ^ ((c + c) * n.log2) :=
        Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul]; exact Nat.add_le_add hp hp)
      _ = (2 ^ n.log2) ^ (c + c) := Nat.pow_mul' ..
      _ ≤ n ^ (c + c) := Nat.pow_le_pow_left (Nat.log2_self_le hn) _
  omega

/- The score returns both one-bit arguments in order. The four outputs distinguish
the two off-diagonal pairs and exercise both self-pairs. -/
private def echoPair (query key : Word 1) : Word 2 := fun b =>
  if b = 0 then query 0 else key 0

example : List.ofFn ((circuit 2 echoPair).eval (fun b => decide (b.val = 1))) =
    [false, false, false, true, true, false, true, true] := by decide

#print axioms all_pairs_scores
#print axioms poly_size

end SharedDNF.AttentionScores
