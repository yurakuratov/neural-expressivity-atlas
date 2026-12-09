import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SharedDNF

/-!
# Position embeddings in Theorem 1 of Merrill and Sabharwal (§5, base case)

For length `n`, concatenate the `n` token encodings of width `k` in the input
and the `n` embeddings of width `p` in the output. The paper numbers positions
from one. Each position is hardwired by specializing the lookup function
before compilation. This is the non-uniform construction for a fixed length.
-/

namespace SharedDNF.Embedding

/-- Address a bit or gate within one of `n` consecutive blocks of width `w`. -/
def address (i : Fin n) (j : Fin w) : Fin (n * w) :=
  ⟨w * i.val + j.val, by
    calc
      w * i.val + j.val < w * i.val + w := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm w]
      _ ≤ n * w := Nat.mul_le_mul_right w i.isLt⟩

def block (a : Fin (n * w)) : Fin n :=
  ⟨a.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ a.isLt)⟩

def offset (a : Fin (n * w)) : Fin w :=
  ⟨a.val % w, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
    have := a.isLt
    simp [h] at this))⟩

@[simp] theorem block_address (i : Fin n) (j : Fin w) :
    block (address i j) = i := by
  apply Fin.ext
  have hw : 0 < w := Nat.zero_lt_of_lt j.isLt
  simp [block, address, Nat.mul_add_div hw, Nat.div_eq_of_lt j.isLt]

@[simp] theorem offset_address (i : Fin n) (j : Fin w) :
    offset (address i j) = j := by
  apply Fin.ext
  simp [offset, address, Nat.mod_eq_of_lt j.isLt]

/-- Read a single token from the bit string encoding a sequence. -/
def token (x : Word (n * k)) (i : Fin n) : Word k := fun b => x (address i b)

def positionLiteral (i : Fin n) : Literal k k → Literal (n * k) (n * k)
  | .positive b => .positive (address i b)
  | .negative b => .negative (address i b)

/-- Disjoint copies of the Lemma 1 circuit, with all wires expressed as global indices. -/
def circuit (n : Nat) (φ : Word k → Nat → Word p) : Circuit (n * k) (n * p) where
  negations := n * k
  terms := n * 2^k
  negInput := id
  termInputs a :=
    let i := block a
    let localCircuit := compileRows (R := 2^k) (fun t => wordAt k t.val) (fun w => φ w (i.val + 1))
    (localCircuit.termInputs (offset a)).map (positionLiteral i)
  outputInputs a :=
    let i := block a
    let localCircuit := compileRows (R := 2^k) (fun t => wordAt k t.val) (fun w => φ w (i.val + 1))
    (localCircuit.outputInputs (offset a)).map (address i)

private theorem eval_positionLiteral (φ : Word k → Nat → Word p) (x : Word (n * k))
    (i : Fin n) (l : Literal k k) :
    (circuit n φ).evalLiteral x (positionLiteral i l) =
      (compileRows (R := 2^k) (fun t => wordAt k t.val) (fun w => φ w (i.val + 1))).evalLiteral (token x i) l := by
  cases l <;> rfl

private theorem eval_positionTerm (φ : Word k → Nat → Word p) (x : Word (n * k))
    (i : Fin n) (t : Fin (2^k)) :
    (circuit n φ).evalTerm x (address i t) =
      (compileRows (R := 2^k) (fun t => wordAt k t.val) (fun w => φ w (i.val + 1))).evalTerm (token x i) t := by
  simp only [Circuit.evalTerm, circuit, block_address, offset_address, List.all_map]
  apply congrArg (List.all _)
  funext l
  exact eval_positionLiteral φ x i l

private theorem eval_bit (φ : Word k → Nat → Word p) (x : Word (n * k)) (a : Fin (n * p)) :
    (circuit n φ).eval x a = φ (token x (block a)) ((block a).val + 1) (offset a) := by
  let i := block a
  have localCorrect := compileRows_correct _ wordAt_covers (fun w => φ w (i.val + 1)) (token x i)
  rw [← congrFun localCorrect (offset a)]
  simp only [Circuit.eval, circuit, List.any_map]
  apply congrArg (List.any _)
  funext t
  exact eval_positionTerm φ x i t

/-- Every position and every output bit agrees with the broadcast embedding. -/
theorem eval_position (φ : Word k → Nat → Word p) (x : Word (n * k)) (i : Fin n) (b : Fin p) :
    (circuit n φ).eval x (address i b) = φ (token x i) (i.val + 1) b := by
  simpa only [block_address, offset_address] using eval_bit φ x (address i b)

theorem circuit_size (n : Nat) (φ : Word k → Nat → Word p) :
    (circuit n φ).size = n * (k + 2 ^ k + p) := by
  simp [Circuit.size, circuit, Nat.mul_add]

/-- The base case of Theorem 1, including the size and depth of the whole sequence circuit. -/
theorem embedding_base (n : Nat) (φ : Word k → Nat → Word p) :
    ∃ C : Circuit (n * k) (n * p),
      (∀ x i b, C.eval x (address i b) = φ (token x i) (i.val + 1) b) ∧
      C.size = n * (k + 2 ^ k + p) ∧ C.DepthAtMost 3 := by
  exact ⟨circuit n φ, eval_position φ, circuit_size n φ,
    (circuit n φ).depthAtMost_three⟩

/-- With fixed token width and log precision, this gives an explicit polynomial in `n`. -/
theorem embedding_poly_size (φ : Word k → Nat → Word p) (hp : p ≤ c * n.log2) :
    (circuit n φ).size ≤ n * (k + 2 ^ k + c * n) := by
  have hp' := Nat.le_trans hp (Nat.mul_le_mul_left c (Nat.log2_le_self n))
  rw [circuit_size]
  exact Nat.mul_le_mul_left n (Nat.add_le_add_left hp' _)

/- Two one-bit tokens become four output bits. Each pair contains the token
itself followed by a flag for the paper's first position. -/
private def tokenAndFirst (w : Word 1) (pos : Nat) : Word 2 :=
  fun b => if b = 0 then w 0 else decide (pos = 1)

example : List.ofFn ((circuit 2 tokenAndFirst).eval (fun i => decide (i.val = 1))) =
    [false, true, true, false] := by decide

#print axioms embedding_base
#print axioms embedding_poly_size

end SharedDNF.Embedding
