import Core.LayeredCircuit

/-!
# The shared DNF circuit of Merrill and Sabharwal, Lemma 1 (§5)

At integer input width `k`, the paper's truth table has `2^k` rows.
Size counts allocated gates (including negations), with input wires free.
Depth counts edges on an input-to-output path, equivalently gates after the input.
-/

namespace SharedDNF

private def prepend (b : Bool) (tail : Word k) : Word (k + 1) :=
  fun i => Fin.cases b tail i

/-- Enumerate words by prepending each possible first bit to all shorter words. -/
def words : (k : Nat) → List (Word k)
  | 0 => [Fin.elim0]
  | k + 1 =>
    let tails := words k
    tails.map (prepend false) ++ tails.map (prepend true)

theorem words_length (k : Nat) : (words k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

/-- The enumeration used by the original circuits puts the first input bit
in the most significant position of the binary row index. -/
def wordAt (k r : Nat) : Word k := fun i => r.testBit (k-1-i.val)

theorem get_wordAt (r : Nat) (hr : r < (words k).length) : (words k)[r] = wordAt k r := by
  induction k generalizing r with
  | zero => exact funext fun i => i.elim0
  | succ k ih =>
    simp only [words]
    rw [List.getElem_append]
    split
    · rename_i lo
      have low : r < (words k).length := by simpa using lo
      rw [List.getElem_map, ih r low]
      have small : r < 2^k := words_length k ▸ low
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [wordAt, prepend, Nat.testBit_lt_two_pow small]
      · simp only [prepend, wordAt, Fin.cases_succ, Fin.val_succ]
        congr 1; omega
    · rename_i hi
      have cut : 2^k ≤ r := by simpa [words_length] using hi
      have total : r < 2^k*2 := by simpa [words_length, Nat.pow_succ] using hr
      let t := r-2^k
      have small : t < 2^k := by dsimp [t]; omega
      have eq : r = 2^k+t := by dsimp [t]; omega
      rw [List.getElem_map, ih]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [wordAt, prepend, eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
      · simp only [prepend, wordAt, Fin.cases_succ, Fin.val_succ, List.length_map, words_length,
          Nat.add_one_sub_one]
        change t.testBit (k-1-j.val) = r.testBit (k-(j.val+1))
        rw [eq, Nat.testBit_two_pow_add_gt (by omega : k-(j.val+1) < k)]
        congr 1; omega

theorem mem_words (x : Word k) : x ∈ words k := by
  induction k with
  | zero =>
    have : Fin.elim0 = x := funext fun i => i.elim0
    simp [words, this]
  | succ k ih =>
    let tail : Word k := fun i => x i.succ
    have head_tail : prepend (x 0) tail = x := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    cases h : x 0 with
    | false =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, ih tail, h ▸ head_tail⟩)
    | true =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, ih tail, h ▸ head_tail⟩)

theorem wordAt_covers (x : Word k) : ∃ i : Fin (2^k), wordAt k i.val = x := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (mem_words x)
  exact ⟨⟨j.val, words_length k ▸ j.isLt⟩, (get_wordAt j.val j.isLt).symm.trans hj⟩

def literalFor (a : Word k) (i : Fin k) : Literal k k :=
  if a i then .positive i else .negative i

/-- The index of a truth-table row is also the index of its shared AND gate. -/
def compileRows (row : Fin R → Word k) (f : Word k → Word m) : Circuit k m where
  negations := k
  terms := R
  negInput := id
  termInputs t := List.ofFn (literalFor (row t))
  outputInputs j := (List.finRange _).filter fun t => f (row t) j

theorem row_fires_iff (row : Fin R → Word k) (f : Word k → Word m) (x : Word k) (t : Fin R) :
    (compileRows row f).evalTerm x t = true ↔ row t = x := by
  let a := row t
  have literal_correct (i : Fin k) :
      (compileRows row f).evalLiteral x (literalFor a i) = true ↔ a i = x i := by
    cases ha : a i <;> cases hx : x i <;> simp [literalFor, ha, Circuit.evalLiteral, compileRows, hx]
  change (List.ofFn (literalFor a)).all _ = true ↔ a = x
  rw [List.all_eq_true]
  constructor
  · intro h
    exact funext fun i => (literal_correct i).mp (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · intro h l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact (literal_correct i).mpr (congrFun h i)

theorem compileRows_correct (row : Fin R → Word k) (covers : ∀ x, ∃ t, row t = x)
    (f : Word k → Word m) (x : Word k) : (compileRows row f).eval x = f x := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [Circuit.eval, List.any_eq_true, row_fires_iff]
  change (∃ t, t ∈ (List.finRange _).filter _ ∧ row t = x) ↔ f x j = true
  constructor
  · rintro ⟨t, connected, rfl⟩
    exact (List.mem_filter.mp connected).2
  · intro on
    obtain ⟨t, ht⟩ := covers x
    exact ⟨t, List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨t, rfl⟩, ht ▸ on⟩, ht⟩

/-- The original enumeration orders rows by their successive head bits. -/
def compile (f : Word k → Word m) := compileRows (words k).get f

theorem term_fires_iff (f : Word k → Word m) (x : Word k) (t : Fin (words k).length) :
    (compile f).evalTerm x t = true ↔ (words k).get t = x :=
  row_fires_iff _ f x t

theorem compile_correct (f : Word k → Word m) (x : Word k) : (compile f).eval x = f x :=
  compileRows_correct _ (fun y => List.mem_iff_get.mp (mem_words y)) f x

/-- Lemma 1's guarantees for the explicit circuit, for use in larger constructions. -/
theorem lemma_one_compile (f : Word k → Word m) :
    (∀ x, (compile f).eval x = f x) ∧
      (compile f).size = k + 2 ^ k + m ∧ (compile f).DepthAtMost 3 := by
  exact ⟨compile_correct f, by simp [Circuit.size, compile, compileRows, words_length],
    (compile f).depthAtMost_three⟩

/-- Lemma 1 at fixed integer width, with the exact size of this construction. -/
theorem lemma_one (f : Word k → Word m) :
    ∃ C : Circuit k m, (∀ x, C.eval x = f x) ∧
      C.size = k + 2 ^ k + m ∧ C.DepthAtMost 3 := by
  exact ⟨compile f, lemma_one_compile f⟩

/-- For integer c, floor(log₂(n^c)) gives the integer width in the
paper's size bound, including when n is not a power of two. -/
theorem lemma_one_log_width (hn : 0 < n) (f : Word ((n^c).log2) → Word m) :
    (∀ x, (compile f).eval x = f x) ∧
      (compile f).size ≤ (n^c).log2 + n^c + m ∧ (compile f).DepthAtMost 3 := by
  obtain ⟨correct, size, depth⟩ := lemma_one_compile f
  have rows := Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos hn (n := c)))
  exact ⟨correct, size ▸ Nat.add_le_add_right (Nat.add_le_add_left rows _) _, depth⟩

/- Both outputs copy the input. Their OR gates have the same single predecessor. -/
private def duplicateBit (x : Word 1) : Word 2 := fun _ => x 0

example : (compile duplicateBit).outputInputs 0 = [(1 : Fin 2)] ∧
    (compile duplicateBit).outputInputs 1 = [(1 : Fin 2)] := by decide

example : (compile duplicateBit).eval (fun _ => true) 0 = true ∧
    (compile duplicateBit).eval (fun _ => false) 1 = false := by decide

/- At width zero the sole AND has empty fan-in. The second OR is also empty. -/
private def constants (_ : Word 0) : Word 2 := fun j => decide (j = 0)

example : (compile constants).termInputs (0 : Fin 1) = [] ∧ (compile constants).outputInputs 1 = [] ∧
    (compile constants).eval Fin.elim0 0 = true ∧
    (compile constants).eval Fin.elim0 1 = false := by decide

#print axioms lemma_one
#print axioms lemma_one_log_width

end SharedDNF
