import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CarryCircuit
import Core.BinaryWord

/-! The unweighted threshold circuit implementing the radix construction of
`IteratedAddition`. Rows are binary summands. Each group of `k` little-endian
bits is one radix-`2^k` digit. Gates can read the same wire several times. -/

namespace IntegerAdder
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset)
open Threshold (Net Gate)
open IteratedAddition (digit column adjusted previousHigh)

/-- Input bits for `n` rows, each with `d` blocks of `k` bits. -/
def binaryInput (d k : Nat) (xs : Fin n → Nat) : Word (n * (d * k)) := fun u =>
  (xs (block u)).testBit ((offset (offset u)).val + k * (block (offset u)).val)

private def weighted {m : Nat} : {k : Nat} → (Fin k → Fin m) → List (Fin m)
  | 0, _ => []
  | k + 1, f => weighted (fun i => f i.castSucc) ++ List.replicate (2 ^ k) (f (Fin.last k))

private theorem count_weighted (x : Word m) (v : Nat) (f : Fin k → Fin m)
    (h : ∀ b, x (f b) = v.testBit b.val) :
    (weighted f).countP x = v % 2 ^ k := by
  induction k with
  | zero => simp [weighted, Nat.mod_one]
  | succ k ih =>
    rw [weighted, List.countP_append, ih _ (fun b => h b.castSucc),
      List.countP_replicate, h, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases hb : v.testBit k <;> simp [Fin.last, hb]

def columnWires (n k : Nat) (t : Fin d) : List (Fin (n * (d * k))) :=
  (List.finRange n).flatMap fun r => weighted (fun b => address r (address t (b : Fin k)))

/-- Within the unary expansion of one radix digit, bit b occupies slots
2^b - 1 through 2^(b+1) - 2. Its address can be calculated directly. -/
def repeatedBit (i : Fin (2^k-1)) : Fin k :=
  ⟨(i.val+1).log2, (Nat.log2_lt (Nat.succ_ne_zero _)).mpr (by have := i.isLt; omega)⟩

private theorem weighted_length (f : Fin k → Fin m) : (weighted f).length = 2^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [weighted, List.length_append, List.length_replicate, ih, Nat.pow_succ]
    have := Nat.two_pow_pos k; omega

private theorem weighted_get (f : Fin k → Fin m) (i : Fin (2^k-1)) :
    (weighted f)[i.val]'(by rw [weighted_length]; exact i.isLt) = f (repeatedBit i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    by_cases low : i.val < 2^k-1
    · simp only [weighted]
      rw [List.getElem_append_left (by simpa [weighted_length] using low)]
      exact ih (fun b => f b.castSucc) ⟨i.val,low⟩
    · simp only [weighted]
      rw [List.getElem_append_right (by rw [weighted_length]; omega), List.getElem_replicate]
      apply congrArg f
      apply Fin.ext
      apply Nat.le_antisymm
      · change k ≤ (i.val+1).log2
        exact (Nat.le_log2 (Nat.succ_ne_zero _)).mpr (by omega)
      · exact Nat.le_of_lt_succ (repeatedBit i).isLt

private theorem weighted_indexed (f : Fin k → Fin m) :
    weighted f = List.ofFn fun i => f (repeatedBit i) := by
  apply List.ext_getElem
  · simp [weighted_length]
  · intro i hi _
    rw [List.getElem_ofFn]
    exact weighted_get f ⟨i, (weighted_length f) ▸ hi⟩

private theorem flatten_rectangle (f : Fin n → Fin k → α) :
    (List.finRange n).flatMap (fun r => List.ofFn (f r)) =
      List.ofFn (fun i : Fin (n*k) => f (block i) (offset i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ih (fun r => f r.castSucc)]
    apply List.ext_getElem
    · simp [Nat.succ_mul]
    · intro i hi hiR
      have bound : i < (n+1)*k := by simpa only [List.length_ofFn] using hiR
      rw [List.getElem_ofFn, List.getElem_append]
      split
      · rw [List.getElem_ofFn]; rfl
      · rename_i last
        rw [List.getElem_ofFn]
        simp only [List.length_ofFn, Nat.succ_mul] at *
        have low : ¬ i < n*k := by simpa only [List.length_ofFn] using last
        have eq := Nat.div_eq_of_lt_le (by omega : n*k ≤ i) (by simpa [Nat.succ_mul] using bound)
        have rem := Nat.mod_add_div i k
        congr 1
        · exact Fin.ext eq.symm
        · apply Fin.ext
          change i - n*k = i%k
          rw [eq, Nat.mul_comm k n] at rem
          omega

def columnSource (t : Fin d) (i : Fin (n*(2^k-1))) : Fin (n*(d*k)) :=
  address (block i) (address t (repeatedBit (offset i)))

theorem columnWires_indexed (t : Fin d) :
    columnWires n k t = List.ofFn (columnSource (n := n) (k := k) t) := by
  simp only [columnWires, weighted_indexed]
  exact flatten_rectangle (fun r i => address r (address t (repeatedBit i)))

private theorem count_column (xs : Fin n → Nat) (k : Nat) (t : Fin d) :
    (columnWires n k t).countP (binaryInput d k xs) = column (2 ^ k) (List.ofFn xs) t := by
  simp only [columnWires, List.countP_flatMap, List.finRange,
    column]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro r h1 h2
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, digit]
  apply count_weighted
  intro b
  simp [binaryInput, ← Nat.pow_mul, Nat.testBit_div_two_pow]

/-- One test per proposed column total. The two threshold gates test opposite
inequalities, then an AND selects the exact total. -/
def counts (n d k M : Nat) : Net (n * (d * k)) (d * M) :=
  let bound := fun dir (u : Fin (d * M)) =>
    (⟨dir, (offset u).val, columnWires n k (block u)⟩ : Gate (n * (d * k)))
  .seq (.fork (.bank (bound .atLeast)) (.bank (bound .atMost)))
    (.bank fun u => Gate.andGate [Fin.castAdd (d * M) u, Fin.natAdd (d * M) u])

theorem counts_correct (xs : Fin n → Nat) (k : Nat) (t : Fin d) (v : Fin M) :
    (counts n d k M).eval (binaryInput d k xs) (address t v) =
      decide (column (2 ^ k) (List.ofFn xs) t = v.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [counts, Net.eval, Gate.eval_andGate, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, Fin.addCases_left, Fin.addCases_right,
    decide_eq_true_eq]
  simp only [Gate.eval, SharedDNF.Embedding.block_address, SharedDNF.Embedding.offset_address,
    count_column, decide_eq_true_eq]
  omega

private def prev (t : Fin d) : Fin d := ⟨t.val - 1, by omega⟩

/-- Select the observed pair of neighboring column totals. At column zero
both slots read the first column and its incoming high digit is set to zero. -/
def pairs (d M : Nat) : Net (d * M) (d * (M * M)) :=
  .bank fun u =>
    let t := block u
    let pair := offset u
    Gate.andGate [address t (block pair), address (prev t) (offset pair)]

def localValue (B t now before : Nat) := now % B + if t = 0 then 0 else before / B

private theorem localValue_eq (cols : Nat → Nat) (B : Nat) (t : Fin d) :
    localValue B t (cols t) (cols (prev t)) = adjusted B cols t := by
  change cols t % B + (if t.val = 0 then 0 else cols (t.val - 1) / B) =
    cols t % B + previousHigh B cols t
  cases ht : t.val <;> simp [previousHigh]

/-- Project a predicate of the two local totals using an OR over matching pairs.
The row and the predicate can vary with the output port. -/
def project (row : Fin r → Fin d) (pred : Fin r → Nat → Nat → Bool) (M : Nat) :
    Net (d * (M * M)) r :=
  .bank fun j => Gate.orGate (((List.finRange (M * M)).filter fun u =>
    pred j (block u).val (offset u).val).map (address (row j)))

private theorem project_correct (col : Fin d → Fin M) (hot : Word (d * (M * M)))
    (hh : ∀ t u v, hot (address t (address u v)) = decide (col t = u ∧ col (prev t) = v))
    (row : Fin r → Fin d) (pred : Fin r → Nat → Nat → Bool) (j : Fin r) :
    (project row pred M).eval hot j = pred j (col (row j)).val (col (prev (row j))).val := by
  apply Bool.eq_iff_iff.mpr
  simp only [project, Net.eval, Gate.eval_orGate, List.any_eq_true, List.mem_map, List.mem_filter,
    List.finRange, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨u, ⟨_, selected⟩, rfl⟩, on⟩
    have expand : address (block u) (offset u) = u := by
      apply Fin.ext
      exact Nat.div_add_mod _ _
    rw [← expand] at on
    rw [hh, decide_eq_true_eq] at on
    simpa only [on.1, on.2] using selected
  · intro h
    let u := address (col (row j)) (col (prev (row j)))
    exact ⟨address (row j) u, ⟨u, ⟨⟨u, rfl⟩, by simpa [u] using h⟩, rfl⟩,
      by simp [u, hh]⟩

/-- Generate or propagate at a column, with bias 0 or 1 respectively. -/
def flagBank (d M B bias : Nat) : Net (d * (M * M)) d :=
  project id (fun t u v => decide (B ≤ localValue B t u v + bias)) M

def digitBank (d k M inc : Nat) : Net (d * (M * M)) (d * k) :=
  let B := 2 ^ k
  project block (fun j u v => ((localValue B (block j).val u v + inc) % B).testBit (offset j).val) M

def carryFlags (d M B : Nat) :=
  Net.fork (flagBank d M B 0) (flagBank d M B 1)

def bothPolarities (d : Nat) : Net d (d + d) :=
  .fork (.wires id) (.bank Gate.notGate)

/-- Select the candidate digit using the carry bit for its column. -/
def selectDigits (d k : Nat) : Net ((d + d) + (d*k + d*k)) (d*k) :=
  let r := d*k
  let forZero := fun j : Fin r => Gate.andGate
    [Fin.castAdd (r+r) (Fin.natAdd d (block j)), Fin.natAdd (d+d) (Fin.castAdd r j)]
  let forOne := fun j : Fin r => Gate.andGate
    [Fin.castAdd (r+r) (Fin.castAdd d (block j)), Fin.natAdd (d+d) (Fin.natAdd r j)]
  .seq (.fork (.bank forZero) (.bank forOne))
    (.bank fun j => Gate.orGate [Fin.castAdd r j, Fin.natAdd r j])

/-- All low `d*k` bits of the sum of `n` binary inputs of width `d*k`. -/
def circuit (n d k : Nat) : Net (n * (d*k)) (d*k) :=
  let B := 2 ^ k
  let M := n * B + 1
  let carry := Net.seq (carryFlags d M B) (.seq (IteratedAddition.carryCircuit d) (bothPolarities d))
  let digits := Net.fork (digitBank d k M 0) (digitBank d k M 1)
  .seq (counts n d k M) (.seq (pairs d M) (.seq (.fork carry digits) (selectDigits d k)))

theorem circuit_correct (xs : Fin n → Nat) (arity : n ≤ 2 ^ k) (t : Fin d) (b : Fin k) :
    (circuit n d k).eval (binaryInput d k xs) (address t b) =
      (List.ofFn xs).sum.testBit (b.val + k * t.val) := by
  let B := 2 ^ k
  let M := n * B + 1
  let cols := column B (List.ofFn xs)
  let a := adjusted B cols
  have colBound (u : Fin d) : cols u < M := by
    have h := IteratedAddition.column_le (Nat.two_pow_pos k) (List.ofFn xs) u
    rw [List.length_ofFn] at h
    exact Nat.lt_succ_of_le (Nat.le_trans h (Nat.mul_le_mul_left n (Nat.sub_le ..)))
  let col : Fin d → Fin M := fun u => ⟨cols u, colBound u⟩
  let hot := (pairs d M).eval ((counts n d k M).eval (binaryInput d k xs))
  have hh (u : Fin d) (v w : Fin M) :
      hot (address u (address v w)) = decide (col u = v ∧ col (prev u) = w) := by
    apply Bool.eq_iff_iff.mpr
    simp only [hot, pairs, Net.eval, Gate.eval_andGate, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, SharedDNF.Embedding.block_address,
      SharedDNF.Embedding.offset_address, counts_correct, decide_eq_true_eq, Fin.ext_iff]
    rfl
  have hf (bias : Nat) (u : Fin d) : (flagBank d M B bias).eval hot u =
      decide (B ≤ a u + bias) := by
    rw [flagBank, project_correct col hot hh]
    simp only [id_eq, col, localValue_eq, a]
  have flags_eq : (carryFlags d M B).eval hot = IteratedAddition.flags d B a := by
    funext u
    refine Fin.addCases ?_ ?_ u
    · intro j
      simpa only [carryFlags, Net.eval, Fin.addCases_left, IteratedAddition.flags, Nat.add_zero]
        using hf 0 j
    · intro j
      simpa only [carryFlags, Net.eval, Fin.addCases_right, IteratedAddition.flags] using hf 1 j
  have hd (inc : Nat) : (digitBank d k M inc).eval hot (address t b) =
      ((a t + inc) % B).testBit b.val := by
    rw [digitBank, project_correct col hot hh]
    simp only [col, SharedDNF.Embedding.block_address, SharedDNF.Embedding.offset_address,
      localValue_eq, B, a]
  have carry := IteratedAddition.carryCircuit_correct (B := B) a t
  let cv := (IteratedAddition.carryCircuit d).eval ((carryFlags d M B).eval hot)
  have hcv : cv t = decide (IteratedAddition.Carry B a t) := by simpa [cv, flags_eq] using carry
  change (selectDigits d k).eval ((Net.fork _ _).eval hot) (address t b) = _
  simp only [selectDigits, Net.eval, Gate.eval_andGate, Gate.eval_orGate, Gate.eval_notGate,
    List.all_cons, List.any_cons, List.all_nil, List.any_nil, Bool.and_true, Bool.or_false,
    Fin.addCases_left, Fin.addCases_right, SharedDNF.Embedding.block_address, bothPolarities,
    Function.comp_apply, id_eq]
  change ((!cv t && (digitBank d k M 0).eval hot (address t b)) ||
    (cv t && (digitBank d k M 1).eval hot (address t b))) = _
  rw [hd, hd, hcv]
  have digitCorrect := congrArg (fun z : Nat => z.testBit b.val)
    (IteratedAddition.parallelDigit_correct (B := B) (Nat.two_pow_pos k)
      (List.ofFn xs) (by simpa using arity) t.val)
  change ((a t + IteratedAddition.carryBit B a t) % B).testBit b.val =
    (digit B (List.ofFn xs).sum t).testBit b.val at digitCorrect
  have rhs : (digit B (List.ofFn xs).sum t).testBit b.val =
      (List.ofFn xs).sum.testBit (b.val + k * t.val) := by
    simp [digit, B, Nat.testBit_mod_two_pow, b.isLt, ← Nat.pow_mul, Nat.testBit_div_two_pow]
  rw [← rhs, ← digitCorrect]
  by_cases hc : IteratedAddition.Carry B a t <;> simp [hc, IteratedAddition.carryBit]

/-- The carry network has two layers and the complete adder has constant depth. -/
theorem circuit_cost (n d k : Nat) :
    let M := n * 2 ^ k + 1
    (circuit n d k).depth = 9 ∧
    (circuit n d k).size =
      3 * (d*M) + d*(M*M) + d*d + 4*d + 5*(d*k) := by
  simp only [circuit, counts, pairs, carryFlags, flagBank, digitBank, project, bothPolarities,
    selectDigits, IteratedAddition.carryCircuit, Net.size, Net.depth]
  constructor <;> omega

/-- Polynomial gate bound parameterized by the number of columns, bits per
column and number of possible column totals. -/
def gateCount (d k M : Nat) := 3 * (d*M) + d*(M*M) + d*d + 4*d + 5*(d*k)

private theorem gateCount_mono {u v k l : Nat} (d : Nat) (hM : u ≤ v) (hk : k ≤ l) :
    gateCount d k u ≤ gateCount d l v := by
  have h1 := Nat.mul_le_mul_left d hM
  have h2 := Nat.mul_le_mul_left d (Nat.mul_le_mul hM hM)
  have h3 := Nat.mul_le_mul_left d hk
  unfold gateCount
  omega

theorem gateCount_le {d d' k k' M M' : Nat} (hd : d ≤ d') (hk : k ≤ k') (hM : M ≤ M') :
    gateCount d k M ≤ gateCount d' k' M' := by
  have h1 := Nat.mul_le_mul hd hM
  have h2 := Nat.mul_le_mul hd (Nat.mul_le_mul hM hM)
  have h3 := Nat.mul_le_mul hd hd
  have h4 := Nat.mul_le_mul hd hk
  unfold gateCount
  omega

/-- For an array of fixed-width binary words, extend each row with zeros
and crop the adder output to precisely the requested number of bits. -/
def sumNet (n width outBits : Nat) : Net (n * width) outBits :=
  let k := n.log2 + 1
  let zero : Net (n * width) 1 := .bank fun _ => Gate.orGate []
  let pad : Fin (n * (outBits * k)) → Fin (n * width + 1) := fun u =>
    let j := (offset u).val
    if hj : j < width then Fin.castAdd 1 (address (block u) ⟨j, hj⟩)
    else Fin.natAdd (n * width) 0
  let trim : Fin outBits → Fin (outBits * k) := fun b =>
    ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_mul_of_pos_right outBits (by omega))⟩
  .seq (.fork (.wires id) zero) (.seq (.wires pad) (.seq (circuit n outBits k) (.wires trim)))

def rowValues (x : Word (n * width)) : Fin n → Nat :=
  fun i => BinaryWord.value (SharedDNF.Embedding.token x i)

private theorem address_parts (u : Fin (n * k)) : address (block u) (offset u) = u := by
  apply Fin.ext
  exact Nat.div_add_mod _ _

/-- The statement quantifies over all bit strings. Output truncation has
the usual modular semantics; with enough output bits it gives the exact sum. -/
theorem sumNet_correct (x : Word (n * width)) (outBits : Nat) :
    (sumNet n width outBits).eval x = BinaryWord.bits outBits (List.ofFn (rowValues x)).sum := by
  let k := n.log2 + 1
  let xs := rowValues (n := n) (width := width) x
  have padded (u : Fin (n * (outBits * k))) :
      (if hj : (offset u).val < width then x (address (block u) ⟨_, hj⟩) else false) =
      binaryInput outBits k xs u := by
    have pos := congrArg Fin.val (address_parts (offset u))
    change k * (block (offset u)).val + (offset (offset u)).val = (offset u).val at pos
    unfold binaryInput
    rw [Nat.add_comm, pos]
    split
    · rename_i hj
      exact (congrFun (BinaryWord.bits_value (SharedDNF.Embedding.token x (block u)))
        ⟨(offset u).val, hj⟩).symm
    · rename_i hj
      have := Nat.lt_of_lt_of_le (BinaryWord.value_lt (SharedDNF.Embedding.token x (block u)))
        (Nat.pow_le_pow_right (by decide) (by omega : width ≤ (offset u).val))
      exact (Nat.testBit_lt_two_pow this).symm
  let extended : Word (n * width + 1) := fun i => Fin.addCases x (fun _ => false) i
  let source (u : Fin (n * (outBits*k))) : Fin (n*width + 1) :=
    if hj : (offset u).val < width then Fin.castAdd 1 (address (block u) ⟨_, hj⟩) else Fin.natAdd _ 0
  have prep : extended ∘ source = binaryInput outBits k xs := by
    funext u
    rw [← padded]
    unfold source extended Function.comp
    by_cases h : (offset u).val < width <;>
      simp only [h, dite_true, dite_false, Fin.addCases_left, Fin.addCases_right]
  funext b
  let ix : Fin (outBits * k) := ⟨b.val,
    Nat.lt_of_lt_of_le b.isLt (Nat.le_mul_of_pos_right outBits (by dsimp [k]; omega))⟩
  change ((circuit n outBits k).eval (extended ∘ source)) ix = _
  rw [prep, ← address_parts ix, circuit_correct xs (Nat.le_of_lt Nat.lt_log2_self)]
  have := congrArg Fin.val (address_parts ix)
  change k * (block ix).val + (offset ix).val = b.val at this
  exact congrArg (List.ofFn xs).sum.testBit (Nat.add_comm _ _ |>.trans this)

theorem sumNet_exact (x : Word (n * width)) (h : (List.ofFn (rowValues x)).sum < 2 ^ outBits) :
    BinaryWord.value ((sumNet n width outBits).eval x) = (List.ofFn (rowValues x)).sum := by
  rw [sumNet_correct, BinaryWord.value_bits, Nat.mod_eq_of_lt h]

theorem sumNet_cost (n width outBits : Nat) :
    (sumNet n width outBits).depth = 10 ∧
    (sumNet n width outBits).size ≤ 1 + gateCount outBits (n+1) (n * (2 * (n+1)) + 1) := by
  have cost := circuit_cost n outBits (n.log2 + 1)
  have baseBound : 2 ^ n.log2 ≤ n+1 := by
    by_cases hn : n = 0
    · simp [hn]
    · exact Nat.le_succ_of_le (Nat.log2_self_le hn)
  have bound := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 baseBound)
  have mono := gateCount_mono outBits (Nat.succ_le_succ bound) (Nat.succ_le_succ (Nat.log2_le_self n))
  rw [Nat.mul_comm 2 (2 ^ n.log2), ← Nat.pow_succ] at mono
  simp only [sumNet, Net.size, Net.depth, cost.1, cost.2]
  constructor
  · decide
  · simpa only [Nat.zero_add, Nat.add_zero, gateCount] using Nat.add_le_add_left mono 1

#print axioms sumNet_correct
#print axioms sumNet_cost

end IntegerAdder
