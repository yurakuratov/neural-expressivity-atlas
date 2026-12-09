import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatAccumulator

/-! The final bounded-precision conversion of Appendix A. A threshold bank
detects all-zero suffixes. The unique leading-bit position then selects the
mantissa wires and the exponent constants in parallel. -/
namespace FloatTruncation

open SharedDNF (Word)
open SharedDNF.Embedding (address block offset)
open Threshold (Gate Net)
open FloatAccumulator (width limit pack packField)

def higherBit (i : Fin w) (slot : Fin (w-i.val-1)) : Fin w :=
  ⟨i.val+1+slot.val, by have := slot.isLt; omega⟩

def above (i : Fin w) := List.ofFn (higherBit i)

private theorem mem_above {i j : Fin w} : j ∈ above i ↔ i.val < j.val := by
  rw [above, List.mem_ofFn]
  constructor
  · rintro ⟨u,rfl⟩; change i.val < i.val+1+u.val; omega
  · intro h
    refine ⟨⟨j.val-i.val-1, by have := j.isLt; omega⟩, Fin.ext ?_⟩
    change i.val+1+(j.val-i.val-1) = j.val; omega

def leading (w : Nat) : Net w w :=
  let clear := Net.bank fun i : Fin w => (⟨.atMost, 0, above i⟩ : Gate w)
  .seq (.fork (.wires id) clear) (.bank fun i =>
    Gate.andGate (Fin.natAdd w i :: (if i.val = 0 then [] else [Fin.castAdd w i])))

private theorem leading_spec (x : Word w) (i : Fin w) :
    (leading w).eval x i = true ↔
      (∀ j : Fin w, i.val < j.val → x j = false) ∧ (i.val ≠ 0 → x i = true) := by
  by_cases hi : i.val = 0 <;>
    simp only [leading, Net.eval, hi, ite_true, ite_false, Gate.eval_andGate,
      List.all_cons, List.all_nil, Fin.addCases_left, Fin.addCases_right, Bool.and_true,
      Function.comp_apply, id_eq] <;>
    simp [Gate.eval, mem_above, hi]

private theorem top_bit (hu : u ≠ 0) : u.testBit u.log2 = true := by
  have low := Nat.log2_self_le hu
  have top := Nat.lt_log2_self (n := u)
  rw [Nat.pow_succ] at top
  have eq : u / 2 ^ u.log2 = 1 := by
    have below := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u.log2)).mpr
      (show u < 2 * 2 ^ u.log2 by omega)
    have above := Nat.div_pos low (Nat.two_pow_pos u.log2)
    omega
  simp [Nat.testBit_eq_decide_div_mod_eq, eq]

theorem leading_correct (hu : u < 2 ^ w) (i : Fin w) :
    (leading w).eval (BinaryWord.bits w u) i = decide (i.val = u.log2) := by
  apply Bool.eq_iff_iff.mpr
  rw [leading_spec, decide_eq_true_eq]
  by_cases zero : u = 0
  · simp [BinaryWord.bits, zero]
  have inside := (Nat.log2_lt zero).mpr hu
  constructor
  · rintro ⟨clear, set⟩
    have lower : u.log2 ≤ i.val := by
      apply Nat.le_of_not_gt
      intro h
      have c := clear ⟨u.log2, inside⟩ h
      change u.testBit u.log2 = false at c
      rw [top_bit zero] at c
      contradiction
    by_cases hi : i.val = 0
    · omega
    · exact Nat.le_antisymm ((Nat.le_log2 zero).mpr (Nat.ge_two_pow_of_testBit (set hi))) lower
  · intro e
    refine ⟨fun j hj => Nat.testBit_lt_two_pow ((Nat.log2_lt zero).mp (by omega)), ?_⟩
    intro _
    simpa [BinaryWord.bits, e] using top_bit zero

/-- A selected output bit is either a constant or a wire to the magnitude. -/
abbrev Source (w : Nat) := Sum Bool (Fin w)

private def readSource (x : Word w) : Source w → Bool
  | .inl b => b
  | .inr i => x i

def selectedGate (row : Fin w) : Source w → Gate (w + w)
  | .inl false => Gate.orGate []
  | .inl true => Gate.andGate [Fin.natAdd w row]
  | .inr i => Gate.andGate [Fin.natAdd w row, Fin.castAdd w i]

def select (src : Fin w → Fin r → Source w) : Net w r :=
  .seq (.fork (.wires id) (leading w))
    (.seq (.bank fun u : Fin (r * w) => selectedGate (offset u) (src (offset u) (block u)))
      (.bank fun j => Gate.orGate (List.ofFn (address j))))

private theorem select_correct (hu : u < 2 ^ w) (src : Fin w → Fin r → Source w)
    (top : Fin w) (ht : top.val = u.log2) (j : Fin r) :
    (select src).eval (BinaryWord.bits w u) j = readSource (BinaryWord.bits w u) (src top j) := by
  let x := BinaryWord.bits w u
  let combined := (Net.fork (.wires id) (leading w)).eval x
  have g (i : Fin w) (v : Source w) : (selectedGate i v).eval combined = true ↔
      i = top ∧ readSource x v = true := by
    have et : i.val = u.log2 ↔ i = top := by rw [← ht, Fin.ext_iff]
    cases v with
    | inl b => cases b <;>
        simp only [selectedGate, Gate.eval_orGate, Gate.eval_andGate, List.any_nil, List.all_cons,
          List.all_nil, Bool.and_true, combined, Net.eval, Fin.addCases_right, readSource,
          x, leading_correct hu, decide_eq_true_eq, et, and_true, and_false, Bool.false_eq_true]
    | inr idx =>
      change (Gate.andGate _).eval combined = true ↔ _
      rw [Gate.eval_andGate]
      simp only [List.all_cons, List.all_nil, Bool.and_true, combined, Net.eval, Fin.addCases_left,
        Fin.addCases_right, Function.comp_apply, id_eq, Bool.and_eq_true, readSource]
      simp only [x, leading_correct hu, decide_eq_true_eq, et]
  apply Bool.eq_iff_iff.mpr
  change (Gate.orGate _).eval _ = true ↔ _
  rw [Gate.eval_orGate, List.any_eq_true]
  constructor
  · rintro ⟨_, mem, on⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    change (selectedGate (offset (address j i)) (src _ (block (address j i)))).eval combined = true at on
    simp only [SharedDNF.Embedding.block_address, SharedDNF.Embedding.offset_address, g] at on
    exact on.1 ▸ on.2
  · intro on
    refine ⟨address j top, List.mem_ofFn.mpr ⟨top, rfl⟩, ?_⟩
    change (selectedGate (offset (address j top)) (src _ (block (address j top)))).eval combined = true
    simpa only [SharedDNF.Embedding.block_address, SharedDNF.Embedding.offset_address, g, true_and] using on

def source (s : Nat) (neg : Bool) (top : Fin w) (j : Fin (width s)) : Source w :=
  let shift := top.val + 2 - (s + 1)
  if shift ≤ 2 * limit s then
    Fin.addCases (motive := fun _ => Source w)
      (fun b => Fin.cases (.inl neg) (fun i : Fin s =>
        if h : i.val + shift < w then .inr ⟨_, h⟩ else .inl false) b)
      (fun b => .inl (packField s ((shift : Int) - limit s) b)) j
  else .inl (pack s ⟨limit s, 2 * limit s⟩ j)

def circuit (w s : Nat) (neg : Bool) : Net w (width s) := select (source s neg)

private theorem mantissa_sign {s : Nat} (hs : 0 < s) (z : Int) :
    (FloatAddition.mantissa (s+1) z < 0) ↔ z < 0 := by
  let D := 2 ^ FloatAddition.dropBits (s+1) z
  have hD : 0 < D := Nat.two_pow_pos _
  by_cases hz : z < 0
  · have mag : z.natAbs ≠ 0 := by omega
    have hd : FloatAddition.dropBits (s+1) z ≤ z.natAbs.log2 := by
      unfold FloatAddition.dropBits FloatAddition.signedSize; omega
    have nonzero := Nat.div_pos ((Nat.le_log2 mag).mp hd) hD
    have habs : (FloatAddition.mantissa (s+1) z).natAbs = z.natAbs / D :=
      Int.natAbs_tdiv ..
    have nonpos := Int.tdiv_nonneg (a := -z) (by omega) (Int.natCast_nonneg D)
    rw [Int.neg_tdiv] at nonpos
    change z.tdiv (D : Int) < 0 ↔ _
    change (z.tdiv (D : Int)).natAbs = _ at habs
    have notzero : z.tdiv (D : Int) ≠ 0 := by
      intro eq
      rw [eq] at habs
      exact (Nat.ne_of_gt nonzero) habs.symm
    omega
  · have h := Int.tdiv_nonneg (Int.le_of_not_gt hz) (Int.natCast_nonneg D)
    change z.tdiv (D : Int) < 0 ↔ _
    omega

theorem circuit_correct (hs : 0 < s) (hw : 0 < w) (z : Int) (hz : z.natAbs < 2 ^ w) :
    (circuit w s (decide (z < 0))).eval (BinaryWord.bits w z.natAbs) =
      pack s (FloatAddition.truncate (s+1) (limit s) z) := by
  have ht : z.natAbs.log2 < w := by
    by_cases h : z.natAbs = 0
    · simpa [h] using hw
    · exact (Nat.log2_lt h).mpr hz
  let top : Fin w := ⟨z.natAbs.log2, ht⟩
  let shift := FloatAddition.dropBits (s+1) z
  have shift_eq : top.val + 2 - (s + 1) = shift := rfl
  have he := FloatAddition.exponent_offset (q := s+1) (by omega) z
  funext j
  rw [circuit, select_correct hz _ top rfl]
  by_cases fits : shift ≤ 2 * limit s
  · have hf : FloatAddition.dropBits (s+1) z ≤ 2 * limit s := fits
    simp only [FloatAddition.truncate, he, ite_eq_left hf]
    simp only [source, shift_eq, ite_eq_left fits]
    refine Fin.addCases ?_ ?_ j
    · intro b
      simp only [pack, Fin.addCases_left]
      refine Fin.cases ?_ ?_ b
      · simp [readSource, packField, mantissa_sign hs]
      · intro i
        simp only [Fin.cases_succ, packField, BinaryWord.bits, FloatAddition.mantissa,
          Int.natAbs_tdiv, Int.natAbs_natCast]
        change readSource _ (if h : i.val + shift < w then .inr ⟨_, h⟩ else .inl false) =
          (z.natAbs / 2 ^ shift).testBit i.val
        rw [Nat.testBit_div_two_pow]
        split
        · rfl
        · rename_i h
          exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz
            (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i.val + shift)))).symm
    · intro b
      simp only [pack, Fin.addCases_right, readSource]
      rfl
  · have hf : ¬ FloatAddition.dropBits (s+1) z ≤ 2 * limit s := fits
    simp only [FloatAddition.truncate, he, ite_eq_right hf]
    simp only [source, shift_eq, ite_eq_right fits, readSource]

theorem circuit_cost (w s : Nat) (neg : Bool) :
    (circuit w s neg).depth = 4 ∧
    (circuit w s neg).size = w + w + width s * w + width s := by
  simp [circuit, select, leading, Net.depth, Net.size, Nat.add_assoc]

#print axioms circuit_correct
#print axioms circuit_cost
end FloatTruncation
