module

public import Papers.«13-2106.16213v3-SaturatedTransformers».lean.QuadraticClock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import Mathlib.Tactic

/-! Native bit-machine certificates for the rational local functions of the
quadratic-clock counterexample. Degree bounds count the complete framed input. -/
@[expose] public section
namespace Saturated.QuadraticClock
open Turing.MultiTapeTM ComputableInDegree

abbrev encPair := encProd encNat encNat

/-- Shift-and-add multiplication. The accumulator and shifted operand have
linear bit length throughout. The per-digit machine uses linear-time addition. -/
theorem field_multiply_time :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 * p.2) encPair encNat 2 1 := by
  have hs := fst encPair encBool
  have a := hs.fst'
  have b := hs.snd'
  have step : ComputableInDegree (fun p : (ℕ × ℕ) × Bool => NatMul.mulStep p.1 p.2)
      (encProd encPair encBool) encPair 1 1 := by
    have sum := natAdd.comp hs
    have left : ComputableInDegree _ _ _ 1 1 := (snd encPair encBool).ite_le sum a (by decide) (by decide)
    exact (left.prod (natAdd.comp (b.prod b))).of_enc_eq fun _ => rfl
  have bits : ComputableInDegree Nat.bits encNat encBits 1 1 := .of_eq fun _ => rfl
  have fold := foldl' (encB := encPair) (bits.comp (fst encNat encNat))
    ((const 0).prod (snd encNat encNat)) (step := NatMul.mulStep) step
    (B := fun p => 3 * (encPair p).length + 1)
    ((DegreeBounded.self.smul 3).add_const 1)
    (fun p i _ => by
      obtain ⟨ha,hb⟩ := NatMul.foldl_mulStep_le (p.1.bits.take i) 0 p.2
      have hacc := NatMul.size_le_of_le _ (by omega :
        ((p.1.bits.take i).foldl NatMul.mulStep (0,p.2)).1 ≤ 2^(p.1.bits.take i).length*p.2)
      have hshift := NatMul.size_le_of_le _ hb.le
      have hi := List.length_take_le' i p.1.bits
      simp only [Function.comp_apply,encPair,length_encProd,encNat_apply,← Nat.size_eq_bits_len] at *
      omega)
  apply fold.fst'.of_enc_eq
  intro p
  change encNat (p.1*p.2) = encNat ((p.1.bits.foldl NatMul.mulStep (0,p.2)).1)
  rw [NatMul.foldl_mulStep, Nat.zero_add]

/-- Sign handling is external to the magnitude calculation. Division remains
quadratic after multiplication because the encoded product is linear in length. -/
theorem field_unscale_time :
    ComputableInDegree (fun p : (ℕ × ℕ) × ℕ => p.1.1 * p.1.2 / p.2)
      (encProd encPair encNat) encNat 2 1 :=
  binary_divMod.fst'.comp ((field_multiply_time.comp (fst encPair encNat)).prod (snd encPair encNat))

/-- Interleave two little-endian fields, padding the shorter with high zeros. -/
def weave : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: as, [] => a :: false :: weave as []
  | [], b :: bs => false :: b :: weave [] bs
  | a :: as, b :: bs => a :: b :: weave as bs

private def lane (first : Bool) : Transducer Bool Bool where
  q₀ := first
  step keep b := (!keep, if keep then [b] else [])
  final _ := []
  length_step_le keep _ := by cases keep <;> simp
  length_final_le _ := by simp

private theorem read_weave (as bs : List Bool) :
    ofBits ((lane true).run true (weave as bs)) = ofBits as ∧
    ofBits ((lane false).run false (weave as bs)) = ofBits bs := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [weave,lane]
    | cons b bs ih =>
      obtain ⟨l,r⟩ := ih
      rw [weave]
      change Nat.bit false (ofBits ((lane true).run true (weave [] bs))) = 0 ∧
        Nat.bit b (ofBits ((lane false).run false (weave [] bs))) = Nat.bit b (ofBits bs)
      rw [l,r]
      simp [ofBits]
  | cons a as ih =>
    cases bs with
    | nil =>
      obtain ⟨l,r⟩ := ih []
      rw [weave]
      change Nat.bit a (ofBits ((lane true).run true (weave as []))) = Nat.bit a (ofBits as) ∧
        Nat.bit false (ofBits ((lane false).run false (weave as []))) = 0
      rw [l,r]
      simp [ofBits]
    | cons b bs =>
      obtain ⟨l,r⟩ := ih bs
      rw [weave]
      change Nat.bit a (ofBits ((lane true).run true (weave as bs))) = Nat.bit a (ofBits as) ∧
        Nat.bit b (ofBits ((lane false).run false (weave as bs))) = Nat.bit b (ofBits bs)
      simp only [l,r,and_self,eq_self]

/-- The rational's sign followed by paired magnitude and denominator bits.
The denominator of a reduced rational is positive, so the pair has at least one digit. -/
def ratWord (q : ℚ) := decide (0 ≤ q.num) :: weave q.num.natAbs.bits q.den.bits

private theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := Nat.foldr_bit_bits n

def encField : ℚ ↪ List Bool where
  toFun := ratWord
  inj' := by
    intro q r eq
    obtain ⟨sgn,digits⟩ := List.cons.inj eq
    have mag := congrArg (fun w => ofBits ((lane true).run true w)) digits
    have den := congrArg (fun w => ofBits ((lane false).run false w)) digits
    simp only [(read_weave _ _).1,ofBits_bits] at mag
    simp only [(read_weave _ _).2,ofBits_bits] at den
    have hn : q.num = r.num := by
      by_cases h : 0 ≤ q.num
      · have hr : 0 ≤ r.num := by simpa [h] using sgn.symm
        omega
      · have hr : ¬ 0 ≤ r.num := by simpa [h] using sgn.symm
        omega
    rw [← Rat.num_div_den q, ← Rat.num_div_den r, hn, den]

private theorem raw_lane_time (first : Bool) :
    ComputableInDegree (fun q : ℚ => (lane first).run first (ratWord q).tail)
      encField encBits 1 1 := by
  have tail : ComputableInDegree (fun q : ℚ => (ratWord q).tail) encField encBits 1 1 :=
    of_transducer (Transducer.dropPrefix 1) fun q => by
      rw [Transducer.run_dropPrefix]
      rfl
  have scan : ComputableInDegree (fun w : List Bool => (lane first).run first w)
      encBits encBits 1 1 := of_transducer (lane first) fun _ => rfl
  exact scan.comp tail

private theorem normalize_bits_time : ComputableInDegree ofBits encBits encNat 1 1 :=
  ComputableInO.bitsToNat.computableInDegree ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl

theorem field_numerator_time :
    ComputableInDegree (fun q : ℚ => q.num.natAbs) encField encNat 1 1 := by
  apply (normalize_bits_time.comp (raw_lane_time true)).of_enc_eq
  intro q
  change encNat _ = encNat (ofBits ((lane true).run true (weave _ _)))
  rw [(read_weave _ _).1,ofBits_bits]

theorem field_denominator_time :
    ComputableInDegree (fun q : ℚ => q.den) encField encNat 1 1 := by
  apply (normalize_bits_time.comp (raw_lane_time false)).of_enc_eq
  intro q
  change encNat _ = encNat (ofBits ((lane false).run false (weave _ _)))
  rw [(read_weave _ _).2,ofBits_bits]

private def powerDigits : Transducer Bool Bool where
  q₀ := true
  step first _ := (false, [false,first])
  final first := [true,first]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem powerDigits_run (n : ℕ) (first : Bool) :
    weave (List.replicate n false ++ [true]) (if first then [true] else []) =
      powerDigits.run first (List.replicate n true) := by
  induction n generalizing first with
  | zero => cases first <;> simp [weave,powerDigits]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.replicate_succ]
    cases first <;> simpa [weave,powerDigits,Transducer.run] using ih false

/-- Write the actual signed, interleaved rational 2^n in time linear in n,
starting with the binary representation of n. -/
theorem field_power_time :
    ComputableInO (fun n : ℕ => ((2^n : ℕ) : ℚ)) encNat encField id id := by
  have stream : ComputableInDegree (fun n : ℕ => powerDigits.run true (encUnary n))
      encUnary encBits 1 1 := of_transducer powerDigits fun _ => rfl
  have positive := bitsAppend (const [true]) stream (d := 1) (e := 1) (by decide) (by decide)
  apply (positive.inO_one.comp_linear ComputableInO.natToUnary).of_enc_eq
  intro n
  change ratWord _ = true :: powerDigits.run true (List.replicate n true)
  have digits : (2^n).bits = List.replicate n false ++ [true] := by
    simpa [Cslib.BitString.lowBits,show Nat.testBit 0 = (fun _ => false) from funext Nat.zero_testBit] using bits_add_two_pow (x := 0) (W := n) (Nat.two_pow_pos n)
  simp only [ratWord, Rat.num_natCast, Int.natCast_nonneg, decide_true, Int.natAbs_natCast,
    Rat.den_natCast, digits, List.cons.injEq, true_and]
  exact powerDigits_run n true

private theorem weave_length (as bs : List Bool) :
    (weave as bs).length = 2 * max as.length bs.length := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [weave]
    | cons b bs ih => rw [weave]; simp_all; omega
  | cons a as ih =>
    cases bs with
    | nil => rw [weave]; simp [ih]; omega
    | cons b bs => rw [weave]; simp [ih]; omega

theorem field_word_length (q : ℚ) : (encField q).length = scalarBits q := by
  have h := Nat.size_pos.mpr q.den_pos
  change (ratWord q).length = _
  simp only [ratWord,List.length_cons,weave_length,← Nat.size_eq_bits_len,scalarBits,numBits]
  rw [← Nat.size_eq_bits_len] at h
  omega

/-- The signed rational numerator's significant width, read from the actual tape. -/
theorem field_bit_length_time :
    ComputableInDegree numBits encField encNat 1 1 := by
  have bits : ComputableInDegree Nat.bits encNat encBits 1 1 := .of_eq fun _ => rfl
  have length := ComputableInO.lengthNat.computableInDegree
    (d := 1) (e := 1) ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  apply (length.comp (bits.comp field_numerator_time)).of_enc_eq
  intro q
  simp [numBits,Nat.size_eq_bits_len]

/-- First-layer carrier generation, including field extraction, binary squaring
and the complete output tape. Both time and space are bounded on every rational. -/
theorem field_expand_time :
    ComputableInO (fun q : ℚ => ((2^(numBits q ^ 2) : ℕ) : ℚ))
      encField encField (fun q => ((encField q).length+1)^2)
      (fun q => ((encField q).length+1)^2) := by
  have square : ComputableInDegree (fun q : ℚ => numBits q ^ 2) encField encNat 2 1 := by
    apply (field_multiply_time.comp (field_bit_length_time.prod field_bit_length_time)).of_enc_eq
    intro q
    simp [pow_two]
  apply (field_power_time.comp square.inO).mono 2
  all_goals
    intro q
    have h : numBits q ≤ (encField q).length := by rw [field_word_length]; unfold scalarBits; omega
    dsimp only [id_eq]
    nlinarith [Nat.pow_le_pow_left h 2]

#print axioms field_word_length
#print axioms field_bit_length_time
#print axioms field_expand_time
#print axioms field_power_time
#print axioms field_numerator_time
#print axioms field_denominator_time
#print axioms field_multiply_time
#print axioms field_unscale_time
end Saturated.QuadraticClock
