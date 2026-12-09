module

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Polynomial
public import CslibFrontier.Computability.Complexity.Classes.Padding.Translation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Two exact-rational saturated layers for Appendix C's local quadratic clock.
The native time hierarchy separates the recognized language from quadratic time.
RationalFieldMachines and QuadraticLocalModel certify the field operations and
assemble the local clocks for the complete recognizer. -/

@[expose] public section
namespace Saturated.QuadraticClock

open Finset Cslib.Complexity Turing.MultiTapeTM

structure State where
  mass : ℚ
  marker : ℚ
  carrier : ℚ

/-- Average each coordinate over *every* key that attains the maximum. -/
def head (xs : Fin n → State) (score : State → ℚ) : State :=
  let winners := univ.filter fun i => ∀ j, score (xs j) ≤ score (xs i)
  let mean (f : State → ℚ) := (∑ i ∈ winners, f (xs i)) / winners.card
  ⟨mean State.mass, mean State.marker, mean State.carrier⟩

/-- Zero-based bit positions. The carrier's numerator has exactly i+1 bits. -/
def embed (b : Bool) (i : ℕ) : State :=
  ⟨(b.toNat * 2^i : ℕ), if i = 0 then 1 else 0, (2^i : ℕ)⟩

def numBits (q : ℚ) := q.num.natAbs.size

def expand (residual pooled : State) : State :=
  ⟨pooled.mass, pooled.marker, (2^(numBits residual.carrier ^ 2) : ℕ)⟩

def firstLayer (w : List Bool) (i : Fin w.length) : State :=
  let xs := fun j : Fin w.length => embed (w.get j) j.val
  expand (xs i) (head xs (fun _ => 0))

def bitSum (w : List Bool) : ℕ := ∑ i : Fin w.length, (w.get i).toNat * 2^i.val

private theorem sum_cons (b : Bool) (w : List Bool) :
    bitSum (b :: w) = 2 * bitSum w + b.toNat := by
  unfold bitSum
  simp only [List.length_cons] at *
  rw [Fin.sum_univ_succ]
  simp [pow_succ, Finset.sum_mul, Nat.mul_comm 2, add_comm, ← Nat.mul_assoc]

theorem unpack (w : List Bool) (i : Fin w.length) :
    (bitSum w).testBit i.val = w.get i := by
  induction w with
  | nil => exact i.elim0
  | cons b w ih =>
    rw [sum_cons]
    have low : b.toNat < 2^1 := by cases b <;> decide
    change (2^1 * bitSum w + b.toNat).testBit i = _
    rw [Nat.testBit_two_pow_mul_add _ low]
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> simp
    · simpa using ih j

private theorem firstLayer_eq (w : List Bool) (i : Fin w.length) :
    firstLayer w i = ⟨(bitSum w : ℚ) / w.length, 1 / w.length, (2^((i.val+1)^2) : ℕ)⟩ := by
  have hn : 0 < w.length := Nat.zero_lt_of_lt i.isLt
  have first : (∑ j : Fin w.length, if j.val=0 then (1:ℚ) else 0) = 1 := by
    let k : Fin w.length := ⟨0,hn⟩
    simp only [show ∀ j : Fin w.length, j.val=0 ↔ j=k from fun j => @Fin.ext_iff _ j k |>.symm]
    simp
  simp [firstLayer, expand, head, embed, bitSum, numBits, first, Nat.size_pow]

/-- The second head always selects the final position, even on an all-zero word. -/
theorem selected_state (w : List Bool) (hn : 0 < w.length) :
    head (firstLayer w) State.carrier =
      ⟨(bitSum w : ℚ) / w.length, 1 / w.length, (2^(w.length^2) : ℕ)⟩ := by
  let last : Fin w.length := ⟨w.length-1,by omega⟩
  have hl : last.val + 1 = w.length := by dsimp [last]; omega
  have win : (univ.filter fun i : Fin w.length =>
      ∀ j, (firstLayer w j).carrier ≤ (firstLayer w i).carrier) = {last} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      specialize h last
      simp only [firstLayer_eq, hl] at h
      have p : 2^(w.length^2) ≤ 2^((i.val+1)^2) := by exact_mod_cast h
      have sq := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p
      have le := i.isLt
      apply Fin.ext
      dsimp [last]
      by_contra! ne
      have : i.val + 1 < w.length := by omega
      nlinarith
    · rintro rfl j
      simp only [firstLayer_eq,hl]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_left j.isLt 2)
  unfold head
  rw [win]
  simp [firstLayer_eq,hl]

/-- Clearing the denominator on the encoded fields takes one signed integer
multiplication and one division. The local program needs no rational normalization. -/
def unscale (q : ℚ) (n : ℕ) := (q.num * n / (q.den : ℤ)).toNat

theorem unscale_eq (q : ℚ) (n : ℕ) : unscale q n = (q * n).floor.toNat := by
  unfold unscale
  congr 1
  rw [← Rat.floor_intCast_div_natCast]
  change ⌊((((q.num * (n : ℤ) : ℤ) : ℚ) / (q.den : ℚ)))⌋ = ⌊q * (n : ℚ)⌋
  push_cast
  rw [mul_div_right_comm, Rat.num_div_den]

/-- The paper's rational storage charge, including a sign bit and the two
interleaved fields. A zero field has at least one binary digit. -/
def scalarBits (q : ℚ) := 1 + 2 * max 1 (max (numBits q) q.den.size)

def stateBits (s : State) := scalarBits s.mass + scalarBits s.marker + scalarBits s.carrier

private theorem carrier_le (s : State) : numBits s.carrier ≤ stateBits s := by
  dsimp [stateBits,scalarBits]; omega

theorem expand_width (residual pooled : State) :
    stateBits (expand residual pooled) ≤ 4*(stateBits residual + stateBits pooled + 1)^2 := by
  have h := carrier_le residual
  have q := Nat.pow_le_pow_left h 2
  have hp : scalarBits pooled.mass + scalarBits pooled.marker ≤ stateBits pooled := by
    unfold stateBits; omega
  change scalarBits pooled.mass + scalarBits pooled.marker +
    scalarBits ((2 ^ (numBits residual.carrier ^ 2) : ℕ) : ℚ) ≤ _
  simp only [scalarBits, numBits, Rat.num_natCast, Int.natAbs_natCast, Nat.size_pow,
    Rat.den_natCast, Nat.size_one] at *
  simp only [Nat.max_eq_left (Nat.le_add_left 1 _), Nat.max_eq_right (Nat.le_add_left 1 _)]
  nlinarith

theorem selected_carrier_width (w : List Bool) (hn : 0 < w.length) :
    numBits (head (firstLayer w) State.carrier).carrier = w.length^2+1 := by
  simp [selected_state w hn, numBits, Nat.size_pow]

/-- A total decoder, also on local vectors that never occur in this model.
Check the length budget before allocating the recovered word. -/
def decode (s : State) : List Bool :=
  let n := s.marker.den
  if n^2 ≤ numBits s.carrier then
    let value := unscale s.mass n
    List.ofFn fun i : Fin n => value.testBit i.val
  else []

theorem decoder_budget (s : State) : (decode s).length ^ 2 ≤ numBits s.carrier := by
  simp only [decode]
  split <;> simp_all

theorem decode_selected (w : List Bool) (hn : 0 < w.length) :
    decode (head (firstLayer w) State.carrier) = w := by
  rw [selected_state w hn]
  have nz : (w.length : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [decode,one_div,Rat.inv_natCast_den_of_pos hn,numBits,Rat.num_natCast,Int.natAbs_natCast,
    Nat.size_pow, Nat.le_succ, ite_true, unscale_eq, div_mul_cancel₀ _ nz]
  simp [Rat.floor, unpack]

/-- Local activation of layer two and its fixed affine test on coordinate one. -/
def lastActivation (d : List Bool → Bool) (_residual selected : State) : State :=
  ⟨if d (decode selected) then 1 else 0, 0, 0⟩

def decision (d : List Bool → Bool) (w : List Bool) : Bool :=
  if h : 0 < w.length then
    let xs := firstLayer w
    let out := lastActivation d (xs ⟨0,h⟩) (head xs State.carrier)
    decide (0 < out.mass)
  else d []

theorem decision_eq (d : List Bool → Bool) (w : List Bool) : decision d w = d w := by
  cases w with
  | nil => rfl
  | cons b tail =>
    have hn : 0 < (b :: tail).length := by simp
    simp only [decision, hn, ↓reduceDIte, lastActivation, decode_selected _ hn]
    cases d (b :: tail) <;> decide

/-- Rebudget an actual certified *word decider* after decoding. This does not
include the cost of the local decoder transducer itself. -/
theorem decider_clock (c k : ℕ) (s : State) :
    c * (decode s).length ^ 3 + k ≤ c * (numBits s.carrier + 1)^2 + k := by
  have h := decoder_budget s
  have le : (decode s).length ≤ numBits s.carrier + 1 := by nlinarith
  have := Nat.mul_le_mul h le
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c (by nlinarith)) k

/-- This discharges the native time-composition step for any explicit
state encoding and timed decoder that implements the paper's rational fields. -/
theorem local_preimage_quadratic (enc : State ↪ List Bool)
    (width : ∀ s, numBits s.carrier ≤ (enc s).length)
    (decoder : ComputableInO decode enc encBits (fun s => (enc s).length^2)
      (fun s => (enc s).length^2))
    (hA : A ∈ DTIME encBits (fun n => n^3)) :
    decode ⁻¹' A ∈ DTIME enc (fun m => m^2) := by
  refine preimage_mem_DTIME (C := 6) hA decoder (fun s => ?_)
  have h := decider_clock 1 0 s
  have hw := width s
  simp only [encBits_apply, one_mul, Nat.add_zero] at *
  have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2
  nlinarith [Nat.le_mul_self (enc s).length]

/-- A native quadratic-time decision language on the *bit tape* supplied to
the decider. Framing the recovered r-bit word to length r²+1 fits the selected
carrier. The guard makes the bound valid even on malformed or short padding. -/
theorem padded_bit_machine (hA : A ∈ DTIME encBits (fun n => n^3)) :
    ∃ B ∈ DTIME encBits (fun m => m^2),
      ∀ w, Translation.pad (w.length^2+1) w ∈ B ↔ w ∈ A := by
  classical
  let G := fun n : ℕ => n^2 + 1
  have hG : ComputableInPolyTime G encNat encNat := by
    simpa [G, pow_two] using (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.id' (encIn := encNat)) (ComputableInPolyTime.id' (encIn := encNat))) (.const 1))
  let guard := fun y => decide (G (Translation.unpad y).length ≤ y.length)
  let B := {y | (if guard y then indicator A (Translation.unpad y) else false) = true}
  have machine := (Translation.computableInO_guard hG).ite
    ((computableInO_indicator_of_mem_DTIME hA).comp Translation.computableInO_unpad)
    (ComputableInO.const (encMid := encBool) false)
  refine ⟨B, ?_, fun w => ?_⟩
  · apply setOf_mem_DTIME_of_computableInO (t := fun m => m^2)
      (machine.mono (T' := fun y => y.length^2) (S' := fun y => y.length^2) 6 ?_ ?_)
      (fun _ => le_rfl)
    all_goals
      intro y
      have hu := Translation.length_unpad_le y
      simp only [encBits_apply]
      split_ifs with yes
      · have hs := of_decide_eq_true yes
        change (Translation.unpad y).length^2 + 1 ≤ y.length at hs
        have bound := Nat.mul_le_mul (by omega : (Translation.unpad y).length^2 ≤ y.length) hu
        nlinarith [Nat.le_mul_self y.length]
      · nlinarith [Nat.le_mul_self y.length]
  · have hlen : w.length < w.length^2+1 := by nlinarith [Nat.le_mul_self w.length]
    simp [B,guard,G,Translation.length_pad hlen,Translation.unpad_pad,indicator]

/-- Native multitape separation for the language recognized by the displayed
architecture. The resource certificate in this type is for d on the recovered
word; the local rational-machine compilation is a separate obligation. -/
theorem recognized_outside_quadratic :
    ∃ (A : Set (List Bool)) (d : List Bool → Bool) (c k : ℕ) (space : ℕ → ℕ),
      ComputableInTimeAndSpace d encBits encBool (fun w => c*w.length^3+k) (fun w => space w.length) ∧
      (∀ w, decision d w = true ↔ w ∈ A) ∧ A ∉ DTIME encBits (fun n => n^2) := by
  obtain ⟨A,hA,hout⟩ := Set.exists_of_ssubset
    (DTIME_pow_ssubset_DTIME_pow (a := 2) (b := 3) (by decide) (by decide))
  obtain ⟨c,k,space,hd⟩ := hA
  obtain ⟨d,ht,agree⟩ := decidableInTimeAndSpace_iff.mp hd
  exact ⟨A,d,c,k,space,ht,fun w => (decision_eq d w) ▸ (agree w).symm,hout⟩

#print axioms padded_bit_machine
#print axioms expand_width
#print axioms selected_carrier_width
#print axioms local_preimage_quadratic
#print axioms selected_state
#print axioms decoder_budget
#print axioms decode_selected
#print axioms decision_eq
#print axioms decider_clock
#print axioms recognized_outside_quadratic
end Saturated.QuadraticClock
