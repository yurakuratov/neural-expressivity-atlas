module

public import Papers.«13-2106.16213v3-SaturatedTransformers».lean.RationalFieldMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Time certificates for the fixed-width Appendix C recognizer. -/
@[expose] public section
namespace Saturated.QuadraticClock
open Turing.MultiTapeTM ComputableInDegree Cslib.Complexity

abbrev encFields := encProd encField (encProd encField encField)

def encState : State ↪ List Bool :=
  (⟨fun s => (s.mass,s.marker,s.carrier), fun a b h => by
      cases a; cases b; simpa using h⟩ : State ↪ ℚ × ℚ × ℚ).trans encFields

private theorem fields_time :
    ComputableInDegree (fun s : State => (s.mass,s.marker,s.carrier))
      encState encFields 1 1 := .of_eq fun _ => rfl

private theorem mass_time : ComputableInDegree State.mass encState encField 1 1 := fields_time.fst'
private theorem marker_time : ComputableInDegree State.marker encState encField 1 1 := fields_time.snd'.fst'
theorem carrier_time : ComputableInDegree State.carrier encState encField 1 1 := fields_time.snd'.snd'

theorem carrier_input_length (s : State) : numBits s.carrier ≤ (encState s).length := by
  change _ ≤ (encFields (s.mass,s.marker,s.carrier)).length
  simp only [encFields,length_encProd,field_word_length,scalarBits]
  omega

private theorem sign_time : ComputableInDegree (fun q : ℚ => decide (0 ≤ q.num))
    encField encBool 1 1 := by
  have raw : ComputableInDegree ratWord encField encBits 1 1 := .of_eq fun _ => rfl
  exact Internal.DecoderWords.bool_degree.comp raw

private theorem unscale_natural (q : ℚ) (n : ℕ) :
    unscale q n = if 0 ≤ q.num then q.num.natAbs * n / q.den else 0 := by
  unfold unscale
  cases h : q.num with
  | ofNat a => simp; rfl
  | negSucc a =>
    simp only [Int.negSucc_not_nonneg, ↓reduceIte]
    have hn : Int.negSucc a * (n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    have hd := Int.ediv_nonpos_of_nonpos_of_neg hn (by positivity : 0 < (q.den : ℤ))
    omega

theorem value_time :
    ComputableInDegree (fun s : State => unscale s.mass s.marker.den) encState encNat 2 1 := by
  have args := ((field_numerator_time.comp mass_time).prod
    (field_denominator_time.comp marker_time)).prod (field_denominator_time.comp mass_time)
  have h := (sign_time.comp mass_time).ite_le (field_unscale_time.comp args)
    (const 0) (d := 2) (e := 1) (by decide) (by decide)
  apply h.of_enc_eq
  intro s
  simp [unscale_natural]

/-- Test the binary length before expanding it in unary, including on off-run states. -/
def safeWidth (s : State) := if s.marker.den^2 ≤ numBits s.carrier then s.marker.den else 0

private theorem safe_bound (s : State) : safeWidth s ≤ (encState s).length := by
  unfold safeWidth
  split
  · rename_i h
    have := carrier_input_length s
    nlinarith [Nat.le_mul_self s.marker.den]
  · omega

private theorem width_time :
    ComputableInDegree safeWidth encState encNat 2 1 := by
  have n := field_denominator_time.comp marker_time
  have sq := field_multiply_time.comp (n.prod n)
  have ok := natLe.comp (sq.prod (field_bit_length_time.comp carrier_time))
  apply (ok.ite_le n (const 0) (d := 2) (e := 1) (by decide) (by decide)).of_enc_eq
  intro s
  simp [safeWidth,pow_two]

private theorem unary_width_time :
    ComputableInDegree safeWidth encState encUnary 2 1 := by
  have h := ComputableInO.natToUnary.comp width_time.inO
  refine ⟨?_, ⟨1, fun s => ?_⟩⟩
  · exact ((h.mono (T' := fun s => ((encState s).length+1)^2)
        (S' := fun s => ((encState s).length+1)^2) 2
        (fun s => by nlinarith [safe_bound s])
        (fun s => by nlinarith [safe_bound s])).computableInDegree
      (d := 2) (e := 2) ⟨1,fun _ => by simp⟩ ⟨1,fun _ => by simp⟩ le_rfl).1
  · simpa [encUnary_apply] using (safe_bound s).trans (Nat.le_succ _)

private def zeros : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((),[false])
  final _ := []
  length_step_le _ _ := by decide
  length_final_le _ := by decide

theorem zero_tape : ComputableInDegree (fun n : ℕ => List.replicate n false)
    encUnary encBits 1 1 := by
  apply of_transducer zeros
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change List.replicate (n+1) false = zeros.run () (List.replicate (n+1) true)
    rw [List.replicate_succ,List.replicate_succ]
    exact congrArg (false :: ·) ih

theorem low_word_eq (v n : ℕ) :
    (v.bits ++ List.replicate n false).take n =
      List.ofFn (fun i : Fin n => v.testBit i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_take,List.getElem_ofFn]
    rw [Nat.testBit_eq_inth,List.getI_eq_getElem?_getD]
    by_cases h : i < v.bits.length
    · simp [List.getElem_append_left h,h]
    · simp [List.getElem_append_right (by omega : v.bits.length ≤ i), List.getElem?_eq_none (by omega : v.bits.length ≤ i)]

/-- The full guarded decoder on signed, paired rational digits. Its clock
applies to every local state, including both signs and a failed length test. -/
theorem rational_decoder_time :
    ComputableInDegree decode encState encBits 2 1 := by
  have bits : ComputableInDegree Nat.bits encNat encBits 1 1 := .of_eq fun _ => rfl
  have padded := bitsAppend (bits.comp value_time) (zero_tape.comp unary_width_time)
    (d := 2) (e := 1) (by decide) (by decide)
  apply (bitsTake.comp (padded.prod unary_width_time)).of_enc_eq
  intro s
  change encBits (decode s) = encBits (((unscale s.mass s.marker.den).bits ++ List.replicate (safeWidth s) false).take (safeWidth s))
  rw [low_word_eq]
  by_cases fits : s.marker.den^2 ≤ numBits s.carrier <;> simp [decode,safeWidth,fits]

abbrev encLocal := encProd encState encState
abbrev encPosition := encProd encBool encNat

/-- All model functions see one-based positions. The exponent is the zero-based
offset. The embedding clock counts the original sequence length via i ≤ n. -/
theorem rational_embedding_time :
    ComputableInO (fun p : Bool × ℕ => embed p.1 (p.2-1)) encPosition encState
      (fun p => p.2+1) (fun p => p.2+1) := by
  have ib := snd encBool encNat
  have idx := natSub.comp (ib.prod (const 1))
  have power := field_power_time.comp idx.inO_one
  have test := (natIsZero.comp idx).inO_one
  have mass := (ComputableInO.fst encBool encNat).ite power (ComputableInO.const (0:ℚ))
  have marker := test.ite (ComputableInO.const (encMid := encField) (1:ℚ)) (ComputableInO.const (0:ℚ))
  have machine := mass.prod (marker.prod power)
  apply (machine.of_enc_eq (encC := encState) (g := fun p : Bool × ℕ => embed p.1 (p.2-1))
    (fun ⟨b,i⟩ => by cases b <;> simp [encState,embed,Function.comp_apply])).mono 24
  all_goals
    intro p
    have hl := length_encNat_le_self p.2
    simp only [Function.comp_apply, length_encProd, encBool_apply, List.length_singleton,
      id_eq] at *
    split_ifs <;> omega

/-- The activation on a residual state and the actual full-head output.
It copies the two pooled coordinates and writes the expanded carrier. -/
theorem rational_first_activation_time :
    ComputableInDegree (fun p : State × State => expand p.1 p.2) encLocal encState 2 2 := by
  have write := field_expand_time.computableInDegree (d := 2) (e := 2)
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  have src := fst encState encState
  have pool := snd encState encState
  exact ((mass_time.comp pool).prod ((marker_time.comp pool).prod
    (write.comp (carrier_time.comp src)))).of_enc_eq fun _ => rfl

/-- Run an actual cubic decider after preprocessing the rational fields. -/
theorem rational_last_activation_time {A : Set (List Bool)}
    (ha : A ∈ DTIME encBits (fun n => n^3)) :
    ComputableInDegree (fun p : State × State => lastActivation (indicator A) p.1 p.2)
      encLocal encState 2 1 := by
  have machine := (computableInO_indicator_of_mem_DTIME ha).comp rational_decoder_time.inO
  have bit : ComputableInDegree (indicator A ∘ decode) encState encBool 2 1 := by
    refine ⟨?_, ⟨1, fun _ => by simp⟩⟩
    have cost (s : State) : ((encState s).length+1)^2 + (encBits (decode s)).length^3
        ≤ 2 * (((encState s).length+1)^2 + 1) := by
      have hc := decider_clock 1 0 s
      have hw := Nat.pow_le_pow_left (Nat.add_le_add_right (carrier_input_length s) 1) 2
      simp only [encBits_apply,one_mul,Nat.add_zero] at *
      omega
    exact ((machine.mono (T' := fun s => ((encState s).length+1)^2)
      (S' := fun s => ((encState s).length+1)^2) 2 cost cost).computableInDegree
      (d := 2) (e := 2) ⟨1,fun _ => by simp⟩ ⟨1,fun _ => by simp⟩ le_rfl).1
  have emit := of_finite (encIn := encBool) (encMid := encState)
    (fun v : Bool => (⟨if v then 1 else 0,0,0⟩ : State))
  exact (emit.comp (bit.comp (snd encState encState))).mono

/-- Width three, two full saturated layers, a single head per layer, exact
rational values, a first-position positive-coordinate readout, and a fixed
empty-word answer. The first argument of each score is its query. -/
structure TwoLayerRational where
  embedding : Bool × ℕ → State
  firstScore : State × State → ℚ
  firstActivation : State × State → State
  secondScore : State × State → ℚ
  secondActivation : State × State → State
  emptyAnswer : Bool

def TwoLayerRational.eval (M : TwoLayerRational) (w : List Bool) : Bool :=
  if h : 0 < w.length then
    let xs := fun i : Fin w.length => M.embedding (w.get i,i.val+1)
    let ys := fun i => M.firstActivation (xs i,head xs fun k => M.firstScore (xs i,k))
    let q := ys ⟨0,h⟩
    decide (0 < (M.secondActivation (q,head ys fun k => M.secondScore (q,k))).mass)
  else M.emptyAnswer

/-- Each local machine has its own quadratic bit clock. Embedding has the
stronger bound O(i+1), hence O(n+1) on a word of n symbols. -/
structure TwoLayerRational.LocalClocks (M : TwoLayerRational) : Prop where
  embedding : ComputableInO M.embedding encPosition encState (fun p => p.2+1) (fun p => p.2+1)
  firstScore : ComputableInDegree M.firstScore encLocal encField 2 2
  firstActivation : ComputableInDegree M.firstActivation encLocal encState 2 2
  secondScore : ComputableInDegree M.secondScore encLocal encField 2 2
  secondActivation : ComputableInDegree M.secondActivation encLocal encState 2 2

private def clockModel (d : List Bool → Bool) : TwoLayerRational where
  embedding p := embed p.1 (p.2-1)
  firstScore _ := 0
  firstActivation p := expand p.1 p.2
  secondScore p := p.2.carrier
  secondActivation p := lastActivation d p.1 p.2
  emptyAnswer := d []

private theorem clockModel_eval (d : List Bool → Bool) (w : List Bool) :
    (clockModel d).eval w = d w := by
  have correct := decision_eq d w
  unfold decision at correct
  delta firstLayer at correct
  simpa [TwoLayerRational.eval,clockModel] using correct

/-- Every cubic-time binary language has a recognizer whose local machines meet
Appendix C's quadratic clocks on the canonical rational fields. -/
theorem cubic_rational_ahat {A : Set (List Bool)} (ha : A ∈ DTIME encBits (fun n => n^3)) :
    ∃ M : TwoLayerRational, M.LocalClocks ∧ ∀ w, M.eval w = true ↔ w ∈ A := by
  refine ⟨clockModel (indicator A), ⟨rational_embedding_time,
    (const (0:ℚ)).mono, rational_first_activation_time,
    (carrier_time.comp (snd encState encState)).mono, (rational_last_activation_time ha).mono⟩, ?_⟩
  intro w
  simp [clockModel_eval,indicator]

/-- A counterexample to the universal upper inclusion already in the exact
rational, two-layer fragment. All resource premises are discharged. -/
theorem theorem2_quadratic_counterexample :
    ∃ M : TwoLayerRational, M.LocalClocks ∧
      {w | M.eval w = true} ∉ DTIME encBits (fun n => n^2) := by
  obtain ⟨A,ha,hout⟩ := Set.exists_of_ssubset
    (DTIME_pow_ssubset_DTIME_pow (a := 2) (b := 3) (by decide) (by decide))
  obtain ⟨M,clocks,correct⟩ := cubic_rational_ahat ha
  have same : {w | M.eval w = true} = A := Set.ext correct
  exact ⟨M,clocks,same ▸ hout⟩

#print axioms carrier_input_length
#print axioms rational_embedding_time
#print axioms rational_first_activation_time
#print axioms rational_last_activation_time
#print axioms cubic_rational_ahat
#print axioms theorem2_quadratic_counterexample
#print axioms rational_decoder_time
end Saturated.QuadraticClock
