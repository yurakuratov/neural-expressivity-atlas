module

public import Papers.«13-2106.16213v3-SaturatedTransformers».lean.QuadraticLocalModel
public import Papers.«13-2106.16213v3-SaturatedTransformers».lean.SaturatedMajority
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Tactic

/-! Appendix C with dyadic fields. A uniform head transmits the bit sum and
its common scale. A positional residual separately preserves the true length.
The local clock measures the canonical binary fields, including the denominator. -/
@[expose] public section
namespace Saturated.DyadicClock
open QuadraticClock Finset Turing.MultiTapeTM ComputableInDegree Cslib.Complexity

abbrev Vector4 := State × ℚ
abbrev encoding := encProd encState encField
abbrev localEncoding := encProd encoding encoding

/-- The reduced value of exactly the truncated reciprocal used by the paper. -/
def weight (n : ℕ) : ℚ := ((reciprocal n).numerator : ℚ) / (reciprocal n).denominator

theorem unit_weight (hn : 0 < n) : ∃ k : ℕ, weight n = 1 / (2^k : ℕ) := by
  let b := 2^n.log2
  have low : b ≤ n := Nat.log2_self_le hn.ne'
  have high : n < b*2 := by simpa [b,pow_succ] using (Nat.lt_log2_self (n := n))
  by_cases eq : b = n
  · refine ⟨n.log2, ?_⟩
    have div : 2^(n.log2+1)/n = 2 := Nat.div_eq_of_lt_le (by rw [pow_succ]; change 2*n ≤ b*2; omega)
      (by rw [pow_succ]; change b*2 < (2+1)*n; omega)
    change ((2^(n.log2+1)/n : ℕ) : ℚ) / (2^(n.log2+1) : ℕ) = _
    rw [div]
    push_cast
    rw [pow_succ]
    field_simp
  · refine ⟨n.log2+1, ?_⟩
    have div : 2^(n.log2+1)/n = 1 := Nat.div_eq_of_lt_le (by rw [pow_succ]; omega)
      (by rw [pow_succ]; change b*2 < (1+1)*n; omega)
    change ((2^(n.log2+1)/n : ℕ) : ℚ) / (2^(n.log2+1) : ℕ) = _
    rw [div]
    rfl

/-- Four fixed coordinates, a full mask, and all maximizers with their common
Appendix A weight. ℚ is the ambient arithmetic for exact dyadic sums and products. -/
def dyadicHead (x : Fin n → Vector4) (score : Vector4 → ℚ) : Vector4 :=
  let winners := univ.filter fun i => ∀ j, score (x j) ≤ score (x i)
  let pool (f : Vector4 → ℚ) := (∑ i ∈ winners, f (x i)) * weight winners.card
  (⟨pool (State.mass ∘ Prod.fst), pool (State.marker ∘ Prod.fst), pool (State.carrier ∘ Prod.fst)⟩,
    pool Prod.snd)

def embedding (p : Bool × ℕ) : Vector4 := (embed p.1 (p.2-1),0)

def firstActivation (p : Vector4 × Vector4) : Vector4 :=
  (expand p.1.1 p.2.1,p.1.1.carrier)

def layer (w : List Bool) (i : Fin w.length) : Vector4 :=
  let xs := fun j : Fin w.length => embedding (w.get j,j.val+1)
  firstActivation (xs i,dyadicHead xs (fun _ => 0))

private theorem layer_eq (w : List Bool) (i : Fin w.length) :
    layer w i = ((⟨bitSum w * weight w.length,weight w.length,(2^((i.val+1)^2) : ℕ)⟩ : State),
      ((2^i.val : ℕ) : ℚ)) :=  by
  let first : Fin w.length := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have sum : (∑ j : Fin w.length, if j.val=0 then (1:ℚ) else 0) = 1 := by
    simp only [show ∀ j : Fin w.length, j.val=0 ↔ j=first from fun j => @Fin.ext_iff _ j first |>.symm]
    simp
  simp [layer,firstActivation,expand,dyadicHead,embedding,QuadraticClock.embed,bitSum,numBits,Nat.size_pow,sum]

def selected (w : List Bool) := dyadicHead (layer w) (fun s => s.1.carrier)

theorem selected_fields (w : List Bool) (hn : 0 < w.length) :
    selected w = ((⟨bitSum w * weight w.length,weight w.length,(2^(w.length^2) : ℕ)⟩ : State),
      ((2^(w.length-1) : ℕ) : ℚ)) := by
  let last : Fin w.length := ⟨w.length-1,by omega⟩
  have hl : last.val + 1 = w.length := by dsimp [last]; omega
  have win : (univ.filter fun i : Fin w.length => ∀ j,
      (layer w j).1.carrier ≤ (layer w i).1.carrier) = {last} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      specialize h last
      simp only [layer_eq,hl] at h
      have sq := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (show 2^(w.length^2) ≤ 2^((i.val+1)^2) by exact_mod_cast h)
      apply Fin.ext
      change i.val = w.length-1
      have := i.isLt
      by_contra! ne
      have : i.val+1 < w.length := by omega
      nlinarith
    · rintro rfl j
      simp only [layer_eq,hl]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_left j.isLt 2)
  have one : weight 1 = 1 := by norm_num [weight,reciprocal,Dyadic.denominator]
  unfold selected dyadicHead
  rw [win]
  simp [one,layer_eq,hl,last]

def wordWidth (s : Vector4) :=
  if numBits s.2 ^ 2 ≤ numBits s.1.carrier then numBits s.2 else 0

def readWord (s : Vector4) : List Bool :=
  List.ofFn fun i : Fin (wordWidth s) => (unscale s.1.mass s.1.marker.den).testBit i.val

theorem read_selected (w : List Bool) (hn : 0 < w.length) : readWord (selected w) = w := by
  obtain ⟨k,hk⟩ := unit_weight hn
  have len : w.length - 1 + 1 = w.length := by omega
  rw [selected_fields w hn]
  simp [readWord, wordWidth, hk, numBits, Nat.size_pow, len, one_div,
    unscale_eq, Rat.floor, unpack]

private theorem guarded (s : Vector4) : wordWidth s ^ 2 ≤ numBits s.1.carrier := by
  unfold wordWidth
  split <;> simp_all

private theorem carrier_le (s : Vector4) : numBits s.1.carrier ≤ (encoding s).length := by
  have := carrier_input_length s.1
  simp only [encoding,length_encProd]
  omega

private theorem width_time :
    ComputableInDegree wordWidth encoding encNat 2 1 := by
  have n := field_bit_length_time.comp (snd encState encField)
  have sq := field_multiply_time.comp (n.prod n)
  have limit := field_bit_length_time.comp (carrier_time.comp (fst encState encField))
  have ok := natLe.comp (sq.prod limit)
  apply (ok.ite_le n (const 0) (d := 2) (e := 1) (by decide) (by decide)).of_enc_eq
  intro s
  simp [wordWidth,pow_two]

private theorem unary_width :
    ComputableInDegree wordWidth encoding encUnary 2 1 := by
  have bound (s : Vector4) : wordWidth s ≤ (encoding s).length := by
    have := guarded s
    have := carrier_le s
    nlinarith [Nat.le_mul_self (wordWidth s)]
  have h := ComputableInO.natToUnary.comp width_time.inO
  refine ⟨?_, ⟨1, fun s => ?_⟩⟩
  · exact ((h.mono (T' := fun s => ((encoding s).length+1)^2)
        (S' := fun s => ((encoding s).length+1)^2) 2
        (fun s => by nlinarith [bound s]) (fun s => by nlinarith [bound s])).computableInDegree
      (d := 2) (e := 2) ⟨1,fun _ => by simp⟩ ⟨1,fun _ => by simp⟩ le_rfl).1
  · simpa [encUnary_apply] using (bound s).trans (Nat.le_succ _)

theorem read_word_time : ComputableInDegree readWord encoding encBits 2 1 := by
  have bits : ComputableInDegree Nat.bits encNat encBits 1 1 := .of_eq fun _ => rfl
  have padded := bitsAppend (bits.comp (value_time.comp (fst encState encField)))
    (zero_tape.comp unary_width) (d := 2) (e := 1) (by decide) (by decide)
  apply (bitsTake.comp (padded.prod unary_width)).of_enc_eq
  intro s
  exact congrArg encBits (low_word_eq _ _).symm

/-- Membership means an integer numerator over a power-of-two denominator. -/
def dyadics : AddSubmonoid ℚ where
  carrier := {q | ∃ (a : ℤ) (k : ℕ), q = a / (2:ℚ)^k}
  zero_mem' := ⟨0,0,by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨a,k,rfl⟩ ⟨b,l,rfl⟩
    refine ⟨a*2^l + b*2^k,k+l,?_⟩
    push_cast
    rw [pow_add]
    field_simp

private theorem nat_dyadic (v : ℕ) : (v : ℚ) ∈ dyadics :=
  ⟨v,0,by simp⟩

private theorem mul_dyadic {a b : ℚ} (h : a ∈ dyadics) (g : b ∈ dyadics) :
    a*b ∈ dyadics := by
  obtain ⟨u,k,rfl⟩ := h
  obtain ⟨v,l,rfl⟩ := g
  exact ⟨u*v,k+l,by push_cast; rw [pow_add,div_mul_div_comm]⟩

def valid (s : Vector4) := s.1.mass ∈ dyadics ∧ s.1.marker ∈ dyadics ∧
  s.1.carrier ∈ dyadics ∧ s.2 ∈ dyadics

theorem head_dyadic (x : Fin n → Vector4) (h : ∀ i, valid (x i)) (score : Vector4 → ℚ) :
    valid (dyadicHead x score) := by
  have wt (t : ℕ) : weight t ∈ dyadics :=
    ⟨(reciprocal t).numerator,(reciprocal t).places,by simp [weight,Dyadic.denominator]⟩
  exact ⟨mul_dyadic (dyadics.sum_mem fun i _ => (h i).1) (wt _),
    mul_dyadic (dyadics.sum_mem fun i _ => (h i).2.1) (wt _),
    mul_dyadic (dyadics.sum_mem fun i _ => (h i).2.2.1) (wt _),
    mul_dyadic (dyadics.sum_mem fun i _ => (h i).2.2.2) (wt _)⟩

private theorem embedding_valid (p : Bool × ℕ) : valid (embedding p) := by
  refine ⟨nat_dyadic _,?_,nat_dyadic _,dyadics.zero_mem⟩
  change (if _ then (1:ℚ) else 0) ∈ dyadics
  split
  · exact nat_dyadic 1
  · exact dyadics.zero_mem

private theorem activation_valid (a b : Vector4) (ha : valid a) (hb : valid b) :
    valid (firstActivation (a,b)) :=
  ⟨hb.1,hb.2.1,nat_dyadic _,ha.2.2.1⟩

private theorem embedding_clock : ComputableInO embedding encPosition encoding
    (fun p => p.2+1) (fun p => p.2+1) := by
  apply ((rational_embedding_time.prod (ComputableInO.const (0:ℚ))).of_enc_eq
    (encC := encoding) (g := embedding) (fun _ => rfl)).mono 12
  all_goals
    intro p
    have := length_encNat_le_self p.2
    simp only [encPosition,length_encProd,encBool_apply,List.length_singleton] at *
    omega

private theorem activation_clock : ComputableInDegree firstActivation localEncoding encoding 2 2 := by
  have src := fst encoding encoding
  have pool := snd encoding encoding
  have pair := ((fst encState encField).comp src).prod ((fst encState encField).comp pool)
  exact ((rational_first_activation_time.comp pair).prod
    ((carrier_time.comp ((fst encState encField).comp src)).mono (d' := 2) (e' := 2))).of_enc_eq
    fun _ => rfl

/-- Two full saturated layers with the embedding, scores and first activation above.
The second activation emits a Boolean coordinate (0 or 1), read at position one. -/
structure Recognizer where
  output : Vector4 × Vector4 → Bool
  empty : Bool

def emit (b : Bool) : Vector4 := (⟨if b then 1 else 0,0,0⟩,0)

private theorem emit_valid (b : Bool) : valid (emit b) := by
  cases b
  · exact ⟨dyadics.zero_mem,dyadics.zero_mem,dyadics.zero_mem,dyadics.zero_mem⟩
  · exact ⟨nat_dyadic 1,dyadics.zero_mem,dyadics.zero_mem,dyadics.zero_mem⟩

def Recognizer.eval (M : Recognizer) (w : List Bool) : Bool :=
  if h : 0 < w.length then decide (0 < (emit (M.output (layer w ⟨0,h⟩,selected w))).1.mass) else M.empty

/-- Time certificates cover all encoded arguments, even ambient rationals. The
closure certificates restrict every scalar of the run to the paper's floats. -/
structure Recognizer.Certified (M : Recognizer) : Prop where
  embeds : ComputableInO embedding encPosition encoding (fun p => p.2+1) (fun p => p.2+1)
  firstScore : ComputableInDegree (fun _ : Vector4 × Vector4 => (0:ℚ)) localEncoding encField 2 2
  firstMap : ComputableInDegree firstActivation localEncoding encoding 2 2
  secondScore : ComputableInDegree (fun p : Vector4 × Vector4 => p.2.1.carrier) localEncoding encField 2 2
  lastMap : ComputableInDegree (emit ∘ M.output) localEncoding encoding 2 1
  outputsDyadic : ∀ b, valid (emit b)
  inputsDyadic : ∀ p, valid (embedding p)
  headDyadic : ∀ {n} (x : Fin n → Vector4), (∀ i, valid (x i)) → ∀ score, valid (dyadicHead x score)
  activationDyadic : ∀ a b, valid a → valid b → valid (firstActivation (a,b))

private theorem decision_clock {A : Set (List Bool)} (ha : A ∈ DTIME encBits (fun n => n^3)) :
    ComputableInDegree (indicator A ∘ readWord) encoding encBool 2 1 := by
  have machine := (computableInO_indicator_of_mem_DTIME ha).comp read_word_time.inO
  refine ⟨?_, ⟨1, fun s => by simp⟩⟩
  have cost (s : Vector4) : ((encoding s).length+1)^2 + (encBits (readWord s)).length^3
      ≤ 2 * (((encoding s).length+1)^2 + 1) := by
    have sq := (guarded s).trans (carrier_le s)
    have lin : wordWidth s ≤ (encoding s).length := by
      nlinarith [Nat.le_mul_self (wordWidth s)]
    simp only [encBits_apply,readWord,List.length_ofFn]
    nlinarith [Nat.mul_le_mul sq lin]
  exact ((machine.mono (T' := fun s => ((encoding s).length+1)^2)
    (S' := fun s => ((encoding s).length+1)^2) 2 cost cost).computableInDegree
    (d := 2) (e := 2) ⟨1,fun _ => by simp⟩ ⟨1,fun _ => by simp⟩ le_rfl).1

theorem cubic_dyadic_ahat {A : Set (List Bool)} (ha : A ∈ DTIME encBits (fun n => n^3)) :
    ∃ M : Recognizer, M.Certified ∧ ∀ w, M.eval w = true ↔ w ∈ A := by
  let M : Recognizer := ⟨fun p => indicator A (readWord p.2),indicator A []⟩
  refine ⟨M,⟨embedding_clock,(const (0:ℚ)).mono,activation_clock,
    (carrier_time.comp ((fst encState encField).comp (snd encoding encoding))).mono,
    ((of_finite (encIn := encBool) (encMid := encoding) emit).comp
      ((decision_clock ha).comp (snd encoding encoding))).mono,emit_valid,embedding_valid,
    fun x h s => head_dyadic x h s,activation_valid⟩,?_⟩
  intro w
  by_cases h : 0 < w.length
  · by_cases hw : w ∈ A <;> simp [Recognizer.eval,M,h,read_selected w h,indicator,emit,hw]
  · have nil : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [nil,Recognizer.eval,M,indicator]

theorem quadratic_dyadic_ahat {A : Set (List Bool)} (ha : A ∈ DTIME encBits (fun n => n^2)) :
    ∃ M : Recognizer, M.Certified ∧ ∀ w, M.eval w = true ↔ w ∈ A :=
  cubic_dyadic_ahat ((DTIME_pow_ssubset_DTIME_pow (a := 2) (b := 3) (by decide) (by decide)).le ha)

theorem theorem2_dyadic_counterexample :
    ∃ M : Recognizer, M.Certified ∧ {w | M.eval w = true} ∉ DTIME encBits (fun n => n^2) := by
  obtain ⟨A,ha,hout⟩ := Set.exists_of_ssubset
    (DTIME_pow_ssubset_DTIME_pow (a := 2) (b := 3) (by decide) (by decide))
  obtain ⟨M,cert,correct⟩ := cubic_dyadic_ahat ha
  exact ⟨M,cert,(Set.ext correct : {w | M.eval w = true} = A) ▸ hout⟩

#print axioms unit_weight
#print axioms read_selected
#print axioms head_dyadic
#print axioms read_word_time
#print axioms quadratic_dyadic_ahat
#print axioms cubic_dyadic_ahat
#print axioms theorem2_dyadic_counterexample
end Saturated.DyadicClock
