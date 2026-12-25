import Research.LanguageFamilies.PathGrammar
import Research.LanguageFamilies.PairCertificate
import Research.LanguageFamilies.Widths
import NNExpressivity
import Papers.«13-2106.16213v3-SaturatedTransformers».lean.DyadicQuadraticClock

/-! Expected propositions for public claim interfaces. These definitions refer to model
and task semantics independently of the proofs registered in the catalog. -/

namespace Threshold.Layout.TapeWriter.UniformTransformer
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (WidthRule)
open Dimensions (ScoreMachine Formula fields)
open TransformerSetup (budget setup_frame)

def effectiveToThreshold : Prop :=
    ∀ (r : WidthRule) (k : Nat) (hs : List Nat) (embedding : ScoreMachine)
    (δ : LocalBanks.Stage → ScoreMachine) (scale : Nat),
    ∃ A P, Polynomial P ∧ ∀ (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length)))
      (op : Arithmetic (width (r.bits xs.length))) (layers : List (Layer (r.bits xs.length))),
      layers.map Layer.heads=hs → LocalBanks.Computes xs.length k (r.bits xs.length) embedding δ scale φ op layers →
      let n := xs.length
      let C := SharedDNF.Transformer.circuit n φ op layers
      (fullGenerator r k hs embedding δ).Emits xs (A*(n.log2+2)+2) (Prefix.encode (compile C)) ∧
      n*k+1+C.size≤P n ∧ ∀ i : Fin (n*width (r.bits n)),
      (∀ x, Prefix.eval (compile C) x (port C i)=SharedDNF.Transformer.run op layers (SharedDNF.Transformer.embedded φ x) i) ∧
      Prefix.levels (compile C) (port C i)≤3+49*hs.length

end Threshold.Layout.TapeWriter.UniformTransformer

namespace Research.ParityUniform
open Threshold Threshold.Layout
open TapeWriter.UniformTransformer (fullGenerator corollary_two_one)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open FloatAccumulator (width)
open Threshold.Prefix.PositionAttention (precision)
open ParityBitModel ParityLocalWords

def indexedPrefixes : Prop :=
    ∃ A P, Polynomial P ∧ ∀ xs : List Unit, let n := xs.length
      generator.Emits xs (A*(n.log2+2)+2) (Prefix.encode (compile (net n))) ∧
      n*1+1+(net n).size≤P n ∧ ∀ i : Fin n,
        Prefix.levels (compile (net n)) (prefixPort i)≤52 ∧
        ∀ x : Nat → Bool, Prefix.eval (compile (net n)) (raw x) (prefixPort i)=
          NNExpressivity.prefixParity x i.val

end Research.ParityUniform

namespace Research.ParityDecision
open Threshold Threshold.Layout Threshold.Layout.TapeWriter
open SharedDNF.UniformDNF.Controller.CounterMachine
open ParityBitModel ParityUniform
open FloatAccumulator (width)
open Threshold.Prefix.PositionAttention (precision)
open TransformerSetup (budget setup_frame)

def indexedDecision : Prop :=
    ∃ A P, Polynomial P ∧ ∀ xs : List Unit, let n := xs.length
      let c := decision n
      (∃ stop, Steps (physicalStep writer.program) (Within (A*(n.log2+2)+2))
        (encode ((cold xs).atPC (writer.asm Fin.succ 0).entry))
        ((Prefix.encode c.2).map symbol) stop ∧ physicalStep writer.program stop=none) ∧
      c.1+1≤P n ∧ Prefix.levels c.2 (Fin.last c.1)≤52 ∧
      ∀ x : Nat → Bool, Prefix.readCVP (Prefix.cvp c.2 (raw x)) =
        some (NNExpressivity.finalParity ((List.range n).map x))

end Research.ParityDecision

namespace NNExpressivity

def finiteWordDecision : Prop :=
    ∀ (xs : List Bool),
    Threshold.Prefix.readCVP (Threshold.Prefix.cvp (decision xs.length).2
      (Research.ParityBitModel.raw (fun i => xs[i]?.getD false))) = some (finalParity xs)

end NNExpressivity

namespace Saturated.QuadraticClock
open Turing.MultiTapeTM ComputableInDegree Cslib.Complexity

def rationalObstruction : Prop :=
    ∃ M : TwoLayerRational, M.LocalClocks ∧
      {w | M.eval w = true} ∉ DTIME encBits (fun n => n^2)

end Saturated.QuadraticClock

namespace Saturated.DyadicClock
open QuadraticClock Finset Turing.MultiTapeTM ComputableInDegree Cslib.Complexity

def dyadicObstruction : Prop :=
    ∃ M : Recognizer, M.Certified ∧ {w | M.eval w = true} ∉ DTIME encBits (fun n => n^2)

end Saturated.DyadicClock

/-! Public acceptance interfaces for the language family explorer. -/
namespace NNExpressivity.Families.Contracts

def lf_recurrent_classes : Prop :=
  ∀ {A : Type} [Fintype A],
    {L : Language A | RNNFinite relu L} = Regular A ∧
    {L : Language A | RNNFinite sigmoid L} = Regular A ∧
    {L : Language A | RNNFinite Real.tanh L} = Regular A ∧
    {L : Language A | GRUFinite L} = Regular A ∧
    {L : Language A | DenseLSTMFinite L} = Regular A

def lf_dfa_widths : Prop :=
  ∀ {A Q : Type} [Fintype A] [Fintype Q] (D : DFA A Q),
    let q := Fintype.card Q
    let s := Fintype.card A
    (∃ (J : Type) (_ : Fintype J) (R : RNN A J), Fintype.card J = q*s+1 ∧
        (R.machine relu).accepts = D.accepts ∧ FiniteOrbit (R.machine relu)) ∧
    (∀ φ ∈ ({sigmoid, Real.tanh} : Set (ℝ → ℝ)),
        ∃ (J : Type) (_ : Fintype J) (R : RNN A J), Fintype.card J = 2*(q*s+1) ∧
          (R.machine φ).accepts = D.accepts ∧ FiniteOrbit (R.machine φ)) ∧
    (∃ (J : Type) (_ : Fintype J) (G : GRU A J), Fintype.card J = q*(s+1) ∧
        G.machine.accepts = D.accepts ∧ FiniteOrbit G.machine) ∧
    (∃ (J : Type) (_ : Fintype J) (M : LSTM A J), Fintype.card J = 2*(q*s+1) ∧
        M.machine.accepts = D.accepts ∧ FiniteOrbit M.machine)

def lf_regular_lt_stack : Prop :=
  Regular Char ⊂ Stack Char

def lf_stack_lt_path : Prop :=
  Stack Char ⊂ Path Char

def lf_scan_lt_regular : Prop :=
  Mamba1 Bool ⊂ Regular Char

def lf_gated_lt_regular : Prop :=
  NumericDelta.Gated ⊂ Regular Char

def lf_scan_gated_incomparable : Prop :=
  (¬ Mamba1 Bool ⊆ NumericDelta.Gated) ∧ (¬ NumericDelta.Gated ⊆ Mamba1 Bool)

def lf_hard_to_frames : Prop :=
  Stack Char ⊆ Persistent Char

def lf_frames_to_hard : Prop :=
  Persistent Char ⊆ Stack Char

def lf_mamba_to_two : Prop :=
  Mamba1 Bool ⊆ Mamba2 Bool

def lf_two_to_mamba : Prop :=
  Mamba2 Bool ⊆ Mamba1 Bool

def lf_pair_inclusion : Prop :=
  ∀ a b : Setup, a.languages ⊆ b.languages ↔
    Profile.included a.profile b.profile = true

def lf_path_eq_context_free : Prop :=
  ∀ (A : Type) [Fintype A], Path A = {L : Language A | L.IsContextFree}

end NNExpressivity.Families.Contracts
