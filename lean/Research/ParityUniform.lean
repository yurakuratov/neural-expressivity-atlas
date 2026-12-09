import Research.ParityLocalWords

/-! Instantiate the full-circuit generator of paper 01 with the four fixed
local programs of the advice-free, one-layer PARITY transformer. -/
namespace Research.ParityUniform
open Threshold Threshold.Layout
open TapeWriter.UniformTransformer (fullGenerator corollary_two_one)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open FloatAccumulator (width)
open Threshold.Prefix.PositionAttention (precision)
open ParityBitModel ParityLocalWords

private def bank (e : LookupFormula.Expr) (h : LookupFormula.extra e<5) : Dimensions.ScoreMachine :=
  ⟨1,LookupFormula.machine e h,0⟩

def embeddingBank := bank embedExpr (by decide)
def banks : LocalBanks.Stage → Dimensions.ScoreMachine
  | .score _ _ => bank scoreExpr (by decide)
  | .weight _ _ => bank weightExpr (by decide)
  | .activation _ _ => bank activationExpr (by decide)

private theorem onlyLayer {pre post : List α} (h : [a]=pre++b::post) : a=b := by
  cases pre with
  | nil => exact (List.cons.inj h).1
  | cons c pre =>
    have := congrArg List.length h
    simp at this

theorem local_programs : ∃ L, ∀ n, let b := precision n
    LocalBanks.Computes n 1 (b+1) embeddingBank banks L (embedding b) (arithmetic b) [layer b] := by
  obtain ⟨A,emb⟩ := LookupFormula.answers embedExpr (by decide)
  obtain ⟨B,sco⟩ := LookupFormula.answers scoreExpr (by decide)
  obtain ⟨C,wei⟩ := LookupFormula.answers weightExpr (by decide)
  obtain ⟨D,act⟩ := LookupFormula.answers activationExpr (by decide)
  let L := A+B+C+D
  refine ⟨L,fun n => ?_⟩
  let b := precision n
  constructor
  · intro i t
    exact emb L (by dsimp [L]; omega) _ _ _ (embed_word i t)
  · intro pre l post h i x
    obtain rfl := onlyLayer h
    apply sco L (by dsimp [L]; omega)
    intro r j eq; subst x; exact score_word b r j
  · intro pre l post h i x
    obtain rfl := onlyLayer h
    apply wei L (by dsimp [L]; omega)
    intro r j eq; subst x
    exact weight_word b r j (by dsimp [b,Threshold.Prefix.PositionAttention.precision]; omega)
  · intro pre l post h x
    obtain rfl := onlyLayer h
    apply act L (by dsimp [L]; omega)
    intro r j eq; subst x; exact activation_word b r j

def net (n : Nat) := let b := precision n
  SharedDNF.Transformer.circuit n (embedding b) (arithmetic b) [layer b]

def prefixPort (i : Fin n) := port (net n) (outputBit i (precision n))

/-- The circuit stores the state words in its last block of gates. The XOR
bit is the first bit of the selected word. -/
theorem prefix_address (i : Fin n) :
    (prefixPort i).val=n*1+1+(net n).size-n*width (precision n+1)+width (precision n+1)*i.val := by
  let b := precision n
  exact ((ScoreWires.transformer_tail (n:=n) (embedding b) (arithmetic b) [layer b] (n*1+1) Fin.val).2
    (outputBit i b)).trans (by simp [outputBit,SharedDNF.Embedding.address]; rfl)

def generator := fullGenerator rule 1 [1] embeddingBank banks

/-- One fixed generator emits a polynomial-size threshold circuit on every
unary length. Every prefix port has depth at most 52 and evaluates to XOR
on the actual, one-bit-per-token input. -/
theorem uniform_prefix_parity :
    ∃ A P, Polynomial P ∧ ∀ xs : List Unit, let n := xs.length
      generator.Emits xs (A*(n.log2+2)+2) (Prefix.encode (compile (net n))) ∧
      n*1+1+(net n).size≤P n ∧ ∀ i : Fin n,
        Prefix.levels (compile (net n)) (prefixPort i)≤52 ∧
        ∀ x : Nat → Bool, Prefix.eval (compile (net n)) (raw x) (prefixPort i)=
          ((List.range (i.val+1)).map x).foldr Bool.xor false := by
  obtain ⟨L,localOK⟩ := local_programs
  obtain ⟨A,P,poly,cert⟩ := corollary_two_one rule 1 [1] embeddingBank banks L
  refine ⟨A,P,poly,fun xs => ?_⟩
  have h := cert xs
  dsimp only at h
  rw [field_width] at h
  let b := precision xs.length
  obtain ⟨gen,size,ports⟩ := h (embedding b) (arithmetic b) [layer b] rfl (localOK xs.length)
  exact ⟨gen,size,fun i => ⟨(ports (outputBit i b)).2,fun x =>
    ((ports (outputBit i b)).1 (raw x)).trans (run_bit i x)⟩⟩

/-- Read all the designated ports of one generated circuit. -/
def prefixes (n : Nat) (x : Nat → Bool) := List.ofFn fun i : Fin n =>
  Prefix.eval (compile (net n)) (raw x) (prefixPort i)

theorem agrees_with_tracker (n : Nat) (x : Nat → Bool) :
    prefixes n x=((PositionlessAttention.Network.layer (.embed id)
      (TrackingNetwork.realize TrackingNetwork.parityLayer n)).eval (TrackingNetwork.indexed n x)).map Prod.snd := by
  rw [TrackingNetwork.network_parity]
  apply List.ext_getElem (by simp [prefixes])
  intro i hi _
  simp only [prefixes,List.length_ofFn] at hi
  simp only [prefixes,List.getElem_ofFn,List.getElem_map,List.getElem_range]
  exact ((compile_eval _ _ _).trans (congrFun (SharedDNF.Transformer.correct _ _ _ _) _)).trans (run_bit ⟨i,hi⟩ x)

theorem final_parity (n : Nat) (x : Nat → Bool) :
    ((prefixes n x).getLast?).getD false=((List.range n).map x).foldr Bool.xor false := by
  rw [agrees_with_tracker]
  exact TrackingNetwork.network_final_parity .. 

#print axioms uniform_prefix_parity
#print axioms prefix_address
#print axioms agrees_with_tracker
#print axioms final_parity
end Research.ParityUniform
