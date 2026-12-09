import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixWriterCallbacks

/-! The single-output logspace-uniform simulation (§6). A fixed architecture,
width rule, output address rule and space-bounded local transducers determine
one finite program for all sequence lengths. -/
namespace Threshold.Layout.TapeWriter.UniformTransformer
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open SharedDNF.UniformDNF.Controller.CounterMachine (Block)
open ScoreWires (WidthRule)
open Dimensions (ScoreMachine Formula fields)
open TransformerSetup (jobs)

def generator (r : WidthRule) (k : Nat) (hs : List Nat) (selected : Formula)
    (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) :=
  let js := jobs r k hs selected
  let a := LocalBanks.readerScratch r k hs
  let read := LocalBanks.savedReader r k hs embedding δ
  TransformerSetup.routines js (Callback.work a+5) (Callback.metadata js a read) (Callback.source js a read)

theorem emits_circuit (r : WidthRule) (k K : Nat) (hs : List Nat) (selected : Formula)
    (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (scale : Nat) :
    ∃ A, ∀ (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (layers : List (Layer (r.bits xs.length))) (heads : ∀ L ∈ layers, L.heads≤K)
      (bit : Fin (xs.length*width (r.bits xs.length))),
      layers.map Layer.heads=hs → selected.value (fields xs.length)=bit.val →
      LocalBanks.Computes xs.length k (r.bits xs.length) embedding δ scale φ op layers →
      let v := transformer xs.length K φ op layers heads bit
      (generator r k hs selected embedding δ).Emits xs (A*(xs.length.log2+2)+2) (Prefix.encode v.focused.2) := by
  let js := jobs r k hs selected
  let a := LocalBanks.readerScratch r k hs
  let read := LocalBanks.savedReader r k hs embedding δ
  obtain ⟨P,poly,raw⟩ := LocalBanks.saved_transformer r k hs embedding δ scale
  obtain ⟨A,run⟩ := TransformerSetup.writer_from_reserved_rows r k K hs selected (Callback.work a+5)
    (fun n => P n+1) (poly.plus (.constant 1))
  refine ⟨A,?_⟩
  intro xs φ op layers heads bit arch index computes v
  let n := xs.length
  have bounds := ScoreWires.transformer_tail (n := n) φ op layers (n*k+1) Fin.val
  have target : v.inputs≤(port v.net v.selected).val := by
    change n*k≤output (SharedDNF.Transformer.circuit n φ op layers) (n*k+1) Fin.val bit
    rw [bounds.2]
    have fit := bounds.1
    omega
  apply run (Callback.metadata js a read) (Callback.source js a read) xs φ op layers heads bit arch index
  intro host fit empty len num tgt clean
  have rows : v.rows=outputRow v.inputs v.net.size (port v.net v.selected).val (netRow v.net) := by
    unfold Instance.rows; rw [funext (v.layout.correct _ _)]; rfl
  rw [rows]
  apply Callback.supplies_net js a read v.net _ n _ host fit empty len num tgt clean (by omega) target
  intro u slot valid
  obtain ⟨out,exec,inp,correct⟩ := raw n φ op layers arch computes u slot valid []
  exact ⟨out,exec.mono (by dsimp only [n]; omega),inp,correct⟩

/-- Theorem 2. The same serialized circuit that is emitted on unary input
computes the selected output and obeys the §5 size and depth bounds. -/
theorem theorem_two (r : WidthRule) (k K : Nat) (hs : List Nat) (selected : Formula)
    (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (scale : Nat) :
    ∃ A, ∀ (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (layers : List (Layer (r.bits xs.length))) (heads : ∀ L ∈ layers, L.heads≤K)
      (bit : Fin (xs.length*width (r.bits xs.length))) (c : Nat),
      layers.map Layer.heads=hs → selected.value (fields xs.length)=bit.val →
      LocalBanks.Computes xs.length k (r.bits xs.length) embedding δ scale φ op layers →
      width (r.bits xs.length)≤c*xs.length.log2 →
      let n := xs.length
      let v := transformer n K φ op layers heads bit
      let circuit := v.focused
      (generator r k hs selected embedding δ).Emits xs (A*(n.log2+2)+2) (Prefix.encode circuit.2) ∧
      (∀ x, Prefix.readCVP (Prefix.cvp circuit.2 x)=some (SharedDNF.Transformer.run op layers (SharedDNF.Transformer.embedded φ x) bit)) ∧
      circuit.1+1-n*k≤SharedDNF.Transformer.sizeBound k K hs.length c n+1 ∧
      Prefix.levels circuit.2 (Fin.last circuit.1)≤3+(9+2*(FloatSumCircuit.circuit n (r.bits n)).depth)*hs.length := by
  obtain ⟨A,write⟩ := emits_circuit r k K hs selected embedding δ scale
  refine ⟨A,?_⟩
  intro xs φ op layers heads bit c arch index computes precision n v circuit
  have sim := SharedDNF.Transformer.serialized_theorem_one φ op layers precision heads bit
  have depth : hs.length=layers.length := arch ▸ List.length_map _
  rw [depth]
  exact ⟨write xs φ op layers heads bit arch index computes,sim⟩

#print axioms emits_circuit
#print axioms theorem_two
end Threshold.Layout.TapeWriter.UniformTransformer
