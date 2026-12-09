import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformTransformer

/-! Serialize the entire forward simulation, with every final state exposed
at its designated output ports. The length-zero run serializes the empty
network together with the shared constant gate. -/
namespace Threshold.Layout.TapeWriter.UniformTransformer
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (WidthRule)
open Dimensions (ScoreMachine Formula fields)
open TransformerSetup (budget setup_frame)

private def lastGate (r : WidthRule) (k : Nat) (hs : List Nat) : Formula :=
  Shape.bin .minus (Dimensions.prefixEnd r k hs) 1

private def gateCount (r : WidthRule) (k : Nat) (hs : List Nat) : Formula :=
  Shape.bin .minus (lastGate r k hs) (TransformerSetup.inputs k)+1

private def fullJobs (r : WidthRule) (k : Nat) (hs : List Nat) : List Dimensions.Binding :=
  [(0,TransformerSetup.inputs k),(1,gateCount r k hs),(9,.var .length),
   (10,TransformerSetup.inputs k),(11,lastGate r k hs)]

def fullGenerator (r : WidthRule) (k : Nat) (hs : List Nat) (embedding : ScoreMachine)
    (δ : LocalBanks.Stage → ScoreMachine) :=
  let js := fullJobs r k hs
  let a := LocalBanks.readerScratch r k hs
  let read := LocalBanks.savedReader r k hs embedding δ
  TransformerSetup.routines js (Callback.work a+5) (Callback.metadata js a read) (Callback.source js a read)

/-- Assemble a whole network from a saved-length gate reader. The final row
address is determined by the size, whether or not any output bit exists. -/
theorem write_full_net (js : List Dimensions.Binding) (a : Nat) (reader : Block (SavedGateCall.rank a+1))
    (xs : List Unit) (C : Net inputs outputs) (M space : Nat)
    (header : Dimensions.applyBindings xs.length js (Assign.zeros 32)=
      TransformerSetup.headerValues xs.length inputs (C.size+1) (inputs+C.size))
    (initBound : budget js xs.length≤M) (room : 1≤M) (cells : M.log2≤space)
    (read : Callback.ReadsNet reader C xs.length M) :
    (TransformerSetup.routines js (Callback.work a+5) (Callback.metadata js a reader)
      (Callback.source js a reader)).Emits xs (space+2) (Prefix.encode (compile C)) := by
  let target := inputs+C.size
  let count := min C.size (target-inputs)+1
  have countEq : count=C.size+1 := by simp [count,target,Nat.add_sub_cancel_left]
  obtain ⟨d,init,empty,len,num,tgt,clean⟩ := setup_frame js (Callback.work a+5) xs _ _ _ header
  rw [←countEq] at init
  have startRun := init.mono initBound
  have fit (j) : d.regs j≤M := startRun.finish j.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have supply := Callback.supplies_net js a reader C target xs.length M d fit empty len num tgt clean room (Nat.le_add_right ..) read
  have rows := emitCircuit_run supply fit (n := inputs) (startRun.finish 0)
    (startRun.finish (0 : Fin (_+1)).succ) (fun j => outputRow_valid _ _ _ _ j)
  rw [outputRow_full] at rows
  have run := compiled_run (startRun.seq rows)
  unfold Routines.Emits
  dsimp only
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨_,run.1.mono (fun _ h i => Nat.le_trans (h i) (Nat.add_le_add_right cells 2)),run.2⟩

theorem emits_full_circuit (r : WidthRule) (k : Nat) (hs : List Nat)
    (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (scale : Nat) :
    ∃ A, ∀ (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length)))
      (op : Arithmetic (width (r.bits xs.length))) (layers : List (Layer (r.bits xs.length))),
      layers.map Layer.heads=hs → LocalBanks.Computes xs.length k (r.bits xs.length) embedding δ scale φ op layers →
      (fullGenerator r k hs embedding δ).Emits xs (A*(xs.length.log2+2)+2)
        (Prefix.encode (compile (SharedDNF.Transformer.circuit xs.length φ op layers))) := by
  let js := fullJobs r k hs
  obtain ⟨P,poly,raw⟩ := LocalBanks.saved_transformer r k hs embedding δ scale
  obtain ⟨A,cells⟩ := ((TransformerSetup.budget_poly js).plus (poly.plus (.constant 1))).log_bound
  refine ⟨A,?_⟩
  intro xs φ op layers profile computes
  let n := xs.length
  let C := SharedDNF.Transformer.circuit n φ op layers
  have endEq : (Dimensions.prefixEnd r k hs).value (fields n)=n*k+1+C.size := by
    rw [Dimensions.prefix_value,←profile,←ScoreWires.prefix_size (n := n) φ op layers]
  have lastEq : (lastGate r k hs).value (fields n)=n*k+C.size := by
    change (Dimensions.prefixEnd r k hs).value (fields n)-1=_
    rw [endEq]; omega
  have countEq : (gateCount r k hs).value (fields n)=C.size+1 := by
    change (lastGate r k hs).value (fields n)-n*k+1=_
    rw [lastEq,Nat.add_sub_cancel_left]
  apply write_full_net js _ _ xs C (budget js n+(P n+1)) _
  · rw [←countEq,←lastEq]; rfl
  · exact Nat.le_add_right ..
  · omega
  · exact cells n
  · intro u slot valid
    obtain ⟨out,go,inp,ok⟩ := raw n φ op layers profile computes u slot valid []
    exact ⟨out,go.mono (by omega),inp,ok⟩

private theorem stack_depth (op : Arithmetic (width s)) (layers : List (Layer s)) (n : Nat) :
    (SharedDNF.Transformer.stack n op layers).depth≤(9+2*(FloatSumCircuit.circuit n s).depth)*layers.length := by
  induction layers with
  | nil => simp [SharedDNF.Transformer.stack, Net.depth]
  | cons L tail ih =>
    let heads := fun j => SharedDNF.AttentionHead.circuit n s op (L.score j)
    have sizes (i : Fin L.heads) : (heads i).size≤ScoreWires.headSpan n s := Nat.le_of_eq (ScoreWires.head_size ..)
    have depths (i : Fin L.heads) : (heads i).depth≤6+2*(FloatSumCircuit.circuit n s).depth :=
      Nat.le_of_eq (SharedDNF.AttentionHead.cost ..).1
    have bundle := (Net.bundle_cost heads sizes depths).2
    simp only [SharedDNF.Transformer.stack,Layer.circuit,Net.depth,(Net.lookup_cost ..).1,Nat.zero_max,
      List.length_cons,Nat.mul_succ]
    dsimp only [heads] at bundle
    omega

/-- The full uniform simulation with the depth of the actual summation circuit. -/
theorem theorem_two_full (r : WidthRule) (k : Nat) (hs : List Nat) (embedding : ScoreMachine)
    (δ : LocalBanks.Stage → ScoreMachine) (scale : Nat) :
    ∃ A P, Polynomial P ∧ ∀ (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length)))
      (op : Arithmetic (width (r.bits xs.length))) (layers : List (Layer (r.bits xs.length))),
      layers.map Layer.heads=hs → LocalBanks.Computes xs.length k (r.bits xs.length) embedding δ scale φ op layers →
      let n := xs.length
      let C := SharedDNF.Transformer.circuit n φ op layers
      (fullGenerator r k hs embedding δ).Emits xs (A*(n.log2+2)+2) (Prefix.encode (compile C)) ∧
      n*k+1+C.size≤P n ∧ ∀ i : Fin (n*width (r.bits n)),
      (∀ x, Prefix.eval (compile C) x (port C i)=SharedDNF.Transformer.run op layers (SharedDNF.Transformer.embedded φ x) i) ∧
      Prefix.levels (compile C) (port C i)≤3+(9+2*(FloatSumCircuit.circuit n (r.bits n)).depth)*hs.length := by
  obtain ⟨A,write⟩ := emits_full_circuit r k hs embedding δ scale
  let endAddr := Dimensions.prefixEnd r k hs
  refine ⟨A,fun n => endAddr.bound (n+1),endAddr.bound_poly (.plus .variable (.constant 1)),?_⟩
  intro xs φ op layers arch computes n C
  have extent : endAddr.value (fields n)=n*k+1+C.size := by
    rw [Dimensions.prefix_value,←arch,←ScoreWires.prefix_size (n := n) φ op layers]
  refine ⟨write xs φ op layers arch computes,extent ▸ endAddr.value_le Dimensions.fields_bound,?_⟩
  intro i
  refine ⟨fun x => (compile_eval C x i).trans (congrFun (SharedDNF.Transformer.correct φ op layers x) i),?_⟩
  have covered : Covered C 0 1 := ⟨covered_dnf _,covered_of_le _ (by rw [Net.ofDNF_depth]; decide)⟩
  apply Nat.le_trans (compile_depth_of_covered C covered i)
  have depth := stack_depth op layers n
  have len : layers.length=hs.length := arch ▸ (List.length_map _).symm
  simp only [C,SharedDNF.Transformer.circuit,Net.depth,Net.ofDNF_depth]
  rw [←len]
  exact Nat.add_le_add_left depth 3

/-- Corollary 2.1 for the fixed effective architecture. On every unary input
the same finite machine emits one polynomial-size circuit. All designated
ports compute their state bits and have depth at most 3 + 49 times the layer count. -/
theorem corollary_two_one (r : WidthRule) (k : Nat) (hs : List Nat) (embedding : ScoreMachine)
    (δ : LocalBanks.Stage → ScoreMachine) (scale : Nat) :
    ∃ A P, Polynomial P ∧ ∀ (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length)))
      (op : Arithmetic (width (r.bits xs.length))) (layers : List (Layer (r.bits xs.length))),
      layers.map Layer.heads=hs → LocalBanks.Computes xs.length k (r.bits xs.length) embedding δ scale φ op layers →
      let n := xs.length
      let C := SharedDNF.Transformer.circuit n φ op layers
      (fullGenerator r k hs embedding δ).Emits xs (A*(n.log2+2)+2) (Prefix.encode (compile C)) ∧
      n*k+1+C.size≤P n ∧ ∀ i : Fin (n*width (r.bits n)),
      (∀ x, Prefix.eval (compile C) x (port C i)=SharedDNF.Transformer.run op layers (SharedDNF.Transformer.embedded φ x) i) ∧
      Prefix.levels (compile C) (port C i)≤3+49*hs.length := by
  obtain ⟨A,P,poly,sim⟩ := theorem_two_full r k hs embedding δ scale
  refine ⟨A,P,poly,?_⟩
  intro xs φ op layers arch computes n C
  obtain ⟨write,size,ports⟩ := sim xs φ op layers arch computes
  refine ⟨write,size,fun i => ⟨(ports i).1,?_⟩⟩
  have factor : 9+2*(FloatSumCircuit.circuit n (r.bits n)).depth≤49 := by
    have := (FloatSumCircuit.cost n (r.bits n)).1
    omega
  exact Nat.le_trans (ports i).2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ factor) 3)

#print axioms write_full_net
#print axioms emits_full_circuit
#print axioms theorem_two_full
#print axioms corollary_two_one
end Threshold.Layout.TapeWriter.UniformTransformer
