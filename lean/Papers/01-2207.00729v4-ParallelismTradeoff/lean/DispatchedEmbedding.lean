import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedContribution
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.EmbeddingGateReader
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SavedGateCall

/-! Install the position-dependent embedding reader alongside the sum readers.
The region dispatcher passes its saved binary length to the embedding machine. -/
namespace Threshold.Layout.EmbeddingReader
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open Threshold.Layout.LocalLookup
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAccumulator (width)
open Dimensions (dimensionRegisters low lowView)
open Regions (Region)
open ScoreWires (WidthRule)

private def moveSlot (b : Nat) : Assign.Code (dimensionRegisters b) :=
  (Assign.set (low b 8) (.reg (low b 5))).seq (Assign.set (low b 5) (.const 0))

private theorem slot_run (b : Nat) (n addr wanted : Nat) (hw : wanted ≤ M)
    (fit : (SavedGateCall.seed b n addr wanted []).Fits M) :
    Exec M (moveSlot b).block.lift (SavedGateCall.seed b n addr wanted []) []
      ((Assign.store (Dimensions.seed b (Dimensions.request [] 0 addr wanted))).push n) := by
  let v := Dimensions.seed b (RoutedLookup.request [] addr wanted)
  have vf : v.Fits M := fun i => (Assign.store_reg v i) ▸ fit (Assign.reg i).succ
  have go := ((moveSlot b).run v vf (by exact ⟨⟨hw,Nat.zero_le _,hw⟩,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)).1
  have eq : (moveSlot b).eval v=Dimensions.seed b (Dimensions.request [] 0 addr wanted) := by
    refine Data.eq_regs rfl ?_
    intro j
    refine Fin.addCases (m := 32) (fun i => ?_) (fun t => ?_) j
    · revert i
      iterate 32
        refine Fin.cases (by rfl) ?_
      exact fun j => j.elim0
    · have off (i : Fin 32) : Fin.natAdd 32 t ≠ low b i := by
        intro e; have h := congrArg Fin.val e; change 32+t.val=i.val at h; have := i.isLt; omega
      simp only [moveSlot,Assign.Code.eval,Assign.set,LookupWires.reg_write,ite_eq_right (off _)]
      simp only [v,Dimensions.seed,Fin.addCases_right]
  rw [eq] at go
  exact go.push (fit 0)

private def innerWidth (r : WidthRule) (k : Nat) := Dimensions.extra (jobs r k)
def work (r : WidthRule) (k : Nat) := innerWidth r k+6

private def localReader (r : WidthRule) (k : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q) :=
  ((moveSlot (innerWidth r k)).block.lift).seq (machine r k δ entry).fromLength

private theorem enough (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat) :
    innerWidth r k+6 ≤ Regions.scratch r k hs (ContributionRows.workspace r (work r k+extra)) :=
  Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)))

abbrev registers (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat := 0) := ContributionRows.registers r k hs (work r k+extra)
def handler (r : WidthRule) (k : Nat) (hs : List Nat) {extra : Nat} (δ : LocalLookup.Program Q) (entry : Fin Q)
    (other : Region → Block (registers r k hs extra)) : Region → Block (registers r k hs extra)
  | .embedding => SavedGateCall.adapter _ _ (enough r k hs extra) (localReader r k δ entry)
  | e => other e

def combinedWith (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (other : Region → Block (registers r k hs extra)) :=
  ContributionRows.machineWith r k hs (work r k+extra) (handler r k hs δ entry other)

abbrev combined (r : WidthRule) (k : Nat) (hs : List Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (other : Region → Block (registers r k hs)) := combinedWith r k hs 0 δ entry other

private def globalBound (r : WidthRule) (k : Nat) (hs : List Nat) (L Q n : Nat) :=
  Regions.budget r k hs (.lit (lookupArity k)) n+counterBudget r k L Q n

private theorem globalBound_poly (r : WidthRule) (k : Nat) (hs : List Nat) (L Q : Nat) :
    Polynomial (globalBound r k hs L Q) := .plus (Regions.budget_poly ..) (counterBudget_poly ..)

def ReadsEmbedding (r : WidthRule) (k : Nat) (hs : List Nat) (extra L : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (prog : Block (registers r k hs extra)) (A : Nat) : Prop :=
  ∀ (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (ls : List (Layer (r.bits xs.length))) (g : Fin (NetAt xs.length φ).size) (wanted : Nat),
      ls.map Layer.heads=hs → wanted ≤ lookupArity k → Computes δ entry (L*(inputWidth xs.length k+1)) xs.length φ →
      let n := xs.length
      let u := g.castAdd (SharedDNF.Transformer.stack n op ls).size
      let addr := n*k+1+g.val
      ∃ out, Steps (physicalStep prog.tableProgram) (Within (A*(n.log2+2)+2))
        (encode ((Regions.initial r k hs (ContributionRows.workspace r (work r k+extra)) xs addr wanted).atPC
          (prog.table Fin.succ 0).entry)) [] (encode ((Assign.store out).atPC 0)) ∧
        physicalStep prog.tableProgram (encode ((Assign.store out).atPC 0))=none ∧
        Regions.CounterRun A n prog (Regions.initial r k hs (ContributionRows.workspace r (work r k+extra)) xs addr wanted) (Assign.store out) ∧
        ScoreWires.Result (lowView out) (netRow (SharedDNF.Transformer.circuit n φ op ls) u) wanted

/-- One unary-input machine finds each embedding gate in the entire stack,
including the one-based position needed by a position-dependent embedding. -/
theorem dispatched_embedding (r : WidthRule) (k : Nat) (hs : List Nat) (L : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (extra : Nat := 0) : ∃ A, ∀ other, ReadsEmbedding r k hs extra L δ entry (combinedWith r k hs extra δ entry other) A := by
  obtain ⟨A,cells⟩ := (globalBound_poly r k hs L Q).log_bound
  refine ⟨A,?_⟩
  intro other xs φ op ls g wanted arch ord computes
  let n := xs.length
  let addr := n*k+1+g.val
  let u := g.castAdd (SharedDNF.Transformer.stack n op ls).size
  let gate := netRow (SharedDNF.Transformer.circuit n φ op ls) u
  let a := Regions.scratch r k hs (ContributionRows.workspace r (work r k+extra))
  let M := globalBound r k hs L Q n
  let cap : Dimensions.Formula := .lit (lookupArity k)
  have size : (Regions.size r k .embedding).value (Dimensions.fields n)=(NetAt n φ).size := by
    rw [Net.ofDNF_size,SharedDNF.Embedding.circuit_size]
    simp only [Regions.size,Shape.value_add,Shape.value_mul,Shape.value_lit,Shape.value_var,Dimensions.fields,
      Dimensions.stateWidth_value]; rfl
  have base : Regions.span r k n [.inputs,.anchor]=n*k+1 := by simp [Regions.span,Dimensions.Routing.span,Regions.size,Dimensions.fields]; rfl
  have valid : addr<Regions.span r k n (Regions.table hs) := by
    rw [←arch,Regions.covers_circuit r k n φ op]
    exact Nat.add_lt_add_left u.isLt _
  let handlers := SumBank.handlerWith r k hs (extra := ContributionRows.work r+(work r k+extra))
    (ContributionRows.inside r k hs (extra := work r k+extra) (handler r k hs δ entry other))
  let post (d : Data (registers r k hs extra)) := ∃ out, d=Assign.store out ∧ ScoreWires.Result (lowView out) gate wanted
  have call := Regions.dispatch_at (trace := []) r k hs (ContributionRows.workspace r (work r k+extra)) cap xs addr wanted
    [.inputs,.anchor] .embedding (Regions.layers 0 hs) rfl (by rw [base]; exact Nat.le_add_right ..)
    (by rw [base,size]; exact Nat.add_lt_add_left g.isLt _) valid ord (M := M) (Nat.le_add_right ..) post handlers
  obtain ⟨_,go,out,rfl,ok⟩ := call (by
    intro z fit ready
    obtain ⟨localOut,raw,_,ok⟩ := embedding_from_length r k L δ entry n φ op ls g wanted ord computes []
    let b := innerWidth r k
    have localCap : counterBudget r k L Q n ≤ M := Nat.le_add_left ..
    have raw' := raw.mono localCap
    have room (i : Fin 32) := (congrArg (fun v : Data 32 => v.regs i) ready)
    have bound (i : Fin 32) : (Regions.prepared n addr wanted (Regions.span r k n [.inputs,.anchor]) 2).regs i ≤ M :=
      Nat.le_trans (Nat.le_of_eq (room i).symm) (fit (low a i))
    have nM : n ≤ M := bound 0
    have wM : wanted ≤ M := bound 5
    have addrM : addr ≤ M := bound 13
    have sf : (SavedGateCall.seed b n addr wanted []).Fits M := by
      apply push_fits nM
      apply Assign.store_fits
      refine Fin.addCases (m := 32) (fun i => ?_) (fun t => by simp [Dimensions.seed]) 
      · simp only [Dimensions.seed,Fin.addCases_left,RoutedLookup.request]
        split <;> first | exact addrM | split <;> first | exact wM | exact Nat.zero_le _
    have entire := (slot_run b n addr wanted wM sf).seq raw'
    obtain ⟨out,path,ok⟩ := SavedGateCall.adapter_run b _ (enough r k hs extra) (localReader r k δ entry) z fit ready entire ok
    exact ⟨_,path,out,rfl,ok⟩)
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨out,?_,?_,⟨_,cells n,go⟩,ok⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

/-- Installing the embedding preserves both previously verified sum handlers. -/
theorem combined_sums (r : WidthRule) (k : Nat) (hs : List Nat) (δ : LocalLookup.Program Q) (entry : Fin Q) (extra : Nat := 0) :
    ∃ A B, ∀ other,
      ContributionRows.ReadsContributions r k hs (work r k+extra) (combinedWith r k hs extra δ entry other) A ∧
      SumBank.ReadsOutputs r k hs (ContributionRows.work r+(work r k+extra)) (combinedWith r k hs extra δ entry other) B := by
  obtain ⟨A,contributions⟩ := ContributionRows.routed_contribution_reader r k hs (work r k+extra)
  obtain ⟨B,outputs⟩ := ContributionRows.routed_sum_outputs r k hs (work r k+extra)
  exact ⟨A,B,fun other => ⟨contributions (handler r k hs δ entry other),outputs (handler r k hs δ entry other)⟩⟩

#print axioms combined_sums
#print axioms dispatched_embedding
end Threshold.Layout.EmbeddingReader
