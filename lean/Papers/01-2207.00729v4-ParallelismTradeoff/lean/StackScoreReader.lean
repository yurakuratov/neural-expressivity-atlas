import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.GlobalGateRouting
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerLayerRows

/-! One tape machine reads score gates from every layer of a fixed architecture. -/
namespace Threshold.Layout.Dimensions.Routing
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (WidthRule ScoreNet)
open FloatAccumulator (width)

private def handler (banks : Fin count → Fin K → ScoreMachine) (tag : Fin (count+4)) : Block 32 :=
  if h : 3 ≤ tag.val ∧ tag.val-3<count then
    locate.block.seq (selectMachine (banks ⟨tag.val-3,h.2⟩))
  else .skip

def stackReader (r : WidthRule) (k : Nat) (hs : List Nat) (banks : Fin hs.length → Fin K → ScoreMachine) :=
  (router r k hs).seq ((dispatch 16 (handler banks)).rename (port32 (extra (jobs r k hs))))

private def prefixBudgets (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q : Nat) (indices : List Nat) (n : Nat) :=
  (indices.map (fun i => scoreBudget r k (hs.take i) K L Q n)).sum

private theorem budgets_poly (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q : Nat) (indices : List Nat) :
    Polynomial (prefixBudgets r k hs K L Q indices) := by
  induction indices with
  | nil => exact .constant 0
  | cons i _ ih => exact .plus (scoreBudget_poly ..) ih

private theorem budget_le (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q n : Nat) (indices : List Nat)
    (mem : i ∈ indices) : scoreBudget r k (hs.take i) K L Q n ≤ prefixBudgets r k hs K L Q indices n := by
  induction indices with
  | nil => contradiction
  | cons a tl ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · subst a; exact Nat.le_add_right ..
    · exact Nat.le_trans (ih rest) (Nat.le_add_left ..)

/-- The query contains just the absolute gate address and incoming-wire ordinal.
The proof identifies the layer and head for the specification. The physical
transition table uses only the architecture, precision rule and score machines. -/
theorem stack_score_reader (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q : Nat) :
    ∃ A, ∀ (banks : Fin hs.length → Fin K → ScoreMachine) (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (idx : Fin hs.length) (i : Fin layer.heads) (g : Fin (ScoreNet xs.length (layer.score i)).size) (wanted : Nat),
      (before++layer::after).map Layer.heads=hs → idx.val=before.length → (heads : layer.heads ≤ K) →
      (∀ j, (banks idx j).states ≤ Q) → wanted ≤ lookupArity (width (r.bits xs.length)+width (r.bits xs.length)) →
      (∀ (j : Fin layer.heads) w, Answers (banks idx (j.castLE heads)).step
        (L*((width (r.bits xs.length)+width (r.bits xs.length))+1))
        (banks idx (j.castLE heads)).entry w (List.ofFn (SharedDNF.AttentionScores.lookup (layer.score j) w))) →
      let n := xs.length
      let C := SharedDNF.Transformer.circuit n φ op before
      let full := SharedDNF.Transformer.circuit n φ op (before++layer::after)
      let b := stackReader r k hs banks
      let pc := (b.table Fin.succ 0).entry
      let address := n*k+1+C.size+i.val*ScoreWires.headSpan n (r.bits n)+g.val
      let initial := Assign.store (seed (extra (jobs r k hs)) (request xs 0 address wanted))
      ∃ t : Fin full.size, n*k+1+t.val=address ∧
        ∃ out, Steps (physicalStep b.tableProgram) (Within (A*(n.log2+2)+2))
            (encode (initial.atPC pc)) [] (encode (out.atPC 0)) ∧
          physicalStep b.tableProgram (encode (out.atPC 0)) = none ∧
          ScoreWires.Result (results out) (netRow full t) wanted := by
  let js := jobs r k hs
  let bounds := prefixBudgets r k hs K L Q (List.range hs.length)
  let N := fun n => n+1+bounds n+(hs.length+3)
  have P : Polynomial N := .plus (.plus (.plus .variable (.constant 1)) (budgets_poly ..)) (.constant _)
  let M := fun n => N n+totalBound js (N n)
  obtain ⟨A,cells⟩ := (show Polynomial M from .plus P (jobs_bound_poly js P)).log_bound
  refine ⟨A,?_⟩
  intro banks xs φ op before layer after idx i g wanted profile index heads states ord computes
  let n := xs.length
  let s := r.bits n
  let C := SharedDNF.Transformer.circuit n φ op before
  let addr := n*k+1+C.size+i.val*ScoreWires.headSpan n s+g.val
  let pre := before.map Layer.heads
  have split : hs=pre++layer.heads::after.map Layer.heads := by simp [←profile,pre]
  have take : hs.take idx.val=pre := by
    rw [index,split,show before.length=pre.length by simp [pre],List.take_left]
  have small := budget_le r k hs K L Q n (List.range hs.length) (List.mem_range.mpr idx.isLt)
  rw [take] at small
  change scoreBudget r k pre K L Q n ≤ bounds n at small
  have Nfit : n+1 ≤ N n := by dsimp [N]; omega
  have Bfit : bounds n ≤ N n := by dsimp [N]; omega
  have cap : N n ≤ M n := Nat.le_add_right ..
  have tagFit : 3+idx.val ≤ M n := by have h := idx.isLt; dsimp [N] at cap; omega
  obtain ⟨t,number,z,body,correct⟩ := bounded_score_body r k pre K L Q (banks idx) xs φ op before layer i g wanted rfl heads states ord computes
  have inside : C.size ≤ t.val := by change n*k+1+t.val=addr at number; dsimp [addr] at number; omega
  obtain ⟨u,equal,rowEq⟩ := ScoreWires.whole_layer_row φ op before layer after t inside
  have start : n*k+1+ScoreWires.prefixSize k n s pre=n*k+1+C.size := by rw [ScoreWires.prefix_size]
  have inRegion : n*k+1+C.size ≤ addr := by dsimp [addr]; omega
  have limit : addr < n*k+1+C.size+ScoreWires.layerSize n s layer.heads := by
    have ht : t.val<C.size+(layer.circuit n op).size := t.isLt
    rw [ScoreWires.layer_size] at ht
    change n*k+1+t.val=addr at number
    change t.val < C.size+ScoreWires.layerSize n s layer.heads at ht
    rw [←number]; omega
  have select (o : Output) := seek_layer r k pre layer.heads (after.map Layer.heads) o
    (a := addr) (start ▸ inRegion) (start ▸ limit)
  rw [←split] at select
  have readAddr : addr ≤ scoreBudget r k pre K L Q n := body.start (13 : Fin 32)
  have readSlot : wanted ≤ scoreBudget r k pre K L Q n := body.start (8 : Fin 32)
  have addressFit := Nat.le_trans readAddr (Nat.le_trans small Bfit)
  have wantedFit := Nat.le_trans readSlot (Nat.le_trans small Bfit)
  obtain ⟨d,init,ready⟩ := router_run r k hs xs addr wanted (N n) (M n)
    (req_fits _ (Nat.zero_le _) (Nat.le_trans addressFit cap) (Nat.le_trans wantedFit cap)) Nfit addressFit
    (Nat.add_le_add_right Nfit _)
  have tag : (seek .index 0 0 (regions r k hs)).value (env n addr)=3+idx.val := by
    simpa [index,pre] using! select .index
  have base : (seek .start 0 0 (regions r k hs)).value (env n addr)=n*k+1+C.size := (select .start).trans start
  change lowView d = prepared r n addr wanted ((seek .index 0 0 (regions r k hs)).value (env n addr)) ((seek .start 0 0 (regions r k hs)).value (env n addr)) at ready
  rw [tag,base] at ready
  let ix : Fin (hs.length+4) := ⟨3+idx.val,by have := idx.isLt; omega⟩
  have choose : handler banks ix=locate.block.seq (selectMachine (banks idx)) := by
    have sub : ix.val-3=idx.val := by dsimp [ix]; omega
    have yes : 3 ≤ ix.val ∧ ix.val-3<hs.length := ⟨by dsimp [ix]; omega,sub ▸ idx.isLt⟩
    have hidx : (⟨ix.val-3,yes.2⟩ : Fin hs.length) = idx := Fin.ext sub
    simp only [handler,dite_eq_left yes,hidx]
  have scan := body.mono (Nat.le_trans small (Nat.le_trans Bfit cap))
  rw [←choose] at scan
  have dispatches := dispatch_run (16 : Fin 32) (handler banks) ix _ rfl tagFit scan
  obtain ⟨out,run,projection⟩ := enter_reader init ready dispatches
  obtain ⟨path,halt⟩ := compiled_run run
  dsimp only
  refine ⟨u,equal ▸ number,out,?_,?_,?_⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt
  · rw [projection,rowEq]; exact correct

#print axioms stack_score_reader
end Threshold.Layout.Dimensions.Routing
