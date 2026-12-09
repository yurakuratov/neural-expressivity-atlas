import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedTransformer

/-! Call the whole-stack gate reader after the unary input has been consumed.
The caller supplies only a binary length, absolute address and source ordinal.
The replay uses the same control flow and a polynomial counter bound. -/
namespace Threshold.Layout.LocalBanks
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open ScoreWires (WidthRule)
open Dimensions (ScoreMachine)
open Adder (completeDescription)
open Adder.Projection (reserve)

def readerScratch (r : WidthRule) (k : Nat) (hs : List Nat) :=
  Regions.scratch r k hs (space r k hs (reserve r (completeDescription r k hs)))

def savedReader (r : WidthRule) (k : Nat) (hs : List Nat)
    (embedding : ScoreMachine) (δ : Stage → ScoreMachine) :
    Block (SavedGateCall.rank (readerScratch r k hs)+1) :=
  let unary := Adder.Projection.machine r k hs (completeDescription r k hs) embedding δ (fun _ => .skip)
  unary.fromLength.seq (Assign.clear 0)

private def envelope (A n : Nat) := 2*(4*(n+2))^A+n

private theorem envelope_poly (A : Nat) : Polynomial (envelope A) :=
  .plus (.times (.constant 2) (.power (.times (.constant 4) (.plus .variable (.constant 2))) A)) .variable

private theorem counter_le (M A n : Nat) (bound : M.log2≤A*(n.log2+2)) : M≤envelope A n := by
  have lg : 2^n.log2≤n+2 := by
    by_cases zero : n=0
    · simp [zero]
    · exact Nat.le_trans (Nat.log2_self_le zero) (Nat.le_add_right ..)
  have base : 2^(n.log2+2)≤4*(n+2) := by rw [Nat.pow_add,Nat.mul_comm]; exact Nat.mul_le_mul_left 4 lg
  have pow : 2^(M.log2)≤(4*(n+2))^A := calc
    _ ≤ 2^(A*(n.log2+2)) := Nat.pow_le_pow_right (by decide) bound
    _ = (2^(n.log2+2))^A := by rw [←Nat.pow_mul,Nat.mul_comm A]
    _ ≤ _ := Nat.pow_le_pow_left base A
  have h := Nat.lt_log2_self (n := M)
  rw [Nat.pow_succ] at h
  unfold envelope; omega

theorem replay_query (a : Nat) (b : Block (SavedGateCall.rank a)) (xs input : List Unit)
    (addr wanted : Nat) (out : Data (Dimensions.dimensionRegisters a))
    (run : Exec M b (Assign.store (Dimensions.seed a (RoutedLookup.request xs addr wanted))) [] (Assign.store out))
    (enough : xs.length≤M) :
    let doneOut := {out with input:=input}
    Exec M (b.fromLength.seq (Assign.clear 0)) (SavedGateCall.seed a xs.length addr wanted input) []
      ((Assign.store doneOut).push 0) := by
  let doneOut := {out with input:=input}
  have replay := run.fromLength enough input
  change Exec M b.fromLength (SavedGateCall.seed a xs.length addr wanted input) []
    ((Assign.store doneOut).push out.input.length) at replay
  have finish := Assign.clear_run _ 0 replay.finish
  have clean : (((Assign.store doneOut).push out.input.length).write 0 0)=(Assign.store doneOut).push 0 := by
    refine Data.eq_regs (d := ((Assign.store doneOut).push out.input.length).write 0 0) (e := (Assign.store doneOut).push 0) rfl ?_
    intro i; refine Fin.cases (by simp [Data.write,Data.push]) (fun j => ?_) i
    simp [Data.write,Data.push,put,Fin.succ_ne_zero]
  rw [clean] at finish
  exact replay.seq finish

/-- Convert a gate-reader space certificate to a polynomial counter bound
and replay it from the writer's saved length. -/
theorem replay_bounded (A : Nat) :
    ∃ P, Polynomial P ∧ ∀ (a : Nat) (b : Block (SavedGateCall.rank a)) (xs input : List Unit)
      (addr wanted : Nat) (out : Data (Dimensions.dimensionRegisters a)),
      Regions.CounterRun A xs.length b (Assign.store (Dimensions.seed a (RoutedLookup.request xs addr wanted))) (Assign.store out) →
      Exec (P xs.length) (b.fromLength.seq (Assign.clear 0)) (SavedGateCall.seed a xs.length addr wanted input) []
        ((Assign.store {out with input:=input}).push 0) := by
  refine ⟨envelope A,envelope_poly A,?_⟩
  intro a b xs input addr wanted out run
  obtain ⟨M,lim,exec⟩ := run
  exact replay_query a b xs input addr wanted out (exec.mono (counter_le M A _ lim)) (Nat.le_add_left ..)

/-- One polynomial bounds every saved-length call at a fixed architecture
and fixed transducers. The physical input can be empty. -/
theorem saved_transformer (r : WidthRule) (k : Nat) (hs : List Nat)
    (embedding : ScoreMachine) (δ : Stage → ScoreMachine) (scale : Nat) :
    ∃ P, Polynomial P ∧ ∀ (n : Nat) (φ : Word k → Nat → Word (width (r.bits n)))
      (op : Arithmetic (width (r.bits n))) (layers : List (Layer (r.bits n))),
      layers.map Layer.heads=hs → Computes n k (r.bits n) embedding δ scale φ op layers →
      let full := SharedDNF.Transformer.circuit n φ op layers
      let scratch := readerScratch r k hs
      ∀ (u : Fin full.size) (wanted : Nat), wanted≤(netRow full u).arity → ∀ input,
      ∃ out, Exec (P n) (savedReader r k hs embedding δ)
        (SavedGateCall.seed scratch n (n*k+1+u.val) wanted input) [] ((Assign.store out).push 0) ∧
        out.input=input ∧ ScoreWires.Result (Dimensions.lowView out) (netRow full u) wanted := by
  obtain ⟨A,read⟩ := dispatched_transformer r k hs embedding δ scale
  refine ⟨envelope A,envelope_poly A,?_⟩
  intro n
  obtain ⟨xs,rfl⟩ : ∃ xs : List Unit, xs.length=n := ⟨List.replicate n (),List.length_replicate⟩
  let n := xs.length
  intro φ op layers arch computes full a u wanted slot input
  let addr := n*k+1+u.val
  obtain ⟨out,_,_,⟨M,lim,exec⟩,ok⟩ := read (fun _ => .skip) xs φ op layers arch computes u wanted slot
  let room := envelope A n
  have nle : n≤room := Nat.le_add_left ..
  exact ⟨{out with input:=input},replay_query a _ xs input addr wanted out
    (exec.mono (counter_le M A n lim)) nle,rfl,ok⟩

#print axioms saved_transformer
end Threshold.Layout.LocalBanks
