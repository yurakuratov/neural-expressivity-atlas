import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerDispatch
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FormulaGateReader

/-! Run a formula-described gate reader directly after global dispatch on the
same work tapes. The dispatcher has already consumed the unary input. -/
namespace Threshold.Layout.FormulaReader
open SharedDNF.UniformDNF.Controller.CounterMachine
open Dimensions (low lowView dimensionRegisters)
open Regions (prepared)

private def portIndex : Argument → Fin 32
  | .field .length => 0
  | .field .logarithm => 1
  | .field .power => 3
  | .address => 13
  | .slot => 5

def branch (d : Description) (a : Nat) (room : scratch d ≤ a) :=
  (Dimensions.assignments a (low a ∘ portIndex) (jobs d) room).block

private theorem prepared_regs (n addr wanted origin idx : Nat) (i : Argument) :
    (prepared n addr wanted origin idx).regs (portIndex i)=env n addr wanted i := by
  cases i with
  | field j => cases j <;> rfl
  | address | slot => rfl

theorem branch_run (d : Description) (a : Nat) (room : scratch d ≤ a) (z : Data (dimensionRegisters a))
    (fit : z.Fits M) (ready : lowView z=prepared n addr wanted origin idx)
    (nN : n+1 ≤ N) (addrN : addr ≤ N) (wantN : wanted ≤ N) (budget : Dimensions.totalBound (jobs d) N ≤ M)
    (spec : Describes d n addr wanted gate) :
    ∃ out, Exec M (branch d a room) ((Assign.store z).write (Assign.reg (low a 16)) 0) [] (Assign.store out) ∧
      ScoreWires.Result (lowView out) gate wanted := by
  let clean := z.write (low a 16) 0
  have read (i) : clean.regs ((low a ∘ portIndex) i)=env n addr wanted i := by
    have ne : low a (portIndex i)≠low a 16 := by
      intro eq
      have h := congrArg Fin.val eq
      cases i with
      | field j => cases j <;> simp +decide [low,portIndex] at h
      | address | slot => simp +decide [low,portIndex] at h
    change (z.write (low a 16) 0).regs (low a (portIndex i))=_
    rw [LookupWires.reg_write,ite_eq_right ne]
    exact (congrArg (fun v : Data 32 => v.regs (portIndex i)) ready).trans (prepared_regs ..)
  have separate : ∀ j ∈ jobs d, ∀ i, (low a ∘ portIndex) i ≠ low a j.1 := by
    intro j mem i eq
    have bad := congrArg Fin.val eq
    have h : (portIndex i).val=j.1.val := bad
    have rs : (portIndex i).val=0 ∨ (portIndex i).val=1 ∨ (portIndex i).val=3 ∨ (portIndex i).val=5 ∨ (portIndex i).val=13 := by
      cases i with
      | field j => cases j <;> decide
      | slot | address => decide
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e <;> subst j <;> simp only [] at h <;> omega
  have bounds (i) : env n addr wanted i ≤ N := by
    cases i with
    | field j => exact Nat.le_trans (Dimensions.fields_bound j) nN
    | address => exact addrN
    | slot => exact wantN
  obtain ⟨out,go,view⟩ := Dimensions.assignments_run _ (jobs d) room clean (write_fits fit (Nat.zero_le _)) read
    (fun i => by change (portIndex i).val<39; have := (portIndex i).isLt; omega) bounds separate budget
  refine ⟨out,?_,?_⟩
  · rw [←Assign.store_write]; exact go
  · rw [view]; exact ⟨spec.1,spec.2.1,spec.2.2.1,spec.2.2.2⟩

#print axioms branch_run
end Threshold.Layout.FormulaReader
