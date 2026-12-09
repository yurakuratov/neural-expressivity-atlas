import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SavedTransformerReader
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerWriterSetup

/-! Convert the raw direction, cutoff, arity and source returned by the
reader to the row that the prefix serialization emits. Register 12 holds
the shared true gate's absolute address. -/
namespace Threshold.Layout.TapeWriter
open SharedDNF.UniformDNF.Controller.CounterMachine
open Assign (Code Operand)

private def constantRow (dir arity : Nat) : Code 32 :=
  (Assign.set 8 (.const dir)).seq ((Assign.set 9 (.const 0)).seq
    ((Assign.set 6 (.const arity)).seq (Assign.set 7 (.reg 12))))

def normalize : Code 32 :=
  (Code.assign (.arith .minus) 10 (.reg 9) (.reg 6)).seq
    (.ifZero 10 .skip (.ifZero 8 (constantRow 1 1) (constantRow 0 0)))

private theorem constant_safe (d : Data 32) (fit : d.Fits M) (hd : dir≤M) (ha : arity≤M) :
    (constantRow dir arity).Safe d M := by
  simp [constantRow,Assign.set,Code.Safe,Code.eval,Operand.val,Assign.Operation.value,
    SharedDNF.UniformDNF.Controller.Op.apply,Data.write,put,hd,ha,fit 12]

private theorem constant_fields (dir arity : Nat) (d : Data 32) :
    let v := (constantRow dir arity).eval d
    v.regs 8=dir ∧ v.regs 9=0 ∧ v.regs 6=arity ∧ v.regs 7=d.regs 12 := by
  simp +decide [constantRow,Assign.set,Code.eval,Operand.val,Assign.Operation.value,
    SharedDNF.UniformDNF.Controller.Op.apply,Data.write,put]

theorem normalize_run (d : Data 32) (gate : Row) (wanted one : Nat) (fit : d.Fits M) (room : 1≤M)
    (anchor : d.regs 12=one) (raw : ScoreWires.Result d gate wanted) :
    ∃ out, Exec M normalize.block (Assign.store d) [] (Assign.store out) ∧
      out.input=d.input ∧ ScoreWires.Result out (gate.normalized one) wanted := by
  obtain ⟨dir,cut,ar,src⟩ := raw
  change d.regs 8=_ at dir
  change d.regs 9=gate.cutoff at cut
  change d.regs 6=gate.arity at ar
  change ∀ j : Fin gate.arity, j.val=wanted → d.regs 7=gate.source j at src
  let check := Code.assign (.arith .minus) (10 : Fin 32) (.reg 9) (.reg 6)
  let v := check.eval d
  have write : v=d.write 10 (gate.cutoff-gate.arity) := by
    change d.write 10 (d.regs 9-d.regs 6)=_; rw [cut,ar]
  have atReg (i : Fin 32) (ne : i≠10) : v.regs i=d.regs i := by rw [write]; simp [Data.write,put,ne]
  have test : v.regs 10=gate.cutoff-gate.arity := by rw [write]; simp [Data.write]
  have safe : check.Safe d M := ⟨fit 9,fit 6,Nat.le_trans (Nat.sub_le ..) (fit 9)⟩
  have vf := (check.run d fit safe).2
  have result (safeBranch : (Code.ifZero 10 .skip (.ifZero 8 (constantRow 1 1) (constantRow 0 0))).Safe v M) :
      Exec M normalize.block (Assign.store d) [] (Assign.store (normalize.eval d)) :=
    (normalize.run d fit ⟨safe,safeBranch⟩).1
  have evalEq : normalize.eval d=(if v.regs 10=0 then v else
      if v.regs 8=0 then (constantRow 1 1).eval v else (constantRow 0 0).eval v) := rfl
  refine ⟨normalize.eval d,?_,?_,?_⟩
  · apply result
    simp only [Code.Safe]
    split
    · trivial
    · split
      · exact constant_safe v vf room room
      · exact constant_safe v vf (Nat.zero_le _) (Nat.zero_le _)
  · have inputEq (c : Code 32) (x : Data 32) : (c.eval x).input=x.input := by
      induction c generalizing x with
      | skip | assign => rfl
      | seq l r il ir => exact (ir _).trans (il _)
      | ifZero i l r il ir => simp only [Code.eval]; split <;> first | apply il | apply ir
    exact inputEq .. 
  · by_cases ordinary : gate.cutoff≤gate.arity
    · rw [evalEq,test,ite_eq_left (Nat.sub_eq_zero_iff_le.mpr ordinary),Row.normalized,ite_eq_left ordinary]
      exact ⟨(atReg 8 (by decide)).trans dir,(atReg 9 (by decide)).trans cut,(atReg 6 (by decide)).trans ar,
        fun j hj => (atReg 7 (by decide)).trans (src j hj)⟩
    · have nonzero := Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_not_ge ordinary))
      rw [evalEq,test,ite_eq_right nonzero,Row.normalized,ite_eq_right ordinary]
      cases tag : gate.direction <;> rw [tag] at dir
      · rw [ite_eq_left ((atReg 8 (by decide)).trans dir)]
        obtain ⟨d8,d9,d6,d7⟩ := constant_fields 1 1 v
        exact ⟨d8,d9,d6,fun _ _ => d7.trans ((atReg 12 (by decide)).trans anchor)⟩
      · rw [ite_eq_right (by rw [atReg 8 (by decide),dir]; decide)]
        obtain ⟨d8,d9,d6,_⟩ := constant_fields 0 0 v
        exact ⟨d8,d9,d6,fun j => j.elim0⟩

/-- A metadata request uses slot zero. Every valid normalized source can
also be requested of the raw reader, including a synthetic anchor wire at
slot zero of a gate with empty raw fan-in. -/
theorem normalized_request (gate : Row) (one wanted : Nat)
    (request : wanted=0 ∨ wanted<(gate.normalized one).arity) : wanted≤gate.arity := by
  rcases request with rfl | wire
  · exact Nat.zero_le _
  · unfold Row.normalized at wire
    split at wire
    · exact Nat.le_of_lt wire
    · cases h : gate.direction <;> rw [h] at wire <;> dsimp only at wire <;> omega

#print axioms normalize_run
end Threshold.Layout.TapeWriter
