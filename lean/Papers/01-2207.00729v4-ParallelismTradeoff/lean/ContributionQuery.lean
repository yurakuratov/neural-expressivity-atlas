import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionBits
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdWriterTape
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerDimensions
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterExecution

namespace FloatAccumulator.Contribution
open Threshold.Layout (Shape)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine

-- Registers 0–5 are the fields of the arithmetic bit formula.
private def reg : Field → Fin 16
  | .row => 0 | .precision => 1 | .column => 2
  | .mantissa => 3 | .exponent => 4 | .power => 5

def frame (input : List Unit) (row s col i : Nat) : Data 16 :=
  ⟨input, fun r => match r.val with
    | 0 => row | 1 => s | 2 => col
    | 3 => segment row (s+1) i | 4 => segment row 0 i | 5 => 2^i
    | 6 => i | 7 => s+1+i | _ => 0⟩

private theorem frame_regs (xs : List Unit) (row s col i : Nat) (r : Fin 16) :
    (frame xs row s col i).regs r = if r=0 then row else if r=1 then s else
      if r=2 then col else if r=3 then segment row (s+1) i else if r=4 then segment row 0 i else
      if r=5 then 2^i else if r=6 then i else if r=7 then s+1+i else 0 := by
  revert r
  iterate 16 (refine Fin.cases (by rfl) ?_)
  exact fun r => r.elim0

private def step : Assign.Code 16 := [
  .assign .bit 8 (.reg 0) (.reg 7),
  .assign (.arith .plus) 3 (.reg 3) (.reg 3),
  .assign (.arith .plus) 3 (.reg 3) (.reg 8),
  .assign .bit 8 (.reg 0) (.reg 6),
  .assign (.arith .plus) 4 (.reg 4) (.reg 4),
  .assign (.arith .plus) 4 (.reg 4) (.reg 8),
  .assign (.arith .plus) 5 (.reg 5) (.reg 5),
  .assign (.arith .plus) 6 (.reg 6) (.const 1),
  .assign (.arith .plus) 7 (.reg 7) (.const 1),
  Assign.set 8 (.const 0)].foldr .seq .skip

/-- Bound the row number, column, two decoded fields, powers and cursors.
The accumulator itself may have polynomially many bits. -/
def scale (row s col : Nat) := row+col+(s+s+2)+2^(s+1)+2

private theorem pow_fit (i s : Nat) (h : i ≤ s) : 2^i ≤ 2^(s+1) :=
  Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le h)

private theorem frame_fit (input : List Unit) (row s col i : Nat) (h : i ≤ s) :
    (frame input row s col i).Fits (scale row s col) := by
  intro j
  have hm := segment_lt row (s+1) i
  have he := segment_lt row 0 i
  have hp := pow_fit i s h
  simp only [frame,scale]
  split <;> omega

private theorem step_run (input : List Unit) (row s col i : Nat) (h : i<s) :
    Exec (scale row s col) step.block (Assign.store (frame input row s col i)) []
      (Assign.store (frame input row s col (i+1))) := by
  let d := frame input row s col i
  have hm := segment_lt row (s+1) (i+1)
  have he := segment_lt row 0 (i+1)
  have pm := pow_fit (i+1) s h
  have rowBit := (row.testBit (s+1+i)).toNat_le
  have colBit := (row.testBit i).toNat_le
  rw [segment_step] at hm he
  simp only [Nat.zero_add,Nat.pow_succ] at he hm pm
  have safe : step.Safe d (scale row s col) := by
    simp +decide only [step,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operand.val,Assign.Operation.value,
      Op.apply,Data.write,put,d,frame_regs,scale,ite_true,ite_false,Nat.pow_succ]
    repeat' apply And.intro
    all_goals first | trivial | omega | (simp only [show ∀ x y : Nat, Nat.add x y=x+y from fun _ _ => rfl]; omega)
  have endState : step.eval d=frame input row s col (i+1) := by
    apply Data.eq_regs
    · rfl
    intro j
    simp only [step,List.foldr,Assign.Code.eval,Assign.set,Assign.Operand.val,Assign.Operation.value,Op.apply,Data.write,
      put,d,frame_regs,segment_step,Nat.pow_succ]
    revert j
    iterate 16
      refine Fin.cases (by simp +decide [Nat.mul_two,Nat.two_mul,Nat.add_assoc]) ?_
    exact fun j => j.elim0
  rw [←endState]
  exact (step.run d (frame_fit _ _ _ _ _ (Nat.le_of_lt h)) safe).1

private def finish (negate : Bool) : Assign.Code 16 :=
  (query negate).code reg 8 (by cases negate <;> decide)

def program (negate : Bool) : Block (16+5+1) :=
  (Block.loop (.dec 0) step.block.lift).seq (finish negate).block.lift

def budget (negate : Bool) (row s col : Nat) :=
  let N := scale row s col
  N + (query negate).bound N

/-- The first phase decodes the two little-endian magnitudes in parallel
from the big-endian truth-table row. The second phase queries one column. -/
theorem program_run (negate : Bool) (input : List Unit) (row s col : Nat) :
    ∃ out, Exec (budget negate row s col) (program negate) ((Assign.store (frame input row s col 0)).push s) []
        ((Assign.store out).push 0) ∧ out.regs 8=(contributionBit negate (SharedDNF.wordAt (width s) row) col).toNat ∧
        out.input=input := by
  let N := scale row s col
  let M := budget negate row s col
  have ns : s ≤ N := Nat.le_trans (show s ≤ row+col+(s+s+2) by omega) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have fit (i) (hi : i ≤ s) := frame_fit input row s col i hi
  have loop := Threshold.Layout.TapeWriter.countdown step.block (fun i => Assign.store (frame input row s col i))
    (fun _ => []) ns (fun i hi => Assign.store_fits (fit i hi)) (fun i hi => step_run input row s col i hi)
  have empty : (List.range s).flatMap (fun _ => ([] : List Threshold.Layout.TapeWriter.Symbol))=[] := by simp
  rw [empty] at loop
  have rd (f) : (frame input row s col s).regs (reg f)=values s row col f := by cases f <;> rfl
  have inBound (f) : values s row col f ≤ N := rd f ▸ fit s (Nat.le_refl _) (reg f)
  obtain ⟨safe,val,_⟩ := (query negate).code_spec reg 8 (by cases negate <;> decide : 8+(query negate).extra<16)
    (by intro f; cases f <;> decide) (frame input row s col s) rd inBound (M := M) (Nat.le_add_left ..)
  have nm : N ≤ M := Nat.le_add_right ..
  obtain ⟨go,_⟩ := (finish negate).run (frame input row s col s) (fun i => Nat.le_trans (fit _ (Nat.le_refl _) i) nm) safe
  refine ⟨_,.seq (loop.mono nm) (go.push (Nat.zero_le _)),val.trans (query_correct ..),?_⟩
  have keep : ∀ (code : Assign.Code 16) (d : Data 16), (code.eval d).input=d.input := by
    intro code; induction code with
    | skip | assign => intro; rfl
    | seq _ _ ih jh => intro d; exact (jh _).trans (ih d)
    | ifZero _ _ _ ih jh => intro d; simp only [Assign.Code.eval]; split <;> first | apply ih | apply jh
  exact keep _ _

#print axioms program_run
end FloatAccumulator.Contribution
