import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionQuery
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LookupWiresTape

/-! Count and select incoming wires of a signed-contribution OR gate by
scanning all truth-table rows with the verified bit-query machine. -/
namespace FloatAccumulator.Contribution
open Threshold.Layout
open SharedDNF.UniformDNF.Controller.CounterMachine

private def answer : Fin 22 := (Assign.reg (8 : Fin 16)).succ

private def cleanQuery (negate : Bool) : Block 22 :=
  (program negate).seq ((Block.branch (.dec answer) (.inc 0) .skip).seq (Assign.wipe 21).lift)

private theorem harvest {b : Bool} (z : Data 21) (j : Fin 21) (h : z.regs j=b.toNat) (fit : z.Fits M)
    (one : 1 ≤ M) :
    Exec M ((Block.branch (.dec j.succ) (.inc 0) .skip).seq (Assign.wipe 21).lift)
      (z.push 0) [] ((Assign.zeros 21 z.input).push b.toNat) := by
  have zero := Nat.zero_le M
  cases b with
  | false =>
    have miss : (Probe.dec j.succ).take (z.push 0)=none := by
      change (Probe.dec j).lift.take _=_; rw [probe_push]; simp [Probe.take,h]
    exact .seq (.no miss (.skip (push_fits zero fit))) ((Assign.wipe_run z fit).push zero)
  | true =>
    let t := z.write j 0
    have hit : (Probe.dec j.succ).take (z.push 0)=some (t.push 0) := by
      change (Probe.dec j).lift.take _=_; rw [probe_push]; simp [Probe.take,h,t,Data.write]
    have tf : t.Fits M := write_fits fit zero
    exact .seq (.yes (push_fits zero fit) hit (front_inc _ one tf)) ((Assign.wipe_run t tf).push one)

private theorem clean_run (negate : Bool) (input : List Unit) (row s col : Nat)
    (room : budget negate row s col ≤ M) (one : 1 ≤ M) :
    Exec M (cleanQuery negate) ((Assign.store (frame input row s col 0)).push s) []
      ((Assign.zeros 21 input).push (contributionBit negate (SharedDNF.wordAt (width s) row) col).toNat) := by
  obtain ⟨z,run,res,keep⟩ := program_run negate input row s col
  have go := run.mono room
  have fit : (Assign.store z).Fits M := fun j => go.finish j.succ
  have tail := harvest (Assign.store z) (Assign.reg (8 : Fin 16)) ((Assign.store_reg ..).trans res) fit one
  exact .seq go (by simpa only [show (Assign.store z).input=input from keep] using! tail)

-- Four scan registers precede the precision and column. The remaining
-- twenty-two registers hold a temporary contribution query.
def params (input : List Unit) (s col : Nat) : Data 24 :=
  ((Assign.zeros 22 input).push col).push s

private def bindPort (i : Fin 22) : Fin 33 := Assign.reg (Fin.natAdd 6 i)
private theorem port_inj (i j : Fin 22) (h : bindPort i=bindPort j) : i=j :=
  Fin.ext (Nat.add_left_cancel (congrArg (fun k : Fin 33 => k.val) h))

private def setup : Assign.Code 28 := [
  Assign.set 6 (.reg 4), Assign.set 7 (.reg 0), Assign.set 8 (.reg 4),
  Assign.set 9 (.reg 5), Assign.set 12 (.const 1), .assign (.arith .plus) 14 (.reg 4) (.const 1)].foldr .seq .skip

def predicate (negate : Bool) : Block 34 :=
  (setup.block.seq ((cleanQuery negate).rename bindPort)).lift.seq
    (.branch (.dec (bindPort 0).succ) (.inc 0) .skip)

private abbrev scanFrame (xs : List Unit) (row s col hits sel pending : Nat) :=
  CounterSelection.registers (params xs s col) row hits sel pending

private theorem callback (negate : Bool) (xs : List Unit) (row s col hits sel pending : Nat)
    (room : budget negate row s col ≤ M) (fit : (scanFrame xs row s col hits sel pending).Fits M) :
    let d := Assign.store (scanFrame xs row s col hits sel pending)
    let b := contributionBit negate (SharedDNF.wordAt (width s) row) col
    Exec M (predicate negate) (d.push 0) [] (d.push b.toNat) := by
  let d := scanFrame xs row s col hits sel pending
  let b := contributionBit negate (SharedDNF.wordAt (width s) row) col
  have small : scale row s col ≤ M := Nat.le_trans (Nat.le_add_right ..) room
  have succS : s+1 ≤ M := Nat.le_trans (show s+1 ≤ row+col+(s+s+2) by omega)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) small))
  have one : 1 ≤ M := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) succS
  have hs : s ≤ M := fit 4
  have hc : col ≤ M := fit 5
  have hr : row ≤ M := fit 0
  have init := (setup.run d fit (by
    simp +decide [setup,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operand.val,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,LookupWires.reg_write,d,CounterSelection.registers,
      Arithmetic.frame,params,Data.push]
    exact ⟨hs,hr,hs,hc,one,hs,one,succS⟩)).1
  let base := Assign.store d
  let arg := (Assign.store (frame xs row s col 0)).push s
  have active : base.overlay bindPort arg=Assign.store (setup.eval d) := by
    apply overlay_eq port_inj
    · rfl
    · intro i; revert i
      iterate 22
        refine Fin.cases (by rfl) ?_
      exact fun i => i.elim0
    · intro j off
      have diff (i : Fin 22) := Ne.symm (off i)
      change base.regs j=(Assign.store ((((((d.write 6 s).write 7 row).write 8 s).write 9 col).write 12 1).write 14 (s+1))).regs j
      simp only [Assign.store_write,LookupWires.reg_write]
      simp only [show j≠Assign.reg (6 : Fin 28) from diff 0,show j≠Assign.reg (7 : Fin 28) from diff 1,
        show j≠Assign.reg (8 : Fin 28) from diff 2,show j≠Assign.reg (9 : Fin 28) from diff 3,
        show j≠Assign.reg (12 : Fin 28) from diff 6,show j≠Assign.reg (14 : Fin 28) from diff 8,ite_false]
      rfl
  let doneState := base.write (bindPort 0) b.toNat
  have doneEq : base.overlay bindPort ((Assign.zeros 21 xs).push b.toNat)=doneState := by
    apply overlay_eq port_inj _ _ _ rfl
    · intro j; revert j
      iterate 22
        refine Fin.cases (by rfl) ?_
      exact fun j => j.elim0
    · intro j off; simp [doneState,LookupWires.reg_write,Ne.symm (off 0)]
  have call := (clean_run negate xs row s col room one).rename bindPort port_inj base (Assign.store_fits fit)
  rw [active,doneEq] at call
  have first := (init.seq call).push (Nat.zero_le M)
  refine first.seq ?_
  have zero : base.regs (bindPort 0)=0 := rfl
  have restored : base.write (bindPort 0) 0=base := (congrArg (base.write (bindPort 0)) zero.symm).trans (write_current ..)
  change Exec M (.branch (.dec (bindPort 0).succ) (.inc 0) .skip) (doneState.push 0) [] (base.push b.toNat)
  dsimp only [doneState]
  cases b with
  | false =>
    simp only [Bool.toNat_false,restored]
    apply Exec.no _ (.skip (push_fits (Nat.zero_le _) (Assign.store_fits fit)))
    change (Probe.dec (bindPort 0)).lift.take _=none
    have miss : (Probe.dec (bindPort 0)).take base=none := by simp only [Probe.take,zero]
    rw [probe_push,miss]; rfl
  | true =>
    have take : (Probe.dec (bindPort 0)).take (base.write (bindPort 0) 1)=some base := by
      simp [Probe.take,Data.write,put_twice,←zero,put_self]
    exact .yes (push_fits (Nat.zero_le _) (write_fits (Assign.store_fits fit) one))
      (show (Probe.dec (bindPort 0)).lift.take _=_ by simp only [probe_push,Bool.toNat_true,take,Option.map_some])
      (front_inc _ one (Assign.store_fits fit))

def scanProgram (negate : Bool) := CounterSelection.program (predicate negate)

theorem scan_run (negate : Bool) (xs : List Unit) (s col wanted : Nat) (want : wanted+1 ≤ M)
    (cap : 2^width s ≤ M) (hc : col ≤ M) (hs : s ≤ M)
    (room : ∀ row<2^width s, budget negate row s col ≤ M) :
    let d := params xs s col
    let keep := fun row => contributionBit negate (SharedDNF.wordAt (width s) row) col
    Exec M (scanProgram negate)
      (((Assign.store (CounterSelection.registers d 0 0 0 (wanted+1))).push 0).push (2^width s)) []
      (((Assign.store (CounterSelection.state d keep wanted (2^width s))).push 0).push 0) := by
  let d := params xs s col
  let keep := fun row => contributionBit negate (SharedDNF.wordAt (width s) row) col
  have fit : d.Fits M := push_fits hs (push_fits hc (fun _ => Nat.zero_le _))
  apply CounterSelection.program_run d fit wanted _ want cap
  intro i hi
  have ⟨hits,sel⟩ := scan_registers keep wanted i
  have lim := Nat.le_trans (Nat.le_of_lt hi) cap
  exact callback negate xs i s col _ _ _ (room i hi)
    (CounterSelection.fit fit lim (Nat.le_trans hits lim) (Nat.le_trans sel lim) (Nat.le_trans (Nat.sub_le ..) want))

#print axioms scan_run
end FloatAccumulator.Contribution
