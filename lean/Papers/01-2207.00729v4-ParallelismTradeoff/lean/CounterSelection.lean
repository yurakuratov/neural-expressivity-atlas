import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterAssignments
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedSelection
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdWriterTape

/-! Bounded, executable fan-in and source selection for filtered threshold
banks. The candidate predicate is a counter subroutine, called once per row. -/
namespace Threshold.Layout.CounterSelection
open SharedDNF.UniformDNF.Controller.CounterMachine
open Arithmetic (Slot)

/-- Four registers contain the candidate cursor, hit count, selected row and
number of accepted rows still needed to reach the requested occurrence. -/
def registers (d : Data R) (cursor hits selected pending : Nat) : Data (R+4) :=
  Arithmetic.frame d ⟨cursor,hits,selected,pending⟩

theorem fit (hd : d.Fits M) (hc : c ≤ M) (hh : h ≤ M) (hs : s ≤ M) (hp : p ≤ M) :
    (registers d c h s p).Fits M :=
  push_fits hc (push_fits hh (push_fits hs (push_fits hp hd)))

private theorem write_zero (d : Data R) (a v : Nat) : (d.push a).write 0 v = d.push v := by
  apply Data.eq_regs
  · rfl
  exact Fin.cases rfl (fun i => by simp [Data.push,Data.write,put,Fin.succ_ne_zero])

private theorem write_succ (d : Data R) (a v : Nat) (i : Fin R) :
    (d.push a).write i.succ v = (d.write i v).push a := by
  apply Data.eq_regs
  · rfl
  refine Fin.cases ?_ (fun j => ?_)
  · simp [Data.push,Data.write,put,Ne.symm (Fin.succ_ne_zero _)]
  · by_cases eq : j=i <;> simp [Data.push,Data.write,put,eq]

private theorem write_slot (d : Data R) (v : Arithmetic.Values) (i : Slot) (n : Nat) :
    (Arithmetic.frame d v).write i.addr n = Arithmetic.frame d (v.set i n) := by
  cases i <;> simp only [Arithmetic.frame,Slot.addr,write_zero,write_succ,Arithmetic.Values.set]

private theorem at_slot (d : Data R) (v : Arithmetic.Values) (i : Slot) :
    (Arithmetic.frame d v).regs i.addr = v.get i := by cases i <;> rfl

private theorem inc_run (d : Data R) (i : Fin R) (h : d.Fits M) (hi : d.regs i+1 ≤ M) :
    Exec M (.inc (Assign.reg i)) (Assign.store d) [] (Assign.store (d.write i (d.regs i+1))) := by
  rw [Assign.store_write,← Assign.store_reg]
  exact Exec.inc (Assign.store_fits h) (write_fits (i := Assign.reg i) (Assign.store_fits h) (by simpa using hi))

private theorem take (d : Data R) (i : Fin R) (count : d.regs i = n+1) :
    (Probe.dec (Assign.reg i)).take (Assign.store d) = some (Assign.store (d.write i n)) := by
  rw [Assign.store_write]; simp [Probe.take,Data.write,count]

private theorem empty (d : Data R) (i : Fin R) (h : d.regs i = 0) :
    (Probe.dec (Assign.reg i)).take (Assign.store d) = none := by simp [Probe.take,h]

private abbrev coreReg (R : Nat) (i : Slot) : Fin (R+4+5) := Assign.reg (i.addr (R := R))

/-- A pending count of one selects the current row. Larger counts decrease;
a zero count stays zero on subsequent hits. -/
private def select (R : Nat) : Block (R+4+5) :=
  let p := coreReg R .r
  .branch (.dec p) (.branch (.dec p) (.inc p) (Assign.set Slot.q.addr (.reg Slot.x.addr)).block) .skip

private theorem select_run (d : Data R) (hd : d.Fits M)
    (hc : c ≤ M) (hh : h ≤ M) (hs : s ≤ M) (hp : p ≤ M) :
    Exec M (select R) (Assign.store (registers d c h s p)) []
      (Assign.store (registers d c h (if p=1 then c else s) (p-1))) := by
  cases p with
  | zero => exact .no (empty _ _ rfl) (.skip (Assign.store_fits (fit hd hc hh hs hp)))
  | succ p =>
    have drop (n : Nat) : (Probe.dec (coreReg R .r)).take (Assign.store (registers d c h s (n+1))) =
        some (Assign.store (registers d c h s n)) := by
      simpa only [registers,write_slot] using! take (registers d c h s (n+1)) Slot.r.addr (n := n) rfl
    apply Exec.yes (Assign.store_fits (fit hd hc hh hs hp)) (drop p)
    cases p with
    | zero =>
      apply Exec.no (empty _ _ rfl)
      have run := (Assign.Code.run (Assign.set Slot.q.addr (.reg Slot.x.addr)) (registers d c h s 0)
        (fit hd hc hh hs (Nat.zero_le _)) (by simpa [Assign.set,Assign.Code.Safe,Assign.Operation.value,
          SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,registers,at_slot] using! hc)).1
      simpa [Assign.set,Assign.Code.eval,Assign.Operation.value,SharedDNF.UniformDNF.Controller.Op.apply,
        Assign.Operand.val,registers,at_slot,write_slot] using! run
    | succ p =>
      apply Exec.yes (Assign.store_fits (fit hd hc hh hs (by omega))) (drop p)
      simpa only [registers,at_slot,write_slot,Arithmetic.Values.get,Arithmetic.Values.set] using!
        inc_run (registers d c h s p) Slot.r.addr (fit hd hc hh hs (by omega)) (show p+1 ≤ M by omega)

def state (d : Data R) (keep : Nat → Bool) (wanted i : Nat) :=
  let matchState := scan keep wanted i
  registers d i matchState.hits matchState.selected (wanted+1-matchState.hits)

/-- The callback returns its decision in the front register and preserves
the cursor, selection state, and any caller data below the four scan registers. -/
def Tests (predicate : Block (R+4+5+1)) (d : Data R) (keep : Nat → Bool) (wanted limit M : Nat) : Prop :=
  ∀ i < limit, let st := Assign.store (state d keep wanted i)
    Exec M predicate (st.push 0) [] (st.push (keep i).toNat)

private def visit (predicate : Block (R+4+5+1)) :=
  let hit := (select R).seq (.inc (coreReg R .y))
  predicate.seq (.seq (.branch (.dec 0) hit.lift .skip) (Block.inc (coreReg R .x)).lift)

def program (predicate : Block (R+4+5+1)) : Block (R+4+5+1+1) := .loop (.dec 0) (visit predicate).lift

theorem program_run (d : Data R) (hd : d.Fits M) (wanted limit : Nat)
    (hw : wanted+1 ≤ M) (cap : limit ≤ M) (test : Tests predicate d keep wanted limit M) :
    Exec M (program predicate) (((Assign.store (registers d 0 0 0 (wanted+1))).push 0).push limit) []
      (((Assign.store (state d keep wanted limit)).push 0).push 0) := by
  let st := state d keep wanted
  have fits (i : Nat) (hi : i ≤ limit) : (st i).Fits M := by
    have bounds := scan_registers keep wanted i
    exact fit hd (by omega) (by omega) (by omega) (by exact Nat.le_trans (Nat.sub_le ..) hw)
  have step (i : Nat) (hi : i < limit) : Exec M (visit predicate) ((Assign.store (st i)).push 0) []
      ((Assign.store (st (i+1))).push 0) := by
    let m := scan keep wanted i
    let p := wanted+1-m.hits
    have hitCap := (scan_registers keep wanted i).1
    have selCap := (scan_registers keep wanted i).2
    change m.hits ≤ i at hitCap
    change m.selected ≤ i at selCap
    let h := keep i
    let m' := m.next wanted i h
    let mid := registers d i m'.hits m'.selected (wanted+1-m'.hits)
    change Exec M (visit predicate) _ [] ((Assign.store (registers d (i+1) m'.hits m'.selected (wanted+1-m'.hits))).push 0)
    have bumped := (inc_run mid Slot.x.addr (fit hd (by omega) (by
      have := (scan_registers keep wanted (i+1)).1; change m'.hits ≤ i+1 at this; omega) (by
      have := (scan_registers keep wanted (i+1)).2; change m'.selected ≤ i+1 at this; omega)
      (Nat.le_trans (Nat.sub_le ..) hw)) (show i+1 ≤ M by omega)).push (Nat.zero_le M)
    simp only [mid,registers,at_slot,write_slot,Arithmetic.Values.get,Arithmetic.Values.set] at bumped
    refine Exec.seq (test i hi) (Exec.seq (u := []) ?_ bumped)
    cases flag : keep i with
    | false =>
      simp only [Bool.toNat_false]
      apply Exec.no (front_empty _)
      simpa [mid,m',h,flag,MatchState.next,st,state,m] using!
        (Exec.skip (push_fits (Nat.zero_le _) (Assign.store_fits (fits i (by omega)))))
    | true =>
      simp only [Bool.toNat_true]
      apply Exec.yes (push_fits (by omega) (Assign.store_fits (fits i (by omega)))) (front_take _ 0)
      have picked := select_run d hd (c := i) (h := m.hits) (s := m.selected) (p := p) (by omega) (by omega) (by omega)
        (Nat.le_trans (Nat.sub_le ..) hw)
      let choice := if p=1 then i else m.selected
      let v := registers d i m.hits choice (p-1)
      have bounds : choice ≤ M := by dsimp [choice]; split <;> omega
      have inc := inc_run v Slot.y.addr (fit hd (by omega) (by omega) bounds (by dsimp [p]; omega))
        (show m.hits+1 ≤ M by omega)
      have eq : (p=1) ↔ m.hits=wanted := by dsimp [p]; omega
      have sub : p-1 = wanted+1-(m.hits+1) := by dsimp [p]; omega
      have hit := (Exec.seq picked inc).push (Nat.zero_le M)
      simpa [v,choice,st,state,mid,m',h,flag,MatchState.next,registers,at_slot,write_slot,
        Arithmetic.Values.get,Arithmetic.Values.set,eq,sub,m,p] using hit
  have loop := TapeWriter.countdown (visit predicate) (fun i => (Assign.store (st i)).push 0) (fun _ => [])
    cap (fun i hi => push_fits (Nat.zero_le _) (Assign.store_fits (fits i hi))) step
  have nils : (List.range limit).flatMap (fun _ => ([] : List TapeWriter.Symbol)) = [] := by induction List.range limit <;> simp_all
  simpa [program,st,state,scan,nils] using loop

end Threshold.Layout.CounterSelection
