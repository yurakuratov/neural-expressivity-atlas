import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterSelection
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ShapeArithmetic

/-! Bounded selection with a compiled arithmetic predicate. The formula
sees the candidate number followed by the caller's parameters. Its scratch
registers are reset after each call, so the same block can scan every row. -/
namespace Threshold.Layout.FormulaSelection
open SharedDNF.UniformDNF.Controller.CounterMachine

abbrev Formula (p : Nat) := Shape (Fin (p+1))
def size (e : Formula p) := p+(e.extra+1)

def params (e : Formula p) (xs : List Unit) (v : Fin p → Nat) : Data (size e) :=
  ⟨xs,Fin.addCases v (fun _ => 0)⟩

private def reg (e : Formula p) : Fin (p+1) → Fin (size e+4) :=
  Fin.cases 0 (fun i => ⟨4+i.val,by have := i.isLt; unfold size; omega⟩)

private theorem low (e : Formula p) (i : Fin (p+1)) : (reg e i).val < 4+p :=
  Fin.cases (by simp [reg]; omega) (fun j => by simp [reg]) i

private def code (e : Formula p) := e.code (reg e) (4+p) (by unfold size; omega)
private def result (e : Formula p) : Fin (size e+4) := ⟨4+p,by unfold size; omega⟩
private def scratch (e : Formula p) := (List.finRange (size e+4)).filter fun i => decide (4+p≤i.val)

def predicate (e : Formula p) : Block (size e+4+5+1) :=
  (code e).block.lift.seq ((Block.branch (.dec (Assign.reg (result e)).succ) (.inc 0) .skip).seq
    ((Assign.clearSlots (scratch e)).rename Assign.reg).lift)

private theorem eval_input (c : Assign.Code R) (d : Data R) : (c.eval d).input=d.input := by
  induction c generalizing d with
  | skip | assign => rfl
  | seq _ _ ih jh => exact (jh _).trans (ih _)
  | ifZero _ _ _ ih jh => simp only [Assign.Code.eval]; split <;> first | apply ih | apply jh

private theorem callback (e : Formula p) (d : Data (size e+4)) (v : Fin (p+1) → Nat)
    (hd : d.Fits M) (free : ∀ i : Fin (size e+4), 4+p≤i.val → d.regs i=0)
    (rd : ∀ i, d.regs (reg e i)=v i) (bounded : ∀ i, v i≤N)
    (cap : e.bound N≤M) (b : Bool) (decision : e.value v=b.toNat) :
    Exec M (predicate e) ((Assign.store d).push 0) [] ((Assign.store d).push b.toNat) := by
  obtain ⟨safe,val,keep⟩ := e.code_spec (reg e) (4+p) (by unfold size; omega) (low e) d rd bounded cap
  let z := (code e).eval d
  obtain ⟨run,fit⟩ := (code e).run d hd safe
  have atResult : z.regs (result e)=b.toNat := val.trans decision
  have clear (s : Data (size e+4)) (ok : s.Fits M) (input : s.input=d.input)
      (same : ∀ i : Fin (size e+4), i.val<4+p → s.regs i=d.regs i) :
      Exec M ((Assign.clearSlots (scratch e)).rename Assign.reg) (Assign.store s) [] (Assign.store d) := by
    have eq : Assign.cleared (scratch e) s=d := by
      refine Data.eq_regs ?_ ?_
      · exact input
      intro i
      by_cases h : 4+p≤i.val
      · have mem : i ∈ List.finRange (size e+4) := List.mem_ofFn.mpr ⟨i,rfl⟩
        simp [Assign.cleared,scratch,h,free i h]
      · simpa [Assign.cleared,scratch,h] using same i (by omega)
    exact eq ▸ Assign.store_run (Assign.clearSlots_run (scratch e) s ok)
  refine (run.push (Nat.zero_le _)).seq ?_
  cases b with
  | false =>
    have miss : (Probe.dec (Assign.reg (result e)).succ).take ((Assign.store z).push 0)=none := by
      change (Probe.dec (Assign.reg (result e))).lift.take _=_
      rw [probe_push]; simp [Probe.take,atResult]
    exact .seq (.no miss (.skip (push_fits (Nat.zero_le _) (Assign.store_fits fit))))
      ((clear z fit (eval_input ..) keep).push (Nat.zero_le _))
  | true =>
    let u := z.write (result e) 0
    have uf : u.Fits M := write_fits fit (Nat.zero_le _)
    have one : 1≤M := by change true.toNat≤M; rw [←atResult]; exact fit _
    have hit : (Probe.dec (Assign.reg (result e)).succ).take ((Assign.store z).push 0)=some ((Assign.store u).push 0) := by
      change (Probe.dec (Assign.reg (result e))).lift.take _=_
      rw [probe_push]; unfold u; rw [Assign.store_write]; simp [Probe.take,atResult,Data.write]
    refine .seq (.yes (push_fits (Nat.zero_le _) (Assign.store_fits fit)) hit (front_inc _ one (Assign.store_fits uf)))
      ((clear u uf (eval_input ..) ?_).push one)
    intro i hi
    have ne : i≠result e := fun eq => by subst i; exact Nat.lt_irrefl _ hi
    simpa [u,Data.write,put,ne] using! keep i hi

def program (e : Formula p) := CounterSelection.program (predicate e)

/-- Run all candidates with a fixed set of parameters, including rows
with no matches and queries beyond the last accepted ordinal. -/
theorem run (e : Formula p) (xs : List Unit) (v : Fin p → Nat) (keep : Nat → Bool)
    (wanted limit N M : Nat) (pars : ∀ i, v i≤N) (lim : limit≤N) (nm : N≤M)
    (hw : wanted+1≤M) (cap : e.bound N≤M)
    (test : ∀ i<limit, e.value (Fin.cases i v)=(keep i).toNat) :
    let d := params e xs v
    Exec M (program e) (((Assign.store (CounterSelection.registers d 0 0 0 (wanted+1))).push 0).push limit) []
      (((Assign.store (CounterSelection.state d keep wanted limit)).push 0).push 0) := by
  intro d
  have fit : d.Fits M := Fin.addCases (fun i => by simpa [d,params] using Nat.le_trans (pars i) nm)
    (fun i => by simp [d,params])
  apply CounterSelection.program_run d fit wanted limit hw (Nat.le_trans lim nm)
  intro i hi
  let st := CounterSelection.state d keep wanted i
  have ⟨hh,hs⟩ := scan_registers keep wanted i
  have ic : i≤M := by omega
  have sf : st.Fits M := CounterSelection.fit fit ic (by omega) (by omega) (Nat.le_trans (Nat.sub_le ..) hw)
  have tail (j : Fin (size e)) : st.regs j.succ.succ.succ.succ=d.regs j := rfl
  apply callback e st (Fin.cases i v) sf _ _ (Fin.cases (by omega : i≤N) pars) cap _ (test i hi)
  · intro j hj
    let x : Fin (e.extra+1) := ⟨j.val-(4+p),by have := j.isLt; unfold size at this; omega⟩
    let t := Fin.natAdd p x
    have eq : j=t.succ.succ.succ.succ := Fin.ext (by change j.val=p+(j.val-(4+p))+1+1+1+1; omega)
    rw [eq,tail]; simp [d,params,t]
  · refine Fin.cases rfl (fun j => ?_)
    simp only [reg,Fin.cases_succ]
    have eq : (⟨4+j.val, by unfold size; omega⟩ : Fin (size e+4))=(j.castAdd (e.extra+1)).succ.succ.succ.succ := Fin.ext (by simp; omega)
    rw [eq,tail]; simp [d,params]

end Threshold.Layout.FormulaSelection
