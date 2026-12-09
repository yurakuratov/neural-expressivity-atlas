import Research.LookupFormula

/-! Relocate a ten-register lookup kernel into the reserved scratch registers
of the gate writer. A call restores the input and every caller register. -/
namespace Research.LookupFormula
open SharedDNF.UniformDNF.Controller.CounterMachine
open Threshold.Layout.LocalLookup (Callback)
open Threshold.Layout.CounterSelection (place)
private theorem reg_write (d : Data R) (i j : Fin R) (v : Nat) : (d.write i v).regs j = if j=i then v else d.regs j := rfl
def seed (input : List Unit) (w x j : Nat) : Data 10 :=
  ⟨input,fun i => if i=0 then w else if i=1 then x else if i=2 then j else 0⟩
def blank (input : List Unit) := Assign.zeros 10 input

private def ports (loc : Fin 10 → Fin N) : Fin (15+1) → Fin (N+5+1) :=
  Fin.cases 0 (fun j => (Fin.addCases (motive:=fun _ => Fin (N+5)) (fun i => Assign.reg (loc i)) (Fin.natAdd N) j).succ)

private theorem ports_inj (loc : Fin 10 → Fin N) (hi : ∀ {a b}, loc a=loc b → a=b) :
    ∀ i j, ports loc i=ports loc j → i=j := by
  intro i
  refine Fin.cases ?_ (fun a => ?_) i
  · intro j; refine Fin.cases (fun _ => rfl) (fun _ h => False.elim (Fin.succ_ne_zero _ h.symm)) j
  · intro j
    refine Fin.cases (fun h => False.elim (Fin.succ_ne_zero _ h)) (fun b h => ?_) j
    apply congrArg Fin.succ
    simp only [ports,Fin.cases_succ,Fin.succ_inj] at h
    have eq := h
    revert eq
    refine Fin.addCases (m:=10) (n:=5) (fun u => ?_) (fun v => ?_) a <;>
      refine Fin.addCases (m:=10) (n:=5) (fun r => ?_) (fun t => ?_) b <;>
      simp only [Fin.addCases_left,Fin.addCases_right] <;> intro eq
    · exact congrArg _ (hi (Fin.ext (congrArg (fun z : Fin (N+5) => z.val) eq)))
    · have := congrArg Fin.val eq; change (loc u).val=N+t.val at this; have := (loc u).isLt; omega
    · have := congrArg Fin.val eq; change N+v.val=(loc r).val at this; have := (loc r).isLt; omega
    · exact congrArg _ (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))

private def load (loc : Fin 10 → Fin N) (w x j : Fin N) : Assign.Code N :=
  (Assign.set (loc 2) (.reg j)).seq ((Assign.set (loc 1) (.reg x)).seq (Assign.set (loc 0) (.reg w)))

def isolated (kernel : Block (15+1)) : Callback := fun row wid col base room =>
  let loc := place base room
  ((load loc wid row col).block.lift).seq (kernel.rename (ports loc))

theorem isolated_run (kernel : Block (15+1)) (s : Data N) (hs : s.Fits M)
    (row wid col : Fin N) (room : base+10≤N) (hr : row.val<base) (hw : wid.val<base)
    (fresh : ∀ i, s.regs (place base room i)=0)
    (go : Exec M kernel ((Assign.store (seed s.input (s.regs wid) (s.regs row) (s.regs col))).push 0) []
      ((Assign.store (blank s.input)).push bit)) :
    Exec M (isolated kernel row wid col base room) ((Assign.store s).push 0) [] ((Assign.store s).push bit) := by
  let loc := place base room
  have inj : ∀ {a b}, loc a=loc b → a=b := fun {a b} h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have ne (r : Fin N) (lt : r.val<base) (i : Fin 10) : r≠loc i := by
    intro h; have eq := congrArg Fin.val h; change r.val=base+i.val at eq; omega
  let s' := ((s.write (loc 2) (s.regs col)).write (loc 1) (s.regs row)).write (loc 0) (s.regs wid)
  have prep := (load loc wid row col).run s hs (by
    simp [load,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operand.val,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,reg_write,ne row hr,ne wid hw]
    exact ⟨hs _,hs _,hs _⟩)
  have eq : (load loc wid row col).eval s=s' := by
    simp [s',load,Assign.Code.eval,Assign.set,Assign.Operation.value,Assign.Operand.val,
      SharedDNF.UniformDNF.Controller.Op.apply,reg_write,ne row hr,ne wid hw]
  rw [eq] at prep
  let start := (Assign.store s).push 0
  have trans (d : Data 10) (t : Data N) (v : Nat) (inp : d.input=t.input)
      (on : ∀ i, d.regs i=t.regs (loc i)) (off : ∀ j, (∀ i, loc i≠j) → s.regs j=t.regs j) :
      start.overlay (ports loc) ((Assign.store d).push v)=(Assign.store t).push v := by
    apply overlay_eq (ports_inj loc inj) _ _ _ inp
    · refine Fin.cases rfl (fun j => ?_)
      refine Fin.addCases (m:=10) (n:=5) (fun i => ?_) (fun i => ?_) j
      · simpa only [ports,Fin.cases_succ,Fin.addCases_left,Data.push,Assign.store,Assign.reg] using on i
      · simp only [ports,Fin.cases_succ,Fin.addCases_right,Data.push,Assign.store]
    · refine Fin.cases (fun h => False.elim (h 0 rfl)) (fun j h => ?_)
      refine Fin.addCases (m:=N) (n:=5) (fun i away => ?_) (fun i _ => by simp [start,Data.push,Assign.store]) j h
      simp only [start,Data.push,Fin.cases_succ,Assign.store,Fin.addCases_left]
      apply off i
      intro a eql
      exact away ((a.castAdd 5).succ) (by simp [ports,Assign.reg,eql])
  have beginEq := trans (seed s.input (s.regs wid) (s.regs row) (s.regs col)) s' 0 rfl (by
    have same (a b : Fin 10) : loc a=loc b ↔ a=b := ⟨inj,congrArg loc⟩
    intro i; simp only [seed,s',reg_write,same]
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> simp [h0,h1,h2,loc,fresh]) (by
    intro j away; simp [s',reg_write,Ne.symm (away 0),Ne.symm (away 1),Ne.symm (away 2)])
  have endEq := trans (blank s.input) s bit rfl (fun i => (fresh i).symm) (fun _ _ => rfl)
  have call := go.rename (ports loc) (ports_inj loc inj) start (push_fits (Nat.zero_le _) (Assign.store_fits hs))
  rw [beginEq,endEq] at call
  exact (prep.1.push (Nat.zero_le _)).seq call
end Research.LookupFormula
