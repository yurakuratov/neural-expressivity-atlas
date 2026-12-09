import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WriterNormalization

/-! Read a normalized gate of a focused circuit from the saved input length.
The true gate has the absolute address given by the number of input wires. -/
namespace Threshold.Layout.TapeWriter.PrefixQuery
open SharedDNF.UniformDNF.Controller.CounterMachine
open Dimensions (dimensionRegisters low lowView)
open SavedGateCall (rank)

/-- One extra register preserves the anchor address across the raw read.
The remaining normalizer ports use the reader’s low fields and its five
arithmetic scratch registers, which are zero again after each call. -/
def port (a : Nat) (j : Fin (32+5)) : Fin (rank a+1+1) :=
  Fin.addCases (fun i : Fin 32 => if i=12 then 0 else (Assign.reg (low a i)).succ.succ)
    (fun t : Fin 5 => (Fin.natAdd (dimensionRegisters a) t).succ.succ) j

private theorem port_val (a : Nat) (i : Fin (32+5)) :
    (port a i).val=if i.val=12 then 0 else if i.val<32 then i.val+2 else dimensionRegisters a+(i.val-32)+2 := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · simp only [port,Fin.addCases_left,Fin.val_castAdd]
    by_cases h : j=12
    · subst j; rfl
    · have ne : j.val≠12 := fun e => h (Fin.ext e)
      rw [ite_eq_right h,ite_eq_right ne,ite_eq_left j.isLt]; rfl
  · simp only [port,Fin.addCases_right,Fin.val_succ,Fin.val_natAdd]
    have h := t.isLt
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]; omega

theorem port_inj (a : Nat) (i j : Fin (32+5)) (h : port a i=port a j) : i=j := by
  have eq := congrArg Fin.val h
  rw [port_val,port_val] at eq
  have big : 32≤dimensionRegisters a := Nat.le_add_right ..
  apply Fin.ext; repeat' split at eq
  all_goals omega

def resultPort (a : Nat) (i : Fin 32) := port a (Assign.reg i)

def view (a : Nat) (d : Data (rank a+1+1)) : Data 32 :=
  ⟨d.input,fun i => d.regs (resultPort a i)⟩

def program (a : Nat) (reader : Block (rank a+1)) : Block (rank a+1+1) :=
  reader.lift.seq (normalize.block.rename (port a))

private theorem before_normalize (a : Nat) (z : Data (dimensionRegisters a)) (one : Nat) :
    let state := ((Assign.store z).push 0).push one
    let v := view a state
    state.overlay (port a) (Assign.store v)=state := by
  intro state v
  apply overlay_eq (port_inj a) _ _ _ rfl _ (fun _ _ => rfl)
  intro i; refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · exact Assign.store_reg .. 
  · simp only [Assign.store,Fin.addCases_right,port,state,Data.push,Fin.cases_succ]

/-- A call returns the normalized metadata and the absolute address of the
requested source. It accepts every source of the normalized gate. -/
theorem run (a : Nat) (reader : Block (rank a+1)) (input : List Unit) (gate : Row)
    (wanted one : Nat) (oneFit : one≤M) (room : 1≤M)
    {seed : Data (rank a+1)} (raw : ∃ out, Exec M reader seed [] ((Assign.store out).push 0) ∧
      out.input=input ∧ ScoreWires.Result (lowView out) gate wanted) :
    ∃ final, Exec M (program a reader) (seed.push one) [] final ∧
      final.input=input ∧ ScoreWires.Result (view a final) (gate.normalized one) wanted := by
  obtain ⟨z,go,inp,ok⟩ := raw
  let state := ((Assign.store z).push 0).push one
  let v := view a state
  have fields : ScoreWires.Result v gate wanted := by
    obtain ⟨dir,cut,arity,src⟩ := ok
    have get (i : Fin 32) (ne : i≠12) : v.regs i=(lowView z).regs i := by
      change state.regs (port a (i.castAdd 5))=_
      rw [port,Fin.addCases_left,ite_eq_right ne]
      exact Assign.store_reg ..
    exact ⟨(get 8 (by decide)).trans dir,(get 9 (by decide)).trans cut,(get 6 (by decide)).trans arity,
      fun j hj => (get 7 (by decide)).trans (src j hj)⟩
  have fit := (go.push oneFit).finish
  have vf : v.Fits M := fun i => fit (resultPort a i)
  obtain ⟨out,convert,emptyEq,answer⟩ := normalize_run v gate wanted one vf room rfl fields
  let final := state.overlay (port a) (Assign.store out)
  have placed := convert.rename (port a) (port_inj a) state fit
  rw [before_normalize] at placed
  have same (i : Fin 32) : (view a final).regs i=out.regs i :=
    (overlay_at (port_inj a) state (Assign.store out) (Assign.reg i)).trans (Assign.store_reg ..)
  refine ⟨final,(go.push oneFit).seq placed,emptyEq.trans inp,?_⟩
  obtain ⟨dir,cut,arity,src⟩ := answer
  exact ⟨(same _).trans dir,(same _).trans cut,(same _).trans arity,fun j hj => (same _).trans (src j hj)⟩

end Threshold.Layout.TapeWriter.PrefixQuery
