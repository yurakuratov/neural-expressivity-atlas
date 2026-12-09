import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerDispatch

/-! Invoke an existing saved-length reader from the global transformer
dispatcher. The length, address, wire ordinal and four result fields already
occupy shared registers. Only scratch registers need clearing. -/
namespace Threshold.Layout.SavedGateCall
open SharedDNF.UniformDNF.Controller.CounterMachine
open Dimensions (dimensionRegisters low lowView)
open Assign (clearSlots cleared clearSlots_run)

abbrev rank (b : Nat) := dimensionRegisters b+5

-- Move local register 1 (the saved reader's unused first request field)
-- to the end. This aligns the other request and result fields with the caller.
private def port (b a : Nat) (room : b+6 ≤ a) (i : Fin (rank b+1)) : Fin (dimensionRegisters a) :=
  ⟨if i.val=0 then 0 else if i.val=1 then rank b else i.val-1,by
    have h := i.isLt; unfold rank dimensionRegisters at *; split <;> (first | omega | split <;> omega)⟩

private theorem injective (i j : Fin (rank b+1)) (eq : port b a room i=port b a room j) : i=j := by
  have h := congrArg Fin.val eq
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  simp only [port] at h
  split at h <;> split at h <;> (repeat' split at h) <;> omega

private def unused (b : Nat) : List (Fin (rank b+1)) :=
  (List.finRange _).filter fun i => decide (i.val ≠ 0 ∧ i.val ≠ 6 ∧ i.val ≠ 14)

def seed (b n addr wanted : Nat) (input : List Unit) :=
  (Assign.store (Dimensions.seed b (RoutedLookup.request input addr wanted))).push n

theorem seed_regs (b n addr wanted : Nat) (input : List Unit) (i : Fin (rank b+1)) :
    (seed b n addr wanted input).regs i =
      if i.val=0 then n else if i.val=6 then wanted else if i.val=14 then addr else 0 := by
  refine Fin.cases rfl (fun j => ?_) i
  change (Assign.store (Dimensions.seed b (RoutedLookup.request input addr wanted))).regs j = _
  refine Fin.addCases (m := dimensionRegisters b) (n := 5) (fun u => ?_) (fun t => ?_) j
  · refine Fin.addCases (m := 32) (fun v => ?_) (fun t => ?_) u
    · simp only [Assign.store,Dimensions.seed,Fin.addCases_left,RoutedLookup.request,Fin.val_succ,Fin.val_castAdd]
      revert v
      iterate 32
        refine Fin.cases (by rfl) ?_
      exact fun i => i.elim0
    · simp only [Assign.store,Dimensions.seed,Fin.addCases_left,Fin.addCases_right,
        Fin.val_succ,Fin.val_castAdd,Fin.val_natAdd]
      split <;> (first | omega | split <;> (first | omega | split <;> omega))
  · simp only [Assign.store,Fin.addCases_right,Fin.val_succ,Fin.val_natAdd]
    unfold dimensionRegisters
    split <;> (first | omega | split <;> (first | omega | split <;> omega))

def adapter (b a : Nat) (room : b+6 ≤ a) (reader : Block (rank b+1)) :=
  (((clearSlots (unused b)).seq reader).rename (port b a room)).rename Assign.reg

/-- The inner reader starts with three binary arguments and zero scratch
registers. Its physical input is empty after global dispatch. -/
theorem adapter_run (b a : Nat) (room : b+6 ≤ a) (reader : Block (rank b+1))
    (z : Data (dimensionRegisters a)) (fit : z.Fits M) (ready : lowView z=Regions.prepared n addr wanted origin idx)
    {result : Data (rank b)} (run : Exec M reader (seed b n addr wanted []) [] (result.push 0))
    (fields : ScoreWires.Result (Dimensions.results result) gate wanted) :
    ∃ out, Exec M (adapter b a room reader) ((Assign.store z).write (Assign.reg (low a 16)) 0) [] (Assign.store out) ∧
      ScoreWires.Result (lowView out) gate wanted := by
  let d := z.write (low a 16) 0
  let small : Data (rank b+1) := ⟨d.input,d.regs ∘ port b a room⟩
  have df : d.Fits M := write_fits fit (Nat.zero_le _)
  have sf : small.Fits M := fun j => df _
  have hval (j : Fin 32) := congrArg (fun w : Data 32 => w.regs j) ready
  have same : cleared (unused b) small=seed b n addr wanted [] := by
    refine Data.eq_regs (congrArg (fun w : Data 32 => w.input) ready) ?_
    intro j
    rw [seed_regs]
    change (if j ∈ unused b then 0 else small.regs j)=_
    have mem : j ∈ List.finRange _ := List.mem_ofFn.mpr ⟨j,rfl⟩
    simp only [unused,List.mem_filter,mem,true_and,decide_eq_true_eq]
    have read (i : Fin 32) (val : (port b a room j).val=i.val) (ne : i ≠ 16) :
        small.regs j=(Regions.prepared n addr wanted origin idx).regs i := by
      have mapped : port b a room j=low a i := Fin.ext val
      have apart : low a i≠low a 16 := fun h => ne (Fin.ext (congrArg (fun k : Fin (dimensionRegisters a) => k.val) h))
      change (z.write (low a 16) 0).regs (port b a room j)=_
      rw [mapped,LookupWires.reg_write,ite_eq_right apart]; exact hval i
    by_cases zero : j.val=0
    · simp only [zero,ne_eq,not_true_eq_false,false_and,ite_false]
      exact read 0 (by simp [port,zero]) (by decide)
    by_cases slot : j.val=6
    · simp [slot]
      exact read 5 (by simp [port,slot]; rfl) (by decide)
    by_cases addrPort : j.val=14
    · simp [addrPort]
      exact read 13 (by simp [port,addrPort]; rfl) (by decide)
    simp [zero,slot,addrPort]
  have clean := clearSlots_run (unused b) small sf
  rw [same] at clean
  have exec := (clean.seq run).rename (port b a room) injective d df
  have start : d.overlay (port b a room) small=d := overlay_eq injective _ _ _ rfl (fun _ => rfl) (fun _ _ => rfl)
  rw [start] at exec
  change Exec M _ d [] _ at exec
  refine ⟨d.overlay (port b a room) (result.push 0),?_,?_⟩
  · rw [←Assign.store_write]; exact Assign.store_run exec
  have atPort (i : Fin (rank b)) : (d.overlay (port b a room) (result.push 0)).regs (port b a room i.succ)=result.regs i :=
    overlay_at injective .. 
  exact ⟨(atPort (Dimensions.port32 b 8)).trans fields.1,(atPort (Dimensions.port32 b 9)).trans fields.2.1,
    (atPort (Dimensions.port32 b 6)).trans fields.2.2.1,fun j h => (atPort (Dimensions.port32 b 7)).trans (fields.2.2.2 j h)⟩

end Threshold.Layout.SavedGateCall
