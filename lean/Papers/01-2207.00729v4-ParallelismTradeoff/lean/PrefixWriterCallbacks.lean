import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WriterPadding

namespace Threshold.Layout.TapeWriter.Callback
open SharedDNF.UniformDNF.Controller.CounterMachine
open TransformerSetup (registers saved WorkspaceClear)
open Frame (core Padded packed liveState)
open SavedGateCall (rank)

/-- Skip the synthetic leading true gate. A positive test restores the
row cursor before entering the gate reader. -/
private def onGate (i : Fin R) (body : Block R) :=
  Block.branch (.dec i) ((Block.inc i).seq body) .skip

private theorem on_zero (i : Fin R) (body : Block R) (d : Data R) (fit : d.Fits M) (h : d.regs i=0) :
    Exec M (onGate i body) d [] d := .no (by simp [Probe.take,h]) (.skip fit)

private theorem on_succ (i : Fin R) (body : Block R) (d e : Data R) (h : d.regs i=j+1)
    (go : Exec M body d [] e) : Exec M (onGate i body) d [] e := by
  have restore : (d.write i j).inc i=d := by
    simp only [Data.write,Data.inc,put_get,put_twice,←h,put_self]
  have fit := go.start
  have df := write_fits (i := i) fit (Nat.le_trans (Nat.le_succ _) (h ▸ fit i))
  exact .yes fit (by simp [Probe.take,h,Data.write])
    ((Exec.inc (r := i) df (by rw [restore]; exact fit)).seq (by rw [restore]; exact go))

private def metaReq (js : List Dimensions.Binding) : Request ((core js+1)+6) :=
  ⟨(saved js 0 0).succ.succ.succ.succ.succ.succ.succ,
   (saved js 0 1).succ.succ.succ.succ.succ.succ.succ,6,.const 0⟩

private def srcReq (js : List Dimensions.Binding) : Request (core js+1+1+1) :=
  ⟨(saved js 0 0).succ.succ.succ,(saved js 0 1).succ.succ.succ,2,.reg 1⟩

private def metaBlock (js : List Dimensions.Binding) (a : Nat) (reader : Block (rank a+1)) :=
  let q := metaReq js
  onGate (Assign.reg (Frame.left (work a) q.row)) (query a q reader (metadataFields a (core js+1)))

def metadata (js : List Dimensions.Binding) (a : Nat) (reader : Block (rank a+1)) :
    Block (registers js (work a+5)+1+6) :=
  (metaBlock js a reader).rename (Fin.cast (by change core js+1+6+work a+5=core js+(work a+5)+1+6; omega))

def source (js : List Dimensions.Binding) (a : Nat) (reader : Block (rank a+1)) :
    Block (registers js (work a+5)+1+1+1) :=
  (query a (srcReq js) reader (sourceField a (core js+1+1))).rename
    (Fin.cast (by change core js+1+1+1+work a+5=core js+(work a+5)+1+1+1; omega))

/-- For an output port of a gate, the first emitted row is the shared true
gate, and row `j+1` is precisely the normalized row of gate `j`. -/
private theorem first_row (C : Net inputs outputs) (target : Nat) (noninput : inputs≤target) :
    outputRow inputs C.size target (netRow C) 0=⟨.atLeast,0,0,Fin.elim0⟩ := by
  simp [outputRow,ite_eq_right (Nat.not_lt_of_ge noninput)]

private theorem later_row (C : Net inputs outputs) (target : Nat) (j : Fin (min C.size (target-inputs))) :
    outputRow inputs C.size target (netRow C) j.succ=(netRow C ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left ..)⟩).normalized inputs :=
  Fin.cases_succ ..

def ReadsNet (reader : Block (rank a+1)) (C : Net inputs outputs) (n M : Nat) :=
  ∀ (u : Fin C.size) (slot : Nat), slot≤(netRow C u).arity →
  ∃ out, Exec M reader (SavedGateCall.seed a n (inputs+1+u.val) slot []) [] ((Assign.store out).push 0) ∧
    out.input=[] ∧ ScoreWires.Result (Dimensions.lowView out) (netRow C u) slot

/-- Both callback programs restore the caller, including the whole private
register file, after each invocation. Their physical input stays empty. -/
theorem supplies_net (js : List Dimensions.Binding) (a : Nat) (reader : Block (rank a+1)) (C : Net inputs outputs) (target : Nat)
    (n M : Nat) (host : Data (registers js (work a+5))) (fit : host.Fits M) (empty : host.input=[])
    (len : host.regs (saved js (work a+5) 0)=n) (num : host.regs (saved js (work a+5) 1)=inputs)
    (tgt : host.regs (saved js (work a+5) 2)=target)
    (clean : WorkspaceClear js (work a+5) host) (room : 1≤M)
    (noninput : inputs≤target) (read : ReadsNet reader C n M) :
    Supplies (metadata js a reader) (source js a reader) (outputRow inputs C.size target (netRow C)) host M := by
  let d := liveState js (work a+5) host
  have pad : Padded d host := Frame.padded_workspace js _ host clean
  have df : d.Fits M := fun i => fit (i.castAdd _)
  have get (i : Fin 3) : d.regs (saved js 0 i)=host.regs (saved js (work a+5) i) := pad.live _ _ rfl
  have limit : target≤M := by change target≤M; rw [←tgt]; exact fit _
  have addrFit (j : Fin (min C.size (target-inputs))) : inputs+1+j.val≤M := by
    have bound := Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right ..)
    change inputs≤target at noninput
    omega
  have small (j : Fin (min C.size (target-inputs))) : j.val+1≤M := by have := addrFit j; omega
  have blankFit {R : Nat} (x : Data R) (h : x.Fits M) : (blank x).Fits M := by
    repeat' apply push_fits (Nat.zero_le _)
    exact h
  constructor
  · refine Fin.cases ?_ (fun j => ?_)
    · rw [first_row C target noninput]
      let z := blank (d.push 0)
      have zp := (pad.push 0).blank
      have zf := blankFit _ (push_fits (Nat.zero_le _) df)
      have go := on_zero (Assign.reg (Frame.left (work a) (metaReq js).row)) (query a (metaReq js) reader (metadataFields a (core js+1))) (packed z (work a))
        (Assign.store_fits (Frame.fits _ _ zf (fun _ => Nat.zero_le _))) (by rw [Assign.store_reg,Frame.left_reg]; rfl)
      exact Frame.packed_run z z _ _ (work a) _ go zp zp (blankFit _ (push_fits (Nat.zero_le _) fit))
    · let u : Fin C.size := ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left ..)⟩
      let row := netRow C u
      have eq : (outputRow inputs C.size target (netRow C)) j.succ=row.normalized inputs := later_row C target j
      rw [eq]
      let state := blank (d.push j.succ.val)
      let q := metaReq js
      have start := (pad.push j.succ.val).blank
      have finish := (pad.push j.succ.val).prepared (row.normalized inputs)
      have sf : state.Fits M := blankFit _ (push_fits (small j) df)
      have nl : state.regs q.length=n := (get 0).trans len
      have ni : state.regs q.anchor=inputs := (get 1).trans num
      have ix : state.regs q.row=j.val+1 := rfl
      have address : state.regs q.anchor+state.regs q.row=inputs+1+u.val := by rw [ni,ix]; dsimp only [u]; omega
      have inp : state.input=[] := empty
      have raw := read u 0 (Nat.zero_le _)
      rw [←address,←nl,←inp] at raw
      have call := query_run a q reader _ state (prepared (d.push j.succ.val) (row.normalized inputs)) row sf room
        (Nat.zero_le _) (address ▸ addrFit j) raw (by
          intro z zf ok; rw [ni] at ok; exact metadata_fields_run a _ z _ sf zf ok)
      have go := on_succ (Assign.reg (Frame.left (work a) q.row)) _ _ _ (by rw [Assign.store_reg,Frame.left_reg]; exact ix) call
      exact Frame.packed_run _ _ _ _ (work a) _ go start finish (blankFit _ (push_fits (small j) fit))
  · refine Fin.cases ?_ (fun j => ?_)
    · intro slot; rw [first_row C target noninput] at slot; exact slot.elim0
    · unfold LoadsSource
      let u : Fin C.size := ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left ..)⟩
      let row := netRow C u
      have eq : (outputRow inputs C.size target (netRow C)) j.succ=row.normalized inputs := later_row C target j
      rw [eq]
      intro slot
      have bound := normalized_request row inputs slot.val (.inr slot.isLt)
      obtain ⟨out,raw,endInput,result⟩ := read u slot.val bound
      have slotFit := raw.start (⟨6,by unfold rank Dimensions.dimensionRegisters; omega⟩ : Fin (rank a+1))
      rw [SavedGateCall.seed_regs] at slotFit
      change slot.val≤M at slotFit
      let state := ((d.push j.succ.val).push slot.val).push 0
      let q := srcReq js
      have nl : state.regs q.length=n := (get 0).trans len
      have ni : state.regs q.anchor=inputs := (get 1).trans num
      have ix : state.regs q.row=j.val+1 := rfl
      have ordinal : q.slot.val state=slot.val := rfl
      have address : state.regs q.anchor+state.regs q.row=inputs+1+u.val := by rw [ni,ix]; dsimp only [u]; omega
      have inp : state.input=[] := empty
      rw [←address,←nl,←inp] at raw
      let field := (row.normalized inputs).source slot
      have sf : state.Fits M := push_fits (Nat.zero_le _) (push_fits slotFit (push_fits (small j) df))
      have call := query_run a q reader _ state (((d.push j.succ.val).push slot.val).push field) row sf room
        slotFit (address ▸ addrFit j) ⟨out,raw,endInput.trans inp.symm,result⟩ (by
          intro z zf ok; rw [ni,ordinal] at ok; exact source_field_run a _ z _ slot sf zf ok)
      exact Frame.packed_run _ _ _ _ (work a) _ call (((pad.push _).push _).push 0) (((pad.push _).push _).push field)
        (push_fits (Nat.zero_le _) (push_fits slotFit (push_fits (small j) fit)))

#print axioms supplies_net
end Threshold.Layout.TapeWriter.Callback
