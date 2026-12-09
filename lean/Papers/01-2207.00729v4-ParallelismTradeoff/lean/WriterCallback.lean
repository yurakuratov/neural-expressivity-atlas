import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WriterRegisterFrame

namespace Threshold.Layout.TapeWriter.Callback
open SharedDNF.UniformDNF.Controller.CounterMachine
open Assign (Operand)
open Dimensions (dimensionRegisters lowView)
open SavedGateCall (rank)
open Frame (join load save)

abbrev work (a : Nat) := rank a+1+1

private def addr (a : Nat) (i : Fin 16) : Fin (work a) :=
  ⟨i.val,by have := i.isLt; unfold work rank dimensionRegisters; omega⟩

structure Request (R : Nat) where
  length : Fin R
  anchor : Fin R
  row : Fin R
  slot : Operand R

private abbrev plus := Assign.Operation.arith .plus
private abbrev minus := Assign.Operation.arith .minus

private def request (a : Nat) (q : Request R) : Block ((R+work a)+5) :=
  (load (addr a 0) plus (.reg q.anchor) (.const 0)).seq
  ((load (addr a 1) plus (.reg q.length) (.const 0)).seq
  ((load (addr a 7) plus q.slot (.const 0)).seq
    (load (addr a 15) plus (.reg q.anchor) (.reg q.row))))

private theorem seed_eq (a n anchor index wanted : Nat) (input : List Unit) :
    ((((Assign.zeros (work a) input).write (addr a 0) anchor).write (addr a 1) n).write
      (addr a 7) wanted).write (addr a 15) index =
    (SavedGateCall.seed a n index wanted input).push anchor := by
  apply Data.eq_regs
  · rfl
  · refine Fin.cases ?_ (fun j => ?_)
    · simp +decide [LookupWires.reg_write,addr,Data.push]
    · change _=(SavedGateCall.seed a n index wanted input).regs j
      rw [SavedGateCall.seed_regs]
      have test (i : Fin 16) : j.succ=addr a i ↔ j.val+1=i.val := Fin.ext_iff
      simp only [LookupWires.reg_write,test,Assign.zeros]
      change (if j.val+1=15 then _ else if j.val+1=7 then _ else if j.val+1=1 then _ else if j.val+1=0 then _ else _) = _
      by_cases h₁ : j.val=0 <;> by_cases h₂ : j.val=6 <;> by_cases h₃ : j.val=14 <;>
        simp_all (config := { decide := true }) only [ite_eq_left,ite_eq_right,Nat.add_one_ne_zero] <;>
        repeat' split
      all_goals first | rfl | omega

private theorem request_run (a : Nat) (q : Request R) (d : Data R) (fit : d.Fits M)
    (slot : q.slot.val d≤M) (sum : d.regs q.anchor+d.regs q.row≤M) :
    let seed := (SavedGateCall.seed a (d.regs q.length) (d.regs q.anchor+d.regs q.row) (q.slot.val d) d.input).push (d.regs q.anchor)
    Exec M (request a q) (Assign.store (join d (Assign.zeros (work a) d.input))) [] (Assign.store (join d seed)) := by
  let z := Assign.zeros (work a) d.input
  let z1 := z.write (addr a 0) (d.regs q.anchor)
  let z2 := z1.write (addr a 1) (d.regs q.length)
  let z3 := z2.write (addr a 7) (q.slot.val d)
  have f : z.Fits M := fun _ => Nat.zero_le _
  have f1 : z1.Fits M := write_fits f (fit _)
  have f2 : z2.Fits M := write_fits f1 (fit _)
  have f3 : z3.Fits M := write_fits f2 slot
  have h1 := Frame.load_run d z fit f (addr a 0) plus (.reg q.anchor) (.const 0) (fit _) (Nat.zero_le M) (fit _)
  have h2 := Frame.load_run d z1 fit f1 (addr a 1) plus (.reg q.length) (.const 0) (fit _) (Nat.zero_le M) (fit _)
  have h3 := Frame.load_run d z2 fit f2 (addr a 7) plus q.slot (.const 0) slot (Nat.zero_le M) slot
  have h4 := Frame.load_run d z3 fit f3 (addr a 15) plus (.reg q.anchor) (.reg q.row) (fit _) (fit _) sum
  dsimp only
  rw [←seed_eq]
  exact h1.seq (h2.seq (h3.seq h4))

/-- Run a row query, export the requested fields, then clear the entire
private register file so it is ready to service the next row. -/
def query (a : Nat) (q : Request R) (reader : Block (rank a+1)) (exportFields : Block ((R+work a)+5)) :=
  (request a q).seq ((Frame.call R (PrefixQuery.program a reader)).seq
    (exportFields.seq (Frame.call R (Assign.wipe (work a)))))

theorem query_run (a : Nat) (q : Request R) (reader : Block (rank a+1)) (exportFields : Block ((R+work a)+5))
    (d e : Data R) (gate : Row) (fit : d.Fits M) (room : 1≤M) (slot : q.slot.val d≤M)
    (sum : d.regs q.anchor+d.regs q.row≤M)
    (raw : ∃ out, Exec M reader (SavedGateCall.seed a (d.regs q.length) (d.regs q.anchor+d.regs q.row) (q.slot.val d) d.input)
      [] ((Assign.store out).push 0) ∧ out.input=d.input ∧ ScoreWires.Result (lowView out) gate (q.slot.val d))
    (exportOk : ∀ z : Data (work a), z.Fits M → ScoreWires.Result (PrefixQuery.view a z) (gate.normalized (d.regs q.anchor)) (q.slot.val d) →
      Exec M exportFields (Assign.store (join d z)) [] (Assign.store (join e z))) :
    Exec M (query a q reader exportFields) (Assign.store (join d (Assign.zeros (work a) d.input))) []
      (Assign.store (join e (Assign.zeros (work a) d.input))) := by
  obtain ⟨z,read,inp,res⟩ := PrefixQuery.run a reader d.input gate (q.slot.val d) (d.regs q.anchor) (fit _) room raw
  have output := exportOk z read.finish res
  have ef : e.Fits M := fun i => (Frame.left_reg e z i) ▸ (Assign.store_reg ..) ▸ output.finish (Assign.reg (Frame.left (work a) i))
  have clean := Frame.call_run e ef (Assign.wipe_run z read.finish)
  rw [inp] at clean
  exact (request_run a q d fit slot sum).seq ((Frame.call_run d fit read).seq (output.seq clean))

def metadataFields (a R : Nat) : Block (((R+6)+work a)+5) :=
  let port := PrefixQuery.resultPort a
  (save (0 : Fin (R+6)) plus (.reg (port 8)) (.const 0)).seq
  ((save 1 plus (.reg (port 9)) (.const 0)).seq
  ((save 2 minus (.reg (port 6)) (.reg (port 9))).seq (save 3 plus (.reg (port 6)) (.const 0))))

def sourceField (a R : Nat) : Block (((R+1)+work a)+5) :=
  save (0 : Fin (R+1)) plus (.reg (PrefixQuery.resultPort a 7)) (.const 0)

private theorem write_front (d : Data R) (a v : Nat) : (d.push a).write 0 v=d.push v := by
  apply Data.eq_regs
  · rfl
  · exact Fin.cases rfl (fun i => by simp [Data.push,Data.write,put,Fin.succ_ne_zero])

private theorem write_next (d : Data R) (a : Nat) (i : Fin R) (v : Nat) :
    (d.push a).write i.succ v=(d.write i v).push a := by
  apply Data.eq_regs
  · rfl
  · refine Fin.cases ?_ (fun j => ?_)
    · simp [Data.push,Data.write,put,Ne.symm (Fin.succ_ne_zero _)]
    · by_cases h : j=i <;> simp [Data.push,Data.write,put,h]

theorem metadata_fields_run (a : Nat) (d : Data R) (z : Data (work a)) (row : Row)
    (fit : (blank d).Fits M) (zf : z.Fits M) (ok : ScoreWires.Result (PrefixQuery.view a z) row wanted) :
    Exec M (metadataFields a R) (Assign.store (join (blank d) z)) [] (Assign.store (join (prepared d row) z)) := by
  let port := PrefixQuery.resultPort a
  have copy (state : Data (R+6)) (sf : state.Fits M) (dest : Fin (R+6)) (src : Fin 32) :=
    Frame.save_run state z sf zf dest plus (.reg (port src)) (.const 0) (zf _) (Nat.zero_le M) (zf _)
  let d0 := (blank d).write 0 (z.regs (port 8))
  let d1 := d0.write 1 (z.regs (port 9))
  let d2 := d1.write 2 (z.regs (port 6)-z.regs (port 9))
  have f0 : d0.Fits M := write_fits fit (zf _)
  have f1 : d1.Fits M := write_fits f0 (zf _)
  have diff := Nat.le_trans (Nat.sub_le (z.regs (port 6)) (z.regs (port 9))) (zf _)
  have f2 : d2.Fits M := write_fits f1 diff
  have second := Frame.save_run d1 z f1 zf 2 minus (.reg (port 6)) (.reg (port 9)) (zf _) (zf _) diff
  have run := (copy _ fit 0 8).seq ((copy _ f0 1 9).seq (second.seq (copy _ f2 3 6)))
  obtain ⟨flag,cut,arity,_⟩ := ok
  change z.regs (port 8)=directionFlag row.direction at flag
  change z.regs (port 9)=row.cutoff at cut
  change z.regs (port 6)=row.arity at arity
  have fields : d2.write 3 (z.regs (port 6))=prepared d row := by
    dsimp only [d2,d1,d0,blank,prepared]
    rw [flag,cut,arity,write_front]
    change ((((_ : Data (R+5)).push _).write (0 : Fin (R+5)).succ _).write (0 : Fin (R+4)).succ.succ _).write (0 : Fin (R+3)).succ.succ.succ _=_
    simp only [write_next,write_front]
  exact fields ▸ run

theorem source_field_run (a : Nat) (d : Data R) (z : Data (work a)) (row : Row) (slot : Fin row.arity)
    (fit : (d.push 0).Fits M) (zf : z.Fits M) (ok : ScoreWires.Result (PrefixQuery.view a z) row slot.val) :
    Exec M (sourceField a R) (Assign.store (join (d.push 0) z)) [] (Assign.store (join (d.push (row.source slot)) z)) := by
  let reg := PrefixQuery.resultPort a 7
  have answer : z.regs reg=row.source slot := ok.2.2.2 slot rfl
  have run := Frame.save_run (d.push 0) z fit zf 0 plus (.reg reg) (.const 0) (zf _) (Nat.zero_le M) (zf _)
  change Exec M _ _ [] (Assign.store (join ((d.push 0).write 0 (z.regs reg)) z)) at run
  rwa [write_front,answer] at run

end Threshold.Layout.TapeWriter.Callback
