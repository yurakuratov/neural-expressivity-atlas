import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionAddress

/-! Run the arithmetic address decoder and the signed-contribution reader
on the register file supplied by the transformer's region dispatcher. -/
namespace Threshold.Layout.ContributionRows
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAccumulator (width contributionBit)
open FloatAccumulator.Contribution (budget)
open ScoreWires (WidthRule)
open Dimensions (dimensionRegisters low lowView)

open Assign (clearSlots cleared clearSlots_run)

-- The core reader expects five live arguments in a 41-register frame.
private def unused : List (Fin 41) :=
  (List.finRange 41).filter (fun i => !(i==0 || i==1 || i==6 || i==7 || i==8))

private theorem normalized (d : Data 41) (s col wanted origin : Nat)
    (ho : d.regs 0=origin) (hr : d.regs 1=2^width s) (hw : d.regs 6=wanted+1)
    (hs : d.regs 7=s) (hc : d.regs 8=col) :
    cleared unused d=initial d.input s col wanted origin := by
  refine Data.eq_regs rfl ?_
  intro j
  revert j
  iterate 41
    refine Fin.cases (by first | exact ho | exact hr | exact hw | exact hs | exact hc | rfl) ?_
  exact fun j => j.elim0

private def readerPort (a : Nat) (room : 1 ≤ a) (i : Fin 41) : Fin (dimensionRegisters a) :=
  ⟨i.val,by have := i.isLt; unfold dimensionRegisters; omega⟩

private theorem prefix_inj (a : Nat) (room : 1 ≤ a) (i j : Fin 41) (h : readerPort a room i=readerPort a room j) : i=j :=
  Fin.ext (congrArg (fun v : Fin (dimensionRegisters a) => v.val) h)

private def moveArgs (a : Nat) : Assign.Code (dimensionRegisters a) :=
  (Assign.set (low a 0) (.reg (low a 9))).seq
  ((Assign.set (low a 1) (.reg (low a 10))).seq
    (.assign (.arith .plus) (low a 6) (.reg (low a 5)) (.const 1)))

private def core (negate : Bool) (a : Nat) (room : 1 ≤ a) :=
  (moveArgs a).block.seq ((((clearSlots unused).seq (reader negate)).rename (readerPort a room)).rename Assign.reg)

private theorem core_run (negate : Bool) (a : Nat) (room : 1 ≤ a) (d : Data (dimensionRegisters a))
    (s col wanted origin : Nat) (fit : d.Fits M)
    (want : wanted+1 ≤ M) (addr : origin+2^width s ≤ M) (colM : col ≤ M) (sM : s ≤ M)
    (scanRoom : ∀ r<2^width s, budget negate r s col ≤ M)
    (slot : d.regs (low a 5)=wanted) (prec : d.regs (low a 7)=s)
    (column : d.regs (low a 8)=col) (first : d.regs (low a 9)=origin)
    (rows : d.regs (low a 10)=2^width s) :
    ∃ z, Exec M (core negate a room) (Assign.store d) [] (Assign.store z) ∧
      ScoreWires.Result (lowView z) (spec negate s col origin) wanted := by
  let e := (moveArgs a).eval d
  have cap := fit (low a 5)
  have safe : (moveArgs a).Safe d M := by
    simp +decide [moveArgs,Assign.set,Assign.Code.Safe,Assign.Code.eval,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write,low]
    exact ⟨fit _,fit _,⟨cap,by omega,by rwa [←slot] at want⟩⟩
  obtain ⟨move,ef⟩ := (moveArgs a).run d fit safe
  let port := readerPort a room
  let small : Data 41 := ⟨e.input,e.regs ∘ port⟩
  have smallFit : small.Fits M := fun j => ef (port j)
  have init : cleared unused small=initial small.input s col wanted origin := by
    apply normalized
    · exact first
    · exact rows
    · exact congrArg (·+1) slot
    · exact prec
    · exact column
  obtain ⟨out,scan,ok⟩ := read_spec negate small.input s col wanted origin want addr colM sM scanRoom
  have clean := clearSlots_run unused small smallFit
  rw [init] at clean
  have inject := prefix_inj a room
  have exec := (clean.seq scan).rename port inject e ef
  have start : e.overlay port small=e := overlay_eq inject _ _ _ rfl (fun _ => rfl) (fun _ _ => rfl)
  rw [start] at exec
  refine ⟨_,move.seq (Assign.store_run exec),?_⟩
  have read (j : Fin 36) : (e.overlay port (Assign.store out)).regs (port (Assign.reg j))=out.regs j :=
    (overlay_at inject ..).trans (Assign.store_reg ..)
  exact ⟨(read 8).trans ok.1,(read 9).trans ok.2.1,(read 6).trans ok.2.2.1,
    fun j h => (read 7).trans (ok.2.2.2 j h)⟩

def jobs (r : WidthRule) : List (Dimensions.Job Argument) :=
  let c := coordinates r
  [(7,c.precision),(8,c.column),(9,c.first),(10,c.rows),(11,c.tag)]

def work (r : WidthRule) := Dimensions.extra (jobs r)+1

def inputPort : Argument → Fin 32
  | .field .length => 0
  | .field .logarithm => 1
  | .field .power => 3
  | .bank => 2
  | .address => 13

private def scratchSlots (a : Nat) : List (Fin (dimensionRegisters a)) :=
  ([7,8,9,10,11] : List (Fin 32)).map (low a)

private def alternatives (a : Nat) (room : 1 ≤ a) (fallback : Block (dimensionRegisters a+5))
    (i : Fin 3) : Block (dimensionRegisters a+5) :=
  if i=0 then ((clearSlots (scratchSlots a)).rename Assign.reg).seq fallback
  else core (decide (i.val=2)) a room

def branch (r : WidthRule) (a : Nat) (room : work r ≤ a) (fallback : Block (dimensionRegisters a+5)) :=
  let decode := Dimensions.assignments a (low a ∘ inputPort) (jobs r) (Nat.le_trans (Nat.le_succ _) room)
  let enough : 1 ≤ a := Nat.le_trans (Nat.le_add_left ..) room
  decode.block.seq (Assign.dispatch (Assign.reg (low a 11)) (alternatives a enough fallback) fallback)

private def ready (n addr wanted base : Nat) := Regions.prepared n addr wanted base 0

private theorem inputs (arg : Argument) :
    (ready n addr wanted base).regs (inputPort arg)=env n addr base arg := by
  cases arg with
  | field f => cases f <;> rfl
  | bank | address => rfl

theorem decode_jobs (js : List (Dimensions.Job Argument)) (a : Nat) (room : Dimensions.extra js ≤ a)
    (legal : ∀ j ∈ js, 3<j.1.val ∧ j.1.val≠13)
    (z : Data (dimensionRegisters a)) (fit : z.Fits M) (state : lowView z=Regions.prepared n addr wanted base idx)
    (nN : n+1 ≤ N) (addrN : addr ≤ N) (baseN : base ≤ N) (cap : Dimensions.totalBound js N ≤ M) :
    let dec := Dimensions.assignments a (low a ∘ inputPort) js room
    ∃ v, Exec M dec.block ((Assign.store z).write (Assign.reg (low a 16)) 0) [] (Assign.store v) ∧
      lowView v=Dimensions.writeJobs (env n addr base) js (Regions.prepared n addr wanted base 0) := by
  let clean := z.write (low a 16) 0
  have view : lowView clean=Regions.prepared n addr wanted base 0 := by
    have eq : lowView clean=(lowView z).write 16 0 := by
      refine Data.eq_regs rfl ?_
      intro i
      change put _ (low a 16) 0 (low a i)=put _ 16 0 i
      simp [put,low,lowView,Fin.ext_iff]
    rw [eq,state]
    simp [Regions.prepared,Data.write,put_twice]
  have read (arg) : clean.regs ((low a ∘ inputPort) arg)=env n addr base arg :=
    (congrArg (fun v : Data 32 => v.regs (inputPort arg)) view).trans (inputs arg)
  have sep : ∀ j ∈ js, ∀ i, (low a ∘ inputPort) i ≠ low a j.1 := by
    intro j mem i eq
    have h : (inputPort i).val=j.1.val := congrArg (fun v : Fin (dimensionRegisters a) => v.val) eq
    have indices : (inputPort i).val ≤ 3 ∨ (inputPort i).val=13 := by
      cases i with
      | field f => cases f <;> decide
      | bank | address => decide
    have := legal j mem
    omega
  have bound (arg) : env n addr base arg ≤ N := by
    cases arg with
    | field f => exact Nat.le_trans (Dimensions.fields_bound _) nN
    | address => exact addrN
    | bank => exact baseN
  obtain ⟨v,go,out⟩ := Dimensions.assignments_run _ _ room clean
    (write_fits fit (Nat.zero_le _)) read (fun i => by change (inputPort i).val<39; have := (inputPort i).isLt; omega)
    bound sep cap
  exact ⟨v,Assign.store_write .. ▸ go,view ▸ out⟩

private theorem decode_run (r : WidthRule) (a : Nat) (room : work r ≤ a)
    (z : Data (dimensionRegisters a)) (fit : z.Fits M) (state : lowView z=Regions.prepared n addr wanted base idx)
    (nN : n+1 ≤ N) (addrN : addr ≤ N) (baseN : base ≤ N) (cap : Dimensions.totalBound (jobs r) N ≤ M) :
    let dec := Dimensions.assignments a (low a ∘ inputPort) (jobs r) (Nat.le_trans (Nat.le_succ _) room)
    ∃ v, Exec M dec.block ((Assign.store z).write (Assign.reg (low a 16)) 0) [] (Assign.store v) ∧
      lowView v=Dimensions.writeJobs (env n addr base) (jobs r) (ready n addr wanted base) := by
  apply decode_jobs (jobs r) a (Nat.le_trans (Nat.le_succ _) room) _ z fit state nN addrN baseN cap
  intro j mem
  simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e <;> subst j <;> simp +decide

theorem branch_run (r : WidthRule) (a : Nat) (room : work r ≤ a) (fallback : Block (dimensionRegisters a+5))
    (n addr wanted base idx : Nat) (negate : Bool) (col origin : Nat)
    (z : Data (dimensionRegisters a)) (fit : z.Fits M)
    (state : lowView z=Regions.prepared n addr wanted base idx)
    (nN : n+1 ≤ N) (addrN : addr ≤ N) (baseN : base ≤ N) (cap : Dimensions.totalBound (jobs r) N ≤ M)
    (want : wanted+1 ≤ M) (org : origin+2^width (r.bits n) ≤ M) (colM : col ≤ M) (sM : r.bits n ≤ M)
    (scanRoom : ∀ t<2^width (r.bits n), budget negate t (r.bits n) col ≤ M)
    (coords : let v := env n addr base; let c := coordinates r
      c.tag.value v=branchTag negate ∧ c.precision.value v=r.bits n ∧ c.rows.value v=2^width (r.bits n) ∧
      c.column.value v=col ∧ c.first.value v=origin) :
    ∃ out, Exec M (branch r a room fallback) ((Assign.store z).write (Assign.reg (low a 16)) 0) [] (Assign.store out) ∧
      ScoreWires.Result (lowView out) (spec negate (r.bits n) col origin) wanted := by
  obtain ⟨v,decode,view⟩ := decode_run r a room z fit state nN addrN baseN cap
  let clean := v.write (low a 11) 0
  let tag : Fin 3 := ⟨branchTag negate,by cases negate <;> decide⟩
  have reads (i : Fin 32) := congrArg (fun d : Data 32 => d.regs i) view
  have found : (Assign.store v).regs (Assign.reg (low a 11))=tag.val :=
    (Assign.store_reg ..).trans ((reads 11).trans coords.1)
  have vf : v.Fits M := fun i => (Assign.store_reg v i) ▸ decode.finish (Assign.reg i)
  obtain ⟨out,go,ok⟩ := core_run negate a (Nat.le_trans (Nat.le_add_left ..) room) clean (r.bits n) col wanted origin
    (write_fits vf (Nat.zero_le _)) want org colM sM scanRoom
    (by exact reads 5) ((reads 7).trans coords.2.1) ((reads 8).trans coords.2.2.2.1)
    ((reads 9).trans coords.2.2.2.2) ((reads 10).trans coords.2.2.1)
  refine ⟨out,decode.seq (Assign.dispatch_run _ _ fallback _ tag found decode.finish ?_),ok⟩
  rw [←Assign.store_write]
  cases negate <;> exact go


/-- Other internal gates pass through to the caller with the dispatcher's
entire low register file restored, including the bank origin and wire slot. -/
theorem fallback_run (r : WidthRule) (a : Nat) (room : work r ≤ a) (fallback : Block (dimensionRegisters a+5))
    (z : Data (dimensionRegisters a)) (fit : z.Fits M) (state : lowView z=Regions.prepared n addr wanted base idx)
    (nN : n+1 ≤ N) (addrN : addr ≤ N) (baseN : base ≤ N) (cap : Dimensions.totalBound (jobs r) N ≤ M)
    (miss : ¬ ∃ (negate : Bool) (copy tok : Fin n) (col : Fin (FloatAccumulator.magnitudeWidth n (r.bits n)+1)),
      addr=gateAddr (branchBase negate n (r.bits n) base) n (width (r.bits n)) (FloatAccumulator.magnitudeWidth n (r.bits n)+1) copy tok col)
    (post : Data (dimensionRegisters a+5) → Prop)
    (call : ∀ d : Data (dimensionRegisters a), d.Fits M → lowView d=Regions.prepared n addr wanted base 0 →
      ∃ out, Exec M fallback (Assign.store d) trace out ∧ post out) :
    ∃ out, Exec M (branch r a room fallback) ((Assign.store z).write (Assign.reg (low a 16)) 0) trace out ∧ post out := by
  obtain ⟨v,decode,view⟩ := decode_run r a room z fit state nN addrN baseN cap
  have vf : v.Fits M := fun i => (Assign.store_reg v i) ▸ decode.finish (Assign.reg i)
  have tag : v.regs (low a 11)=0 :=
    (congrArg (fun d : Data 32 => d.regs 11) view).trans ((fallback_iff r n addr base).2 miss)
  let d := cleared (scratchSlots a) v
  have clean := clearSlots_run (scratchSlots a) v vf
  have restored : lowView d=ready n addr wanted base := by
    refine Data.eq_regs (show v.input=(ready n addr wanted base).input from congrArg (fun d : Data 32 => d.input) view) ?_
    intro j
    have member : low a j ∈ scratchSlots a ↔ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by
      simp [scratchSlots,low,Fin.ext_iff]
    change (if low a j ∈ scratchSlots a then 0 else v.regs (low a j))=_
    by_cases hit : low a j ∈ scratchSlots a
    · rw [ite_eq_left hit]
      rcases member.mp hit with h|h|h|h|h <;> subst j <;> rfl
    · rw [ite_eq_right hit]
      have off := mt member.mpr hit
      simp only [not_or] at off
      have h := congrArg (fun d : Data 32 => d.regs j) view
      simpa only [jobs,Dimensions.writeJobs,List.foldl,LookupWires.reg_write,
        ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2.1,ite_eq_right off.2.2.2.1,ite_eq_right off.2.2.2.2] using! h
  obtain ⟨out,go,ok⟩ := call d clean.finish restored
  have select : (Assign.store v).regs (Assign.reg (low a 11))=(0 : Fin 3).val := (Assign.store_reg ..).trans tag
  have reset : (Assign.store v).write (Assign.reg (low a 11)) 0=Assign.store v :=
    (congrArg ((Assign.store v).write (Assign.reg (low a 11))) select.symm).trans (write_current ..)
  refine ⟨out,decode.seq (Assign.dispatch_run _ _ fallback _ (0 : Fin 3) select decode.finish ?_),ok⟩
  rw [reset]
  exact (Assign.store_run clean).seq go

#print axioms fallback_run
end Threshold.Layout.ContributionRows
