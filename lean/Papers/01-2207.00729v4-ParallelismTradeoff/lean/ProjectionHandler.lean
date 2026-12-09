import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderProjectionAddress

namespace Threshold.Layout.Adder.Projection
open SharedDNF.UniformDNF.Controller.CounterMachine
open Dimensions (dimensionRegisters low lowView)
open ContributionRows (Argument env)
open ScoreWires (WidthRule)

private def active : List Nat := [0,1,6,7,8,9,10,11]
private def unused (kind : Kind) := (List.finRange (regs kind+5)).filter fun i => !(active.contains i.val)

private theorem normalized (kind : Kind) (d : Data (regs kind+5)) (m B col b inc wanted origin : Nat)
    (ho : d.regs 0=origin) (hr : d.regs 1=m*m) (hs : d.regs 6=wanted+1)
    (hm : d.regs 7=m) (hb : d.regs 8=B) (hc : d.regs 9=col) (hi : d.regs 10=b) (ha : d.regs 11=inc) :
    Assign.cleared (unused kind) d=initial kind d.input m B col b inc wanted origin := by
  refine Data.eq_regs ?_ ?_
  · rfl
  cases kind <;> intro j <;> revert j
  all_goals
    repeat' first | exact fun (j : Fin 0) => j.elim0 | refine Fin.cases (by first | exact ho | exact hr | exact hs | exact hm | exact hb | exact hc | exact hi | exact ha | rfl) ?_

private def port (kind : Kind) (a : Nat) (i : Fin (regs kind+5)) : Fin (dimensionRegisters a) :=
  ⟨i.val,by have h : regs kind+5≤32 := by cases kind <;> decide
            have := i.isLt; unfold dimensionRegisters; omega⟩

private theorem injPort (kind : Kind) (a : Nat) (i j : Fin (regs kind+5)) (eq : port kind a i=port kind a j) : i=j :=
  Fin.ext (congrArg (fun j : Fin (dimensionRegisters a) => j.val) eq)

private def setup (a : Nat) : Assign.Code (dimensionRegisters a) :=
  (Assign.set (low a 0) (.reg (low a 12))).seq ((Assign.set (low a 1) (.reg (low a 14))).seq
    (.assign (.arith .plus) (low a 6) (.reg (low a 5)) (.const 1)))

private def result (a : Nat) : Assign.Code (dimensionRegisters a) :=
  [(Assign.set (low a 7) (.reg (low a 0))),(Assign.set (low a 6) (.reg (low a 4))),
    (Assign.set (low a 8) (.const 0)),(Assign.set (low a 9) (.const 1))].foldr .seq .skip

def core (kind : Kind) (a : Nat) : Block (dimensionRegisters a+5) :=
  let scan := ((Assign.clearSlots (unused kind)).seq (reader kind)).rename (port kind a)
  (setup a).block.seq ((scan.rename Assign.reg).seq (result a).block)

theorem core_run (kind : Kind) (a : Nat) (z : Data (dimensionRegisters a)) (fit : z.Fits K)
    (m B col b inc wanted origin N : Nat)
    (bounds : m+B+col+b+inc≤N) (span : origin+m*m≤N) (slot : wanted+1≤N)
    (cap : N+(formula kind).bound N≤K)
    (wantedAt : z.regs (low a 5)=wanted) (total : z.regs (low a 7)=m) (radix : z.regs (low a 8)=B)
    (column : z.regs (low a 9)=col) (bit : z.regs (low a 10)=b) (bias : z.regs (low a 11)=inc)
    (first : z.regs (low a 12)=origin) (rows : z.regs (low a 14)=m*m) :
    ∃ out, Exec K (core kind a) (Assign.store z) [] (Assign.store out) ∧
      ScoreWires.Result (lowView out) (spec kind m B col b inc origin) wanted := by
  let e := (setup a).eval z
  have one : 1≤K := by omega
  have safe : (setup a).Safe z K := by
    simp +decide [setup,Assign.set,Assign.Code.Safe,Assign.Code.eval,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write,low]
    exact ⟨fit _,fit _,fit _,one,by change z.regs (low a 5)+1≤K; rw [wantedAt]; omega⟩
  obtain ⟨setupRun,ef⟩ := (setup a).run z fit safe
  let p := port kind a
  let d : Data (regs kind+5) := ⟨e.input,e.regs ∘ p⟩
  have df : d.Fits K := fun i => ef (p i)
  have init : Assign.cleared (unused kind) d=initial kind d.input m B col b inc wanted origin := by
    apply normalized <;> cases kind
    all_goals first | exact first | exact rows | exact congrArg (·+1) wantedAt | exact total | exact radix | exact column | exact bit | exact bias
  obtain ⟨out,go,ok⟩ := read_spec kind d.input m B col b inc wanted origin N bounds span slot
  have clean := Assign.clearSlots_run (unused kind) d df
  rw [init] at clean
  let doneState := e.overlay p (Assign.store out)
  have run := (clean.seq (go.mono cap)).rename p (injPort kind a) e ef
  have initialEq : e.overlay p d=e := overlay_eq (injPort kind a) _ _ _ rfl (fun _ => rfl) (fun _ _ => rfl)
  rw [initialEq] at run
  have read (i : Fin (regs kind)) : doneState.regs (p (Assign.reg i))=out.regs i :=
    (overlay_at (injPort kind a) ..).trans (Assign.store_reg ..)
  have arity : doneState.regs (low a 4)=(spec kind m B col b inc origin).arity := by
    have h := (read 4).trans ok.2.2.1; cases kind <;> exact h
  have source (j : Fin (spec kind m B col b inc origin).arity) (h : j.val=wanted) :
      doneState.regs (low a 0)=(spec kind m B col b inc origin).source j := by
    have eq := (read 0).trans (ok.2.2.2 j h); cases kind <;> exact eq
  have fits : doneState.Fits K := run.finish
  have rf : (result a).Safe doneState K := by
    simp +decide [result,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write,low]
    exact ⟨fits _,fits _,one⟩
  refine ⟨_,setupRun.seq ((Assign.store_run run).seq ((result a).run doneState fits rf).1),?_⟩
  exact ⟨rfl,rfl,arity,source⟩

def selector (r : WidthRule) : List (Dimensions.Job Argument) := [(15,(coordinates r).tag)]

def arguments (r : WidthRule) : List (Dimensions.Job Argument) :=
  let c := coordinates r
  [(7,c.total),(8,c.radix),(9,c.column),(10,c.bit),(11,c.bias),(12,c.origin),(14,c.total*c.total)]

def work (r : WidthRule) := max (Dimensions.extra (selector r)) (Dimensions.extra (arguments r))

private def assign (a : Nat) (js : List (Dimensions.Job Argument)) (room : Dimensions.extra js≤a) :=
  Dimensions.assignments a (low a ∘ ContributionRows.inputPort) js room

private def runScan (kind : Kind) (r : WidthRule) (a : Nat) (room : work r≤a) :=
  (assign a (arguments r) (Nat.le_trans (Nat.le_max_right ..) room)).block.seq (core kind a)

private def choose (r : WidthRule) (a : Nat) (room : work r≤a) (fallback : Block (dimensionRegisters a+5))
    (i : Fin 3) :=
  if i=0 then fallback else if i=1 then runScan .flag r a room else runScan .digit r a room

def branch (r : WidthRule) (a : Nat) (room : work r≤a) (fallback : Block (dimensionRegisters a+5)) :=
  (assign a (selector r) (Nat.le_trans (Nat.le_max_left ..) room)).block.seq
    (Assign.dispatch (Assign.reg (low a 15)) (choose r a room fallback) fallback)

private theorem legal (r : WidthRule) : (∀ j ∈ selector r, 3<j.1.val ∧ j.1.val≠13) ∧
    (∀ j ∈ arguments r, 3<j.1.val ∧ j.1.val≠13) := by
  constructor <;> intro j mem
  · simp only [selector,List.mem_singleton] at mem; subst j; simp +decide
  · simp only [arguments,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h <;> subst j <;> simp +decide

/-- Dispatch consumes only the tag. Every branch enters with the original
low registers, including the address, ordinal, and start of the sum. -/
private theorem route (r : WidthRule) (a : Nat) (room : work r≤a) (fallback : Block (dimensionRegisters a+5))
    (z : Data (dimensionRegisters a)) (fit : z.Fits K) (state : lowView z=Regions.prepared n addr wanted base idx)
    (nN : n+1≤N) (addrN : addr≤N) (baseN : base≤N) (cap : Dimensions.totalBound (selector r) N≤K)
    (i : Fin 3) (tagAt : (coordinates r).tag.value (env n addr base)=i.val)
    (post : Data (dimensionRegisters a+5) → Prop)
    (call : ∀ d : Data (dimensionRegisters a), d.Fits K → lowView d=Regions.prepared n addr wanted base 0 →
      ∃ out, Exec K (choose r a room fallback i) (Assign.store d) trace out ∧ post out) :
    ∃ out, Exec K (branch r a room fallback) ((Assign.store z).write (Assign.reg (low a 16)) 0) trace out ∧ post out := by
  obtain ⟨v,decode,view⟩ := ContributionRows.decode_jobs (selector r) a (Nat.le_trans (Nat.le_max_left ..) room)
    (legal r).1 z fit state nN addrN baseN cap
  let ready := Regions.prepared n addr wanted base 0
  have tagRead : (Assign.store v).regs (Assign.reg (low a 15))=i.val :=
    (Assign.store_reg ..).trans ((congrArg (fun d : Data 32 => d.regs 15) view).trans (by
      exact tagAt))
  let d := v.write (low a 15) 0
  have df : d.Fits K := write_fits (fun j => (Assign.store_reg v j) ▸ decode.finish (Assign.reg j)) (Nat.zero_le _)
  have restored : lowView d=ready := by
    have eq : lowView d=(lowView v).write 15 0 := by
      refine Data.eq_regs ?_ ?_
      · rfl
      intro j; simp [lowView,d,Data.write,put,low,Fin.ext_iff]
    rw [eq,view]
    change (ready.write 15 _).write 15 0=ready
    have zero : ready.regs 15=0 := rfl
    simp [Data.write,put_twice,←zero,put_self]
  obtain ⟨out,go,ok⟩ := call d df restored
  refine ⟨out,decode.seq (Assign.dispatch_run _ _ fallback _ i tagRead decode.finish ?_),ok⟩
  exact Assign.store_write .. ▸ go

theorem branch_hit (r : WidthRule) (a : Nat) (room : work r≤a) (fallback : Block (dimensionRegisters a+5))
    (z : Data (dimensionRegisters a)) (fit : z.Fits K) (state : lowView z=Regions.prepared n addr wanted base idx)
    (nN : n+1≤N) (addrN : addr≤N) (baseN : base≤N)
    (sel : Dimensions.totalBound (selector r) N≤K) (args : Dimensions.totalBound (arguments r) N≤K)
    (kind : Kind) (m B col b inc origin : Nat)
    (coords : values (env n addr base) (coordinates r)=⟨tag kind,m,B,col,b,inc,origin⟩)
    (bounds : m+B+col+b+inc≤N) (span : origin+m*m≤N) (slot : wanted+1≤N) (cap : N+(formula kind).bound N≤K) :
    ∃ out, Exec K (branch r a room fallback) ((Assign.store z).write (Assign.reg (low a 16)) 0) [] (Assign.store out) ∧
      ScoreWires.Result (lowView out) (spec kind m B col b inc origin) wanted := by
  let i : Fin 3 := ⟨tag kind,by cases kind <;> decide⟩
  let post := fun q => ∃ out : Data (dimensionRegisters a), q=Assign.store out ∧ ScoreWires.Result (lowView out) (spec kind m B col b inc origin) wanted
  obtain ⟨_,go,out,rfl,ok⟩ := route (trace := []) r a room fallback z fit state nN addrN baseN sel i
    (congrArg Coordinates.tag coords) post (by
      intro d df view
      obtain ⟨v,decode,valuesAt⟩ := ContributionRows.decode_jobs (arguments r) a (Nat.le_trans (Nat.le_max_right ..) room)
        (legal r).2 d df view nN addrN baseN args
      have vf : v.Fits K := fun j => (Assign.store_reg v j) ▸ decode.finish (Assign.reg j)
      have atReg (j : Fin 32) := congrArg (fun u : Data 32 => u.regs j) valuesAt
      have mAt := congrArg Coordinates.total coords
      have mm : ((coordinates r).total*(coordinates r).total).value (env n addr base)=m*m := congrArg (fun x : Nat => x*x) mAt
      obtain ⟨out,scan,ok⟩ := core_run kind a v vf m B col b inc wanted origin N bounds span slot cap
        (atReg 5) ((atReg 7).trans mAt) ((atReg 8).trans (congrArg Coordinates.radix coords))
        ((atReg 9).trans (congrArg Coordinates.column coords)) ((atReg 10).trans (congrArg Coordinates.bit coords))
        ((atReg 11).trans (congrArg Coordinates.bias coords)) ((atReg 12).trans (congrArg Coordinates.origin coords)) ((atReg 14).trans mm)
      have zero : (Assign.store d).regs (Assign.reg (low a 16))=0 :=
        (Assign.store_reg ..).trans (congrArg (fun u : Data 32 => u.regs 16) view)
      rw [←zero,write_current] at decode
      exact ⟨_,by cases kind <;> exact decode.seq scan,out,rfl,ok⟩)
  exact ⟨out,go,ok⟩

theorem branch_fallback (r : WidthRule) (a : Nat) (room : work r≤a) (fallback : Block (dimensionRegisters a+5))
    (z : Data (dimensionRegisters a)) (fit : z.Fits K) (state : lowView z=Regions.prepared n addr wanted base idx)
    (nN : n+1≤N) (addrN : addr≤N) (baseN : base≤N) (cap : Dimensions.totalBound (selector r) N≤K)
    (miss : (coordinates r).tag.value (env n addr base)=0) (post : Data (dimensionRegisters a+5) → Prop)
    (call : ∀ d : Data (dimensionRegisters a), d.Fits K → lowView d=Regions.prepared n addr wanted base 0 →
      ∃ out, Exec K fallback (Assign.store d) trace out ∧ post out) :
    ∃ out, Exec K (branch r a room fallback) ((Assign.store z).write (Assign.reg (low a 16)) 0) trace out ∧ post out :=
  route r a room fallback z fit state nN addrN baseN cap 0 miss post call

#print axioms branch_hit
#print axioms branch_fallback
end Threshold.Layout.Adder.Projection
