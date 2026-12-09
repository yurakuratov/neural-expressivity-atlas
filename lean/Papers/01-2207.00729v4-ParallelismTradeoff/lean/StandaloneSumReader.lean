import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.StandaloneSumDimensions

namespace Threshold.Layout.StandaloneSum
open ScoreWires (WidthRule)
open FloatAccumulator (width)
open Dimensions (Formula fields low lowView)
open Dimensions.Routing (Term lift)
open SharedDNF.UniformDNF.Controller.CounterMachine

private def selector (r : WidthRule) : Term :=
  .ifZero (lift (.var .length)) 0 (.ifZero (.bin .minus (lift (originFormula r)) (.var none)) 1 0)

private def jobs (r : WidthRule) : List (Dimensions.Job (Option Dimensions.Field)) :=
  [(0,lift (.var .length)),(1,lift (.var .logarithm)),(3,lift (.var .power)),(2,0),(16,selector r)]

private def choice (r : WidthRule) (n addr : Nat) : Fin 2 :=
  if n=0 ∨ addr<origin n (width (r.bits n)) then 0 else 1

private theorem selected (r : WidthRule) (n addr : Nat) :
    (selector r).value (Dimensions.Routing.env n addr)=(choice r n addr).val := by
  change (if n=0 then 0 else if (lift (originFormula r)).value _-addr=0 then 1 else 0)=_
  rw [Dimensions.Routing.lift_value,origin_value]
  unfold choice
  split <;> repeat' split
  all_goals first | rfl | omega

private structure Routine where
  scratch : Nat
  code : Block (SavedGateCall.rank scratch+1)

private def branch (r : WidthRule) (terms : Formula) (i : Fin 2) : Routine :=
  if i=0 then ⟨FormulaReader.scratch (leadingDescription r terms),(FormulaReader.machine (leadingDescription r terms)).fromLength⟩
  else ⟨arithmeticScratch r,arithmeticReader r⟩

def scratch (r : WidthRule) (terms : Formula) := Dimensions.extra (jobs r)+
  (FormulaReader.scratch (leadingDescription r terms)+arithmeticScratch r+6)

private theorem room (r : WidthRule) (terms : Formula) (i : Fin 2) :
    (branch r terms i).scratch+6≤scratch r terms := by
  unfold branch scratch; split <;> dsimp only <;> omega

private def unary (r : WidthRule) (terms : Formula) :=
  let a := scratch r terms
  let head := Dimensions.Routing.programWith a (jobs r) (Nat.le_add_right ..)
  let cases := fun i => SavedGateCall.adapter _ a (room r terms i) (branch r terms i).code
  head.seq (Assign.dispatch (Assign.reg (low a 16)) cases .skip)

def reader (r : WidthRule) (terms : Formula) := (unary r terms).fromLength.seq (Assign.clear 0)

private def limit (r : WidthRule) (terms : Formula) (n : Nat) :=
  n+1+(endAddress r terms).bound (n+1)

private def setupBound (r : WidthRule) (terms : Formula) (n : Nat) :=
  limit r terms n+Dimensions.totalBound (jobs r) (limit r terms n)

private theorem setup_poly (r : WidthRule) (terms : Formula) : Polynomial (setupBound r terms) :=
  let base := Polynomial.plus .variable (.constant 1)
  let lim := base.plus ((endAddress r terms).bound_poly base)
  .plus lim (Dimensions.jobs_bound_poly _ lim)

/-- Run the chosen saved-length program after the unary selector. All
arithmetic addresses and source ordinals are retained across selection. -/
private theorem read_at (r : WidthRule) (terms : Formula) (xs : List Unit) (addr slot M : Nat)
    (i : Fin 2) (pick : choice r xs.length addr=i)
    (cap : addr≤(endAddress r terms).value (fields xs.length)) (setup : setupBound r terms xs.length≤M)
    (gate : Row) (raw : ∃ out, Exec M (branch r terms i).code
      (SavedGateCall.seed (branch r terms i).scratch xs.length addr slot []) [] ((Assign.store out).push 0) ∧
      ScoreWires.Result (lowView out) gate slot) :
    ∃ out, Exec M (reader r terms) (SavedGateCall.seed (scratch r terms) xs.length addr slot []) [] ((Assign.store out).push 0) ∧
      out.input=[] ∧ ScoreWires.Result (lowView out) gate slot := by
  let n := xs.length
  let N := limit r terms n
  let a := scratch r terms
  let init := RoutedLookup.request xs addr slot
  have nN : n+1≤N := Nat.le_add_right ..
  have aN : addr≤N := Nat.le_trans cap (Nat.le_trans ((endAddress r terms).value_le Dimensions.fields_bound) (Nat.le_add_left ..))
  have NM : N≤M := Nat.le_trans (Nat.le_add_right ..) setup
  obtain ⟨out,body,answer⟩ := raw
  have slotFit := body.start (⟨6,by unfold SavedGateCall.rank Dimensions.dimensionRegisters; omega⟩ : Fin (SavedGateCall.rank _+1))
  rw [SavedGateCall.seed_regs] at slotFit
  change slot≤M at slotFit
  have fits : init.Fits M := by
    intro j; simp only [init,RoutedLookup.request]
    split <;> first | exact Nat.le_trans aN NM | split <;> first | exact slotFit | exact Nat.zero_le _
  have dests (j) (mem : j ∈ jobs r) : j.1≠13 := by
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq|eq|eq <;> subst j <;> simp only [] <;> decide
  obtain ⟨d,load,ready⟩ := Dimensions.Routing.programWith_run a (jobs r) (Nat.le_add_right ..) dests init fits nN aN
    (Nat.le_trans (Nat.add_le_add_right nN _) setup)
  change choice r n addr=i at pick
  have frame : lowView d=Regions.prepared n addr slot 0 i.val := by
    rw [ready]
    change Dimensions.writeJobs (Dimensions.Routing.env n addr) (jobs r) ⟨[],init.regs⟩=_
    simp only [jobs,Dimensions.writeJobs,List.foldl_cons,List.foldl_nil,Dimensions.Routing.lift_value,
      Shape.value_var,selected,pick]
    rfl
  have df : d.Fits M := fun j => (Assign.store_reg d j) ▸ load.finish (Assign.reg j)
  have view : Dimensions.results (Assign.store out)=lowView out :=
    Data.eq_regs rfl (fun j => Assign.store_reg out (low _ j))
  obtain ⟨z,go,ok⟩ := SavedGateCall.adapter_run (branch r terms i).scratch a (room r terms i) (branch r terms i).code d df
    (n := n) (addr := addr) (wanted := slot) (origin := 0) (idx := i.val) frame
    (result := Assign.store out) body (gate := gate) (view ▸ answer)
  let tag := Assign.reg (low a 16)
  have tagEq : (Assign.store d).regs tag=i.val := by
    change (Assign.store d).regs (Assign.reg (low a 16))=i.val
    rw [Assign.store_reg]
    change (lowView d).regs 16=i.val
    rw [frame]; rfl
  let cases := fun j => SavedGateCall.adapter _ a (room r terms j) (branch r terms j).code
  have call := Assign.dispatch_run tag cases .skip (Assign.store d) i tagEq load.finish go
  have exec := load.seq call
  have go := LocalBanks.replay_query a (unary r terms) xs [] addr slot z exec (Nat.le_trans (Nat.le_succ _) (Nat.le_trans nN NM))
  exact ⟨{z with input:=[]},go,rfl,ok⟩

theorem reads_net (r : WidthRule) (terms : Formula) :
    ∃ P, Polynomial P ∧ ∀ n, terms.value (fields n)≤n →
      TapeWriter.Callback.ReadsNet (reader r terms) (circuit n (terms.value (fields n)) (r.bits n)) n (P n) := by
  obtain ⟨Q,poly,arith⟩ := arithmetic_reads r
  let cap := endAddress r terms
  let d := leadingDescription r terms
  let M := fun n => setupBound r terms n+(FormulaReader.budget d cap n+Q n)
  refine ⟨M,(setup_poly r terms).plus ((FormulaReader.budget_poly d cap).plus poly),?_⟩
  intro n hk
  obtain ⟨xs,rfl⟩ : ∃ xs : List Unit, xs.length=n := ⟨List.replicate n (),List.length_replicate⟩
  intro u slot valid
  let n := xs.length
  let k := terms.value (fields n)
  let p := width (r.bits n)
  let addr := k*p+1+u.val
  let gate := netRow (circuit n k (r.bits n)) u
  have ha : addr≤cap.value (fields n) := by
    rw [end_value r terms n hk]
    exact Nat.add_le_add_left (Nat.le_of_lt u.isLt) _
  have headRoom : setupBound r terms n≤M n := Nat.le_add_right ..
  rcases classify n k (r.bits n) hk u with ⟨small,fieldsEq⟩ | ⟨pos,g,loc,fieldsEq⟩
  · have pick : choice r n addr=0 := ite_eq_left small
    have rowEq : gate=leadingRow (r.bits n) n (k*p) addr := fieldsEq
    have arity : (leadingRow (r.bits n) n (k*p) addr).arity≤1 := by
      unfold leadingRow; dsimp only; split
      · exact Nat.zero_le _
      · split
        · exact Nat.zero_le _
        · split <;> first | exact Nat.zero_le _ | exact Nat.le_refl _
    have one : 1≤cap.value (fields n) := by rw [end_value r terms n hk]; omega
    change slot≤gate.arity at valid
    have hw := Nat.le_trans (rowEq ▸ valid) (Nat.le_trans arity one)
    have described : FormulaReader.Describes d n addr slot gate := by rw [rowEq]; exact leading_describes ..
    obtain ⟨out,go,_,ok⟩ := FormulaReader.run_from_length d cap n addr slot ha hw described []
    apply read_at r terms xs addr slot (M n) 0 pick ha headRoom gate
    have dispatch : branch r terms 0=⟨_,(FormulaReader.machine d).fromLength⟩ := ite_eq_left rfl
    rw [dispatch]
    exact ⟨out,go.mono (by dsimp only [M]; omega),ok⟩
  · have eq : addr=origin n p+g.val := loc
    have pick : choice r n addr=1 := ite_eq_right (by dsimp only [p] at eq; omega)
    obtain ⟨out,go,_,ok⟩ := arith n g slot (fieldsEq ▸ valid)
    apply read_at r terms xs addr slot (M n) 1 pick ha headRoom gate
    have dispatch : branch r terms 1=⟨arithmeticScratch r,arithmeticReader r⟩ := ite_eq_right (by decide)
    rw [dispatch,eq]
    refine ⟨out,go.mono (by dsimp only [M]; omega),?_⟩
    dsimp only [gate]; rw [fieldsEq]; exact ok

#print axioms reads_net
end Threshold.Layout.StandaloneSum
