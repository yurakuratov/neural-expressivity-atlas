import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.GlobalGateRouting
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterUnaryInput

/-! A logspace lookup reader with an arithmetic description of its bank and
input wiring. A raw external port is translated into its absolute source.
The five auxiliary quantities are computed once from sequence length. -/
namespace Threshold.Layout.RoutedLookup
open SharedDNF (Word)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine
open Dimensions (Field Formula Job low lowView dimensionRegisters)
open Dimensions.Routing (Term lift env)
open LookupWires (Bank Arguments)

/-- The wiring formula can read the raw port and the five saved layout
quantities. This type excludes dependency on the bank's temporary registers. -/
inductive PortField where | raw | saved (j : Fin 5)

def portField : PortField → Fin 32
  | .raw => 4
  | .saved j => ⟨24+j.val,by have := j.isLt; omega⟩

structure Layout where
  copies : Formula
  bits : Formula
  outputs : Formula
  origin : Formula
  aux : Fin 5 → Formula
  wire : Shape PortField

private def jobs (b : Layout) : List (Job (Option Field)) :=
  [(6,lift b.bits),(7,lift b.outputs),(8,lift b.origin),(9,lift b.copies),
   (10,.bin .minus (.var none) (lift b.origin)),(24,lift (b.aux 0)),(25,lift (b.aux 1)),
   (26,lift (b.aux 2)),(27,lift (b.aux 3)),(28,lift (b.aux 4)),(29,lift (b.copies*b.bits))]

private def translated (b : Layout) : Shape (Fin 32) :=
  .ifZero (.var 1) (.var 4) (.ifZero (.bin .minus (.var 29) (.var 4)) 0 (b.wire.map portField))

def scratch (b : Layout) := max (Dimensions.extra (jobs b)) (translated b).extra
def request (xs : List Unit) (address wanted : Nat) : Data 32 :=
  ⟨xs,fun j => if j=13 then address else if j=5 then wanted else 0⟩

private def bankPort (a : Nat) (i : Fin 24) := low a (i.castAdd 8)

private def code (b : Layout) : Assign.Code (dimensionRegisters (scratch b)) :=
  let room := Nat.le_max_right (Dimensions.extra (jobs b)) (translated b).extra
  (translated b).code (low _) 39 (by unfold dimensionRegisters scratch; omega)

private def collect (a : Nat) : Assign.Code (dimensionRegisters a) :=
  let result : Fin (dimensionRegisters a) := ⟨39,by unfold dimensionRegisters; omega⟩
  [Assign.set (low a 7) (.reg result),Assign.set (low a 9) (.reg (low a 6)),
   Assign.set (low a 6) (.reg (low a 3)),Assign.set (low a 8) (.reg (low a 5))].foldr .seq .skip

/-- The address register doubles as part of the bank's private workspace.
The initializer consumes it before the bank starts. -/
def machine (b : Layout) (δ : LocalLookup.Program Q) (entry : Fin Q) :=
  let a := scratch b
  let loader := Dimensions.Routing.programWith a (jobs b) (Nat.le_max_left ..)
  let bank := ((Assign.clear (bankPort a 13)).seq ((LookupWires.bankReader δ entry).rename (bankPort a))).rename Assign.reg
  loader.seq (bank.seq ((code b).block.seq (collect a).block))

private theorem request_fits (xs : List Unit) (ha : address ≤ M) (hw : wanted ≤ M) :
    (request xs address wanted).Fits M := by
  intro i; simp only [request]; split <;> first | exact ha | split <;> first | exact hw | exact Nat.zero_le _

private theorem collect_run (a : Nat) (d : Data (dimensionRegisters a)) (fit : d.Fits M) :
    ∃ out, Exec M (collect a).block (Assign.store d) [] (Assign.store out) ∧
      (lowView out).regs 7=d.regs ⟨39,by unfold dimensionRegisters; omega⟩ ∧
      (lowView out).regs 9=(lowView d).regs 6 ∧ (lowView out).regs 6=(lowView d).regs 3 ∧
      (lowView out).regs 8=(lowView d).regs 5 := by
  have ne (i j : Fin 32) (e : i≠j) : low a i≠low a j := fun h => e (Fin.ext (congrArg (fun u : Fin (dimensionRegisters a) => u.val) h))
  have go := (collect a).run d fit (by
    simp +decide [collect,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operand.val,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,LookupWires.reg_write,ne _ _ (by decide : (6:Fin 32)≠7),
      ne _ _ (by decide : (3:Fin 32)≠9),ne _ _ (by decide : (3:Fin 32)≠7),
      ne _ _ (by decide : (5:Fin 32)≠6),ne _ _ (by decide : (5:Fin 32)≠9),ne _ _ (by decide : (5:Fin 32)≠7)]
    exact ⟨fit _,fit _,fit _,fit _⟩)
  refine ⟨_,go.1,?_⟩
  change _ ∧ _ ∧ _ ∧ _
  simp +decide [collect,List.foldr,Assign.Code.eval,Assign.set,Assign.Operand.val,Assign.Operation.value,
    SharedDNF.UniformDNF.Controller.Op.apply,lowView,LookupWires.reg_write,low,Fin.ext_iff]

def portValue (b : Layout) (n x : Nat) : PortField → Nat
  | .raw => x
  | .saved j => (b.aux j).value (Dimensions.fields n)

private def values (n : Nat) (f : Formula) := f.value (Dimensions.fields n)

private def staged (b : Layout) (n address wanted : Nat) :=
  Dimensions.writeJobs (env n address) (jobs b) ⟨[],(request [] address wanted).regs⟩

private theorem load (b : Layout) (xs : List Unit) (address wanted : Nat)
    (hd : (request xs address wanted).Fits B) (hn : xs.length+1 ≤ N) (ha : address ≤ N)
    (cap : xs.length+1+Dimensions.totalBound (jobs b) N ≤ B) :
    ∃ d, Exec B (Dimensions.Routing.programWith (scratch b) (jobs b) (Nat.le_max_left ..))
        (Assign.store (Dimensions.seed (scratch b) (request xs address wanted))) [] (Assign.store d) ∧
      lowView d=staged b xs.length address wanted := by
  exact Dimensions.Routing.programWith_run _ _ _ (by
    intro j mem; simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> simp only [] <;> decide) _ hd hn ha cap

private theorem staged_aux (b : Layout) (j : Fin 5) :
    (staged b n address wanted).regs (portField (.saved j)) = (b.aux j).value (Dimensions.fields n) := by
  simp only [staged,jobs,Dimensions.writeJobs,List.foldl_cons,List.foldl_nil,Dimensions.Routing.lift_value]
  revert j
  iterate 5
    refine Fin.cases (by rfl) ?_
  exact fun i => i.elim0

private theorem staged_limit (b : Layout) :
    (staged b n address wanted).regs 29 = values n b.copies*values n b.bits := by
  simp only [staged,jobs,Dimensions.writeJobs,List.foldl_cons,List.foldl_nil,Dimensions.Routing.lift_value,Shape.value_mul]
  rfl

private def arguments (b : Layout) (n address wanted : Nat) : Arguments :=
  ⟨values n b.copies,values n b.bits,values n b.outputs,values n b.origin,address-values n b.origin,wanted⟩

private theorem staged_bank (b : Layout) (i : Fin 24) :
    ((staged b n address wanted).write 13 0).regs (i.castAdd 8) =
      (LookupWires.queryInput (arguments b n address wanted) []).regs i := by
  simp only [staged,jobs,Dimensions.writeJobs,List.foldl_cons,List.foldl_nil,Dimensions.Routing.lift_value]
  have delta : (Shape.bin .minus (.var none) (lift b.origin)).value (env n address)=address-values n b.origin := by
    change address-(lift b.origin).value (env n address)=_; rw [Dimensions.Routing.lift_value]; rfl
  rw [delta]
  revert i
  iterate 24
    refine Fin.cases (by rfl) ?_
  exact fun i => i.elim0

private theorem bank_stage (b : Layout) (d : Data (dimensionRegisters a)) (fit : d.Fits B)
    (ready : lowView d=staged b n address wanted)
    (run : Exec B sub (LookupWires.queryInput (arguments b n address wanted) []) [] result) :
    ∃ post, Exec B (((Assign.clear (bankPort a 13)).seq (sub.rename (bankPort a))).rename Assign.reg)
      (Assign.store d) [] (Assign.store post) ∧
      (∀ j, post.regs (bankPort a j)=result.regs j) ∧
      (∀ j : Fin 32, 24 ≤ j.val → post.regs (low a j)=(staged b n address wanted).regs j) := by
  let f := bankPort a
  let clean := d.write (f 13) 0
  let arg := LookupWires.queryInput (arguments b n address wanted) []
  have inj (i j : Fin 24) (e : f i=f j) : i=j := Fin.ext (congrArg (fun x : Fin (dimensionRegisters a) => x.val) e)
  have installed : clean.overlay f arg=clean := by
    apply overlay_eq inj _ _ _
    · exact (congrArg Data.input ready).symm
    · intro i
      have view := congrArg (fun v : Data 32 => v.regs (i.castAdd 8)) ready
      have eq := staged_bank (b := b) (n := n) (address := address) (wanted := wanted) i
      by_cases e : i=13
      · subst i; simpa [clean,LookupWires.reg_write] using eq.symm
      · have ne : f i ≠ f 13 := fun h => e (inj _ _ h)
        have lowNe : i.castAdd 8 ≠ (13 : Fin 32) := fun h => e (Fin.ext (congrArg (fun j : Fin 32 => j.val) h))
        simpa [clean,LookupWires.reg_write,ne,lowNe,←view] using! eq.symm
    · intro _ _; rfl
  have prior := Assign.clear_run d (f 13) fit
  have go := run.rename f inj clean prior.finish
  rw [installed] at go
  refine ⟨_,Assign.store_run (.seq prior go),(fun j => overlay_at inj _ _ j),?_⟩
  intro j large
  have off (i) : f i≠low a j := by
    intro eq; have val := congrArg Fin.val eq
    change i.val=j.val at val; have := i.isLt; omega
  rw [overlay_off _ _ off]
  simp only [clean,LookupWires.reg_write,ite_eq_right (Ne.symm (off 13))]
  exact congrArg (fun t : Data 32 => t.regs j) ready

def wire (b : Layout) (n : Nat) (x : Fin (r*k)) := b.wire.value (portValue b n x.val)

private theorem resolved (b : Layout) (d : Data (dimensionRegisters a)) (result : Data 24)
    (bank : ∀ j, d.regs (bankPort a j)=result.regs j)
    (aux : ∀ j, (lowView d).regs (portField (.saved j))=(b.aux j).value (Dimensions.fields n))
    (limit : (lowView d).regs 29=r*k) :
    (translated b).value (lowView d).regs = LookupWires.resolve result (wire (r := r) (k := k) b n) := by
  have raw : (lowView d).regs 4=result.regs LookupWires.sourceReg := bank 4
  have flag : (lowView d).regs 1=result.regs LookupWires.externalReg := bank 1
  have named : (lowView d).regs ∘ portField = portValue b n (result.regs LookupWires.sourceReg) := by
    funext u; cases u with
    | raw => exact raw
    | saved j => exact aux j
  change (if (lowView d).regs 1=0 then (lowView d).regs 4 else
    if (lowView d).regs 29-(lowView d).regs 4=0 then 0 else (b.wire.map portField).value (lowView d).regs)=_
  rw [raw,flag,limit,Shape.value_map,named]
  unfold LookupWires.resolve
  split
  · rfl
  · by_cases h : result.regs LookupWires.sourceReg<r*k <;> simp [h,show (r*k-result.regs LookupWires.sourceReg=0) ↔ ¬ result.regs LookupWires.sourceReg<r*k by omega,wire]

private theorem finish_run (b : Layout) (post : Data (dimensionRegisters (scratch b))) (fit : post.Fits B)
    (result : Data 24) (bank : ∀ j, post.regs (bankPort (scratch b) j)=result.regs j)
    (aux : ∀ j, (lowView post).regs (portField (.saved j))=(b.aux j).value (Dimensions.fields n))
    (limit : (lowView post).regs 29=r*k)
    (ans : LookupWires.Answers result (wire (r := r) (k := k) b n) gate wanted) :
    let M := B+(translated b).bound B
    ∃ z, Exec M ((code b).block.seq (collect (scratch b)).block) (Assign.store post) [] (Assign.store z) ∧
      ScoreWires.Result (lowView z) gate wanted := by
  let a := scratch b
  let M := B+(translated b).bound B
  have early (i : Fin 32) : (low a i).val<39 := by change i.val<39; have := i.isLt; omega
  have enough := Nat.le_max_right (Dimensions.extra (jobs b)) (translated b).extra
  obtain ⟨safe,found,keep⟩ := (translated b).code_spec (low a) 39 (by unfold dimensionRegisters; dsimp [a,scratch]; omega)
    early post (v := (lowView post).regs) (fun _ => rfl) (fun i => fit (low a i)) (M := M) (Nat.le_add_left ..)
  obtain ⟨run,done⟩ := (code b).run post (fun i => Nat.le_trans (fit i) (Nat.le_add_right ..)) safe
  obtain ⟨z,go,src,cut,count,dir⟩ := collect_run a _ done
  have saved (i : Fin 24) : (lowView ((code b).eval post)).regs (i.castAdd 8)=result.regs i :=
    (keep _ (early (i.castAdd 8))).trans (bank i)
  refine ⟨z,.seq run go,dir.trans ((saved 5).trans ans.1),cut.trans ((saved 6).trans ans.2.1),
    count.trans ((saved 3).trans ans.2.2.1),?_⟩
  intro j hj
  exact src.trans (found.trans ((resolved b post result bank aux limit).trans (ans.2.2.2 j hj)))

private def resources (b : Layout) (rows : Formula) (L Q : Nat) : Formula :=
  let u := b.bits
  let r := b.copies
  let p := b.outputs
  let cost := b.origin+r*u+r*rows+r*p+r+u+p+(1+u+rows)+2
  cost + (2*rows).pow (2*L) + .lit ((Q+2)*3) + .var .length + 1

def bankBound (b : Layout) (rows : Formula) (L Q n : Nat) :=
  let N := (resources b rows L Q).bound (n+1)
  N+Dimensions.totalBound (jobs b) N

def budget (b : Layout) (rows : Formula) (L Q n : Nat) :=
  let B := bankBound b rows L Q n
  B+(translated b).bound B

theorem budget_poly (b : Layout) (rows : Formula) (L Q : Nat) : Polynomial (budget b rows L Q) :=
  let P := (resources b rows L Q).bound_poly (.plus .variable (.constant 1))
  let B := Polynomial.plus P (Dimensions.jobs_bound_poly (jobs b) P)
  .plus B ((translated b).bound_poly B)

theorem reader_run (b : Layout) (rows : Formula) (L : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (xs : List Unit) (f : Word k → Word p) (g : Fin (Bank r f).size) (wanted : Nat)
    (copies : b.copies.value (Dimensions.fields xs.length)=r) (bits : b.bits.value (Dimensions.fields xs.length)=k)
    (outputs : b.outputs.value (Dimensions.fields xs.length)=p) (rowCount : rows.value (Dimensions.fields xs.length)=2^k)
    (ord : wanted ≤ lookupArity k) (computes : ∀ w, Answers δ (L*(k+1)) entry w (List.ofFn (f w))) :
    let n := xs.length
    let origin := b.origin.value (Dimensions.fields n)
    let v := request xs (origin+g.val) wanted
    ∃ z, Exec (budget b rows L Q n) (machine b δ entry) (Assign.store (Dimensions.seed (scratch b) v)) [] (Assign.store z) ∧
      z.input=[] ∧ ScoreWires.Result (lowView z) (row (Bank r f) origin (wire b n) g) wanted := by
  let n := xs.length
  let origin := b.origin.value (Dimensions.fields n)
  let address := origin+g.val
  let N := (resources b rows L Q).bound (n+1)
  let B := bankBound b rows L Q n
  have total := (resources b rows L Q).value_le (Dimensions.fields_bound (n := n))
  change b.copies.value (Dimensions.fields n)=r at copies
  change b.bits.value (Dimensions.fields n)=k at bits
  change b.outputs.value (Dimensions.fields n)=p at outputs
  change rows.value (Dimensions.fields n)=2^k at rowCount
  simp only [resources,Shape.value_add,Shape.value_mul,Shape.value_pow,Shape.value_lit,Shape.value_var,Dimensions.fields,
    copies,bits,outputs,rowCount] at total
  change origin+r*k+r*2^k+r*p+r+k+p+(1+k+2^k)+2 + (2*2^k)^(2*L) + (Q+2)*3+n+1 ≤ N at total
  have nb : N ≤ B := Nat.le_add_right ..
  have cap : xs.length+1 ≤ N := by change n+1 ≤ N; omega
  have hg : g.val < (0+r*k)+(r*2^k+r*p) := g.isLt
  have haddr : address ≤ N := by dsimp [address]; omega
  have slot : wanted ≤ 1+k+2^k := by unfold lookupArity at ord; omega
  have frame := request_fits xs (Nat.le_trans haddr nb) (show wanted ≤ B by omega)
  obtain ⟨d,init,ready⟩ := load b xs address wanted frame cap haddr (Nat.add_le_add_right cap _)
  have eq : arguments b n address wanted=⟨r,k,p,origin,g.val,wanted⟩ := by
    simp only [arguments,values,copies,bits,outputs]; dsimp [address,origin]; rw [Nat.add_sub_cancel_left]
  have stack : 3^(L*(k+1)) ≤ (2*2^k)^(2*L) := calc
    _ ≤ (2^2)^(L*(k+1)) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [Nat.mul_comm 2 (2^k),← Nat.pow_succ,← Nat.pow_mul,← Nat.pow_mul]; congr 1; rw [Nat.mul_comm (k+1),Nat.mul_assoc]
  obtain ⟨out,raw,ok⟩ := LookupWires.bank_exec δ entry f computes origin (wire b n) g wanted [] (M := B)
    (by dsimp only [Arguments.bound]; omega) (by omega) (by omega)
  rw [←eq] at raw
  obtain ⟨post,bank,atBank,high⟩ := bank_stage b d (fun i => (Assign.store_reg d i) ▸ init.finish (Assign.reg i)) ready raw
  have fit : post.Fits B := fun i => (Assign.store_reg post i) ▸ bank.finish (Assign.reg i)
  obtain ⟨z,postRun,result⟩ := finish_run b post fit out atBank
    (fun j => (high (portField (.saved j)) (by change 24 ≤ 24+j.val; omega)).trans (staged_aux b j))
    ((high 29 (by decide)).trans (by simpa only [values,copies,bits] using staged_limit (b := b) (n := n) (address := address) (wanted := wanted))) ok
  have liftBudget : B ≤ budget b rows L Q n := Nat.le_add_right ..
  have tail := Exec.seq (bank.mono liftBudget) postRun
  have empty : d.input=[] := congrArg (fun v : Data 32 => v.input) ready
  have endInput := tail.input_le
  change z.input.length ≤ d.input.length at endInput
  rw [empty,List.length_nil] at endInput
  exact ⟨z,.seq (init.mono liftBudget) tail,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero endInput),result⟩

def Reads (b : Layout) (δ : LocalLookup.Program Q) (entry : Fin Q) (xs : List Unit) (address wanted cells : Nat) (gate : Row) :=
  let prog := machine b δ entry
  let input := Assign.store (Dimensions.seed (scratch b) (request xs address wanted))
  ∃ z, Steps (physicalStep prog.tableProgram) (Within cells)
      (encode (input.atPC (prog.table Fin.succ 0).entry)) [] (encode ((Assign.store z).atPC 0)) ∧
    physicalStep prog.tableProgram (encode ((Assign.store z).atPC 0))=none ∧ ScoreWires.Result (lowView z) gate wanted

theorem to_tapes {b : Layout} {z : Data (dimensionRegisters (scratch b))} (run : Exec B (machine b δ entry)
    (Assign.store (Dimensions.seed (scratch b) (request xs address wanted))) [] (Assign.store z))
    (cap : B.log2+2 ≤ cells) (fields : ScoreWires.Result (lowView z) gate wanted) :
    Reads b δ entry xs address wanted cells gate := by
  obtain ⟨path,halt⟩ := compiled_run run
  unfold Reads
  dsimp only
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨z,path.mono (fun _ h i => Nat.le_trans (h i) cap),halt,fields⟩

private theorem length_fits (b : Layout) (rows : Formula) (L Q n : Nat) :
    n ≤ budget b rows L Q n := by
  let N := (resources b rows L Q).bound (n+1)
  have h : (resources b rows L Q).value (Dimensions.fields n) ≤ N :=
    (resources b rows L Q).value_le (Dimensions.fields_bound (n := n))
  simp only [resources,Shape.value_add,Shape.value_var,Shape.value_lit,Dimensions.fields] at h
  have hn : n ≤ N := by omega
  have hB : N ≤ bankBound b rows L Q n := Nat.le_add_right ..
  exact Nat.le_trans hn (Nat.le_trans hB (Nat.le_add_right ..))

private theorem request_from_length (a address wanted : Nat) (xs input : List Unit) :
    (Assign.store (Dimensions.seed a (request xs address wanted))).withLength input =
      (Assign.store (Dimensions.seed a (request input address wanted))).push xs.length := rfl

/-- A caller can reuse a binary sequence length for any wired lookup bank.
The call consumes the saved length, preserves the physical input and yields
the same threshold row and source as the unary-input reader. -/
theorem reader_from_length (b : Layout) (rows : Formula) (L : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (n : Nat) (f : Word k → Word p) (g : Fin (Bank r f).size) (wanted : Nat)
    (copies : b.copies.value (Dimensions.fields n)=r) (bits : b.bits.value (Dimensions.fields n)=k)
    (outputs : b.outputs.value (Dimensions.fields n)=p) (rowCount : rows.value (Dimensions.fields n)=2^k)
    (ord : wanted ≤ lookupArity k) (computes : ∀ w, Answers δ (L*(k+1)) entry w (List.ofFn (f w)))
    (input : List Unit) :
    let origin := b.origin.value (Dimensions.fields n)
    let initial := Assign.store (Dimensions.seed (scratch b) (request input (origin+g.val) wanted))
    ∃ z, Exec (budget b rows L Q n) (machine b δ entry).fromLength (initial.push n) [] ((Assign.store z).push 0) ∧
      z.input=input ∧ ScoreWires.Result (lowView z) (row (Bank r f) origin (wire b n) g) wanted := by
  obtain ⟨xs,len⟩ : ∃ xs : List Unit, xs.length=n := ⟨List.replicate n (),List.length_replicate ..⟩
  subst n
  obtain ⟨z,run,empty,ok⟩ := reader_run b rows L δ entry xs f g wanted copies bits outputs rowCount ord computes
  have go := run.fromLength (length_fits b rows L Q xs.length) input
  rw [request_from_length,Data.withLength] at go
  change z.input=[] at empty
  have consumed : (Assign.store z).input.length=0 := by
    change z.input.length=0
    rw [empty, List.length_nil]
  rw [consumed] at go
  exact ⟨{z with input := input},go,rfl,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩

#print axioms reader_run
#print axioms reader_from_length
end Threshold.Layout.RoutedLookup
