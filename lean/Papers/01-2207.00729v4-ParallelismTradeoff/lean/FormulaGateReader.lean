import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.RoutedLookupReader

/-! Compile gate metadata and a requested wire address, expressed as four
arithmetic formulas, to a finite tape machine. Unary length, the absolute
gate address and the wire ordinal are the only varying inputs. -/
namespace Threshold.Layout.FormulaReader
open SharedDNF.UniformDNF.Controller.CounterMachine
open Dimensions

inductive Argument where | field (i : Field) | address | slot
abbrev Expr := Shape Argument
def env (n address slot : Nat) : Argument → Nat
  | .field i => fields n i
  | .address => address
  | .slot => slot

private def port (a : Nat) : Argument → Fin (dimensionRegisters a)
  | .field i => fieldPort a i
  | .address => low a 13
  | .slot => low a 5

structure Description where
  direction : Expr
  cutoff : Expr
  arity : Expr
  source : Expr

def jobs (d : Description) : List (Job Argument) :=
  [(8,d.direction),(9,d.cutoff),(6,d.arity),(7,d.source)]

def scratch (d : Description) := extra (jobs d)
def machine (d : Description) :=
  let a := scratch d
  (((Width.init 1).rename (lengthPort a)).rename Assign.reg).seq
    (assignments a (port a) (jobs d) (Nat.le_refl _)).block

/-- The wire formula is required to agree for each valid requested slot.
Metadata is meaningful at every slot, including for gates of arity zero. -/
def Describes (d : Description) (n address wanted : Nat) (gate : Row) :=
  let v := env n address wanted
  d.direction.value v=(match gate.direction with | .atLeast => 0 | .atMost => 1) ∧
    d.cutoff.value v=gate.cutoff ∧ d.arity.value v=gate.arity ∧
    ∀ j : Fin gate.arity, j.val=wanted → d.source.value v=gate.source j

private def scale (cap : Formula) (n : Nat) := n+1+cap.bound (n+1)
def budget (d : Description) (cap : Formula) (n : Nat) :=
  scale cap n + totalBound (jobs d) (scale cap n)

theorem budget_poly (d : Description) (cap : Formula) : Polynomial (budget d cap) :=
  let N := Polynomial.plus (.plus .variable (.constant 1)) (cap.bound_poly (.plus .variable (.constant 1)))
  .plus N (jobs_bound_poly (jobs d) N)

theorem run (d : Description) (cap : Formula) (xs : List Unit) (address wanted : Nat)
    (ha : address ≤ cap.value (fields xs.length)) (hw : wanted ≤ cap.value (fields xs.length))
    (spec : Describes d xs.length address wanted gate) :
    let v := RoutedLookup.request xs address wanted
    ∃ z, Exec (budget d cap xs.length) (machine d) (Assign.store (seed (scratch d) v)) [] (Assign.store z) ∧
      z.input=[] ∧ ScoreWires.Result (lowView z) gate wanted := by
  let n := xs.length
  let v := RoutedLookup.request xs address wanted
  let a := scratch d
  let N := scale cap n
  let M := budget d cap n
  have hcap := cap.value_le (fields_bound (n := n))
  have hN : cap.bound (n+1) ≤ N := Nat.le_add_left ..
  have nN : n+1 ≤ N := Nat.le_add_right ..
  have hM : N ≤ M := Nat.le_add_right ..
  have addr : address ≤ N := Nat.le_trans ha (Nat.le_trans hcap hN)
  have want : wanted ≤ N := Nat.le_trans hw (Nat.le_trans hcap hN)
  have fit : v.Fits M := by
    intro j; simp only [v,RoutedLookup.request]
    split <;> first | exact Nat.le_trans addr hM | split <;> first | exact Nat.le_trans want hM | exact Nat.zero_le _
  obtain ⟨boot,load,view,values⟩ := length_setup (a := a) v fit (by change Width.bound n 1 ≤ M; simp [Width.bound]; omega)
  have regs : ∀ i, boot.regs (port a i)=env n address wanted i := by
    intro i
    cases i with
    | field i => exact values i
    | address => exact congrArg (fun x : Data 32 => x.regs 13) view
    | slot => exact congrArg (fun x : Data 32 => x.regs 5) view
  have early : ∀ i, (port a i).val<39 := by
    intro i; cases i with
    | field i => exact field_early a i
    | address => exact (by decide : 13<39)
    | slot => exact (by decide : 5<39)
  have bounds : ∀ i, env n address wanted i ≤ N := by
    intro i; cases i with
    | field i => exact Nat.le_trans (fields_bound _) nN
    | address => exact addr
    | slot => exact want
  have apart : ∀ j ∈ jobs d, ∀ i, port a i ≠ low a j.1 := by
    intro j mem i eq
    have h := congrArg Fin.val eq
    cases i with
    | field i => have := j.1.isLt; cases i <;> change 32+_=j.1.val at h <;> omega
    | address | slot =>
      simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e|e|e <;> subst j <;> simp +decide [port,low] at h
  obtain ⟨z,go,out⟩ := assignments_run (port a) (jobs d) (Nat.le_refl _) boot load.finish regs early bounds apart (Nat.le_add_left ..)
  rw [view] at out
  refine ⟨z,.seq (Assign.store_run load) go,congrArg Data.input out,?_⟩
  rw [out]
  exact ⟨spec.1,spec.2.1,spec.2.2.1,spec.2.2.2⟩

def Reads (d : Description) (xs : List Unit) (address wanted cells : Nat) (gate : Row) :=
  let b := machine d
  let initial := Assign.store (seed (scratch d) (RoutedLookup.request xs address wanted))
  ∃ z, Steps (physicalStep b.tableProgram) (Within cells)
      (encode (initial.atPC (b.table Fin.succ 0).entry)) [] (encode ((Assign.store z).atPC 0)) ∧
    physicalStep b.tableProgram (encode ((Assign.store z).atPC 0))=none ∧ ScoreWires.Result (lowView z) gate wanted

theorem logspace (d : Description) (cap : Formula) :
    ∃ A, ∀ (xs : List Unit) (address wanted : Nat) (gate : Row),
      address ≤ cap.value (fields xs.length) → wanted ≤ cap.value (fields xs.length) →
      Describes d xs.length address wanted gate → Reads d xs address wanted (A*(xs.length.log2+2)+2) gate := by
  obtain ⟨A,cells⟩ := (budget_poly d cap).log_bound
  refine ⟨A,?_⟩
  intro xs address wanted gate ha hw spec
  obtain ⟨z,go,_,ok⟩ := run d cap xs address wanted ha hw spec
  obtain ⟨path,halt⟩ := compiled_run go
  unfold Reads
  dsimp only
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨z,path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells _) 2)),halt,ok⟩

/-- The writer can supply the length in binary after consuming its unary
input. All unread physical input is preserved by the call. -/
theorem run_from_length (d : Description) (cap : Formula) (n address wanted : Nat)
    (ha : address ≤ cap.value (fields n)) (hw : wanted ≤ cap.value (fields n))
    (spec : Describes d n address wanted gate) (input : List Unit) :
    let v := RoutedLookup.request input address wanted
    ∃ z, Exec (budget d cap n) (machine d).fromLength ((Assign.store (seed (scratch d) v)).push n) []
        ((Assign.store z).push 0) ∧ z.input=input ∧ ScoreWires.Result (lowView z) gate wanted := by
  obtain ⟨xs,len⟩ : ∃ xs : List Unit, xs.length=n := ⟨List.replicate n (),List.length_replicate ..⟩
  subst n
  obtain ⟨z,go,empty,ok⟩ := run d cap xs address wanted ha hw spec
  have enough : xs.length ≤ budget d cap xs.length :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have saved := go.fromLength enough input
  have done : (Assign.store z).input.length=0 := by change z.input.length=0; rw [empty,List.length_nil]
  change Exec _ _ _ _ (({Assign.store z with input := input} : Data _).push (Assign.store z).input.length) at saved
  rw [done] at saved
  exact ⟨{z with input := input},saved,rfl,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩

#print axioms logspace
#print axioms run_from_length
end Threshold.Layout.FormulaReader
