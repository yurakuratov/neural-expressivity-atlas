import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerDimensions

/-! Initialize the score reader's dimension registers from unary length.
The low 32 registers have the layout of the existing score reader. -/
namespace Threshold.Layout.Dimensions
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (WidthRule)
open FloatAccumulator (width)

abbrev dimensionRegisters (a : Nat) := 32+(7+(a+1))
def low (a : Nat) (i : Fin 32) : Fin (dimensionRegisters a) := i.castAdd _
def lengthPort (a : Nat) (i : Fin 7) : Fin (dimensionRegisters a) := Fin.natAdd 32 (i.castAdd _)
def fieldPort (a : Nat) : Field → Fin (dimensionRegisters a)
  | .length => lengthPort a 4
  | .logarithm => lengthPort a 0
  | .power => lengthPort a 1

def seed (a : Nat) (v : Data 32) : Data (dimensionRegisters a) := ⟨v.input, Fin.addCases v.regs (fun _ => 0)⟩
def lowView (d : Data (dimensionRegisters a)) : Data 32 := ⟨d.input,fun i => d.regs (low a i)⟩

theorem length_setup (v : Data 32) (fit : v.Fits M) (cap : Width.bound v.input.length 1 ≤ M) :
    ∃ d, Exec M ((Width.init 1).rename (lengthPort a)) (seed a v) [] d ∧
      lowView d = ⟨[],v.regs⟩ ∧ ∀ i, d.regs (fieldPort a i)=fields v.input.length i := by
  let boot := seed a v
  let small := fun xs : List Unit => (⟨xs,fun _ => 0⟩ : Data 7)
  have fits : boot.Fits M := Fin.addCases (fun i => by simpa [boot,seed] using fit i)
    (fun i => by simp [boot,seed,-Fin.natAdd_eq_addNat])
  have inj (i j : Fin 7) (e : lengthPort a i=lengthPort a j) : i=j := by
    have h := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel h)
  have empty : boot.overlay (lengthPort a) (small v.input)=boot := by
    apply overlay_eq inj _ _ _ rfl
    · intro i; simp [boot,seed,lengthPort,small,-Fin.natAdd_eq_addNat]
    · intro _ _; rfl
  obtain ⟨wait,run⟩ := Width.length_log_run v.input
  have go := (run.mono cap).rename (lengthPort a) inj boot fits
  change Exec M _ (boot.overlay _ (small v.input)) _ _ at go
  rw [empty] at go
  refine ⟨_,go,Data.eq_regs rfl ?_,?_⟩
  · intro j
    change (boot.overlay _ _).regs (low a j) = v.regs j
    rw [overlay_off _ _ (fun i eq => by
      have h := congrArg Fin.val eq
      change 32+i.val=j.val at h
      have := j.isLt
      omega)]
    simp [boot,seed,low]
  · intro i; cases i <;> rw [fieldPort,overlay_at inj] <;> rfl

abbrev Job (α : Type) := Fin 32 × Shape α
abbrev Binding := Job Field

def extra (jobs : List (Job α)) := (jobs.map (fun job => job.2.extra)).foldr max 0
def totalBound (jobs : List (Job α)) (N : Nat) := (jobs.map (fun job => job.2.bound N)).sum
private def supply (r : WidthRule) (k : Nat) (hs : List Nat) : List Binding :=
  [(0,.var .length),(1,stateWidth r),(2,prefixEnd r k hs),(10,stateWidth r),(14,headSize r)]

def writeJobs (v : α → Nat) (jobs : List (Job α)) (d : Data 32) :=
  jobs.foldl (fun s job => s.write job.1 (job.2.value v)) d

abbrev applyBindings (n : Nat) := writeJobs (fields n)

theorem fields_bound (i : Field) : fields n i ≤ n+1 := by
  cases i with
  | length => exact Nat.le_succ _
  | logarithm => exact Nat.le_succ_of_le (Nat.log2_le_self _)
  | power => cases n with
    | zero => simp [fields]
    | succ n => exact Nat.le_succ_of_le (Nat.log2_self_le (Nat.succ_ne_zero _))

theorem field_early (a : Nat) (i : Field) : (fieldPort a i).val<39 := by
  cases i with
  | length => exact (by decide : 32+4<39)
  | logarithm => exact (by decide : 32+0<39)
  | power => exact (by decide : 32+1<39)

def assignments (a : Nat) (ports : α → Fin (dimensionRegisters a)) : (jobs : List (Job α)) → extra jobs ≤ a → Assign.Code (dimensionRegisters a)
  | [], _ => .skip
  | (dst,e)::tl, room =>
    have sizes : max e.extra (extra tl) ≤ a := room
    let code := e.code ports 39 (by unfold dimensionRegisters; omega)
    code.seq ((Assign.set (low a dst) (.reg ⟨39,by unfold dimensionRegisters; omega⟩)).seq (assignments a ports tl (by omega)))

theorem assignments_run (ports : α → Fin (dimensionRegisters a)) (jobs : List (Job α)) (room : extra jobs ≤ a)
    (d : Data (dimensionRegisters a)) (fit : d.Fits M) (read : ∀ i, d.regs (ports i)=v i)
    (early : ∀ i, (ports i).val<39) (bound : ∀ i, v i ≤ N)
    (apart : ∀ j ∈ jobs, ∀ i, ports i ≠ low a j.1)
    (cap : totalBound jobs N ≤ M) :
    ∃ out, Exec M (assignments a ports jobs room).block (Assign.store d) [] (Assign.store out) ∧
      lowView out=writeJobs v jobs (lowView d) := by
  induction jobs generalizing d with
  | nil => exact ⟨d,.skip (Assign.store_fits fit),rfl⟩
  | cons job tl ih =>
    obtain ⟨dst,e⟩ := job
    have sizes : max e.extra (extra tl) ≤ a := room
    change e.bound N+totalBound tl N ≤ M at cap
    let r : Fin (dimensionRegisters a) := ⟨39,by unfold dimensionRegisters; omega⟩
    let c := e.code ports 39 (by unfold dimensionRegisters; omega)
    obtain ⟨safe,value,keep⟩ := e.code_spec ports 39 (by unfold dimensionRegisters; omega) early d read bound (by omega : e.bound N ≤ M)
    obtain ⟨run,fit'⟩ := c.run d fit safe
    let tmp := c.eval d
    have found : tmp.regs r=e.value v := value
    let store := Assign.set (low a dst) (.reg r)
    have saved := store.run tmp fit' (by exact ⟨fit' r,Nat.zero_le _,fit' r⟩)
    let post := store.eval tmp
    have postEq : post=tmp.write (low a dst) (e.value v) := by
      change tmp.write _ (tmp.regs r + 0)=_; rw [found,Nat.add_zero]
    have next (i : α) : post.regs (ports i)=v i := by
      have ne := apart (dst,e) (by simp) i
      rw [postEq]; simp only [Data.write,put,ite_eq_right ne]
      exact (keep _ (early i)).trans (read i)
    obtain ⟨out,tail,view⟩ := ih (by omega) post saved.2 next (fun j hj => apart j (List.mem_cons_of_mem _ hj)) (by omega)
    refine ⟨out,.seq run (.seq saved.1 tail),?_⟩
    change lowView out=writeJobs v tl ((lowView d).write dst (e.value v))
    rw [view]
    apply congrArg (writeJobs v tl)
    have unchanged : ∀ (z : Assign.Code (dimensionRegisters a)) (s : Data (dimensionRegisters a)), (z.eval s).input=s.input := by
      intro z; induction z with
      | skip | assign => intro; rfl
      | seq _ _ l h => intro s; exact (h _).trans (l _)
      | ifZero _ _ _ l h => intro s; simp only [Assign.Code.eval]; split <;> first | apply l | apply h
    refine Data.eq_regs ?_ ?_
    · exact (unchanged store tmp).trans (unchanged c d)
    intro i
    change post.regs (low a i) = put _ dst _ i
    rw [postEq]
    by_cases eq : i=dst
    · subst i; simp [Data.write]
    · have ne : low a i ≠ low a dst := fun h => eq (Fin.ext (congrArg (fun v : Fin (dimensionRegisters a) => v.val) h))
      simp only [Data.write,put,ite_eq_right ne,ite_eq_right eq]
      exact keep _ (by have := i.isLt; change i.val<39; omega)

theorem jobs_bound_poly (jobs : List (Job α)) (poly : Polynomial f) : Polynomial (fun n => totalBound jobs (f n)) := by
  induction jobs with
  | nil => exact .constant 0
  | cons j tl ih => exact .plus (j.2.bound_poly poly) ih

def scratch (r : WidthRule) (k : Nat) (hs : List Nat) := extra (supply r k hs)

/-- Load a fixed list of circuit dimensions into their designated registers. -/
def loader (jobs : List Binding) : Block (dimensionRegisters (extra jobs)+5) :=
  (((Width.init 1).rename (lengthPort (extra jobs))).rename Assign.reg).seq
    (assignments _ (fieldPort _) jobs (Nat.le_refl _)).block

theorem load_run (jobs : List Binding) (v : Data 32) (req : v.Fits M)
    (cap : v.input.length+1+totalBound jobs (v.input.length+1) ≤ M) :
    ∃ out, Exec M (loader jobs) (Assign.store (seed (extra jobs) v)) [] (Assign.store out) ∧
      lowView out=applyBindings v.input.length jobs ⟨[],v.regs⟩ := by
  obtain ⟨d,run,view,values⟩ := length_setup (a := extra jobs) v req (by simp [Width.bound]; omega)
  obtain ⟨out,done,ready⟩ := assignments_run (fieldPort _) jobs (Nat.le_refl _) d run.finish values
    (field_early _) fields_bound (by
      intro j _ i h
      have eq := congrArg Fin.val h
      have lt := j.1.isLt
      cases i <;> change 32+_ = j.1.val at eq <;> omega) (by omega)
  exact ⟨out,.seq (Assign.store_run run) done,by rw [ready,view]⟩

theorem cold_seed (a : Nat) (xs : List Unit) :
    Assign.store (seed a (⟨xs,fun _ => 0⟩ : Data 32))=⟨xs,fun _ => 0⟩ := by
  let blank : Data 32 := ⟨xs,fun _ => 0⟩
  refine Data.eq_regs rfl ?_
  refine Fin.addCases (m := dimensionRegisters a) (n := 5) (fun i => ?_) (fun i => ?_)
  · rw [show (Assign.store (seed a blank)).regs (i.castAdd 5) = _ from Assign.store_reg ..]
    exact Fin.addCases (m := 32) (n := _) (motive := fun j => (seed a blank).regs j=0)
        (fun _ => by simp [seed,blank]) (fun _ => by simp [seed,-Fin.natAdd_eq_addNat]) i
  · simp [Assign.store,-Fin.natAdd_eq_addNat]

/-- Start with all work tapes blank. A single unary-input machine computes
all requested layout quantities with logarithmic workspace per tape. -/
theorem loader_logspace (jobs : List Binding) :
    let b := loader jobs
    let pc := (b.table Fin.succ 0).entry
    ∃ A, ∀ xs : List Unit, ∃ out,
      Steps (physicalStep b.tableProgram) (Within (A*(xs.length.log2+2)+2))
        (encode ((⟨xs,fun _ => 0⟩ : Data _).atPC pc)) [] (encode ((Assign.store out).atPC 0)) ∧
      physicalStep b.tableProgram (encode ((Assign.store out).atPC 0)) = none ∧
      lowView out=applyBindings xs.length jobs ⟨[],fun _ => 0⟩ := by
  have polynomial : Polynomial (fun n => n+1+totalBound jobs (n+1)) :=
    .plus (.plus .variable (.constant 1)) (jobs_bound_poly _ (.plus .variable (.constant 1)))
  obtain ⟨A,cells⟩ := polynomial.log_bound
  refine ⟨A,fun xs => ?_⟩
  let blank : Data 32 := ⟨xs,fun _ => 0⟩
  let M := xs.length+1+totalBound jobs (xs.length+1)
  obtain ⟨out,run,values⟩ := load_run (M := M) jobs blank (fun _ => Nat.zero_le _) (Nat.le_refl _)
  obtain ⟨path,halt⟩ := compiled_run run
  have initial := cold_seed (extra jobs) xs
  rw [initial] at path
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨out,path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells xs.length) 2)),halt,values⟩

def setup (r : WidthRule) (k : Nat) (hs : List Nat) := loader (supply r k hs)

/-- Only the requested head, gate and incoming-wire ordinal are preset.
The sequence length, precision, preceding gate count and head stride
are all computed inside the machine. -/
def request (xs : List Unit) (i g wanted : Nat) : Data 32 :=
  Assign.store (ScoreWires.headInput xs 0 0 0 i 0 g wanted)

def dimensionsBound (r : WidthRule) (k : Nat) (hs : List Nat) (n : Nat) :=
  n+1+totalBound (supply r k hs) (n+1)

theorem dimensions_poly (r : WidthRule) (k : Nat) (hs : List Nat) : Polynomial (dimensionsBound r k hs) :=
  .plus (.plus .variable (.constant 1)) (jobs_bound_poly _ (.plus .variable (.constant 1)))

theorem setup_run (r : WidthRule) (k : Nat) (hs : List Nat) (xs : List Unit) (i g wanted : Nat)
    (req : (request xs i g wanted).Fits M) (cap : dimensionsBound r k hs xs.length ≤ M) :
    let n := xs.length
    let s := r.bits n
    ∃ out, Exec M (setup r k hs) (Assign.store (seed (scratch r k hs) (request xs i g wanted))) []
        (Assign.store out) ∧
      lowView out=Assign.store (ScoreWires.headInput [] n (width s) (n*k+1+ScoreWires.prefixSize k n s hs)
        i (ScoreWires.headSpan n s) g wanted) := by
  obtain ⟨out,run,ready⟩ := load_run (supply r k hs) (request xs i g wanted) req cap
  refine ⟨out,run,?_⟩
  rw [ready]
  simp only [applyBindings,writeJobs,supply,List.foldl_cons,List.foldl_nil,Shape.value_var,head_value,stateWidth_value,prefix_value]
  refine Data.eq_regs rfl ?_
  iterate 32
    refine Fin.cases (by rfl) ?_
  exact fun t => t.elim0

#print axioms loader_logspace
#print axioms setup_run
end Threshold.Layout.Dimensions
