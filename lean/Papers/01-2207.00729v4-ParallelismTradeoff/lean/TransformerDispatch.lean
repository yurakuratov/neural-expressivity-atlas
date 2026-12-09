import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerRegions
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.RoutedLookupReader

namespace Threshold.Layout.Regions
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open ScoreWires (WidthRule)
open Dimensions (Field Formula Job low lowView dimensionRegisters extra)
open Dimensions.Routing (Term env seek)

def jobs (r : WidthRule) (k : Nat) (hs : List Nat) : List (Job (Option Field)) :=
  let entries := (table hs).map (size r k)
  [(0,Dimensions.Routing.lift (.var .length)),(1,Dimensions.Routing.lift (.var .logarithm)),
   (3,Dimensions.Routing.lift (.var .power)),(2,seek .start 0 0 entries),(16,seek .index 0 0 entries)]

/-- Reserve additional registers for the branches of the dispatcher. -/
def scratch (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat) := extra (jobs r k hs) + work
def selector (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat) :=
  Dimensions.Routing.programWith (scratch r k hs work) (jobs r k hs) (Nat.le_add_right ..)

def initial (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat) (xs : List Unit) (address wanted : Nat) :=
  Assign.store (Dimensions.seed (scratch r k hs work) (RoutedLookup.request xs address wanted))

/-- Retain the structured execution of a read, so a writer can call it
with a saved length and a private register file. -/
def CounterRun (A n : Nat) (b : Block R) (input output : Data R) : Prop :=
  ∃ M, M.log2≤A*(n.log2+2) ∧ Exec M b input [] output

theorem CounterRun.mono {A B n : Nat} {b : Block R} {input output : Data R}
    (h : CounterRun A n b input output) (le : A≤B) : CounterRun B n b input output := by
  obtain ⟨M,bound,run⟩ := h
  exact ⟨M,Nat.le_trans bound (Nat.mul_le_mul_right _ le),run⟩

def prepared (n addr wanted origin idx : Nat) : Data 32 :=
  (((((RoutedLookup.request [] addr wanted).write 0 n).write 1 n.log2).write 3 (2^n.log2)).write 2 origin).write 16 idx

/-- Every in-range absolute address belongs to a nonempty region, even if the
architecture has zero heads or the length makes several consecutive regions empty. -/
theorem address_split {entries : List Region} (valid : addr<span r k n entries) :
    ∃ a e b, entries=a++e::b ∧ span r k n a ≤ addr ∧ addr<span r k n a+(size r k e).value (Dimensions.fields n) := by
  induction entries generalizing addr with
  | nil => exact False.elim (Nat.not_lt_zero _ valid)
  | cons e tl ih =>
    let w := (size r k e).value (Dimensions.fields n)
    change addr<w+span r k n tl at valid
    by_cases small : addr<w
    · exact ⟨[],e,tl,rfl,Nat.zero_le _,by simpa [span,Dimensions.Routing.span] using small⟩
    · obtain ⟨a,f,b,split,lo,hi⟩ := ih (addr := addr-w) (by omega)
      refine ⟨e::a,f,b,by simp [split],?_,?_⟩
      · change w+span r k n a ≤ addr; omega
      · change addr<w+span r k n a+_; omega

private def scale (r : WidthRule) (k : Nat) (hs : List Nat) (cap : Formula) (n : Nat) :=
  n+1+(Dimensions.prefixEnd r k hs).bound (n+1)+cap.bound (n+1)

def budget (r : WidthRule) (k : Nat) (hs : List Nat) (cap : Formula) (n : Nat) :=
  let N := scale r k hs cap n
  N+Dimensions.totalBound (jobs r k hs) N

theorem budget_poly (r : WidthRule) (k : Nat) (hs : List Nat) (cap : Formula) : Polynomial (budget r k hs cap) :=
  let P := Polynomial.plus .variable (.constant 1)
  let N := Polynomial.plus (.plus P ((Dimensions.prefixEnd r k hs).bound_poly P)) (cap.bound_poly P)
  .plus N (Dimensions.jobs_bound_poly _ N)

theorem select_at (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat) (cap : Formula) (xs : List Unit)
    (addr wanted : Nat) (a : List Region) (e : Region) (b : List Region)
    (split : table hs=a++e::b) (lo : span r k xs.length a ≤ addr)
    (hi : addr<span r k xs.length a+(size r k e).value (Dimensions.fields xs.length))
    (valid : addr<span r k xs.length (table hs)) (slot : wanted ≤ cap.value (Dimensions.fields xs.length)) :
    ∃ z, Exec (budget r k hs cap xs.length) (selector r k hs work) (initial r k hs work xs addr wanted) [] (Assign.store z) ∧
      lowView z=prepared xs.length addr wanted (span r k xs.length a) a.length := by
  let n := xs.length
  let v := RoutedLookup.request xs addr wanted
  let N := scale r k hs cap n
  let M := budget r k hs cap n
  have total := (Dimensions.prefixEnd r k hs).value_le (Dimensions.fields_bound (n := n))
  rw [Dimensions.prefix_value,←table_span] at total
  have bound := cap.value_le (Dimensions.fields_bound (n := n))
  have nN : n+1 ≤ N := by dsimp [N,scale]; omega
  have aN : addr ≤ N := by change addr<span r k n (table hs) at valid; dsimp [N,scale]; omega
  have wN : wanted ≤ N := by dsimp [N,scale]; change wanted ≤ cap.value (Dimensions.fields n) at slot; omega
  have nM : N ≤ M := Nat.le_add_right ..
  have req : v.Fits M := by
    intro j; simp only [v,RoutedLookup.request]
    split <;> first | exact Nat.le_trans aN nM | split <;> first | exact Nat.le_trans wN nM | exact Nat.zero_le _
  obtain ⟨z,run,ok⟩ := Dimensions.Routing.programWith_run (scratch r k hs work) (jobs r k hs) (Nat.le_add_right ..) (by
    intro j mem; simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h <;> subst j <;> simp only [] <;> decide) v req nN aN (Nat.add_le_add_right nN _)
  refine ⟨z,run,?_⟩
  rw [ok]
  let dims := size r k
  have layout : (table hs).map dims=a.map dims++dims e::b.map dims := by rw [split,List.map_append]; rfl
  have hit (o) := Dimensions.Routing.seek_hit (a.map dims) (dims e) (b.map dims) o 0 (0:Term) (a := addr) (n := n)
    (show 0+span r k n a ≤ addr by rw [Nat.zero_add]; exact lo)
    (show addr<0+span r k n a+(dims e).value (Dimensions.fields n) by rw [Nat.zero_add]; exact hi)
  change Dimensions.writeJobs (env n addr) (jobs r k hs) ⟨[],v.regs⟩=_
  have num : (seek .index 0 0 ((table hs).map dims)).value (env n addr)=a.length := by
    rw [layout,hit]; exact (Nat.zero_add _).trans (List.length_map ..)
  have org : (seek .start 0 0 ((table hs).map dims)).value (env n addr)=span r k n a := by
    rw [layout,hit]; exact Nat.zero_add _
  simp only [jobs,Dimensions.writeJobs,List.foldl_cons,List.foldl_nil,Dimensions.Routing.lift_value]
  dsimp only [dims] at num org
  rw [num,org]; rfl

/-- A writer that already consumed its unary input can call the same
selector with a saved binary length. The physical input is preserved. -/
theorem select_from_length (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat) (cap : Formula)
    (n addr wanted : Nat) (a : List Region) (e : Region) (b : List Region)
    (split : table hs=a++e::b) (lo : span r k n a ≤ addr)
    (hi : addr<span r k n a+(size r k e).value (Dimensions.fields n))
    (valid : addr<span r k n (table hs)) (slot : wanted ≤ cap.value (Dimensions.fields n)) (input : List Unit) :
    ∃ z, Exec (budget r k hs cap n) (selector r k hs work).fromLength
        ((initial r k hs work input addr wanted).push n) [] ((Assign.store z).push 0) ∧
      z.input=input ∧ (lowView z).regs=(prepared n addr wanted (span r k n a) a.length).regs := by
  obtain ⟨xs,len⟩ : ∃ xs : List Unit, xs.length=n := ⟨List.replicate n (),List.length_replicate ..⟩
  subst n
  obtain ⟨z,go,ready⟩ := select_at r k hs work cap xs addr wanted a e b split lo hi valid slot
  have room : xs.length ≤ budget r k hs cap xs.length :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
  have replay := go.fromLength room input
  have empty : z.input=[] := congrArg Data.input ready
  have consumed : (Assign.store z).input.length=0 := by change z.input.length=0; rw [empty,List.length_nil]
  change Exec _ _ _ _ (({Assign.store z with input := input} : Data _).push (Assign.store z).input.length) at replay
  rw [consumed] at replay
  have regs := congrArg (fun v : Data 32 => v.regs) ready
  exact ⟨{z with input := input},replay,rfl,regs⟩

/-- Compile one address dispatch. Each handler is selected by its static
layer, head and operation. It receives the input length, absolute region
start, original absolute address and requested source slot. -/
def dispatch (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat)
    (handlers : Region → Block (dimensionRegisters (scratch r k hs work)+5)) :=
  let tag := Assign.reg (low (scratch r k hs work) 16)
  (selector r k hs work).seq (Assign.dispatch tag (fun i => handlers ((table hs).get i)) .skip)

private theorem dispatch_entry (xs : List Region) (handlers : Region → Block R) (tag : Fin R)
    (d : Data R) (ok : d.Fits M) (a b : List Region) (e : Region) (split : xs=a++e::b)
    (val : d.regs tag=a.length) (go : Exec M (handlers e) (d.write tag 0) trace finish) :
    Exec M (Assign.dispatch tag (fun i => handlers (xs.get i)) .skip) d trace finish := by
  subst xs
  let i : Fin (a++e::b).length := ⟨a.length,by simp⟩
  apply Assign.dispatch_run _ _ _ _ i val ok
  have eq : (a++e::b).get i=e := by change (a++e::b)[a.length]=_; simp [List.getElem_append_right]
  simpa only [eq] using go

private theorem selected_tag {z : Data (dimensionRegisters a)}
    (h : lowView z=prepared n addr wanted origin idx) :
    (Assign.store z).regs (Assign.reg (low a 16))=idx :=
  (Assign.store_reg z (low a 16)).trans (congrArg (fun d : Data 32 => d.regs 16) h)

private theorem store_fit {z : Data R} (h : (Assign.store z).Fits M) : z.Fits M :=
  fun j => (Assign.store_reg z j) ▸ h (Assign.reg j)

theorem dispatch_at (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat) (cap : Formula) (xs : List Unit)
    (addr wanted : Nat) (a : List Region) (e : Region) (b : List Region)
    (split : table hs=a++e::b) (lo : span r k xs.length a ≤ addr)
    (hi : addr<span r k xs.length a+(size r k e).value (Dimensions.fields xs.length))
    (valid : addr<span r k xs.length (table hs)) (slot : wanted ≤ cap.value (Dimensions.fields xs.length))
    (room : budget r k hs cap xs.length ≤ M)
    (post : Data (dimensionRegisters (scratch r k hs work)+5) → Prop)
    (handlers : Region → Block (dimensionRegisters (scratch r k hs work)+5))
    (call : ∀ z : Data (dimensionRegisters (scratch r k hs work)), z.Fits M →
      lowView z=prepared xs.length addr wanted (span r k xs.length a) a.length →
      ∃ finish, Exec M (handlers e) ((Assign.store z).write (Assign.reg (low (scratch r k hs work) 16)) 0) trace finish ∧ post finish) :
    ∃ finish, Exec M (dispatch r k hs work handlers) (initial r k hs work xs addr wanted) trace finish ∧ post finish := by
  obtain ⟨z,go,ready⟩ := select_at r k hs work cap xs addr wanted a e b split lo hi valid slot
  let tag := Assign.reg (low (scratch r k hs work) 16)
  have fit := (go.mono room).finish
  have val : (Assign.store z).regs tag=a.length :=
    selected_tag (a := scratch r k hs work) ready
  obtain ⟨finish,action,ok⟩ := call z (store_fit fit) ready
  have dispatched := dispatch_entry (table hs) handlers tag (Assign.store z) fit a b e split val action
  exact ⟨finish,(go.mono room).seq dispatched,ok⟩

theorem selector_logspace (r : WidthRule) (k : Nat) (hs : List Nat) (work : Nat) (cap : Formula) :
    ∃ A, ∀ (xs : List Unit) (addr wanted : Nat)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (ls : List (Layer (r.bits xs.length))), ls.map Layer.heads=hs →
      addr<xs.length*k+1+(SharedDNF.Transformer.circuit xs.length φ op ls).size →
      wanted ≤ cap.value (Dimensions.fields xs.length) →
      let prog := selector r k hs work
      ∃ a e b z, table hs=a++e::b ∧ span r k xs.length a ≤ addr ∧
        addr<span r k xs.length a+(size r k e).value (Dimensions.fields xs.length) ∧
        Steps (physicalStep prog.tableProgram) (Within (A*(xs.length.log2+2)+2))
          (encode ((initial r k hs work xs addr wanted).atPC (prog.table Fin.succ 0).entry)) []
          (encode ((Assign.store z).atPC 0)) ∧ physicalStep prog.tableProgram (encode ((Assign.store z).atPC 0))=none ∧
        lowView z=prepared xs.length addr wanted (span r k xs.length a) a.length := by
  obtain ⟨A,cells⟩ := (budget_poly r k hs cap).log_bound
  refine ⟨A,?_⟩
  intro xs addr wanted φ op ls arch valid slot
  rw [←covers_circuit r k xs.length φ op ls,arch] at valid
  obtain ⟨a,e,b,split,lo,hi⟩ := address_split valid
  obtain ⟨z,go,ready⟩ := select_at r k hs work cap xs addr wanted a e b split lo hi valid slot
  obtain ⟨path,halt⟩ := compiled_run go
  dsimp only
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨a,e,b,z,split,lo,hi,path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells _) 2)),halt,ready⟩

#print axioms select_from_length
#print axioms dispatch_at
#print axioms selector_logspace
end Threshold.Layout.Regions
