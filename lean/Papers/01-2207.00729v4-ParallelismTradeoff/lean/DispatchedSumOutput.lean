import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PreparedGateReader
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumOutputReader

namespace Threshold.Layout.SumBank
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open ScoreWires (WidthRule headSpan)
open SharedDNF.UniformDNF.Controller.CounterMachine
open Regions (Region HeadPart)
open Dimensions (Formula fields dimensionRegisters)

private def part : Stage → HeadPart
  | .normalizer => .normalizerOutput
  | .weighted => .weightedOutput

def work (r : WidthRule) := FormulaReader.scratch (outputDescription r)
abbrev registers (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat := 0) := dimensionRegisters (Regions.scratch r k hs (work r+extra))+5

/-- Install the verified sum-output branches. Other intervals run the
caller's handler, including the internal arithmetic gates of a positive-
precision sum. -/
def handlerWith (r : WidthRule) (k : Nat) (hs : List Nat) {extra : Nat} (other : Region → Block (registers r k hs extra)) :
    Region → Block (registers r k hs extra)
  | .head _ _ .normalizerOutput | .head _ _ .weightedOutput =>
    FormulaReader.branch (outputDescription r) _ (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..))
  | e => other e

def routedReaderWith (r : WidthRule) (k : Nat) (hs : List Nat) {extra : Nat} (other : Region → Block (registers r k hs extra)) :=
  Regions.dispatch r k hs (work r+extra) (handlerWith r k hs (extra := extra) other)

abbrev handler (r : WidthRule) (k : Nat) (hs : List Nat) (other : Region → Block (registers r k hs)) :=
  handlerWith r k hs (extra := 0) other

abbrev routedReader (r : WidthRule) (k : Nat) (hs : List Nat) (other : Region → Block (registers r k hs)) :=
  routedReaderWith r k hs (extra := 0) other

private def scale (r : WidthRule) (k : Nat) (hs : List Nat) (n : Nat) :=
  n+1+(Dimensions.prefixEnd r k hs).bound (n+1)+2
private def bound (r : WidthRule) (k : Nat) (hs : List Nat) (n : Nat) :=
  Regions.budget r k hs 2 n+Dimensions.totalBound (FormulaReader.jobs (outputDescription r)) (scale r k hs n)
private theorem bound_poly (r : WidthRule) (k : Nat) (hs : List Nat) : Polynomial (bound r k hs) :=
  let x := Polynomial.plus .variable (.constant 1)
  let y := Polynomial.plus (.plus x ((Dimensions.prefixEnd r k hs).bound_poly x)) (.constant 2)
  .plus (Regions.budget_poly ..) (Dimensions.jobs_bound_poly _ y)

private theorem offset_eq (stage : Stage) (n s base : Nat) :
    base+Regions.offset (part stage) n s=start stage n s base+((Bank n s).size-n*width s) := by
  rw [(Net.parallel_cost ..).1]; cases stage <;> simp only [part,Regions.offset,start,Nat.add_assoc]

private theorem run_handler (r : WidthRule) (k : Nat) (hs : List Nat) {extra : Nat} (other : Region → Block (registers r k hs extra))
    (n addr wanted origin idx l i : Nat) (stage : Stage) {gate : Row}
    (spec : FormulaReader.Describes (outputDescription r) n addr wanted gate)
    (z : Data (dimensionRegisters (Regions.scratch r k hs (work r+extra)))) (fit : z.Fits M)
    (ready : Dimensions.lowView z=Regions.prepared n addr wanted origin idx)
    (nN : n+1 ≤ N) (addrN : addr ≤ N) (wantN : wanted ≤ N)
    (cap : Dimensions.totalBound (FormulaReader.jobs (outputDescription r)) N ≤ M) :
    ∃ stop, Exec M (handlerWith r k hs (extra := extra) other (.head l i (part stage)))
      ((Assign.store z).write (Assign.reg (Dimensions.low _ 16)) 0) [] stop ∧
      ∃ out, stop=Assign.store out ∧ ScoreWires.Result (Dimensions.lowView out) gate wanted := by
  obtain ⟨out,go,ok⟩ := FormulaReader.branch_run (outputDescription r) _ (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..)) z fit ready nN addrN wantN cap spec
  exact ⟨_,by cases stage <;> exact go,out,rfl,ok⟩

/-- Contract for the final output gates of either sum in the full stack. -/
def ReadsOutputs (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat)
    (prog : Block (registers r k hs extra)) (A : Nat) : Prop :=
  ∀ (xs : List Unit) (stage : Stage)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (i : Fin L.heads) (bit : Fin (xs.length*width (r.bits xs.length))) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → wanted ≤ 2 →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let origin := start stage n s (n*k+1+prior.size+i.val*headSpan n s)
      let addr := origin+((Bank n s).size-n*width s)+bit.val
      ∃ u : Fin full.size, n*k+1+u.val=addr ∧ ∃ out,
        Steps (physicalStep prog.tableProgram) (Within (A*(n.log2+2)+2))
          (encode ((Regions.initial r k hs (work r+extra) xs addr wanted).atPC (prog.table Fin.succ 0).entry))
          [] (encode ((Assign.store out).atPC 0)) ∧ physicalStep prog.tableProgram (encode ((Assign.store out).atPC 0))=none ∧
          Regions.CounterRun A n prog (Regions.initial r k hs (work r+extra) xs addr wanted) (Assign.store out) ∧
          ScoreWires.Result (Dimensions.lowView out) (netRow full u) wanted

/-- A single tape machine selects a layer, head and bank from the absolute
gate address and reads the actual sum output row. Its behavior on these
addresses is independent of all other installed handlers. -/
theorem routed_output_reader (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat := 0) :
    ∃ A, ∀ other, ReadsOutputs r k hs extra (routedReaderWith r k hs (extra := extra) other) A := by
  obtain ⟨A,cells⟩ := (bound_poly r k hs).log_bound
  refine ⟨A,?_⟩
  intro other xs stage φ op before L after i bit wanted arch slot
  let n := xs.length
  let s := r.bits n
  let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := n*k+1+prior.size+i.val*headSpan n s
  let first := start stage n s base+((Bank n s).size-n*width s)
  let addr := first+bit.val
  obtain ⟨u,location,rowEq,_⟩ := output_in_stack (n := n) stage φ op before L after i bit
  change n*k+1+u.val=addr at location
  let e := Region.head before.length i.val (part stage)
  obtain ⟨a,b,split,org⟩ := Regions.head_interval r k n (before.map Layer.heads) L.heads (after.map Layer.heads) i (part stage)
  simp only [List.map_append,List.map_cons] at arch
  rw [arch,List.length_map] at split
  rw [←ScoreWires.prefix_size (n := n) φ op before,offset_eq] at org
  change Regions.span r k n a=first at org
  have w : (Regions.size r k e).value (fields n)=n*width s := by cases stage <;> apply Regions.stage_width
  have lo : Regions.span r k n a ≤ addr := org ▸ Nat.le_add_right ..
  have hi : addr<Regions.span r k n a+(Regions.size r k e).value (fields n) := by
    rw [w,org]; exact Nat.add_lt_add_left bit.isLt _
  have total : Regions.span r k n (Regions.table hs)=n*k+1+full.size := by
    rw [←show (before++L::after).map Layer.heads=hs by simpa using arch,Regions.covers_circuit r k n φ op]
  have valid : addr<Regions.span r k n (Regions.table hs) := by rw [total,←location]; exact Nat.add_lt_add_left u.isLt _
  let N := scale r k hs n
  let M := bound r k hs n
  have high := (Dimensions.prefixEnd r k hs).value_le (Dimensions.fields_bound (n := n))
  rw [Dimensions.prefix_value,←Regions.table_span] at high
  have nN : n+1 ≤ N := by dsimp [N,scale]; omega
  have aN : addr ≤ N := by dsimp [N,scale]; omega
  have wN : wanted ≤ N := by dsimp [N,scale]; omega
  have cap : Dimensions.totalBound (FormulaReader.jobs (outputDescription r)) N ≤ M := Nat.le_add_left ..
  have spec : FormulaReader.Describes (outputDescription r) n addr wanted (netRow full u) := rowEq ▸ describes r n addr wanted
  let post (stop : Data (registers r k hs extra)) := ∃ out, stop=Assign.store out ∧ ScoreWires.Result (Dimensions.lowView out) (netRow full u) wanted
  obtain ⟨_,go,out,rfl,ok⟩ := Regions.dispatch_at r k hs (work r+extra) 2 xs addr wanted a e b split lo hi valid slot
    (M := M) (Nat.le_add_right ..) post (handlerWith r k hs (extra := extra) other)
    (fun z fit ready => run_handler r k hs (extra := extra) other _ _ _ _ _ _ _ stage spec z fit ready nN aN wN cap)
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨u,location,out,?_,?_,⟨_,cells n,go⟩,ok⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

#print axioms routed_output_reader
end Threshold.Layout.SumBank
