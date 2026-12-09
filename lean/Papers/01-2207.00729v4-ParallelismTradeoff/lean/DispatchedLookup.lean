import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedEmbedding
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ActivationGateReader
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WeightGateReader

/-! A single dispatcher for the fixed architecture's local lookup banks.
The finite program selects the transducer from the region table; each
invocation starts with the saved binary length and the original address. -/
namespace Threshold.Layout.LocalBanks
open SharedDNF (Word)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (WidthRule)
open Dimensions (ScoreMachine fields lowView)
open Regions (Region)
open LookupWires (Bank)

inductive Stage where
  | score (layer head : Nat)
  | weight (layer head : Nat)
  | activation (layer heads : Nat)
  deriving DecidableEq, Repr

def Stage.region : Stage → Region
  | .score l i => .head l i .score
  | .weight l i => .head l i .weight
  | .activation l h => .activation l h

private def ofRegion : Region → Option Stage
  | .head l i .score => some (.score l i)
  | .head l i .weight => some (.weight l i)
  | .activation l h => some (.activation l h)
  | _ => none

private def scoreWiring : Shape RoutedLookup.PortField :=
  let n : Shape RoutedLookup.PortField := .var (.saved 0)
  let p : Shape RoutedLookup.PortField := .var (.saved 1)
  let prior : Shape RoutedLookup.PortField := .var (.saved 2)
  let x : Shape RoutedLookup.PortField := .var .raw
  let pair := Shape.bin .quotient x (p+p)
  let lane := Shape.bin .remainder x (p+p)
  let token := Shape.ifZero (.bin .minus p lane) (.bin .remainder pair n) (.bin .quotient pair n)
  .bin .plus (.bin .minus prior (n*p)) (p*token+.bin .remainder lane p)

private def scoreLayout (r : WidthRule) (k : Nat) (hs : List Nat) (i : Nat) : RoutedLookup.Layout :=
  let n : Dimensions.Formula := .var .length
  let p := Dimensions.stateWidth r
  let prior := Dimensions.prefixEnd r k hs
  { copies := n*n, bits := p+p, outputs := p, origin := prior+.lit i*Dimensions.headSize r,
    aux := fun j => match j.val with | 0 => n | 1 => p | _ => prior, wire := scoreWiring }

def layout (r : WidthRule) (k : Nat) (hs : List Nat) : Stage → RoutedLookup.Layout
  | .score l i => scoreLayout r k (hs.take l) i
  | .weight l i => Weight.layout r k (hs.take l) i
  | .activation l h => Activation.layout r k (hs.take l) h

def rows (r : WidthRule) : Stage → Dimensions.Formula
  | .score _ _ => (Dimensions.rows r).pow 2
  | .weight _ _ => Weight.rows r
  | .activation _ h => Activation.rows r h

def stages (hs : List Nat) := (Regions.table hs).filterMap ofRegion

private def need (r : WidthRule) (k : Nat) (hs : List Nat) (t : Stage) :=
  RoutedLookup.scratch (layout r k hs t)+6

def work (r : WidthRule) (k : Nat) (hs : List Nat) := ((stages hs).map (need r k hs)).sum

private theorem sum_mem (f : α → Nat) (xs : List α) (h : j ∈ xs) : f j ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with e|h
    · subst j; exact Nat.le_add_right ..
    · exact Nat.le_trans (ih h) (Nat.le_add_left ..)

def space (r : WidthRule) (k : Nat) (hs : List Nat) (reserve : Nat := 0) :=
  ContributionRows.workspace r (EmbeddingReader.work r k+(work r k hs+reserve))

abbrev registers (r : WidthRule) (k : Nat) (hs : List Nat) (reserve : Nat := 0) :=
  EmbeddingReader.registers r k hs (work r k hs+reserve)

theorem capacity (r : WidthRule) (k : Nat) (hs : List Nat) (reserve : Nat) :
    work r k hs+reserve ≤ Regions.scratch r k hs (space r k hs reserve) :=
  Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)))

private theorem lookupCapacity (r : WidthRule) (k : Nat) (hs : List Nat) (reserve : Nat) :
    work r k hs ≤ Regions.scratch r k hs (space r k hs reserve) :=
  Nat.le_trans (Nat.le_add_right ..) (capacity ..)

def handler (r : WidthRule) (k : Nat) (hs : List Nat) (transducers : Stage → ScoreMachine) {reserve : Nat}
    (other : Region → Block (registers r k hs reserve)) (e : Region) : Block (registers r k hs reserve) :=
  match ofRegion e with
  | none => other e
  | some t =>
    if h : t ∈ stages hs then
      let b := layout r k hs t
      let δ := transducers t
      let room := Nat.le_trans (sum_mem _ _ h : need r k hs t ≤ work r k hs) (lookupCapacity r k hs reserve)
      SavedGateCall.adapter (RoutedLookup.scratch b) _ room (RoutedLookup.machine b δ.step δ.entry).fromLength
    else other e

def machineWith (r : WidthRule) (k : Nat) (hs : List Nat) (reserve : Nat) (embedding : ScoreMachine) (transducers : Stage → ScoreMachine)
    (other : Region → Block (registers r k hs reserve)) := EmbeddingReader.combinedWith r k hs (work r k hs+reserve)
      embedding.step embedding.entry (handler r k hs transducers (reserve := reserve) other)

abbrev machine (r : WidthRule) (k : Nat) (hs : List Nat) (embedding : ScoreMachine) (transducers : Stage → ScoreMachine)
    (other : Region → Block (registers r k hs)) := machineWith r k hs 0 embedding transducers other

private def budget (r : WidthRule) (k : Nat) (hs : List Nat) (δ : Stage → ScoreMachine) (L : Nat) (t : Stage) (n : Nat) :=
  Regions.budget r k hs (rows r t) n+RoutedLookup.budget (layout r k hs t) (rows r t) L (δ t).states n

private theorem total_poly (r : WidthRule) (k : Nat) (hs : List Nat) (δ : Stage → ScoreMachine) (L : Nat) (ts : List Stage) :
    Polynomial (fun n => (ts.map (fun t => budget r k hs δ L t n)).sum) := by
  induction ts with
  | nil => exact .constant 0
  | cons t ts ih => exact .plus (.plus (Regions.budget_poly ..) (RoutedLookup.budget_poly ..)) ih

private theorem ord_bound (bits : Nat) : lookupArity bits=2^bits := by
  have h := Nat.lt_two_pow_self (n := bits)
  have p := Nat.two_pow_pos bits
  unfold lookupArity; omega

def Reads (r : WidthRule) (k : Nat) (hs : List Nat) {reserve : Nat} (prog : Block (registers r k hs reserve))
    (xs : List Unit) (addr wanted A : Nat) (gate : Row) : Prop :=
  let init := Regions.initial r k hs (space r k hs reserve) xs addr wanted
  ∃ out, Steps (physicalStep prog.tableProgram) (Within (A*(xs.length.log2+2)+2))
    (encode (init.atPC (prog.table Fin.succ 0).entry)) [] (encode ((Assign.store out).atPC 0)) ∧
    physicalStep prog.tableProgram (encode ((Assign.store out).atPC 0))=none ∧
    Regions.CounterRun A xs.length prog init (Assign.store out) ∧
    ScoreWires.Result (lowView out) gate wanted

theorem read_bank (r : WidthRule) (k : Nat) (hs : List Nat) (δ : Stage → ScoreMachine) (L : Nat) (reserve : Nat := 0) :
    ∃ A, ∀ (embedding : ScoreMachine) (other : Region → Block (registers r k hs reserve)) (t : Stage) (xs : List Unit)
      (pre post : List Region) (copies bits outputs : Nat) (f : Word bits → Word outputs)
      (g : Fin (Bank copies f).size) (wanted : Nat),
      let n := xs.length
      let b := layout r k hs t
      let v := fields n
      Regions.table hs=pre++t.region::post → Regions.span r k n pre=b.origin.value v →
      (Regions.size r k t.region).value v=(Bank copies f).size →
      b.copies.value v=copies → b.bits.value v=bits → b.outputs.value v=outputs → (rows r t).value v=2^bits →
      wanted ≤ lookupArity bits → (∀ x, Answers (δ t).step (L*(bits+1)) (δ t).entry x (List.ofFn (f x))) →
      Reads (reserve := reserve) r k hs (machineWith r k hs reserve embedding δ other) xs (b.origin.value v+g.val) wanted A
        (row (Bank copies f) (b.origin.value v) (RoutedLookup.wire b n) g) := by
  obtain ⟨A,cells⟩ := (total_poly r k hs δ L (stages hs)).log_bound
  refine ⟨A,?_⟩
  intro embedding other t xs pre post copies bits outputs f g wanted
  dsimp only
  intro split base size reps wi outs nr ord computes
  let n := xs.length
  let b := layout r k hs t
  let origin := b.origin.value (fields n)
  let addr := origin+g.val
  let gate := row (Bank copies f) origin (RoutedLookup.wire b n) g
  let M := ((stages hs).map (fun j => budget r k hs δ L j n)).sum
  have reg : t.region ∈ Regions.table hs := by rw [split]; simp
  have idt : ofRegion t.region=some t := by cases t <;> rfl
  have active : t ∈ stages hs := List.mem_filterMap.mpr ⟨t.region,reg,idt⟩
  have enough := sum_mem (fun j => budget r k hs δ L j n) _ active
  change Regions.budget r k hs (rows r t) n+RoutedLookup.budget b (rows r t) L (δ t).states n ≤ M at enough
  have lo : Regions.span r k n pre ≤ addr := by rw [base]; exact Nat.le_add_right ..
  have hi : addr < Regions.span r k n pre+(Regions.size r k t.region).value (fields n) := by
    rw [base,size]; exact Nat.add_lt_add_left g.isLt _
  have valid : addr < Regions.span r k n (Regions.table hs) := by
    rw [split,Regions.span_append,Regions.span_cons]; omega
  let handles := SumBank.handlerWith r k hs
    (ContributionRows.inside r k hs (EmbeddingReader.handler r k hs embedding.step embedding.entry (handler r k hs δ (reserve := reserve) other)))
  let ok (d : Data (registers r k hs reserve)) := ∃ out, d=Assign.store out ∧ ScoreWires.Result (lowView out) gate wanted
  have call := Regions.dispatch_at (trace := []) r k hs (space r k hs reserve) (rows r t) xs addr wanted pre t.region post split
    lo hi valid (by rw [nr,←ord_bound]; exact ord) (M := M) (Nat.le_trans (Nat.le_add_right ..) enough) ok handles
  obtain ⟨_,go,out,rfl,fields⟩ := call (by
    intro z fit ready
    obtain ⟨res,exec,_,fields⟩ := RoutedLookup.reader_from_length b (rows r t) L (δ t).step (δ t).entry n f g wanted
      reps wi outs nr ord computes []
    have run := exec.mono (by omega : RoutedLookup.budget b (rows r t) L (δ t).states n ≤ M)
    have outSpec : ScoreWires.Result (Dimensions.results (Assign.store res)) gate wanted :=
      ⟨(Assign.store_reg ..).trans fields.1,(Assign.store_reg ..).trans fields.2.1,
        (Assign.store_reg ..).trans fields.2.2.1,fun j h => (Assign.store_reg ..).trans (fields.2.2.2 j h)⟩
    have room := Nat.le_trans (sum_mem _ _ active : need r k hs t ≤ work r k hs) (lookupCapacity r k hs reserve)
    obtain ⟨out,step,result⟩ := SavedGateCall.adapter_run _ _ room _ z fit ready run outSpec
    have h : handler r k hs δ (reserve := reserve) other t.region = SavedGateCall.adapter _ _ room
        (RoutedLookup.machine b (δ t).step (δ t).entry).fromLength := by
      unfold handler; rw [idt]; simp only [dite_eq_left active]; rfl
    refine ⟨_,?_,out,rfl,result⟩
    change Exec M (handles t.region) _ [] _
    have eq : handles t.region=handler r k hs δ (reserve := reserve) other t.region := by cases t <;> rfl
    rw [eq,h]; exact step)
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨out,?_,?_,⟨_,cells n,go⟩,fields⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h i => Nat.le_trans (h i) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt


open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open ScoreWires (headSpan)

private theorem take_prefix {before : List (Layer s)} {layer : Layer s} {after : List (Layer s)}
    (profile : (before++layer::after).map Layer.heads=hs) : hs.take before.length=before.map Layer.heads := by
  rw [←profile,List.map_append,show before.length=(before.map Layer.heads).length by simp,List.take_left]

theorem dispatched_weights (r : WidthRule) (k : Nat) (hs : List Nat) (δ : Stage → ScoreMachine) (L : Nat) (reserve : Nat := 0) :
    ∃ A, ∀ (embedding : ScoreMachine) (other : Region → Block (registers r k hs reserve)) (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (i : Fin layer.heads) (g : Fin (Weight.Bank xs.length op).size) (wanted : Nat),
      (before++layer::after).map Layer.heads=hs →
      let n := xs.length
      let s := r.bits n
      let p := width s
      let fn := δ (.weight before.length i.val)
      wanted ≤ lookupArity (p+(p+p)) →
      (∀ x, Answers fn.step (L*((p+(p+p))+1)) fn.entry x (List.ofFn (SharedDNF.AttentionHead.weight op x))) →
      let prior := n*k+1+(SharedDNF.Transformer.circuit n φ op before).size
      let base := prior+i.val*headSpan n s+Weight.scoreSize n p+n*(FloatSumCircuit.circuit n s).size
      let full := SharedDNF.Transformer.circuit n φ op (before++layer::after)
      ∃ u : Fin full.size, n*k+1+u.val=base+g.val ∧ Reads (reserve := reserve) r k hs (machineWith r k hs reserve embedding δ other)
        xs (base+g.val) wanted A (netRow full u) := by
  obtain ⟨A,read⟩ := read_bank r k hs δ L reserve
  refine ⟨A,?_⟩
  intro embedding other xs φ op before layer after i g wanted profile
  dsimp only
  intro ord computes
  let n := xs.length
  let s := r.bits n
  let p := width s
  let t := Stage.weight before.length i.val
  let b := layout r k hs t
  let prior := n*k+1+(SharedDNF.Transformer.circuit n φ op before).size
  let scoreEnd := prior+i.val*headSpan n s+Weight.scoreSize n p
  let base := scoreEnd+n*(FloatSumCircuit.circuit n s).size
  have priorEq : n*k+1+ScoreWires.prefixSize k n s (hs.take before.length)=prior := by
    rw [take_prefix profile,←ScoreWires.prefix_size (n := n) φ op]
  have origin : b.origin.value (fields n)=base := by dsimp only [b,t,layout]; rw [Weight.origin_value,priorEq]
  have ⟨pre,post,split,start⟩ := Regions.head_interval r k n (before.map Layer.heads) layer.heads (after.map Layer.heads) i .weight
  have profile' := profile
  simp only [List.map_append,List.map_cons] at profile'
  rw [profile',List.length_map] at split
  have loc : Regions.span r k n pre=b.origin.value (fields n) := by
    rw [start,←ScoreWires.prefix_size (n := n) φ op before,origin]; simp only [base,scoreEnd,prior,p,s,Regions.offset,Nat.add_assoc]
  have size : (Regions.size r k t.region).value (fields n)=(Weight.Bank n op).size := by
    rw [Net.ofDNF_size,SharedDNF.Embedding.circuit_size]; exact Regions.stage_width r n k before.length i.val .weight
  have nr : (rows r t).value (fields n)=2^(p+(p+p)) := by
    change ((Dimensions.rows r).pow 3).value (fields n)=_
    rw [Shape.value_pow,Dimensions.rows_value,←Nat.pow_mul]; congr 1; change p*3=p+(p+p); omega
  obtain ⟨u,num,gate⟩ := Weight.full_row φ op before layer after i g
  have wires (x : Fin ((n*n)*(p+(p+p)))) : RoutedLookup.wire b n x=Weight.source n p prior scoreEnd base x.val := by
    dsimp only [b,t,layout]; rw [Weight.wire_value,priorEq]
  have ans := read embedding other t xs pre post (n*n) (p+(p+p)) p (SharedDNF.AttentionHead.weight op) g wanted
    split loc size rfl rfl rfl nr ord computes
  change Reads (reserve := reserve) _ _ _ _ _ (b.origin.value (fields n)+_) _ _ (row _ (b.origin.value (fields n)) (RoutedLookup.wire b n) g) at ans
  rw [funext wires,origin,←gate] at ans
  exact ⟨u,num,ans⟩

theorem dispatched_activations (r : WidthRule) (k : Nat) (hs : List Nat) (δ : Stage → ScoreMachine) (L : Nat) (reserve : Nat := 0) :
    ∃ A, ∀ (embedding : ScoreMachine) (other : Region → Block (registers r k hs reserve)) (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (g : Fin (Activation.Bank xs.length layer).size) (wanted : Nat),
      (before++layer::after).map Layer.heads=hs →
      let n := xs.length
      let s := r.bits n
      let p := width s
      let fn := δ (.activation before.length layer.heads)
      wanted ≤ lookupArity ((layer.heads+1)*p) →
      (∀ x, Answers fn.step (L*((layer.heads+1)*p+1)) fn.entry x (List.ofFn (layer.activation x))) →
      let base := n*k+1+(SharedDNF.Transformer.circuit n φ op before).size+layer.heads*headSpan n s
      let full := SharedDNF.Transformer.circuit n φ op (before++layer::after)
      ∃ u : Fin full.size, n*k+1+u.val=base+g.val ∧ Reads (reserve := reserve) r k hs (machineWith r k hs reserve embedding δ other)
        xs (base+g.val) wanted A (netRow full u) := by
  obtain ⟨A,read⟩ := read_bank r k hs δ L reserve
  refine ⟨A,?_⟩
  intro embedding other xs φ op before layer after g wanted profile
  dsimp only
  intro ord computes
  let n := xs.length
  let s := r.bits n
  let p := width s
  let t := Stage.activation before.length layer.heads
  let b := layout r k hs t
  let prior := n*k+1+(SharedDNF.Transformer.circuit n φ op before).size
  let base := prior+layer.heads*headSpan n s
  have priorEq : n*k+1+ScoreWires.prefixSize k n s (hs.take before.length)=prior := by
    rw [take_prefix profile,←ScoreWires.prefix_size (n := n) φ op]
  have origin : b.origin.value (fields n)=base := by dsimp only [b,t,layout]; rw [Activation.origin_value,priorEq]
  have ⟨pre,post,split,start⟩ := Regions.activation_interval r k n (before.map Layer.heads) layer.heads (after.map Layer.heads)
  have profile' := profile
  simp only [List.map_append,List.map_cons] at profile'
  rw [profile',List.length_map] at split
  have loc : Regions.span r k n pre=b.origin.value (fields n) := by
    rw [start,←ScoreWires.prefix_size (n := n) φ op before,origin]
  have nr : (rows r t).value (fields n)=2^((layer.heads+1)*p) := by
    change ((Dimensions.rows r).pow (layer.heads+1)).value (fields n)=_
    rw [Shape.value_pow,Dimensions.rows_value,←Nat.pow_mul,Nat.mul_comm (width (r.bits n))]
  have size : (Regions.size r k t.region).value (fields n)=(Activation.Bank n layer).size := by
    rw [Net.ofDNF_size,SharedDNF.Embedding.circuit_size]
    simp only [t,Stage.region,Regions.size,Shape.value_add,Shape.value_mul,Shape.value_lit,Shape.value_var,
      Dimensions.stateWidth_value,Dimensions.fields]
    rw [←nr]; rfl
  obtain ⟨u,num,gate⟩ := Activation.full_row φ op before layer after g
  have wires (x : Fin (n*((layer.heads+1)*p))) : RoutedLookup.wire b n x=Activation.source n p layer.heads prior (headSpan n s) x.val := by
    dsimp only [b,t,layout]; rw [Activation.wire_value,priorEq]
  have ans := read embedding other t xs pre post n ((layer.heads+1)*p) p layer.activation g wanted
    split loc size rfl rfl rfl nr ord computes
  change Reads (reserve := reserve) _ _ _ _ _ (b.origin.value (fields n)+_) _ _ (row _ (b.origin.value (fields n)) (RoutedLookup.wire b n) g) at ans
  rw [funext wires,origin,←gate] at ans
  exact ⟨u,num,ans⟩

private theorem score_wire (r : WidthRule) (k : Nat) (hs : List Nat) (head n : Nat)
    (x : Fin ((n*n)*(width (r.bits n)+width (r.bits n)))) :
    let p := width (r.bits n)
    let prior := n*k+1+ScoreWires.prefixSize k n (r.bits n) hs
    RoutedLookup.wire (scoreLayout r k hs head) n x = prior-n*p+(SharedDNF.AttentionScores.stateWire x).val := by
  rw [←ScoreWires.stateIndex_correct]
  let p := width (r.bits n)
  let prior := n*k+1+ScoreWires.prefixSize k n (r.bits n) hs
  let v := RoutedLookup.portValue (scoreLayout r k hs head) n x.val
  have vn : v (.saved 0)=n := rfl
  have vp : v (.saved 1)=p := Dimensions.stateWidth_value ..
  have vb : v (.saved 2)=prior := Dimensions.prefix_value ..
  change scoreWiring.value v=prior-n*p+ScoreWires.stateIndex n p x.val
  simp only [scoreWiring,Shape.value,Assign.Operation.value,SharedDNF.UniformDNF.Controller.Op.apply,
    vn,vp,vb,show v .raw=x.val from rfl,ScoreWires.stateIndex]
  by_cases h : x.val%(p+p)<p
  · simp [h, Nat.ne_of_gt (Nat.sub_pos_of_lt h)]
  · simp [h, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

set_option maxHeartbeats 2000000 in
theorem dispatched_scores (r : WidthRule) (k : Nat) (hs : List Nat) (δ : Stage → ScoreMachine) (L : Nat) (reserve : Nat := 0) :
    ∃ A, ∀ (embedding : ScoreMachine) (other : Region → Block (registers r k hs reserve)) (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (i : Fin layer.heads) (g : Fin (ScoreWires.ScoreNet xs.length (layer.score i)).size) (wanted : Nat),
      (before++layer::after).map Layer.heads=hs →
      let n := xs.length
      let s := r.bits n
      let p := width s
      let fn := δ (.score before.length i.val)
      wanted ≤ lookupArity (p+p) →
      (∀ x, Answers fn.step (L*((p+p)+1)) fn.entry x (List.ofFn (SharedDNF.AttentionScores.lookup (layer.score i) x))) →
      let base := n*k+1+(SharedDNF.Transformer.circuit n φ op before).size+i.val*headSpan n s
      let full := SharedDNF.Transformer.circuit n φ op (before++layer::after)
      ∃ u : Fin full.size, n*k+1+u.val=base+g.val ∧ Reads (reserve := reserve) r k hs (machineWith r k hs reserve embedding δ other)
        xs (base+g.val) wanted A (netRow full u) := by
  obtain ⟨A,read⟩ := read_bank r k hs δ L reserve
  refine ⟨A,?_⟩
  intro embedding other xs φ op before layer after i g wanted profile
  dsimp only
  intro ord computes
  let n := xs.length
  let s := r.bits n
  let p := width s
  let t := Stage.score before.length i.val
  let b := layout r k hs t
  let C := SharedDNF.Transformer.circuit n φ op before
  let prior := n*k+1+C.size
  let base := prior+i.val*headSpan n s
  let f := SharedDNF.AttentionScores.lookup (layer.score i)
  have priorEq : n*k+1+ScoreWires.prefixSize k n s (hs.take before.length)=prior := by
    rw [take_prefix profile,←ScoreWires.prefix_size (n := n) φ op]
  have origin : b.origin.value (fields n)=base := by
    change (Dimensions.prefixEnd r k (hs.take before.length)+Shape.lit i.val*Dimensions.headSize r).value _=_
    simp only [Shape.value_add,Shape.value_mul,Shape.value_lit,Dimensions.head_value,Dimensions.prefix_value]
    exact congrArg (·+i.val*headSpan n s) priorEq
  have ⟨pre,post,split,start⟩ := Regions.head_interval r k n (before.map Layer.heads) layer.heads (after.map Layer.heads) i .score
  have profile' := profile
  simp only [List.map_append,List.map_cons] at profile'
  rw [profile',List.length_map] at split
  have loc : Regions.span r k n pre=b.origin.value (fields n) := by
    rw [start,←ScoreWires.prefix_size (n := n) φ op before,origin]; simp only [Regions.offset,Nat.add_zero]; rfl
  have size : (Regions.size r k t.region).value (fields n)=(Bank (n*n) f).size := by
    rw [Net.ofDNF_size,SharedDNF.Embedding.circuit_size]; exact Regions.stage_width r n k before.length i.val .score
  have nr : (rows r t).value (fields n)=2^(p+p) := by
    change ((Dimensions.rows r).pow 2).value (fields n)=_
    rw [Shape.value_pow,Dimensions.rows_value,←Nat.pow_mul,Nat.mul_two]
  obtain ⟨j,offset,head⟩ := ScoreWires.head_score_row (n := n) op (layer.score i) g
  obtain ⟨u,num,whole⟩ := ScoreWires.whole_head_row φ op before layer after i j
  have wire (x : Fin ((n*n)*(p+p))) : RoutedLookup.wire b n x=output C (n*k+1) Fin.val (SharedDNF.AttentionScores.stateWire x) := by
    dsimp only [b,t,layout]; rw [score_wire,priorEq,(ScoreWires.transformer_tail φ op before (n*k+1) Fin.val).2]
  let raw := SharedDNF.Embedding.circuit (n*n) (fun w _ => f w)
  have eq := rewire_row raw SharedDNF.AttentionScores.stateWire base (output C (n*k+1) Fin.val) g
  have gate : row (Bank (n*n) f) base (RoutedLookup.wire b n) g=netRow (SharedDNF.Transformer.circuit n φ op (before++layer::after)) u := by
    rw [whole,head,funext wire]; exact eq
  have ans := read embedding other t xs pre post (n*n) (p+p) p f g wanted split loc size rfl rfl rfl nr ord computes
  change Reads (reserve := reserve) r k hs _ xs (b.origin.value (fields n)+g.val) wanted A
    (row (Bank (n*n) f) (b.origin.value (fields n)) (RoutedLookup.wire b n) g) at ans
  rw [origin,gate] at ans
  exact ⟨u,num.trans (congrArg (base+·) offset),ans⟩

/-- The same program accepts the embedding gates, all terminal sum outputs
and all positive-precision contribution OR gates. -/
theorem earlier_regions (r : WidthRule) (k : Nat) (hs : List Nat) (embedding : ScoreMachine)
    (δ : Stage → ScoreMachine) (L : Nat) (reserve : Nat := 0) : ∃ A B C, ∀ other,
    let prog := machineWith r k hs reserve embedding δ other
    let extra := work r k hs+reserve
    EmbeddingReader.ReadsEmbedding r k hs extra L embedding.step embedding.entry prog A ∧
    ContributionRows.ReadsContributions r k hs (EmbeddingReader.work r k+extra) prog B ∧
    SumBank.ReadsOutputs r k hs (ContributionRows.work r+(EmbeddingReader.work r k+extra)) prog C := by
  obtain ⟨A,embed⟩ := EmbeddingReader.dispatched_embedding r k hs L embedding.step embedding.entry (work r k hs+reserve)
  obtain ⟨B,C,sums⟩ := EmbeddingReader.combined_sums r k hs embedding.step embedding.entry (work r k hs+reserve)
  exact ⟨A,B,C,fun other => ⟨embed (handler r k hs δ (reserve := reserve) other),sums (handler r k hs δ (reserve := reserve) other)⟩⟩

#print axioms dispatched_scores
#print axioms dispatched_weights
#print axioms dispatched_activations
#print axioms earlier_regions
end Threshold.Layout.LocalBanks
