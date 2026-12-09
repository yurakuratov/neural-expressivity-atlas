import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionHandler
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedSumOutput

/-! Global dispatch for contribution OR gates. The same machine retains the
handlers for the terminal outputs of both sums. -/
namespace Threshold.Layout.ContributionRows
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width magnitudeWidth)
open ScoreWires (WidthRule headSpan)
open SharedDNF.UniformDNF.Controller.CounterMachine
open Regions (Region HeadPart)
open Dimensions (fields)

private def bodyPart : SumBank.Stage → HeadPart
  | .normalizer => .normalizerBody
  | .weighted => .weightedBody

def workspace (r : WidthRule) (extra : Nat := 0) := SumBank.work r+(work r+extra)
abbrev registers (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat := 0) := SumBank.registers r k hs (work r+extra)

def inside (r : WidthRule) (k : Nat) (hs : List Nat) {extra : Nat} (other : Region → Block (registers r k hs extra)) :
    Region → Block (registers r k hs extra)
  | e@(.head _ _ .normalizerBody) | e@(.head _ _ .weightedBody) =>
    branch r _ (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))) (other e)
  | e => other e

def machineWith (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat) (other : Region → Block (registers r k hs extra)) :=
  SumBank.routedReaderWith r k hs (extra := work r+extra) (inside r k hs (extra := extra) other)

abbrev machine (r : WidthRule) (k : Nat) (hs : List Nat) (other : Region → Block (registers r k hs)) :=
  machineWith r k hs 0 other

private theorem body_interval (r : WidthRule) (n base : Nat) (negate : Bool) (hs : r.bits n≠0)
    (copy tok : Fin n) (col : Fin (magnitudeWidth n (r.bits n)+1)) :
    let s := r.bits n
    let addr := gateAddr (branchBase negate n s base) n (width s) (magnitudeWidth n s+1) copy tok col
    base ≤ addr ∧ addr < base + (n*(FloatSumCircuit.circuit n s).size-n*width s) := by
  let s := r.bits n
  let loc := branchBase negate n s base
  let p := width s
  let w := magnitudeWidth n s+1
  let S := signSpan n s
  have total : n*(FloatSumCircuit.circuit n s).size = S+S+(n+n*p+(n*p+n*p)) := by
    rw [←Dimensions.sum_value (r := r) (n := n)]
    change n*(if r.bits n=0 then _ else _) = _
    rw [ite_eq_right hs]
    change n*(2*(Dimensions.signedBranchSize r).value (fields n)+(1+3*p))=_
    simp only [span_value,Nat.two_mul,show 3*p=p+(p+p) by omega,Nat.mul_add,Nat.mul_one]
    change S+S+(n+(n*p+(n*p+n*p)))=_; omega
  have span := branch_fits n s
  have ⟨lo,hi⟩ := gate_interval copy tok col p loc
  change loc+n*(n*p)+n*(n*2^p) ≤ gateAddr loc n p w copy tok col at lo
  change gateAddr loc n p w copy tok col < loc+n*(n*p)+n*(n*2^p)+n*(n*w) at hi
  change n*(n*p)+n*(n*2^p)+n*(n*w) ≤ S at span
  have bounds : base ≤ loc ∧ loc ≤ base+S := by cases negate <;> simp [loc,branchBase,S,signSpan]
  dsimp only; rw [total]
  change base ≤ gateAddr loc n p w copy tok col ∧ gateAddr loc n p w copy tok col < base+(S+S+(n+n*p+(n*p+n*p))-n*p)
  omega

private def counterBound (r : WidthRule) (k : Nat) (hs : List Nat) (n : Nat) :=
  let N := (envelope r k hs).bound (n+1)
  Regions.budget r k hs (Dimensions.rows r) n + Dimensions.totalBound (jobs r) N +
    (N+(FloatAccumulator.Contribution.query false).bound N+(FloatAccumulator.Contribution.query true).bound N)

private theorem counterBound_poly (r : WidthRule) (k : Nat) (hs : List Nat) : Polynomial (counterBound r k hs) := by
  let P := (envelope r k hs).bound_poly (.plus .variable (.constant 1))
  exact .plus (.plus (Regions.budget_poly ..) (Dimensions.jobs_bound_poly _ P))
    (.plus (.plus P ((FloatAccumulator.Contribution.query false).bound_poly P))
      ((FloatAccumulator.Contribution.query true).bound_poly P))

def ReadsContributions (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat)
    (prog : Block (registers r k hs extra)) (A : Nat) : Prop :=
  ∀ (xs : List Unit) (stage : SumBank.Stage) (negate : Bool)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (copy tok : Fin xs.length) (col : Fin (magnitudeWidth xs.length (r.bits xs.length)+1)) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ 2^width (r.bits xs.length) →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      let loc := branchBase negate n s base
      let addr := gateAddr loc n (width s) (magnitudeWidth n s+1) copy tok col
      ∃ u : Fin full.size, n*k+1+u.val=addr ∧ ∃ out,
        Steps (physicalStep prog.tableProgram) (Within (A*(n.log2+2)+2))
          (encode ((Regions.initial r k hs (workspace r extra) xs addr wanted).atPC (prog.table Fin.succ 0).entry))
          [] (encode ((Assign.store out).atPC 0)) ∧
        physicalStep prog.tableProgram (encode ((Assign.store out).atPC 0))=none ∧
        Regions.CounterRun A n prog (Regions.initial r k hs (workspace r extra) xs addr wanted) (Assign.store out) ∧
        ScoreWires.Result (Dimensions.lowView out) (netRow full u) wanted

/-- Unary length, absolute gate address and wire ordinal suffice. One program
covers both signs in either sum of every head of the fixed architecture. -/
theorem routed_contribution_reader (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat := 0) :
    ∃ A, ∀ other, ReadsContributions r k hs extra (machineWith r k hs extra other) A := by
  obtain ⟨A,cells⟩ := (counterBound_poly r k hs).log_bound
  refine ⟨A,?_⟩
  intro other xs stage negate φ op before L after head copy tok col wanted arch hsPos slot
  let n := xs.length
  let s := r.bits n
  let prior := SharedDNF.Transformer.circuit n φ op before
  let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let loc := branchBase negate n s base
  let addr := gateAddr loc n (width s) (magnitudeWidth n s+1) copy tok col
  let origin := firstTerm loc n (width s) copy tok
  let e := Region.head before.length head.val (bodyPart stage)
  obtain ⟨u,place,gate⟩ := full_row stage negate hsPos φ op before L after head copy tok col
  change n*k+1+u.val=addr at place
  have last : (Dimensions.prefixEnd r k hs).value (fields n)=n*k+1+full.size := by
    rw [Dimensions.prefix_value,←arch,←ScoreWires.prefix_size (n := n) φ op (before++L::after)]
  have valid : addr < (Dimensions.prefixEnd r k hs).value (fields n) := by
    rw [last,←place]; exact Nat.add_lt_add_left u.isLt _
  obtain ⟨a,b,split,org⟩ := Regions.head_interval r k n (before.map Layer.heads) L.heads (after.map Layer.heads) head (bodyPart stage)
  simp only [List.map_append,List.map_cons] at arch
  rw [arch,List.length_map] at split
  rw [←ScoreWires.prefix_size (n := n) φ op before] at org
  have regionBase : Regions.span r k n a=base := by
    rw [org]; cases stage <;> simp only [base,bodyPart,Regions.offset,SumBank.start,Nat.add_assoc] <;> rfl
  have bodySize : (Regions.size r k e).value (fields n)=n*(FloatSumCircuit.circuit n s).size-n*width s := by
    cases stage <;> exact Regions.stage_width ..
  have ⟨lo,hi⟩ := body_interval r n base negate hsPos copy tok col
  change base ≤ addr at lo
  change addr < base + _ at hi
  let N := (envelope r k hs).bound (n+1)
  let M := counterBound r k hs n
  have ⟨nN,addrN,wN,colN,sN,scaleN⟩ := numeric_bounds r k hs n addr wanted col valid slot
  have basic : N ≤ M := by dsimp only [M,counterBound,N]; omega
  have room : Dimensions.totalBound (jobs r) N ≤ M := by dsimp only [M,counterBound,N]; omega
  have startRoom : Regions.budget r k hs (Dimensions.rows r) n ≤ M := by dsimp only [M,counterBound]; omega
  have scanRoom (t : Nat) (ht : t<2^width s) : FloatAccumulator.Contribution.budget negate t s col ≤ M := by
    have sm := scaleN t ht
    have both := Nat.add_le_add sm ((FloatAccumulator.Contribution.query negate).bound_mono sm)
    apply Nat.le_trans both
    cases negate <;> dsimp only [M,counterBound] <;> omega
  have termEnd : origin+2^width s ≤ addr := terms_before_output copy tok _ _ loc col
  have tag := coordinates_correct r n base negate copy tok col
  let post (stop : Data (registers r k hs extra)) :=
    ∃ out, stop=Assign.store out ∧ ScoreWires.Result (Dimensions.lowView out) (netRow full u) wanted
  have allValid : addr<Regions.span r k n (Regions.table hs) := by
    rw [Dimensions.prefix_value,←Regions.table_span] at valid; exact valid
  have joined := Regions.dispatch_at (trace := []) r k hs (workspace r extra) (Dimensions.rows r) xs addr wanted a e b split
    (by rw [regionBase]; exact lo) (by rw [regionBase,bodySize]; exact hi) allValid (by rwa [Dimensions.rows_value]) startRoom post
    (SumBank.handlerWith r k hs (extra := work r+extra) (inside r k hs (extra := extra) other))
  obtain ⟨_,go,out,rfl,ok⟩ := joined (by
    intro z fit ready
    rw [regionBase] at ready
    have enough : work r ≤ Regions.scratch r k hs (workspace r extra) := Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))
    obtain ⟨out,go,ok⟩ := branch_run r _ enough (other e) n addr wanted base a.length negate col origin z fit ready
      nN addrN (Nat.le_trans lo addrN) room (Nat.le_trans wN basic) (Nat.le_trans termEnd (Nat.le_trans addrN basic))
      (Nat.le_trans colN basic) (Nat.le_trans sN basic) scanRoom tag
    exact ⟨_,by cases stage <;> exact go,out,rfl,gate ▸ ok⟩)
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨u,place,out,?_,?_,⟨_,cells n,go⟩,ok⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

theorem routed_sum_outputs (r : WidthRule) (k : Nat) (hs : List Nat) (extra : Nat := 0) :
    ∃ A, ∀ other, SumBank.ReadsOutputs r k hs (work r+extra) (machineWith r k hs extra other) A := by
  obtain ⟨A,outputs⟩ := SumBank.routed_output_reader r k hs (work r+extra)
  exact ⟨A,fun other => outputs (inside r k hs (extra := extra) other)⟩

#print axioms routed_sum_outputs
#print axioms routed_contribution_reader
end Threshold.Layout.ContributionRows
