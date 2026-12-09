import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedLookup
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionLiteralReader

/-! A formula handler for internal arithmetic gates. Calls reach it after
the signed-contribution OR scans. A formula is required to describe the
actual row on every address for which its answer is claimed. -/
namespace Threshold.Layout.ArithmeticReader
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.UniformDNF.Controller.CounterMachine
open Dimensions (fields low lowView ScoreMachine)
open Regions (Region)
open FormulaReader (Description)
open FloatAccumulator (width magnitudeWidth)
open ScoreWires (WidthRule headSpan)
open ContributionRows (branchBase gateAddr)
open ContributionRows.Literals (bodyPart)

private def space (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) :=
  Regions.scratch r k hs (LocalBanks.space r k hs (FormulaReader.scratch d))

abbrev registers (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) :=
  LocalBanks.registers r k hs (FormulaReader.scratch d)

private theorem room (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) :
    FormulaReader.scratch d ≤ space r k hs d :=
  Nat.le_trans (Nat.le_add_left ..) (LocalBanks.capacity ..)

def handler (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description)
    (other : Region → Block (registers r k hs d)) : Region → Block (registers r k hs d)
  | .head _ _ .normalizerBody | .head _ _ .weightedBody => FormulaReader.branch d _ (room ..)
  | e => other e

def machine (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (embedding : ScoreMachine)
    (δ : LocalBanks.Stage → ScoreMachine) (other : Region → Block (registers r k hs d)) :=
  LocalBanks.machineWith r k hs (FormulaReader.scratch d) embedding δ (handler r k hs d other)

private def scale (r : WidthRule) (k : Nat) (hs : List Nat) (cap : Dimensions.Formula) (n : Nat) :=
  n+1+(Dimensions.prefixEnd r k hs).bound (n+1)+cap.bound (n+1)

private def budget (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (cap : Dimensions.Formula) (n : Nat) :=
  let N := scale r k hs cap n
  Regions.budget r k hs cap n+Dimensions.totalBound (ContributionRows.jobs r) N+Dimensions.totalBound (FormulaReader.jobs d) N

private theorem budget_poly (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (cap : Dimensions.Formula) :
    Polynomial (budget r k hs d cap) := by
  let x := Polynomial.plus .variable (.constant 1)
  have N : Polynomial (scale r k hs cap) := .plus (.plus x ((Dimensions.prefixEnd r k hs).bound_poly x)) (cap.bound_poly x)
  exact .plus (.plus (Regions.budget_poly ..) (Dimensions.jobs_bound_poly _ N)) (Dimensions.jobs_bound_poly _ N)

/-- A common physical execution theorem for new internal sum rows. The
per-row obligations are its interval, its formula, and disjointness from
the contribution ORs, which an earlier handler already implements. -/
theorem reads_body (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (cap : Dimensions.Formula) :
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (other : Region → Block (registers r k hs d))
      (xs : List Unit) (addr wanted layer head : Nat) (stage : SumBank.Stage) (pre post : List Region) (gate : Row),
      let n := xs.length
      let base := Regions.span r k n pre
      let e := Region.head layer head (bodyPart stage)
      Regions.table hs=pre++e::post → base ≤ addr → addr<base+(Regions.size r k e).value (fields n) →
      wanted ≤ cap.value (fields n) → FormulaReader.Describes d n addr wanted gate →
      (¬ ∃ (neg : Bool) (copy tok : Fin n) (col : Fin (magnitudeWidth n (r.bits n)+1)),
        addr=gateAddr (branchBase neg n (r.bits n) base) n (width (r.bits n)) (magnitudeWidth n (r.bits n)+1) copy tok col) →
      LocalBanks.Reads (reserve := FormulaReader.scratch d) r k hs (machine r k hs d embedding δ other) xs addr wanted A gate := by
  obtain ⟨A,cells⟩ := (budget_poly r k hs d cap).log_bound
  refine ⟨A,?_⟩
  intro embedding δ other xs addr wanted layer head stage pre post gate
  dsimp only
  intro split lo hi slot spec miss
  let n := xs.length
  let e := Region.head layer head (bodyPart stage)
  let base := Regions.span r k n pre
  let N := scale r k hs cap n
  let M := budget r k hs d cap n
  let a := space r k hs d
  let extra := FormulaReader.scratch d
  have valid : addr<Regions.span r k n (Regions.table hs) := by rw [split,Regions.span_append,Regions.span_cons]; dsimp only [n]; omega
  have addrN : addr ≤ N := by
    have total := (Dimensions.prefixEnd r k hs).value_le (Dimensions.fields_bound (n := n))
    rw [Dimensions.prefix_value,←Regions.table_span] at total
    dsimp only [N,scale]; omega
  have wantN : wanted ≤ N := by
    have bound := cap.value_le (Dimensions.fields_bound (n := n))
    dsimp only [N,scale]; change wanted ≤ cap.value (fields n) at slot; omega
  have nN : n+1 ≤ N := by dsimp only [N,scale]; omega
  have initM : Regions.budget r k hs cap n ≤ M := by dsimp only [M,budget]; omega
  have scanM : Dimensions.totalBound (ContributionRows.jobs r) N ≤ M := by dsimp only [M,budget,N]; omega
  have calcM : Dimensions.totalBound (FormulaReader.jobs d) N ≤ M := Nat.le_add_left ..
  let last := handler r k hs d other
  let locals := LocalBanks.handler r k hs δ (reserve := extra) last
  let embedded := EmbeddingReader.handler r k hs embedding.step embedding.entry locals
  let joined := SumBank.handlerWith r k hs (ContributionRows.inside r k hs embedded)
  let done (q : Data (registers r k hs d)) := ∃ out, q=Assign.store out ∧ ScoreWires.Result (lowView out) gate wanted
  have route := Regions.dispatch_at (trace := []) r k hs (LocalBanks.space r k hs extra) cap xs addr wanted pre e post split
    lo hi valid slot initM done joined
  obtain ⟨_,go,out,rfl,ok⟩ := route (by
    intro z fit ready
    have enough : ContributionRows.work r ≤ a := Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))
    have step := ContributionRows.fallback_run (trace := []) r a enough (FormulaReader.branch d a (room r k hs d)) z fit ready
      nN addrN (Nat.le_trans lo addrN) scanM miss done
    have ⟨out,exec,ok⟩ := step (by
      intro clean fit view
      obtain ⟨out,exec,ok⟩ := FormulaReader.branch_run d a (room r k hs d) clean fit view nN addrN wantN calcM spec
      have zero : (Assign.store clean).regs (Assign.reg (low a 16))=0 :=
        (Assign.store_reg ..).trans (congrArg (fun s : Data 32 => s.regs 16) view)
      rw [←zero,write_current] at exec
      exact ⟨_,exec,out,rfl,ok⟩)
    exact ⟨out,by cases stage <;> exact exec,ok⟩)
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨out,?_,?_,⟨_,cells n,go⟩,ok⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

/-- The identical program answers the literal gates of both sign branches
in both sums across the whole stack, under the normal unary query protocol. -/
theorem dispatched_literals (r : WidthRule) (k : Nat) (hs : List Nat) :
    let d := ContributionRows.Literals.description r (ContributionRows.Literals.regionStart r k hs)
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (other : Region → Block (registers r k hs d))
      (xs : List Unit) (stage : SumBank.Stage) (neg : Bool)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (gate : ContributionRows.LiteralGate xs.length (width (r.bits xs.length))) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ width (r.bits xs.length) →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      let addr := branchBase neg n s base+gate.index
      ∃ u : Fin full.size, n*k+1+u.val=addr ∧ LocalBanks.Reads (reserve := FormulaReader.scratch d)
        r k hs (machine r k hs d embedding δ other) xs addr wanted A (netRow full u) := by
  obtain ⟨A,read⟩ := reads_body r k hs (ContributionRows.Literals.description r (ContributionRows.Literals.regionStart r k hs))
    (Dimensions.stateWidth r)
  refine ⟨A,?_⟩
  intro embedding δ other xs stage neg φ op before L after head gate wanted arch pos slot
  let n := xs.length
  let s := r.bits n
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let addr := branchBase neg n s base+gate.index
  obtain ⟨u,loc,spec,pre,post,split,org,hi⟩ := ContributionRows.Literals.in_stack r k hs n wanted stage neg φ op before L after head gate arch pos
  have lo := (ContributionRows.Literals.literal_in_body r n base pos neg gate).1
  exact ⟨u,loc,read embedding δ other xs addr wanted before.length head.val stage pre post _ split (org ▸ lo)
    (org ▸ hi) (by rwa [Dimensions.stateWidth_value]) spec (org ▸ ContributionRows.Literals.literal_misses_or n s base neg gate)⟩

#print axioms dispatched_literals
end Threshold.Layout.ArithmeticReader
