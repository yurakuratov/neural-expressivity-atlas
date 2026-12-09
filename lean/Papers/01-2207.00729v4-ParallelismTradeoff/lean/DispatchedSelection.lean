import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumSelectionReader

/-! The sum-body handler for contribution literals and the final sign selector.
The OR scans and terminal output handlers take precedence in the dispatcher. -/
namespace Threshold.Layout.SumSelection
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.UniformDNF.Controller.CounterMachine (Block)
open ScoreWires (WidthRule headSpan)
open Dimensions (fields ScoreMachine)
open Regions (Region)
open FloatAccumulator (width magnitudeWidth)
open ContributionRows (LiteralGate signSpan branchBase gateAddr)
open ContributionRows.Literals (regionStart bodyPart)

theorem Internal.index_lt (g : Internal n p) : g.index < n+n*p+n*p := by
  cases g with
  | invert c => exact Nat.lt_of_lt_of_le c.isLt (by omega)
  | candidate ng c b =>
    have lt := (address c b).isLt
    cases ng <;> simp only [Internal.index,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Each ordinal between the signed branches and the output ORs has a gate. -/
theorem Internal.index_surjective (j : Fin (n+n*p+n*p)) : ∃ g : Internal n p, g.index=j.val := by
  by_cases first : j.val<n
  · exact ⟨.invert ⟨_,first⟩,rfl⟩
  have flat (x : Fin (n*p)) : (address (block x) (offset x)).val=x.val := by
    exact Nat.div_add_mod x.val p
  have bound := j.isLt
  by_cases pos : j.val<n+n*p
  · let x : Fin (n*p) := ⟨j.val-n,by omega⟩
    refine ⟨.candidate false (block x) (offset x),?_⟩
    simp only [Internal.index,Bool.false_eq_true,ite_false,Nat.add_zero,flat,x]
    omega
  · let x : Fin (n*p) := ⟨j.val-(n+n*p),by omega⟩
    refine ⟨.candidate true (block x) (offset x),?_⟩
    simp only [Internal.index,ite_true,flat,x]
    omega

theorem body_size (r : WidthRule) (n : Nat) (pos : r.bits n≠0) :
    let s := r.bits n
    let p := width s
    n*(FloatSumCircuit.circuit n s).size-n*p=(signSpan n s+signSpan n s)+(n+n*p+n*p) := by
  dsimp only
  rw [←Dimensions.sum_value (r := r) (n := n)]
  let p := width (r.bits n)
  change n*(if r.bits n=0 then _ else _)-_=_
  rw [ite_eq_right pos]
  change n*(2*(Dimensions.signedBranchSize r).value (fields n)+(1+3*p))-n*p=
    (signSpan n (r.bits n)+signSpan n (r.bits n))+(n+n*p+n*p)
  simp only [ContributionRows.span_value,Nat.two_mul,show 3*p=p+(p+p) by omega,Nat.mul_add,Nat.mul_one,signSpan]
  omega

private theorem branch_le (neg : Bool) : branchBase neg n s base ≤ base+signSpan n s := by
  cases neg <;> simp [branchBase,signSpan]

private theorem selection_misses_or (n s base : Nat) (g : Internal n (width s)) :
    ¬ ∃ (other : Bool) (copy tok : Fin n) (col : Fin (magnitudeWidth n s+1)),
      start n s base+g.index=gateAddr (branchBase other n s base) n (width s) (magnitudeWidth n s+1) copy tok col := by
  rintro ⟨other,copy,tok,col,eq⟩
  have hi := (ContributionRows.gate_interval copy tok col (width s) (branchBase other n s base)).2
  have fits := ContributionRows.branch_fits n s
  have loc := branch_le (n := n) (s := s) (base := base) other
  unfold ContributionRows.orStart at hi
  unfold start at eq
  omega

inductive Target (n p : Nat) where
  | literal (neg : Bool) (gate : LiteralGate n p)
  | selector (gate : Internal n p)

def Target.addr (base : Nat) : Target n (width s) → Nat
  | .literal neg gate => branchBase neg n s base+gate.index
  | .selector gate => start n s base+gate.index

def combined (r : WidthRule) (k : Nat) (hs : List Nat) :=
  let src := regionStart r k hs
  before (startExpr r src) (ContributionRows.Literals.description r src) (description r src)

def Target.row (n s base : Nat) : Target n (width s) → Row
  | .literal neg gate => gate.spec base (branchBase neg n s base)
  | .selector gate => spec n s base gate

theorem describes_target (r : WidthRule) (k n base wanted : Nat) (hs : List Nat)
    (g : Target n (width (r.bits n)))
    (org : (regionStart r k hs).value (FormulaReader.env n (g.addr base) wanted)=base) :
    FormulaReader.Describes (combined r k hs) n (g.addr base) wanted (g.row n (r.bits n) base) := by
  let s := r.bits n
  have boundary := (start_value r (regionStart r k hs)).trans (congrArg (start n s) org)
  rw [combined,before_spec,boundary]
  cases g with
  | literal neg gate =>
    have lt : gate.index < signSpan n s := ContributionRows.Literals.literal_before_end gate
    have le := branch_le (n := n) (s := s) (base := base) neg
    rw [ite_eq_left (by change branchBase neg n s base+gate.index < base+(signSpan n s+signSpan n s); omega)]
    exact ContributionRows.Literals.describes r n wanted base _ neg gate org
  | selector gate =>
    rw [ite_eq_right (show ¬(Target.selector gate).addr base < start n s base from Nat.not_lt_of_ge (Nat.le_add_right ..))]
    exact describes r n base wanted _ gate org

/-- Install a more general description while preserving previously verified rows. -/
theorem dispatched_selection_with (r : WidthRule) (k : Nat) (hs : List Nat) (d : FormulaReader.Description)
    (extend : ∀ n base wanted (g : Target n (width (r.bits n))) row,
      (regionStart r k hs).value (FormulaReader.env n (g.addr base) wanted)=base →
      FormulaReader.Describes (combined r k hs) n (g.addr base) wanted row →
      FormulaReader.Describes d n (g.addr base) wanted row) :
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine)
      (other : Region → Block (ArithmeticReader.registers r k hs d)) (xs : List Unit) (stage : SumBank.Stage)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (g : Target xs.length (width (r.bits xs.length))) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ width (r.bits xs.length) →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      ∃ u : Fin full.size, n*k+1+u.val=g.addr base ∧ LocalBanks.Reads (reserve := FormulaReader.scratch d)
        r k hs (ArithmeticReader.machine r k hs d embedding δ other) xs (g.addr base) wanted A (netRow full u) := by
  obtain ⟨A,read⟩ := ArithmeticReader.reads_body r k hs d (Dimensions.stateWidth r)
  refine ⟨A,?_⟩
  intro embedding δ other xs stage φ op before L after head g wanted arch pos slot
  let n := xs.length
  let s := r.bits n
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let e := Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,org,size⟩ := ContributionRows.Literals.body_region r k n hs stage φ op before L after head arch
  have limits : base ≤ g.addr base ∧ g.addr base<base+(Regions.size r k e).value (fields n) := by
    rw [size]
    cases g with
    | literal neg gate => exact ContributionRows.Literals.literal_in_body r n base pos neg gate
    | selector gate =>
      have lt : gate.index < n+n*width s+n*width s := gate.index_lt
      rw [body_size r n pos]
      change base ≤ base+(signSpan n s+signSpan n s)+gate.index ∧
        base+(signSpan n s+signSpan n s)+gate.index < base+((signSpan n s+signSpan n s)+(n+n*width s+n*width s))
      omega
  have origin := (ContributionRows.Literals.regionStart_value r k n (g.addr base) wanted hs pre post e split
    (org ▸ limits.1) (org ▸ limits.2)).trans org
  have run := read embedding δ other xs (g.addr base) wanted before.length head.val stage pre post
  have call (row : Row) := run row split (org ▸ limits.1) (org ▸ limits.2) (by rwa [Dimensions.stateWidth_value])
  clear run
  cases g with
  | literal neg gate =>
    obtain ⟨u,loc,rowEq⟩ := ContributionRows.full_literal_row stage neg pos φ op before L after head gate
    refine ⟨u,loc,call _ ?_ (org ▸ ContributionRows.Literals.literal_misses_or n s base neg gate)⟩
    apply extend n base wanted _ _ origin
    rw [rowEq]
    exact describes_target r k n base wanted hs (.literal neg gate) origin
  | selector gate =>
    obtain ⟨u,loc,rowEq⟩ := full_row stage pos φ op before L after head gate
    refine ⟨u,loc,call _ ?_ (org ▸ selection_misses_or n s base gate)⟩
    apply extend n base wanted _ _ origin
    rw [rowEq]
    exact describes_target r k n base wanted hs (.selector gate) origin

/-- A single finite machine, fixed before the input length is known, reads
both signed-contribution literal banks and every internal sign-selection gate. -/
theorem dispatched_selection (r : WidthRule) (k : Nat) (hs : List Nat) :
    let d := combined r k hs
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine)
      (other : Region → Block (ArithmeticReader.registers r k hs d)) (xs : List Unit) (stage : SumBank.Stage)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (g : Target xs.length (width (r.bits xs.length))) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ width (r.bits xs.length) →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      ∃ u : Fin full.size, n*k+1+u.val=g.addr base ∧ LocalBanks.Reads (reserve := FormulaReader.scratch d)
        r k hs (ArithmeticReader.machine r k hs d embedding δ other) xs (g.addr base) wanted A (netRow full u) :=
  dispatched_selection_with r k hs (combined r k hs) (fun _ _ _ _ _ _ ok => ok)

#print axioms Internal.index_surjective
#print axioms dispatched_selection
end Threshold.Layout.SumSelection
