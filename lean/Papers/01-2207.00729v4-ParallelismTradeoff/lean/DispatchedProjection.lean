import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ProjectionHandler
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedAdder

namespace Threshold.Layout.Adder.Projection
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAccumulator (width magnitudeWidth)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (WidthRule headSpan)
open FormulaReader (Description)
open Regions (Region)
open Dimensions (fields low lowView ScoreMachine)
open ContributionRows (gateAddr branchBase signSpan)
open ContributionRows.Literals (bodyPart)

def reserve (r : WidthRule) (d : Description) := work r+FormulaReader.scratch d
abbrev registers (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) := LocalBanks.registers r k hs (reserve r d)
private def space (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) :=
  Regions.scratch r k hs (LocalBanks.space r k hs (reserve r d))
private theorem room (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) :
    work r ≤ space r k hs d ∧ FormulaReader.scratch d ≤ space r k hs d := by
  have h : reserve r d≤space r k hs d := Nat.le_trans (Nat.le_add_left ..) (LocalBanks.capacity ..)
  exact ⟨Nat.le_trans (Nat.le_add_right ..) h,Nat.le_trans (Nat.le_add_left ..) h⟩

def handler (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description)
    (other : Region → Block (registers r k hs d)) : Region → Block (registers r k hs d)
  | .head _ _ .normalizerBody | .head _ _ .weightedBody =>
    branch r _ (room r k hs d).1 (FormulaReader.branch d _ (room r k hs d).2)
  | e => other e

def machine (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (embedding : ScoreMachine)
    (δ : LocalBanks.Stage → ScoreMachine) (other : Region → Block (registers r k hs d)) :=
  LocalBanks.machineWith r k hs (reserve r d) embedding δ (handler r k hs d other)

private def scale (r : WidthRule) (k : Nat) (hs : List Nat) (cap : Dimensions.Formula) (n : Nat) :=
  n+1+(envelope r k hs).bound (n+1)+(Dimensions.prefixEnd r k hs).bound (n+1)+cap.bound (n+1)+1

private def budget (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (cap : Dimensions.Formula) (n : Nat) :=
  let N := scale r k hs cap n
  Regions.budget r k hs cap n+Dimensions.totalBound (ContributionRows.jobs r) N+Dimensions.totalBound (selector r) N+
    Dimensions.totalBound (arguments r) N+Dimensions.totalBound (FormulaReader.jobs d) N+
    (N+(formula .flag).bound N+(formula .digit).bound N)

private theorem budget_poly (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (cap : Dimensions.Formula) :
    Polynomial (budget r k hs d cap) := by
  let x := Polynomial.plus .variable (.constant 1)
  have P : Polynomial (scale r k hs cap) := .plus (.plus (.plus (.plus x ((envelope r k hs).bound_poly x))
    ((Dimensions.prefixEnd r k hs).bound_poly x)) (cap.bound_poly x)) (.constant 1)
  exact .plus (.plus (.plus (.plus (.plus (Regions.budget_poly ..) (Dimensions.jobs_bound_poly _ P))
    (Dimensions.jobs_bound_poly _ P)) (Dimensions.jobs_bound_poly _ P)) (Dimensions.jobs_bound_poly _ P))
    (.plus (.plus P ((formula .flag).bound_poly P)) ((formula .digit).bound_poly P))

def Gate.addr (g : Gate n (magnitudeWidth n s+1)) (neg : Bool) (base : Nat) :=
  start neg n s base+tailOffset n (magnitudeWidth n s+1)+g.index

def Gate.row (g : Gate n (magnitudeWidth n s+1)) (neg : Bool) (base : Nat) :=
  spec g.kind (totals n) (2^radixBits n) g.col g.bit g.bias (g.origin (start neg n s base))

inductive Handles (r : WidthRule) (d : Description) (n base addr wanted : Nat) (gate : Row) : Prop where
  | projection (neg : Bool) (g : Gate n (magnitudeWidth n (r.bits n)+1)) (atAddr : addr=g.addr neg base)
      (actual : gate=g.row neg base)
  | other (miss : ¬∃ (neg : Bool) (g : Gate n (magnitudeWidth n (r.bits n)+1)), addr=g.addr neg base)
      (ok : FormulaReader.Describes d n addr wanted gate)

/-- A unary query through the contribution reader, projection scanner,
and ordinary arithmetic formulas on one fixed instruction table. -/
theorem reads_body (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (cap : Dimensions.Formula) :
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (other : Region → Block (registers r k hs d))
      (xs : List Unit) (addr wanted layer head : Nat) (stage : SumBank.Stage) (pre post : List Region) (gate : Row),
      let n := xs.length
      let base := Regions.span r k n pre
      let e := Region.head layer head (bodyPart stage)
      Regions.table hs=pre++e::post → base ≤ addr → addr<base+(Regions.size r k e).value (fields n) →
      wanted ≤ cap.value (fields n) → Handles r d n base addr wanted gate →
      (¬ ∃ (neg : Bool) (copy tok : Fin n) (col : Fin (magnitudeWidth n (r.bits n)+1)),
        addr=gateAddr (branchBase neg n (r.bits n) base) n (width (r.bits n)) (magnitudeWidth n (r.bits n)+1) copy tok col) →
      LocalBanks.Reads (reserve := reserve r d) r k hs (machine r k hs d embedding δ other) xs addr wanted A gate := by
  obtain ⟨A,cells⟩ := (budget_poly r k hs d cap).log_bound
  refine ⟨A,?_⟩
  intro embedding δ other xs addr wanted layer head stage pre post gate
  dsimp only
  intro split lo hi slot handle miss
  let n := xs.length
  let e := Region.head layer head (bodyPart stage)
  let base := Regions.span r k n pre
  let N := scale r k hs cap n
  let M := budget r k hs d cap n
  let a := space r k hs d
  have valid : addr<Regions.span r k n (Regions.table hs) := by rw [split,Regions.span_append,Regions.span_cons]; dsimp only [n]; omega
  have addrN : addr≤N := by
    have total := (Dimensions.prefixEnd r k hs).value_le (Dimensions.fields_bound (n := n))
    rw [Dimensions.prefix_value,←Regions.table_span] at total
    dsimp only [N,scale]; omega
  have wantN : wanted+1≤N := by
    have bound := cap.value_le (Dimensions.fields_bound (n := n))
    dsimp only [N,scale]; change wanted≤cap.value (fields n) at slot; omega
  have nN : n+1≤N := by dsimp only [N,scale]; omega
  have baseN : base≤N := Nat.le_trans lo addrN
  have initM : Regions.budget r k hs cap n≤M := by dsimp only [M,budget]; omega
  have oldM : Dimensions.totalBound (ContributionRows.jobs r) N≤M := by dsimp only [M,budget,N]; omega
  have tagM : Dimensions.totalBound (selector r) N≤M := by dsimp only [M,budget,N]; omega
  have argM : Dimensions.totalBound (arguments r) N≤M := by dsimp only [M,budget,N]; omega
  have descM : Dimensions.totalBound (FormulaReader.jobs d) N≤M := by dsimp only [M,budget,N]; omega
  let previous := FormulaReader.branch d a (room r k hs d).2
  let scan := branch r a (room r k hs d).1 previous
  let last := handler r k hs d other
  let locals := LocalBanks.handler r k hs δ (reserve := reserve r d) last
  let embedded := EmbeddingReader.handler r k hs embedding.step embedding.entry locals
  let joined := SumBank.handlerWith r k hs (ContributionRows.inside r k hs embedded)
  let done (q : Data (registers r k hs d)) := ∃ out, q=Assign.store out ∧ ScoreWires.Result (lowView out) gate wanted
  have route := Regions.dispatch_at (trace := []) r k hs (LocalBanks.space r k hs (reserve r d)) cap xs addr wanted pre e post split
    lo hi valid slot initM done joined
  obtain ⟨_,go,out,rfl,ok⟩ := route (by
    intro z fit ready
    have enough : ContributionRows.work r≤a := Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))
    have step := ContributionRows.fallback_run (trace := []) r a enough scan z fit ready nN addrN baseN oldM miss done
    have ⟨out,exec,ok⟩ := step (by
      intro clean cf view
      have zero : (Assign.store clean).regs (Assign.reg (low a 16))=0 :=
        (Assign.store_reg ..).trans (congrArg (fun s : Data 32 => s.regs 16) view)
      cases handle with
      | projection neg g loc actual =>
        let B := 2^radixBits n
        let w := magnitudeWidth n (r.bits n)+1
        have coords := coordinates_correct r n base neg g
        change values (ContributionRows.env n (g.addr neg base) base) (coordinates r)=_ at coords
        rw [←loc] at coords
        have envBound : (envelope r k hs).bound (n+1)≤N := by dsimp only [N,scale]; omega
        have high := Nat.le_trans (envelope_bound r k hs n) envBound
        have cg : g.col<w ∧ g.bit<radixBits n ∧ g.bias≤1 := by
          cases g with
          | flag inc c t => exact ⟨t.isLt,Nat.zero_lt_succ _,inc.toNat_le⟩
          | digit inc c t b => exact ⟨t.isLt,b.isLt,inc.toNat_le⟩
        change _+totals n+B+w+n.log2+totals n*totals n+3≤N at high
        have hb : totals n+B+g.col+g.bit+g.bias≤N := by unfold radixBits at cg; omega
        have he := origin_end g (start neg n (r.bits n) base)
        have before : g.origin (start neg n (r.bits n) base)+totals n*totals n≤addr := loc ▸ Nat.le_trans he (Nat.le_add_right ..)
        have scanM : N+(formula g.kind).bound N≤M := by cases g.kind <;> dsimp only [M,budget,N] <;> omega
        obtain ⟨out,exec,ok⟩ := branch_hit r a (room r k hs d).1 previous clean cf view nN addrN baseN tagM argM
          g.kind (totals n) B g.col g.bit g.bias _ coords hb (Nat.le_trans before addrN) wantN scanM
        rw [←zero,write_current] at exec
        exact ⟨_,exec,out,rfl,actual ▸ ok⟩
      | other hnot spec =>
        obtain ⟨out,exec,ok⟩ := branch_fallback (trace := []) r a (room r k hs d).1 previous clean cf view nN addrN baseN tagM
          (coordinates_miss r n addr base hnot) done (by
            intro saved sf sv
            obtain ⟨out,go,answer⟩ := FormulaReader.branch_run d a (room r k hs d).2 saved sf sv nN addrN (by omega) descM spec
            have sz : (Assign.store saved).regs (Assign.reg (low a 16))=0 :=
              (Assign.store_reg ..).trans (congrArg (fun s : Data 32 => s.regs 16) sv)
            rw [←sz,write_current] at go
            exact ⟨_,go,out,rfl,answer⟩)
        rw [←zero,write_current] at exec
        exact ⟨out,exec,ok⟩)
    exact ⟨out,by cases stage <;> exact exec,ok⟩)
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨out,?_,?_,⟨_,cells n,go⟩,ok⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

/-- For an actual gate, any projection at the same absolute address is
necessarily that gate. On all other addresses the existing formula proof suffices. -/
theorem dispatched_gate (r : WidthRule) (k : Nat) (hs : List Nat) (d : Description) (cap : Dimensions.Formula) :
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (other : Region → Block (registers r k hs d))
      (xs : List Unit) (stage : SumBank.Stage)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      ∀ u : Fin full.size, let addr := n*k+1+u.val
      base≤addr → addr<base+(n*(FloatSumCircuit.circuit n s).size-n*width s) → wanted≤cap.value (fields n) →
      (¬∃ (other : Bool) (c t : Fin n) (b : Fin (magnitudeWidth n s+1)), addr=gateAddr (branchBase other n s base) n (width s) (magnitudeWidth n s+1) c t b) →
      ((¬∃ (neg : Bool) (g : Gate n (magnitudeWidth n s+1)), addr=g.addr neg base) → FormulaReader.Describes d n addr wanted (netRow full u)) →
      LocalBanks.Reads (reserve := reserve r d) r k hs (machine r k hs d embedding δ other) xs addr wanted A (netRow full u) := by
  obtain ⟨A,read⟩ := reads_body r k hs d cap
  refine ⟨A,?_⟩
  intro embedding δ other xs stage φ op before L after head wanted arch pos n s full prior base u addr lo hi slot miss fallback
  let e := Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,org,size⟩ := ContributionRows.Literals.body_region r k n hs stage φ op before L after head arch
  have h : Handles r d n base addr wanted (netRow full u) := by
    by_cases hit : ∃ (neg : Bool) (g : Gate n (magnitudeWidth n s+1)), addr=g.addr neg base
    · obtain ⟨neg,g,atAddr⟩ := hit
      obtain ⟨j,place,actual⟩ := full_projection stage neg pos φ op before L after head g
      change n*k+1+j.val=g.addr neg base at place
      have same : u=j := Fin.ext (Nat.add_left_cancel (atAddr.trans place.symm))
      exact .projection neg g atAddr (same ▸ actual)
    · exact .other hit (fallback hit)
  exact read embedding δ other xs addr wanted before.length head.val stage pre post (netRow full u) split
    (org ▸ lo) (org ▸ (size ▸ hi)) slot (org ▸ h) (org ▸ miss)

private theorem limits (n s base : Nat) (neg : Bool) (g : Gate n (magnitudeWidth n s+1)) :
    start neg n s base≤g.addr neg base ∧ g.addr neg base<branchBase neg n s base+signSpan n s := by
  let loc := start neg n s base
  let w := magnitudeWidth n s+1
  obtain ⟨j,num,_⟩ := tail_projection n w loc g
  obtain ⟨u,place,_⟩ := tail_row n w loc (fun _ => 0) j
  have lt := Nat.add_lt_add_left u.isLt loc
  rw [place,num,←Nat.add_assoc] at lt
  have endAt : loc+((IntegerAdder.sumNet n w w).parallel n).size=Truncation.start neg n s base := end_eq ..
  rw [endAt] at lt
  exact ⟨Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),Nat.lt_of_lt_of_le lt (Nat.sub_le ..)⟩

private theorem outside_lookup (n s base : Nat) (neg : Bool) (g : Gate n (magnitudeWidth n s+1)) :
    ¬∃ (other : Bool) (c t : Fin n) (b : Fin (magnitudeWidth n s+1)),
      g.addr neg base=gateAddr (branchBase other n s base) n (width s) (magnitudeWidth n s+1) c t b := by
  rintro ⟨other,c,t,b,eq⟩
  have ⟨lo,hi⟩ := limits n s base neg g
  have ⟨ol,oh⟩ := ContributionRows.gate_interval c t b (width s) (branchBase other n s base)
  rw [←eq] at ol oh
  have fits := ContributionRows.branch_fits n s
  cases neg <;> cases other <;>
    simp only [start,ContributionRows.orStart,branchBase,signSpan,Bool.false_eq_true,ite_true,ite_false] at lo hi ol oh fits <;> omega

/-- Every valid ordinal and the first unused ordinal fit the source-query bound. -/
theorem Gate.arity_le (g : Gate n (magnitudeWidth n s+1)) (neg : Bool) (base : Nat) :
    (g.row neg base).arity≤totals n*totals n := (scan_registers _ _ _).1

/-- The ordinary unary query protocol, for every projection in either
integer adder of every normalizer or weighted sum in the stack. -/
theorem dispatched_projections (r : WidthRule) (k : Nat) (hs : List Nat) :
    let d := Truncation.combined r k hs
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) (other : Region → Block (registers r k hs d))
      (xs : List Unit) (stage : SumBank.Stage) (neg : Bool)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (g : Gate xs.length (magnitudeWidth xs.length (r.bits xs.length)+1)) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted≤totals xs.length*totals xs.length →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      ∃ u : Fin full.size, n*k+1+u.val=g.addr neg base ∧
        LocalBanks.Reads (reserve := reserve r d) r k hs (machine r k hs d embedding δ other) xs (g.addr neg base) wanted A (netRow full u) := by
  intro d
  let total : Dimensions.Formula := (.var .length)*((.var .power)*2)+1
  obtain ⟨A,read⟩ := dispatched_gate r k hs d (total*total)
  refine ⟨A,?_⟩
  intro embedding δ other xs stage neg φ op before L after head g wanted arch pos slot n s full prior base
  obtain ⟨u,place,actual⟩ := full_projection stage neg pos φ op before L after head g
  change n*k+1+u.val=g.addr neg base at place
  have low : base≤g.addr neg base := by
    dsimp [Gate.addr,start,ContributionRows.orStart]; cases neg <;> simp [branchBase] <;> omega
  have last := (limits n s base neg g).2
  have beforeEnd : g.addr neg base<base+(signSpan n s+signSpan n s) := by
    cases neg <;> simp only [branchBase,signSpan,ite_true,ite_false,Bool.false_eq_true] at last ⊢ <;> omega
  have body := ContributionRows.Literals.branch_span_le_body r n pos
  have hi := Nat.lt_of_lt_of_le beforeEnd (Nat.add_le_add_left body base)
  have tv : total.value (fields n)=totals n := by change n*(2^n.log2*2)+1=n*2^(n.log2+1)+1; rw [Nat.pow_succ]
  have slots : wanted≤(total*total).value (fields n) := by rwa [Shape.value_mul,tv]
  refine ⟨u,place,place ▸ read embedding δ other xs stage φ op before L after head wanted arch pos u
    (place ▸ low) (place ▸ hi) slots (place ▸ outside_lookup n s base neg g) ?_⟩
  intro miss
  exact False.elim (miss ⟨neg,g,place⟩)

#print axioms dispatched_gate
#print axioms dispatched_projections
end Threshold.Layout.Adder.Projection
