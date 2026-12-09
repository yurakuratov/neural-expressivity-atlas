import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedTruncation

namespace Threshold.Layout.Adder
open FormulaReader (Expr Description Describes env)
open Dimensions (fields ScoreMachine)
open ScoreWires (WidthRule headSpan)
open FloatAccumulator (width magnitudeWidth)
open SharedDNF.Embedding (address block offset)
open ContributionRows (orStart branchBase signSpan gateAddr)
open ContributionRows.Literals (regionStart bodyPart)
open Regions (Region)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.UniformDNF.Controller.CounterMachine (Block)

def columnSpan (n w : Nat) := n+3*bankWidth n w+n*(w*(totals n*totals n))

theorem ColumnGate.index_surjective (j : Fin (columnSpan n w)) : ∃ g : ColumnGate n w, g.index=j.val := by
  let B := bankWidth n w
  have flat {l m : Nat} (x : Fin (l*m)) : address (block x) (offset x)=x := Fin.ext (Nat.div_add_mod ..)
  have decode (x : Fin B) : (address (block x) (address (block (offset x)) (offset (offset x)))).val=x.val := by rw [flat,flat]
  by_cases pad : j.val<n
  · exact ⟨.zero ⟨j.val,pad⟩,rfl⟩
  by_cases low : j.val<n+B
  · let x : Fin B := ⟨j.val-n,by omega⟩
    refine ⟨.bound .atLeast (block x) (block (offset x)) (offset (offset x)),?_⟩
    simp only [ColumnGate.index,Nat.add_zero,decode,x]; omega
  by_cases high : j.val<n+2*B
  · let x : Fin B := ⟨j.val-(n+B),by omega⟩
    refine ⟨.bound .atMost (block x) (block (offset x)) (offset (offset x)),?_⟩
    change n+B+_=j.val
    rw [decode]; dsimp [x]; omega
  by_cases matchGate : j.val<n+3*B
  · let x : Fin B := ⟨j.val-(n+2*B),by omega⟩
    refine ⟨.equal (block x) (block (offset x)) (offset (offset x)),?_⟩
    change n+2*B+_=j.val
    rw [decode]; dsimp [x]; omega
  · have hi : j.val<n+3*B+n*(w*(totals n*totals n)) := j.isLt
    let x : Fin (n*(w*(totals n*totals n))) := ⟨j.val-(n+3*B),by omega⟩
    let pair := offset (offset x)
    refine ⟨.neighbors (block x) (block (offset x)) (block pair) (offset pair),?_⟩
    change n+3*B+(address (block x) (address (block (offset x)) (address (block pair) (offset pair)))).val=j.val
    rw [flat,show pair=offset (offset x) from rfl,flat,flat]; dsimp [x]; omega

private theorem misses_or (n s base : Nat) (neg : Bool) (g : ColumnGate n (magnitudeWidth n s+1)) :
    let a := start neg n s base+g.index
    ¬∃ (other : Bool) (copy tok : Fin n) (col : Fin (magnitudeWidth n s+1)),
      a=gateAddr (branchBase other n s base) n (width s) (magnitudeWidth n s+1) copy tok col := by
  intro a
  rintro ⟨other,c,t,b,eq⟩
  obtain ⟨lo,_,hi⟩ := limits n s base neg g
  have ⟨ol,oh⟩ := ContributionRows.gate_interval c t b (width s) (branchBase other n s base)
  rw [←eq] at ol oh
  change start neg n s base≤a at lo
  change a<branchBase neg n s base+signSpan n s at hi
  have fits := ContributionRows.branch_fits n s
  cases neg <;> cases other <;>
    simp only [start,orStart,branchBase,signSpan,Bool.false_eq_true,ite_true,ite_false] at lo hi ol oh fits <;> omega

theorem routed (r : WidthRule) (k : Nat) (hs : List Nat) (n base j : Nat) (neg : Bool)
    (g : ColumnGate n (magnitudeWidth n (r.bits n)+1)) :
    let s := r.bits n
    let loc := start neg n s base
    let a := loc+g.index
    (regionStart r k hs).value (env n a j)=base →
    Describes (Truncation.combined r k hs) n a j (columnSpec (orStart (branchBase neg n s base) n (width s)) loc g) := by
  intro s loc a org
  rw [Truncation.combined,Truncation.routing r _ _ org _]
  have ⟨_,cut,last⟩ := limits n s base neg g
  have ok := hits r _ (SumSelection.combined r k hs) neg n base j g org
  cases neg with
  | false =>
    change a<base+signSpan n s at last
    change a<Truncation.start false n s base at cut
    rw [ite_eq_left last,ite_eq_left cut]; exact ok
  | true =>
    have mid : ¬a<base+signSpan n s := by change ¬(base+signSpan n s+_+_+_+_)<_; omega
    change a<Truncation.start true n s base at cut
    rw [ite_eq_right mid,ite_eq_left cut]; exact ok

private theorem in_branches (n s base : Nat) (neg : Bool) (g : ColumnGate n (magnitudeWidth n s+1)) :
    let a := start neg n s base+g.index
    base≤a ∧ a<base+(signSpan n s+signSpan n s) := by
  intro a
  have ⟨lo,_,hi⟩ := limits n s base neg g
  change start neg n s base≤a at lo
  change a<branchBase neg n s base+signSpan n s at hi
  cases neg <;> simp only [start,orStart,branchBase,signSpan,Bool.false_eq_true,ite_false,ite_true] at lo hi ⊢ <;> omega

/-- Covers every possible wire slot in a column query, including the
first ordinal past the fan-in for a metadata-only query. -/
theorem arity_le (base dataBase : Nat) (g : ColumnGate n w) :
    (columnSpec dataBase base g).arity ≤ totals n+1 := by
  have bound := Nat.mul_le_mul_left n (Nat.sub_le (2^radixBits n) 1)
  cases g <;> simp only [columnSpec,totals] <;> omega

/-- Halting unary-input tape reader for all padding, count and adjacent-pair
gates, in both signed branches of each sum in the transformer. -/
theorem dispatched_columns (r : WidthRule) (k : Nat) (hs : List Nat) :
    let d := Truncation.combined r k hs
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine)
      (other : Region → Block (ArithmeticReader.registers r k hs d)) (xs : List Unit) (stage : SumBank.Stage) (neg : Bool)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (g : ColumnGate xs.length (magnitudeWidth xs.length (r.bits xs.length)+1)) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ totals xs.length+1 →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      let a := start neg n s base+g.index
      ∃ u : Fin full.size, n*k+1+u.val=a ∧ LocalBanks.Reads (reserve := FormulaReader.scratch d)
        r k hs (ArithmeticReader.machine r k hs d embedding δ other) xs a wanted A (netRow full u) := by
  let cap : Dimensions.Formula := (.var .length)*((.var .power)*2)+2
  obtain ⟨A,read⟩ := ArithmeticReader.reads_body r k hs (Truncation.combined r k hs) cap
  refine ⟨A,?_⟩
  intro embedding δ other xs stage neg φ op before L after head g wanted arch pos slot
  let n := xs.length
  let s := r.bits n
  let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let a := start neg n s base+g.index
  let e := Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,org,size⟩ := ContributionRows.Literals.body_region r k n hs stage φ op before L after head arch
  have ⟨lo,hi⟩ := in_branches n s base neg g
  have inside : base≤a ∧ a<base+(Regions.size r k e).value (fields n) := by
    rw [size]
    have body := ContributionRows.Literals.branch_span_le_body r n pos
    change signSpan n s+signSpan n s≤n*(FloatSumCircuit.circuit n s).size-n*width s at body
    exact ⟨lo,Nat.lt_of_lt_of_le hi (Nat.add_le_add_left body _)⟩
  have origin := (ContributionRows.Literals.regionStart_value r k n a wanted hs pre post e split (org ▸ inside.1) (org ▸ inside.2)).trans org
  obtain ⟨u,num,actual⟩ := full_column stage neg pos φ op before L after head g
  have slotCap : wanted≤cap.value (fields n) := by
    change wanted≤n*(2^n.log2*2)+2
    change wanted≤n*2^(n.log2+1)+1+1 at slot
    rwa [Nat.pow_succ] at slot
  refine ⟨u,num,read embedding δ other xs a wanted before.length head.val stage pre post (netRow full u)
    split (org ▸ inside.1) (org ▸ inside.2) slotCap ?_ (org ▸ misses_or n s base neg g)⟩
  rw [actual]
  exact routed r k hs n base wanted neg g origin

#print axioms ColumnGate.index_surjective
#print axioms dispatched_columns
end Threshold.Layout.Adder
