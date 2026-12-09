import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderCoverage

namespace Threshold.Layout.Adder
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF (Word)
open SharedDNF.Embedding (address)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width magnitudeWidth)
open FormulaReader (Description Expr Describes env)
open Dimensions (fields ScoreMachine)
open ScoreWires (WidthRule headSpan)
open Regions (Region)
open SumSelection (before before_spec)
open ContributionRows (branchBase signSpan orStart)
open ContributionRows.Literals (regionStart bodyPart)

private def lengthF : Dimensions.Formula := .var .length
private def totalF : Dimensions.Formula := lengthF*((.var .power)*2)+1
private def radixF : Dimensions.Formula := (.var .logarithm)+1
private def tailOffsetF (r : WidthRule) : Dimensions.Formula :=
  let w := Dimensions.accumulatorWidth r
  lengthF+3*(lengthF*(w*totalF))+lengthF*(w*(totalF*totalF))
private def tailSizeF (r : WidthRule) : Dimensions.Formula :=
  let w := Dimensions.accumulatorWidth r
  let f := lengthF*w
  let digits := lengthF*(w*radixF)
  f+f+lengthF*(w*w)+f+f+digits+digits+digits+digits+digits
private def slotCap (r : WidthRule) : Dimensions.Formula :=
  Dimensions.accumulatorWidth r+totalF*totalF+totalF+2
private def fieldE (f : Dimensions.Formula) : Expr := f.map .field

private theorem total_value : totalF.value (fields n)=totals n := by change n*(2^n.log2*2)+1=_; rw [totals,Nat.pow_succ]
private theorem off_value (r : WidthRule) : (tailOffsetF r).value (fields n)=tailOffset n (magnitudeWidth n (r.bits n)+1) := by
  simp only [tailOffsetF,Shape.value_add,Shape.value_mul,total_value,Dimensions.accumulatorWidth_value]; rfl
private theorem size_value (r : WidthRule) : (tailSizeF r).value (fields n)=tailSize n (magnitudeWidth n (r.bits n)+1) := by
  simp only [tailSizeF,Shape.value_add,Shape.value_mul,Dimensions.accumulatorWidth_value]; rfl
private theorem cap_value (r : WidthRule) :
    (slotCap r).value (fields n)=(magnitudeWidth n (r.bits n)+1)+totals n*totals n+totals n+2 := by
  simp only [slotCap,Shape.value_add,Shape.value_mul,total_value,Dimensions.accumulatorWidth_value]; rfl

private def selectedBase (r : WidthRule) (src : Expr) :=
  let mid := src+spanE r
  Shape.ifZero (Shape.bin .minus mid (.var .address)) (startE r mid) (startE r src)

def completeDescription (r : WidthRule) (k : Nat) (hs : List Nat) :=
  let old := Truncation.combined r k hs
  let first := selectedBase r (regionStart r k hs)+fieldE (tailOffsetF r)
  before first old (before (first+fieldE (tailSizeF r)) (Tail.description first (fieldE (Dimensions.accumulatorWidth r))) old)

private theorem lifted (e : Dimensions.Formula) : (fieldE e).value (env n a j)=e.value (fields n) := e.value_map ..

private theorem chosen (r : WidthRule) (src : Expr) (neg : Bool) (n a j base : Nat)
    (org : src.value (env n a j)=base) (which : decide (base+signSpan n (r.bits n)≤a)=neg) :
    (selectedBase r src).value (env n a j)=start neg n (r.bits n) base := by
  let s := r.bits n
  have mid := mid_value r src org
  change (if (src+spanE r).value (env n a j)-a=0 then _ else _)=_
  rw [mid]
  cases neg with
  | false =>
    rw [ite_eq_right (by intro h; have := decide_eq_true (Nat.sub_eq_zero_iff_le.mp h); rw [which] at this; contradiction)]
    exact start_value r src org
  | true =>
    rw [ite_eq_left (Nat.sub_eq_zero_iff_le.mpr (of_decide_eq_true which))]
    exact start_value r _ mid

/-- A description for each of the carry and selector gates of the full
transformer, parameterized by the corresponding signed-adder start. -/
private theorem full_tail (stage : SumBank.Stage) (neg : Bool) (hs : s≠0) (φ : Word k → Nat → Word (width s))
    (op : Arithmetic (width s)) (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (g : Tail.GateIndex n (magnitudeWidth n s+1)) :
    let w := magnitudeWidth n s+1
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let body := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let first := start neg n s body+tailOffset n w
    ∃ u : Fin full.size, n*k+1+u.val=first+g.index ∧ netRow full u=g.row first := by
  cases g with
  | carry g => exact Carry.full_carry stage neg hs φ op before L after head g
  | digit g => exact Digit.full_digit stage neg hs φ op before L after head g

private theorem tail_arity (g : Tail.GateIndex n w) (first : Nat) : (g.row first).arity≤w+2 := by
  cases g with
  | carry g =>
    cases g with
    | term c t i => by_cases h : i.val<t.val <;> simp only [Tail.GateIndex.row,Carry.spec,h,ite_true,ite_false]
                    all_goals have := t.isLt; omega
    | carry c t => exact Nat.le_add_right ..
    | invert c t => change 1≤w+2; omega
  | digit g => cases g <;> exact Nat.le_add_left ..

private theorem adder_limits (neg : Bool) (n s base : Nat)
    (j : Fin ((IntegerAdder.sumNet n (magnitudeWidth n s+1) (magnitudeWidth n s+1)).parallel n).size) :
    let loc := start neg n s base
    let a := loc+j.val
    base≤a ∧ a<branchBase neg n s base+signSpan n s ∧ decide (base+signSpan n s≤a)=neg := by
  intro loc a
  have lt := Nat.add_lt_add_left j.isLt loc
  change a<start neg n s base+_ at lt
  rw [end_eq] at lt
  have last := Nat.lt_of_lt_of_le lt (show Truncation.start neg n s base≤branchBase neg n s base+signSpan n s from Nat.sub_le ..)
  refine ⟨?_,last,?_⟩
  · cases neg <;> dsimp [a,loc,start,orStart,branchBase] <;> omega
  · cases neg with
    | false => exact decide_eq_false (Nat.not_le_of_gt last)
    | true => apply decide_eq_true; dsimp [a,loc,start,orStart,branchBase,signSpan]; omega

private theorem misses_lookup (neg : Bool) (n s base a : Nat) (lo : start neg n s base≤a)
    (hi : a<branchBase neg n s base+signSpan n s) :
    ¬∃ (other : Bool) (c t : Fin n) (b : Fin (magnitudeWidth n s+1)),
      a=ContributionRows.gateAddr (branchBase other n s base) n (width s) (magnitudeWidth n s+1) c t b := by
  rintro ⟨other,c,t,b,eq⟩
  have ⟨ol,oh⟩ := ContributionRows.gate_interval c t b (width s) (branchBase other n s base)
  rw [←eq] at ol oh
  have fits := ContributionRows.branch_fits n s
  cases neg <;> cases other <;>
    simp only [start,orStart,branchBase,signSpan,ite_false,ite_true,Bool.false_eq_true] at lo hi ol oh fits <;> omega

/-- One physical machine reads every gate and every valid incoming wire
of the integer adders in the transformer. A query one past the last wire
still returns the direction, cutoff and exact fan-in. -/
theorem dispatched_integer_adder (r : WidthRule) (k : Nat) (hs : List Nat) :
    let d := completeDescription r k hs
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine)
      (other : Region → Block (Projection.registers r k hs d)) (xs : List Unit) (stage : SumBank.Stage) (neg : Bool)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 →
      let n := xs.length
      let s := r.bits n
      let w := magnitudeWidth n s+1
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      ∀ j : Fin ((IntegerAdder.sumNet n w w).parallel n).size,
      ∃ u : Fin full.size, n*k+1+u.val=start neg n s base+j.val ∧
        ∀ wanted≤(netRow full u).arity, LocalBanks.Reads (reserve := Projection.reserve r d) r k hs
          (Projection.machine r k hs d embedding δ other) xs (start neg n s base+j.val) wanted A (netRow full u) := by
  intro d
  obtain ⟨A,read⟩ := Projection.dispatched_gate r k hs d (slotCap r)
  refine ⟨A,?_⟩
  intro embedding δ other xs stage neg φ op before L after head arch pos n s w full prior base j
  let loc := start neg n s base
  let a := loc+j.val
  let first := loc+tailOffset n w
  obtain ⟨u,place,_⟩ := full_row stage neg pos φ op before L after head j
  change n*k+1+u.val=a at place
  obtain ⟨lo,last,side⟩ := adder_limits neg n s base j
  change a<branchBase neg n s base+signSpan n s at last
  have limit : a<base+(signSpan n s+signSpan n s) := by cases neg <;> simp only [branchBase,signSpan,ite_true,ite_false,Bool.false_eq_true] at last ⊢ <;> omega
  have hi := Nat.lt_of_lt_of_le limit (Nat.add_le_add_left (ContributionRows.Literals.branch_span_le_body r n pos) base)
  have miss := misses_lookup neg n s base a (Nat.le_add_right ..) last
  refine ⟨u,place,?_⟩
  intro wanted slot
  let e := Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,origin,size⟩ := ContributionRows.Literals.body_region r k n hs stage φ op before L after head arch
  have org := (ContributionRows.Literals.regionStart_value r k n a wanted hs pre post e split (origin ▸ lo) (origin ▸ (size ▸ hi))).trans origin
  let src := regionStart r k hs
  let startExpr := selectedBase r src+fieldE (tailOffsetF r)
  let v := env n a wanted
  have fe : startExpr.value v=first := by
    change (selectedBase r src).value v+(fieldE (tailOffsetF r)).value v=_
    rw [chosen r src neg n a wanted base org side,lifted,off_value]
  have stop : (startExpr+fieldE (tailSizeF r)).value v=first+tailSize n w := by rw [Shape.value_add,fe,lifted,size_value]
  have endAt : a<first+tailSize n w := by
    have bound := Nat.lt_of_lt_of_eq j.isLt (adder_size n w)
    dsimp only [a,first]; omega
  have call (bound : (netRow full u).arity≤(slotCap r).value (fields n))
      (onMiss : (¬∃ (sgn : Bool) (g : Projection.Gate n w), a=g.addr sgn base) → Describes d n a wanted (netRow full u)) :
      LocalBanks.Reads (reserve := Projection.reserve r d) r k hs (Projection.machine r k hs d embedding δ other) xs a wanted A (netRow full u) :=
    place ▸ read embedding δ other xs stage φ op before L after head wanted arch pos u (place ▸ lo) (place ▸ hi)
      (Nat.le_trans slot bound) (place ▸ miss) (place ▸ onMiss)
  have same (z : Fin full.size) (addr : n*k+1+z.val=a) : u=z := Fin.ext (Nat.add_left_cancel (place.trans addr.symm))
  rcases covers j with ⟨g,num⟩ | ⟨g,num⟩
  · obtain ⟨z,addr,rowEq⟩ := full_column stage neg pos φ op before L after head g
    have haddr : a=loc+g.index := congrArg (loc+·) num.symm
    have output := same z (addr.trans haddr.symm) ▸ rowEq
    have maxFan := arity_le (base := loc) (dataBase := orStart (branchBase neg n s base) n (width s)) g
    apply call
    · rw [output,cap_value]; exact Nat.le_trans maxFan (by omega)
    · intro _
      have beforeTail : a<first := by
        have small : g.index<tailOffset n w := by
          cases g with
          | zero c => have := c.isLt; dsimp [ColumnGate.index,tailOffset,pairsOffset]; omega
          | bound dir c t v => have := (address c (address t v)).isLt; cases dir <;> dsimp [ColumnGate.index,tailOffset,pairsOffset,bankWidth] <;> omega
          | equal c t v => have := (address c (address t v)).isLt; dsimp [ColumnGate.index,tailOffset,pairsOffset,bankWidth]; omega
          | neighbors c t v old => exact Nat.add_lt_add_left (address c (address t (address v old))).isLt _
        rw [haddr]; exact Nat.add_lt_add_left small loc
      change Describes (SumSelection.before startExpr _ _) n a wanted _
      rw [before_spec]; change (if a<startExpr.value v then _ else _)
      rw [fe,ite_eq_left beforeTail,output]
      exact haddr ▸ routed r k hs n base wanted neg g (haddr ▸ org)
  · have haddr : a=first+g.index := by dsimp [a,first]; rw [←num,Nat.add_assoc]
    cases g with
    | scan g =>
      obtain ⟨z,addr,rowEq⟩ := Projection.full_projection stage neg pos φ op before L after head g
      have output := same z (addr.trans haddr.symm) ▸ rowEq
      apply call
      · rw [output,cap_value]; exact Nat.le_trans (g.arity_le neg base) (by omega)
      · exact fun no => False.elim (no ⟨neg,g,haddr⟩)
    | direct g =>
      obtain ⟨z,addr,rowEq⟩ := full_tail stage neg pos φ op before L after head g
      have output := same z (addr.trans haddr.symm) ▸ rowEq
      apply call
      · rw [output,cap_value]; exact Nat.le_trans (tail_arity g first) (by change w+2≤w+totals n*totals n+totals n+2; omega)
      · intro _
        have afterFirst : first≤a := haddr ▸ Nat.le_add_right ..
        change Describes (SumSelection.before startExpr _ (SumSelection.before (startExpr+fieldE (tailSizeF r)) _ _)) n a wanted _
        rw [before_spec]; change (if a<startExpr.value v then _ else _)
        rw [fe,ite_eq_right (Nat.not_lt_of_ge afterFirst),before_spec]
        change (if a<(startExpr+fieldE (tailSizeF r)).value v then _ else _)
        rw [stop,ite_eq_left endAt,output]
        have we : (fieldE (Dimensions.accumulatorWidth r)).value v=w := (lifted _).trans (Dimensions.accumulatorWidth_value ..)
        exact haddr ▸ Tail.describes g first wanted startExpr _ (haddr ▸ fe) (haddr ▸ we)

/-- Outside the two actual integer adders the tail handler leaves the
previous sum-row description in force. -/
theorem describes_outside (r : WidthRule) (k : Nat) (hs : List Nat) (n base a j : Nat) (row : Row)
    (org : (regionStart r k hs).value (env n a j)=base)
    (outside : ¬∃ (neg : Bool) (u : Fin ((IntegerAdder.sumNet n (magnitudeWidth n (r.bits n)+1)
      (magnitudeWidth n (r.bits n)+1)).parallel n).size), a=start neg n (r.bits n) base+u.val)
    (old : Describes (Truncation.combined r k hs) n a j row) :
    Describes (completeDescription r k hs) n a j row := by
  let s := r.bits n
  let w := magnitudeWidth n s+1
  let neg := decide (base+signSpan n s≤a)
  let loc := start neg n s base
  have h := chosen r (regionStart r k hs) neg n a j base org rfl
  rw [completeDescription,before_spec,Shape.value_add,h,lifted,off_value]
  split
  · exact old
  · rename_i afterStart
    rw [before_spec,Shape.value_add,Shape.value_add,h,lifted,off_value,lifted,size_value]
    split
    · rename_i beforeEnd
      apply False.elim
      apply outside
      have ge : loc+tailOffset n w≤a := Nat.le_of_not_gt afterStart
      have lt : a<loc+tailOffset n w+tailSize n w := beforeEnd
      refine ⟨neg,⟨a-loc,?_⟩,by change a=loc+(a-loc); omega⟩
      rw [adder_size]; change a-loc<tailOffset n w+tailSize n w; omega
    · exact old

#print axioms dispatched_integer_adder
end Threshold.Layout.Adder
