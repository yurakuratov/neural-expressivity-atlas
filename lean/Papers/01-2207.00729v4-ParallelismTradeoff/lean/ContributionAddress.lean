import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionGateReader
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerDispatch

/-! Decode an absolute address within a sum body. Both sign branches lay out
the lookup gates by gate type, then by row, token and column. -/
namespace Threshold.Layout.ContributionRows
open FloatAccumulator (width magnitudeWidth)
open ScoreWires (WidthRule)
open Dimensions (Field Formula fields)

inductive Argument where | field (f : Field) | address | bank
abbrev Expr := Shape Argument

def env (n addr base : Nat) : Argument → Nat
  | .field f => fields n f
  | .address => addr
  | .bank => base

private def lift (e : Formula) : Expr := e.map .field
private theorem lifted (e : Formula) : (lift e).value (env n addr base)=e.value (fields n) :=
  e.value_map ..

def signSpan (n s : Nat) := n*(positive n s).size
def orStart (base n p : Nat) := base+n*(n*p)+n*(n*2^p)

theorem span_value (r : WidthRule) :
    (Dimensions.signedBranchSize r).value (fields n)=(positive n (r.bits n)).size := by
  rw [Dimensions.signedBranch_value]
  let s := r.bits n
  let w := magnitudeWidth n s+1
  have add : (IntegerAdder.sumNet n w w).size=1+IntegerAdder.gateCount w (n.log2+1) (n*2^(n.log2+1)+1) := by
    simp only [IntegerAdder.sumNet,Net.size,(IntegerAdder.circuit_cost ..).2,IntegerAdder.gateCount,Nat.zero_add,Nat.add_zero]
  simp only [positive,Net.size,FloatAccumulator.sumCircuit,Net.ofDNF_size,SharedDNF.Embedding.circuit_size,
    (FloatTruncation.circuit_cost ..).2,Nat.zero_add]
  rw [add]

theorem branch_fits (n s : Nat) :
    n*(n*width s)+n*(n*2^width s)+n*(n*(magnitudeWidth n s+1)) ≤ signSpan n s := by
  let r : WidthRule := ⟨0,s⟩
  have eq := (span_value (n := n) r).symm.trans (Dimensions.signedBranch_value r)
  have bits : r.bits n=s := by simp [r,ScoreWires.WidthRule.bits]
  rw [bits] at eq
  unfold signSpan
  rw [eq]
  simp only [Nat.mul_add]
  omega

structure Coordinates (α : Type) where
  tag : α
  precision : α
  rows : α
  column : α
  first : α

/-- Tags 1 and 2 select the positive and negated summands; tag 0 returns
control to the handler for the other internal arithmetic gates. -/
def coordinates (r : WidthRule) : Coordinates Expr :=
  let n : Expr := .var (.field .length)
  let a : Expr := .var .address
  let bank : Expr := .var .bank
  let w := lift (Dimensions.accumulatorWidth r)
  let rows := lift (Dimensions.rows r)
  let mid := bank+n*lift (Dimensions.signedBranchSize r)
  let choose (pos neg : Expr) := Shape.ifZero (.bin .minus mid a) neg pos
  let loc := choose bank mid
  let terms := loc+n*(n*lift (Dimensions.stateWidth r))
  let start := terms+n*(n*rows)
  let stop := start+n*(n*w)
  let idx := Shape.bin .minus a start
  let tag := Shape.ifZero (.bin .minus start a)
    (.ifZero (.bin .minus stop a) 0 (choose 1 2)) 0
  ⟨tag,lift (Dimensions.precision r),rows,.bin .remainder idx w,terms+rows*(.bin .quotient idx w)⟩

def branchTag (negative : Bool) := if negative then 2 else 1

private def evaluate (c : Coordinates Expr) (v : Argument → Nat) : Coordinates Nat :=
  ⟨c.tag.value v,c.precision.value v,c.rows.value v,c.column.value v,c.first.value v⟩

private theorem coordinates_value (r : WidthRule) (n addr base : Nat) :
    let s := r.bits n
    let w := magnitudeWidth n s+1
    let mid := base+signSpan n s
    let neg := decide (mid ≤ addr)
    let loc := branchBase neg n s base
    let start := orStart loc n (width s)
    let i := addr-start
    evaluate (coordinates r) (env n addr base) =
      ⟨if start ≤ addr ∧ addr < start+n*(n*w) then branchTag neg else 0,
        s,2^width s,i%w,loc+n*(n*width s)+2^width s*(i/w)⟩ := by
  have test (t x y : Expr) : (Shape.ifZero t x y).value (env n addr base) =
      (if t.value (env n addr base)=0 then x.value (env n addr base) else y.value (env n addr base)) := rfl
  have op (o) (x y : Expr) : (Shape.bin o x y).value (env n addr base) =
      o.apply (x.value (env n addr base)) (y.value (env n addr base)) := rfl
  simp only [evaluate,coordinates,test,Shape.value_add,Shape.value_mul,op,lifted,Shape.value_var,
    env,fields,span_value,Dimensions.accumulatorWidth_value,Dimensions.stateWidth_value,Dimensions.rows_value,
    Dimensions.precision_value,SharedDNF.UniformDNF.Controller.Op.apply,
    branchBase,branchTag,signSpan,decide_eq_true_eq,orStart]
  have subz (x y : Nat) : x.sub y=0 ↔ x ≤ y := Nat.sub_eq_zero_iff_le
  simp only [subz,show Shape.value (env n addr base) (0 : Expr)=0 from rfl,
    show Shape.value (env n addr base) (1 : Expr)=1 from rfl,show Shape.value (env n addr base) (2 : Expr)=2 from rfl]
  congr 1
  have interval (start stop tag : Nat) :
      (if start ≤ addr then (if stop ≤ addr then 0 else tag) else 0) =
        (if start ≤ addr ∧ addr < stop then tag else 0) := by
    by_cases lo : start ≤ addr <;> by_cases hi : addr < stop <;> simp [lo,hi,Nat.not_lt.symm]
  exact interval ..

private theorem flat_bound (copy tok : Fin n) : n*copy.val+tok.val < n*n := by
  have step := Nat.mul_le_mul_left n copy.isLt
  rw [Nat.mul_succ] at step
  have := tok.isLt
  omega

private theorem flat_addr (copy tok : Fin n) (col : Fin w) (p base : Nat) :
    gateAddr base n p w copy tok col = orStart base n p + (w*(n*copy.val+tok.val)+col.val) := by
  simp [gateAddr,orStart,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

private theorem flat_terms (copy tok : Fin n) (p base : Nat) :
    firstTerm base n p copy tok = base+n*(n*p)+2^p*(n*copy.val+tok.val) := by
  simp [firstTerm,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem gate_interval (copy tok : Fin n) (col : Fin w) (p base : Nat) :
    orStart base n p ≤ gateAddr base n p w copy tok col ∧
    gateAddr base n p w copy tok col < orStart base n p + n*(n*w) := by
  rw [flat_addr]
  have bound := Nat.mul_le_mul_left w (flat_bound copy tok)
  rw [Nat.mul_succ, Nat.mul_comm w (n*n),Nat.mul_assoc] at bound
  have := col.isLt
  omega

/-- The quotient is the flattened row/token pair. The remainder selects its
bit, including at the endpoints of each copy and of each sign branch. -/
theorem coordinates_correct (r : WidthRule) (n base : Nat) (negate : Bool) (copy tok : Fin n)
    (col : Fin (magnitudeWidth n (r.bits n)+1)) :
    let s := r.bits n
    let loc := branchBase negate n s base
    let addr := gateAddr loc n (width s) (magnitudeWidth n s+1) copy tok col
    let v := env n addr base
    let c := coordinates r
    c.tag.value v=branchTag negate ∧ c.precision.value v=s ∧ c.rows.value v=2^width s ∧
      c.column.value v=col.val ∧ c.first.value v=firstTerm loc n (width s) copy tok := by
  let s := r.bits n
  let w := magnitudeWidth n s+1
  let loc := branchBase negate n s base
  let addr := gateAddr loc n (width s) w copy tok col
  let start := orStart loc n (width s)
  let stop := start+n*(n*w)
  let mid := base+signSpan n s
  have ⟨lo,hi⟩ := gate_interval copy tok col (width s) loc
  change start ≤ addr at lo
  change addr < stop at hi
  have inSign : (mid ≤ addr) ↔ negate=true := by
    cases negate with
    | false =>
      have span := branch_fits n s
      change addr < base+n*(n*width s)+n*(n*2^width s)+n*(n*w) at hi
      simp only [Bool.false_eq_true,iff_false]
      dsimp only [mid,w] at *; omega
    | true =>
      have startAfter : mid ≤ start := by dsimp only [start,orStart,loc,branchBase,mid,signSpan]; simp only [ite_true]; omega
      simp [Nat.le_trans startAfter lo]
  have chosen : decide (mid ≤ addr)=negate := by simp only [inSign]; cases negate <;> rfl
  have idx : addr-start = w*(n*copy.val+tok.val)+col.val := by
    dsimp only [addr,start]; rw [flat_addr,Nat.add_sub_cancel_left]
  have wpos : 0<w := Nat.zero_lt_succ _
  have div : (addr-start)/w=n*copy.val+tok.val := by
    rw [idx,Nat.mul_add_div wpos,Nat.div_eq_of_lt col.isLt,Nat.add_zero]
  have rem : (addr-start)%w=col.val := by rw [idx,Nat.mul_add_mod,Nat.mod_eq_of_lt col.isLt]
  have vals := coordinates_value r n addr base
  have chosen' : decide (base+signSpan n (r.bits n) ≤ addr)=negate := chosen
  dsimp only at vals
  rw [chosen'] at vals
  change evaluate (coordinates r) (env n addr base) = (⟨if start ≤ addr ∧ addr < stop then branchTag negate else 0,s,2^width s,
    (addr-start)%w,loc+n*(n*width s)+2^width s*((addr-start)/w)⟩ : Coordinates Nat) at vals
  rw [ite_eq_left ⟨lo,hi⟩,rem,div,←flat_terms] at vals
  exact ⟨congrArg Coordinates.tag vals,congrArg Coordinates.precision vals,congrArg Coordinates.rows vals,
    congrArg Coordinates.column vals,congrArg Coordinates.first vals⟩

/-- Exactly the contribution output addresses take one of the two scan
branches. An empty sequence has no such addresses. The dispatcher only
calls this decoder inside a nonempty sum body. -/
theorem fallback_iff (r : WidthRule) (n addr base : Nat) :
    let s := r.bits n
    let w := magnitudeWidth n s+1
    (coordinates r).tag.value (env n addr base)=0 ↔
      ¬ ∃ (negate : Bool) (copy tok : Fin n) (col : Fin w),
        addr=gateAddr (branchBase negate n s base) n (width s) w copy tok col := by
  let s := r.bits n
  let w := magnitudeWidth n s+1
  let mid := base+signSpan n s
  let neg := decide (mid ≤ addr)
  let loc := branchBase neg n s base
  let start := orStart loc n (width s)
  constructor
  · rintro zero ⟨b,i,j,c,eq⟩
    subst addr
    have tag := (coordinates_correct r n base b i j c).1
    rw [zero] at tag
    cases b <;> contradiction
  · intro noGate
    have outside : ¬(start ≤ addr ∧ addr < start+n*(n*w)) := by
      rintro ⟨lo,hi⟩
      let x : Fin (n*(n*w)) := ⟨addr-start,by omega⟩
      let i := SharedDNF.Embedding.block x
      let y := SharedDNF.Embedding.offset x
      let j := SharedDNF.Embedding.block y
      let c := SharedDNF.Embedding.offset y
      have first : (n*w)*i.val+y.val=x.val := Nat.div_add_mod ..
      have second : w*j.val+c.val=y.val := Nat.div_add_mod ..
      apply noGate ⟨neg,i,j,c,?_⟩
      change addr=start+(n*w)*i.val+(w*j.val+c.val)
      rw [Nat.add_assoc,second,first]
      change addr=start+(addr-start); omega
    have t := congrArg Coordinates.tag (coordinates_value r n addr base)
    change _ = (if start ≤ addr ∧ addr < start+n*(n*w) then branchTag neg else 0) at t
    exact t.trans (ite_eq_right outside)

#print axioms coordinates_correct
#print axioms fallback_iff
end Threshold.Layout.ContributionRows
