import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderColumns
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedSelection

namespace Threshold.Layout.Adder
open FormulaReader (Expr Description Describes env)
open Dimensions (fields)
open ScoreWires (WidthRule)
open FloatAccumulator (width magnitudeWidth)
open SharedDNF.Embedding (address block offset)
open ContributionRows (orStart branchBase signSpan)
open SumSelection (before before_spec)

private def field (f : Dimensions.Formula) : Expr := f.map FormulaReader.Argument.field
private def len : Expr := .var (.field .length)
private def kE : Expr := (.var (.field .logarithm))+1
private def radix : Expr := (.var (.field .power))*2
private def totalE := len*radix+1
private def addr : Expr := .var .address
private def slot : Expr := .var .slot
private abbrev sub (x y : Expr) := Shape.bin .minus x y
private abbrev quot (x y : Expr) := Shape.bin .quotient x y
private abbrev remE (x y : Expr) := Shape.bin .remainder x y

private theorem lifted (f : Dimensions.Formula) : (field f).value (env n a j)=f.value (fields n) := f.value_map ..
private theorem radix_value : radix.value (env n a j)=2^radixBits n := (Nat.pow_succ 2 _).symm
private theorem totals_value : totalE.value (env n a j)=totals n := by
  change n*radix.value _+1=_
  rw [radix_value]

private def bankE (r : WidthRule) := len*(field (Dimensions.accumulatorWidth r)*totalE)
private theorem bank_value (r : WidthRule) : (bankE r).value (env n a j)=bankWidth n (magnitudeWidth n (r.bits n)+1) := by
  simp only [bankE,Shape.value_mul,lifted,Dimensions.accumulatorWidth_value,totals_value]; rfl

private def wireExpr (w input first c t : Expr) : Expr :=
  let repeats := sub radix 1
  let tok := quot slot repeats
  let b := kE*t+Shape.log2 ((remE slot repeats)+1)
  .ifZero (sub w b) (first+c) (input+(len*w*c+(w*tok+b)))

private theorem wire_value (w input first c t : Expr) :
    let v := env n a j
    (wireExpr w input first c t).value v=countWire n (w.value v) (input.value v) (first.value v) (c.value v) (t.value v) j := by
  intro v
  let b := radixBits n*t.value v+(j%(2^radixBits n-1)+1).log2
  have rv : radix.value v=2^radixBits n := radix_value
  unfold wireExpr countWire
  change (if w.value v-(radixBits n*t.value v+(j%(radix.value v-1)+1).log2)=0 then _ else _) = _
  simp only [Shape.value_add,Shape.value_mul]
  change (if w.value v-(radixBits n*t.value v+(j%(radix.value v-1)+1).log2)=0 then first.value v+c.value v else
    input.value v+(n*w.value v*c.value v+(w.value v*(j/(radix.value v-1))+(radixBits n*t.value v+(j%(radix.value v-1)+1).log2))))=_
  simp only [rv,Nat.sub_eq_zero_iff_le,←Nat.not_lt,ite_not]

private def thresholdD (r : WidthRule) (dir : Direction) (input first begin : Expr) : Description :=
  let w := field (Dimensions.accumulatorWidth r)
  let f := sub addr begin
  let inside := remE f (w*totalE)
  ⟨(match dir with | .atLeast => 0 | .atMost => 1), remE inside totalE,len*sub radix 1,
    wireExpr w input first (quot f (w*totalE)) (quot inside totalE)⟩

private def equalD (first span begin : Expr) : Description :=
  let i := sub addr begin
  ⟨0,2,2,.ifZero slot (first+i) (first+span+i)⟩

private def neighborD (r : WidthRule) (equalStart begin : Expr) : Description :=
  let w := field (Dimensions.accumulatorWidth r)
  let M := totalE
  let f := sub addr begin
  let c := quot f (w*(M*M))
  let localIdx := remE f (w*(M*M))
  let t := quot localIdx (M*M)
  let pair := remE localIdx (M*M)
  let old := M*(sub t 1)+remE pair M
  ⟨0,2,2,equalStart+((w*M)*c+.ifZero slot (M*t+quot pair M) old)⟩

def columnDescription (r : WidthRule) (input origin : Expr) : Description :=
  let first := origin+len
  let span := bankE r
  let high := first+span
  let eq := high+span
  let pairs := eq+span
  before first ⟨0,1,0,0⟩ (before high (thresholdD r .atLeast input origin first)
    (before eq (thresholdD r .atMost input origin high) (before pairs (equalD first span eq) (neighborD r eq pairs))))

private theorem unflat (f w : Expr) (c : Fin n) (i : Fin k) (h : f.value v=(address c i).val) (hw : w.value v=k) :
    (quot f w).value v=c.val ∧ (remE f w).value v=i.val := by
  change f.value v/w.value v=c.val ∧ f.value v%w.value v=i.val
  rw [hw,h]
  exact ⟨congrArg Fin.val (SharedDNF.Embedding.block_address c i),congrArg Fin.val (SharedDNF.Embedding.offset_address c i)⟩

private theorem threshold_spec (r : WidthRule) (neg : Direction) (n a j base dataBase : Nat) (input origin begin : Expr)
    (c : Fin n) (t : Fin (magnitudeWidth n (r.bits n)+1)) (v : Fin (totals n)) :
    let e := env n a j
    input.value e=dataBase → origin.value e=base → a-begin.value e=(address c (address t v)).val →
    Describes (thresholdD r neg input origin begin) n a j (columnSpec dataBase base (.bound neg c t v)) := by
  intro e hi ho off
  let w := field (Dimensions.accumulatorWidth r)
  let f := sub addr begin
  have hw : w.value e=magnitudeWidth n (r.bits n)+1 := (lifted _).trans (Dimensions.accumulatorWidth_value r)
  have hm : totalE.value e=totals n := totals_value
  obtain ⟨cq,cr⟩ := unflat (v := e) f (w*totalE) c (address t v) off (by rw [Shape.value_mul,hw,hm])
  obtain ⟨tq,vr⟩ := unflat (remE f (w*totalE)) totalE t v cr hm
  refine ⟨by cases neg <;> rfl,vr,?_,?_⟩
  · change n*(radix.value e-1)=_; rw [radix_value]; rfl
  · intro b h
    change (wireExpr w input origin (quot f (w*totalE)) (quot (remE f (w*totalE)) totalE)).value e=_
    rw [wire_value,hw,hi,ho,cq,tq]; exact congrArg (countWire n _ dataBase base c.val t.val) h.symm

private theorem neighbor_spec (r : WidthRule) (n a j base dataBase : Nat) (eq begin : Expr)
    (c : Fin n) (t : Fin (magnitudeWidth n (r.bits n)+1)) (v prev : Fin (totals n)) :
    let w := magnitudeWidth n (r.bits n)+1
    let e := env n a j
    eq.value e=base+n+2*bankWidth n w → a-begin.value e=(address c (address t (address v prev))).val →
    Describes (neighborD r eq begin) n a j (columnSpec dataBase base (.neighbors c t v prev)) := by
  intro w e he off
  let wid := field (Dimensions.accumulatorWidth r)
  let f := sub addr begin
  let M2 := totalE*totalE
  let localIdx := remE f (wid*M2)
  let pair := remE localIdx M2
  have hw : wid.value e=w := (lifted _).trans (Dimensions.accumulatorWidth_value r)
  have hm : totalE.value e=totals n := totals_value
  have h2 : M2.value e=totals n*totals n := by rw [Shape.value_mul,hm]
  obtain ⟨cq,cr⟩ := unflat (v := e) f (wid*M2) c (address t (address v prev)) off (by rw [Shape.value_mul,hw,h2])
  obtain ⟨tq,tr⟩ := unflat localIdx M2 t (address v prev) cr h2
  obtain ⟨vq,pr⟩ := unflat pair totalE v prev tr hm
  refine ⟨rfl,rfl,rfl,?_⟩
  intro b h
  change eq.value e+((wid.value e*totalE.value e)*(quot f (wid*M2)).value e+
    (if j=0 then totalE.value e*(quot localIdx M2).value e+(quot pair totalE).value e
     else totalE.value e*((quot localIdx M2).value e-1)+(remE pair totalE).value e))=_
  rw [he,hw,hm,cq,tq,vq,pr,←h]; rfl

theorem column_describes (r : WidthRule) (n base dataBase wanted : Nat) (input origin : Expr)
    (g : ColumnGate n (magnitudeWidth n (r.bits n)+1)) :
    let a := base+g.index
    let e := env n a wanted
    input.value e=dataBase → origin.value e=base →
    Describes (columnDescription r input origin) n a wanted (columnSpec dataBase base g) := by
  intro a e hi ho
  let w := magnitudeWidth n (r.bits n)+1
  let B := bankWidth n w
  let first := origin+len
  let high := first+bankE r
  let eq := high+bankE r
  let pairs := eq+bankE r
  have bv : (bankE r).value e=B := bank_value r
  have fv : first.value e=base+n := by rw [Shape.value_add,ho]; rfl
  have hv : high.value e=base+n+B := by rw [Shape.value_add,fv,bv]
  have ev : eq.value e=base+n+2*B := by rw [Shape.value_add,hv,bv]; omega
  have pv : pairs.value e=base+n+3*B := by rw [Shape.value_add,ev,bv]; omega
  change Describes (before first _ (before high _ (before eq _ (before pairs _ _)))) n a wanted _
  simp only [before_spec]
  rw [fv,hv,ev,pv]
  dsimp only [a,e] at *
  cases g with
  | zero c =>
    simp only [ColumnGate.index]
    rw [ite_eq_left (show base+c.val<base+n from Nat.add_lt_add_left c.isLt _)]
    exact ⟨rfl,rfl,rfl,fun j => j.elim0⟩
  | bound dir c t v =>
    have lt : (address c (address t v)).val<B := (address c (address t v)).isLt
    cases dir <;> simp only [ColumnGate.index,Nat.add_zero] at *
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      apply threshold_spec r .atLeast n _ wanted base dataBase input origin first c t v hi ho
      rw [fv]; omega
    · rw [ite_eq_right (by dsimp only [B,w] at *; omega),ite_eq_right (by dsimp only [B,w] at *; omega),ite_eq_left (by dsimp only [B,w] at *; omega)]
      apply threshold_spec r .atMost n _ wanted base dataBase input origin high c t v hi ho
      rw [hv]; dsimp only [B,w]; omega
  | equal c t v =>
    have lt : (address c (address t v)).val<B := (address c (address t v)).isLt
    simp only [ColumnGate.index] at *
    rw [ite_eq_right (by dsimp only [B,w] at *; omega),ite_eq_right (by dsimp only [B,w] at *; omega),
      ite_eq_right (by dsimp only [B,w] at *; omega),ite_eq_left (by dsimp only [B,w] at *; omega)]
    let e := env n (base+(ColumnGate.equal c t v).index) wanted
    change eq.value e=base+n+2*B at ev
    change first.value e=base+n at fv
    change (bankE r).value e=B at bv
    have off : (sub addr eq).value e=(address c (address t v)).val := by
      change base+(n+2*B+(address c (address t v)).val)-eq.value e=_
      rw [ev]; omega
    refine ⟨rfl,rfl,rfl,?_⟩
    intro j h
    change (if wanted=0 then first.value e+(sub addr eq).value e else first.value e+(bankE r).value e+(sub addr eq).value e)=_
    rw [fv,bv,off,←h]; rfl
  | neighbors c t v old =>
    simp only [ColumnGate.index] at *
    rw [ite_eq_right (by dsimp only [B,w] at *; omega),ite_eq_right (by dsimp only [B,w] at *; omega),
      ite_eq_right (by dsimp only [B,w] at *; omega),ite_eq_right (by dsimp only [B,w] at *; omega)]
    apply neighbor_spec r n _ wanted base dataBase eq pairs c t v old ev
    rw [pv]; dsimp only [B,w]; omega

def spanE (r : WidthRule) := len*field (Dimensions.signedBranchSize r)
private def dataE (r : WidthRule) (branch : Expr) :=
  branch+len*(len*field (Dimensions.stateWidth r))+len*(len*field (Dimensions.rows r))
def startE (r : WidthRule) (branch : Expr) :=
  dataE r branch+len*(len*field (Dimensions.accumulatorWidth r))

/-- Dispatch by signed branch, then by the end of its contribution lookup.
The enclosing truncation reader handles the suffix of each branch. -/
def route (r : WidthRule) (base : Expr) (old : Description) : Description :=
  let run (b : Expr) := before (startE r b) old (columnDescription r (dataE r b) (startE r b))
  let mid := base+spanE r
  before mid (run base) (before (mid+spanE r) (run mid) old)

theorem span_value (r : WidthRule) : (spanE r).value (env n a j)=signSpan n (r.bits n) := by
  rw [spanE,Shape.value_mul,lifted,ContributionRows.span_value]; rfl

private theorem data_value (r : WidthRule) (b : Expr) (h : b.value (env n a j)=branch) :
    (dataE r b).value (env n a j)=orStart branch n (width (r.bits n)) := by
  simp only [dataE,Shape.value_add,Shape.value_mul,lifted,Dimensions.stateWidth_value,Dimensions.rows_value,h]; rfl

theorem start_value (r : WidthRule) (b : Expr) (h : b.value (env n a j)=branchBase neg n (r.bits n) base) :
    (startE r b).value (env n a j)=start neg n (r.bits n) base := by
  simp only [startE,Shape.value_add,Shape.value_mul,data_value r b h,lifted,Dimensions.accumulatorWidth_value]; rfl

theorem mid_value (r : WidthRule) (src : Expr) (h : src.value (env n a j)=base) :
    (src+spanE r).value (env n a j)=base+signSpan n (r.bits n) := by rw [Shape.value_add,h,span_value]

private theorem route_spec (r : WidthRule) (src : Expr) (old : Description) (gate : Row) (h : src.value (env n a j)=base) :
    Describes (route r src old) n a j gate ↔
    if a<base+signSpan n (r.bits n) then
      (if a<start false n (r.bits n) base then Describes old n a j gate
       else Describes (columnDescription r (dataE r src) (startE r src)) n a j gate)
    else if a<base+signSpan n (r.bits n)+signSpan n (r.bits n) then
      (if a<start true n (r.bits n) base then Describes old n a j gate else
        Describes (columnDescription r (dataE r (src+spanE r)) (startE r (src+spanE r))) n a j gate)
    else Describes old n a j gate := by
  have lo : src.value (env n a j)=branchBase false n (r.bits n) base := h
  have hi : (src+spanE r).value (env n a j)=branchBase true n (r.bits n) base := mid_value r src h
  simp only [route,before_spec,start_value r src lo,start_value r _ hi,Shape.value_add,h,span_value]

private theorem literal_lt (g : ContributionRows.LiteralGate n (width s)) (neg : Bool) :
    branchBase neg n s base+g.index < start neg n s base := by
  unfold start orStart
  cases g with
  | negation c i => have lt := (address c i).isLt; simp only [ContributionRows.LiteralGate.index]; omega
  | term c i => have lt := (address c i).isLt; simp only [ContributionRows.LiteralGate.index]; omega

theorem preserves (r : WidthRule) (src : Expr) (old : Description) (g : SumSelection.Target n (width (r.bits n))) (gate : Row)
    (h : src.value (env n (g.addr base) j)=base) (ok : Describes old n (g.addr base) j gate) :
    Describes (route r src old) n (g.addr base) j gate := by
  let s := r.bits n
  rw [route_spec r src old gate h]
  cases g with
  | literal neg t =>
    have lt : t.index<signSpan n s := ContributionRows.Literals.literal_before_end t
    cases neg with
    | false =>
      have mid : (SumSelection.Target.literal false t).addr base<base+signSpan n s := Nat.add_lt_add_left lt _
      rw [ite_eq_left mid,ite_eq_left (show (SumSelection.Target.literal false t).addr base<_ from literal_lt t false)]; exact ok
    | true =>
      have mid : ¬(SumSelection.Target.literal true t).addr base<base+signSpan n s := Nat.not_lt_of_ge (Nat.le_add_right ..)
      have last : (SumSelection.Target.literal true t).addr base<base+signSpan n s+signSpan n s := Nat.add_lt_add_left lt _
      rw [ite_eq_right mid,ite_eq_left last,ite_eq_left (show (SumSelection.Target.literal true t).addr base<_ from literal_lt t true)]; exact ok
  | selector t =>
    have last : base+signSpan n s+signSpan n s ≤ (SumSelection.Target.selector t).addr base := by
      change _≤base+(signSpan n s+signSpan n s)+_; omega
    have mid : ¬(SumSelection.Target.selector t).addr base<base+signSpan n s := by omega
    rw [ite_eq_right mid,ite_eq_right (Nat.not_lt_of_ge last)]; exact ok

/-- The adder ends where its branch starts truncating the exact integer sum. -/
theorem end_eq (neg : Bool) (n s base : Nat) :
    let w := magnitudeWidth n s+1
    start neg n s base+((IntegerAdder.sumNet n w w).parallel n).size=Truncation.start neg n s base := by
  dsimp only
  rw [Truncation.start_eq,(Net.parallel_cost ..).1,(Net.parallel_cost ..).1]
  simp only [start,orStart,FloatAccumulator.sumCircuit,Net.size,Net.ofDNF_size,SharedDNF.Embedding.circuit_size,Nat.mul_add,Nat.add_assoc]

theorem limits (n s base : Nat) (neg : Bool) (g : ColumnGate n (magnitudeWidth n s+1)) :
    let a := start neg n s base+g.index
    start neg n s base≤a ∧ a<Truncation.start neg n s base ∧ a<branchBase neg n s base+signSpan n s := by
  obtain ⟨i,num,_⟩ := local_row n (magnitudeWidth n s+1) 0 0 g
  have lt := Nat.add_lt_add_left i.isLt (start neg n s base)
  rw [num,end_eq] at lt
  exact ⟨Nat.le_add_right ..,lt,Nat.lt_of_lt_of_le lt (Nat.sub_le ..)⟩

theorem hits (r : WidthRule) (src : Expr) (old : Description) (neg : Bool) (n base j : Nat)
    (g : ColumnGate n (magnitudeWidth n (r.bits n)+1)) :
    let s := r.bits n
    let loc := start neg n s base
    let a := loc+g.index
    src.value (env n a j)=base → Describes (route r src old) n a j (columnSpec (orStart (branchBase neg n s base) n (width s)) loc g) := by
  intro s loc a h
  rw [route_spec r src old _ h]
  have ⟨lo,_,hi⟩ := limits n s base neg g
  cases neg with
  | false =>
    change a<base+signSpan n s at hi
    rw [ite_eq_left hi,ite_eq_right (show ¬a<loc from Nat.not_lt_of_ge lo)]
    exact column_describes r n loc _ j _ _ g (data_value r src h) (start_value r src (neg := false) h)
  | true =>
    have mid : ¬a<base+signSpan n s := by change ¬(base+signSpan n s+_+_+_+_)<_; omega
    change a<base+signSpan n s+signSpan n s at hi
    rw [ite_eq_right mid,ite_eq_left hi,ite_eq_right (show ¬a<loc from Nat.not_lt_of_ge lo)]
    have org : (src+spanE r).value (env n a j)=branchBase true n s base := mid_value r src h
    exact column_describes r n loc _ j _ _ g (data_value r _ org) (start_value r _ org)

#print axioms hits
end Threshold.Layout.Adder
