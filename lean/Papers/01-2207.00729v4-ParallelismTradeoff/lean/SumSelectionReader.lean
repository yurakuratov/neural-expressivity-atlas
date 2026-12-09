import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumSelectionRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedArithmetic

namespace Threshold.Layout.SumSelection
open FloatAccumulator (width magnitudeWidth)
open SharedDNF.Embedding (address)
open ScoreWires (WidthRule)
open Dimensions (fields)
open FormulaReader (Expr Description)
open ContributionRows (signSpan branchBase)
open ContributionRows.Literals (regionStart)

private def lift (f : Dimensions.Formula) : Expr := f.map FormulaReader.Argument.field
private def len : Expr := .var (.field .length)
private def spanExpr (r : WidthRule) : Expr := len*lift (Dimensions.signedBranchSize r)
def startExpr (r : WidthRule) (base : Expr) := base+(spanExpr r+spanExpr r)

private theorem lifted (f : Dimensions.Formula) : (lift f).value (FormulaReader.env n addr slot)=f.value (fields n) := f.value_map ..
private theorem span_value (r : WidthRule) : (spanExpr r).value (FormulaReader.env n addr slot)=signSpan n (r.bits n) := by
  rw [spanExpr,Shape.value_mul,lifted,ContributionRows.span_value]; rfl
theorem start_value (r : WidthRule) (base : Expr) :
    (startExpr r base).value (FormulaReader.env n addr slot)=start n (r.bits n) (base.value (FormulaReader.env n addr slot)) := by
  simp only [startExpr,Shape.value_add,span_value,start]

private def signExpr (r : WidthRule) (base copy : Expr) :=
  let p := lift (Dimensions.stateWidth r)
  let w := lift (Dimensions.accumulatorWidth r)
  let stride := w*((.var (.field .logarithm))+1)
  let endPos := base+spanExpr r
  let exactEnd := Shape.bin .minus endPos (len*(w+w+p*w+p))
  .bin .minus exactEnd (len*stride) + (stride*copy+.bin .minus w 1)

private theorem sign_value (r : WidthRule) (base copy : Expr) :
    let v := FormulaReader.env n addr slot
    (signExpr r base copy).value v=signAddress n (r.bits n) (base.value v) (copy.value v) := by
  let v := FormulaReader.env n addr slot
  have sub (a b : Expr) : (Shape.bin .minus a b).value v=a.value v-b.value v := rfl
  dsimp only
  change Shape.value v _=_
  simp only [signExpr,sub,Shape.value_add,Shape.value_mul,v,lifted,span_value,Dimensions.stateWidth_value,Dimensions.accumulatorWidth_value]
  rfl

/-- Compare the absolute address with an exclusive end address. -/
def before (stop : Expr) (left right : Description) : Description :=
  let choose (x y : Expr) := Shape.ifZero (.bin .minus stop (.var .address)) y x
  ⟨choose left.direction right.direction,choose left.cutoff right.cutoff,choose left.arity right.arity,choose left.source right.source⟩

theorem before_spec (stop : Expr) (left right : Description) :
    FormulaReader.Describes (before stop left right) n addr slot gate ↔
      if addr<stop.value (FormulaReader.env n addr slot) then FormulaReader.Describes left n addr slot gate else FormulaReader.Describes right n addr slot gate := by
  let v := FormulaReader.env n addr slot
  have choose (a b : Expr) :
      (Shape.ifZero (.bin .minus stop (.var .address)) b a).value v=(if addr<stop.value v then a.value v else b.value v) := by
    change (if stop.value v-addr=0 then _ else _) = _
    simp only [Nat.sub_eq_zero_iff_le,←Nat.not_lt,ite_not]
  by_cases h : addr<stop.value v <;> simp only [before,FormulaReader.Describes,choose,v] at * <;> simp only [h,ite_true,ite_false]

private def invDescription (r : WidthRule) (base : Expr) : Description :=
  let c := Shape.bin .minus (.var .address) (startExpr r base)
  ⟨1,0,1,signExpr r base c⟩

private def candidateDescription (r : WidthRule) (base : Expr) (ng : Bool) : Description :=
  let begin := startExpr r base
  let p := lift (Dimensions.stateWidth r)
  let size := len*p
  let first := if ng then begin+len+size else begin+len
  let bit := Shape.bin .minus (.var .address) first
  let c := Shape.bin .quotient bit p
  let flag := if ng then signExpr r base c else begin+c
  let endPos := if ng then (base+spanExpr r)+spanExpr r else base+spanExpr r
  let mag := Shape.bin .minus endPos size + bit
  ⟨0,2,2,.ifZero (.var .slot) flag mag⟩

def description (r : WidthRule) (base : Expr) :=
  let first := startExpr r base+len
  before first (invDescription r base) (before (first+len*lift (Dimensions.stateWidth r))
    (candidateDescription r base false) (candidateDescription r base true))

private theorem inv_spec (r : WidthRule) (n base wanted : Nat) (src : Expr) (c : Fin n)
    (origin : src.value (FormulaReader.env n (start n (r.bits n) base+c.val) wanted)=base) :
    FormulaReader.Describes (invDescription r src) n (start n (r.bits n) base+c.val) wanted (spec n (r.bits n) base (.invert c)) := by
  refine ⟨rfl,rfl,rfl,fun _ _ => ?_⟩
  change (signExpr r src _).value _=signAddress n (r.bits n) base c.val
  rw [sign_value,origin]
  congr 1
  change start n (r.bits n) base+c.val - (startExpr r src).value _=c.val
  rw [start_value,origin,Nat.add_sub_cancel_left]

private theorem candidate_spec (r : WidthRule) (n base wanted : Nat) (src : Expr) (ng : Bool) (c : Fin n) (b : Fin (width (r.bits n)))
    (origin : src.value (FormulaReader.env n (start n (r.bits n) base+(Internal.candidate ng c b).index) wanted)=base) :
    let s := r.bits n
    let addr := start n s base+(Internal.candidate ng c b).index
    FormulaReader.Describes (candidateDescription r src ng) n addr wanted (spec n s base (.candidate ng c b)) := by
  let s := r.bits n
  let p := width s
  let first := start n s base+n+(if ng then n*p else 0)
  let flat := (address c b).val
  let addr := start n s base+(Internal.candidate ng c b).index
  let v := FormulaReader.env n addr wanted
  let size := len*lift (Dimensions.stateWidth r)
  let begin := startExpr r src
  let firstE := if ng then begin+len+size else begin+len
  let bit := Shape.bin .minus (.var .address) firstE
  let copy := Shape.bin .quotient bit (lift (Dimensions.stateWidth r))
  have org : src.value v=base := origin
  have ns : len.value v=n := rfl
  have pv : (lift (Dimensions.stateWidth r)).value v=p := (lifted _).trans (Dimensions.stateWidth_value r)
  have st : begin.value v=start n s base := (start_value ..).trans (congrArg (start n s) org)
  have sz : size.value v=n*p := by rw [Shape.value_mul,ns,pv]
  have fst : firstE.value v=first := by cases ng <;> simp only [firstE,first,Bool.false_eq_true,ite_false,ite_true,Shape.value_add,st,ns,sz,Nat.add_zero]
  have off : addr=first+flat := by simp [addr,first,Internal.index,flat,p,s,Nat.add_assoc]
  have bx : bit.value v=flat := by change addr-firstE.value v=flat; rw [fst,off,Nat.add_sub_cancel_left]
  have cx : copy.value v=c.val := by
    change bit.value v/(lift _).value v=c.val
    rw [bx,pv]; exact congrArg Fin.val (SharedDNF.Embedding.block_address c b)
  have sign : (signExpr r src copy).value v=signAddress n s base c.val := by rw [sign_value,org,cx]
  have span : (spanExpr r).value v=signSpan n s := span_value r
  have mag : ((Shape.bin .minus (if ng then (src+spanExpr r)+spanExpr r else src+spanExpr r) size)+bit).value v=
      magnitudeAddress ng n s base c.val b.val := by
    change (if ng then (src+spanExpr r)+spanExpr r else src+spanExpr r).value v-size.value v+bit.value v=_
    cases ng <;> simp only [ite_false,ite_true,Bool.false_eq_true,Shape.value_add,org,span,sz,bx,magnitudeAddress] <;> rfl
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j eq
  change (if wanted=0 then (if ng then signExpr r src copy else begin+copy).value v else _) = _
  by_cases zero : wanted=0
  · rw [ite_eq_left zero]
    cases ng <;> simp only [spec,ite_true,ite_false,Bool.false_eq_true,eq,zero,Shape.value_add,st,cx,sign] <;> rfl
  · rw [ite_eq_right zero]; exact mag.trans (by simp [spec,eq,zero,s])

theorem describes (r : WidthRule) (n base wanted : Nat) (src : Expr) (gate : Internal n (width (r.bits n)))
    (origin : src.value (FormulaReader.env n (start n (r.bits n) base+gate.index) wanted)=base) :
    let s := r.bits n
    FormulaReader.Describes (description r src) n (start n s base+gate.index) wanted (spec n s base gate) := by
  let s := r.bits n
  let addr := start n s base+gate.index
  let v := FormulaReader.env n addr wanted
  have st : (startExpr r src).value v=start n s base := (start_value ..).trans (congrArg (start n s) origin)
  have first : (startExpr r src+len).value v=start n s base+n := by rw [Shape.value_add,st]; rfl
  have second : ((startExpr r src+len)+len*lift (Dimensions.stateWidth r)).value v=start n s base+n+n*width s := by
    rw [Shape.value_add,first,Shape.value_mul]; change _+n*(lift _).value _=_; rw [lifted,Dimensions.stateWidth_value]
  dsimp only [description]
  simp only [before_spec]
  rw [first,second]
  dsimp only [s] at *
  cases gate with
  | invert c =>
    simp only [Internal.index, Nat.add_lt_add_iff_left,c.isLt,ite_true]
    exact inv_spec r n base wanted src c origin
  | candidate ng c b =>
    have lt := (address c b).isLt
    cases ng <;> simp only [Internal.index,Bool.false_eq_true,ite_true,ite_false,Nat.add_zero] at *
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      exact candidate_spec r n base wanted src false c b origin
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact candidate_spec r n base wanted src true c b origin

#print axioms describes
end Threshold.Layout.SumSelection
