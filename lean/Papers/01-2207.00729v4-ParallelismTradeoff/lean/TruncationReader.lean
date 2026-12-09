import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TruncationSource
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedSelection

namespace Threshold.Layout.Truncation
open FormulaReader (Expr Description Describes env)
open SharedDNF.Embedding (address block offset)
open ScoreWires (WidthRule)
open Dimensions (fields)
open FloatAccumulator (width magnitudeWidth limit)

private def lengthE : Expr := .var (.field .length)
private def logarithm : Expr := .var (.field .logarithm)
private def addrE : Expr := .var .address
private def slot : Expr := .var .slot
private def field (f : Dimensions.Formula) : Expr := f.map FormulaReader.Argument.field
private theorem field_value (f : Dimensions.Formula) : (field f).value (env n a b)=f.value (fields n) := f.value_map ..

private abbrev minus (a b : Expr) := Shape.bin .minus a b
private abbrev divE (a b : Expr) := Shape.bin .quotient a b
private abbrev modE (a b : Expr) := Shape.bin .remainder a b
private theorem minusV (a b : Expr) : (minus a b).value v=a.value v-b.value v := rfl
private theorem condV (x a b : Expr) : (Shape.ifZero x a b).value v=(if x.value v=0 then a.value v else b.value v) := rfl

private theorem unflatten (f wid : Expr) (c : Fin n) (i : Fin w) (h : f.value v=(address c i).val) (hw : wid.value v=w) :
    (divE f wid).value v=c.val ∧ (modE f wid).value v=i.val := by
  change f.value v/wid.value v=c.val ∧ f.value v%wid.value v=i.val
  rw [hw,h]
  exact ⟨congrArg Fin.val (SharedDNF.Embedding.block_address c i),congrArg Fin.val (SharedDNF.Embedding.offset_address c i)⟩

private def adderExpr (wid loc c i : Expr) : Expr :=
  let stride := wid*(logarithm+1)
  minus loc (lengthE*stride)+(stride*c+i)

private theorem adder_value (wid loc c i : Expr) :
    let v := env n a j
    (adderExpr wid loc c i).value v=adderBit n (wid.value v) (loc.value v) (c.value v) (i.value v) := rfl

private def clearD (wid loc : Expr) : Description :=
  let f := minus addrE loc
  let bit := modE f wid
  ⟨1,0,minus (minus wid bit) 1,adderExpr wid loc (divE f wid) (bit+1+slot)⟩

private def leadingD (wid loc afterClear : Expr) : Description :=
  let f := minus addrE afterClear
  let bit := modE f wid
  let arity := Shape.ifZero bit 1 2
  ⟨0,arity,arity,.ifZero slot (loc+f) (adderExpr wid loc (divE f wid) bit)⟩

private def termD (sp lim wid p flag loc afterClear first : Expr) : Description :=
  let f := minus addrE first
  let inside := modE f (p*wid)
  let c := divE f (p*wid)
  let i := modE inside wid
  let b := divE inside wid
  let tag := sourceExpr sp lim wid flag i b
  let arity := Shape.ifZero tag 0 (.ifZero (minus tag 1) 1 2)
  let wire := adderExpr wid loc c (minus tag 2)
  ⟨0,.ifZero tag 1 arity,arity,.ifZero slot (afterClear+(wid*c+i)) wire⟩

private def outD (wid p first afterTerms : Expr) : Description :=
  let f := minus addrE afterTerms
  ⟨0,1,wid,first+((p*wid)*(divE f p)+(wid*(modE f p)+slot))⟩

/-- The absolute origin is an expression computed by the enclosing sum reader. -/
def description (r : WidthRule) (loc flag : Expr) : Description :=
  let w := field (Dimensions.accumulatorWidth r)
  let p := field (Dimensions.stateWidth r)
  let s := field (Dimensions.precision r)
  let limitE := minus (divE (minus w (s+logarithm)) 2) 1
  let afterClear := loc+lengthE*w
  let terms := afterClear+lengthE*w
  let outs := terms+lengthE*(p*w)
  SumSelection.before afterClear (clearD w loc) (SumSelection.before terms (leadingD w loc afterClear)
    (SumSelection.before outs (termD s limitE w p flag loc afterClear terms) (outD w p terms outs)))

private theorem limit_value (r : WidthRule) :
    (minus (divE (minus (field (Dimensions.accumulatorWidth r)) (field (Dimensions.precision r)+logarithm)) 2) 1).value (env n a j)=limit (r.bits n) := by
  change ((field _).value _-((field _).value _+n.log2))/2-1=_
  rw [field_value,Dimensions.accumulatorWidth_value,field_value,Dimensions.precision_value]
  unfold magnitudeWidth
  omega

private theorem term_spec (sp lim wid p flag loc afterClear first : Expr) (neg : Bool)
    (c : Fin n) (i : Fin w) (b : Fin (width s)) (origin wanted : Nat)
    : let v := env n (origin+(GateIndex.term c b i).index) wanted
      sp.value v=s → lim.value v=limit s → wid.value v=w → p.value v=width s →
      flag.value v=neg.toNat → loc.value v=origin → afterClear.value v=origin+n*w → first.value v=origin+n*w+n*w →
      Describes (termD sp lim wid p flag loc afterClear first) n (origin+(GateIndex.term c b i).index) wanted
        (spec neg origin (fun c i => adderBit n w origin c.val i.val) (.term c b i)) := by
  intro v hs hm hw hp hf hl hc ht
  let f := minus addrE first
  let inside := modE f (p*wid)
  let copy := divE f (p*wid)
  let top := modE inside wid
  let bit := divE inside wid
  let tag := sourceExpr sp lim wid flag top bit
  have flat : f.value v=(address c (address b i)).val := by
    change origin+(n*w+n*w+(address c (address b i)).val)-first.value v=_
    rw [ht]; omega
  obtain ⟨cq,localIdx⟩ := unflatten f (p*wid) c (address b i) flat (by rw [Shape.value_mul,hp,hw])
  obtain ⟨bq,iq⟩ := unflatten inside wid b i localIdx hw
  have val : tag.value v=sourceCode (FloatTruncation.source s neg i b) := source_value sp lim wid flag top bit neg i b hs hm hw hf iq bq
  have leadWire : (afterClear+(wid*copy+top)).value v=origin+n*w+(address c i).val := by
    simp only [Shape.value_add,Shape.value_mul,hc,hw,copy,cq,top,iq]; rfl
  have port : (adderExpr wid loc copy (minus tag 2)).value v=adderBit n w origin c.val (tag.value v-2) := by
    rw [adder_value,hw,hl,cq,minusV]
    rfl
  have sv : slot.value v=wanted := rfl
  change Describes _ _ _ _ (termRow _ _ _)
  unfold Describes
  dsimp only [termD]
  let arity := Shape.ifZero tag 0 (.ifZero (minus tag 1) 1 2)
  change (0 : Expr).value v=_ ∧ (Shape.ifZero tag 1 arity).value v=_ ∧ arity.value v=_ ∧
    ∀ j : Fin (termRow _ _ _).arity, j.val=wanted → (Shape.ifZero slot (afterClear+(wid*copy+top)) (adderExpr wid loc copy (minus tag 2))).value v=_
  dsimp only [arity]
  cases src : FloatTruncation.source s neg i b with
  | inl z =>
    rw [src] at val
    cases z <;> simp only [sourceCode,Bool.toNat_false,Bool.toNat_true] at val
    · exact ⟨rfl,by rw [condV,val,ite_eq_left rfl]; rfl,by rw [condV,val,ite_eq_left rfl]; rfl,fun j => j.elim0⟩
    · have one : (minus tag 1).value v=0 := by rw [minusV,val]; rfl
      refine ⟨rfl,?_,?_,?_⟩
      · simp only [condV,val,one,Nat.one_ne_zero,ite_false,ite_true]; rfl
      · simp only [condV,val,one,Nat.one_ne_zero,ite_false,ite_true]; rfl
      · intro j eq
        have z : wanted=0 := by have := j.isLt; change j.val<1 at this; omega
        rw [condV,sv,ite_eq_left z,leadWire]; rfl
  | inr t =>
    rw [src] at val
    change tag.value v=t.val+2 at val
    have nz : tag.value v≠0 := by omega
    have gt : (minus tag 1).value v≠0 := by rw [minusV,val]; change t.val+2-1≠0; omega
    refine ⟨rfl,?_,?_,?_⟩
    · simp only [condV,nz,gt,ite_false]; rfl
    · simp only [condV,nz,gt,ite_false]; rfl
    · intro j eq
      simp only [condV,sv,leadWire,port,val,Nat.add_sub_cancel,termRow,eq]

theorem describes (r : WidthRule) (n origin wanted : Nat) (neg : Bool) (loc flag : Expr)
    (gate : GateIndex n (magnitudeWidth n (r.bits n)+1) (width (r.bits n))) :
    let s := r.bits n
    let w := magnitudeWidth n s+1
    let addr := origin+gate.index
    let v := env n addr wanted
    loc.value v=origin → flag.value v=neg.toNat →
    Describes (description r loc flag) n addr wanted (spec neg origin (fun c i => adderBit n w origin c.val i.val) gate) := by
  intro s w addr v hl hf
  let wid := field (Dimensions.accumulatorWidth r)
  let p := field (Dimensions.stateWidth r)
  let first := loc+lengthE*wid
  let terms := first+lengthE*wid
  let outs := terms+lengthE*(p*wid)
  have hw : wid.value v=w := (field_value _).trans (Dimensions.accumulatorWidth_value r)
  have hp : p.value v=width s := (field_value _).trans (Dimensions.stateWidth_value r)
  have len : lengthE.value v=n := rfl
  have fst : first.value v=origin+n*w := by rw [Shape.value_add,hl,Shape.value_mul,len,hw]
  have tr : terms.value v=origin+n*w+n*w := by rw [Shape.value_add,fst,Shape.value_mul,len,hw]
  have out : outs.value v=origin+n*w+n*w+n*(width s*w) := by rw [Shape.value_add,tr,Shape.value_mul,len,Shape.value_mul,hp,hw]
  change Describes (SumSelection.before first _ (SumSelection.before terms _ (SumSelection.before outs _ _))) n addr wanted _
  simp only [SumSelection.before_spec]
  rw [fst,tr,out]
  dsimp only [addr,v] at *
  cases gate with
  | clear c i =>
    let a := origin+(address c i).val
    let v := env n a wanted
    let f := minus addrE loc
    have lt : (address c i).val<n*w := (address c i).isLt
    simp only [GateIndex.index] at *
    rw [ite_eq_left (by dsimp only [w,s] at *; omega)]
    have flat : f.value v=(address c i).val := by change a-loc.value v=_; rw [hl,Nat.add_sub_cancel_left]
    obtain ⟨cq,iq⟩ := unflatten f wid c i flat hw
    refine ⟨rfl,rfl,?_,?_⟩
    · change wid.value v-(modE f wid).value v-1=_
      rw [hw,iq]; rfl
    · intro j eq
      change (adderExpr wid loc (divE f wid) ((modE f wid)+1+slot)).value v=_
      rw [adder_value,hw,hl,cq,Shape.value_add,Shape.value_add,iq]
      change adderBit n w origin c.val (i.val+1+wanted) = adderBit n w origin c.val (i.val+1+j.val)
      rw [eq]
  | leading c i =>
    let a := origin+(n*w+(address c i).val)
    let v := env n a wanted
    let f := minus addrE first
    have lt : (address c i).val<n*w := (address c i).isLt
    simp only [GateIndex.index] at *
    rw [ite_eq_right (by dsimp only [w,s] at *; omega),ite_eq_left (by dsimp only [w,s] at *; omega)]
    have flat : f.value v=(address c i).val := by change a-first.value v=_; rw [fst]; dsimp [a]; omega
    obtain ⟨cq,iq⟩ := unflatten f wid c i flat hw
    have ar : (Shape.ifZero (modE f wid) 1 2).value v=(if i.val=0 then 1 else 2) := by rw [condV,iq]; rfl
    have w0 : (loc+f).value v=origin+(address c i).val := by rw [Shape.value_add,hl,flat]
    have w1 : (adderExpr wid loc (divE f wid) (modE f wid)).value v=adderBit n w origin c.val i.val := by rw [adder_value,hw,hl,cq,iq]
    by_cases z : i.val=0
    · simp only [spec,ite_eq_left z]
      rw [ite_eq_left z] at ar
      refine ⟨rfl,ar,ar,?_⟩
      intro j eq
      have zero : wanted=0 := by have := j.isLt; change j.val<1 at this; omega
      change (if wanted=0 then (loc+f).value v else _)=_
      rw [ite_eq_left zero]; exact w0
    · simp only [spec,ite_eq_right z]
      rw [ite_eq_right z] at ar
      refine ⟨rfl,ar,ar,?_⟩
      intro j eq
      change (if wanted=0 then (loc+f).value v else (adderExpr wid loc (divE f wid) (modE f wid)).value v)=_
      simp only [w0,w1,eq]
  | term c b i =>
    have lt : (address c (address b i)).val<n*(width s*w) := (address c (address b i)).isLt
    simp only [GateIndex.index] at *
    rw [ite_eq_right (by dsimp only [w,s] at *; omega),ite_eq_right (by dsimp only [w,s] at *; omega),ite_eq_left (by dsimp only [w,s] at *; omega)]
    exact term_spec _ _ wid p flag loc first terms neg c i b origin wanted
      ((field_value _).trans (Dimensions.precision_value r)) (limit_value r) hw hp hf hl fst tr
  | out c b =>
    let a := origin+(n*w+n*w+n*(width s*w)+(address c b).val)
    let v := env n a wanted
    let f := minus addrE outs
    simp only [GateIndex.index] at *
    rw [ite_eq_right (by dsimp only [w,s] at *; omega),ite_eq_right (by dsimp only [w,s] at *; omega),ite_eq_right (by dsimp only [w,s] at *; omega)]
    have flat : f.value v=(address c b).val := by change a-outs.value v=_; rw [out]; dsimp [a]; omega
    obtain ⟨cq,bq⟩ := unflatten f p c b flat hp
    refine ⟨rfl,rfl,hw,?_⟩
    intro j eq
    change (terms+((p*wid)*(divE f p)+(wid*(modE f p)+slot))).value v=_
    simp only [Shape.value_add,Shape.value_mul,cq,bq]
    rw [tr,hp,hw]
    change origin+n*w+n*w+((width s*w)*c.val+(w*b.val+wanted))=_
    rw [←eq]; rfl

#print axioms describes
end Threshold.Layout.Truncation
