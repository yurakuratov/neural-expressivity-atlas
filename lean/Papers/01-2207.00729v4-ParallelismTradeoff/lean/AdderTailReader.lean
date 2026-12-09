import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderDigitRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedProjection

namespace Threshold.Layout.Adder.Tail
open SharedDNF.Embedding (address block offset)
open FormulaReader (Description Expr Describes env)
open SumSelection (before before_spec)
open Projection (carrySpan)
open FloatAccumulator (width magnitudeWidth)
open ScoreWires (WidthRule)

inductive GateIndex (n w : Nat) where
  | carry (g : Carry.GateIndex n w)
  | digit (g : Digit.GateIndex n w)

def GateIndex.index : GateIndex n w → Nat | .carry g => g.index | .digit g => g.index
def GateIndex.row (g : GateIndex n w) (first : Nat) : Row := match g with
  | .carry c => Carry.spec first c | .digit d => Digit.spec first d

private def addr : Expr := .var .address
private def slot : Expr := .var .slot
private abbrev sub (x y : Expr) := Shape.bin .minus x y
private abbrev quo (x y : Expr) := Shape.bin .quotient x y
private abbrev remE (x y : Expr) := Shape.bin .remainder x y
private def flagWire (first f : Expr) := Shape.ifZero slot first (first+f)

private def term (first w f atTerm : Expr) : Description :=
  let i := sub addr atTerm
  let copy := quo i (w*w)
  let pair := remE i (w*w)
  let col := quo pair w
  let prev := remE pair w
  let arity := sub col prev
  ⟨0,.ifZero arity 1 arity,arity,flagWire first f+(w*copy+(prev+slot))⟩

private def carry (w atTerm atCarry : Expr) : Description :=
  ⟨0,1,w,atTerm+(w*(sub addr atCarry)+slot)⟩

private def invert (atCarry atInvert : Expr) : Description :=
  ⟨1,0,1,atCarry+sub addr atInvert⟩

private def candidate (k flag digit begin : Expr) : Description :=
  let i := sub addr begin
  ⟨0,2,2,.ifZero slot (flag+quo i k) (digit+i)⟩

private def out (size candidates begin : Expr) : Description :=
  ⟨0,1,2,candidates+(.ifZero slot 0 size)+sub addr begin⟩

/-- A bank's first gate address is also the exclusive end of the previous
bank. The projection handler intercepts the two digit banks. -/
def description (first w : Expr) : Description :=
  let n : Expr := .var (.field .length)
  let k : Expr := .var (.field .logarithm)+1
  let f := n*w
  let d := n*(w*k)
  let terms := first+f+f
  let carries := terms+n*(w*w)
  let neg := carries+f
  let digits := neg+f
  let one := digits+d
  let cand := one+d
  let cand1 := cand+d
  let outs := cand1+d
  before carries (term first w f terms) (before neg (carry w terms carries) (before digits (invert carries neg)
    (before cand1 (candidate k neg digits cand) (before outs (candidate k carries one cand1) (out d cand outs)))))

private theorem flat {l m : Nat} (i : Fin l) (j : Fin m) :
    (address i j).val/m=i.val ∧ (address i j).val%m=j.val :=
  ⟨congrArg Fin.val (SharedDNF.Embedding.block_address i j),congrArg Fin.val (SharedDNF.Embedding.offset_address i j)⟩

private theorem term_ok (first w f begin : Expr) (base : Nat) (c : Fin n) (t i : Fin width')
    (hb : first.value (env n a j)=base) (hw : w.value (env n a j)=width') (hf : f.value (env n a j)=n*width')
    (hi : a-begin.value (env n a j)=(address c (address t i)).val) :
    Describes (term first w f begin) n a j (Carry.spec base (.term c t i)) := by
  let ix := sub addr begin
  let pair := remE ix (w*w)
  let ncopy := quo ix (w*w)
  let col := quo pair w
  let prev := remE pair w
  let v := env n a j
  have cp : ncopy.value v=c.val := by change (a-begin.value v)/(w.value v*w.value v)=_; rw [hi,hw]; exact (flat ..).1
  have pairAt : pair.value v=(address t i).val := by change (a-begin.value v)%(w.value v*w.value v)=_; rw [hi,hw]; exact (flat ..).2
  have tAt : col.value v=t.val := by change pair.value v/w.value v=_; rw [pairAt,hw]; exact (flat ..).1
  have iAt : prev.value v=i.val := by change pair.value v%w.value v=_; rw [pairAt,hw]; exact (flat ..).2
  have arity : (sub col prev).value v=t.val-i.val := by change col.value v-prev.value v=_; rw [tAt,iAt]
  have fw : (flagWire first f).value v=(if j=0 then base else base+n*width') := by
    change (if j=0 then first.value v else first.value v+f.value v)=_; rw [hb,hf]
  by_cases h : i.val<t.val
  · simp only [Carry.spec,ite_eq_left h]
    refine ⟨rfl,?_,arity,?_⟩
    · change (if (sub col prev).value v=0 then 1 else (sub col prev).value v)=_
      rw [arity,ite_eq_right (by omega)]
    · intro u eq
      change (flagWire first f).value v+(w.value v*ncopy.value v+(prev.value v+j))=_
      rw [fw,hw,cp,iAt,←eq]
  · simp only [Carry.spec,ite_eq_right h]
    have z : (sub col prev).value v=0 := arity.trans (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h))
    refine ⟨rfl,?_,z,fun u => u.elim0⟩
    change (if (sub col prev).value v=0 then 1 else _)=1; rw [ite_eq_left z]

private theorem cand_ok (k flag digit begin : Expr) (base : Nat) (inc : Bool) (c : Fin n) (t : Fin w) (b : Fin (radixBits n))
    (hk : k.value (env n a j)=radixBits n) (hf : flag.value (env n a j)=base+(if inc then Carry.carries n w else Carry.negatives n w))
    (hd : digit.value (env n a j)=base+carrySpan n w+(if inc then Digit.bank n w else 0))
    (hi : a-begin.value (env n a j)=(address c (address t b)).val) :
    Describes (candidate k flag digit begin) n a j (Digit.spec base (.candidate inc c t b)) := by
  have regroup : (address c (address t b)).val=(address (address c t) b).val := by
    simp [address,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc] <;> omega
  refine ⟨rfl,rfl,rfl,?_⟩
  intro u eq
  change (if j=0 then flag.value _+(a-begin.value _)/k.value _ else digit.value _+(a-begin.value _))=_
  rw [hf,hd,hi,hk,←eq]
  by_cases z : u.val=0
  · simp only [z,ite_true,Digit.spec,regroup,(flat ..).1]
  · simp only [z,ite_false,Digit.spec]

set_option maxHeartbeats 1500000 in
theorem describes (g : GateIndex n w) (base j : Nat) (first widthE : Expr)
    (hf : first.value (env n (base+g.index) j)=base) (hw : widthE.value (env n (base+g.index) j)=w) :
    Describes (description first widthE) n (base+g.index) j (g.row base) := by
  let a := base+g.index
  let v := env n a j
  let len : Expr := .var (.field .length)
  let k : Expr := .var (.field .logarithm)+1
  let f := len*widthE
  let d := len*(widthE*k)
  let ts := first+f+f
  let ca := ts+len*(widthE*widthE)
  let neg := ca+f
  let digits := neg+f
  let one := digits+d
  let cand := one+d
  let cand1 := cand+d
  let outs := cand1+d
  have lenAt : len.value v=n := rfl
  have kAt : k.value v=radixBits n := rfl
  have fAt : f.value v=n*w := by change len.value v*widthE.value v=_; rw [lenAt,hw]
  have dAt : d.value v=Digit.bank n w := by change len.value v*(widthE.value v*k.value v)=_; rw [lenAt,hw,kAt]; rfl
  have tsAt : ts.value v=base+Carry.terms n w := by change first.value v+f.value v+f.value v=_; rw [hf,fAt,Nat.add_assoc]; rfl
  have caAt : ca.value v=base+Carry.carries n w := by change ts.value v+len.value v*(widthE.value v*widthE.value v)=_; rw [tsAt,lenAt,hw,Nat.add_assoc]; rfl
  have ngAt : neg.value v=base+Carry.negatives n w := by change ca.value v+f.value v=_; rw [caAt,fAt,Nat.add_assoc]; rfl
  have dgAt : digits.value v=base+carrySpan n w := by change neg.value v+f.value v=_; rw [ngAt,fAt,Nat.add_assoc]; rfl
  have oneAt : one.value v=base+carrySpan n w+Digit.bank n w := by change digits.value v+d.value v=_; rw [dgAt,dAt]
  have cdAt : cand.value v=base+Digit.candidates n w := by change one.value v+d.value v=_; rw [oneAt,dAt]; simp [Digit.candidates,Nat.add_assoc]
  have c1At : cand1.value v=base+Digit.candidates n w+Digit.bank n w := by change cand.value v+d.value v=_; rw [cdAt,dAt]
  have outAt : outs.value v=base+Digit.outputs n w := by change cand1.value v+d.value v=_; rw [c1At,dAt]; simp [Digit.outputs,Nat.add_assoc]
  change Describes (before ca _ (before neg _ (before digits _ (before cand1 _ (before outs _ _))))) n a j _
  dsimp only [v] at caAt ngAt dgAt c1At outAt
  simp only [before_spec,caAt,ngAt,dgAt,c1At,outAt]
  have sizes : Carry.terms n w+n*(w*w)=Carry.carries n w ∧ Carry.carries n w+n*w=Carry.negatives n w ∧
      Carry.negatives n w+n*w=carrySpan n w ∧ carrySpan n w+Digit.bank n w+Digit.bank n w=Digit.candidates n w ∧
      Digit.candidates n w+Digit.bank n w+Digit.bank n w=Digit.outputs n w := ⟨rfl,rfl,rfl,rfl,rfl⟩
  cases g with
  | carry g =>
    cases g with
    | term c t i =>
      have loc : a=base+Carry.terms n w+(address c (address t i)).val := Nat.add_assoc .. |>.symm
      have bound := (address c (address t i)).isLt
      rw [ite_eq_left (by omega)]
      apply term_ok first widthE f ts base c t i hf hw fAt
      rw [tsAt]; omega
    | carry c t =>
      have loc : a=base+Carry.carries n w+(address c t).val := Nat.add_assoc .. |>.symm
      have bound := (address c t).isLt
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      refine ⟨rfl,rfl,hw,?_⟩
      intro u eq
      change ts.value v+(widthE.value v*(a-ca.value v)+j)=_
      rw [tsAt,caAt,hw,←eq,loc,Nat.add_sub_cancel_left]
      simp [Carry.spec,address,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc,GateIndex.row]
    | invert c t =>
      have loc : a=base+Carry.negatives n w+(address c t).val := Nat.add_assoc .. |>.symm
      have bound := (address c t).isLt
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      refine ⟨rfl,rfl,rfl,?_⟩
      intro _ _; change ca.value v+(a-neg.value v)=_; rw [caAt,ngAt,loc,Nat.add_sub_cancel_left]; rfl
  | digit g =>
    cases g with
    | candidate inc c t b =>
      have bound : (address c (address t b)).val<Digit.bank n w := (address c (address t b)).isLt
      cases inc with
      | false =>
        have loc : a=base+Digit.candidates n w+(address c (address t b)).val := by simp [a,GateIndex.index,Digit.GateIndex.index,Nat.add_assoc]
        rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
        exact cand_ok k neg digits cand base false c t b kAt ngAt (dgAt.trans (Nat.add_zero ..).symm) (by rw [cdAt,loc,Nat.add_sub_cancel_left])
      | true =>
        have loc : a=base+Digit.candidates n w+Digit.bank n w+(address c (address t b)).val := by simp [a,GateIndex.index,Digit.GateIndex.index,Nat.add_assoc]
        rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
        exact cand_ok k ca one cand1 base true c t b kAt caAt oneAt (by rw [c1At,loc,Nat.add_sub_cancel_left])
    | result c t b =>
      have loc : a=base+Digit.outputs n w+(address c (address t b)).val := Nat.add_assoc .. |>.symm
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      refine ⟨rfl,rfl,rfl,?_⟩
      intro u eq
      change cand.value v+(if j=0 then 0 else d.value v)+(a-outs.value v)=_
      rw [cdAt,outAt,dAt,loc,Nat.add_sub_cancel_left,←eq]; rfl

#print axioms describes
end Threshold.Layout.Adder.Tail
