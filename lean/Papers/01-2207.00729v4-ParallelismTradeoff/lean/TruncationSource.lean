import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TruncationRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FormulaGateReader

/-! Arithmetic decoding of the selected mantissa and exponent wires. Codes
0 and 1 denote constants. A code of i+2 denotes incoming magnitude bit i. -/
namespace Threshold.Layout.Truncation
open FloatAccumulator (width limit pack packField)
open FloatTruncation (source Source)
open FormulaReader (Expr)

def sourceCode : Source w → Nat
  | .inl b => b.toNat
  | .inr i => i.val+2

private def code (s lim w neg top bit : Nat) :=
  let field := bit%(s+1)
  let shift := top+2-(s+1)
  let index := field-1+shift
  if shift≤2*lim then
    if bit<s+1 then
      if field=0 then neg else if index<w then index+2 else 0
    else if field=0 then (decide (shift<lim)).toNat
      else ((shift-lim+(lim-shift)).testBit (field-1)).toNat
  else if field=0 then 0 else (lim.testBit (field-1)).toNat

private theorem abs_diff (a b : Nat) : ((a : Int)-b).natAbs=a-b+(b-a) := by omega

private theorem code_correct (top : Fin w) (neg : Bool) (bit : Fin (width s)) :
    code s (limit s) w neg.toNat top.val bit.val=sourceCode (source s neg top bit) := by
  let d := top.val+2-(s+1)
  let M := limit s
  have ov : ((↑(2*M) : Int) - ↑M)=↑M := by omega
  refine Fin.addCases (fun b => ?_) (fun b => ?_) bit
  · have lo := b.isLt
    simp only [code,source,Fin.val_castAdd,Fin.addCases_left,Nat.mod_eq_of_lt lo,ite_eq_left lo]
    by_cases fits : d≤2*M
    · simp only [show top.val+2-(s+1)≤2*limit s from fits,ite_true]
      refine Fin.cases (by rfl) (fun i => ?_) b
      simp only [Fin.val_succ,Nat.add_one_sub_one,Fin.cases_succ,Nat.add_one_ne_zero,ite_false]
      by_cases h : i.val+(top.val+2-(s+1))<w
      · rw [ite_eq_left h,dite_eq_left h]; rfl
      · rw [ite_eq_right h,dite_eq_right h]; rfl
    · simp only [show ¬top.val+2-(s+1)≤2*limit s from fits,ite_false,pack,Fin.addCases_left]
      refine Fin.cases ?_ (fun i => ?_) b
      · simp [packField,sourceCode,Int.not_lt.mpr (Int.natCast_nonneg _)]
      · simp [packField,sourceCode,BinaryWord.bits]
  · have lo := b.isLt
    have mod : (s+1+b.val)%(s+1)=b.val := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt lo]
    have notLt : ¬s+1+b.val<s+1 := by omega
    simp only [code,source,Fin.val_natAdd,mod,ite_eq_right notLt,Fin.addCases_right]
    by_cases fits : d≤2*M
    · simp only [show top.val+2-(s+1)≤2*limit s from fits,ite_true]
      refine Fin.cases ?_ (fun i => ?_) b
      · simp [packField,sourceCode,show ∀ (a b : Nat), ((a : Int)-b<0) ↔ a<b by intro a b; omega]
      · simp [packField,sourceCode,BinaryWord.bits,abs_diff]
    · simp only [show ¬top.val+2-(s+1)≤2*limit s from fits,ite_false,pack,Fin.addCases_right]
      change _=sourceCode (.inl (packField s ((↑(2*M) : Int)-M) b) : Source w)
      rw [ov]
      refine Fin.cases ?_ (fun i => ?_) b
      · simp [packField,sourceCode,Int.not_lt.mpr (Int.natCast_nonneg _)]
      · simp [packField,sourceCode,BinaryWord.bits,M]

private abbrev sub (a b : Expr) := Shape.bin .minus a b
private def ifLt (a b yes no : Expr) : Expr := .ifZero (sub b a) no yes

def sourceExpr (s lim w neg top bit : Expr) : Expr :=
  let field := Shape.bin .remainder bit (s+1)
  let shift := sub (top+2) (s+1)
  let index := sub field 1+shift
  let mantissa := Shape.ifZero field neg (ifLt index w (index+2) 0)
  let exponent := Shape.ifZero field (ifLt shift lim 1 0) (Shape.bit (sub shift lim+sub lim shift) (sub field 1))
  let saturated := Shape.ifZero field 0 (Shape.bit lim (sub field 1))
  .ifZero (sub shift (2*lim)) (ifLt bit (s+1) mantissa exponent) saturated

private theorem lt_value (a b y z : Expr) : (ifLt a b y z).value v =
    if a.value v<b.value v then y.value v else z.value v := by
  change (if b.value v-a.value v=0 then _ else _) = _
  simp only [Nat.sub_eq_zero_iff_le,←Nat.not_lt,ite_not]

theorem source_value (sp lim wid flag top bit : Expr) (neg : Bool) (i : Fin w) (b : Fin (width s))
    (hs : sp.value v=s) (hm : lim.value v=limit s) (hw : wid.value v=w)
    (hf : flag.value v=neg.toNat) (hi : top.value v=i.val) (hb : bit.value v=b.val) :
    (sourceExpr sp lim wid flag top bit).value v=sourceCode (source s neg i b) := by
  rw [←code_correct]
  have subV (a b : Expr) : (sub a b).value v=a.value v-b.value v := rfl
  have remV (a b : Expr) : (Shape.bin .remainder a b).value v=a.value v%b.value v := rfl
  have bitV (a b : Expr) : (Shape.bit a b).value v=((a.value v).testBit (b.value v)).toNat := rfl
  have cond (t a b : Expr) : (Shape.ifZero t a b).value v=(if t.value v=0 then a.value v else b.value v) := rfl
  simp only [sourceExpr,cond,subV,remV,bitV,lt_value,Shape.value_add,Shape.value_mul,hs,hm,hw,hf,hi,hb,
    Nat.sub_eq_zero_iff_le,code,show Shape.value v (2 : Expr)=2 from rfl,show Shape.value v (1 : Expr)=1 from rfl,
    show Shape.value v (0 : Expr)=0 from rfl]
  by_cases lt : i.val+2-(s+1)<limit s <;> simp only [lt,ite_true,ite_false,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false]

#print axioms source_value
end Threshold.Layout.Truncation
