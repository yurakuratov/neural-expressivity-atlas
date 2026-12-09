import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatAccumulator
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ShapeArithmetic

/-! Read a bit of either signed accumulator contribution from the big-endian
truth-table row number used by the transformer circuit. -/
namespace FloatAccumulator.Contribution
open SharedDNF (wordAt)
open Threshold.Layout (Shape)

/-- Numeric value of a signed-magnitude field's little-endian magnitude
when its bits occur in reverse order in the row number. -/
def segment (row start count : Nat) :=
  BinaryWord.value (fun j : Fin count => row.testBit (start+(count-1-j.val)))

theorem segment_step (row start count : Nat) :
    segment row start (count+1)=2*segment row start count+(row.testBit (start+count)).toNat := by
  simp only [segment,BinaryWord.value,Fin.val_zero,Fin.val_succ,Nat.add_sub_cancel,Nat.sub_zero]
  congr 2
  apply congrArg BinaryWord.value
  funext j; congr 2; omega

theorem segment_lt (row start count : Nat) : segment row start count < 2^count := BinaryWord.value_lt _

private def signed (negative : Bool) (mag : Nat) : Int := if negative then -(mag : Int) else mag

private theorem unpack_row (s row : Nat) :
    let word := wordAt (width s) row
    let exp := segment row 0 s
    let man := segment row (s+1) s
    unpack word = ⟨signed (row.testBit (s+s+1)) man,
      if row.testBit s then limit s-exp else limit s+exp⟩ := by
  let word := wordAt (width s) row
  have mant (i : Fin s) : word (Fin.castAdd (s+1) i.succ) = row.testBit ((s+1)+(s-1-i.val)) := by
    unfold word wordAt; congr 1; change (s+1+(s+1))-1-(i.val+1)=_; have := i.isLt; omega
  have ex (i : Fin s) : word (Fin.natAdd (s+1) i.succ) = row.testBit (0+(s-1-i.val)) := by
    unfold word wordAt; congr 1; change (s+1+(s+1))-1-(s+1+(i.val+1))=_; omega
  have ms : word (Fin.castAdd (s+1) 0)=row.testBit (s+s+1) := by unfold word wordAt; congr 1; change (s+1+(s+1))-1-0=_; omega
  have es : word (Fin.natAdd (s+1) 0)=row.testBit s := by unfold word wordAt; congr 1; change (s+1+(s+1))-1-(s+1+0)=_; omega
  change unpack word=_
  simp only [unpack,field,ms,es,funext mant,funext ex,segment,signed]
  congr 1
  split <;> omega

inductive Field where | row | precision | column | mantissa | exponent | power
def values (s row column : Nat) : Field → Nat
  | .row => row
  | .precision => s
  | .column => column
  | .mantissa => segment row (s+1) s
  | .exponent => segment row 0 s
  | .power => 2^s

/-- The column may greatly exceed the input precision. A negative mantissa
uses the complemented bits of its predecessor, which supplies sign extension. -/
def query (negate : Bool) : Shape Field :=
  let row := Shape.var Field.row
  let s := Shape.var Field.precision
  let col := Shape.var Field.column
  let mag := Shape.var Field.mantissa
  let exp := Shape.var Field.exponent
  let limit := Shape.bin .minus (.var .power) 1
  let shift := Shape.ifZero (.bit row s) (limit+exp) (.bin .minus limit exp)
  let j := Shape.bin .minus col shift
  let pos := Shape.bit mag j
  let neg := Shape.ifZero mag 0 (.ifZero (.bit (.bin .minus mag 1) j) 1 0)
  let sign := Shape.bit row (s+s+1)
  .ifZero (.bin .minus shift col)
    (if negate then .ifZero sign neg pos else .ifZero sign pos neg) 0

private theorem negative_digit (m j : Nat) :
    (signedDigit (-(m : Int)) j).toNat=if m=0 then 0 else if (m-1).testBit j then 0 else 1 := by
  cases m with
  | zero => simp [signedDigit]
  | succ m => change (!m.testBit j).toNat=_; cases h : m.testBit j <;> simp [h]

theorem query_correct (negate : Bool) (s row column : Nat) :
    (query negate).value (values s row column)=(contributionBit negate (wordAt (width s) row) column).toNat := by
  let v := values s row column
  let m := segment row (s+1) s
  let e := segment row 0 s
  let off := if row.testBit s then limit s-e else limit s+e
  let j := column-off
  let shift : Shape Field := .ifZero (.bit (.var .row) (.var .precision))
    (.bin .plus (.bin .minus (.var .power) 1) (.var .exponent))
    (.bin .minus (.bin .minus (.var .power) 1) (.var .exponent))
  have shiftVal : shift.value v=off := by
    change (if (row.testBit s).toNat=0 then (2^s-1)+e else (2^s-1)-e)=_
    cases h : row.testBit s <;> simp [off,h,limit]
  unfold contributionBit
  rw [unpack_row]
  change (if shift.value v-column=0 then _ else 0)=(if column<off then false else signedDigit _ j).toNat
  rw [shiftVal]
  by_cases early : column<off
  · rw [ite_eq_left early,ite_eq_right (by omega)]; rfl
  rw [ite_eq_right early,ite_eq_left (by omega)]
  have idx : (Shape.bin .minus (.var Field.column) shift).value v=j := by change column-shift.value v=_; rw [shiftVal]
  let col := Shape.bin .minus (.var Field.column) shift
  let pos := Shape.bit (.var Field.mantissa) col
  let neg := Shape.ifZero (.var Field.mantissa) 0
    (.ifZero (.bit (.bin .minus (.var .mantissa) 1) col) 1 0)
  have pval : pos.value v=(m.testBit j).toNat := by change (m.testBit (col.value v)).toNat=_; rw [idx]
  have nval : neg.value v=(signedDigit (-(m : Int)) j).toNat := by
    rw [negative_digit]
    change (if m=0 then 0 else if ((m-1).testBit (col.value v)).toNat=0 then 1 else 0)=_
    rw [idx]; cases (m-1).testBit j <;> rfl
  let sign := Shape.bit (.var Field.row) (.var .precision+.var .precision+1)
  have sv : sign.value v=(row.testBit (s+s+1)).toNat := rfl
  change (if negate then Shape.ifZero sign neg pos else Shape.ifZero sign pos neg).value v =
    (signedDigit (if negate then -signed (row.testBit (s+s+1)) m else signed (row.testBit (s+s+1)) m) j).toNat
  cases negate <;> cases h : row.testBit (s+s+1) <;> simp only [Bool.false_eq_true,ite_false,ite_true,Shape.value,
    sv,h,Bool.toNat_false,Bool.toNat_true,Nat.one_ne_zero,signed,Int.neg_neg] <;> first | exact nval | exact pval

#print axioms query_correct
end FloatAccumulator.Contribution
