import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ShapeArithmetic
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LayerScoreSpace
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryScoreReader

/-! Exact layout dimensions of a fixed transformer, computable from unary
sequence length. The precision parameter is affine in floor(log₂ n). -/
namespace Threshold.Layout.Dimensions
open FloatAccumulator (width)
open ScoreWires (WidthRule)
open SharedDNF.UniformDNF.Controller.CounterMachine

/-- Outputs of the unary width initializer used by all size formulas. -/
inductive Field where | length | logarithm | power

def fields (n : Nat) : Field → Nat
  | .length => n
  | .logarithm => n.log2
  | .power => 2^n.log2

abbrev Formula := Shape Field
private def nTerm : Formula := .var .length
private def logTerm : Formula := .var .logarithm
private def scale : Formula := .var .power

def precision (r : WidthRule) : Formula := .lit r.coefficient * logTerm + .lit r.offset
private def powerPrecision (r : WidthRule) : Formula := scale.pow r.coefficient * .lit (2^r.offset)
def stateWidth (r : WidthRule) : Formula := (precision r+1)+(precision r+1)
def rows (r : WidthRule) : Formula := (powerPrecision r * 2).pow 2

@[simp] theorem precision_value (r : WidthRule) : (precision r).value (fields n) = r.bits n := rfl
@[simp] private theorem power_value (r : WidthRule) : (powerPrecision r).value (fields n) = 2^r.bits n := by
  simp only [powerPrecision,Shape.value_mul,Shape.value_pow,Shape.value_lit]
  change (2^n.log2)^r.coefficient * 2^r.offset = 2^(r.coefficient*n.log2+r.offset)
  rw [Nat.pow_add, Nat.mul_comm r.coefficient, Nat.pow_mul]
@[simp] theorem stateWidth_value (r : WidthRule) : (stateWidth r).value (fields n) = width (r.bits n) := rfl
@[simp] theorem rows_value (r : WidthRule) : (rows r).value (fields n) = 2^width (r.bits n) := by
  simp only [rows,Shape.value_pow,Shape.value_mul,power_value,width,Nat.pow_add,Nat.pow_one,Nat.pow_two]
  rfl

private def adder (d k m : Formula) :=
  3*(d*m) + d*(m*m) + d*d + 4*d + 5*(d*k)

def accumulatorWidth (r : WidthRule) : Formula := precision r + 2*powerPrecision r + logTerm

theorem accumulatorWidth_value (r : WidthRule) :
    (accumulatorWidth r).value (fields n) = FloatAccumulator.magnitudeWidth n (r.bits n)+1 := by
  simp only [accumulatorWidth,Shape.value_add,Shape.value_mul,precision_value,power_value]
  unfold FloatAccumulator.magnitudeWidth FloatAccumulator.limit
  change r.bits n + 2*2^(r.bits n) + n.log2 = _
  have pos := Nat.two_pow_pos (r.bits n)
  omega

def signedBranchSize (r : WidthRule) : Formula :=
  let p := stateWidth r
  let w := accumulatorWidth r
  let k := logTerm+1
  let m := nTerm*(scale*2)+1
  let acc := nTerm*(p+rows r+w) + (1+adder w k m)
  acc+(w+w+p*w+p)

def sumSize (r : WidthRule) : Formula :=
  .ifZero (precision r) (stateWidth r) (2*signedBranchSize r+(1+3*stateWidth r))

theorem signedBranch_value (r : WidthRule) :
    let s := r.bits n
    let p := width s
    let w := FloatAccumulator.magnitudeWidth n s+1
    let k := n.log2+1
    (signedBranchSize r).value (fields n) =
      n*(p+2^p+w)+(1+IntegerAdder.gateCount w k (n*2^k+1))+(w+w+p*w+p) := by
  simp only [signedBranchSize,accumulatorWidth_value,Shape.value_add,Shape.value_mul,
    stateWidth_value,rows_value,adder,nTerm,logTerm,scale,Shape.value_var,fields]
  rw [Nat.pow_succ (2:Nat) n.log2]
  rfl

theorem sum_value (r : WidthRule) : (sumSize r).value (fields n) = (FloatSumCircuit.circuit n (r.bits n)).size := by
  rw [FloatSumCircuit.exact_size]
  change (if _ = 0 then _ else _) = _
  simp only [Shape.value_add,Shape.value_mul,precision_value,stateWidth_value,
    signedBranch_value,FloatSumCircuit.exactSize]
  rfl

def headSize (r : WidthRule) : Formula :=
  let p := stateWidth r
  let pairs := nTerm*nTerm
  pairs*((p+p)+(rows r).pow 2+p) + pairs*((p+(p+p))+(rows r).pow 3+p) + 2*(nTerm*sumSize r)

theorem head_value (r : WidthRule) : (headSize r).value (fields n) = ScoreWires.headSpan n (r.bits n) := by
  simp only [headSize,Shape.value_add,Shape.value_mul,Shape.value_pow,stateWidth_value,rows_value,
    sum_value,nTerm,Shape.value_var,fields,ScoreWires.headSpan]
  let p := width (r.bits n)
  have sq : (2^p)^2=2^(p+p) := by rw [← Nat.pow_mul,Nat.mul_two]
  have cube : (2^p)^3=2^(p+(p+p)) := by rw [← Nat.pow_mul]; congr 1; omega
  rw [sq,cube]
  rfl

def layer (r : WidthRule) (h : Nat) : Formula :=
  let p := stateWidth r
  .lit h * headSize r + nTerm*(.lit (h+1)*p+(rows r).pow (h+1)+p)

theorem layer_value (r : WidthRule) (h : Nat) :
    (layer r h).value (fields n) = ScoreWires.layerSize n (r.bits n) h := by
  simp only [layer,Shape.value_add,Shape.value_mul,Shape.value_pow,Shape.value_lit,stateWidth_value,rows_value,
    head_value,nTerm,Shape.value_var,fields,ScoreWires.layerSize]
  rw [Nat.mul_comm (h+1),Nat.pow_mul]

/-- First address after embedding and the selected prefix of layers,
including input ports and the shared constant. -/
def prefixEnd (r : WidthRule) (k : Nat) (heads : List Nat) : Formula :=
  nTerm * .lit k + 1 + (nTerm*(.lit (k+2^k)+stateWidth r) + (heads.map (layer r)).foldr (·+·) 0)

theorem prefix_value (r : WidthRule) (k : Nat) (heads : List Nat) :
    (prefixEnd r k heads).value (fields n) = n*k+1+ScoreWires.prefixSize k n (r.bits n) heads := by
  have total : Shape.value (fields n) ((heads.map (layer r)).foldr (·+·) 0) =
      (heads.map (ScoreWires.layerSize n (r.bits n))).sum := by
    induction heads with
    | nil => rfl
    | cons h hs ih => simp only [List.map_cons,List.foldr_cons,List.sum_cons,Shape.value_add,layer_value,ih]
  simp only [prefixEnd,Shape.value_add,Shape.value_mul,Shape.value_lit,stateWidth_value,
    nTerm,Shape.value_var,fields,total,ScoreWires.prefixSize]
  rfl

#print axioms sum_value
#print axioms prefix_value
end Threshold.Layout.Dimensions
