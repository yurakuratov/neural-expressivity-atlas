import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceGrid
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdMean
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdLayout

/-! Attention on the binary advice layout. A head scores a key 1 exactly
when its position lies in the interval computed by the query. Values are
bits. Every head uses a common b-bit fractional rounding convention. -/
namespace Threshold.Prefix.AdviceGrid

def keys (N lo len : Nat) := (List.range N).filter fun j => decide (lo≤j ∧ j<lo+len)

theorem keys_of_fit (fit : lo+len≤N) : keys N lo len=List.range' lo len := by
  let test := fun j => decide (lo≤j ∧ j<lo+len)
  have range : List.range N=List.range lo ++ List.range' lo len ++ List.range' (lo+len) (N-(lo+len)) := by
    conv => lhs; rw [←Nat.add_sub_of_le fit,List.range_add, List.range_add]
    simp only [←List.range'_eq_map_range]
  have before : (List.range lo).filter test=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j h; have := List.mem_range.mp h; simp [test]; omega
  have middle : (List.range' lo len).filter test=List.range' lo len := by
    apply List.filter_eq_self.mpr; intro j h
    have := List.mem_range'_1.mp h; simp_all [test]
  have after : (List.range' (lo+len) (N-(lo+len))).filter test=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j h; have := (List.mem_range'_1.mp h).1; simp [test]; omega
  change (List.range N).filter test=_
  rw [range,List.filter_append,List.filter_append,before,middle,after,List.nil_append,List.append_nil]

def bits (N : Nat) := N.log2+1

def mean (N lo len : Nat) (v : Nat → Bool) : Int :=
  let ks := keys N lo len
  pooled (bits N) ks.length (ks.map v)

def scale (b len : Nat) := (2^b/len)*2^(FloatAddition.signedLimit (b+2)-b)

theorem mean_count (fit : lo+len≤N) (v : Nat → Bool) :
    mean N lo len v=(((List.range' lo len).countP v*scale (bits N) len : Nat) : Int) := by
  unfold mean; dsimp only; rw [keys_of_fit fit,List.length_range',pooled_exact (by simp)]
  have count : ((List.range' lo len).map v).count true=(List.range' lo len).countP v :=
    Threshold.Layout.count_true _ _
  rw [count]; simp only [scale,Nat.mul_assoc]

theorem scale_pos (hi : len≤N) (hn : 0<len) : 0<scale (bits N) len :=
  Nat.mul_pos (Nat.div_pos (Nat.le_trans hi (Nat.le_of_lt Nat.lt_log2_self)) hn) (Nat.two_pow_pos _)

def readBit (N i : Nat) (v : Nat → Bool) := decide (0<mean N i 1 v)

theorem read_eq (h : i<N) (v : Nat → Bool) : readBit N i v=v i := by
  have fit : i+1≤N := h
  have pos := scale_pos (by omega : 1≤N) (by decide)
  rw [readBit,mean_count fit]
  cases eq : v i <;> simp [List.range'_succ,eq,pos]

/-- A source-node head and a primary-input head. The residual bit masks
the selected value. Threshold tokens retain their own advice bit. -/
def gather (N : Nat) (raw state : Nat → Bool) (pos : Nat) : Bool :=
  let z := locate pos
  let col := z.index%z.side
  if z.lane=0 then raw pos && readBit N (z.base+(z.side*z.side)*(4*col+3)) state
  else if z.lane=1 then raw pos && readBit N col raw
  else if z.lane=2 then raw pos else false

/-- Two heads of equal fan-in compare the fraction of active arguments
with the unary cutoff. The direction bit is stored in the node lane. -/
def compareRow (N : Nat) (raw gathered : Nat → Bool) (pos : Nat) : Bool :=
  let z := locate pos
  let area := z.side*z.side
  let lo := z.base+area*(4*z.row)
  let hits := mean N lo (2*area) gathered
  let cutoff := mean N (lo+2*area) (2*area) gathered
  if raw pos then decide (hits≤cutoff) else decide (cutoff≤hits)

def step (N : Nat) (raw state : Nat → Bool) := compareRow N raw (gather N raw state)

def states (w : List Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | t+1 => step w.length (fun j => w[j]?.getD false) (states w t)

/-- A fixed output convention for every advice length. -/
def run (rounds : Nat) (w : List Bool) := states w rounds (w.length-1)

#print axioms keys_of_fit
#print axioms mean_count
end Threshold.Prefix.AdviceGrid
