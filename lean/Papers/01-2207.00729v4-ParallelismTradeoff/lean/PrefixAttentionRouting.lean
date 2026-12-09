import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PositionAttention
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixRouting

/-! An attention layer on the original, unpadded token sequence. Heads
share a signed-magnitude format. A positional value recovers the next
non-one, and two prefix averages supply the input length and node rank. -/
namespace Threshold.Prefix.Routing
open SharedDNF (Word)
open PositionAttention (precision limit positionalHead firstPosition)
open AdviceGrid (normalizedHead unscale normalizedHead_units)

def countPrefix (N k : Nat) (value : Nat → Bool) : Nat :=
  let b := precision N
  let h := normalizedHead b (List.range N) (fun j => decide (j<k)) value
  unscale (limit b-b) h/(2^b/k)

theorem prefix_correct (hk : k≤N) (v : Nat → Bool) :
    countPrefix N k v=(List.range k).countP v := by
  have cut : (List.range N).filter (fun j => decide (j<k))=List.range k := by
    have key := AdviceGrid.keys_of_fit (lo:=0) (len:=k) (N:=N) (by omega)
    simpa [AdviceGrid.keys,←List.range_eq_range'] using key
  simp only [countPrefix,limit]; rw [normalizedHead_units _ _ _ (by simpa using (PositionAttention.precision_bounds N).2.1),
    cut,List.length_range]
  by_cases h : k=0
  · simp [h]
  · exact Nat.mul_div_cancel _ (Nat.div_pos
      (Nat.le_trans hk (Nat.le_of_lt (PositionAttention.precision_bounds N).2.1)) (Nat.pos_of_ne_zero h))

def raw (w : List Token) (j : Nat) := w[j]?.getD .zero

def nextBoundary (w : List Token) (start : Nat) :=
  let score := fun j => decide (start≤j ∧ raw w j≠.one)
  firstPosition (precision w.length) w.length (positionalHead (precision w.length) (List.range w.length) score)

private theorem ones_index (ts : List Token) :
    ones ts=ts.findIdx (fun t => t != .one) := by
  rw [ones,List.takeWhile_eq_take_findIdx_not,List.length_take,Nat.min_eq_left List.findIdx_le_length]
  rfl

theorem boundary_correct (w : List Token) (h : start≤w.length) :
    nextBoundary w start=start+ones (w.drop start) := by
  let xs := w.drop start
  let s := fun j => decide (start≤j ∧ raw w j≠.one)
  let t := xs.findIdx (fun a => a != .one)
  have ht : t≤xs.length := List.findIdx_le_length
  have access (u) (hu : u<xs.length) : raw w (start+u)=xs[u] := by
    have bound : start+u<w.length := by simp [xs] at hu; omega
    simp [raw,List.getElem?_eq_getElem bound,xs]
  have first (j) (mem : j ∈ (List.range w.length).filter s) : start+t≤j := by
    obtain ⟨rng,yes⟩ := List.mem_filter.mp mem
    have ⟨low,good⟩ := of_decide_eq_true yes
    have hi := List.mem_range.mp rng
    have k : j-start<xs.length := by simp [xs]; omega
    have eq := access (j-start) k
    rw [Nat.add_sub_of_le low] at eq
    apply Nat.le_of_not_gt; intro bad
    have fail := List.not_of_lt_findIdx (p:=fun a => a != .one) (xs:=xs) (i:=j-start)
      (by change j-start<t; omega)
    rw [eq] at good; simp_all
  rw [ones_index]
  change firstPosition _ _ (positionalHead _ _ s)=start+t
  by_cases inside : t<xs.length
  · have value := @List.findIdx_getElem Token (fun a => a != .one) xs inside
    have mem : start+t ∈ (List.range w.length).filter s := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by simp [xs] at inside; omega),?_⟩
      simp [s,access t inside] at value ⊢; exact value
    exact PositionAttention.first_selected _ _ _ (by simp) (fun _ m => List.mem_range.mp m) _ mem first
  · have atEnd : start+t=w.length := by simp [xs] at ht inside; omega
    have empty := List.eq_nil_iff_forall_not_mem.mpr (fun j mem => by
      have := first j mem
      have := List.mem_range.mp (List.mem_filter.mp mem).1
      omega)
    rw [atEnd,PositionAttention.first_empty _ _ _ empty]

private theorem ones_take (n : Nat) (xs : List Token) :
    ones (xs.take n)=min n (ones xs) := by
  induction n generalizing xs with
  | zero => simp [ones]
  | succ n ih =>
    cases xs with
    | nil => simp [ones]
    | cons t xs => cases t <;> simp_all [ones,Nat.succ_min_succ]

theorem prefix_value (w : List Token) (k : Nat) (fit : k≤w.length) (f : Token → Bool) :
    countPrefix w.length k (fun j => f (raw w j))=(w.take k).countP f := by
  have src : (List.range k).map (raw w)=w.take k := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left fit]
    · intro i hi _
      have h : i<w.length := Nat.lt_of_lt_of_le (by simpa using hi) fit
      simp [raw,List.getElem?_eq_getElem h]
  rw [prefix_correct fit,←src,List.countP_map]; rfl

/-- The three heads run on the same embedding. A token reads its own
symbol from the residual connection; all addresses below are computed
from the query, the key or the three head outputs. -/
def attentionRole (w : List Token) (p : Nat) : Role :=
  let N := w.length
  let n := countPrefix N N (fun j => raw w j==.input)
  let rank := countPrefix N p (fun j => isNode (raw w j))
  let stop := N-n
  let field := min stop (nextBoundary w (p+1))-(p+1)
  let t := raw w p
  if stop≤p then .assignment (p-stop) (t==.one) else
    match t with
    | .input => .input rank
    | .dir dir => .gate rank dir field
    | .arg => .wire (rank-1) field
    | _ => .skip

theorem attentionRole_eq (w : List Token) (p : Nat) (hp : p<w.length) :
    attentionRole w p=route w p := by
  simp only [attentionRole]; rw [prefix_value _ _ (Nat.le_refl _) (· == .input),
    prefix_value _ _ (Nat.le_of_lt hp) isNode,boundary_correct w hp]
  simp only [List.take_length,←List.count_eq_countP]
  unfold route
  by_cases h : p<w.length-w.count .input
  · simp only [h,Nat.not_le.mpr h,ite_false,ite_true]
    have len := ones_take (w.length-w.count .input-(p+1)) (w.drop (p+1))
    have field : min (w.length-w.count .input) (p+1+ones (w.drop (p+1)))-(p+1)
        =ones ((w.drop (p+1)).take (w.length-w.count .input-(p+1))) := by rw [len]; omega
    rw [field]; unfold raw; cases w[p]?.getD .zero <;> rfl
  · simp [h,Nat.le_of_not_gt h,raw]

theorem raw_layer_correct (c : Circuit n g) (x : Word n) :
    (List.range (cvp c x).length).map (attentionRole (cvp c x))=roles c++assigned x := by
  rw [←route_spec c x]; apply List.map_congr_left; intro i m
  exact attentionRole_eq _ _ (List.mem_range.mp m)

#print axioms raw_layer_correct
end Threshold.Prefix.Routing
