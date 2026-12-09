import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceWireCount

/-! Evaluation of one node in the binary circuit advice, using only the
two attention layers and the previous sequence of token states. -/
namespace Threshold.Prefix.AdviceGrid
open SharedDNF (Word)

abbrev rawBit (w : List Bool) (j : Nat) := w[j]?.getD false

/-- Each lane reads its own advice and one previous node or input value. -/
theorem gather_cell (c : Circuit n (g+1)) (x : Word n) (state : Nat → Bool)
    (r : row<width (budget c)) (l : lane<4) (h : i<width (budget c)*width (budget c)) :
    let q := budget c
    let B := width q
    let w := tape c x
    let bit := dataBit c ⟨B,start q,row,lane,i⟩
    gather w.length (rawBit w) state (atCell q row lane i) =
      if lane=0 then bit && state (atCell q (i%B) 3 0)
      else if lane=1 then bit && rawBit w (i%B)
      else if lane=2 then bit else false := by
  intro q B w bit
  have col : i%B<B := Nat.mod_lt _ (Nat.two_pow_pos _)
  have area : 0<B*B := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have inTape : atCell q (i%B) 3 0<w.length := by
    rw [tape_length]; exact (cell_range col (by decide) area).2
  have input : i%B<w.length := by
    rw [tape_length]; change i%B<start q+start q; have := side_le_start q; change B≤start q at this; omega
  have stored : rawBit w (atCell q row lane i)=bit := by
    exact congrArg (fun o : Option Bool => o.getD false) (advice_bit c x r l h)
  simp only [gather,locate_cell (q:=q) r l h,stored]
  have addr : start q+B*B*(4*(i%B)+3)=atCell q (i%B) 3 0 := by simp [atCell,B]
  rw [addr,read_eq inTape,read_eq input]

private def laneCount (q row lane : Nat) (v : Nat → Bool) :=
  (List.range (width q*width q)).countP (fun i => v (atCell q row lane i))

private theorem count_interval (q row lane : Nat) (v : Nat → Bool) :
    let A := width q*width q
    (List.range' (atCell q row lane 0) (2*A)).countP v =
      laneCount q row lane v + laneCount q row (lane+1) v := by
  intro A
  have shift : atCell q row lane 0+A=atCell q row (lane+1) 0 := by
    simp [atCell,A,←Nat.add_assoc,Nat.mul_succ]
  rw [Nat.two_mul,←List.range'_append_1,shift,List.countP_append]
  simp [laneCount,List.range'_eq_map_range,List.countP_map,Function.comp_def,atCell,A]

/-- Comparing equal-length windows cancels their common positive normalization. -/
private theorem compare_cell (c : Circuit n (g+1)) (x : Word n) (v : Nat → Bool)
    (r : row<width (budget c)) (h : i<width (budget c)*width (budget c)) :
    let q := budget c
    let w := tape c x
    let k := fun l => laneCount q row l v
    let dir := dataBit c ⟨width q,start q,row,3,i⟩
    compareRow w.length (rawBit w) v (atCell q row 3 i) =
      if dir then decide (k 0+k 1≤k 2+k 3) else decide (k 2+k 3≤k 0+k 1) := by
  intro q w k dir
  let B := width q
  let A := B*B
  have pos : 0<A := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have endpoint := Nat.mul_le_mul_left A (show 4*row+4≤4*B by change row<B at r; omega)
  rw [Nat.mul_add] at endpoint
  have N : w.length=start q + A*(4*B) := by rw [tape_length]; conv => rhs; arg 2; rw [←start_eq]
  have fit (l : Nat) (hl : l≤2) : atCell q row l 0+2*A≤w.length := by
    have := Nat.mul_le_mul_left A hl
    simp only [atCell,Nat.add_zero,Nat.mul_add,N]
    change start q + (A*(4*row)+A*l)+2*A≤_
    omega
  have positive := scale_pos (Nat.le_trans (Nat.le_add_left ..) (fit 0 (by decide))) (by omega : 0<2*A)
  have stored : rawBit w (atCell q row 3 i)=dir :=
    congrArg (fun o : Option Bool => o.getD false) (advice_bit c x r (by decide) h)
  simp only [compareRow,locate_cell (q:=q) r (by decide : 3<4) h,stored]
  have base : start q+A*(4*row)=atCell q row 0 0 := by simp [atCell,A,B]
  have mid : atCell q row 0 0+2*A=atCell q row 2 0 := by
    simp [atCell,A,B,Nat.mul_add,Nat.add_assoc,Nat.mul_comm 2]
  rw [base,mid,mean_count (fit 0 (by decide)),mean_count (fit 2 (by decide))]
  simp only [Int.ofNat_le,Nat.mul_le_mul_right_iff positive]
  rw [count_interval q row 0 v,count_interval q row 2 v]

/-- On an input row the two heads recover the assignment. On a gate row they
apply the original threshold to the previous node values, one per occurrence. -/
theorem step_node (c : Circuit n (g+1)) (x : Word n) (state : Nat → Bool)
    (r : row<width (budget c)) (h : i<width (budget c)*width (budget c)) :
    let q := budget c
    let w := tape c x
    step w.length (rawBit w) state (atCell q row 3 i) =
      match node c (rowIndex g row) with
      | .input j => x j
      | .gate a => a.eval (fun j => state (atCell q j.val 3 0)) := by
  intro q w
  let B := width q
  let A := B*B
  let v := fun j => state (atCell q j 3 0)
  let bit := fun l j => dataBit c ⟨B,start q,row,l,j⟩
  let gathered := gather w.length (rawBit w) state
  let lane := fun l => (List.range A).countP fun j =>
    if l=0 then bit l j && v (j%B) else if l=1 then bit l j && rawBit w (j%B)
    else if l=2 then bit l j else false
  have count (l : Nat) (hl : l<4) : laneCount q row l gathered=lane l := by
    apply List.countP_congr; intro j hj
    exact iff_of_eq (congrArg (· = true) (gather_cell c x state r hl (List.mem_range.mp hj)))
  unfold step
  rw [compare_cell c x gathered r h]
  dsimp only
  dsimp only [q] at count
  simp only [count 0 (by decide),count 1 (by decide),
    count 2 (by decide),count 3 (by decide)]
  have pos : 0<B := Nat.two_pow_pos _
  have big : B≤A := by simpa [A] using (Nat.mul_le_mul_left B (show 1≤B from pos))
  have nodes : g+1≤B := (capacity c).2
  have arity := node_arity c (rowIndex g row)
  cases e : node c (rowIndex g row) with
  | input j =>
    have col : j.val<B := Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (capacity c).1 nodes)
    have fit := Nat.lt_of_lt_of_le col big
    have one : (List.range A).countP (fun i => decide (i=0))=1 := by
      have bound : 1≤A := by omega
      simpa only [Nat.lt_one_iff,Nat.min_eq_right bound] using count_below A 1
    have eqCol : (List.range A).countP (fun i => decide (i=j.val) && rawBit w (i%B))=
        (x j).toNat := by
      simp only [eq_comm (b := j.val)]
      rw [count_column A j.val (fun i => rawBit w (i%B)),ite_eq_left fit,Nat.mod_eq_of_lt col]
      simp [rawBit,w,input_bit]
    simp [lane,bit,dataBit,e,eqCol,one]
    cases x j <;> decide
  | gate a =>
    simp only [e] at arity
    have size : a.inputs.length≤B := Nat.le_trans arity.2 (Nat.le_of_lt (width_bounds c).1)
    have cutoff := Nat.le_trans arity.1 (Nat.le_trans size big)
    have hits := count_wires B a.inputs v size nodes pos
    change (List.range A).countP _=_ at hits
    unfold activeWire at hits
    simp [lane,bit,dataBit,e,hits,count_below,Nat.min_eq_right cutoff,Gate.eval]
    cases a.direction <;> rfl

#print axioms step_node
end Threshold.Prefix.AdviceGrid
