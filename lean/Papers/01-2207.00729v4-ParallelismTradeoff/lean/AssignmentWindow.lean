import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AssignmentBoundary

/-! Twelve parallel heads pack an assignment window of logarithmic width:
two parities, three possible boundary corrections, and two endpoints.
Only the local activation uses the decoded lengths. -/
namespace Threshold.Prefix.BoundaryAttention
open AdviceGrid (bits)
open FloatAddition (GridFloat)
open Routing (raw)

structure WindowHeads where
  lower : Fin 2 → Fin 3 → GridFloat
  upper : Fin 2 → Fin 3 → GridFloat

def observeWindow (w : List Token) (start : Nat) : WindowHeads :=
  ⟨fun c t => tailHead w start (3+t.val) c.val,
   fun c t => tailHead w (start+bits w.length) (3+t.val) c.val⟩

def biasIndex (N n c : Nat) : Fin 3 := ⟨min (biasFor N n c-3) 2,by omega⟩

private theorem bias_index (hn : n≤N) (c : Fin 2) : 3+(biasIndex N n c.val).val=biasFor N n c.val := by
  have := bias_range hn c.isLt
  simp only [biasIndex]; omega

def collect (N n : Nat) (bank : Fin 2 → Fin 3 → GridFloat) : Nat :=
  let f := fun c => AdviceGrid.unscale 0 (bank c (biasIndex N n c.val))
  f 0+f 1

def packed (N n : Nat) (z : WindowHeads) := collect N n z.lower-collect N n z.upper

private theorem collected (w : List Token) (layout : InputLayout w n) (long : 2≤w.length) (u : Nat) :
    collect w.length n (fun c t => tailHead w u (3+t.val) c.val)=
      suffixSum w (w.length-n+u) 0+suffixSum w (w.length-n+u) 1 := by
  have hn : n≤w.length := by have := layout.1; omega
  have entry (c : Fin 2) : AdviceGrid.unscale 0 (tailHead w u (3+(biasIndex w.length n c.val).val) c.val)=
      suffixSum w (w.length-n+u) c.val := by
    rw [bias_index hn,AdviceGrid.unscale_value,tail_value w layout long u c.val c.isLt]
    simp
  unfold collect; dsimp only; rw [entry 0,entry 1]; rfl

def positions (w : List Token) (cut : Nat) :=
  (List.range w.length).filter fun j => decide (cut≤j ∧ j<cut+bits w.length ∧ raw w j=.one)

private theorem accounting (w : List Token) (cut : Nat) :
    suffixSum w cut 0+suffixSum w cut 1=
      suffixSum w (cut+bits w.length) 0+suffixSum w (cut+bits w.length) 1+
        ((positions w cut).map fun j => 2^(j%bits w.length)).sum := by
  unfold suffixSum positions
  generalize List.range w.length=xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    have parity := Nat.mod_two_eq_zero_or_one j
    have width : 0<bits w.length := Nat.zero_lt_succ _
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    by_cases lo : cut≤j <;> by_cases high : cut+bits w.length≤j <;> by_cases one : raw w j=.one <;>
      rcases parity with p|p <;>
      simp [lo,high,one,p,dataValue,show (j<cut+bits w.length) ↔ ¬cut+bits w.length≤j by omega] at ih ⊢ <;> omega

theorem packed_value (w : List Token) (layout : InputLayout w n) (long : 2≤w.length) (u : Nat) :
    packed w.length n (observeWindow w u)=
      ((positions w (w.length-n+u)).map fun j => 2^(j%bits w.length)).sum := by
  have acc := accounting w (w.length-n+u)
  simp only [packed,observeWindow,collected w layout long,←Nat.add_assoc]
  omega

private theorem modulo_injective {cut x y W : Nat} (hx : cut≤x ∧ x<cut+W) (hy : cut≤y ∧ y<cut+W)
    (eq : x%W=y%W) : x=y := by
  have xform := Nat.div_add_mod x W
  have yform := Nat.div_add_mod y W
  rcases Nat.lt_trichotomy (x/W) (y/W) with h|h|h
  · have z := Nat.mul_le_mul_left W h; rw [Nat.mul_succ] at z; omega
  · rw [h] at xform; omega
  · have z := Nat.mul_le_mul_left W h; rw [Nat.mul_succ] at z; omega

private theorem insert_bit (x i j : Nat) (zero : x.testBit i=false) :
    (2^i+x).testBit j=(decide (i=j) || x.testBit j) := by
  let p := 2^(i+1)
  let low := x%p
  have bound : low<2^i := by
    have q := Nat.mod_mul_right_div_self x (2^i) 2
    have m := Nat.mod_two_eq_zero_or_one (x/2^i)
    simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at zero
    have z : low/2^i=0 := by dsimp [low,p]; rw [Nat.pow_succ,q]; omega
    exact Nat.lt_of_not_ge (fun h => by have := Nat.div_pos h (Nat.two_pow_pos i); omega)
  have lowp : low<p := Nat.mod_lt _ (Nat.two_pow_pos _)
  have extra : 2^i+low<p := by dsimp [p]; rw [Nat.pow_succ]; omega
  have full := Nat.div_add_mod x p
  have bumped : 2^i+x=p*(x/p)+(2^i+low) := by change p*(x/p)+low=x at full; omega
  rcases Nat.lt_trichotomy j i with lt|rfl|gt
  · simp [Nat.testBit_two_pow_add_gt lt,show i≠j by omega]
  · simp [Nat.testBit_two_pow_add_eq,zero]
  · have original : x.testBit j=(x/p).testBit (j-(i+1)) := by
      conv => lhs; rw [←full]
      rw [Nat.testBit_two_pow_mul_add _ lowp,ite_eq_right (by omega)]
    rw [bumped,Nat.testBit_two_pow_mul_add _ extra,ite_eq_right (by omega),original]
    simp [show i≠j by omega]

private theorem read_exponents (xs : List Nat) (unique : xs.Nodup) (j : Nat) :
    ((xs.map (fun p => 2^p)).sum).testBit j=decide (j∈xs) := by
  induction xs generalizing j with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons,List.sum_cons]
    rw [insert_bit _ _ _ (by rw [ih nd]; simp [fresh]),ih nd]
    simp [List.mem_cons,eq_comm]

/-- Recover any selected bit even when the interval straddles the wrap
of the power-of-two value projection, or extends past end of input. -/
theorem packed_bit (w : List Token) (layout : InputLayout w n) (long : 2≤w.length)
    (u j : Nat) (band : u≤j ∧ j<u+bits w.length) (valid : j<n) :
    (packed w.length n (observeWindow w u)).testBit ((w.length-n+j)%bits w.length)=
      (raw w (w.length-n+j)==.one) := by
  let W := bits w.length
  let cut := w.length-n+u
  let addr := w.length-n+j
  let js := positions w cut
  have inBand : cut≤addr ∧ addr<cut+W := by dsimp [cut,addr,W]; omega
  have within (i : Nat) (mem : i∈js) : cut≤i ∧ i<cut+W ∧ raw w i=.one := by
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  have nodup : (js.map (· % W)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb ab eq
    simp only [List.getElem_map] at eq
    have aok : a<js.length := by simpa using ha
    have ca := within _ (List.getElem_mem aok)
    have bok : b<js.length := by simpa using hb
    have cb := within _ (List.getElem_mem bok)
    have nd : js.Nodup := List.nodup_range.filter _
    have distinct := (List.pairwise_iff_getElem (l:=js)).mp nd a b aok bok ab
    exact distinct (modulo_injective ⟨ca.1,ca.2.1⟩ ⟨cb.1,cb.2.1⟩ eq)
  rw [packed_value w layout long]
  have bit := read_exponents _ nodup (addr%W)
  simp only [List.map_map,Function.comp_def] at bit
  rw [bit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]
  constructor
  · intro mem
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    have h := within i hi
    change raw w addr=.one
    rw [←modulo_injective ⟨h.1,h.2.1⟩ inBand eq]; exact h.2.2
  · intro value
    have fit : addr<w.length := by have := layout.1; dsimp [addr]; omega
    exact List.mem_map.mpr ⟨addr,List.mem_filter.mpr ⟨List.mem_range.mpr fit,decide_eq_true ⟨inBand.1,inBand.2,value⟩⟩,rfl⟩

theorem assignment_bit (c : Circuit n g) (x : SharedDNF.Word n) (j : Fin n) (u : Nat)
    (band : u≤j.val ∧ j.val<u+bits (cvp c x).length) :
    let w := cvp c x
    (packed w.length n (observeWindow w u)).testBit ((w.length-n+j.val)%bits w.length)=x j := by
  let w := cvp c x
  have lay := cvp_layout c x
  have long : 2≤w.length := by have hn : 2*n≤w.length := lay.1; have := j.isLt; omega
  dsimp only
  rw [packed_bit w lay long u j.val band j.isLt]
  have idx : w.length-n+j.val=(encode c).length+j.val := by simp [w,cvp,assignment]
  change (raw w (w.length-n+j.val)==.one)=x j
  rw [idx]; simp only [w,raw,cvp,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    assignment,List.getElem?_ofFn,dite_eq_left j.isLt]
  cases x j <;> rfl

#print axioms packed_value
#print axioms assignment_bit
end Threshold.Prefix.BoundaryAttention
