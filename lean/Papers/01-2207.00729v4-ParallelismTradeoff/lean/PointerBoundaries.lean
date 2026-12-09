import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryPointerSlots

/-! Nearest raw delimiters on both sides of a digit. The reverse positional
projection uses the maximum index allowed by the length format, so each
key needs only its own position and the common precision. -/
namespace Threshold.Prefix.PointerSlots
open PositionAttention (precision positionalHead firstPosition)
open Routing (raw nextBoundary)
open AdviceGrid (bits)

def capacity (N : Nat) := 2^(bits N)-1

theorem capacity_spec (N : Nat) : N≤capacity N ∧ bits (capacity N)=bits N := by
  have high : N<2^(bits N) := Nat.lt_log2_self
  have cap : capacity N+1=2^(bits N) := by unfold capacity; have := Nat.two_pow_pos (bits N); omega
  have low : 2^N.log2≤capacity N := by
    change capacity N+1=2^(N.log2+1) at cap; rw [Nat.pow_succ] at cap
    have := Nat.two_pow_pos N.log2; omega
  have pos : capacity N≠0 := by have := Nat.two_pow_pos N.log2; omega
  have a := (Nat.le_log2 pos).mpr low
  have b := (Nat.log2_lt pos).mpr (show capacity N<2^(bits N) by omega)
  unfold bits at b ⊢; omega

private theorem first_min (M : Nat) (xs : List Nat) (s : Nat → Bool) (len : xs.length≤M)
    (fit : ∀ i∈xs,i<M) :
    firstPosition (precision M) M (positionalHead (precision M) xs s)=((xs.filter s).min?).getD M := by
  cases e : (xs.filter s).min? with
  | none => exact PositionAttention.first_empty _ _ _ (List.min?_eq_none_iff.mp e)
  | some j =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp e
    exact PositionAttention.first_selected _ _ _ len fit _ mem least

def reverseIndex (M j : Nat) := M-1-j

def backHead (w : List Token) (t : Nat) (s : Token → Bool) : FloatAddition.GridFloat :=
  let M := capacity w.length
  let rev := reverseIndex M
  let xs := (List.range w.length).map rev
  let mask := fun k => decide (rev k≤t) && s (raw w (rev k))
  positionalHead (precision w.length) xs mask

def previous (w : List Token) (t : Nat) (s : Token → Bool) : Option Nat :=
  let M := capacity w.length
  let j := firstPosition (precision w.length) M (backHead w t s)
  if j<M then some (reverseIndex M j) else none

/-- Exact maximum semantics of the normalized reverse positional head. -/
theorem previous_spec (w : List Token) (t : Nat) (s : Token → Bool) (p : Nat) :
    previous w t s=some p ↔ p<w.length ∧ p≤t ∧ s (raw w p) ∧
      ∀ j, j<w.length → j≤t → s (raw w j) → j≤p := by
  let M := capacity w.length
  let rev := reverseIndex M
  let xs := (List.range w.length).map rev
  let mask := fun k => decide (rev k≤t) && s (raw w (rev k))
  let ys := xs.filter mask
  have cap := (capacity_spec w.length).1
  change w.length≤M at cap
  have fmt : precision w.length=precision M := by simp [M,precision,(capacity_spec w.length).2]
  have back (j : Nat) (hj : j<M) : rev (rev j)=j := by dsimp [rev,reverseIndex]; omega
  have low (j : Nat) (hj : j<M) : rev j<M := by dsimp [rev,reverseIndex]; omega
  have entries (k : Nat) : k∈ys ↔ ∃ j, j<w.length ∧ j≤t ∧ s (raw w j) ∧ rev j=k := by
    constructor
    · intro h
      obtain ⟨x,m⟩ := List.mem_filter.mp h
      obtain ⟨j,r,rfl⟩ := List.mem_map.mp x
      have hj := List.mem_range.mp r
      simp only [mask,back j (by omega),Bool.and_eq_true,decide_eq_true_eq] at m
      exact ⟨j,hj,m.1,m.2,rfl⟩
    · rintro ⟨j,hj,jt,hit,rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,
        by simp [mask,back j (by omega),jt,hit]⟩
  have len : xs.length≤M := by simpa [xs] using cap
  have fit (i : Nat) (h : i∈xs) : i<M := by
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp h
    exact low j (Nat.lt_of_lt_of_le (List.mem_range.mp mem) cap)
  let found := firstPosition (precision w.length) M (positionalHead (precision w.length) xs mask)
  change (if found<M then some (rev found) else none)=some p ↔ _
  unfold found
  simp only [fmt,first_min M xs mask len fit]
  change (if ys.min?.getD M<M then some (rev (ys.min?.getD M)) else none)=some p ↔ _
  cases e : ys.min? with
  | none =>
    simp only [Option.getD_none,Nat.lt_irrefl,ite_false,reduceCtorEq,false_iff]
    rintro ⟨hp,pt,hit,_⟩
    have m := (entries (rev p)).2 ⟨p,hp,pt,hit,rfl⟩
    rw [List.min?_eq_none_iff.mp e] at m; exact List.not_mem_nil m
  | some k =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨q,hq,qt,hit,rfl⟩ := (entries k).1 mem
    simp only [Option.getD_some,ite_eq_left (low q (by omega)),back q (by omega),Option.some.injEq]
    have greatest (j : Nat) (hj : j<w.length) (jt : j≤t) (yes : s (raw w j)) : j≤q := by
      have order := least _ ((entries (rev j)).2 ⟨j,hj,jt,yes,rfl⟩)
      dsimp [rev,reverseIndex] at order; omega
    constructor
    · rintro rfl; exact ⟨hq,qt,hit,greatest⟩
    · rintro ⟨hp,pt,yes,great⟩; exact Nat.le_antisymm (great q hq qt hit) (greatest p hp pt yes)

theorem next_spec (w : List Token) (a : Nat) (fit : a≤w.length) :
    let e := nextBoundary w a
    a≤e ∧ e≤w.length ∧ (∀ j, a≤j → j<e → raw w j=.one) ∧ (e<w.length → raw w e≠.one) := by
  let mask := fun j => decide (a≤j ∧ raw w j≠.one)
  let ys := (List.range w.length).filter mask
  have eq : nextBoundary w a=ys.min?.getD w.length := first_min _ _ _ (by simp) (fun _ m => List.mem_range.mp m)
  dsimp only; rw [eq]
  have members (i : Nat) : i∈ys ↔ i<w.length ∧ a≤i ∧ raw w i≠.one := by simp [ys,mask]
  cases e : ys.min? with
  | none =>
    refine ⟨fit,Nat.le_refl _,?_,fun h => False.elim (Nat.lt_irrefl _ h)⟩
    intro j h low
    apply Classical.byContradiction; intro bad
    have m := (members j).2 ⟨low,h,bad⟩
    rw [List.min?_eq_none_iff.mp e] at m; exact List.not_mem_nil m
  | some k =>
    obtain ⟨m,least⟩ := List.min?_eq_some_iff.mp e
    have info := (members k).1 m
    refine ⟨info.2.1,Nat.le_of_lt info.1,?_,fun _ => info.2.2⟩
    intro j ge h
    apply Classical.byContradiction; intro bad
    exact Nat.not_lt_of_ge (least _ ((members j).2 ⟨Nat.lt_trans h info.1,ge,bad⟩)) h

theorem same_end (w : List Token) (a t : Nat) (fit : a≤w.length) (lo : a≤t) (hi : t≤nextBoundary w a) :
    nextBoundary w t=nextBoundary w a := by
  obtain ⟨_,wa,insideA,hitA⟩ := next_spec w a fit
  obtain ⟨_,wt,insideT,hitT⟩ := next_spec w t (by omega)
  rcases Nat.lt_trichotomy (nextBoundary w t) (nextBoundary w a) with h|h|h
  · exact False.elim (hitT (by omega) (insideA _ (by omega) h))
  · exact h
  · exact False.elim (hitA (by omega) (insideT _ hi h))

#print axioms previous_spec
#print axioms next_spec
end Threshold.Prefix.PointerSlots
