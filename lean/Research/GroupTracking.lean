import Research.PrefixCounting
import Research.TetrahedralGroup

/-! Single-pass group tracking using indexed, unpadded Boolean-valued
normalized heads. A fixed alphabet gives a constant bank of threshold
indicators, all read from the same preceding layer. -/
namespace Research.GroupTracking
open PrefixCounting (countAt countAt_correct)
open TetrahedralGroup

/-- For bound B, B parallel heads test v>0, v>1, ..., v>B-1.
Only the number of heads depends on B. No head reads another head. -/
def mass (n k : Nat) : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | B+1,v => countAt n k (fun j => decide (0<v j)) + mass n k B (fun j => v j-1)

theorem mass_zero (B : Nat) (v : Nat → Nat) : mass n 0 B v=0 := by
  induction B generalizing v with
  | zero => rfl
  | succ B ih => simp [mass,countAt_correct (Nat.zero_le n),ih]

private theorem count_step (hk : k<n) (p : Nat → Bool) :
    countAt n (k+1) p = countAt n k p + (p k).toNat := by
  rw [countAt_correct hk,countAt_correct (Nat.le_of_lt hk),List.range_succ,List.countP_append]
  cases h : p k <;> simp [h]

theorem mass_step (hk : k<n) (B : Nat) (v : Nat → Nat) (fit : v k≤B) :
    mass n (k+1) B v = mass n k B v + v k := by
  induction B generalizing v with
  | zero => simp [mass,Nat.eq_zero_of_le_zero fit]
  | succ B ih =>
    simp only [mass,count_step hk,ih (fun j => v j-1) (by change v k-1≤B; omega)]
    by_cases h : v k=0 <;> simp [h,Nat.pos_of_ne_zero] <;> omega

def cyclic {m : Nat} (n k : Nat) (v : Nat → Fin (m+1)) : Fin (m+1) :=
  ⟨mass n k m (fun j => (v j).val) % (m+1),Nat.mod_lt _ (by omega)⟩

theorem cyclic_zero (v : Nat → Fin (m+1)) : cyclic n 0 v = 0 := by
  apply Fin.ext
  simp [cyclic,mass_zero]

theorem cyclic_step (hk : k<n) (v : Nat → Fin (m+1)) :
    cyclic n (k+1) v = cyclic n k v + v k := by
  apply Fin.ext
  simp only [cyclic,Fin.val_add,mass_step hk m (fun j => (v j).val) (Nat.le_of_lt_succ (v k).isLt)]
  exact (Nat.mod_add_mod ..).symm

/-- The same physical sequence produces every prefix. Outside-range entries
of the total input function are never read by a head. -/
theorem cyclic_product (hk : k≤n) (v : Nat → Fin (m+1)) :
    cyclic n k v = ((List.range k).map v).foldl (· + ·) 0 := by
  induction k with
  | zero => exact cyclic_zero v
  | succ k ih => rw [cyclic_step hk,ih (Nat.le_of_lt hk),List.range_succ,List.map_append,List.foldl_append]; rfl

theorem z60_prefix (v : Nat → Fin 60) (n : Nat) :
    (List.range n).map (fun i => cyclic n (i+1) v) =
    (List.range n).map (fun i => ((List.range (i+1)).map v).foldl (· + ·) 0) := by
  apply List.map_congr_left
  exact fun _ h => cyclic_product (List.mem_range.mp h) v

/-- First layer at key j. The strict prefix supplies the preceding rotation
to transport the new translation. The inclusive rotation and residue are
carried to the output by the residual state. -/
structure First where
  moved : Point
  rot : Fin 3
  residue : Fin 5

def first (n : Nat) (x : Nat → Symbol) (j : Nat) : First :=
  let before := cyclic n j (fun t => (x t).rot)
  ⟨rotate before (x j).shift,before+(x j).rot,cyclic n (j+1) (fun t => (x t).residue)⟩

def oddCount (n k : Nat) (v : Nat → Bool) := decide (countAt n k v % 2=1)

private theorem odd_step (hk : k<n) (v : Nat → Bool) :
    oddCount n (k+1) v = (oddCount n k v ^^ v k) := by
  unfold oddCount
  rw [count_step hk]
  cases h : v k <;> simp <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

def translation (n k : Nat) (s : Nat → First) : Point :=
  (oddCount n k (fun j => (s j).moved.1), oddCount n k (fun j => (s j).moved.2))

/-- Second layer at query i. Its only nonlocal inputs are two rounded heads
on the first layer's translated bits. -/
def outputAt (n : Nat) (s : Nat → First) (i : Nat) : Symbol :=
  ⟨translation n (i+1) s,(s i).rot,(s i).residue⟩

private def summaryAt (n k : Nat) (x : Nat → Symbol) : Symbol :=
  ⟨translation n k (first n x),cyclic n k (fun j => (x j).rot),cyclic n k (fun j => (x j).residue)⟩

private theorem invariant (hk : k≤n) (x : Nat → Symbol) :
    summaryAt n k x = product ((List.range k).map x) := by
  induction k with
  | zero =>
    simp [summaryAt,translation,oddCount,countAt_correct (Nat.zero_le n),cyclic_zero,product,unit]
  | succ k ih =>
    have prev := ih (Nat.le_of_lt hk)
    rw [List.range_succ,List.map_append,product,List.foldl_append]
    change _ = mul (product ((List.range k).map x)) (x k)
    rw [←prev]
    simp [summaryAt,translation,odd_step hk,cyclic_step hk,mul,add,first]

theorem A4Z5_at (hi : i<n) (x : Nat → Symbol) :
    outputAt n (first n x) i = product ((List.range (i+1)).map x) := by
  rw [←invariant hi]
  simp [outputAt,summaryAt,first,cyclic_step hi]

theorem A4Z5_prefix (x : Nat → Symbol) (n : Nat) :
    let states := first n x
    (List.range n).map (outputAt n states) =
      (List.range n).map (fun i => product ((List.range (i+1)).map x)) := by
  apply List.map_congr_left
  exact fun _ mem => A4Z5_at (List.mem_range.mp mem) x

def finalProduct (n : Nat) (x : Nat → Symbol) :=
  match n with
  | 0 => unit
  | i+1 => outputAt (i+1) (first (i+1) x) i

theorem A4Z5_final (x : Nat → Symbol) (n : Nat) :
    finalProduct n x = product ((List.range n).map x) := by
  cases n with
  | zero => rfl
  | succ i => exact A4Z5_at (Nat.lt_succ_self _) x

#print axioms cyclic_product
#print axioms z60_prefix
#print axioms A4Z5_prefix
#print axioms A4Z5_final
end Research.GroupTracking
