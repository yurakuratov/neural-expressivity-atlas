import Papers.«13-2106.16213v3-SaturatedTransformers».lean.LocalData

namespace Saturated
variable {arity : Nat → Nat}
open Threshold SharedDNF
open SharedDNF.Embedding (token block offset)

private theorem reduce_shift (p : Int) (k a : Nat) :
    reduceAt (k+a) (p*((2^a : Nat) : Int)) = reduceAt k p := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_succ, Nat.pow_succ,Int.natCast_mul,← Int.mul_assoc]
    simpa [reduceAt] using ih

private theorem max_upper (xs : List Dyadic) (h : ∀ x ∈ xs, x.places ≤ k) : maxPlaces xs ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a as ih => exact Nat.max_le.mpr ⟨h a (by simp),ih fun b hb => h b (by simp [hb])⟩

private theorem le_maximum (xs : List Dyadic) (hx : x ∈ xs) : x.places ≤ maxPlaces xs := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

private theorem change_grid (xs : List Dyadic) (hk : ∀ x ∈ xs, x.places ≤ k) :
    reduceAt k (xs.map (aligned k)).sum = reduce (dyadicSum xs) := by
  let m := maxPlaces xs
  have le := max_upper xs hk
  have row (x : Dyadic) (hx : x ∈ xs) :
      aligned k x = aligned m x * ((2^(k-m) : Nat) : Int) := by
    have l := le_maximum xs hx
    have eq : k-x.places = (m-x.places)+(k-m) := by dsimp [m] at *; omega
    rw [aligned,eq,Nat.pow_add,Int.natCast_mul,← Int.mul_assoc]; rfl
  have sums (ys : List Dyadic) (sub : ∀ x ∈ ys, x ∈ xs) :
      (ys.map (aligned k)).sum = (ys.map (aligned m)).sum * ((2^(k-m) : Nat) : Int) := by
    induction ys with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,Int.add_mul]
      rw [row a (sub _ (by simp)),ih fun x hx => sub x (by simp [hx])]
  rw [sums xs (fun _ => id)]
  change reduceAt k _ = reduceAt m _
  have hs := reduce_shift (xs.map (aligned m)).sum m (k-m)
  rw [show m+(k-m)=k by dsimp [m] at *; omega] at hs
  exact hs

private theorem sum_le (ys : List Nat) (h : ∀ x ∈ ys, x < 2^w) :
    ys.sum ≤ ys.length*2^w := by
  induction ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy]); omega

/-- Sum n small natural numbers, then test the resulting integer. Width t
includes the carry bits for all n addends. -/
theorem read_total {I : Nat → Type} (f : ∀ n, I n → Fin n → Word (arity n) → Nat)
    (read : Readable (fun n (p : I n × Fin n) => f n p.1 p.2))
    (bound : ∀ n i j x, f n i j x < 2^(K*scale n)) :
    Readable (fun n i x => (List.ofFn fun j => f n i j x).sum) := by
  let w := fun n => K*scale n
  let t := fun n => w n+(n.log2+1)
  let packed := fun n (i : I n × (Nat → Bool)) (x : Word (arity n)) (b : Fin (n*w n)) =>
    BinaryWord.bits (w n) (f n i.1 (block b) x) (offset b)
  have wire : Batch (fun n (q : (I n × (Nat → Bool)) × Fin (n*w n)) x => packed n q.1 x q.2) :=
    batch_reindex read (fun n (q : (I n × (Nat → Bool)) × Fin (n*w n)) =>
      ((q.1.1,block q.2),fun a => BinaryWord.bits (w n) a (offset q.2)))
  have ht n : t n ≤ (K+1)*scale n := by dsimp [t,w,scale]; rw [Nat.add_mul]; omega
  have c := batch_sum w t (fun _ => Nat.le_refl _) ht packed wire
    (fun _ q y => q.2 (BinaryWord.value y))
  apply Eq.mp (congrArg Batch _) c
  funext n q x; apply congrArg q.2
  have vals : IntegerAdder.rowValues (packed n q x) = fun j => f n q.1 j x := by
    funext j
    unfold IntegerAdder.rowValues token packed
    simp only [Embedding.block_address,Embedding.offset_address,BinaryWord.value_bits]
    exact Nat.mod_eq_of_lt (bound ..)
  rw [IntegerAdder.sumNet_exact,vals]
  rw [vals]
  have small := sum_le (List.ofFn fun j => f n q.1 j x) (w := w n) (by
    intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact bound ..)
  simp only [List.length_ofFn] at small
  dsimp [t]; rw [Nat.pow_add,Nat.mul_comm (2^(w n))]
  exact Nat.lt_of_le_of_lt small (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _))

private def bias (z : Nat) := 2^(z+z)

private def shifted (z : Nat) (x : Dyadic) := (aligned z x + (bias z : Nat)).toNat

private theorem shifted_spec (hx : x.size ≤ z) :
    (shifted z x : Int) = aligned z x + (bias z : Nat) ∧ shifted z x < 2^(z+z+2) := by
  have mag : x.numerator.natAbs < 2^z := by
    simp only [Dyadic.size,pairSize,bits] at hx
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have cap : (aligned z x).natAbs ≤ bias z := by
    unfold aligned bias
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt mag) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold shifted
  have up := Int.le_natAbs (a := aligned z x)
  have down := Int.le_natAbs (a := -aligned z x)
  simp only [Int.natAbs_neg] at down
  have pos : 0 < bias z := Nat.two_pow_pos _
  have h : 0 ≤ aligned z x + ↑(bias z) := by omega
  refine ⟨Int.toNat_of_nonneg h,?_⟩
  rw [Nat.pow_add 2 (z+z) 2]
  change _ < bias z * 4
  omega

theorem read_dyadic_sum {I : Nat → Type} (f : ∀ n, I n → Fin n → Word (arity n) → Dyadic)
    (read : Readable (fun n (p : I n × Fin n) => f n p.1 p.2))
    (bound : ∀ n i j x, (f n i j x).size ≤ K*scale n) :
    Readable (fun n i x => reduce (dyadicSum (List.ofFn fun j => f n i j x))) := by
  let z := fun n => K*scale n
  let input := fun n (i : I n) j x => shifted (z n) (f n i j x)
  have h := read_total input (read_map read (fun _ p => p) (fun n _ => shifted (z n)))
    (K := 2*K+2) (by
      intro n i j x
      apply Nat.lt_of_lt_of_le (shifted_spec (bound n i j x)).2
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul,Nat.mul_assoc]; unfold scale; omega)
  have c := read_map h (fun _ i => i)
    (fun n _ total => reduceAt (z n) ((total : Int) - (n : Int)*(bias (z n) : Nat)))
  apply Eq.mp (congrArg Readable _) c
  funext n i x
  let xs := List.ofFn fun j => f n i j x
  have small : ∀ v ∈ xs, v.size ≤ z n := by
    intro v hv; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv; exact bound ..
  have eq (ys : List Dyadic) (hy : ∀ v ∈ ys, v.size ≤ z n) :
      (((ys.map (shifted (z n))).sum : Nat) : Int) =
        (ys.map (aligned (z n))).sum + (ys.length : Int)*(bias (z n) : Nat) := by
    induction ys with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ,
        Int.add_mul,Int.one_mul]
      rw [(shifted_spec (hy a (by simp))).1, ih (fun v hv => hy v (by simp [hv]))]
      omega
  have e := eq xs small
  have mapped {α β : Type} (f : Fin n → α) (g : α → β) :
      (List.ofFn f).map g = List.ofFn (fun j => g (f j)) := by
    apply List.ext_getElem <;> simp
  simp only [xs,mapped,List.length_ofFn] at e
  dsimp only [input]
  rw [e,Int.add_sub_cancel]
  rw [← mapped]
  apply change_grid
  intro a ha; have hh := small a ha
  simp only [Dyadic.size,pairSize,bits,Dyadic.denominator,Nat.log2_two_pow] at hh
  omega

#print axioms read_total
#print axioms read_dyadic_sum
end Saturated
