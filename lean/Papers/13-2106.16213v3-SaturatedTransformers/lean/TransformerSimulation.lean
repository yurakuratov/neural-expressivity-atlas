import Papers.«13-2106.16213v3-SaturatedTransformers».lean.SumSimulation

namespace Saturated
variable {arity : Nat → Nat}
open SharedDNF Threshold
open SharedDNF.Embedding (token block offset address)

variable {I J : Nat → Type} {α β : Type}

structure Data (f : ∀ n, I n → Word (arity n) → Dyadic) : Prop where
  read : Readable f
  small : ∃ K, ∀ n i x, (f n i x).size ≤ K*scale n

theorem Data.reindex {f : ∀ n, I n → Word (arity n) → Dyadic}
    (hf : Data f) (ix : ∀ n, J n → I n) : Data (fun n i => f n (ix n i)) :=
  ⟨read_map hf.read ix (fun _ _ => id),by
    obtain ⟨K,h⟩ := hf.small; exact ⟨K,fun n i => h n (ix n i)⟩⟩

/-- Combine differently indexed sources, including empty index types. -/
theorem read_either {f : ∀ n, I n → Word (arity n) → α} {g : ∀ n, J n → Word (arity n) → α}
    (hf : Readable f) (hg : Readable g) :
    Readable (fun n (i : I n ⊕ J n) => Sum.elim (f n) (g n) i) := by
  obtain ⟨P,hP,D,cs⟩ := hf
  obtain ⟨Q,hQ,E,ds⟩ := hg
  refine ⟨_,.plus hP hQ,D+E,fun n q => ?_⟩
  obtain ⟨i,t⟩ := q
  cases i with
  | inl i =>
    obtain ⟨C,h,s,d⟩ := cs n (i,t)
    exact ⟨C,h,Nat.le_trans s (Nat.le_add_right ..),by omega⟩
  | inr j =>
    obtain ⟨C,h,s,d⟩ := ds n (j,t)
    exact ⟨C,h,Nat.le_trans s (Nat.le_add_left ..),by omega⟩

theorem Data.either {f : ∀ n, I n → Word (arity n) → Dyadic} {g : ∀ n, J n → Word (arity n) → Dyadic}
    (hf : Data f) (hg : Data g) :
    Data (fun n (i : I n ⊕ J n) => Sum.elim (f n) (g n) i) := by
  obtain ⟨A,a⟩ := hf.small; obtain ⟨B,b⟩ := hg.small
  refine ⟨read_either hf.read hg.read,A+B,fun n i x => ?_⟩
  rw [Nat.add_mul]
  cases i with
  | inl i => exact Nat.le_trans (a ..) (Nat.le_add_right ..)
  | inr i => exact Nat.le_trans (b ..) (Nat.le_add_left ..)

/-- Any fixed-arity local operation can inspect an entire tuple in one lookup. -/
theorem read_local {f : ∀ n, I n → Word (arity n) → Dyadic} (hf : Data f)
    (m : Nat) (ix : ∀ n, J n → Fin m → I n) (op : ∀ n, J n → (Fin m → Dyadic) → β) :
    Readable (fun n i x => op n i (fun j => f n (ix n i j) x)) := by
  have h := hf.reindex (fun n (q : J n × Fin m) => ix n q.1 q.2)
  obtain ⟨K,b⟩ := h.small
  exact read_map (gather m _ h.read (fun n i j => b n (i,j))) (fun _ i => i) op

theorem read_count (f : ∀ n, I n → Fin n → Word (arity n) → Bool)
    (hf : Readable (fun n (p : I n × Fin n) => f n p.1 p.2)) :
    Readable (fun n i x => (List.finRange n).countP (fun j => f n i j x)) := by
  have h := read_total (fun n i j x => (f n i j x).toNat)
    (read_map hf (fun _ i => i) (fun _ _ => Bool.toNat)) (K := 1) (by
      intro n i j x; have := Nat.one_lt_two_pow (n := scale n) (by unfold scale; omega)
      change (f n i j x).toNat < 2^(1*scale n)
      rw [Nat.one_mul]; cases f n i j x <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega)
  apply Eq.mp (congrArg Readable _) h
  funext n i x
  let p := fun j => f n i j x
  have sum (xs : List (Fin n)) : (xs.map (fun j => (p j).toNat)).sum = xs.countP p := by
    induction xs with
    | nil => rfl
    | cons j js ih => cases hb : p j <;> simp [hb,ih,Nat.add_comm]
  rw [← sum]
  apply congrArg List.sum
  apply List.ext_getElem <;> simp [p]

/-- For a whole row of score bits, the tie predicate is an unbounded AND of
pairwise comparisons. A second threshold sum counts every maximizer. -/
theorem read_weights (scores : ∀ n, I n → Fin n → Word (arity n) → Dyadic)
    (hs : Data (fun n (q : I n × Fin n) => scores n q.1 q.2)) :
    Data (fun n (q : I n × Fin n) x => saturated n (fun k => scores n q.1 k x) q.2) := by
  let cmp := fun (n : Nat) (q : I n × Fin n) (k : Fin n) (x : Word (arity n)) =>
    let a := scores n q.1 k x
    let b := scores n q.1 q.2 x
    decide (a.numerator*b.denominator ≤ b.numerator*a.denominator)
  have comparison : Readable (fun n (p : (I n × Fin n) × Fin n) => cmp n p.1 p.2) := by
    have h := read_local hs 2 (fun n (p : (I n × Fin n) × Fin n) (j : Fin 2) =>
      (p.1.1,if j=0 then p.2 else p.1.2)) (fun _ _ v =>
        decide ((v 0).numerator*(v 1).denominator ≤ (v 1).numerator*(v 0).denominator))
    simpa [cmp] using h
  let win := fun n (p : I n × Fin n) x => wins (fun k => scores n p.1 k x) p.2
  have winRead : Readable win := by
    have h := read_map (read_count cmp comparison) (fun _ i => i) (fun n _ c => decide (c=n))
    apply Eq.mp (congrArg Readable _) h
    funext n p x; apply Bool.eq_iff_iff.mpr
    simp only [win,wins,List.all_eq_true,decide_eq_true_eq]
    change (List.finRange n).countP _ = n ↔ _
    constructor
    · intro h k mem; exact of_decide_eq_true (List.countP_eq_length.mp (h.trans List.length_finRange.symm) k mem)
    · intro h; exact (List.countP_eq_length.mpr (fun k mem => decide_eq_true (h k mem))).trans List.length_finRange
  let count := fun n (i : I n) x => (List.finRange n).countP (fun j => win n (i,j) x)
  have countRead : Readable count := read_count _ winRead
  refine ⟨?_,3,fun _ _ _ => saturated_weight_bound ..⟩
  let Q := fun n => (I n × Fin n) × (Dyadic → Bool)
  have u := batch_reindex winRead (fun n (q : Q n) => (q.1,id))
  have v := batch_reindex countRead (fun n (q : Q n) => (q.1.1,fun c => q.2 (reduce (reciprocal c))))
  have h := batch_binary u v (fun n (q : Q n) b a => if b then a else q.2 zero)
  apply Eq.mp (congrArg Batch _) h
  funext n q x
  change (if win n q.1 x then _ else _) = q.2 (if win n q.1 x then _ else _)
  split <;> rfl

theorem block_data (B : Block d H) (s : ∀ n, Word (arity n) → State d n)
    (hs : Data (fun n (p : Fin n × Fin d) x => s n x p.1 p.2)) :
    Data (fun n (p : Fin n × Fin d) x => step B saturated (s n x) p.1 p.2) := by
  let I := fun n => Fin n × Fin H
  let scores := fun n (i : I n) k x => B.score i.2 (s n x i.1) (s n x k)
  obtain ⟨K,hK⟩ := hs.small
  have sr : Data (fun n (p : I n × Fin n) => scores n p.1 p.2) := by
    have h := read_local hs (d+d) (fun n (p : I n × Fin n) j =>
      Fin.addCases (fun c => (p.1.1,c)) (fun c => (p.2,c)) j)
      (fun _ p v => B.score p.1.2 (fun j => v (Fin.castAdd d j)) (fun j => v (Fin.natAdd d j)))
    refine ⟨by simpa only [scores,Fin.addCases_left,Fin.addCases_right] using h,B.A*(K+1),?_⟩
    intro n p x; rw [Nat.mul_assoc]
    exact Nat.le_trans (B.scoreBound _ _ _ _ (fun j => hK n (p.1.1,j) x) (fun j => hK n (p.2,j) x))
      (Nat.mul_le_mul_left _ (plus_one (Nat.le_refl _)))
  have weight := read_weights scores sr
  let values := hs.either weight
  let ix := fun (n : Nat) (p : (I n × Fin d) × Fin n) (j : Fin 2) =>
    if j = 0 then Sum.inr (p.1.1,p.2) else Sum.inl (p.2,p.1.2)
  let product := fun (n : Nat) (p : I n × Fin d) (k : Fin n) x =>
    multiply (saturated n (fun t => scores n p.1 t x) k) (s n x k p.2)
  have pr : Readable (fun n (q : (I n × Fin d) × Fin n) => product n q.1 q.2) := by
    have h := read_local values 2 ix (fun _ _ v => multiply (v 0) (v 1))
    simpa [ix,product] using h
  let V := 4*(3+K)+3
  have pb n p k x : (product n p k x).size ≤ V*scale n := by
    have w := saturated_weight_bound (fun t => scores n p.1 t x) k
    have v := hK n (k,p.2) x
    have a := Nat.le_trans w (Nat.mul_le_mul_right (scale n) (Nat.le_add_right 3 K))
    have b := Nat.le_trans v (Nat.mul_le_mul_right (scale n) (Nat.le_add_left K 3))
    have h := multiply_size _ _ a b
    dsimp only [Prod.fst,Prod.snd] at h
    dsimp [V,product]; rw [Nat.add_mul,Nat.mul_assoc]
    have : 1 ≤ scale n := by unfold scale; omega
    omega
  have hd : Data (fun n (p : I n × Fin d) x => head B saturated (s n x) p.1.1 p.1.2 p.2) := by
    refine ⟨read_dyadic_sum product pr pb,4*V+5,?_⟩
    intro n p x
    have h := dyadic_sum_size (terms B saturated (s n x) p.1.1 p.1.2 p.2) (z := V*scale n)
      (by intro a ha; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha; exact pb n p k x)
    apply Nat.le_trans (reduced_size _)
    rw [Nat.add_mul,Nat.mul_assoc]; simp only [terms,List.length_ofFn] at *
    unfold scale at *; omega
  let ixA := fun (n : Nat) (p : Fin n × Fin d) (j : Fin (d+H*d)) =>
    Fin.addCases (motive := fun _ => (Fin n × Fin d) ⊕ ((Fin n × Fin H) × Fin d)) (fun c => Sum.inl (p.1,c)) (fun b : Fin (H*d) => Sum.inr ((p.1,block b),offset b)) j
  have act := read_local (hs.either hd) (d+H*d) ixA (fun _ p v =>
    B.act (fun c => v (Fin.castAdd (H*d) c)) (fun h c => v (Fin.natAdd d (address h c))) p.2)
  obtain ⟨P,hP⟩ := saturated_layers [B] K
  refine ⟨by simpa only [ixA,step,Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr,Embedding.block_address,Embedding.offset_address] using act,P,fun n p x => hP n (s n x) (fun i j => hK n (i,j) x) p.1 p.2⟩

#print axioms block_data
end Saturated
