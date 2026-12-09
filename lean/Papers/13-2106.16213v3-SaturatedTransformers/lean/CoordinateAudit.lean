import Papers.«13-2106.16213v3-SaturatedTransformers».lean.Representation

namespace Saturated

/-- A normalized dyadic distribution at each length n ≥ 2. All scores are ignored.
At position 0 the probability is 1/2^n; at position 1 it is the remainder. -/
def numeratorAt (n j : Nat) : Int :=
  if j=0 then 1 else if j=1 then (2^n : Nat)-1 else 0

def positionalWeights : Coefficients := fun n _ j =>
  if n=1 then ⟨1,0⟩ else ⟨numeratorAt n j.val,n⟩

theorem distribution_mass (m : Nat) :
    (List.ofFn (fun j : Fin (m+2) => numeratorAt (m+2) j.val)).sum =
      ((2^(m+2) : Nat) : Int) := by
  rw [List.ofFn_succ,List.ofFn_succ]
  have rest : ∀ k (n : Nat), (List.ofFn (fun j : Fin k => numeratorAt n (j.val+2))).sum = 0 := by
    intro k n
    have nils (u : Nat) : (List.ofFn fun _ : Fin u => (0:Int)).sum = 0 := by
      induction u with
      | zero => rfl
      | succ u ih => rw [List.ofFn_succ,List.sum_cons]; exact Int.zero_add _ |>.trans ih
    have eq : (fun j : Fin k => numeratorAt n (j.val+2)) = (fun _ => 0) := by
      funext j; simp [numeratorAt]
    rw [eq]; apply nils
  simp only [Fin.val_zero,Fin.val_succ,List.sum_cons]
  rw [rest]
  simp [numeratorAt]; omega

/-- Each fixed output coordinate is constant as a function of the input score,
so it satisfies Definition 9 with a constant allowed to depend on n and j. -/
theorem coordinate_size_preserving (j : Fin n) :
    ∃ C, ∀ scores : Fin n → Dyadic, (positionalWeights n scores j).size ≤ C*((scores j).size+1) := by
  let C := (positionalWeights n (fun _ => zero) j).size
  exact ⟨C,fun scores => Nat.le_mul_of_pos_right C (Nat.zero_lt_succ _)⟩

private def firstValue (j : Fin n) : Dyadic := ⟨if j.val = 0 then 1 else 0,0⟩

/-- First-coordinate embedding is the indicator of position 0. This is its
actual reduced head value after weighting and adding all input positions. -/
theorem coordinate_head_value (m : Nat) :
    reduce (dyadicSum (List.ofFn (fun j : Fin (m+2) =>
      multiply (positionalWeights (m+2) (fun _ => zero) j) (firstValue j)))) =
      ⟨1,m+2⟩ := by
  let N := m+2
  have tail : ∀ t, maxPlaces (List.ofFn fun _ : Fin t => (⟨0,N⟩ : Dyadic)) ≤ N := by
    intro t; induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => rw [List.ofFn_succ]; exact Nat.max_le.mpr ⟨Nat.le_refl _,ih⟩
  have zeros : ∀ t, ((List.ofFn fun _ : Fin t => (⟨0,N⟩ : Dyadic)).map (aligned N)).sum = 0 := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => rw [List.ofFn_succ,List.map_cons,List.sum_cons,ih]; simp [aligned]
  rw [List.ofFn_succ]
  have eq : (fun j : Fin (m+1) =>
      multiply (positionalWeights (m+2) (fun _ => zero) j.succ) (firstValue j.succ)) =
      (fun _ => (⟨0,N⟩ : Dyadic)) := by
    funext j; simp [multiply,positionalWeights,firstValue,N]
  rw [eq]
  have first : multiply (positionalWeights (m+2) (fun _ => zero) 0) (firstValue (0 : Fin (m+2))) = ⟨1,N⟩ := by
    simp [multiply,positionalWeights,firstValue,numeratorAt,N]
  rw [first]
  simp only [dyadicSum,maxPlaces,Nat.max_eq_left (tail _),List.map_cons,List.sum_cons,zeros,
    aligned,Nat.sub_self,Nat.pow_zero,Int.cast_ofNat_Int,Int.mul_one,Int.add_zero,reduce]
  simp [N,reduceAt]

/-- No common logarithmic bound holds, even beyond any finite cutoff. -/
theorem no_uniform_coordinate_bound (C cutoff : Nat) :
    ∃ n ≥ cutoff, 2 ≤ n ∧ C*scale n < (Dyadic.mk 1 n).size := by
  let t := C+cutoff+3
  let n := 2^(t+t)
  have ht : C+cutoff+2 < 2^t := Nat.lt_trans (by dsimp [t]; omega) Nat.lt_two_pow_self
  have growth := Nat.mul_le_mul (show C+cutoff+3 ≤ 2^t by omega) (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
  have hC := Nat.mul_le_mul_right (t+1) (show C ≤ C+cutoff+3 by omega)
  have hn : cutoff+2 ≤ n := by
    have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right t t)
    dsimp [n]; omega
  refine ⟨n,by omega,by omega,?_⟩
  simp only [Dyadic.size,pairSize,bits,Dyadic.denominator,Nat.log2_two_pow,scale,n]
  rw [Nat.pow_add 2 t t]
  have eq : C*(t+t+2) = 2*(C*(t+1)) := by simp [Nat.mul_add,Nat.mul_comm 2]; omega
  rw [eq]; omega

#print axioms distribution_mass
#print axioms coordinate_size_preserving
#print axioms coordinate_head_value
#print axioms no_uniform_coordinate_bound
end Saturated
