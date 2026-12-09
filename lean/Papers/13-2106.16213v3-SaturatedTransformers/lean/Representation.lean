import Papers.«13-2106.16213v3-SaturatedTransformers».lean.DyadicSize

namespace Saturated

def zero : Dyadic := ⟨0,0⟩
def multiply (a b : Dyadic) : Dyadic := ⟨a.numerator*b.numerator, a.places+b.places⟩

/-- Binary fractions may be reduced after an operation. Shifting out a common
factor of two preserves the number and only decreases both field lengths. -/
def reduceAt : Nat → Int → Dyadic
  | 0, p => ⟨p,0⟩
  | k+1, p => if p%2 = 0 then reduceAt k (p/2) else ⟨p,k+1⟩

def reduce (x : Dyadic) := reduceAt x.places x.numerator

theorem reduce_fields (x : Dyadic) : (reduce x).numerator.natAbs ≤ x.numerator.natAbs ∧
    (reduce x).places ≤ x.places := by
  obtain ⟨p,k⟩ := x
  change (reduceAt k p).numerator.natAbs ≤ p.natAbs ∧ (reduceAt k p).places ≤ k
  induction k generalizing p with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    rw [reduceAt]; split
    · have h := ih (p/2)
      exact ⟨Nat.le_trans h.1 (Int.natAbs_ediv_le_natAbs ..),Nat.le_succ_of_le h.2⟩
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem reduce_value (k : Nat) (p : Int) :
    (reduceAt k p).numerator * ((2^k : Nat) : Int) =
      p * (reduceAt k p).denominator := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [reduceAt]; split
    · rename_i even
      have half : p/2*2=p := by omega
      rw [Nat.pow_succ,Int.natCast_mul,← Int.mul_assoc,ih,Int.mul_right_comm]
      change (p/2*2) * _ = _
      rw [half]
    · rfl

theorem reduced_size (x : Dyadic) : (reduce x).size ≤ x.size := by
  have h := reduce_fields x
  have a := log_mono h.1
  simp only [Dyadic.size,pairSize,bits,Dyadic.denominator,Nat.log2_two_pow]
  omega

theorem multiply_size (a b : Dyadic) (ha : a.size ≤ z) (hb : b.size ≤ z) :
    (multiply a b).size ≤ 4*z+3 := by
  have mag (x : Dyadic) (hx : x.size ≤ z) : x.numerator.natAbs < 2^z ∧ x.places ≤ z := by
    simp only [Dyadic.size,pairSize,bits,Dyadic.denominator,Nat.log2_two_pow] at hx
    exact ⟨Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega)),by omega⟩
  have A := mag a ha
  have B := mag b hb
  have ab : (a.numerator*b.numerator).natAbs < 2^(z+z) := by
    rw [Int.natAbs_mul,Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le A.1 (Nat.le_of_lt B.1) (Nat.two_pow_pos _)
  have lg : (a.numerator*b.numerator).natAbs.log2 ≤ z+z := by
    by_cases e : (a.numerator*b.numerator).natAbs = 0
    · simp [e,Nat.log2_zero]
    · exact Nat.le_of_lt ((Nat.log2_lt e).2 ab)
  simp only [multiply,Dyadic.size,pairSize,bits,Dyadic.denominator,Nat.log2_two_pow]
  omega

abbrev State (d n : Nat) := Fin n → Fin d → Dyadic
abbrev Coefficients := (n : Nat) → (Fin n → Dyadic) → Fin n → Dyadic

/-- An output bound for each coordinate of fixed-arity local functions. An
affine bound absorbs the finitely many exceptions of asymptotic size preservation. -/
structure Block (d H : Nat) where
  score : Fin H → (Fin d → Dyadic) → (Fin d → Dyadic) → Dyadic
  act : (Fin d → Dyadic) → (Fin H → Fin d → Dyadic) → Fin d → Dyadic
  A : Nat
  scoreBound : ∀ h u v z, (∀ j, (u j).size ≤ z) → (∀ j, (v j).size ≤ z) →
    (score h u v).size ≤ A*(z+1)
  actBound : ∀ u v z, (∀ j, (u j).size ≤ z) → (∀ h j, (v h j).size ≤ z) →
    ∀ j, (act u v j).size ≤ A*(z+1)

def terms (B : Block d H) (α : Coefficients) (s : State d n) (i : Fin n) (h : Fin H) (j : Fin d) :=
  List.ofFn fun k => multiply (α n (fun t => B.score h (s i) (s t)) k) (s k j)

def head (B : Block d H) (α : Coefficients) (s : State d n) (i : Fin n) (h : Fin H) (j : Fin d) :=
  reduce (dyadicSum (terms B α s i h j))

def step (B : Block d H) (α : Coefficients) (s : State d n) : State d n :=
  fun i => B.act (s i) (head B α s i)

def run (layers : List (Block d H)) (α : Coefficients) (s : State d n) : State d n :=
  layers.foldl (fun prev B => step B α prev) s

def scale (n : Nat) := n.log2+2

/-- Uniformity in this hypothesis concerns the size constant, not circuit uniformity. -/
def LogWeights (α : Coefficients) :=
  ∀ K, ∃ W, ∀ n scores, (∀ j, (scores j).size ≤ K*scale n) →
    ∀ j, (α n scores j).size ≤ W*scale n

theorem plus_one {v K n : Nat} (h : v ≤ K*scale n) : v+1 ≤ (K+1)*scale n := by
  rw [Nat.add_mul,Nat.one_mul]
  have : 1 ≤ scale n := by unfold scale; omega
  omega

theorem bounded_layers (layers : List (Block d H)) (weights : LogWeights α) (K : Nat) :
    ∃ P, ∀ n (s : State d n), (∀ i j, (s i j).size ≤ K*scale n) →
      ∀ i j, (run layers α s i j).size ≤ P*scale n := by
  induction layers generalizing K with
  | nil => exact ⟨K,fun _ _ h => h⟩
  | cons B rest ih =>
    obtain ⟨W,hw⟩ := weights (B.A*(K+1))
    let Z := W+K
    let V := 4*Z+3
    let S := 4*V+5+K
    obtain ⟨P,hp⟩ := ih (B.A*(S+1))
    refine ⟨P,fun n s hs => hp n (step B α s) ?_⟩
    intro i j
    have hn : 1 ≤ scale n := by unfold scale; omega
    have left : ∀ k, (s i k).size ≤ S*scale n := fun k =>
      Nat.le_trans (hs i k) (Nat.mul_le_mul_right _ (by dsimp [S]; omega))
    apply Nat.le_trans (B.actBound _ _ _ left ?_ j)
    · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (plus_one (Nat.le_refl _))
    · intro h k
      have w := hw n (fun t => B.score h (s i) (s t)) (fun t => by
        rw [Nat.mul_assoc]; exact Nat.le_trans (B.scoreBound _ _ _ _ (hs i) (hs t))
          (Nat.mul_le_mul_left _ (plus_one (Nat.le_refl _))))
      have termSize : ∀ x ∈ terms B α s i h k, x.size ≤ V*scale n := by
        intro x hx
        obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hx
        have z1 := Nat.le_trans (w t) (Nat.mul_le_mul_right (scale n) (Nat.le_add_right W K))
        have z2 := Nat.le_trans (hs t k) (Nat.mul_le_mul_right (scale n) (Nat.le_add_left K W))
        have prod := multiply_size _ _ z1 z2
        dsimp [V,Z]; rw [Nat.add_mul,Nat.mul_assoc]
        omega
      have total := dyadic_sum_size _ termSize
      simp only [terms,List.length_ofFn] at total
      apply Nat.le_trans (reduced_size _)
      unfold terms
      dsimp [S]; simp only [Nat.add_mul,Nat.mul_assoc]
      unfold scale at *
      omega

/-- Test every score against every other score using exact cross multiplication. -/
def wins (scores : Fin n → Dyadic) (j : Fin n) : Bool :=
  (List.finRange n).all fun k => decide
    ((scores k).numerator * (scores j).denominator ≤ (scores j).numerator * (scores k).denominator)

def saturated : Coefficients := fun n scores j =>
  if wins scores j then reduce (reciprocal ((List.finRange n).countP (wins scores))) else zero

theorem saturated_weight_bound (scores : Fin n → Dyadic) (i : Fin n) :
    (saturated n scores i).size ≤ 3*scale n := by
  unfold saturated; split
  · apply Nat.le_trans (reduced_size _)
    let count := (List.finRange n).countP (wins scores)
    have hc : count ≤ n := by simpa [count] using (List.countP_le_length (p := wins scores) (l := List.finRange n))
    have lg := log_mono hc
    have num := log_mono (Nat.div_le_self (2^(count.log2+1)) count)
    rw [Nat.log2_two_pow] at num
    change 2*max ((2^(count.log2+1)/count).log2+1) ((2^(count.log2+1)).log2+1)+1 ≤ _
    rw [Nat.log2_two_pow]; unfold scale; omega
  · have : (1:Nat).log2 = 0 := Nat.log2_two_pow (n := 0)
    simp [this,zero,Dyadic.size,pairSize,bits,Dyadic.denominator,Nat.log2_zero,scale]
    omega

theorem saturated_layers (layers : List (Block d H)) (K : Nat) :
    ∃ P, ∀ n (s : State d n), (∀ i j, (s i j).size ≤ K*scale n) →
      ∀ i j, (run layers saturated s i j).size ≤ P*scale n :=
  bounded_layers layers (fun _ => ⟨3,fun _ scores _ j => saturated_weight_bound scores j⟩) K

#print axioms reduce_value
#print axioms multiply_size
#print axioms bounded_layers
#print axioms saturated_weight_bound
#print axioms saturated_layers
end Saturated
