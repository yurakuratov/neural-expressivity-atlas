module

public import Research.LanguageFamilies.Finite

@[expose] public section

/-!
# A distinction between numeric rounding and arbitrary scalar recoding

For a fixed write on a normalized key the gated delta update of each row
has positive definite linear part α(I − βkkᵀ), for α > 0 and 0 < β < 1.
Nearest-value rounding therefore increases an explicit potential strictly
whenever the stored row changes. This argument allows arbitrary deterministic
tie breaking. It does not impose a common bound on the width or on precision.
-/

namespace NNExpressivity.Families
noncomputable section

variable {I O : Type*} [Fintype I]

def matApply (M : O → I → ℝ) (x : I → ℝ) (c : O) : ℝ :=
  ∑ i, M c i * x i

def squaredNorm (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

def deltaUpdate (M : O → I → ℝ) (x : I → ℝ) (ν : O → ℝ)
    (β : ℝ) : O → I → ℝ :=
  fun c i => M c i + β * (ν c - matApply M x c) * x i

namespace DeltaNet
variable {K V : Type} [Fintype K]

structure Write (K V : Type) where
  key : K → ℝ
  value : V → ℝ
  α : ℝ
  β : ℝ

def step (S : V → K → ℝ) (u : Write K V) : V → K → ℝ :=
  deltaUpdate (fun i j => u.α * S i j) u.key u.value u.β
abbrev Fixed (H Q : Type) (h v k : ℕ) := H × (Fin h → Fin v → Fin k → Q)

end DeltaNet

variable {H V : Type}

/-! A constrained gated-delta subclass. Each head performs an actual real
delta step, then every persistent entry is recoded in the finite alphabet.
The map includes an optional finite local controller. No claim concerns a
particular choice of floating-point rounding inside the step. -/

structure RoundedDelta (H V : Type) (h v k : ℕ) where
  init : DeltaNet.Fixed H V h v k
  decode : V → ℝ
  encode : ℝ → V
  control : Char → H → H × (Fin h → DeltaNet.Write (Fin k) (Fin v))
  read : DeltaNet.Fixed H V h v k → Bool

noncomputable def RoundedDelta.machine {h v k : ℕ} (M : RoundedDelta H V h v k) :
    Recurrent Char (DeltaNet.Fixed H V h v k) where
  init := M.init
  update := fun s a =>
    let c := M.control a s.1
    (c.1, fun i u j =>
      M.encode (DeltaNet.step (fun x y => M.decode (s.2 i x y)) (c.2 i) u j))
  read := M.read

namespace NumericDelta
variable {k v h : ℕ} {V : Type}

def proj (x u : Fin k → ℝ) : ℝ := ∑ j, x j * u j

def potential (α β b : ℝ) (u x : Fin k → ℝ) : ℝ :=
  (α - 1) * squaredNorm x + 2 * β * b * proj x u - α * β * (proj x u)^2

private theorem unit_bound (d u : Fin k → ℝ) (hu : squaredNorm u = 1) :
    (proj d u)^2 ≤ squaredNorm d := by
  have h : 0 ≤ ∑ j, (d j - proj d u * u j)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (∑ j, (d j - proj d u * u j)^2) =
      squaredNorm d - 2 * proj d u * proj d u + (proj d u)^2 * squaredNorm u := by
    change _ = _ - 2 * proj d u * (∑ j, d j * u j) + _ * (∑ j, u j ^ 2)
    rw [Finset.mul_sum, Finset.mul_sum]
    unfold squaredNorm
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e,hu] at h
  linarith

theorem increase {α β b : ℝ} {u x y : Fin k → ℝ}
    (ha : 0 < α) (hb : β ∈ Set.Ioo (0 : ℝ) 1) (hu : squaredNorm u = 1)
    (move : y ≠ x)
    (near : ∀ j, (y j - (α*x j + β*(b-α*proj x u)*u j))^2 ≤
      (x j - (α*x j + β*(b-α*proj x u)*u j))^2) :
    potential α β b u x < potential α β b u y := by
  let d := fun j => y j - x j
  have hd : 0 < squaredNorm d := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp move
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
  have hpos : α*(β*(proj d u)^2) < α*squaredNorm d :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (unit_bound _ _ hu) hb.1.le) (mul_lt_of_lt_one_left hd hb.2)) ha
  have e : proj d u = proj y u - proj x u := by
    simp [proj, d, sub_mul, Finset.sum_sub_distrib]
  have h : 0 ≤ (α-1)*(squaredNorm y-squaredNorm x) - α*squaredNorm d +
      2*β*(b-α*proj x u)*proj d u := by
    change 0 ≤ (α-1)*((∑ j, y j ^ 2) - ∑ j, x j ^ 2) - α*(∑ j, d j ^ 2) +
      2*β*(b-α*proj x u)*(∑ j, d j * u j)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro j _
    dsimp [d]
    linarith [near j]
  rw [e] at h hpos
  unfold potential
  linarith

structure Protocol (M : RoundedDelta Unit V h v k) (decay : Set ℝ) : Prop where
  control : ∀ a i, squaredNorm ((M.control a ()).2 i).key = 1 ∧
    0 < ((M.control a ()).2 i).α ∧ ((M.control a ()).2 i).α ∈ decay ∧
    ((M.control a ()).2 i).β ∈ Set.Ioo (0 : ℝ) 1

structure Nearest (M : RoundedDelta Unit V h v k) : Prop where
  injective : Function.Injective M.decode
  minimizes : ∀ x t, (M.decode (M.encode x) - x)^2 ≤ (M.decode t - x)^2

variable (M : RoundedDelta Unit V h v k) (a : Char)

def measure (s : DeltaNet.Fixed Unit V h v k) (i : Fin h) (r : Fin v) : ℝ :=
  let c := (M.control a ()).2 i
  potential c.α c.β (c.value r) c.key (M.decode ∘ s.2 i r)

theorem row_growth {decay : Set ℝ} (ctrl : Protocol M decay) (nearest : Nearest M)
    (s : DeltaNet.Fixed Unit V h v k) (i : Fin h) (r : Fin v)
    (move : (M.machine.update s a).2 i r ≠ s.2 i r) :
    measure M a s i r < measure M a (M.machine.update s a) i r := by
  obtain ⟨hu,ha,_,hb⟩ := ctrl.control a i
  apply increase ha hb hu
  · intro eq
    exact move (funext fun j => nearest.injective (congrFun eq j))
  · intro j
    let c := (M.control a ()).2 i
    have h := nearest.minimizes
      (DeltaNet.step (fun r j => M.decode (s.2 i r j)) c r j) (s.2 i r j)
    simpa only [RoundedDelta.machine, Function.comp_apply, DeltaNet.step, deltaUpdate,
      matApply, proj, ← Finset.mul_sum, mul_assoc, c, Subsingleton.elim s.1 ()] using h

def total (s : DeltaNet.Fixed Unit V h v k) : ℝ :=
  ∑ p : Fin h × Fin v, measure M a s p.1 p.2

theorem growth {decay : Set ℝ} (ctrl : Protocol M decay) (nearest : Nearest M)
    (s : DeltaNet.Fixed Unit V h v k) (move : M.machine.update s a ≠ s) :
    total M a s < total M a (M.machine.update s a) := by
  apply Finset.sum_lt_sum
  · intro p _
    by_cases he : (M.machine.update s a).2 p.1 p.2 = s.2 p.1 p.2
    · simp [measure, he]
    exact (row_growth M a ctrl nearest s _ _ he).le
  · have hm : (M.machine.update s a).2 ≠ s.2 := fun eq =>
      move (Prod.ext (Subsingleton.elim _ _) eq)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hi
    exact ⟨(i,r), Finset.mem_univ _, row_growth M a ctrl nearest s i r hr⟩

/-- Every fixed token repeated indefinitely eventually leaves the memory
unchanged. The starting memory and the final readout are arbitrary. -/
theorem stable [Fintype V] {decay : Set ℝ} (ctrl : Protocol M decay) (nearest : Nearest M) :
    ∃ t, ∀ n : ℕ, t ≤ n →
      (List.replicate n a ∈ M.machine.accepts ↔ List.replicate (n+1) a ∈ M.machine.accepts) := by
  classical
  let state := fun n => M.machine.run (List.replicate n a)
  have step (n : ℕ) : state (n+1) = M.machine.update (state n) a := by
    simp [state, Recurrent.run, List.replicate_add]
  let states := Finset.univ.filter (fun q => q ∈ Set.range state)
  have mem (n : ℕ) : state n ∈ states :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, rfl⟩
  obtain ⟨q,hq,maximal⟩ := Finset.exists_max_image states (total M a) ⟨_,mem 0⟩
  obtain ⟨t,rfl⟩ := (Finset.mem_filter.mp hq).2
  have fixed : state (t+1) = state t := by
    rw [step]
    by_contra hm
    have h := maximal _ (mem (t+1))
    rw [step] at h
    exact (not_lt.mpr h) (growth M a ctrl nearest _ hm)
  have st (n : ℕ) (hn : t ≤ n) : state (n+1) = state n := by
    induction n, hn using Nat.le_induction with
    | base => exact fixed
    | succ n _ ih =>
      exact (step _).trans ((congrArg (fun q => M.machine.update q a) ih).trans (step _).symm)
  refine ⟨t, fun n hn => ?_⟩
  change M.machine.read (state n) = true ↔ M.machine.read (state (n+1)) = true
  rw [st n hn]

/-- The auxiliary state can summarize an arbitrary finite causal window.
Reading w letters must erase any dependence on the previous window state.
The numerical memory is separate and need not be forgotten. -/
def Local {H : Type} (f : H → Char → H) : Prop :=
  ∃ w : ℕ, ∀ xs : List Char, xs.length = w →
    ∀ p q : H, xs.foldl f p = xs.foldl f q

variable {H : Type} (D : RoundedDelta H V h v k)

/-- Freeze the auxiliary state while retaining the complete memory,
including the values present at the end of the warmup. -/
def freeze (s : DeltaNet.Fixed H V h v k) : RoundedDelta Unit V h v k where
  init := ((),s.2)
  decode := D.decode
  encode := D.encode
  control := fun b _ => ((),(D.control b s.1).2)
  read := fun x => D.read (s.1,x.2)

theorem window_stable [Fintype V] {decay : Set ℝ}
    (locality : Local (fun q b => (D.control b q).1))
    (valid : ∀ s, Protocol (freeze D s) decay ∧ Nearest (freeze D s)) :
    ∃ t, ∀ n : ℕ, t ≤ n →
      (List.replicate n a ∈ D.machine.accepts ↔ List.replicate (n+1) a ∈ D.machine.accepts) := by
  obtain ⟨w,hw⟩ := locality
  let state := fun n => D.machine.run (List.replicate n a)
  have step (n : ℕ) : state (n+1) = D.machine.update (state n) a := by
    simp [state, Recurrent.run, List.replicate_add]
  have ctrl (n : ℕ) : (state n).1 =
      (List.replicate n a).foldl (fun q b => (D.control b q).1) D.init.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [step, List.replicate_add, List.foldl_append, ← ih]
      rfl
  have fixed : (state (w+1)).1 = (state w).1 := by
    rw [ctrl, ctrl, List.replicate_succ, List.foldl_cons]
    exact hw _ (List.length_replicate ..) _ _
  rw [step] at fixed
  let B := freeze D (state w)
  let after := fun n => B.machine.run (List.replicate n a)
  have next (n : ℕ) : after (n+1) = B.machine.update (after n) a := by
    simp [after, Recurrent.run, List.replicate_add]
  have couple (n : ℕ) : state (w+n) = ((state w).1, (after n).2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, step, ih, next]
      exact Prod.ext fixed rfl
  obtain ⟨t,ht⟩ := stable B a (valid _).1 (valid _).2
  refine ⟨w+t, fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show w ≤ n by omega)
  change D.machine.read (state (w+i)) = true ↔ D.machine.read (state (w+i+1)) = true
  rw [couple, Nat.add_assoc, couple]
  exact ht i (by omega)

def Window (decay : Set ℝ) (numeric : Bool) : Family Char :=
  {L | ∃ (H V : Type) (_ : Fintype H) (_ : Fintype V) (h v k : ℕ)
      (B : RoundedDelta H V h v k),
     Local (fun q b => (B.control b q).1) ∧
     (∀ s, Protocol (freeze B s) decay ∧ (numeric = true → Nearest (freeze B s))) ∧
     B.machine.accepts = L}

theorem window_upper (decay : Set ℝ) (numeric : Bool) : Window decay numeric ⊆ Regular Char := by
  rintro _ ⟨H,V,hH,hV,h,v,k,B,_,_,rfl⟩
  exact B.machine.regular

abbrev Gated := Window (Set.Ioo 0 1) true

end NumericDelta
end
end NNExpressivity.Families
