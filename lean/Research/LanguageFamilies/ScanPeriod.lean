module

public import Research.LanguageFamilies.Scan

@[expose] public section

namespace NNExpressivity.Families
theorem cell_period {V : Type} [Fintype V] (f : ℕ → V) (step : V → V)
    (hs : ∀ i, f (i+1) = step (f i)) (n : ℕ) (hn : Fintype.card V ≤ n) :
    f n = f (n + (Fintype.card V).factorial) := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card V + 1) => f i.val) (by simp)
  have pair : ∃ t d, t ≤ Fintype.card V ∧ 0 < d ∧ d ≤ Fintype.card V ∧
      f t = f (t+d) := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨i.val,j.val-i.val,by omega,by omega,by omega,?_⟩
      rw [show i.val + (j.val-i.val) = j.val by omega]
      exact he
    · refine ⟨j.val,i.val-j.val,by omega,by omega,by omega,?_⟩
      rw [show j.val + (i.val-j.val) = i.val by omega]
      exact he.symm
  obtain ⟨t,d,ht,hd,hc,eq⟩ := pair
  have shift (m : ℕ) (hm : t ≤ m) : f m = f (m+d) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero => simpa using eq
    | succ k ih =>
      rw [show t + (k+1) + d = t + k + d + 1 by omega, ← Nat.add_assoc, hs, hs, ih]
  have multiple (k : ℕ) : f n = f (n+d*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (shift _ (by omega))
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hd hc
  rw [hk]
  exact multiple k

end NNExpressivity.Families

/-! Block repetition in the local-cell table interface. -/
namespace NNExpressivity.Families.Periods
variable {A : Type}

def copies (w : List A) : ℕ → List A
  | 0 => []
  | n+1 => copies w n ++ w

theorem copies_add (w : List A) (m n : ℕ) :
    copies w (m+n) = copies w m ++ copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [← Nat.add_assoc,copies,ih,copies,List.append_assoc]

theorem length_copies (w : List A) (n : ℕ) :
    (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul]

theorem run_next {X : Type} (R : Recurrent A X) (w : List A) (n : ℕ) :
    R.run (copies w (n+1)) = w.foldl R.update (R.run (copies w n)) := by
  simp only [Recurrent.run,copies,List.foldl_append]

end NNExpressivity.Families.Periods

/-! Repetition of a fixed nonempty block in the local-cell table interface. -/
namespace NNExpressivity.Families.Periods

theorem run_add {A X : Type} (R : Recurrent A X) (w : List A) (m n : ℕ) :
    R.run (copies w (m+n)) = (copies w n).foldl R.update (R.run (copies w m)) := by
  simp only [Recurrent.run, copies_add, List.foldl_append]

/-- A long enough word overwrites the buffer, whatever the initial states. -/
theorem buffer_forget {A V T : Type} {H P N D W K : ℕ} {ix : Fin N → Fin K}
    (M : Mamba.Stream A V T H P N D W ix) (w : List A)
    (s s' : Mamba.Memory V H P N D W) (d : Fin D) (i : Fin W)
    (h : W ≤ w.length + i.val) :
    (w.foldl M.machine.update s).2.2 d i = (w.foldl M.machine.update s').2.2 d i := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    have hi := i.isLt
    rw [List.length_nil] at h
    omega
  | append_singleton w a ih =>
    rw [List.length_append, List.length_singleton] at h
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change Mamba.shift (w.foldl M.machine.update s).2.2 (M.project a) d i =
      Mamba.shift (w.foldl M.machine.update s').2.2 (M.project a) d i
    by_cases hi : i.val + 1 < W
    · simp only [Mamba.shift, dite_eq_left hi]
      exact ih ⟨i.val + 1, hi⟩ (by
        change W ≤ w.length + (i.val + 1)
        omega)
    · simp only [Mamba.shift, dite_eq_right hi]

/-- With equal buffers, each hidden coordinate evolves independently of the
other hidden coordinates and of the previous classification. -/
theorem coordinate_congr {A V T : Type} {H P N D W K : ℕ} {ix : Fin N → Fin K}
    (M : Mamba.Stream A V T H P N D W ix) (w : List A)
    (s s' : Mamba.Memory V H P N D W) (g : Fin H) (p : Fin P) (j : Fin N)
    (hb : s.2.2 = s'.2.2) (hh : s.2.1 g p j = s'.2.1 g p j) :
    (w.foldl M.machine.update s).2.2 = (w.foldl M.machine.update s').2.2 ∧
    (w.foldl M.machine.update s).2.1 g p j =
      (w.foldl M.machine.update s').2.1 g p j := by
  induction w generalizing s s' with
  | nil => exact ⟨hb, hh⟩
  | cons a w ih =>
    refine ih (M.machine.update s a) (M.machine.update s' a) ?_ ?_
    · change Mamba.shift s.2.2 (M.project a) = Mamba.shift s'.2.2 (M.project a)
      rw [hb]
    · change M.cell (s.2.1 g p j)
          (M.decay a (fun d => M.conv d (Mamba.shift s.2.2 (M.project a) d)) g (ix j))
          (M.drive a (fun d => M.conv d (Mamba.shift s.2.2 (M.project a) d)) g j)
          (M.value a (fun d => M.conv d (Mamba.shift s.2.2 (M.project a) d)) g p) =
        M.cell (s'.2.1 g p j)
          (M.decay a (fun d => M.conv d (Mamba.shift s'.2.2 (M.project a) d)) g (ix j))
          (M.drive a (fun d => M.conv d (Mamba.shift s'.2.2 (M.project a) d)) g j)
          (M.value a (fun d => M.conv d (Mamba.shift s'.2.2 (M.project a) d)) g p)
      rw [hb, hh]

/-- A nonempty word also overwrites the stored classification. -/
theorem block_congr {A V T : Type} {H P N D W K : ℕ} {ix : Fin N → Fin K}
    (M : Mamba.Stream A V T H P N D W ix) (w : List A) (hw : w ≠ [])
    (s s' : Mamba.Memory V H P N D W)
    (hh : s.2.1 = s'.2.1) (hb : s.2.2 = s'.2.2) :
    w.foldl M.machine.update s = w.foldl M.machine.update s' := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    have e : M.machine.update s a = M.machine.update s' a := by
      obtain ⟨b, x, c⟩ := s
      obtain ⟨b', x', c'⟩ := s'
      change x = x' at hh
      change c = c' at hb
      subst hh
      subst hb
      rfl
    rw [List.foldl_cons, List.foldl_cons, e]

/-- The period of a repeated block depends only on the storage alphabet. -/
theorem block_period {A V T : Type} [Fintype V] {H P N D W K : ℕ}
    {ix : Fin N → Fin K} (M : Mamba.Stream A V T H P N D W ix) (w : List A) (hw : w ≠ [])
    (n : ℕ) (hn : W + Fintype.card V + 1 ≤ n) :
    copies w n ∈ M.machine.accepts ↔
      copies w (n+(Fintype.card V).factorial) ∈ M.machine.accepts := by
  have hl : 1 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hw
    | cons a w =>
      rw [List.length_cons]
      omega
  obtain ⟨m, rfl⟩ : ∃ m, n = W + m + 1 := ⟨n - W - 1, by omega⟩
  let state := fun t => M.machine.run (copies w t)
  have next (t : ℕ) : state (t+1) = w.foldl M.machine.update (state t) :=
    run_next M.machine w t
  have buffer (t : ℕ) (ht : W ≤ t) : (state t).2.2 = (state W).2.2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
    have e : state t = (copies w W).foldl M.machine.update (state k) := by
      rw [hk]
      exact run_add M.machine w k W
    have len : W ≤ (copies w W).length := by
      have h : W * 1 ≤ W * w.length := Nat.mul_le_mul_left W hl
      rw [Nat.mul_one] at h
      rw [length_copies]
      exact h
    funext d i
    rw [e]
    exact buffer_forget M (copies w W) (state k) M.machine.init d i
      (len.trans (Nat.le_add_right _ _))
  have hidden : (state (W+m)).2.1 =
      (state (W+(m+(Fintype.card V).factorial))).2.1 := by
    funext g p j
    let f := fun t => (state (W+t)).2.1 g p j
    let step := fun x : V =>
      (w.foldl M.machine.update (false, (fun _ _ _ => x), (state W).2.2)).2.1 g p j
    have hs (t : ℕ) : f (t+1) = step (f t) := by
      change (state (W+t+1)).2.1 g p j = step (f t)
      rw [next (W+t)]
      exact (coordinate_congr M w (state (W+t))
        (false, (fun _ _ _ => (state (W+t)).2.1 g p j), (state W).2.2) g p j
        (buffer (W+t) (Nat.le_add_right _ _)) rfl).2
    exact cell_period f step hs m (by omega)
  have same : state (W+m+1) = state (W+(m+(Fintype.card V).factorial)+1) := by
    rw [next (W+m), next (W+(m+(Fintype.card V).factorial))]
    exact block_congr M w hw _ _ hidden
      ((buffer (W+m) (Nat.le_add_right _ _)).trans
        (buffer (W+(m+(Fintype.card V).factorial)) (Nat.le_add_right _ _)).symm)
  have e : W+m+1+(Fintype.card V).factorial =
      W+(m+(Fintype.card V).factorial)+1 := by omega
  change M.machine.read (state (W+m+1)) = true ↔
    M.machine.read (state (W+m+1+(Fintype.card V).factorial)) = true
  rw [e, same]

end NNExpressivity.Families.Periods
