module

public import Research.LanguageFamilies.Rotate

@[expose] public section

/-!
# Local scans over a binary alphabet and gated delta memories

An unrestricted one-bit table can toggle on every letter, so it never stabilizes on a power
of one letter, while every numeric gated delta memory does. Conversely, the
rotating delta memory has a block period that no binary scan can realize.
Both classes are regular, so both inclusions into the regular languages
are strict.
-/

namespace NNExpressivity.Families

/-- One head, one state entry, a unit buffer. Every letter negates the bit,
and the classifier returns the new bit. -/
private def toggler : Mamba.Mamba1 Char Bool Bool 1 1 1 where
  init := (false, fun _ _ _ => false, fun _ _ => false)
  project := fun _ _ => false
  conv := fun _ _ => false
  decay := fun _ _ _ _ => false
  drive := fun _ _ _ _ => false
  value := fun _ _ _ _ => false
  cell := fun q _ _ _ => !q
  classify := fun _ _ y => y 0 0 0

private theorem toggler_step (n : ℕ) :
    toggler.machine.run (List.replicate (n+1) 'a') =
      toggler.machine.update (toggler.machine.run (List.replicate n 'a')) 'a' :=
  Rotate.foldl_replicate_snoc toggler.machine.update n toggler.machine.init

/-- Negating a bit that records odd parity matches the successor. -/
private theorem flip_parity (b : Bool) (n : ℕ) (h : b = true ↔ n % 2 = 1) :
    (!b) = true ↔ (n+1) % 2 = 1 := by
  have e : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [e, h]
  omega

/-- After n letters the hidden bit is the parity of n. -/
private theorem toggler_bit (n : ℕ) :
    (toggler.machine.run (List.replicate n 'a')).2.1 0 0 0 = true ↔ n % 2 = 1 := by
  induction n with
  | zero => exact iff_of_false (show ¬ (false = true) by decide) (by omega)
  | succ n ih =>
    rw [toggler_step n]
    have h := flip_parity _ n ih
    exact h

/-- The output bit agrees with the hidden bit, so acceptance oscillates. -/
private theorem toggler_accepts (n : ℕ) :
    List.replicate n 'a' ∈ toggler.machine.accepts ↔ n % 2 = 1 := by
  change (toggler.machine.run (List.replicate n 'a')).1 = true ↔ _
  cases n with
  | zero => exact iff_of_false (show ¬ (false = true) by decide) (by omega)
  | succ n =>
    have h := toggler_bit (n+1)
    rw [toggler_step n] at h ⊢
    exact h

/-- Toggling contradicts stability on powers of one letter. The other
direction is the block period of the rotating memory at decay 99/100. -/
theorem scan_gated_incomparable :
    (¬ Mamba1 Bool ⊆ NumericDelta.Gated) ∧ (¬ NumericDelta.Gated ⊆ Mamba1 Bool) := by
  constructor
  · intro sub
    have mem : toggler.machine.accepts ∈ Mamba1 Bool := ⟨Bool, 1, 1, 1, toggler, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, B, loc, valid, e⟩ := sub mem
    obtain ⟨t, ht⟩ := NumericDelta.window_stable (D := B) (a := 'a') loc
      (fun s => ⟨(valid s).1, (valid s).2 rfl⟩)
    have h := ht t le_rfl
    rw [e, toggler_accepts, toggler_accepts] at h
    omega
  · exact Rotate.numeric_not_scan Bool (decay := Set.Ioo 0 1) (99/100) le_rfl
      (by norm_num) ⟨by norm_num, by norm_num⟩

private theorem scan_upper : Mamba1 Bool ⊆ Regular Char := by
  rintro _ ⟨_, _, _, _, M, rfl⟩
  exact M.regular

/-- Equality would place every gated delta language in the scan class. -/
theorem scan_lt_regular : Mamba1 Bool ⊂ Regular Char :=
  ⟨scan_upper, fun sub => scan_gated_incomparable.2
    (Set.Subset.trans (NumericDelta.window_upper _ _) sub)⟩

/-- Equality would place the toggling scan in the gated delta class. -/
theorem gated_lt_regular : NumericDelta.Gated ⊂ Regular Char :=
  ⟨NumericDelta.window_upper _ _, fun sub => scan_gated_incomparable.1
    (Set.Subset.trans scan_upper sub)⟩

/-! ## Limits of the table abstraction

The toggle above is unavailable to positive affine updates with nearest
rounding on two distinct values. This is a local statement about a scalar
cell. It does not characterize a full numerical Mamba network. -/

open Periods

/-- A real decay α > 0 with nearest rounding never negates a stored bit. -/
theorem numeric_no_flip (dec : Bool → ℝ) (enc : ℝ → Bool) (α c : ℝ) (ha : 0 < α)
    (inj : Function.Injective dec)
    (near : ∀ x t, (dec (enc x) - x)^2 ≤ (dec t - x)^2) :
    ¬ ∀ q, enc (α * dec q + c) = !q := by
  intro h
  have h0 := near (α * dec false + c) false
  have h1 := near (α * dec true + c) true
  rw [h false] at h0
  rw [h true] at h1
  have hn : dec true - dec false ≠ 0 := sub_ne_zero.mpr (fun e => by simpa using inj e)
  have hp : 0 < α * (dec true - dec false)^2 := by positivity
  simp only [Bool.not_false, Bool.not_true] at h0 h1
  nlinarith

/-- If no cell negates its bit, acceptance on a^n stabilizes. -/
theorem no_flip_stable {T : Type} {H P N D W K : ℕ} {ix : Fin N → Fin K}
    (M : Mamba.Stream Char Bool T H P N D W ix)
    (nf : ∀ u x y, ¬ ∀ q, M.cell q u x y = !q) (a : Char) (n : ℕ) (hn : W + 2 ≤ n) :
    copies [a] n ∈ M.machine.accepts ↔ copies [a] (n+1) ∈ M.machine.accepts := by
  obtain ⟨m, rfl⟩ : ∃ m, n = W + m + 1 + 1 := ⟨n - W - 2, by omega⟩
  let state := fun t => M.machine.run (copies [a] t)
  have next (t : ℕ) : state (t+1) = [a].foldl M.machine.update (state t) :=
    run_next M.machine [a] t
  have buffer (t : ℕ) (ht : W ≤ t) : (state t).2.2 = (state W).2.2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
    have e : state t = (copies [a] W).foldl M.machine.update (state k) := by
      rw [hk]; exact run_add M.machine [a] k W
    funext d i
    rw [e]
    exact buffer_forget M (copies [a] W) (state k) M.machine.init d i
      (by rw [length_copies]; simp)
  have idem (f : Bool → Bool) (h : ¬ ∀ q, f q = !q) (q : Bool) : f (f q) = f q := by
    revert f q; decide
  have hidden : (state (W+m+1)).2.1 = (state (W+m+1+1)).2.1 := by
    funext g p j
    let step := fun x : Bool =>
      ([a].foldl M.machine.update (false, (fun _ _ _ => x), (state W).2.2)).2.1 g p j
    have hs (t : ℕ) (ht : W ≤ t) : (state (t+1)).2.1 g p j = step ((state t).2.1 g p j) := by
      rw [next t]
      exact (coordinate_congr M [a] (state t)
        (false, (fun _ _ _ => (state t).2.1 g p j), (state W).2.2) g p j (buffer t ht) rfl).2
    rw [hs (W+m+1) (by omega), hs (W+m) (by omega)]
    let z := fun d => M.conv d (Mamba.shift (state W).2.2 (M.project a) d)
    exact (idem step (fun h => nf (M.decay a z g (ix j)) (M.drive a z g j) (M.value a z g p)
      (fun q => h q)) _).symm
  have same : state (W+m+1+1) = state (W+m+1+1+1) := by
    rw [next (W+m+1), next (W+m+1+1)]
    exact block_congr M [a] (by simp) _ _ hidden
      ((buffer (W+m+1) (by omega)).trans (buffer (W+m+1+1) (by omega)).symm)
  change M.machine.read (state _) = true ↔ M.machine.read (state _) = true
  rw [same]

/-- One finite cell can hold the state of any given DFA. -/
theorem finite_storage_of_regular (L : Language Char) (h : L.IsRegular) :
    ∃ (Q : Type) (_ : Fintype Q), L ∈ Mamba1 Q := by
  classical
  obtain ⟨Q, hQ, D, rfl⟩ := h
  let M : Mamba.Mamba1 Char Q (Q → Q) 1 1 1 :=
    { init := (decide (D.start ∈ D.accept), fun _ _ _ => D.start, fun _ _ => D.start)
      project := fun _ _ => D.start
      conv := fun _ _ => id
      decay := fun _ _ _ _ => id
      drive := fun a _ _ _ => fun q => D.step q a
      value := fun _ _ _ _ => id
      cell := fun q _ u _ => u q
      classify := fun _ _ y => decide (y 0 0 0 ∈ D.accept) }
  refine ⟨Q, hQ, (Q → Q), 1, 1, 1, M, ?_⟩
  have inv (w : List Char) : (M.machine.run w).2.1 0 0 0 = D.eval w ∧
      (M.machine.run w).1 = decide (D.eval w ∈ D.accept) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨rfl, rfl⟩
    | append_singleton w a ih =>
      have e : M.machine.run (w ++ [a]) = M.machine.update (M.machine.run w) a := by
        simp [Recurrent.run]
      have k : D.eval (w ++ [a]) = D.step (D.eval w) a := by simp
      rw [e, k, ← ih.1]
      exact ⟨rfl, rfl⟩
  ext w
  change (M.machine.run w).1 = true ↔ D.eval w ∈ D.accept
  rw [(inv w).2]; simp

/-- The union over all finite cell and buffer alphabets is exactly REG. -/
theorem finite_storage_iff (L : Language Char) :
    (∃ (Q : Type) (_ : Fintype Q), L ∈ Mamba1 Q) ↔ L.IsRegular := by
  constructor
  · rintro ⟨Q, hQ, _, _, _, _, M, rfl⟩
    exact M.regular
  · exact finite_storage_of_regular L

end NNExpressivity.Families
