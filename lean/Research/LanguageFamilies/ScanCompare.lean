module

public import Research.LanguageFamilies.Rotate

@[expose] public section

/-!
# Local scans over a binary alphabet and gated delta memories

A one-bit scan can toggle on every letter, so it never stabilizes on a power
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

end NNExpressivity.Families
