module

public import Research.LanguageFamilies.Recurrent
public import Research.LanguageFamilies.StackLower
public import Research.LanguageFamilies.StackPath
public import Research.LanguageFamilies.Persistent
public import Research.LanguageFamilies.ScanCompare

@[expose] public section

/-!
# Pairwise inclusions between the catalogued language classes

Each of the 11 setups denotes its own concrete class of languages over `Char`.
These classes take five distinct values, called profiles here. Inclusion is
decided on the profiles and transported back to the setups.

The order is `scan, gated ⊂ regular ⊂ stack ⊂ path`, where `scan` and `gated`
are incomparable.
-/

namespace NNExpressivity.Families

/-- The catalogued setups. -/
inductive Setup where
  | reluRNN | sigmoidRNN | tanhRNN | gru | lstm
  | hardStack | frames | ndPath
  | mambaBit | mambaTwoBit | gatedRounded
  deriving DecidableEq

/-- The five distinct classes attained by the setups. -/
inductive Profile where
  | scan | gated | regular | stack | path
  deriving DecidableEq

/-- The profile of each setup. -/
def Setup.profile : Setup → Profile
  | .reluRNN => .regular
  | .sigmoidRNN => .regular
  | .tanhRNN => .regular
  | .gru => .regular
  | .lstm => .regular
  | .hardStack => .stack
  | .frames => .stack
  | .ndPath => .path
  | .mambaBit => .scan
  | .mambaTwoBit => .scan
  | .gatedRounded => .gated

/-- Truth table: `p.included q` holds when the class of `p` lies in that of `q`. -/
def Profile.included : Profile → Profile → Bool
  | .scan, .gated | .gated, .scan => false
  | .scan, _ | .gated, _ => true
  | .regular, .scan | .regular, .gated => false
  | .regular, _ => true
  | .stack, .stack | .stack, .path | .path, .path => true
  | .stack, _ | .path, _ => false

noncomputable section

/-- The concrete class of each setup, by its own definition. -/
def Setup.languages : Setup → Family Char
  | .reluRNN => {L : Language Char | RNNFinite relu L}
  | .sigmoidRNN => {L : Language Char | RNNFinite sigmoid L}
  | .tanhRNN => {L : Language Char | RNNFinite Real.tanh L}
  | .gru => {L : Language Char | GRUFinite L}
  | .lstm => {L : Language Char | DenseLSTMFinite L}
  | .hardStack => Stack Char
  | .frames => Persistent Char
  | .ndPath => Path Char
  | .mambaBit => Mamba1 Bool
  | .mambaTwoBit => Mamba2 Bool
  | .gatedRounded => NumericDelta.Gated

/-- A representative class for each profile. -/
def Profile.languages : Profile → Family Char
  | .scan => Mamba1 Bool
  | .gated => NumericDelta.Gated
  | .regular => Regular Char
  | .stack => Stack Char
  | .path => Path Char

/-- Every setup has exactly the class of its profile. -/
theorem Setup.languages_eq (a : Setup) : a.languages = a.profile.languages := by
  have r := @recurrent_classes Char finiteChar
  cases a with
  | reluRNN => exact r.1
  | sigmoidRNN => exact r.2.1
  | tanhRNN => exact r.2.2.1
  | gru => exact r.2.2.2.1
  | lstm => exact r.2.2.2.2
  | hardStack => rfl
  | frames => exact persistent_eq_stack Char
  | ndPath => rfl
  | mambaBit => rfl
  | mambaTwoBit => exact (scan_eq Bool).symm
  | gatedRounded => rfl

/-- The truth table is correct on all 25 ordered pairs of profiles. -/
theorem Profile.inclusion (p q : Profile) :
    p.languages ⊆ q.languages ↔ p.included q = true := by
  -- Direct inclusions, then their composites.
  have cr : Mamba1 Bool ⊆ Regular Char := scan_lt_regular.1
  have gr : NumericDelta.Gated ⊆ Regular Char := gated_lt_regular.1
  have rs : Regular Char ⊆ Stack Char := regular_lt_stack.1
  have sp : Stack Char ⊆ Path Char := stack_lt_path.1
  have cs : Mamba1 Bool ⊆ Stack Char := Set.Subset.trans cr rs
  have gs : NumericDelta.Gated ⊆ Stack Char := Set.Subset.trans gr rs
  -- Strictness of the two upper steps.
  have nsr : ¬ Stack Char ⊆ Regular Char := regular_lt_stack.2
  have nps : ¬ Path Char ⊆ Stack Char := stack_lt_path.2
  match p, q with
  | .scan, .scan => exact iff_of_true Set.Subset.rfl rfl
  | .scan, .gated => exact iff_of_false scan_gated_incomparable.1 Bool.false_ne_true
  | .scan, .regular => exact iff_of_true cr rfl
  | .scan, .stack => exact iff_of_true cs rfl
  | .scan, .path => exact iff_of_true (Set.Subset.trans cs sp) rfl
  | .gated, .scan => exact iff_of_false scan_gated_incomparable.2 Bool.false_ne_true
  | .gated, .gated => exact iff_of_true Set.Subset.rfl rfl
  | .gated, .regular => exact iff_of_true gr rfl
  | .gated, .stack => exact iff_of_true gs rfl
  | .gated, .path => exact iff_of_true (Set.Subset.trans gs sp) rfl
  | .regular, .scan => exact iff_of_false scan_lt_regular.2 Bool.false_ne_true
  | .regular, .gated => exact iff_of_false gated_lt_regular.2 Bool.false_ne_true
  | .regular, .regular => exact iff_of_true Set.Subset.rfl rfl
  | .regular, .stack => exact iff_of_true rs rfl
  | .regular, .path => exact iff_of_true (Set.Subset.trans rs sp) rfl
  | .stack, .scan =>
    exact iff_of_false (fun h => nsr (Set.Subset.trans h cr)) Bool.false_ne_true
  | .stack, .gated =>
    exact iff_of_false (fun h => nsr (Set.Subset.trans h gr)) Bool.false_ne_true
  | .stack, .regular => exact iff_of_false nsr Bool.false_ne_true
  | .stack, .stack => exact iff_of_true Set.Subset.rfl rfl
  | .stack, .path => exact iff_of_true sp rfl
  | .path, .scan =>
    exact iff_of_false (fun h => nps (Set.Subset.trans h cs)) Bool.false_ne_true
  | .path, .gated =>
    exact iff_of_false (fun h => nps (Set.Subset.trans h gs)) Bool.false_ne_true
  | .path, .regular =>
    exact iff_of_false (fun h => nps (Set.Subset.trans h rs)) Bool.false_ne_true
  | .path, .stack => exact iff_of_false nps Bool.false_ne_true
  | .path, .path => exact iff_of_true Set.Subset.rfl rfl

/-- Inclusion between any two setups is decided by the truth table. Applied in
both directions, this settles all 55 unordered pairs of distinct setups. -/
theorem pair_inclusion (a b : Setup) :
    a.languages ⊆ b.languages ↔ Profile.included a.profile b.profile = true := by
  rw [a.languages_eq, b.languages_eq]
  exact Profile.inclusion a.profile b.profile

/-! ## Both directions of the two equalities between distinct setups -/

/-- Repack a binary local scan with shared decay per head. -/
theorem mamba_to_two : Mamba1 Bool ⊆ Mamba2 Bool :=
  (pair_inclusion .mambaBit .mambaTwoBit).mpr rfl

/-- Repack in the opposite direction, still using binary storage. -/
theorem two_to_mamba : Mamba2 Bool ⊆ Mamba1 Bool :=
  (pair_inclusion .mambaTwoBit .mambaBit).mpr rfl

/-- Hard stack languages are recognized with persistent frames. -/
theorem hard_to_frames : Stack Char ⊆ Persistent Char :=
  (pair_inclusion .hardStack .frames).mpr rfl

/-- Persistent frame languages are recognized by a hard stack. -/
theorem frames_to_hard : Persistent Char ⊆ Stack Char :=
  (pair_inclusion .frames .hardStack).mpr rfl

end
end NNExpressivity.Families
