module

public import Research.LanguageFamilies.Greibach
public import Research.LanguageFamilies.YieldCFG
public import Research.LanguageFamilies.Stack

@[expose] public section

namespace NNExpressivity.Families.NDG

/-! # Nondeterministic real-time stack languages are context-free

A grammar variable `finishV p t` describes the words accepted from state `p` with
top `t` without ever popping that top. A variable `popV p g q` describes the words
which pop the given top `g` for the first time and end in state `q`. -/

variable {A Q Γ : Type}

/-- Grammar variables: start, finish and pop, in this order. -/
abbrev Var (Q Γ : Type) : Type := Option (Sum (Q × Option Γ) (Q × Γ × Q))

abbrev startV : Var Q Γ := none

abbrev finishV (p : Q) (t : Option Γ) : Var Q Γ := some (Sum.inl (p, t))

abbrev popV (p : Q) (g : Γ) (q : Q) : Var Q Γ := some (Sum.inr (p, g, q))

/-! ## The rules -/

/-- A finish variable may stop at an accepting observation. -/
inductive EmptyRule (F : Q → Option Γ → Bool) : Var Q Γ → Prop
  | finish {p : Q} {t : Option Γ} : F p t = true → EmptyRule F (finishV p t)

/-- A single letter may pop the given top at once. -/
inductive LeafRule (M : ND A Q Γ) : Var Q Γ → A → Prop
  | pop {p : Q} {g : Γ} {a : A} {q : Q} :
      M.transition p (some g) a q Command.pop → LeafRule M (popV p g q) a

/-- The start variable chooses an initial state, with the empty stack. -/
inductive UnitRule (M : ND A Q Γ) : Var Q Γ → Var Q Γ → Prop
  | start {p : Q} : p ∈ M.initial → UnitRule M startV (finishV p none)

/-- One letter followed by one variable. -/
inductive OneRule (M : ND A Q Γ) : Var Q Γ → A → Var Q Γ → Prop
  | push {p : Q} {t : Option Γ} {a : A} {r : Q} {b : Γ} :
      M.transition p t a r (Command.push b) →
        OneRule M (finishV p t) a (finishV r (some b))
  | stay {p : Q} {t : Option Γ} {a : A} {r : Q} :
      M.transition p t a r Command.stay → OneRule M (finishV p t) a (finishV r t)
  | bottom {p : Q} {a : A} {r : Q} :
      M.transition p none a r Command.pop →
        OneRule M (finishV p none) a (finishV r none)
  | popStay {p : Q} {g : Γ} {a : A} {r q : Q} :
      M.transition p (some g) a r Command.stay → OneRule M (popV p g q) a (popV r g q)

/-- A push whose symbol is popped later: one letter followed by two variables. -/
inductive TwoRule (M : ND A Q Γ) : Var Q Γ → A → Var Q Γ → Var Q Γ → Prop
  | finish {p : Q} {t : Option Γ} {a : A} {r : Q} {b : Γ} {q : Q} :
      M.transition p t a r (Command.push b) →
        TwoRule M (finishV p t) a (popV r b q) (finishV q t)
  | pop {p : Q} {g : Γ} {a : A} {r : Q} {b : Γ} {m q : Q} :
      M.transition p (some g) a r (Command.push b) →
        TwoRule M (popV p g q) a (popV r b m) (popV m g q)

/-- The rules attached to a machine and a set of final observations. -/
def rules (M : ND A Q Γ) (F : Q → Option Γ → Bool) : Rules A (Var Q Γ) where
  empty := EmptyRule F
  leaf := LeafRule M
  unit := UnitRule M
  one := OneRule M
  two := TwoRule M

/-! ## Forward acceptance from one configuration -/

/-- Some run on the word from the given state and stack ends in an accepting observation. -/
def Good (M : ND A Q Γ) (F : Q → Option Γ → Bool) : List A → Q → List Γ → Prop
  | [], p, s => F p s.head? = true
  | a :: w, p, s => ∃ (r : Q) (c : Command Γ),
      M.transition p s.head? a r c ∧ Good M F w r (perform c s)

theorem good_cons {M : ND A Q Γ} {F : Q → Option Γ → Bool} {a : A} {w : List A}
    {p : Q} {s : List Γ} :
    Good M F (a :: w) p s ↔ ∃ (r : Q) (c : Command Γ),
      M.transition p s.head? a r c ∧ Good M F w r (perform c s) :=
  Iff.rfl

/-- The left fold over sets of configurations agrees with forward acceptance. -/
theorem foldl_iff (M : ND A Q Γ) (F : Q → Option Γ → Bool) (w : List A) :
    ∀ u : Set (Q × List Γ),
      (∃ (q : Q) (s : List Γ), (q, s) ∈ w.foldl M.advance u ∧ F q s.head? = true) ↔
        ∃ (q : Q) (s : List Γ), (q, s) ∈ u ∧ Good M F w q s := by
  induction w with
  | nil =>
    intro u
    exact Iff.rfl
  | cons a w ih =>
    intro u
    refine Iff.trans (ih (M.advance u a)) ?_
    constructor
    · rintro ⟨q, s, ⟨p, t, c, hp, ht, hs⟩, h⟩
      have hs' : s = perform c t := hs
      subst hs'
      exact ⟨p, t, hp, good_cons.mpr ⟨q, c, ht, h⟩⟩
    · rintro ⟨p, t, hp, hg⟩
      obtain ⟨q, c, ht, h⟩ := good_cons.mp hg
      exact ⟨q, perform c t, ⟨p, t, c, hp, ht, rfl⟩, h⟩

/-- Existential acceptance is forward acceptance from an initial state. -/
theorem existsPath_iff (M : ND A Q Γ) (F : Q → Option Γ → Bool) (w : List A) :
    M.existsPath F w ↔ ∃ q ∈ M.initial, Good M F w q [] := by
  constructor
  · rintro ⟨q, t, ⟨s, hr, ht⟩, hf⟩
    have ht' : t = s.head? := ht
    subst ht'
    obtain ⟨p, u, hu, h⟩ :=
      (foldl_iff M F w {x : Q × List Γ | x.1 ∈ M.initial ∧ x.2 = []}).mp ⟨q, s, hr, hf⟩
    obtain ⟨hp, he⟩ := hu
    have he' : u = [] := he
    subst he'
    exact ⟨p, hp, h⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨p, s, hr, hf⟩ :=
      (foldl_iff M F w {x : Q × List Γ | x.1 ∈ M.initial ∧ x.2 = []}).mpr
        ⟨q, [], ⟨hq, rfl⟩, h⟩
    exact ⟨p, s.head?, ⟨s, hr, rfl⟩, hf⟩

/-! ## Soundness -/

/-- The meaning of a variable, uniform in the part of the stack below the top. -/
def Means (M : ND A Q Γ) (F : Q → Option Γ → Bool) (x : Var Q Γ) (w : List A) : Prop :=
  match x with
  | none => ∃ p ∈ M.initial, Good M F w p []
  | some (Sum.inl (p, t)) => ∀ s : List Γ, s.head? = t → Good M F w p s
  | some (Sum.inr (p, g, q)) =>
      ∀ (s : List Γ) (v : List A), Good M F v q s → Good M F (w ++ v) p (g :: s)

theorem sound (M : ND A Q Γ) (F : Q → Option Γ → Bool) {x : Var Q Γ} {w : List A}
    (h : Yield (rules M F) x w) : Means M F x w := by
  induction h with
  | @empty x hr =>
    have hr' : EmptyRule F x := hr
    cases hr' with
    | finish hf =>
      intro s hs
      subst hs
      exact hf
  | @leaf x a hr =>
    have hr' : LeafRule M x a := hr
    cases hr' with
    | @pop p g a q ht =>
      intro s v hv
      change Good M F (a :: v) p (g :: s)
      exact good_cons.mpr ⟨q, Command.pop, ht, hv⟩
  | @unit x y w hr _ ih =>
    have hr' : UnitRule M x y := hr
    cases hr' with
    | @start p hp =>
      have ih' : ∀ s : List Γ, s.head? = none → Good M F w p s := ih
      exact ⟨p, hp, ih' [] rfl⟩
  | @one x a y w hr _ ih =>
    have hr' : OneRule M x a y := hr
    cases hr' with
    | @push p t a r b ht =>
      have ih' : ∀ s : List Γ, s.head? = some b → Good M F w r s := ih
      intro s hs
      subst hs
      exact good_cons.mpr ⟨r, Command.push b, ht, ih' (b :: s) rfl⟩
    | @stay p t a r ht =>
      have ih' : ∀ s : List Γ, s.head? = t → Good M F w r s := ih
      intro s hs
      subst hs
      exact good_cons.mpr ⟨r, Command.stay, ht, ih' s rfl⟩
    | @bottom p a r ht =>
      have ih' : ∀ s : List Γ, s.head? = none → Good M F w r s := ih
      intro s hs
      cases s with
      | nil => exact good_cons.mpr ⟨r, Command.pop, ht, ih' [] rfl⟩
      | cons b s => simp at hs
    | @popStay p g a r q ht =>
      have ih' : ∀ (s : List Γ) (v : List A),
          Good M F v q s → Good M F (w ++ v) r (g :: s) := ih
      intro s v hv
      change Good M F (a :: (w ++ v)) p (g :: s)
      exact good_cons.mpr ⟨r, Command.stay, ht, ih' s v hv⟩
  | @two x a y z u v hr _ _ ihy ihz =>
    have hr' : TwoRule M x a y z := hr
    cases hr' with
    | @finish p t a r b q ht =>
      have ihy' : ∀ (s : List Γ) (v : List A),
          Good M F v q s → Good M F (u ++ v) r (b :: s) := ihy
      have ihz' : ∀ s : List Γ, s.head? = t → Good M F v q s := ihz
      intro s hs
      subst hs
      exact good_cons.mpr ⟨r, Command.push b, ht, ihy' s v (ihz' s rfl)⟩
    | @pop p g a r b m q ht =>
      have ihy' : ∀ (s : List Γ) (v : List A),
          Good M F v m s → Good M F (u ++ v) r (b :: s) := ihy
      have ihz' : ∀ (s : List Γ) (v' : List A),
          Good M F v' q s → Good M F (v ++ v') m (g :: s) := ihz
      intro s v' hv
      change Good M F (a :: ((u ++ v) ++ v')) p (g :: s)
      rw [List.append_assoc]
      exact good_cons.mpr
        ⟨r, Command.push b, ht, ihy' (g :: s) (v ++ v') (ihz' s v' hv)⟩

/-! ## Completeness -/

/-- An accepting run above a nonempty stack either never pops the top, or splits at
the first moment when the top is popped. The bound `n` allows a second use of the
induction hypothesis on the tail left after a pushed symbol is popped. -/
theorem good_cases_top (M : ND A Q Γ) (F : Q → Option Γ → Bool) (n : ℕ) :
    ∀ w : List A, w.length < n → ∀ (p : Q) (g : Γ) (s : List Γ),
      Good M F w p (g :: s) →
        Yield (rules M F) (finishV p (some g)) w ∨
          ∃ (u v : List A) (q : Q),
            w = u ++ v ∧ Yield (rules M F) (popV p g q) u ∧ Good M F v q s := by
  induction n with
  | zero =>
    intro w hw
    exact absurd hw (Nat.not_lt_zero _)
  | succ n ih =>
    intro w hw p g s h
    cases w with
    | nil =>
      have hf : F p (some g) = true := h
      exact Or.inl (Yield.empty (EmptyRule.finish hf))
    | cons a w =>
      have hw' : w.length < n := by
        simp only [List.length_cons] at hw
        omega
      obtain ⟨r, c, ht, hr⟩ := good_cons.mp h
      cases c with
      | push b =>
        have ht' : M.transition p (some g) a r (Command.push b) := ht
        have hr' : Good M F w r (b :: g :: s) := hr
        rcases ih w hw' r b (g :: s) hr' with hf | ⟨u, v, q, he, hu, hv⟩
        · -- The pushed symbol stays forever.
          exact Or.inl (Yield.one (OneRule.push ht') hf)
        · -- The pushed symbol is popped after `u`; analyse the rest of the run.
          subst he
          have hv' : v.length < n := by
            simp only [List.length_append] at hw'
            omega
          rcases ih v hv' q g s hv with hf | ⟨u', v', q', he', hu', hg⟩
          · exact Or.inl (Yield.two (TwoRule.finish ht') hu hf)
          · subst he'
            refine Or.inr ⟨a :: (u ++ u'), v', q', ?_,
              Yield.two (TwoRule.pop ht') hu hu', hg⟩
            simp
      | pop =>
        have ht' : M.transition p (some g) a r Command.pop := ht
        have hr' : Good M F w r s := hr
        exact Or.inr ⟨[a], w, r, rfl, Yield.leaf (LeafRule.pop ht'), hr'⟩
      | stay =>
        have ht' : M.transition p (some g) a r Command.stay := ht
        have hr' : Good M F w r (g :: s) := hr
        rcases ih w hw' r g s hr' with hf | ⟨u, v, q, he, hu, hv⟩
        · exact Or.inl (Yield.one (OneRule.stay ht') hf)
        · subst he
          refine Or.inr ⟨a :: u, v, q, ?_, Yield.one (OneRule.popStay ht') hu, hv⟩
          simp

/-- An accepting run from the empty stack is a finish yield with no top. -/
theorem finish_of_good_nil (M : ND A Q Γ) (F : Q → Option Γ → Bool) (n : ℕ) :
    ∀ w : List A, w.length < n → ∀ p : Q, Good M F w p [] →
      Yield (rules M F) (finishV p none) w := by
  induction n with
  | zero =>
    intro w hw
    exact absurd hw (Nat.not_lt_zero _)
  | succ n ih =>
    intro w hw p h
    cases w with
    | nil =>
      have hf : F p none = true := h
      exact Yield.empty (EmptyRule.finish hf)
    | cons a w =>
      have hw' : w.length < n := by
        simp only [List.length_cons] at hw
        omega
      obtain ⟨r, c, ht, hr⟩ := good_cons.mp h
      cases c with
      | push b =>
        have ht' : M.transition p none a r (Command.push b) := ht
        have hr' : Good M F w r (b :: []) := hr
        rcases good_cases_top M F n w hw' r b [] hr' with hf | ⟨u, v, q, he, hu, hv⟩
        · exact Yield.one (OneRule.push ht') hf
        · subst he
          have hv' : v.length < n := by
            simp only [List.length_append] at hw'
            omega
          exact Yield.two (TwoRule.finish ht') hu (ih v hv' q hv)
      | pop =>
        -- Popping the empty stack leaves it empty.
        have ht' : M.transition p none a r Command.pop := ht
        have hr' : Good M F w r [] := hr
        exact Yield.one (OneRule.bottom ht') (ih w hw' r hr')
      | stay =>
        have ht' : M.transition p none a r Command.stay := ht
        have hr' : Good M F w r [] := hr
        exact Yield.one (OneRule.stay ht') (ih w hw' r hr')

/-- The start variable yields exactly the words accepted from an initial state. -/
theorem yield_start_iff (M : ND A Q Γ) (F : Q → Option Γ → Bool) (w : List A) :
    Yield (rules M F) startV w ↔ ∃ q ∈ M.initial, Good M F w q [] := by
  constructor
  · intro h
    exact sound M F h
  · rintro ⟨q, hq, h⟩
    exact Yield.unit (UnitRule.start hq)
      (finish_of_good_nil M F (w.length + 1) w (Nat.lt_add_one w.length) q h)

/-- Every language of a nondeterministic real-time stack machine is context-free. -/
theorem path_subset_cf (A : Type) [Fintype A] :
    Path A ⊆ {L : Language A | L.IsContextFree} := by
  rintro L ⟨Q, Γ, _, _, M, F, hL⟩
  change L.IsContextFree
  have he : ({w | Yield (rules M F) startV w} : Language A) = L := by
    ext w
    exact (yield_start_iff M F w).trans ((existsPath_iff M F w).symm.trans (hL w))
  rw [← he]
  exact yield_context_free (rules M F) startV

/-- Equality over any finite alphabet, with the same empty-word convention. -/
theorem path_eq_context_free (A : Type) [Fintype A] :
    Path A = {L : Language A | L.IsContextFree} :=
  Set.Subset.antisymm (path_subset_cf A) (cf_subset_path A)

end NNExpressivity.Families.NDG
