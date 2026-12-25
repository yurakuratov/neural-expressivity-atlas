module

public import Mathlib.Computability.DFA
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! A recognizer reads one letter per step and decides on the final state,
including the initial state for the empty word. -/
namespace NNExpressivity.Families

abbrev Family (A : Type) := Set (Language A)
def Regular (A : Type) : Family A := {L | L.IsRegular}

noncomputable abbrev finiteChar : Fintype Char :=
  Fintype.ofInjective (fun a : Char => a.val.toFin) (by
    rintro ⟨⟨⟨m⟩⟩, _⟩ ⟨⟨⟨n⟩⟩, _⟩ h
    change m = n at h
    subst n
    rfl)

variable {A H Q S : Type}

structure Recurrent (A S : Type) where
  init : S
  update : S → A → S
  read : S → Bool

def Recurrent.run (M : Recurrent A S) (w : List A) : S :=
  w.foldl M.update M.init

def Recurrent.accepts (M : Recurrent A S) : Language A :=
  {w | M.read (M.run w) = true}

def FiniteRecurrent (L : Language A) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (M : Recurrent A S), M.accepts = L

theorem Recurrent.regular [Fintype S] (M : Recurrent A S) :
    M.accepts.IsRegular :=
  ⟨S, inferInstance, ⟨M.update, M.init, {s | M.read s = true}⟩, rfl⟩

/-- The hidden space can be infinite when a finite encoding exactly preserves
updates and readout. A norm bound alone does not provide this encoding. -/
theorem Recurrent.regular_of_encoding [Fintype Q] (M : Recurrent A S)
    (encode : S → Q) (step : Q → A → Q) (out : Q → Bool)
    (hstep : ∀ s a, encode (M.update s a) = step (encode s) a)
    (hout : ∀ s, M.read s = out (encode s)) :
    M.accepts.IsRegular := by
  have fold (w : List A) (s : S) :
      encode (w.foldl M.update s) = w.foldl step (encode s) := by
    induction w generalizing s with
    | nil => rfl
    | cons a t ih => rw [List.foldl_cons, List.foldl_cons, ih, hstep]
  let R : Recurrent A Q := ⟨encode M.init, step, out⟩
  have e : M.accepts = R.accepts := by
    ext w
    change M.read (w.foldl M.update M.init) = true ↔
      out (w.foldl step (encode M.init)) = true
    rw [hout, fold]
  rw [e]
  exact R.regular

theorem finiteRecurrent_iff_regular (L : Language A) :
    FiniteRecurrent L ↔ L.IsRegular := by
  classical
  constructor
  · rintro ⟨S, hS, M, rfl⟩
    exact M.regular
  · rintro ⟨S, hS, M, rfl⟩
    refine ⟨S, hS, ⟨M.start, M.step, fun s => decide (s ∈ M.accept)⟩, ?_⟩
    ext w
    change decide (M.eval w ∈ M.accept) = true ↔ M.eval w ∈ M.accept
    simp

end NNExpressivity.Families
