module

public import Mathlib.Computability.DFA
public import Mathlib.Tactic

@[expose] public section

/-!
# Real-time stack interfaces

One hard action per input symbol. The stack starts empty. Popping an empty
stack does nothing. A finite controller sees only its state and the top.
The nondeterministic variant reads support by existential acceptance.
-/
namespace NNExpressivity.Families

inductive Command (Γ : Type) where
  | push (a : Γ)
  | pop
  | stay

structure Machine (A H Γ : Type) where
  start : H
  drive : H → Option Γ → A → H × Command Γ
  read : H → Option Γ → Bool

variable {A H Γ : Type}

def perform : Command Γ → List Γ → List Γ
  | .push a, s => a :: s
  | .pop, s => s.tail
  | .stay, s => s

def Machine.step (M : Machine A H Γ) (s : H × List Γ) (a : A) : H × List Γ :=
  let t := M.drive s.1 s.2.head? a
  (t.1, perform t.2 s.2)

def Machine.accepts (M : Machine A H Γ) (w : List A) : Prop :=
  let s := w.foldl M.step (M.start, [])
  M.read s.1 s.2.head? = true

def Stack (A : Type) : Set (Language A) :=
  {L | ∃ (H Γ : Type) (_ : Fintype H) (_ : Fintype Γ) (M : Machine A H Γ),
    ∀ w, M.accepts w ↔ w ∈ L}

structure ND (A Q Γ : Type) where
  initial : Set Q
  transition : Q → Option Γ → A → Q → Command Γ → Prop

variable {Q : Type}

def ND.advance (M : ND A Q Γ) (u : Set (Q × List Γ)) (a : A) : Set (Q × List Γ) :=
  {p | ∃ q s c, (q,s) ∈ u ∧ M.transition q s.head? a p.1 c ∧ p.2 = perform c s}

def ND.reachable (M : ND A Q Γ) (w : List A) : Set (Q × List Γ) :=
  w.foldl M.advance {p | p.1 ∈ M.initial ∧ p.2 = []}

def ND.support (M : ND A Q Γ) (w : List A) : Set (Q × Option Γ) :=
  {p | ∃ s, (p.1,s) ∈ M.reachable w ∧ p.2 = s.head?}

/-- Ordinary existential acceptance, for any set of final observations. -/
def ND.existsPath (M : ND A Q Γ) (F : Q → Option Γ → Bool) (w : List A) : Prop :=
  ∃ q t, (q,t) ∈ M.support w ∧ F q t = true

def Path (A : Type) : Set (Language A) :=
  {L | ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : ND A Q Γ)
     (F : Q → Option Γ → Bool), ∀ w, M.existsPath F w ↔ w ∈ L}

end NNExpressivity.Families
