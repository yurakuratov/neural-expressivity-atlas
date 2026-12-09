import Std

/-! Cell-level unary input and binary work counters for §6. The work head
starts at the low bit on a left-bounded tape. Unwritten cells are blank. -/
namespace SharedDNF.UniformDNF.Controller.Tape

inductive Command where
  | increment | decrement
  deriving DecidableEq

inductive Phase where
  | carry | borrow | inspect | erase | rewind | done
  deriving DecidableEq

/-- The left stack has the nearest cell first. The right list starts under
the head. An empty right list exposes the first blank after the stored digits. -/
structure Config where
  phase : Phase
  left : List Bool
  right : List Bool

def cells (s : Config) := s.left.length + max 1 s.right.length

/-- Each branch reads the current symbol or senses the left boundary, writes
at most one cell, and moves the work head by at most one position. -/
def step : Config → Option Config
  | ⟨.carry, l, []⟩ => some ⟨.rewind, l, [true]⟩
  | ⟨.carry, l, false :: r⟩ => some ⟨.rewind, l, true :: r⟩
  | ⟨.carry, l, true :: r⟩ => some ⟨.carry, false :: l, r⟩
  | ⟨.borrow, _, []⟩ => none
  | ⟨.borrow, l, false :: r⟩ => some ⟨.borrow, true :: l, r⟩
  | ⟨.borrow, l, true :: r⟩ => some ⟨.inspect, false :: l, r⟩
  | ⟨.inspect, b :: l, []⟩ => some ⟨.erase, l, [b]⟩
  | ⟨.inspect, l, b :: r⟩ => some ⟨.rewind, l, b :: r⟩
  | ⟨.erase, l, [_]⟩ => some ⟨.rewind, l, []⟩
  | ⟨.rewind, [], r⟩ => some ⟨.done, [], r⟩
  | ⟨.rewind, b :: l, r⟩ => some ⟨.rewind, l, b :: r⟩
  | _ => none

/-- Every intermediate configuration, including the halted one, fits in B
work cells. The relation records actual individual transitions. -/
inductive Run (B : Nat) : Config → Config → Prop where
  | refl (h : cells s ≤ B) : Run B s s
  | next (h : cells s ≤ B) (transition : step s = some t) (rest : Run B t u) : Run B s u

def inc : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: inc t

def dec : List Bool → List Bool
  | [] => []
  | [true] => []
  | true :: a :: t => false :: a :: t
  | false :: t => true :: dec t

def digits : Nat → List Bool
  | 0 => []
  | n+1 => inc (digits n)

def value : List Bool → Nat
  | [] => 0
  | b :: t => 2 * value t + b.toNat

theorem value_inc (xs : List Bool) : value (inc xs) = value xs + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [inc, value, ih] <;> omega

theorem digits_value (n : Nat) : value (digits n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits, value_inc, ih]

private theorem inc_ne_nil (xs : List Bool) : inc xs ≠ [] := by
  cases xs with
  | nil => decide
  | cons b xs => cases b <;> simp [inc]

/-- A nonempty canonical representation ends in a high one. -/
inductive Canonical : List Bool → Prop where
  | zero : Canonical []
  | one : Canonical [true]
  | bit (b : Bool) : Canonical (a :: t) → Canonical (b :: a :: t)

theorem inc_canonical (h : Canonical xs) : Canonical (inc xs) := by
  induction h with
  | zero => exact .one
  | one => exact .bit false .one
  | bit b h ih =>
    cases b with
    | false => exact .bit true h
    | true =>
      simp only [inc]
      generalize e : inc _ = ys at ih ⊢
      cases ys with
      | nil => exact False.elim (inc_ne_nil _ e)
      | cons => exact .bit false ih

theorem canonical_digits (n : Nat) : Canonical (digits n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact inc_canonical ih

theorem dec_inc (h : Canonical xs) : dec (inc xs) = xs := by
  induction h with
  | zero => rfl
  | one => rfl
  | bit b h ih => cases b <;> simp [inc, dec, ih]

private theorem high_bit (h : Canonical xs) : xs ≠ [] → 2^xs.length ≤ 2*value xs := by
  induction h with
  | zero => simp
  | one => decide
  | bit b h ih =>
    have bound := ih (by simp)
    intro _
    rw [List.length_cons, Nat.pow_succ]
    simp only [value] at *
    omega

theorem digits_length (n : Nat) : (digits n).length ≤ n.log2 + 1 := by
  by_cases e : digits n = []
  · simp [e]
  have bound := high_bit (canonical_digits n) e
  rw [digits_value] at bound
  have lt := Nat.lt_log2_self (n := n)
  apply Nat.le_of_not_gt
  intro bad
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) bad
  rw [Nat.pow_succ] at big
  omega

private theorem rewind_run (l r : List Bool) (h : l.length + max 1 r.length ≤ B) :
    Run B ⟨.rewind,l,r⟩ ⟨.done,[],l.reverse ++ r⟩ := by
  induction l generalizing r with
  | nil =>
    exact .next h rfl (.refl h)
  | cons b l ih =>
    refine .next h rfl ?_
    simpa [List.reverse_cons, List.append_assoc] using
      ih (b :: r) (by simp only [List.length_cons] at *; omega)

private theorem carry_run (l r : List Bool) (h : l.length + (inc r).length ≤ B) :
    Run B ⟨.carry,l,r⟩ ⟨.done,[],l.reverse ++ inc r⟩ := by
  induction r generalizing l with
  | nil =>
    exact .next (by simpa [cells, inc] using h) rfl (rewind_run l [true] (by simpa [inc] using h))
  | cons b r ih =>
    cases b with
    | false =>
      exact .next (by simpa [cells, inc] using h) rfl (rewind_run l (true :: r) (by simpa [inc] using h))
    | true =>
      have grow (xs : List Bool) : xs.length ≤ (inc xs).length := by
        induction xs with
        | nil => simp
        | cons a t it => cases a <;> simp [inc, it]
      have := grow r
      simp only [inc, List.length_cons] at h
      refine .next (by simp [cells]; omega) rfl ?_
      simpa [List.reverse_cons, inc] using ih (false :: l) (by simp; omega)

private theorem borrow_run (l r : List Bool) (hr : Canonical r) (hne : r ≠ [])
    (h : l.length + r.length + 1 ≤ B) :
    Run B ⟨.borrow,l,r⟩ ⟨.done,[],l.reverse ++ dec r⟩ := by
  induction hr generalizing l with
  | zero => contradiction
  | one =>
    simp only [List.length_cons, List.length_nil] at h
    refine .next (by simp [cells]; omega) rfl (.next (by simp [cells]; omega) rfl ?_)
    exact .next (by simp [cells]; omega) rfl (rewind_run l [] (by simp; omega))
  | @bit a t b hcan ih =>
    simp only [List.length_cons] at h
    cases b with
    | false =>
      refine .next (by simp [cells]; omega) rfl ?_
      simpa [List.reverse_cons, dec] using ih (true :: l) (by simp) (by simp; omega)
    | true =>
      refine .next (by simp [cells]; omega) rfl (.next (by simp [cells]; omega) rfl ?_)
      simpa [List.reverse_cons, dec] using rewind_run (false :: l) (a :: t) (by simp; omega)

def start : Command → Phase
  | .increment => .carry
  | .decrement => .borrow

/-- Both unit counter instructions, with the head returned to the low bit.
Decrement enters its borrow routine only after a successful nonzero test. -/
theorem increment_run (n : Nat) :
    Run ((n+1).log2+1) ⟨start .increment, [], digits n⟩ ⟨.done, [], digits (n+1)⟩ :=
  carry_run [] _ (by simpa [digits] using digits_length (n+1))

theorem decrement_run (n : Nat) :
    Run ((n+1).log2+2) ⟨start .decrement, [], digits (n+1)⟩ ⟨.done, [], digits n⟩ := by
  have undo : dec (digits (n+1)) = digits n := dec_inc (canonical_digits n)
  have h := borrow_run [] (digits (n+1)) (canonical_digits _) (inc_ne_nil _)
    (B := (n+1).log2+2) (by have := digits_length (n+1); simp; omega)
  simpa [undo,start] using h

/-- A physical tape has a head, a left end, and infinitely many blank cells
to the right initially. A transition observes one symbol and the left end. -/
structure WorkTape where
  left : List (Option Bool)
  right : Nat → Option Bool

inductive Move where
  | stay | left | right

def WorkTape.act (t : WorkTape) (write : Option Bool) : Move → WorkTape
  | .stay => ⟨t.left, fun i => match i with | 0 => write | i+1 => t.right (i+1)⟩
  | .right => ⟨write :: t.left, fun i => t.right (i+1)⟩
  | .left =>
    match t.left with
    | [] => ⟨[], fun i => match i with | 0 => write | i+1 => t.right (i+1)⟩
    | b :: l => ⟨l, fun i => match i with | 0 => b | 1 => write | i+2 => t.right (i+1)⟩

/-- This finite transition table is independent of the number on the tape. -/
def transition (phase : Phase) (atStart : Bool) (symbol : Option Bool) :
    Option (Phase × Option Bool × Move) :=
  match phase, symbol with
  | .carry, some true => some (.carry, some false, .right)
  | .carry, _ => some (.rewind, some true, .stay)
  | .borrow, some false => some (.borrow, some true, .right)
  | .borrow, some true => some (.inspect, some false, .right)
  | .borrow, none => none
  | .inspect, none => some (.erase, none, .left)
  | .inspect, _ => some (.rewind, symbol, .stay)
  | .erase, _ => some (.rewind, none, .stay)
  | .rewind, _ => if atStart then some (.done, symbol, .stay) else some (.rewind, symbol, .left)
  | .done, _ => none

def physicalStep (p : Phase) (t : WorkTape) : Option (Phase × WorkTape) := do
  let (p', w, m) ← transition p t.left.isEmpty (t.right 0)
  return (p', t.act w m)

def tape (l r : List Bool) : WorkTape := ⟨l.map some, fun i => r[i]?⟩

theorem physical_step (h : step s = some u) :
    physicalStep s.phase (tape s.left s.right) = some (u.phase, tape u.left u.right) := by
  fun_cases step s <;> simp_all only [step, Option.some.injEq, reduceCtorEq]
  all_goals try subst u
  all_goals simp [physicalStep, transition, tape, WorkTape.act]
  all_goals try (funext i; cases i <;> first | rfl | (rename_i j; cases j <;> rfl))

#print axioms increment_run
#print axioms decrement_run
end SharedDNF.UniformDNF.Controller.Tape
