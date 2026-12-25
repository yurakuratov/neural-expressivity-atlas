module

public import Research.LanguageFamilies.Stack
public import Research.LanguageFamilies.Finite

@[expose] public section

/-!
# Regular languages are strictly contained in real-time stack languages

A DFA is a stack machine that never touches its stack. A one-state machine
with a unary stack separates the families by comparing `a^i` with `b^k`.
-/
namespace NNExpressivity.Families
namespace StackLower

open Classical in
/-- Simulate a DFA in the controller, leaving the stack empty. -/
noncomputable def ofDFA {S : Type} (D : DFA Char S) : Machine Char S Unit where
  start := D.start
  drive s _ a := (D.step s a, .stay)
  read s _ := decide (s ∈ D.accept)

theorem ofDFA_run {S : Type} (D : DFA Char S) (w : List Char) (s : S) :
    w.foldl (ofDFA D).step (s, []) = (w.foldl D.step s, []) := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih => exact ih (D.step s a)

theorem ofDFA_accepts {S : Type} (D : DFA Char S) (w : List Char) :
    (ofDFA D).accepts w ↔ w ∈ D.accepts := by
  change (ofDFA D).read (w.foldl (ofDFA D).step (D.start, [])).1
    (w.foldl (ofDFA D).step (D.start, [])).2.head? = true ↔
      w.foldl D.step D.start ∈ D.accept
  rw [ofDFA_run]
  simp [ofDFA]

/-- Push on `a`, pop on every other letter, accept on the empty stack. -/
def counter : Machine Char Unit Unit where
  start := ()
  drive _ _ a := ((), if a = 'a' then .push () else .pop)
  read _ t := t.isNone

/-- The separating language, defined by the machine itself. -/
def counterLanguage : Language Char := {w | counter.accepts w}

theorem step_a (m : ℕ) : counter.step ((), List.replicate m ()) 'a' =
    ((), List.replicate (m + 1) ()) := by
  have h : (if 'a' = 'a' then Command.push () else Command.pop) =
      Command.push () := ite_eq_left rfl
  have h2 := congrArg (fun c => ((), perform c (List.replicate m ()))) h
  exact h2

theorem step_b (m : ℕ) : counter.step ((), List.replicate m ()) 'b' =
    ((), List.replicate (m - 1) ()) := by
  have h : (if 'b' = 'a' then Command.push () else Command.pop) =
      Command.pop := ite_eq_right (by decide)
  have h2 := congrArg (fun c => ((), perform c (List.replicate m ()))) h
  cases m <;> exact h2

theorem push_run (n m : ℕ) :
    (List.replicate n 'a').foldl counter.step ((), List.replicate m ()) =
      ((), List.replicate (m + n) ()) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change (List.replicate n 'a').foldl counter.step
      (counter.step ((), List.replicate m ()) 'a') = _
    rw [step_a, ih, show m + 1 + n = m + (n + 1) by omega]

theorem pop_run (n m : ℕ) :
    (List.replicate n 'b').foldl counter.step ((), List.replicate m ()) =
      ((), List.replicate (m - n) ()) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change (List.replicate n 'b').foldl counter.step
      (counter.step ((), List.replicate m ()) 'b') = _
    rw [step_b, ih, show m - 1 - n = m - (n + 1) by omega]

theorem mem_iff (w : List Char) : w ∈ counterLanguage ↔
    (w.foldl counter.step ((), List.replicate 0 ())).2.head?.isNone = true :=
  Iff.rfl

/-- The word `a^i b^k` is accepted exactly when `i ≤ k`. -/
theorem mem_word (i k : ℕ) :
    List.replicate i 'a' ++ List.replicate k 'b' ∈ counterLanguage ↔ i ≤ k := by
  rw [mem_iff, List.foldl_append, push_run, pop_run, Nat.zero_add]
  by_cases h : i ≤ k
  · rw [Nat.sub_eq_zero_of_le h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · obtain ⟨d, hd⟩ : ∃ d, i - k = d + 1 := ⟨i - k - 1, by omega⟩
    rw [hd]
    exact ⟨fun t => absurd (show false = true from t) Bool.false_ne_true,
      fun t => absurd t h⟩

/-- Two prefixes `a^i`, `a^j` share a DFA state, yet some `b^k` separates them. -/
theorem not_regular : ¬ counterLanguage.IsRegular := by
  rintro ⟨S, hS, D, hD⟩
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (List.replicate n 'a').foldl D.step D.start)
  have h : (List.replicate i 'a').foldl D.step D.start =
      (List.replicate j 'a').foldl D.step D.start := he
  have same (k : ℕ) :
      List.replicate i 'a' ++ List.replicate k 'b' ∈ counterLanguage ↔
        List.replicate j 'a' ++ List.replicate k 'b' ∈ counterLanguage := by
    rw [← hD]
    change (List.replicate i 'a' ++ List.replicate k 'b').foldl D.step D.start ∈
      D.accept ↔ (List.replicate j 'a' ++ List.replicate k 'b').foldl D.step
        D.start ∈ D.accept
    rw [List.foldl_append, List.foldl_append, h]
  have hi := (mem_word i i).symm.trans ((same i).trans (mem_word j i))
  have hj := (mem_word i j).symm.trans ((same j).trans (mem_word j j))
  omega

end StackLower

/-- Real-time stack machines recognize strictly more than finite automata. -/
theorem regular_lt_stack : Regular Char ⊂ Stack Char := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨S, hS, D, rfl⟩ : L.IsRegular := hL
    exact ⟨S, Unit, hS, inferInstance, StackLower.ofDFA D,
      StackLower.ofDFA_accepts D⟩
  · intro h
    have hs : StackLower.counterLanguage ∈ Stack Char :=
      ⟨Unit, Unit, inferInstance, inferInstance, StackLower.counter,
        fun _ => Iff.rfl⟩
    exact StackLower.not_regular (h hs)

end NNExpressivity.Families
