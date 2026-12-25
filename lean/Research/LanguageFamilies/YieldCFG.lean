module

public import Research.LanguageFamilies.Yields

@[expose] public section

/-!
# Terminal-first rules generate context-free languages

The right-hand sides have length at most three, so over finite types there are
finitely many productions. They form a Mathlib grammar with the same words.
-/

namespace NNExpressivity.Families.NDG

variable {A X : Type} {g : Rules A X}

/-- The productions of `g`, written as a left-hand side and a list of symbols. -/
inductive YieldRule (g : Rules A X) : X → List (Symbol A X) → Prop
  | empty {x} : g.empty x → YieldRule g x []
  | leaf {x a} : g.leaf x a → YieldRule g x [Symbol.terminal a]
  | unit {x y} : g.unit x y → YieldRule g x [Symbol.nonterminal y]
  | one {x a y} : g.one x a y →
      YieldRule g x [Symbol.terminal a, Symbol.nonterminal y]
  | two {x a y z} : g.two x a y z →
      YieldRule g x [Symbol.terminal a, Symbol.nonterminal y, Symbol.nonterminal z]

theorem YieldRule.length_le {x : X} {u : List (Symbol A X)} (h : YieldRule g x u) :
    u.length ≤ 3 := by
  cases h <;> simp

/-- Some finite list contains every word of length at most `n`. -/
theorem bounded_words (S : Type) [Fintype S] (n : Nat) :
    ∃ L : List (List S), ∀ l : List S, l.length ≤ n → l ∈ L := by
  induction n with
  | zero =>
    refine ⟨[[]], fun l h => ?_⟩
    cases l with
    | nil => exact List.mem_cons_self
    | cons a t => exact absurd h (Nat.not_succ_le_zero t.length)
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨[] :: (Finset.univ : Finset S).toList.flatMap
      (fun a => L.map (fun t => a :: t)), fun l h => ?_⟩
    cases l with
    | nil => exact List.mem_cons_self
    | cons a t =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a),
          List.mem_map.mpr ⟨t, hL t (Nat.le_of_succ_le_succ h), rfl⟩⟩)

/-- The productions form a finite set: filter all rules with short outputs. -/
theorem yield_rules [Fintype A] [Fintype X] (g : Rules A X) :
    ∃ R : Finset (ContextFreeRule A X), ∀ r, r ∈ R ↔ YieldRule g r.input r.output := by
  classical
  obtain ⟨L, hL⟩ := bounded_words (Symbol A X) 3
  refine ⟨Finset.filter (fun r => YieldRule g r.input r.output)
    ((Finset.univ : Finset X).toList.flatMap
      (fun x => L.map (fun u => (⟨x, u⟩ : ContextFreeRule A X)))).toFinset, fun r => ?_⟩
  rw [Finset.mem_filter, List.mem_toFinset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact List.mem_flatMap.mpr
    ⟨r.input, Finset.mem_toList.mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨r.output, hL _ h.length_le, rfl⟩⟩

/-- The Mathlib grammar with rules `R` and initial symbol `s`. -/
abbrev ruleGrammar (R : Finset (ContextFreeRule A X)) (s : X) : ContextFreeGrammar A :=
  ⟨X, s, R⟩

/-- The words assigned to a single symbol. -/
def SymbolYield (g : Rules A X) : Symbol A X → List A → Prop
  | .terminal a, w => w = [a]
  | .nonterminal x, w => Yield g x w

/-- A production followed by yields of its symbols is a yield. -/
theorem yield_of_rule {x : X} {u : List (Symbol A X)} {w : List A}
    (r : YieldRule g x u) (h : CFGForest (SymbolYield g) u w) : Yield g x w := by
  cases r with
  | empty e =>
    cases h
    exact Yield.empty e
  | @leaf a e =>
    have ha := h.of_singleton
    obtain rfl : w = [a] := ha
    exact Yield.leaf e
  | unit e =>
    have hy := h.of_singleton
    exact Yield.unit e hy
  | @one a y e =>
    cases h with
    | @cons _ _ p v ha ht =>
      have hy := ht.of_singleton
      obtain rfl : p = [a] := ha
      change Yield g x (a :: v)
      exact Yield.one e hy
  | @two a y z e =>
    cases h with
    | @cons _ _ p q ha ht =>
      cases ht with
      | @cons _ _ v t hy hs =>
        have hz := hs.of_singleton
        obtain rfl : p = [a] := ha
        change Yield g x (a :: (v ++ t))
        exact Yield.two e hy hz

/-- Every yield is a derivation, by applying its root production first. -/
theorem derives_of_yield {R : Finset (ContextFreeRule A X)}
    (hR : ∀ r, r ∈ R ↔ YieldRule g r.input r.output) (s : X) {x : X} {w : List A}
    (h : Yield g x w) :
    (ruleGrammar R s).Derives [Symbol.nonterminal x] (w.map Symbol.terminal) := by
  have step {x : X} {u : List (Symbol A X)} (r : YieldRule g x u) :
      (ruleGrammar R s).Derives [Symbol.nonterminal x] u :=
    ContextFreeGrammar.Produces.single
      ⟨⟨x, u⟩, (hR ⟨x, u⟩).mpr r, ContextFreeRule.Rewrites.input_output⟩
  induction h with
  | empty e => exact step (YieldRule.empty e)
  | leaf e => exact step (YieldRule.leaf e)
  | unit e _ ih => exact (step (YieldRule.unit e)).trans ih
  | @one x a y w e _ ih =>
    exact (step (YieldRule.one e)).trans (ih.append_left [Symbol.terminal a])
  | @two x a y z u v e _ _ ihu ihv =>
    -- Expand the two variables from left to right, then restore the first letter.
    have h := (ihu.append_right [Symbol.nonterminal z]).trans
      (ihv.append_left (u.map Symbol.terminal))
    have k := (step (YieldRule.two e)).trans (h.append_left [Symbol.terminal a])
    rw [List.map_cons, List.map_append]
    exact k

/-- Terminal-first rules over finite types generate a context-free language.
The predicate is applied by its full name because the set-builder term has
inferred type `Set (List A)`, on which dot notation would not find it. -/
theorem yield_context_free {A X : Type} [Fintype A] [Fintype X] (g : Rules A X) (s : X) :
    Language.IsContextFree ({w | Yield g s w} : Language A) := by
  obtain ⟨R, hR⟩ := yield_rules g
  refine ⟨ruleGrammar R s, ?_⟩
  ext w
  change (ruleGrammar R s).Derives [Symbol.nonterminal s] (w.map Symbol.terminal) ↔
    Yield g s w
  refine ⟨fun h => ?_, fun h => derives_of_yield hR s h⟩
  have k := forest_of_derivation (g := ruleGrammar R s) (SymbolYield g) (fun _ => rfl)
    (fun r hr v hv => yield_of_rule ((hR r).mp hr) hv) h
  exact k

end NNExpressivity.Families.NDG
