module

public import Research.LanguageFamilies.Stack
public import Mathlib.Computability.ContextFreeGrammar

@[expose] public section

/-!
# Binary and terminal-first grammar semantics

The alphabet and nonterminals are type parameters. In applications both
are finite. Productions are relations so that saturating a finite grammar
does not require numbering its rules or choosing an enumeration.
-/

namespace NNExpressivity.Families.NDG

variable {A X : Type}

structure B (A X : Type) where
  eps : X → Prop
  leaf : X → A → Prop
  unit : X → X → Prop
  pair : X → X → X → Prop

inductive Tree (g : B A X) : X → List A → Prop
  | eps {x} : g.eps x → Tree g x []
  | leaf {x a} : g.leaf x a → Tree g x [a]
  | unit {x y w} : g.unit x y → Tree g y w → Tree g x w
  | pair {x y z u v} : g.pair x y z → Tree g y u → Tree g z v → Tree g x (u ++ v)

/-- Epsilon and unit rules are ignored. -/
inductive Pure (g : B A X) : X → List A → Prop
  | leaf {x a} : g.leaf x a → Pure g x [a]
  | pair {x y z u v} : g.pair x y z → Pure g y u → Pure g z v → Pure g x (u ++ v)

structure G (A X : Type) where
  zero : X → A → Prop
  one : X → A → X → Prop
  two : X → A → X → X → Prop

inductive Gen (g : G A X) : X → List A → Prop
  | zero {x a} : g.zero x a → Gen g x [a]
  | one {x a y w} : g.one x a y → Gen g y w → Gen g x (a :: w)
  | two {x a y z u v} : g.two x a y z → Gen g y u → Gen g z v → Gen g x (a :: (u ++ v))

end NNExpressivity.Families.NDG

/-!
# Induction on the terminal yields of a context-free grammar

An arbitrary derivation may rewrite at any position. Read it backwards,
maintaining a decomposition of the terminal word into one yield per symbol.
This allows empty chunks and rules with empty right-hand sides.
-/

namespace NNExpressivity.Families.NDG

open ContextFreeGrammar

inductive CFGForest {A N : Type} (P : Symbol A N → List A → Prop) :
    List (Symbol A N) → List A → Prop
  | nil : CFGForest P [] []
  | cons {x xs w ws} :
      P x w → CFGForest P xs ws → CFGForest P (x :: xs) (w ++ ws)

namespace CFGForest

variable {A N : Type} {P : Symbol A N → List A → Prop}
    {x : Symbol A N} {xs ys : List (Symbol A N)} {w v : List A}

theorem singleton (h : P x w) : CFGForest P [x] w := by
  simpa using CFGForest.cons h (CFGForest.nil (P := P))

theorem of_singleton (h : CFGForest P [x] w) : P x w := by
  cases h with
  | cons hp ht =>
    cases ht
    simpa using hp

theorem append (h : CFGForest P xs w) (j : CFGForest P ys v) :
    CFGForest P (xs ++ ys) (w ++ v) := by
  induction h with
  | nil => exact j
  | cons hp _ ih => rw [List.append_assoc]; exact .cons hp ih

theorem split (xs : List (Symbol A N)) (h : CFGForest P (xs ++ ys) w) :
    ∃ a b, w = a ++ b ∧ CFGForest P xs a ∧ CFGForest P ys b := by
  induction xs generalizing w with
  | nil => exact ⟨[], w, rfl, .nil, h⟩
  | cons x xs ih =>
    cases h with
    | @cons _ _ u _ hu htail =>
      obtain ⟨a, b, rfl, ha, hb⟩ := ih htail
      exact ⟨u ++ a, b, (List.append_assoc _ _ _).symm, .cons hu ha, hb⟩

theorem terminals (ht : ∀ a, P (.terminal a) [a]) (w : List A) :
    CFGForest P (w.map Symbol.terminal) w := by
  induction w with
  | nil => exact .nil
  | cons x _ ih => exact .cons (w := [x]) (ht x) ih

end CFGForest

theorem forest_of_derivation_list {A : Type} {g : ContextFreeGrammar A}
    (P : Symbol A g.NT → List A → Prop)
    (ht : ∀ a, P (.terminal a) [a])
    (hr : ∀ r ∈ g.rules, ∀ w, CFGForest P r.output w → P (.nonterminal r.input) w)
    {xs : List (Symbol A g.NT)} {w : List A}
    (h : g.Derives xs (w.map Symbol.terminal)) : CFGForest P xs w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact CFGForest.terminals ht w
  | head step _ ih =>
    obtain ⟨r, hrule, hrew⟩ := step
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    obtain ⟨ab, c, rfl, hab, hc⟩ := CFGForest.split (p ++ r.output) ih
    obtain ⟨a, b, rfl, ha, hb⟩ := CFGForest.split p hab
    exact (ha.append (CFGForest.singleton (hr r hrule b hb))).append hc

theorem forest_of_derivation {A : Type} {g : ContextFreeGrammar A}
    (P : Symbol A g.NT → List A → Prop)
    (ht : ∀ a, P (.terminal a) [a])
    (hr : ∀ r ∈ g.rules, ∀ w, CFGForest P r.output w → P (.nonterminal r.input) w)
    {s : Symbol A g.NT} {w : List A}
    (h : g.Derives [s] (w.map Symbol.terminal)) : P s w :=
  (forest_of_derivation_list P ht hr h).of_singleton

end NNExpressivity.Families.NDG

/-!
# A finite set of binary grammar variables

For each right hand side we need its suffixes and the singleton lists of
its symbols. There are at most twice its length plus one such lists.
This construction does not require the nonterminal type to be finite.
-/

namespace NNExpressivity.Families.NDG

private def spine {X : Type} : List X → List (List X)
  | [] => [[]]
  | x :: xs => (x :: xs) :: [x] :: spine xs

private theorem spine_spec {X : Type} (u : List X) :
    u ∈ spine u ∧ [] ∈ spine u ∧
      ∀ x xs, x :: xs ∈ spine u → [x] ∈ spine u ∧ xs ∈ spine u := by
  induction u with
  | nil => simp [spine]
  | cons a u ih =>
    rcases ih with ⟨hu, hn, hs⟩
    refine ⟨by simp [spine], by simp [spine, hn], ?_⟩
    intro x xs h
    simp only [spine, List.mem_cons] at h
    rcases h with he | he | h
    · cases he
      simp [spine, hu]
    · cases he
      simp [spine, hn]
    · have h' := hs x xs h
      simp [spine, h'.1, h'.2]

theorem pieces {A : Type} (g : ContextFreeGrammar A) :
    ∃ S : Finset (List (Symbol A g.NT)), [Symbol.nonterminal g.initial] ∈ S ∧
      (∀ r ∈ g.rules, r.output ∈ S) ∧ (∀ x xs, x :: xs ∈ S → [x] ∈ S ∧ xs ∈ S) := by
  classical
  let words : List (List (Symbol A g.NT)) :=
    [Symbol.nonterminal g.initial] :: g.rules.toList.map (fun r => r.output)
  let S := (words.flatMap spine).toFinset
  have mem (u : List (Symbol A g.NT)) : u ∈ S ↔ ∃ v ∈ words, u ∈ spine v := by
    simp only [S, List.mem_toFinset, List.mem_flatMap]
  have whole (u) (h : u ∈ words) : u ∈ S :=
    (mem u).mpr ⟨u, h, (spine_spec u).1⟩
  refine ⟨S, whole _ List.mem_cons_self, ?_, ?_⟩
  · intro r hr
    apply whole
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩)
  · intro x xs h
    obtain ⟨v, hv, hxs⟩ := (mem _).mp h
    obtain ⟨ha, hb⟩ := (spine_spec v).2.2 x xs hxs
    exact ⟨(mem _).mpr ⟨v, hv, ha⟩, (mem _).mpr ⟨v, hv, hb⟩⟩

end NNExpressivity.Families.NDG

/-!
# Binary productions for arbitrary Mathlib context-free grammars

Use only the initial singleton, right-hand sides, their suffixes and
singletons of symbols they contain. This avoids any finiteness assumption
on the ambient Mathlib nonterminal type. A variable denotes the yield of
its whole list of symbols. Unit productions implement grammar rewrites.
-/

namespace NNExpressivity.Families.NDG
variable {A : Type}

theorem binary_of_cf {L : Language A} (h : L.IsContextFree) :
    ∃ (X : Type) (_ : Fintype X) (g : B A X) (s : X), ∀ w, w ∈ L ↔ Tree g s w := by
  classical
  obtain ⟨g, rfl⟩ := h
  obtain ⟨S, hS, hr, hc⟩ := pieces g
  let X := ↥S
  let b : B A X :=
    { eps := fun x => x.val = []
      leaf := fun x a => x.val = [Symbol.terminal a]
      unit := fun x y => g.Produces x.val y.val
      pair := fun x y z => x.val = y.val ++ z.val }
  let P (x : Symbol A g.NT) (w : List A) :=
    ∀ hx : [x] ∈ S, Tree b ⟨[x],hx⟩ w
  have hh {xs w} (t : CFGForest P xs w) : ∀ ht : xs ∈ S, Tree b ⟨xs,ht⟩ w := by
    induction t with
    | nil => exact fun _ => .eps rfl
    | @cons x xs u v hx _ ih =>
      intro ht
      obtain ⟨hs,htail⟩ := hc x xs ht
      exact .pair (y := ⟨[x],hs⟩) (z := ⟨xs,htail⟩) rfl (hx hs) (ih htail)
  have f {x : X} {w} (t : Tree b x w) :
      g.Derives x.val (w.map Symbol.terminal) := by
    induction t with
    | @eps x r =>
      change x.val = [] at r
      rw [r]
      exact .refl _
    | @leaf x a r =>
      change x.val = [Symbol.terminal a] at r
      rw [r]
      exact .refl _
    | @unit x y _ r _ ih =>
      change g.Produces x.val y.val at r
      exact r.trans_derives ih
    | @pair x y z u v r _ _ i j =>
      change x.val = y.val ++ z.val at r
      rw [r, List.map_append]
      exact (i.append_right _).trans (j.append_left _)
  refine ⟨X, inferInstance, b, ⟨_,hS⟩, fun w => ?_⟩
  rw [g.mem_language_iff]
  refine ⟨fun d => ?_, fun t => f t⟩
  have tr : ∀ r ∈ g.rules, ∀ v, CFGForest P r.output v → P (.nonterminal r.input) v := by
    intro r hrr v t hx
    exact .unit (y := ⟨r.output,hr r hrr⟩)
      ⟨r,hrr,ContextFreeRule.Rewrites.input_output⟩ (hh t (hr r hrr))
  exact forest_of_derivation (g := g) P (fun a h => Tree.leaf rfl) tr d hS

end NNExpressivity.Families.NDG
