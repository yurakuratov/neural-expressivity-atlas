module

public import Research.LanguageFamilies.Grammar
public import Mathlib.Computability.ContextFreeGrammar

@[expose] public section

/-!
# Simultaneous elimination of nullable and single-variable productions

Along the path to a first productive production, each step can either
follow a unit production or discard a sibling whose yield is empty.
The discarded trees are retained in the path proof. Saturation adds no
variables and preserves exactly the nonempty words of every variable.
-/

namespace NNExpressivity.Families.NDG

variable {A X : Type}

/-- A path from `x` to a descendant with empty yield on both sides. -/
inductive Bypass (g : B A X) (x : X) : X → Prop
  | refl : Bypass g x x
  | unit {y z} : Bypass g x y → g.unit y z → Bypass g x z
  | dropLeft {y z t} : Bypass g x y → g.pair y z t → Tree g z [] → Bypass g x t
  | dropRight {y z t} : Bypass g x y → g.pair y z t → Tree g t [] → Bypass g x z

def saturated (g : B A X) : B A X where
  eps _ := False
  unit _ _ := False
  leaf x a := ∃ y, Bypass g x y ∧ g.leaf y a
  pair x z t := ∃ y, Bypass g x y ∧ g.pair y z t

variable {g : B A X} {x y : X} {w : List A}

theorem Bypass.wrap (p : Bypass g x y) (t : Tree g y w) : Tree g x w := by
  induction p with
  | refl => exact t
  | unit _ r ih => exact ih (.unit r t)
  | dropLeft _ r e ih => exact ih (.pair r e t)
  | dropRight _ r e ih => exact ih (by simpa only [List.append_nil] using Tree.pair r t e)

theorem saturated_sound (t : Pure (saturated g) x w) : Tree g x w ∧ w ≠ [] := by
  induction t with
  | leaf h =>
    obtain ⟨_, p, r⟩ := h
    exact ⟨p.wrap (.leaf r), by simp⟩
  | @pair _ _ _ u _ h _ _ ih₁ ih₂ =>
    obtain ⟨_, p, r⟩ := h
    refine ⟨p.wrap (.pair r ih₁.1 ih₂.1), ?_⟩
    cases u with
    | nil => exact (ih₁.2 rfl).elim
    | cons => simp

theorem saturated_complete (t : Tree g y w) :
    ∀ {x : X}, Bypass g x y → w ≠ [] → Pure (saturated g) x w := by
  induction t with
  | eps _ =>
    intro _ _ hn
    exact (hn rfl).elim
  | leaf r =>
    intro _ p _
    exact .leaf ⟨_, p, r⟩
  | unit r _ ih =>
    intro _ p hn
    exact ih (p.unit r) hn
  | @pair y z t u v r lrt rrt ih₁ ih₂ =>
    intro x p hn
    by_cases hu : u = []
    · subst u
      exact ih₂ (p.dropLeft r lrt) hn
    by_cases hv : v = []
    · subst v
      rw [List.append_nil]
      exact ih₁ (p.dropRight r rrt) hu
    exact .pair ⟨_, p, r⟩ (ih₁ .refl hu) (ih₂ .refl hv)

theorem clean (g : B A X) :
    ∃ h : B A X, ∀ (x : X) (w : List A), Pure h x w ↔ Tree g x w ∧ w ≠ [] :=
  ⟨saturated g, fun _ _ => ⟨saturated_sound, fun h => saturated_complete h.1 .refl h.2⟩⟩

end NNExpressivity.Families.NDG

/-!
# A nonempty left-corner path and its right siblings

The path goes from a left child to an ancestor. Its word consists of
the yields of the right siblings, ordered from the child upwards.
-/

namespace NNExpressivity.Families.NDG

variable {A X : Type} {g : B A X}

inductive Chain (g : B A X) : X → X → List A → Prop where
  | last {x y z u} : g.pair y x z → Pure g z u → Chain g x y u
  | more {x y z t u v} : g.pair t x z → Pure g z u → Chain g t y v →
      Chain g x y (u ++ v)

theorem Chain.plug {x y : X} {u w : List A} (h : Chain g x y u)
    (p : Pure g x w) : Pure g y (w ++ u) := by
  induction h generalizing w with
  | last step q => exact .pair step p q
  | more step q _ ih =>
    rw [← List.append_assoc]
    exact ih (.pair step p q)

theorem Chain.snoc {x y t z : X} {u v : List A} (h : Chain g x y u)
    (step : g.pair t y z) (p : Pure g z v) : Chain g x t (u ++ v) := by
  induction h with
  | last first q => exact .more first q (.last step p)
  | more first q _ ih =>
    rw [List.append_assoc]
    exact .more first q (ih step)

/-- Follow the left spine until the first terminal production. -/
theorem left_view {x : X} {w : List A} (p : Pure g x w) :
    ∃ b a tail, g.leaf b a ∧ w = a :: tail ∧ ((b = x ∧ tail = []) ∨ Chain g b x tail) := by
  induction p with
  | leaf rule => exact ⟨_, _, [], rule, rfl, .inl ⟨rfl, rfl⟩⟩
  | @pair x y z u v rule _ q ih _ =>
    obtain ⟨b, a, tail, leaf, rfl, view⟩ := ih
    refine ⟨b, a, tail ++ v, leaf, rfl, .inr ?_⟩
    rcases view with ⟨rfl, rfl⟩ | path
    · exact .last rule q
    · exact path.snoc rule q

end NNExpressivity.Families.NDG

/-!
# Terminal-first rules via the left corner of a binary tree

At a node, guess the leftmost leaf and consume its terminal. A single
continuation records that the tree at the leaf must grow to the given
node. Such a continuation guesses the first right sibling and consumes
its leftmost leaf, leaving at most two continuations. They finish the
sibling and then finish the climb above its parent, in that order.

The proof uses the actual finite grammar and explicit rule relations.
No global reachability query or grammar oracle is needed in a transition.
-/

namespace NNExpressivity.Families.NDG

variable {A X : Type}

namespace LeftCorner

abbrev Var (X : Type) := X ⊕ X × X

def root (x : X) : Var X := .inl x

def climb (x y : X) : Var X := .inr (x,y)

/-- In the three one-child cases the pending work is, respectively,
the climb from a leaf, the completion of a sibling, or a further climb. -/
def compile (g : B A X) : G A (Var X) where
  zero q a :=
    (∃ x, q = root x ∧ g.leaf x a) ∨
    (∃ x y z, q = climb x y ∧ g.pair y x z ∧ g.leaf z a)
  one q a r :=
    (∃ x b, q = root x ∧ r = climb b x ∧ g.leaf b a) ∨
    (∃ x y z b, q = climb x y ∧ r = climb b z ∧ g.pair y x z ∧ g.leaf b a) ∨
    (∃ x y z t, q = climb x y ∧ r = climb t y ∧ g.pair t x z ∧ g.leaf z a)
  two q a r s :=
    ∃ x y z t b, q = climb x y ∧ r = climb b z ∧ s = climb t y ∧
      g.pair t x z ∧ g.leaf b a

/-- Every generated variable has a meaning, including the continuations. -/
def meaning (g : B A X) : Var X → List A → Prop
  | .inl x => Pure g x
  | .inr (x,y) => Chain g x y

variable {g : B A X} {q : Var X} {w : List A}

theorem sound (h : Gen (compile g) q w) : meaning g q w := by
  induction h with
  | zero rule =>
      rcases rule with ⟨x, rfl, hx⟩ | ⟨x, y, z, rfl, hp, hz⟩
      · exact Pure.leaf hx
      · exact Chain.last hp (Pure.leaf hz)
  | @one _ _ _ u rule _ ih =>
      rcases rule with ⟨x, b, rfl, rfl, hb⟩ |
        ⟨x, y, z, b, rfl, rfl, hp, hb⟩ | ⟨x, y, z, t, rfl, rfl, hp, hz⟩
      · change Chain g b x u at ih
        exact ih.plug (Pure.leaf hb)
      · change Chain g b z u at ih
        exact Chain.last hp (ih.plug (Pure.leaf hb))
      · change Chain g t y u at ih
        exact Chain.more hp (Pure.leaf hz) ih
  | @two _ _ _ _ u v rule _ _ ih₁ ih₂ =>
      rcases rule with ⟨x, y, z, t, b, rfl, rfl, rfl, hp, hb⟩
      change Chain g b z u at ih₁
      change Chain g t y v at ih₂
      exact Chain.more hp (ih₁.plug (Pure.leaf hb)) ih₂

/-- Inlining the first terminal of the sibling makes every recursive
call strictly shorter, even on a climb consisting of just one edge. -/
theorem generate_climb {x y : X} (h : Chain g x y w) :
    Gen (compile g) (climb x y) w := by
  suffices ∀ n : ℕ, ∀ {i j : X} {v : List A}, v.length < n → Chain g i j v →
      Gen (compile g) (climb i j) v from this _ (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro i j v lt _; omega
  | succ n ih =>
      intro i j v lt chain
      cases chain with
      | last hp hz =>
          obtain ⟨b, a, tail, hb, rfl, rest⟩ := left_view hz
          rw [List.length_cons] at lt
          rcases rest with ⟨rfl, rfl⟩ | next
          · exact Gen.zero (.inr ⟨_, _, _, rfl, hp, hb⟩)
          · have sub := ih (v := tail) (by omega) next
            exact Gen.one (.inr (.inl ⟨_, _, _, _, rfl, rfl, hp, hb⟩)) sub
      | more hp hz above =>
          obtain ⟨b, a, tail, hb, rfl, rest⟩ := left_view hz
          rw [List.length_append, List.length_cons] at lt
          have upper := ih (i := _) (j := _) (v := _) (by omega) above
          rcases rest with ⟨rfl, rfl⟩ | next
          · exact Gen.one (.inr (.inr ⟨_, _, _, _, rfl, rfl, hp, hb⟩)) upper
          · have sub := ih (v := tail) (by omega) next
            exact Gen.two ⟨_, _, _, _, _, rfl, rfl, rfl, hp, hb⟩ sub upper

theorem generate_root {x : X} (h : Pure g x w) : Gen (compile g) (root x) w := by
  obtain ⟨b, a, tail, hb, rfl, rest⟩ := left_view h
  rcases rest with ⟨rfl, rfl⟩ | next
  · exact Gen.zero (.inl ⟨_, rfl, hb⟩)
  · exact Gen.one (.inl ⟨_, _, rfl, rfl, hb⟩) (generate_climb next)

theorem correct (g : B A X) (q : Var X) (w : List A) :
    meaning g q w ↔ Gen (compile g) q w := by
  refine ⟨?_, sound⟩
  rcases q with x | ⟨x,y⟩
  · exact generate_root
  · exact generate_climb

end LeftCorner

/-- All positive binary yields are generated by terminal-first rules
with at most two variables after the terminal. -/
theorem corner [Fintype X] (g : B A X) (s : X) :
    ∃ (Y : Type) (_ : Fintype Y) (f : G A Y) (t : Y),
      ∀ w, Pure g s w ↔ Gen f t w := by
  exact ⟨LeftCorner.Var X, inferInstance, LeftCorner.compile g, LeftCorner.root s,
    LeftCorner.correct g (LeftCorner.root s)⟩

end NNExpressivity.Families.NDG

/-!
# Terminal-first grammar forests

The list of pending nonterminals is ordered with the next one to expand at
the front. Reading one letter removes that nonterminal and prepends the
zero, one or two children of the chosen production.
-/

namespace NNExpressivity.Families.NDG

variable {A X : Type}

inductive Pending (g : G A X) : List X → List A → Prop
  | nil : Pending g [] []
  | cons {x xs u v} : Gen g x u → Pending g xs v → Pending g (x :: xs) (u ++ v)

theorem pending_split {g : G A X} {x : X} {s : List X} {w : List A}
    (h : Pending g (x :: s) w) :
    ∃ u v, w = u ++ v ∧ Gen g x u ∧ Pending g s v := by
  cases h with
  | cons hx hs => exact ⟨_, _, rfl, hx, hs⟩

theorem pending_nil (g : G A X) (s : List X) : Pending g s [] ↔ s = [] := by
  constructor
  · intro h
    cases s with
    | nil => rfl
    | cons x s =>
      obtain ⟨u, v, he, hx, _⟩ := pending_split h
      cases hx <;> cases he
  · rintro rfl
    exact .nil

theorem pending_empty (g : G A X) (w : List A) : Pending g [] w ↔ w = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

theorem pending_single (g : G A X) (x : X) (w : List A) : Pending g [x] w ↔ Gen g x w := by
  constructor
  · intro h
    obtain ⟨u, v, rfl, hx, hs⟩ := pending_split h
    rw [(pending_empty g v).mp hs, List.append_nil]
    exact hx
  · intro h
    simpa only [List.append_nil] using Pending.cons h Pending.nil

theorem pending_cons (g : G A X) (x : X) (s : List X) (a : A) (w : List A) :
    Pending g (x :: s) (a :: w) ↔
      (g.zero x a ∧ Pending g s w) ∨
      (∃ y, g.one x a y ∧ Pending g (y :: s) w) ∨
      (∃ y z, g.two x a y z ∧ Pending g (y :: z :: s) w) := by
  constructor
  · intro h
    obtain ⟨u, v, he, hx, hs⟩ := pending_split h
    cases hx with
    | zero rule =>
      cases he
      exact .inl ⟨rule, hs⟩
    | one rule hy =>
      cases he
      exact .inr (.inl ⟨_, rule, .cons hy hs⟩)
    | @two _ _ y z l r rule hy hz =>
      cases he
      refine .inr (.inr ⟨y, z, rule, ?_⟩)
      change Pending g (y :: z :: s) ((l ++ r) ++ v)
      rw [List.append_assoc]
      exact .cons hy (.cons hz hs)
  · rintro (⟨rule, hs⟩ | ⟨y, rule, h⟩ | ⟨y, z, rule, h⟩)
    · exact Pending.cons (.zero rule) hs
    · obtain ⟨u, v, rfl, hy, hs⟩ := pending_split h
      exact Pending.cons (.one rule hy) hs
    · obtain ⟨u, v, rfl, hy, hzs⟩ := pending_split h
      obtain ⟨v₁, v₂, rfl, hz, hs⟩ := pending_split hzs
      rw [← List.append_assoc]
      exact Pending.cons (.two rule hy hz) hs

end NNExpressivity.Families.NDG

/-!
# Compiling binary terminal-first grammars to one-operation ND stacks

The next pending variable lives in the finite control. Variables waiting
behind it occupy the physical stack in left-to-right order. Reading a
terminal replaces the first variable by zero, one or two new variables,
hence needs exactly one pop, stay or push. Empty acceptance uses a separate
initial state with no outgoing transitions.
-/

namespace NNExpressivity.Families.NDG


variable {A X : Type}

def machine (g : G A X) (x : X) (ε : Prop) : ND A (Option X) X where
  initial := {q | q = some x ∨ q = none ∧ ε}
  transition q t a q' c :=
    ∃ b, q = some b ∧
      ((g.zero b a ∧ q' = t ∧ c = .pop) ∨
       (∃ y, g.one b a y ∧ q' = some y ∧ c = .stay) ∨
       (∃ y z, g.two b a y z ∧ q' = some y ∧ c = .push z))

def finalTest (q t : Option X) : Bool := q.isNone && t.isNone

private theorem split_inj {p s : List X} (h : p.head? = s.head?)
    (t : p.tail = s.tail) : p = s := by
  cases p <;> cases s <;> simp_all

/-- For arbitrary initial sets, even those containing malformed pairs,
only properly encoded pending lists can lead to successful paths. -/
theorem pending_run (g : G A X) (x : X) (ε : Prop)
    (w : List A) (u : Set (Option X × List X)) :
    (none, []) ∈ w.foldl (machine g x ε).advance u ↔
      ∃ s : List X, (s.head?, s.tail) ∈ u ∧ Pending g s w := by
  induction w generalizing u with
  | nil => simp [pending_nil]
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨p, ⟨q, s, c, hu, ⟨b, hq, ht⟩, hs⟩, hp⟩
      change q = some b at hq
      subst q
      change p.tail = perform c s at hs
      refine ⟨b :: s, hu, (pending_cons g b s a w).mpr ?_⟩
      rcases ht with ⟨hz, h, rfl⟩ | ⟨y, hy, h, rfl⟩ | ⟨y, z, hyz, h, rfl⟩
      · have he : p = s := split_inj h hs
        exact .inl ⟨hz, he ▸ hp⟩
      · have he : p = y :: s := split_inj h hs
        exact .inr (.inl ⟨y, hy, he ▸ hp⟩)
      · have he : p = y :: z :: s := split_inj h hs
        exact .inr (.inr ⟨y, z, hyz, he ▸ hp⟩)
    · rintro ⟨_ | ⟨b, s⟩, hu, hp⟩
      · cases (pending_empty g _).mp hp
      rcases (pending_cons g b s a w).mp hp with ⟨hz, hs⟩ | ⟨y, hy, hs⟩ | ⟨y, z, hyz, hs⟩
      · exact ⟨s, ⟨some b, s, .pop, hu, ⟨b, rfl, .inl ⟨hz, rfl, rfl⟩⟩, rfl⟩, hs⟩
      · exact ⟨y :: s, ⟨some b, s, .stay, hu,
          ⟨b, rfl, .inr (.inl ⟨y, hy, rfl, rfl⟩)⟩, rfl⟩, hs⟩
      · exact ⟨y :: z :: s, ⟨some b, s, .push z, hu,
          ⟨b, rfl, .inr (.inr ⟨y, z, hyz, rfl, rfl⟩)⟩, rfl⟩, hs⟩

theorem machine_correct (g : G A X) (x : X) (ε : Prop) (w : List A) :
    (machine g x ε).existsPath finalTest w ↔ Gen g x w ∨ (ε ∧ w = []) := by
  have test : (machine g x ε).existsPath finalTest w ↔
      (none, []) ∈ (machine g x ε).reachable w := by
    constructor
    · rintro ⟨q, t, ⟨s, hs, ht⟩, hf⟩
      change t = s.head? at ht
      subst t
      cases q <;> cases s <;> simp [finalTest] at hf
      exact hs
    · intro h
      exact ⟨none, none, ⟨[], h, rfl⟩, rfl⟩
  rw [test, ND.reachable, pending_run]
  constructor
  · rintro ⟨s, ⟨hi, ht⟩, hp⟩
    change (s.head? = some x ∨ s.head? = none ∧ ε) at hi
    change s.tail = [] at ht
    rcases hi with h | ⟨h, he⟩
    · have eq : s = [x] := split_inj h ht
      exact .inl ((pending_single g x w).mp (eq ▸ hp))
    · have eq : s = [] := split_inj h ht
      exact .inr ⟨he, (pending_empty g w).mp (eq ▸ hp)⟩
  · rintro (h | ⟨he, rfl⟩)
    · exact ⟨[x], ⟨.inl rfl, rfl⟩, (pending_single g x w).mpr h⟩
    · exact ⟨[], ⟨.inr ⟨rfl, he⟩, rfl⟩, (pending_empty g []).mpr rfl⟩

end NNExpressivity.Families.NDG

/-!
# Size and height of the compiled parse forest

If a binary source grammar has n variables, the terminal-first conversion
uses n+n² stack symbols. The control stores one of them or an empty marker.
The stack height bound below concerns one path. The whole nondeterministic
forest need not fit in linear space as a list of configurations.
-/

namespace NNExpressivity.Families.NDG


variable {A X : Type}

def compileBinary (g : B A X) (s : X) :
    ND A (Option (LeftCorner.Var X)) (LeftCorner.Var X) :=
  machine (LeftCorner.compile (saturated g)) (LeftCorner.root s) (Tree g s [])

theorem compileBinary_correct (g : B A X) (s : X) (w : List A) :
    (compileBinary g s).existsPath finalTest w ↔ Tree g s w := by
  have hc : Pure (saturated g) s w ↔
      Gen (LeftCorner.compile (saturated g)) (LeftCorner.root s) w :=
    LeftCorner.correct (saturated g) (LeftCorner.root s) w
  have hs : Pure (saturated g) s w ↔ Tree g s w ∧ w ≠ [] :=
    ⟨saturated_sound, fun h => saturated_complete h.1 .refl h.2⟩
  rw [compileBinary, machine_correct, ← hc, hs]
  cases w <;> simp

theorem compileBinary_size (X : Type) [Fintype X] :
    Fintype.card (LeftCorner.Var X) = Fintype.card X + Fintype.card X ^ 2 ∧
    Fintype.card (Option (LeftCorner.Var X)) = Fintype.card X + Fintype.card X ^ 2 + 1 := by
  simp [LeftCorner.Var, Fintype.card_sum, Fintype.card_prod, pow_two]

theorem path_height {Q Γ : Type} (M : ND A Q Γ)
    (w : List A) (q : Q) (s : List Γ) (h : (q,s) ∈ M.reachable w) :
    s.length ≤ w.length := by
  induction w using List.reverseRecOn generalizing q s with
  | nil =>
    have e : s = [] := h.2
    simp [e]
  | append_singleton w a ih =>
    simp only [ND.reachable, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    obtain ⟨p,t,c,hp,_,he⟩ := h
    change s = perform c t at he
    have ht := ih p t hp
    subst s
    cases c <;> simp [perform] <;> omega

/-- All surviving variables of a successful path require a terminal each. -/
theorem pending_bound {g : G A X} {s : List X} {w : List A}
    (h : Pending g s w) : s.length ≤ w.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hx _ ih =>
    rw [List.length_cons, List.length_append]
    cases hx <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- A cut of an accepted word admits a witnessing configuration with a
bounded stack on both sides. The first pending symbol is in finite control. -/
theorem cut {g : G A X} {x : X} {e : Prop} {u v : List A}
    (h : (machine g x e).existsPath finalTest (u ++ v)) :
    ∃ s : List X, (s.head?,s.tail) ∈ (machine g x e).reachable u ∧ Pending g s v ∧
      s.tail.length ≤ u.length ∧ s.length ≤ v.length := by
  obtain ⟨q,t,⟨l,hq,ht⟩,hf⟩ := h
  change t = l.head? at ht
  subst t
  cases q <;> cases l <;> simp [finalTest] at hf
  rw [ND.reachable, List.foldl_append, pending_run] at hq
  obtain ⟨s, hs, hv⟩ := hq
  exact ⟨s, hs, hv, path_height (machine g x e) u s.head? s.tail hs, pending_bound hv⟩

end NNExpressivity.Families.NDG

/-!
# Every context-free language has a real-time nondeterministic stack machine

Starting with Mathlib's unrestricted order of grammar rewriting, first
factor all right-hand sides into binary productions over a finite set of
variables. Saturate by nullable siblings and unit productions. A left-corner
construction on the resulting positive trees gives terminal-first rules
with at most two pending variables. This particular bound is essential:
keeping the first variable in finite control leaves exactly one push, pop
or stay on the physical stack for every input letter.

The empty word is handled by a separate terminating initial branch. No
input length advice, post-processing steps, or inspection of other branches
is used. Neither the construction nor the semantics requires a choice of
training data or numerical approximation of transition weights.
-/

namespace NNExpressivity.Families.NDG

variable {A : Type} {L : Language A}

/-- Binary Greibach representation of precisely the nonempty part. -/
theorem greibach_of_cf (h : L.IsContextFree) :
    ∃ (Y : Type) (_ : Fintype Y) (f : G A Y) (t : Y),
      ∀ w, Gen f t w ↔ w ∈ L ∧ w ≠ [] := by
  obtain ⟨X, hX, g, s, hg⟩ := binary_of_cf h
  let _ := hX
  obtain ⟨g', hg'⟩ := clean g
  obtain ⟨Y, hY, f, t, hf⟩ := corner g' s
  refine ⟨Y, hY, f, t, fun w => ?_⟩
  rw [← hf w, hg' s w, ← hg w]

/-- Existential acceptance by a one-command-per-letter ND stack. -/
theorem path_of_cf (h : L.IsContextFree) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ)
      (M : ND A Q Γ) (F : Q → Option Γ → Bool),
      ∀ w, M.existsPath F w ↔ w ∈ L := by
  obtain ⟨Y, hY, f, t, hf⟩ := greibach_of_cf h
  let _ := hY
  refine ⟨Option Y, Y, inferInstance, hY, machine f t ([] ∈ L), finalTest, fun w => ?_⟩
  rw [machine_correct, hf w]
  cases w <;> simp

theorem cf_subset_path (A : Type) :
    {L : Language A | L.IsContextFree} ⊆ Path A := fun _ h => path_of_cf h

end NNExpressivity.Families.NDG
