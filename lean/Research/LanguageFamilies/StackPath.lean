module

public import Research.LanguageFamilies.Stack
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Nondeterministic real-time stacks are strictly stronger than deterministic ones

After a^i b^m a suffix x c^n $ asks for i = n and a suffix y c^n $ asks for m = n.
Two initial states, each followed by a deterministic run, decide which block is counted.
A deterministic stack must store every m, so its height is unbounded on each b-ray.
Two rays agree on control and top at suitable suffix minima. Afterwards they build the
same arbitrarily deep prefix, and a fixed short query for i cannot separate them.
-/

namespace NNExpressivity.Families
namespace StackPath

variable {A H Γ : Type}

/-- Acceptance of a word from an arbitrary configuration. -/
def sees (M : Machine A H Γ) (s : H × List Γ) (w : List A) : Prop :=
  M.read (w.foldl M.step s).1 (w.foldl M.step s).2.head? = true

private theorem sees_cons (M : Machine A H Γ) (s : H × List Γ) (a : A) (w : List A) :
    sees M s (a :: w) ↔ sees M (M.step s a) w := Iff.rfl

private theorem sees_append (M : Machine A H Γ) (s : H × List Γ) (u v : List A) :
    sees M s (u ++ v) ↔ sees M (u.foldl M.step s) v := by
  rw [sees, sees, List.foldl_append]

/-- Singleton transitions of a machine, with a free choice of the initial state. -/
def det (M : Machine A H Γ) (I : Set H) : ND A H Γ where
  initial := I
  transition q t a p c := M.drive q t a = (p, c)

private theorem det_fold (M : Machine A H Γ) (I : Set H) (w : List A)
    (u : Set (H × List Γ)) (p : H × List Γ) :
    p ∈ w.foldl (det M I).advance u ↔ ∃ z ∈ u, w.foldl M.step z = p := by
  induction w generalizing u with
  | nil =>
    constructor
    · intro h
      exact ⟨p, h, rfl⟩
    · rintro ⟨z, h, rfl⟩
      exact h
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨z, ⟨q, s, c, hu, hc, hs⟩, rfl⟩
      have hd : M.drive q s.head? a = (z.1, c) := hc
      have h₁ := congrArg Prod.fst hd
      have h₂ := congrArg (fun r : H × Command Γ => perform r.2 s) hd
      have h : M.step (q, s) a = z := Prod.ext h₁ (h₂.trans hs.symm)
      refine ⟨(q, s), hu, ?_⟩
      rw [List.foldl_cons, h]
    · rintro ⟨z, hu, rfl⟩
      exact ⟨M.step z a, ⟨z.1, z.2, (M.drive z.1 z.2.head? a).2, hu, rfl, rfl⟩, rfl⟩

private theorem det_reachable (M : Machine A H Γ) (I : Set H) (w : List A)
    (p : H × List Γ) :
    p ∈ (det M I).reachable w ↔ ∃ q ∈ I, w.foldl M.step (q, []) = p := by
  have h := det_fold M I w {z | z.1 ∈ I ∧ z.2 = []} p
  constructor
  · intro hp
    obtain ⟨⟨q, s⟩, ⟨hq, hs⟩, he⟩ := h.mp hp
    have hs' : s = [] := hs
    subst hs'
    exact ⟨q, hq, he⟩
  · rintro ⟨q, hq, he⟩
    exact h.mpr ⟨(q, []), ⟨hq, rfl⟩, he⟩

private theorem det_accepts (M : Machine A H Γ) (I : Set H) (w : List A) :
    (det M I).existsPath M.read w ↔ ∃ q ∈ I, sees M (q, []) w := by
  constructor
  · rintro ⟨q, t, ⟨s, hs, ht⟩, hF⟩
    obtain ⟨i, hi, he⟩ := (det_reachable M I w _).mp hs
    have he' : w.foldl M.step (i, []) = (q, s) := he
    have ht' : t = s.head? := ht
    subst ht'
    refine ⟨i, hi, ?_⟩
    rw [sees, he']
    exact hF
  · rintro ⟨q, hq, h⟩
    have hm : w.foldl M.step (q, []) ∈ (det M I).reachable w :=
      (det_reachable M I w _).mpr ⟨q, hq, rfl⟩
    exact ⟨(w.foldl M.step (q, [])).1, (w.foldl M.step (q, [])).2.head?,
      ⟨(w.foldl M.step (q, [])).2, hm, rfl⟩, h⟩

/-- Every deterministic machine is a nondeterministic one with singleton transitions. -/
theorem stack_subset_path (A : Type) : Stack A ⊆ Path A := by
  rintro L ⟨H, Γ, hH, hΓ, M, ok⟩
  refine ⟨H, Γ, hH, hΓ, det M {M.start}, M.read, fun w => ?_⟩
  rw [det_accepts, ← ok w]
  constructor
  · rintro ⟨q, hq, h⟩
    have hq' : q = M.start := Set.mem_singleton_iff.mp hq
    subst hq'
    exact h
  · intro h
    exact ⟨M.start, Set.mem_singleton _, h⟩

/-! ## The two-branch recognizer -/

inductive Phase
  | left | right | check | good | bad
  deriving DecidableEq, Fintype

/-- The left branch counts a's, the right branch counts b's; `check` compares with c's. -/
def branch : Phase → Option Unit → Char → Phase × Command Unit
  | .left, _, x =>
    if x = 'a' then (.left, .push ())
    else if x = 'b' then (.left, .stay)
    else if x = 'x' then (.check, .stay) else (.bad, .stay)
  | .right, _, x =>
    if x = 'b' then (.right, .push ())
    else if x = 'a' then (.right, .stay)
    else if x = 'y' then (.check, .stay) else (.bad, .stay)
  | .check, some _, x => if x = 'c' then (.check, .pop) else (.bad, .stay)
  | .check, none, x => if x = '$' then (.good, .stay) else (.bad, .stay)
  | .good, _, _ => (.bad, .stay)
  | .bad, _, _ => (.bad, .stay)

/-- The common deterministic part of both branches. -/
def recognizer : Machine Char Phase Unit where
  start := .left
  drive := branch
  read q _ := match q with
    | .good => true
    | _ => false

/-- The only nondeterministic choice is the initial state. -/
def branches : ND Char Phase Unit :=
  det recognizer {p | p = Phase.left ∨ p = Phase.right}

def language : Language Char := {w | branches.existsPath recognizer.read w}

theorem language_path : language ∈ Path Char :=
  ⟨Phase, Unit, inferInstance, inferInstance, branches, recognizer.read, fun _ => Iff.rfl⟩

private theorem mem_language (w : List Char) :
    w ∈ language ↔
      sees recognizer (Phase.left, []) w ∨ sees recognizer (Phase.right, []) w := by
  have h := det_accepts recognizer {p | p = Phase.left ∨ p = Phase.right} w
  constructor
  · intro hw
    obtain ⟨q, hq, hs⟩ := h.mp hw
    have hq' : q = Phase.left ∨ q = Phase.right := hq
    rcases hq' with rfl | rfl
    · exact Or.inl hs
    · exact Or.inr hs
  · rintro (hs | hs)
    · exact h.mpr ⟨Phase.left, Or.inl rfl, hs⟩
    · exact h.mpr ⟨Phase.right, Or.inr rfl, hs⟩

def ab (i j : ℕ) : List Char := List.replicate i 'a' ++ List.replicate j 'b'
def countTail (n : ℕ) : List Char := List.replicate n 'c' ++ ['$']
def test (x : Char) (n : ℕ) : List Char := x :: countTail n

private theorem countTail_succ (n : ℕ) : countTail (n + 1) = 'c' :: countTail n := rfl

private theorem push_fold (q : Phase) (x : Char)
    (h : ∀ s, recognizer.step (q, s) x = (q, () :: s)) (n : ℕ) (s : List Unit) :
    (List.replicate n x).foldl recognizer.step (q, s) = (q, List.replicate n () ++ s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hr : List.replicate n () ++ () :: s = List.replicate (n + 1) () ++ s := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [List.replicate_succ, List.foldl_cons, h, ih, hr]

private theorem ignore_fold (q : Phase) (x : Char)
    (h : ∀ s, recognizer.step (q, s) x = (q, s)) (n : ℕ) (s : List Unit) :
    (List.replicate n x).foldl recognizer.step (q, s) = (q, s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, h, ih]

private theorem left_loaded (i j : ℕ) :
    (ab i j).foldl recognizer.step (Phase.left, []) = (Phase.left, List.replicate i ()) := by
  rw [ab, List.foldl_append, push_fold Phase.left 'a' (fun _ => rfl),
    ignore_fold Phase.left 'b' (fun _ => rfl), List.append_nil]

private theorem right_loaded (i j : ℕ) :
    (ab i j).foldl recognizer.step (Phase.right, []) = (Phase.right, List.replicate j ()) := by
  rw [ab, List.foldl_append, ignore_fold Phase.right 'a' (fun _ => rfl),
    push_fold Phase.right 'b' (fun _ => rfl), List.append_nil]

private theorem no_bool (h : false = true) : False := by
  cases h

private theorem bad_fold (w : List Char) (s : List Unit) :
    (w.foldl recognizer.step (Phase.bad, s)).1 = Phase.bad := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons]
    exact ih s

private theorem not_sees_bad (s : List Unit) (w : List Char) :
    ¬ sees recognizer (Phase.bad, s) w := by
  intro h
  rw [sees, bad_fold] at h
  exact no_bool h

private theorem check_iff (m n : ℕ) :
    sees recognizer (Phase.check, List.replicate m ()) (countTail n) ↔ m = n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact iff_of_true (show true = true from rfl) rfl
    | succ m => exact iff_of_false (fun h => no_bool h) (Nat.succ_ne_zero m)
  | succ n ih =>
    rw [countTail_succ, sees_cons]
    cases m with
    | zero => exact iff_of_false (not_sees_bad [] (countTail n)) (by omega)
    | succ m => exact (ih m).trans (by omega)

private theorem left_x (s : List Unit) (w : List Char) :
    sees recognizer (Phase.left, s) ('x' :: w) ↔ sees recognizer (Phase.check, s) w :=
  sees_cons recognizer (Phase.left, s) 'x' w

private theorem left_y (s : List Unit) (w : List Char) :
    sees recognizer (Phase.left, s) ('y' :: w) ↔ sees recognizer (Phase.bad, s) w :=
  sees_cons recognizer (Phase.left, s) 'y' w

private theorem right_x (s : List Unit) (w : List Char) :
    sees recognizer (Phase.right, s) ('x' :: w) ↔ sees recognizer (Phase.bad, s) w :=
  sees_cons recognizer (Phase.right, s) 'x' w

private theorem right_y (s : List Unit) (w : List Char) :
    sees recognizer (Phase.right, s) ('y' :: w) ↔ sees recognizer (Phase.check, s) w :=
  sees_cons recognizer (Phase.right, s) 'y' w

private theorem probe_left (n k j : ℕ) :
    ab (n + k) j ++ test 'x' n ∈ language ↔ k = 0 := by
  rw [mem_language, sees_append recognizer (Phase.left, []),
    sees_append recognizer (Phase.right, []), left_loaded, right_loaded, test,
    left_x, right_x, check_iff]
  constructor
  · rintro (h | h)
    · omega
    · exact (not_sees_bad _ _ h).elim
  · intro h
    exact Or.inl (by omega)

private theorem probe_right (i n k : ℕ) :
    ab i (n + k) ++ test 'y' n ∈ language ↔ k = 0 := by
  rw [mem_language, sees_append recognizer (Phase.left, []),
    sees_append recognizer (Phase.right, []), left_loaded, right_loaded, test,
    left_y, right_y, check_iff]
  constructor
  · rintro (h | h)
    · exact (not_sees_bad _ _ h).elim
    · omega
  · intro h
    exact Or.inr (by omega)

/-! ## The lower bound -/

/-- Two suffix minima of a natural-valued sequence with the same finite color. -/
private theorem repeated_minimum {C : Type} [Fintype C] (f : ℕ → ℕ) (color : ℕ → C) :
    ∃ i j, i < j ∧ (∀ t, f i ≤ f (i + t)) ∧ (∀ t, f j ≤ f (j + t)) ∧ color i = color j := by
  classical
  have above (n : ℕ) : ∃ k, n ≤ k ∧ ∀ t, f k ≤ f (k + t) := by
    have ex : ∃ v, ∃ k, n ≤ k ∧ f k = v := ⟨f n, n, le_rfl, rfl⟩
    obtain ⟨k, hk, hv⟩ := Nat.find_spec ex
    exact ⟨k, hk, fun t => hv.le.trans (Nat.find_min' ex ⟨k + t, by omega, rfl⟩)⟩
  choose nextTime hnext hmin using above
  let seq : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (nextTime 0)
    (fun _ k => nextTime (k + 1))
  have hs : StrictMono seq := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact hnext (seq k + 1)
  have hm (k t : ℕ) : f (seq k) ≤ f (seq k + t) := by
    cases k with
    | zero => exact hmin 0 t
    | succ k => exact hmin (seq k + 1) t
  obtain ⟨i, j, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card C + 1) => color (seq k.val)) (by simp)
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact ⟨seq i, seq j, hs hij, hm i, hm j, h⟩
  · exact ⟨seq j, seq i, hs hij, hm j, hm i, h.symm⟩

variable (M : Machine Char H Γ)

/-- The configuration after a^i b^j. -/
def run (i j : ℕ) : H × List Γ := (ab i j).foldl M.step (M.start, [])

private theorem run_succ (i j : ℕ) : run M i (j + 1) = M.step (run M i j) 'b' := by
  have eq : ab i (j + 1) = ab i j ++ ['b'] := by
    simp only [ab, List.replicate_succ', List.append_assoc]
  unfold run
  rw [eq, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem run_accepts (i j : ℕ) (w : List Char) :
    M.accepts (ab i j ++ w) ↔ sees M (run M i j) w :=
  sees_append M (M.start, []) (ab i j) w

private theorem grows [Fintype H] [Fintype Γ]
    (ok : ∀ w, M.accepts w ↔ w ∈ language) (i j K : ℕ) :
    ∃ t, K < (run M i (j + t)).2.length := by
  by_contra h0
  have h : ∀ t, (run M i (j + t)).2.length ≤ K :=
    fun t => not_lt.mp (fun ht => h0 ⟨t, ht⟩)
  let Short := {u : List Γ // u.length ≤ K}
  let _ : Fintype Short := (List.finite_length_le Γ K).fintype
  let color (t : ℕ) : H × Short := ((run M i (j + t)).1, ⟨_, h t⟩)
  obtain ⟨r, s, hrs, _, _, he⟩ := repeated_minimum (fun _ => 0) color
  have same : run M i (j + r) = run M i (j + s) :=
    congrArg (fun c : H × Short => (c.1, c.2.val)) he
  have good : ab i (j + r) ++ test 'y' (j + r) ∈ language :=
    (probe_right i (j + r) 0).mpr rfl
  rw [← ok, run_accepts, same, ← run_accepts, ok] at good
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_left hrs.le j)
  rw [hk] at good
  have := (probe_right i (j + r) k).mp good
  omega

private theorem minima [Fintype H] [Fintype Γ]
    (ok : ∀ w, M.accepts w ↔ w ∈ language) (i : ℕ) :
    ∃ j, ∀ t, (run M i j).2.tail.length < (run M i (j + t)).2.length := by
  have pos : ∃ n, ∀ t, 0 < (run M i (n + t)).2.length := by
    by_contra hne
    have hempty (m : ℕ) : ∃ t, (run M i (m + t)).2.length ≤ 0 := by
      by_contra hm
      exact hne ⟨m, fun t => Nat.pos_of_ne_zero fun h => hm ⟨t, h.le⟩⟩
    obtain ⟨r, s, hrs, hr, hs, he⟩ := repeated_minimum
      (fun j => (run M i j).2.length) (fun j => (run M i j).1)
    have empty (m : ℕ) (h : ∀ t, (run M i m).2.length ≤ (run M i (m + t)).2.length) :
        (run M i m).2 = [] := by
      obtain ⟨t, ht⟩ := hempty m
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((h t).trans ht))
    have same : run M i r = run M i s :=
      Prod.ext he ((empty r hr).trans (empty s hs).symm)
    have good : ab i r ++ test 'y' r ∈ language := (probe_right i r 0).mpr rfl
    rw [← ok, run_accepts, same, ← run_accepts, ok] at good
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hrs.le
    rw [hk] at good
    have := (probe_right i r k).mp good
    omega
  obtain ⟨n, hn⟩ := pos
  obtain ⟨r, _, _, hr, _, _⟩ := repeated_minimum
    (fun j => (run M i (n + j)).2.length) (fun _ => ())
  refine ⟨n + r, fun t => ?_⟩
  have h₀ : 0 < (run M i (n + r)).2.length := hn r
  have h₁ : (run M i (n + r)).2.length ≤ (run M i (n + (r + t))).2.length := hr t
  rw [List.length_tail, Nat.add_assoc]
  omega

private theorem perform_append (c : Command Γ) (b : Γ) (p u : List Γ) :
    perform c (b :: p ++ u) = perform c (b :: p) ++ u := by
  cases c <;> rfl

private theorem perform_length (c : Command Γ) (b : Γ) (p : List Γ) :
    p.length ≤ (perform c (b :: p)).length := by
  cases c with
  | push a => exact Nat.le_add_right p.length 2
  | pop => exact Nat.le_refl p.length
  | stay => exact Nat.le_add_right p.length 1

/-- A step above a nonempty prefix does not touch the rest of the stack. -/
private theorem step_append (q : H) (b : Γ) (p u : List Γ) (a : Char) :
    M.step (q, b :: p ++ u) a =
      ((M.drive q (some b) a).1, perform (M.drive q (some b) a).2 (b :: p) ++ u) :=
  Prod.ext rfl (perform_append (M.drive q (some b) a).2 b p u)

private theorem protected_query (w : List Char) (q : H) (p u v : List Γ)
    (hp : w.length < p.length) :
    sees M (q, p ++ u) w ↔ sees M (q, p ++ v) w := by
  induction w generalizing q p with
  | nil =>
    cases p with
    | nil => exact absurd hp (Nat.lt_irrefl _)
    | cons b p => exact Iff.rfl
  | cons a w ih =>
    cases p with
    | nil => exact absurd hp (Nat.not_lt_zero _)
    | cons b p =>
      have hp' : w.length < p.length := Nat.lt_of_succ_lt_succ hp
      rw [sees_cons, sees_cons, step_append, step_append]
      exact ih _ _ (lt_of_lt_of_le hp' (perform_length (M.drive q (some b) a).2 b p))

private theorem common_head (s t : List Γ) (h : s.head? = t.head?) :
    ∃ p, s = p ++ s.tail ∧ t = p ++ t.tail := by
  cases s with
  | nil =>
    cases t with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons b t => simp at h
  | cons a s =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have hb : a = b := Option.some.inj h
      subst hb
      exact ⟨[_], rfl, rfl⟩

theorem not_stack : language ∉ Stack Char := by
  rintro ⟨H, Γ, hH, hΓ, M, ok⟩
  choose T hT using minima M ok
  let R (i t : ℕ) : H × List Γ := run M i (T i + t)
  let color (i : ℕ) : H × Option Γ := ((R i 0).1, (R i 0).2.head?)
  obtain ⟨i, j, hij, _, _, he⟩ := repeated_minimum (fun _ => 0) color
  let u := (R i 0).2.tail
  let v := (R j 0).2.tail
  -- Both rays keep the same control and the same prefix above u and v.
  have same (t : ℕ) : (R i t).1 = (R j t).1 ∧
      ∃ p, (R i t).2 = p ++ u ∧ (R j t).2 = p ++ v := by
    induction t with
    | zero =>
      have hq : (R i 0).1 = (R j 0).1 := congrArg (fun z : H × Option Γ => z.1) he
      have hs : (R i 0).2.head? = (R j 0).2.head? := congrArg Prod.snd he
      exact ⟨hq, common_head _ _ hs⟩
    | succ t ih =>
      obtain ⟨hq, p, hi, hj⟩ := ih
      have h : u.length < (R i t).2.length := hT i t
      rw [hi, List.length_append] at h
      cases p with
      | nil => simp at h
      | cons b p =>
        have step (k : ℕ) : R k (t + 1) = M.step (R k t) 'b' := run_succ M k (T k + t)
        have ei : R i t = ((R j t).1, b :: p ++ u) := Prod.ext hq hi
        have ej : R j t = ((R j t).1, b :: p ++ v) := Prod.ext rfl hj
        have si := (step i).trans ((congrArg (fun z : H × List Γ => M.step z 'b') ei).trans
          (step_append M (R j t).1 b p u 'b'))
        have sj := (step j).trans ((congrArg (fun z : H × List Γ => M.step z 'b') ej).trans
          (step_append M (R j t).1 b p v 'b'))
        refine ⟨?_, perform (M.drive (R j t).1 (some b) 'b').2 (b :: p), ?_, ?_⟩
        · exact (congrArg Prod.fst si).trans (congrArg Prod.fst sj).symm
        · exact congrArg Prod.snd si
        · exact congrArg Prod.snd sj
  let w := test 'x' i
  obtain ⟨t, ht⟩ := grows M ok i (T i) (w.length + u.length)
  obtain ⟨hq, p, hi, hj⟩ := same t
  change w.length + u.length < (R i t).2.length at ht
  rw [hi, List.length_append] at ht
  have eq : sees M (R i t) w ↔ sees M (R j t) w := by
    have ei : R i t = ((R j t).1, p ++ u) := Prod.ext hq hi
    have ej : R j t = ((R j t).1, p ++ v) := Prod.ext rfl hj
    rw [ei, ej]
    exact protected_query M _ _ _ _ _ (by omega)
  have h : ab i (T i + t) ++ w ∈ language := (probe_left i 0 _).mpr rfl
  rw [← ok, run_accepts] at h
  have hh : ab j (T j + t) ++ w ∈ language :=
    (ok _).mp ((run_accepts M _ _ _).mpr (eq.mp h))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij.le
  have hn := (probe_left i k (T j + t)).mp (by rw [← hk]; exact hh)
  omega

end StackPath

/-- Existential choice strictly extends deterministic real-time stacks. -/
theorem stack_lt_path : Stack Char ⊂ Path Char :=
  ⟨StackPath.stack_subset_path Char,
    fun h => StackPath.not_stack (h StackPath.language_path)⟩

end NNExpressivity.Families
