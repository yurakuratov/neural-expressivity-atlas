module

public import Research.LanguageFamilies.Stack
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# A persistent stack with saved hidden and cell states

The interface follows the stack LSTM of Dyer, Ballesteros, Ling, Matthews
and Smith (2015), Section 2, https://aclanthology.org/P15-1033.pdf.
A push allocates a node with an embedding, a new hidden and cell pair, and
a link to the current node. A pop moves the pointer along that link, which
restores the previous pair. Older nodes are never overwritten.

Scope. The citation is for this interface only. The model abstracts one
memory module. It has a finite control, finite types of saved hidden and
cell states, and one hard command per input symbol. The control sees its
own state and the current hidden state, but no cell state, address, old
version or allocation count. The type of embeddings and the cell update
are arbitrary. The LSTM gate equations, real-valued states, training and
the parser with several stacks are outside the statement. As in `Stack`,
popping the empty stack does nothing.

The main result `persistent_eq_stack` is an equality of language classes
under these finiteness assumptions.
-/

namespace NNExpressivity.Families

namespace PersistentImpl

variable {A Q E H C G Γ : Type}

/-! ## Linked nodes

Address zero is the root. The list is in reverse allocation order, so the
address of a node is one plus the number of nodes allocated before it.
-/

/-- Allocated nodes, each with the address of its predecessor. -/
abbrev Nodes (G : Type) := List (ℕ × G)

/-- Read one node: its predecessor and its content. -/
def fetch : Nodes G → ℕ → ℕ × Option G
  | [], _ => (0, none)
  | (p, v) :: m, i => if i = m.length + 1 then (p, some v) else fetch m i

/-- The contents on the path from an address to the root. -/
def path : Nodes G → ℕ → List G
  | [], _ => []
  | (p, v) :: m, i => if i = m.length + 1 then v :: path m p else path m i

/-- Every link points to the root or to an older node. -/
def Ordered : Nodes G → Prop
  | [] => True
  | (p, _) :: m => p ≤ m.length ∧ Ordered m

theorem fetch_new {m : Nodes G} {i : ℕ} (p : ℕ) (v : G) (h : i = m.length + 1) :
    fetch ((p, v) :: m) i = (p, some v) := by
  rw [fetch, ite_eq_left h]

theorem fetch_old {m : Nodes G} {i : ℕ} (p : ℕ) (v : G) (h : ¬ i = m.length + 1) :
    fetch ((p, v) :: m) i = fetch m i := by
  rw [fetch, ite_eq_right h]

theorem path_new {m : Nodes G} {i : ℕ} (p : ℕ) (v : G) (h : i = m.length + 1) :
    path ((p, v) :: m) i = v :: path m p := by
  rw [path, ite_eq_left h]

theorem path_old {m : Nodes G} {i : ℕ} (p : ℕ) (v : G) (h : ¬ i = m.length + 1) :
    path ((p, v) :: m) i = path m i := by
  rw [path, ite_eq_right h]

/-- Allocation changes neither the older nodes nor their paths. -/
theorem immutable (m : Nodes G) (p i : ℕ) (v : G) (hi : i ≤ m.length) :
    fetch ((p, v) :: m) i = fetch m i ∧ path ((p, v) :: m) i = path m i := by
  have h : ¬ i = m.length + 1 := by omega
  exact ⟨fetch_old p v h, path_old p v h⟩

/-- Reading a single node gives the first element of its path. -/
theorem fetch_value (m : Nodes G) (i : ℕ) : (fetch m i).2 = (path m i).head? := by
  induction m with
  | nil => rfl
  | cons u m ih =>
    obtain ⟨p, v⟩ := u
    by_cases h : i = m.length + 1
    · have hf := congrArg Prod.snd (fetch_new p v h)
      have hp := congrArg List.head? (path_new p v h)
      exact hf.trans hp.symm
    · rw [fetch_old p v h, path_old p v h]
      exact ih

/-- Following one link removes the first element of the path. -/
theorem follow (m : Nodes G) (i : ℕ) (hm : Ordered m) :
    (fetch m i).1 ≤ m.length ∧ path m (fetch m i).1 = (path m i).tail := by
  induction m with
  | nil => exact ⟨Nat.le_refl 0, rfl⟩
  | cons u m ih =>
    obtain ⟨p, v⟩ := u
    obtain ⟨hp, ho⟩ : p ≤ m.length ∧ Ordered m := hm
    by_cases h : i = m.length + 1
    · rw [fetch_new p v h, path_new p v h]
      exact ⟨Nat.le_succ_of_le hp, (immutable m p p v hp).2⟩
    · obtain ⟨hb, ht⟩ := ih ho
      rw [fetch_old p v h, path_old p v h]
      exact ⟨Nat.le_succ_of_le hb, (immutable m p _ v hb).2.trans ht⟩

/-- All allocated nodes together with the stack pointer. -/
structure Arena (G : Type) where
  nodes : Nodes G
  top : ℕ

namespace Arena

/-- Links are ordered and the pointer is allocated. -/
def Valid (s : Arena G) : Prop := Ordered s.nodes ∧ s.top ≤ s.nodes.length

/-- The current stack contents. This is used only in proofs. -/
def active (s : Arena G) : List G := path s.nodes s.top

/-- The content of the current node, read in one access. -/
def peek (s : Arena G) : Option G := (fetch s.nodes s.top).2

/-- A push allocates, a pop follows one link, and stay does nothing. -/
def update (s : Arena G) : Command G → Arena G
  | .push v => ⟨(s.top, v) :: s.nodes, s.nodes.length + 1⟩
  | .pop => ⟨s.nodes, (fetch s.nodes s.top).1⟩
  | .stay => s

theorem peek_active (s : Arena G) : s.peek = s.active.head? :=
  fetch_value s.nodes s.top

theorem update_valid (s : Arena G) (hs : s.Valid) (c : Command G) :
    (s.update c).Valid := by
  cases c with
  | push v => exact ⟨⟨hs.2, hs.1⟩, Nat.le_refl _⟩
  | pop => exact ⟨hs.1, (follow s.nodes s.top hs.1).1⟩
  | stay => exact hs

/-- The linked implementation refines the ordinary list stack. -/
theorem update_active (s : Arena G) (hs : s.Valid) (c : Command G) :
    (s.update c).active = perform c s.active := by
  cases c with
  | push v =>
    change path ((s.top, v) :: s.nodes) (s.nodes.length + 1) = v :: path s.nodes s.top
    exact path_new s.top v rfl
  | pop => exact (follow s.nodes s.top hs.1).2
  | stay => rfl

/-- A pop after a push restores the previous contents. -/
theorem push_pop_active (s : Arena G) (hs : s.Valid) (v : G) :
    ((s.update (.push v)).update .pop).active = s.active := by
  have h := update_active (s.update (.push v)) (update_valid s hs (.push v)) .pop
  have ht := congrArg List.tail (update_active s hs (.push v))
  exact h.trans ht

end Arena

/-! ## The persistent model -/

/-- A saved frame: embedding, hidden state and cell state. -/
abbrev Frame (E H C : Type) := E × H × C

/-- The linked memory of the model. -/
abbrev Store (E H C : Type) := Arena (Frame E H C)

/-- One memory module. The control and the readout see only the hidden state. -/
structure Model (A Q E H C : Type) where
  start : Q
  root : H × C
  cell : E → H × C → H × C
  act : Q → H → A → Q × Command E
  read : Q → H → Bool

namespace Model

variable (M : Model A Q E H C)

/-- The current hidden and cell pair, or the root pair on the empty stack. -/
def current (s : Store E H C) : H × C := (s.peek.map Prod.snd).getD M.root

/-- Add the new hidden and cell pair to a pushed embedding. -/
def save (z : H × C) : Command E → Command (Frame E H C)
  | .push e => .push (e, M.cell e z)
  | .pop => .pop
  | .stay => .stay

/-- Read one symbol and execute one hard command. -/
def step (s : Q × Store E H C) (a : A) : Q × Store E H C :=
  let z := M.current s.2
  let t := M.act s.1 z.1 a
  (t.1, s.2.update (M.save z t.2))

/-- The initial control state with an empty arena. -/
def init : Q × Store E H C := (M.start, ⟨[], 0⟩)

/-- The configuration after a word. -/
def run (w : List A) : Q × Store E H C := w.foldl M.step M.init

/-- Acceptance from the control state and the current hidden state. -/
def accepts (w : List A) : Prop :=
  M.read (M.run w).1 (M.current (M.run w).2).1 = true

/-- The same command without the embedding. -/
def issue (z : H × C) : Command E → Command (H × C)
  | .push e => .push (M.cell e z)
  | .pop => .pop
  | .stay => .stay

/-- The stack machine whose symbols are hidden and cell pairs. -/
def machine : Machine A Q (H × C) where
  start := M.start
  drive q top a :=
    let z := top.getD M.root
    let t := M.act q z.1 a
    (t.1, M.issue z t.2)
  read q top := M.read q (top.getD M.root).1

/-- Forget embeddings, addresses and nodes outside the active path. -/
def project (s : Q × Store E H C) : Q × List (H × C) :=
  (s.1, s.2.active.map Prod.snd)

theorem current_eq (s : Store E H C) :
    M.current s = (s.active.map Prod.snd).head?.getD M.root := by
  unfold current
  rw [Arena.peek_active]
  cases s.active <;> rfl

/-- A pop after a push restores both the hidden and the cell state. -/
theorem current_push_pop (s : Store E H C) (hs : s.Valid) (f : Frame E H C) :
    M.current ((s.update (.push f)).update .pop) = M.current s := by
  rw [current_eq, current_eq, Arena.push_pop_active s hs f]

theorem map_perform (z : H × C) (c : Command E) (l : List (Frame E H C)) :
    (perform (M.save z c) l).map Prod.snd = perform (M.issue z c) (l.map Prod.snd) := by
  cases c with
  | push e => rfl
  | pop => cases l <;> rfl
  | stay => rfl

theorem machine_step (q : Q) (l : List (H × C)) (a : A) (z : H × C)
    (hz : l.head?.getD M.root = z) :
    M.machine.step (q, l) a =
      ((M.act q z.1 a).1, perform (M.issue z (M.act q z.1 a).2) l) := by
  subst hz
  rfl

/-- One command of the model is one command of the stack machine. -/
theorem project_step (s : Q × Store E H C) (a : A) (hs : s.2.Valid) :
    project (M.step s a) = M.machine.step (project s) a := by
  have h := M.machine_step s.1 (s.2.active.map Prod.snd) a (M.current s.2)
    (M.current_eq s.2).symm
  have hl : (s.2.update (M.save (M.current s.2)
        (M.act s.1 (M.current s.2).1 a).2)).active.map Prod.snd =
      perform (M.issue (M.current s.2) (M.act s.1 (M.current s.2).1 a).2)
        (s.2.active.map Prod.snd) := by
    rw [Arena.update_active s.2 hs, map_perform]
  have hc := congrArg (Prod.mk (M.act s.1 (M.current s.2).1 a).1) hl
  exact hc.trans h.symm

theorem step_valid (s : Q × Store E H C) (a : A) (hs : s.2.Valid) :
    (M.step s a).2.Valid :=
  Arena.update_valid s.2 hs _

theorem init_valid : M.init.2.Valid := ⟨trivial, Nat.le_refl 0⟩

theorem foldl_project (w : List A) (s : Q × Store E H C) (hs : s.2.Valid) :
    project (w.foldl M.step s) = w.foldl M.machine.step (project s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have h := ih (M.step s a) (M.step_valid s a hs)
    have hc := congrArg (fun t => w.foldl M.machine.step t) (M.project_step s a hs)
    exact h.trans hc

theorem run_project (w : List A) :
    project (M.run w) = w.foldl M.machine.step (M.start, []) :=
  M.foldl_project w M.init M.init_valid

theorem read_project (s : Q × Store E H C) :
    M.machine.read (project s).1 (project s).2.head? = M.read s.1 (M.current s.2).1 :=
  congrArg (fun z : H × C => M.read s.1 z.1) (M.current_eq s.2).symm

/-- The stack machine accepts exactly the words accepted by the model. -/
theorem machine_correct (w : List A) : M.machine.accepts w ↔ M.accepts w := by
  have h : M.machine.read (w.foldl M.machine.step (M.start, [])).1
      (w.foldl M.machine.step (M.start, [])).2.head? =
      M.read (M.run w).1 (M.current (M.run w).2).1 := by
    rw [← M.run_project w]
    exact M.read_project (M.run w)
  exact ⟨fun ha => h.symm.trans ha, fun ha => h.trans ha⟩

end Model

/-! ## The converse simulation

The hidden state stores the top symbol, and `none` marks the empty stack.
The cell state is trivial. This uses the freedom of the cell update.
-/

/-- A persistent model for an arbitrary stack machine. -/
def realize (M : Machine A H Γ) : Model A H Γ (Option Γ) Unit where
  start := M.start
  root := (none, ())
  cell := fun g _ => (some g, ())
  act := M.drive
  read := M.read

/-- The saved pair for one stack symbol. -/
def tag (g : Γ) : Option Γ × Unit := (some g, ())

/-- The configuration of the simulating machine. -/
def encode (s : H × List Γ) : H × List (Option Γ × Unit) := (s.1, s.2.map tag)

theorem tag_head (l : List Γ) :
    (l.map tag).head?.getD (none, ()) = (l.head?, ()) := by
  cases l <;> rfl

theorem perform_tag (M : Machine A H Γ) (z : Option Γ × Unit) (c : Command Γ)
    (l : List Γ) :
    perform ((realize M).issue z c) (l.map tag) = (perform c l).map tag := by
  cases c with
  | push g => rfl
  | pop => cases l <;> rfl
  | stay => rfl

theorem realize_step (M : Machine A H Γ) (s : H × List Γ) (a : A) :
    (realize M).machine.step (encode s) a = encode (M.step s a) := by
  have h := (realize M).machine_step s.1 (s.2.map tag) a (s.2.head?, ()) (tag_head s.2)
  have hc := congrArg (Prod.mk (M.drive s.1 s.2.head? a).1)
    (perform_tag M (s.2.head?, ()) (M.drive s.1 s.2.head? a).2 s.2)
  exact h.trans hc

theorem realize_foldl (M : Machine A H Γ) (w : List A) (s : H × List Γ) :
    w.foldl (realize M).machine.step (encode s) = encode (w.foldl M.step s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have hc := congrArg (fun t => w.foldl (realize M).machine.step t) (realize_step M s a)
    exact hc.trans (ih (M.step s a))

theorem realize_read (M : Machine A H Γ) (s : H × List Γ) :
    (realize M).machine.read (encode s).1 (encode s).2.head? = M.read s.1 s.2.head? :=
  congrArg (fun z : Option Γ × Unit => M.read s.1 z.1) (tag_head s.2)

/-- The persistent model accepts exactly the words of the stack machine. -/
theorem realize_accepts (M : Machine A H Γ) (w : List A) :
    (realize M).accepts w ↔ M.accepts w := by
  have hf := realize_foldl M w (M.start, [])
  have h : (realize M).machine.read
      (w.foldl (realize M).machine.step (encode (M.start, []))).1
      (w.foldl (realize M).machine.step (encode (M.start, []))).2.head? =
      M.read (w.foldl M.step (M.start, [])).1
        (w.foldl M.step (M.start, [])).2.head? := by
    rw [hf]
    exact realize_read M _
  refine (Model.machine_correct (realize M) w).symm.trans ?_
  exact ⟨fun ha => h.symm.trans ha, fun ha => h.trans ha⟩

end PersistentImpl

/-- Languages of persistent stack models with finite control and finite
saved hidden and cell types. The embedding type `E` need not be finite. -/
def Persistent (A : Type) : Set (Language A) :=
  {L | ∃ (Q E H C : Type) (_ : Fintype Q) (_ : Fintype H) (_ : Fintype C)
    (M : PersistentImpl.Model A Q E H C), ∀ w, M.accepts w ↔ w ∈ L}

/-- With finite control and finite saved states, the persistent interface
recognizes exactly the languages of real-time stack machines. -/
theorem persistent_eq_stack (A : Type) : Persistent A = Stack A := by
  refine Set.ext fun L => ⟨?_, ?_⟩
  · rintro ⟨Q, _, H, C, hQ, _, _, M, hM⟩
    exact ⟨Q, H × C, hQ, inferInstance, M.machine,
      fun w => (M.machine_correct w).trans (hM w)⟩
  · rintro ⟨H, Γ, hH, _, M, hM⟩
    exact ⟨H, Γ, Option Γ, Unit, hH, inferInstance, inferInstance,
      PersistentImpl.realize M,
      fun w => (PersistentImpl.realize_accepts M w).trans (hM w)⟩

end NNExpressivity.Families
