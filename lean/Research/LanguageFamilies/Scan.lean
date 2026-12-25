module

public import Research.LanguageFamilies.Finite

@[expose] public section

/-!
# Single-layer local scan interfaces

The stored alphabet covers both hidden entries and the causal convolution
buffer. Each cell has access to its own previous value, not other recurrent
cells. The projections, cell and classifier are arbitrary local functions.
This relaxation does not enforce the numerical S6 or SSD parameterization.
-/

namespace NNExpressivity.Families
namespace Mamba
abbrev Hidden (Q : Type) (H P N : ℕ) := Fin H → Fin P → Fin N → Q
abbrev Buffer (Q : Type) (D W : ℕ) := Fin D → Fin W → Q
abbrev Memory (Q : Type) (H P N D W : ℕ) :=
  Bool × Hidden Q H P N × Buffer Q D W

variable {A Q V : Type} {H P N D W K : ℕ} {ix : Fin N → Fin K}

def shift (cache : Buffer Q D W) (u : Fin D → Q) : Buffer Q D W :=
  fun d i => if h : i.val + 1 < W then cache d ⟨i.val + 1, h⟩ else u d

/-- Parameters and deterministic arithmetic. The index ix determines whether
decay depends on the state coordinate. The cell receives old h, d, b and x,
and may fuse operations or round at intermediate stages. Each invocation of
conv sees only the corresponding convolution channel. Local projections and
the decision rule are unrestricted, so this is an upper-bound model. -/
structure Stream (A Q V : Type) (H P N D W : ℕ) {K : ℕ} (ix : Fin N → Fin K) where
  init : Memory Q H P N D W
  project : A → Fin D → Q
  conv : Fin D → (Fin W → Q) → V
  decay : A → (Fin D → V) → Fin H → Fin K → V
  drive : A → (Fin D → V) → Fin H → Fin N → V
  value : A → (Fin D → V) → Fin H → Fin P → V
  cell : Q → V → V → V → Q
  classify : A → (Fin D → V) → Hidden Q H P N → Bool

/-- Mamba: one channel per head, separate diagonal entries. -/
abbrev Mamba1 (A Q V : Type) (H N W : ℕ) :=
  Stream A Q V H 1 N H W (fun j => j)

/-- Mamba-2: shared scalar decay within each head. The buffer stores x, B, C
for G groups. Group sharing of projected coefficients is allowed, not required. -/
abbrev Mamba2 (A Q V : Type) (H P N G W : ℕ) :=
  Stream A Q V H P N (H * P + 2 * G * N) W (fun _ => (0 : Fin 1))

def Stream.machine (M : Stream A Q V H P N D W ix) :
    Recurrent A (Memory Q H P N D W) where
  init := M.init
  update := fun s a =>
    let buf := shift s.2.2 (M.project a)
    let z := fun d => M.conv d (buf d)
    let h := fun g p j => M.cell (s.2.1 g p j) (M.decay a z g (ix j))
      (M.drive a z g j) (M.value a z g p)
    (M.classify a z h, h, buf)
  read := Prod.fst

variable [Fintype Q]

/-- The whole type, including unreachable bit patterns. -/
theorem memory_card (Q : Type) [Fintype Q] (H P N D W : ℕ) :
    Fintype.card (Memory Q H P N D W) =
      2 * Fintype.card Q ^ (H * P * N + D * W) := by
  simp only [Memory, Hidden, Buffer, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add]
  ring

theorem Stream.regular (M : Stream A Q V H P N D W ix) :
    M.machine.accepts.IsRegular :=
  M.machine.regular

end Mamba
def Mamba1 (V : Type) : Family Char :=
  {L | ∃ (T : Type) (h n w : ℕ) (M : Mamba.Mamba1 Char V T h n w),
    M.machine.accepts = L}

def Mamba2 (V : Type) : Family Char :=
  {L | ∃ (T : Type) (h p n g w : ℕ) (M : Mamba.Mamba2 Char V T h p n g w),
    M.machine.accepts = L}

/-- Compile any single-layer scan into either local interface. Give every
old buffer channel and every hidden coordinate its own new head. The
intermediate alphabet carries a local transition V → V, which is allowed
only because the projections and cell are unrestricted functions here.
-/
theorem scan_normal {V T : Type} {H P N D W K : ℕ} {ix : Fin N → Fin K}
    (M : Mamba.Stream Char V T H P N D W ix) :
    ∃ (U : Type) (m : ℕ), ∀ j : Fin 1 → Fin 1,
      ∃ B : Mamba.Stream Char V U m 1 1 m W j, B.machine.accepts = M.machine.accepts := by
  let J := Fin D ⊕ Fin H × Fin P × Fin N
  let m := Fintype.card J
  let e := Fintype.equivFin J
  let U := Option T × (V → V)
  let S := Mamba.Memory V H P N D W
  let pad (x : Fin H × Fin P × Fin N) := M.init.2.1 x.1 x.2.1 x.2.2
  let proj (a : Char) (i : Fin m) := (e.symm i).elim (M.project a) pad
  let buf (s : S) (i : Fin m) (t : Fin W) :=
    (e.symm i).elim (fun d => s.2.2 d t) pad
  let hid (s : S) (i : Fin m) (_ _ : Fin 1) :=
    (e.symm i).elim (M.project 'a') (fun x => s.2.1 x.1 x.2.1 x.2.2)
  let pack (s : S) : Mamba.Memory V m 1 1 m W := (s.1,hid s,buf s)
  let unhid (y : Mamba.Hidden V m 1 1) (g : Fin H) (p : Fin P) (j : Fin N) :=
    y (e (.inr (g,p,j))) 0 0
  have inv (s : S) : unhid (hid s) = s.2.1 := by
    funext g p j
    simp [unhid,hid]
  let conv (i : Fin m) (b : Fin W → V) : U :=
    ((e.symm i).elim (fun d => some (M.conv d b)) (fun _ => none),id)
  let get (z : Fin m → U) (d : Fin D) :=
    (z (e (.inl d))).1.getD (M.conv d (M.init.2.2 d))
  let drive (a : Char) (z : Fin m → U) (i : Fin m) (_ : Fin 1) : U :=
    (none,(e.symm i).elim (fun _ => id) (fun x v =>
      M.cell v (M.decay a (get z) x.1 (ix x.2.2))
        (M.drive a (get z) x.1 x.2.2) (M.value a (get z) x.1 x.2.1)))
  have shift (s : S) (a : Char) :
      Mamba.shift (buf s) (proj a) = buf (M.machine.update s a) := by
    funext i t
    unfold Mamba.shift buf proj
    cases e.symm i with
    | inl d => rfl
    | inr x => split <;> rfl
  have rep (j : Fin 1 → Fin 1) :
      ∃ B : Mamba.Stream Char V U m 1 1 m W j, B.machine.accepts = M.machine.accepts := by
    let B : Mamba.Stream Char V U m 1 1 m W j :=
      ⟨pack M.init,proj,conv,fun _ _ _ _ => (none,id),drive,fun _ _ _ _ => (none,id),
        fun v _ u _ => u.2 v,fun a z y => M.classify a (get z) (unhid y)⟩
    have step (s : S) (a : Char) :
        B.machine.update (pack s) a = pack (M.machine.update s a) := by
      let z := fun i => conv i (Mamba.shift (buf s) (proj a) i)
      let y : Mamba.Hidden V m 1 1 := fun i p k => (drive a z i k).2 (hid s i p k)
      have hz : get z = fun d => M.conv d ((M.machine.update s a).2.2 d) := by
        funext d
        simp [get,z,shift,conv,buf]
      have hy : y = hid (M.machine.update s a) := by
        funext i p k
        unfold y drive hid
        rw [hz]
        cases e.symm i <;> rfl
      change (M.classify a (get z) (unhid y),y,Mamba.shift (buf s) (proj a)) = _
      rw [hz,hy,inv,shift]
      rfl
    have run (w : List Char) : B.machine.run w = pack (M.machine.run w) := by
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w a ih =>
        unfold Recurrent.run at *
        rw [List.foldl_append,List.foldl_append,ih]
        exact step _ a
    refine ⟨B,?_⟩
    ext w
    change (B.machine.run w).1 = true ↔ (M.machine.run w).1 = true
    rw [run]
  exact ⟨U,m,rep⟩

/-- The direct simulation includes empty storage alphabets. For nonempty V,
scan_positive_groups below also gives arbitrary positive SSD group counts. -/
theorem scan_repack {V T : Type} {H P N D W K : ℕ} {ix : Fin N → Fin K}
    (M : Mamba.Stream Char V T H P N D W ix) :
    M.machine.accepts ∈ Mamba1 V ∩ Mamba2 V := by
  obtain ⟨U,m,rep⟩ := scan_normal M
  constructor
  · exact ⟨U,m,1,W,rep id⟩
  · refine ⟨U,m,1,1,0,W,?_⟩
    unfold Mamba.Mamba2
    rw [show m * 1 + 2 * 0 * 1 = m by simp]
    exact rep (fun _ => 0)

/-- Same alphabet V, arbitrary finite widths. This equality concerns the
local table interfaces, without a numerical restriction on the cell. -/
theorem scan_eq (V : Type) : Mamba1 V = Mamba2 V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,_,_,_,M,rfl⟩
    exact (scan_repack M).2
  · rintro _ ⟨_,_,_,_,_,_,M,rfl⟩
    exact (scan_repack M).1

end NNExpressivity.Families
