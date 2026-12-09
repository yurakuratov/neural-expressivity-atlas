import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterBlocks

/-! Relocating a block to distinct addresses in a larger register file.
The address map changes at compile time and adds no machine instructions. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine

def Probe.rename (f : Fin R → Fin S) : Probe R → Probe S
  | .dec i => .dec (f i)
  | .read => .read

def Block.rename (f : Fin R → Fin S) : Block R → Block S
  | .skip => .skip
  | .inc i => .inc (f i)
  | .emit t => .emit t
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch t a b => .branch (t.rename f) (a.rename f) (b.rename f)
  | .loop t b => .loop (t.rename f) (b.rename f)

/-- Overlay the smaller store on the designated registers. The inverse is
used only in the simulation relation, never by a generated machine. -/
noncomputable def Data.overlay (s : Data S) (f : Fin R → Fin S) (d : Data R) : Data S := by
  classical
  exact ⟨d.input, fun j => if h : ∃ i, f i = j then d.regs h.choose else s.regs j⟩

variable {f : Fin R → Fin S}

theorem overlay_at (hf : ∀ i j, f i = f j → i = j) (s : Data S) (d : Data R) (i : Fin R) :
    (s.overlay f d).regs (f i) = d.regs i := by
  classical
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  simp [Data.overlay, h, hf _ _ h.choose_spec]

theorem overlay_off (s : Data S) (d : Data R) (h : ∀ i, f i ≠ j) :
    (s.overlay f d).regs j = s.regs j := by
  classical
  have e : ¬ ∃ i, f i = j := by rintro ⟨i,hi⟩; exact h i hi
  simp [Data.overlay, e]

theorem Data.eq_regs {d e : Data R} (h : d.input = e.input) (g : ∀ i, d.regs i = e.regs i) : d = e := by
  cases d; cases e; congr 1; exact funext g

theorem overlay_eq (hf : ∀ i j, f i = f j → i = j) (s : Data S) (d : Data R) (t : Data S)
    (input : d.input = t.input) (on : ∀ i, d.regs i = t.regs (f i))
    (off : ∀ j, (∀ i, f i ≠ j) → s.regs j = t.regs j) : s.overlay f d = t := by
  apply Data.eq_regs input; intro j
  by_cases e : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := e; exact (overlay_at hf s d i).trans (on i)
  · have outside i (eq : f i = j) := e ⟨i,eq⟩
    rw [overlay_off s d outside]; exact off j outside

private theorem overlay_put (hf : ∀ i j, f i = f j → i = j) (s : Data S) (d : Data R) (i : Fin R) (v : Nat) :
    s.overlay f {d with regs := put d.regs i v} =
      {s.overlay f d with regs := put (s.overlay f d).regs (f i) v} := by
  apply overlay_eq hf _ _ _ rfl
  · intro j; by_cases e : j = i
    · simp [e]
    · have ne : f j ≠ f i := fun eq => e (hf _ _ eq)
      simp [put, e, ne, overlay_at hf]
  · intro j hj
    simp only [put, Ne.symm (hj i), ite_false, overlay_off s d hj]

private theorem rename_probe (hf : ∀ i j, f i = f j → i = j) (s : Data S) (d : Data R) (p : Probe R) :
    (p.rename f).take (s.overlay f d) = (p.take d).map (s.overlay f) := by
  cases p with
  | read => cases e : d.input <;> simp [Probe.rename, Probe.take, Data.overlay, e]
  | dec i => cases e : d.regs i <;> simp [Probe.rename, Probe.take, overlay_at hf, e, overlay_put hf]

theorem Exec.rename {b : Block R} (run : Exec M b d out e) (f : Fin R → Fin S)
    (hf : ∀ i j, f i = f j → i = j) (s : Data S) (hs : s.Fits M) :
    Exec M (b.rename f) (s.overlay f d) out (s.overlay f e) := by
  have fit (v : Data R) (h : v.Fits M) : (s.overlay f v).Fits M := by
    intro j; by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj; rw [overlay_at hf s v i]; exact h i
    · rw [overlay_off s v (fun i e => hj ⟨i,e⟩)]; exact hs _
  induction run with
  | skip h => exact .skip (fit _ h)
  | @inc i d h h' =>
    have eq : s.overlay f (d.inc i) = (s.overlay f d).inc (f i) := by
      unfold Data.inc; rw [overlay_put hf, overlay_at hf]
    rw [eq]; exact .inc (fit _ h) (eq ▸ fit _ h')
  | emit h => exact .emit (fit _ h)
  | seq _ _ a b => exact .seq a b
  | yes hd ht _ ih => exact .yes (fit _ hd) (by rw [rename_probe hf, ht]; rfl) ih
  | no ht _ ih => exact .no (by rw [rename_probe hf, ht]; rfl) ih
  | again hd ht _ _ ia ib => exact .again (fit _ hd) (by rw [rename_probe hf, ht]; rfl) ia ib
  | stop hd ht => exact .stop (fit _ hd) (by rw [rename_probe hf, ht]; rfl)

end SharedDNF.UniformDNF.Controller.CounterMachine
