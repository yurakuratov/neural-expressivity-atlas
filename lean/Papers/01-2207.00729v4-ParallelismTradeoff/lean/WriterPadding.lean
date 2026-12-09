import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WriterCallback

namespace Threshold.Layout.TapeWriter.Frame
open SharedDNF.UniformDNF.Controller.CounterMachine
open TransformerSetup

/-- A private register file extends the live state by trailing zeroes.
Pushing writer loop counters at the front preserves this relation. -/
structure Padded (d : Data R) (host : Data S) : Prop where
  input : d.input=host.input
  live : ∀ i j, i.val=j.val → d.regs i=host.regs j
  free : ∀ j, R≤j.val → host.regs j=0

theorem Padded.push (h : Padded d host) (x : Nat) : Padded (d.push x) (host.push x) where
  input := h.input
  live := by
    intro i j eq
    revert eq; refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intros; rfl
      · simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · exact fun eq => h.live i j (Nat.succ.inj eq)
  free := by
    intro j; refine Fin.cases (by simp) (fun j => ?_) j
    exact fun le => h.free j (Nat.le_of_succ_le_succ le)

theorem Padded.blank (h : Padded d host) : Padded (TapeWriter.blank d) (TapeWriter.blank host) :=
  (((((h.push 0).push 0).push 0).push 0).push 0).push 0

theorem Padded.prepared (h : Padded d host) (row : Row) : Padded (TapeWriter.prepared d row) (TapeWriter.prepared host row) :=
  (((((h.push 0).push 0).push row.arity).push (row.arity-row.cutoff)).push row.cutoff).push (directionFlag row.direction)

abbrev packed (d : Data R) (W : Nat) := Assign.store (join d (Assign.zeros W d.input))

theorem padded_packed (d : Data R) (W : Nat) : Padded d (packed d W) where
  input := rfl
  live := by
    intro i j eq
    have same : j=Assign.reg (left W i) := Fin.ext eq.symm
    rw [same,Assign.store_reg,left_reg]
  free := by
    intro j; refine Fin.addCases (fun k => ?_) (fun t _ => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun t => ?_) k
      · exact fun le => False.elim (Nat.not_le_of_gt i.isLt le)
      · intro _; exact (Assign.store_reg _ (right R t)).trans (right_reg ..)
    · simp [packed,Assign.store]

/-- Two padded representations agree at every physical address. -/
private theorem eq_reg (x : Data R) {s : Data S} {t : Data T}
    (hs : Padded x s) (ht : Padded x t) (i : Fin S) (j : Fin T) (eq : i.val=j.val) :
    s.regs i=t.regs j := by
  by_cases live : i.val<R
  · let k : Fin R := ⟨i.val,live⟩
    exact (hs.live k i rfl).symm.trans (ht.live k j eq)
  · rw [hs.free i (by omega),ht.free j (by omega)]

/-- Place a verified callback in the writer register file. The same
physical register numbers are retained when the two sizes associate differently. -/
theorem packed_run (d e : Data R) (host target : Data S) (W : Nat) {b : Block (R+W+5)} (size : R+W+5=S)
    (go : Exec M b (packed d W) [] (packed e W))
    (start : Padded d host) (stop : Padded e target) (fit : host.Fits M) :
    Exec M (b.rename (Fin.cast size)) host [] target := by
  have inject (i j : Fin (R+W+5)) (eq : Fin.cast size i=Fin.cast size j) : i=j :=
    Fin.ext (congrArg (fun u : Fin S => u.val) eq)
  have exec := go.rename _ inject host fit
  have cover (j : Fin S) : ∃ i, Fin.cast size i=j := ⟨j.cast size.symm,Fin.ext rfl⟩
  rw [overlay_eq inject _ _ host start.input (fun i => eq_reg d (padded_packed ..) start i _ rfl) (fun _ _ => rfl),
    overlay_eq inject _ _ target stop.input (fun i => eq_reg e (padded_packed ..) stop i _ rfl)
      (fun j miss => False.elim ((cover j).elim (fun i eq => miss i eq)))] at exec
  exact exec

abbrev core (js : List Dimensions.Binding) := registers js 0

def liveState (js : List Dimensions.Binding) (W : Nat) (host : Data (registers js W)) : Data (core js) :=
  ⟨host.input,fun i => host.regs (i.castAdd W)⟩

theorem padded_workspace (js : List Dimensions.Binding) (W : Nat) (host : Data (registers js W))
    (clean : WorkspaceClear js W host) : Padded (liveState js W host) host where
  input := rfl
  live := fun i j eq => congrArg host.regs (Fin.ext eq : i.castAdd W=j)
  free := by
    intro j lo
    let i : Fin W := ⟨j.val-core js,by have := j.isLt; change j.val<core js+W at this; omega⟩
    have eq : workspaceSlot js W i=j := Fin.ext (by change core js+(j.val-core js)=j.val; omega)
    exact eq ▸ clean i

#print axioms packed_run
end Threshold.Layout.TapeWriter.Frame
