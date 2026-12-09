import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryPower

/-! Run a unary-input counter program from a saved length. Each input probe
decrements one binary counter. The caller's physical input is preserved. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine

private def Probe.fromLength : Probe R → Probe (R+1)
  | .read => .dec 0
  | .dec r => .dec r.succ

def Block.fromLength : Block R → Block (R+1)
  | .skip => .skip
  | .inc r => .inc r.succ
  | .emit t => .emit t
  | .seq a b => .seq a.fromLength b.fromLength
  | .branch t a b => .branch t.fromLength a.fromLength b.fromLength
  | .loop t a => .loop t.fromLength a.fromLength

def Data.withLength (d : Data R) (input : List Unit) : Data (R+1) :=
  ({d with input := input} : Data R).push d.input.length

private theorem length_probe (t : Probe R) (d : Data R) (xs : List Unit) :
    t.fromLength.take (d.withLength xs) = (t.take d).map (Data.withLength · xs) := by
  cases t with
  | read => cases d with
    | mk input regs =>
      cases input with
      | nil => rfl
      | cons _ tail => exact front_take ⟨xs,regs⟩ tail.length
  | dec r =>
    change (Probe.dec r).lift.take (({d with input := xs} : Data _).push _) = _
    rw [probe_push]
    cases e : d.regs r <;> simp [Probe.take,e,Data.withLength]

/-- The simulation has exactly the original output trace and register values.
Its only additional numerical requirement is that the input length fits. -/
theorem Exec.fromLength {b : Block R} (run : Exec M b d ts e) (cap : d.input.length ≤ M) (xs : List Unit) :
    Exec M b.fromLength (d.withLength xs) ts (e.withLength xs) := by
  have fit (v : Data R) (regs : v.Fits M) (hw : v.input.length ≤ M) : (v.withLength xs).Fits M :=
    push_fits hw (show ({v with input := xs} : Data R).Fits M from regs)
  induction run with
  | skip h => exact .skip (fit _ h cap)
  | emit h => exact .emit (fit _ h cap)
  | @inc r d h h' =>
    have eq : (d.withLength xs).inc r.succ=(d.inc r).withLength xs := inc_push ..
    rw [←eq]
    exact .inc (fit _ h cap) (eq ▸ fit _ h' cap)
  | seq left _ ih jh => exact .seq (ih cap) (jh (Nat.le_trans left.input_le cap))
  | yes h hit _ ih =>
    exact .yes (fit _ h cap) (by rw [length_probe,hit]; rfl) (ih (Nat.le_trans (Probe.input_le hit) cap))
  | no miss _ ih => exact .no (by rw [length_probe,miss]; rfl) (ih cap)
  | again h hit body _ ih jh =>
    have afterProbe := Nat.le_trans (Probe.input_le hit) cap
    exact .again (fit _ h cap) (by rw [length_probe,hit]; rfl) (ih afterProbe) (jh (Nat.le_trans body.input_le afterProbe))
  | stop h miss => exact .stop (fit _ h cap) (by rw [length_probe,miss]; rfl)

#print axioms Exec.fromLength
end SharedDNF.UniformDNF.Controller.CounterMachine
