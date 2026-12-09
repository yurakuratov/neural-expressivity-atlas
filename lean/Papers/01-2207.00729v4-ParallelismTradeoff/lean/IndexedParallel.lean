import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedLayout
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ParallelCircuit

/-! Parallel copies in Net.parallel are numbered bank by bank. A gate's
position within its bank identifies its copy and its original gate. -/
namespace Threshold.Layout
open SharedDNF.Embedding (address block offset)

private def position (r : Nat) : (C : Net n m) → Fin r → Fin C.size → Fin (C.parallel r).size
  | .wires _, _, j => j.elim0
  | .bank _, i, j => address i j
  | .seq a b, i, j | .fork a b, i, j => Fin.addCases (m := a.size) (n := b.size)
      (fun t => Fin.castAdd (b.parallel r).size (position r a i t))
      (fun t => Fin.natAdd (a.parallel r).size (position r b i t)) j

/-- Decode the copy and original gate by descending the circuit syntax.
At a bank this is quotient and remainder by the original bank width. -/
private def decode (r : Nat) : (C : Net n m) → Fin (C.parallel r).size → Fin r × Fin C.size
  | .wires _, j => j.elim0
  | .bank _, j => (block j, offset j)
  | .seq a b, j | .fork a b, j => Fin.addCases (m := (a.parallel r).size) (n := (b.parallel r).size)
      (fun g => let (i,t) := decode r a g; (i, Fin.castAdd b.size t))
      (fun g => let (i,t) := decode r b g; (i, Fin.natAdd a.size t)) j

private theorem position_decode (r : Nat) (C : Net n m) (j : Fin (C.parallel r).size) :
    position r C (decode r C j).1 (decode r C j).2 = j := by
  induction C with
  | wires => exact j.elim0
  | bank => exact Fin.ext (Nat.div_add_mod ..) 
  | seq a b ia ib | fork a b ia ib =>
    refine Fin.addCases (m := (a.parallel r).size) (n := (b.parallel r).size) (fun g => ?_) (fun g => ?_) j
    · simp only [decode, position, Fin.addCases_left, ia]
    · simp only [decode, position, Fin.addCases_right, ib]

def Row.mapSources (f : Nat → Nat) (a : Row) : Row := { a with source := f ∘ a.source }

private theorem addCases_empty (f : Fin m → α) (g : Fin 0 → α) (j : Fin m) :
    Fin.addCases (m := m) (n := 0) (motive := fun _ => α) f g j = f j := by
  exact Fin.addCases_left (motive := fun _ => α) (n := 0) (i := j) (left := f) (right := g)

/-- Both an output port and every argument address of a gate are transported
by the same renaming, including repeated connections and input bypasses. -/
private theorem lift_rows (C : Net n m) (i : Fin r) (base p : Nat)
    (wire : Fin n → Nat) (wires : Fin (r*n) → Nat) (rename : Nat → Nat)
    (input : ∀ t, rename (wire t) = wires (address i t))
    (gate : ∀ t, rename (base+t.val) = p+(position r C i t).val) :
    (∀ u, rename (output C base wire u) = output (C.parallel r) p wires (address i u)) ∧
    (∀ t, (row C base wire t).mapSources rename = row (C.parallel r) p wires (position r C i t)) := by
  induction C generalizing base p with
  | wires f =>
    exact ⟨fun u => by simpa [Net.parallel, output] using input (f u), fun t => t.elim0⟩
  | bank gs =>
    refine ⟨gate, fun t => ?_⟩
    simp only [position, Net.parallel, row, SharedDNF.Embedding.block_address, SharedDNF.Embedding.offset_address]
    refine Row.eq_of_fields rfl rfl (by simp [Row.mapSources, Row.ofGate, Net.inBlock]) ?_
    intro u v h
    simp only [Row.mapSources, Row.ofGate, Net.inBlock, Function.comp_apply, List.get_eq_getElem, List.getElem_map]
    simp only [input, h]
  | seq a b ia ib =>
    have left := ia base p wire wires input (fun t => by simpa [position] using gate (Fin.castAdd b.size t))
    have right := ib (base+a.size) (p+(a.parallel r).size) (output a base wire)
      (output (a.parallel r) p wires) left.1 (fun t => by
        simpa [position, Nat.add_assoc] using gate (Fin.natAdd a.size t))
    refine ⟨right.1, Fin.addCases (fun t => ?_) (fun t => ?_)⟩
    · simpa only [position, Net.parallel, row, Fin.addCases_left] using left.2 t
    · simpa only [position, Net.parallel, row, Fin.addCases_right] using right.2 t
  | fork a b ia ib =>
    have left := ia base p wire wires input (fun t => by simpa [position] using gate (Fin.castAdd b.size t))
    have right := ib (base+a.size) (p+(a.parallel r).size) wire wires input (fun t => by
      simpa [position, Nat.add_assoc] using gate (Fin.natAdd a.size t))
    constructor
    · refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · simpa [output, Net.parallel, -Fin.natAdd_eq_addNat] using left.1 u
      · simpa [output, Net.parallel, -Fin.natAdd_eq_addNat] using right.1 u
    · refine Fin.addCases (fun t => ?_) (fun t => ?_)
      · simpa [position, Net.parallel, row, addCases_empty, -Fin.natAdd_eq_addNat] using left.2 t
      · simpa [position, Net.parallel, row, addCases_empty, -Fin.natAdd_eq_addNat] using right.2 t

private def renameAddress (C : Net n m) (i : Fin r) (base : Nat) (wire : Fin (r*n) → Nat)
    (a : Nat) : Nat :=
  if input : a < n then wire (address i ⟨a,input⟩)
  else if localGate : a-n < C.size then base+(position r C i ⟨a-n,localGate⟩).val else 0

/-- Reuse the original reader on one copy, translating just the addresses
requested by the caller. The fan-in bound is independent of the copy count. -/
def Indexed.parallel {C : Net n m} (x : Indexed C A) (r : Nat) : Indexed (C.parallel r) A where
  read base wire j :=
    let (i,t) := decode r C j
    (x.read n Fin.val t).mapSources (renameAddress C i base wire)
  correct base wire j := by
    let i := (decode r C j).1
    let t := (decode r C j).2
    let f := renameAddress C i base wire
    have inputs (v : Fin n) : f v.val = wire (address i v) := by
      simp [f, renameAddress, v.isLt]
    have gates (v : Fin C.size) : f (n+v.val) = base+(position r C i v).val := by
      simp [f, renameAddress, v.isLt, Nat.add_sub_cancel_left, Nat.not_lt_of_ge (Nat.le_add_right n v.val)]
    change (x.read n Fin.val t).mapSources f = _
    rw [x.correct]
    exact ((lift_rows C i n base Fin.val wire f inputs gates).2 t).trans
      (congrArg (row (C.parallel r) base wire) (position_decode r C j))
  bounded _ _ j := x.bounded n Fin.val (decode r C j).2

/-- Heads may use different scoring functions while sharing their input. -/
def Indexed.bundle {n m A : Nat} : {r : Nat} → (f : Fin r → Net n m) →
    (∀ i, Indexed (f i) A) → Indexed (Net.bundle f) A
  | 0, _, _ => .wires _
  | _+1, f, ix => ((ix 0).fork (Indexed.bundle (fun j => f j.succ) (fun j => ix j.succ))).seq (.wires _)

end Threshold.Layout
