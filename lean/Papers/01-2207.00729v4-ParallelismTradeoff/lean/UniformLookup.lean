import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedSelection
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.Embedding
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdStream

/-! Gate addresses for parallel Lemma 1 lookups, used for embeddings,
per-pair attention, normalization operands and the final activations (§6). -/
namespace Threshold.Layout
open SharedDNF (Word wordAt Literal literalFor)
open SharedDNF.Embedding (address block offset positionLiteral)

def literalRow (base : Nat) (wire : Fin (r*k) → Nat) (t : Fin (r*2^k)) : Row :=
  ⟨.atLeast, k, k, fun b =>
    let i := address (block t) b
    if wordAt k (offset t).val b then wire i else base+i.val⟩

/-- The bit subroutine receives the binary row number, its one-based
position and output index. It is invoked only when selecting OR arguments. -/
def lookupRow (r k p base : Nat) (wire : Fin (r*k) → Nat) (query : Nat → Nat → Nat → Bool) :
    Fin ((0+r*k)+(r*2^k+r*p)) → Row :=
  Fin.addCases (Fin.addCases Fin.elim0 (fun i => ⟨.atMost, 0, 1, fun _ => wire i⟩))
    (Fin.addCases (literalRow base wire)
      (fun u => Row.selected (2^k) (fun t => query t ((block u).val+1) (offset u).val)
        (fun t => base+r*k + (2^k*(block u).val + t))))

private theorem term_row (φ : Word k → Nat → Word p) (base : Nat) (wire : Fin (r*k) → Nat)
    (t : Fin (r*2^k)) :
    let C := SharedDNF.Embedding.circuit r φ
    let a := Gate.andGate ((C.termInputs t).map Net.literalPort)
    let ports := Fin.addCases wire (fun j : Fin (r*k) => base+j.val)
    literalRow base wire t = Row.ofGate a ports := by
  dsimp only
  refine Row.eq_of_fields ?_ ?_ ?_ ?_
  · rfl
  · simp [Gate.andGate, SharedDNF.Embedding.circuit, SharedDNF.compileRows, Row.ofGate, literalRow]
  · simp [Gate.andGate, SharedDNF.Embedding.circuit, SharedDNF.compileRows, Row.ofGate, literalRow]
  · intro v u same
    simp only [literalRow, Row.ofGate, Gate.andGate, SharedDNF.Embedding.circuit, SharedDNF.compileRows,
      List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    let b : Fin k := ⟨u.val, by simpa [SharedDNF.Embedding.circuit, SharedDNF.compileRows,
      Row.ofGate, Gate.andGate] using u.isLt⟩
    have eq : v = b := Fin.ext same
    subst v
    cases h : wordAt k (offset t).val b <;>
      simp [literalFor, h, positionLiteral, Net.literalPort, b, -Fin.natAdd_eq_addNat] at *

theorem lookupRow_correct (φ : Word k → Nat → Word p) (base : Nat) (wire : Fin (r*k) → Nat)
    (query : Nat → Nat → Nat → Bool)
    (hq : ∀ (t : Fin (2^k)) (i : Fin r) (j : Fin p), query t.val (i.val+1) j.val = φ (wordAt k t.val) (i.val+1) j)
    (j : Fin (Net.ofDNF (SharedDNF.Embedding.circuit r φ)).size) :
    lookupRow r k p base wire query j = row (Net.ofDNF (SharedDNF.Embedding.circuit r φ)) base wire j := by
  refine Fin.addCases (m := 0+r*k) (n := r*2^k+r*p) (fun u => ?_) (fun u => ?_) j
  · refine Fin.addCases (m := 0) (n := r*k) (fun e => e.elim0) (fun i => ?_) u
    simp only [lookupRow, Net.ofDNF, row, Net.size, SharedDNF.Embedding.circuit,
      Fin.addCases_left, Fin.addCases_right]
    refine Row.eq_of_fields rfl rfl rfl ?_
    intro _ v _
    have zero : v.val = 0 := by have := v.isLt; change _ < 1 at this; omega
    simp [Row.ofGate, Gate.notGate]
  · refine Fin.addCases (m := r*2^k) (n := r*p) (fun t => ?_) (fun o => ?_) u
    · simpa only [lookupRow, Net.ofDNF, row, output, Net.size, SharedDNF.Embedding.circuit,
        Fin.addCases_left, Fin.addCases_right, Nat.add_zero, Function.comp_def, id] using term_row φ base wire t
    · simp only [lookupRow, Net.ofDNF, row, output, Net.size, SharedDNF.Embedding.circuit,
        Fin.addCases_right, Nat.add_zero, Nat.zero_add]
      have pred : (fun t : Fin (2^k) => query t.val ((block o).val+1) (offset o).val) =
          (fun t => φ (wordAt k t.val) ((block o).val+1) (offset o)) :=
        funext fun t => hq t _ _
      have sel := selected_ofGate (b := 2^k) (keep := fun t => query t ((block o).val+1) (offset o).val)
        (address (block o)) (fun t => base+r*k + (2^k*(block o).val + t))
        (fun i => base+r*k + i.val) (fun _ => rfl)
      rw [pred] at sel
      exact sel

theorem lookupRow_arity (r k p base : Nat) (wire : Fin (r*k) → Nat) (query : Nat → Nat → Nat → Bool)
    (j : Fin ((0+r*k)+(r*2^k+r*p))) :
    (lookupRow r k p base wire query j).arity ≤ max 1 (max k (2^k)) := by
  refine Fin.addCases (m := 0+r*k) (n := r*2^k+r*p) (fun u => ?_) (fun u => ?_) j
  · refine Fin.addCases (m := 0) (n := r*k) (fun e => e.elim0) (fun i => ?_) u
    simp only [lookupRow, Fin.addCases_left, Fin.addCases_right]
    omega
  · refine Fin.addCases (m := r*2^k) (n := r*p) (fun t => ?_) (fun o => ?_) u
    · simp only [lookupRow, literalRow, Fin.addCases_left, Fin.addCases_right]
      omega
    · simp only [lookupRow, Fin.addCases_right, Row.selected]
      exact Nat.le_trans (scan_registers _ _ _).1 (by omega)

/-- The indexed writer emits the actual parallel lookup circuit using only
the supplied bit query to choose the arguments of each output gate. -/
theorem lookupStream_correct (r : Nat) (φ : Word k → Nat → Word p)
    (query : Nat → Nat → Nat → Bool)
    (hq : ∀ (t : Fin (2^k)) (i : Fin r) (j : Fin p),
      query t.val (i.val+1) j.val = φ (wordAt k t.val) (i.val+1) j) :
    let C := Net.ofDNF (SharedDNF.Embedding.circuit r φ)
    let A := max 1 (max k (2^k))
    let rows := lookupRow r k p (r*k+1) Fin.val query
    (stream (r*k) C.size A (r*k+1+C.size) rows).trace = Prefix.encode (compile C) := by
  dsimp only
  have eq : lookupRow r k p (r*k+1) Fin.val query = netRow (Net.ofDNF (SharedDNF.Embedding.circuit r φ)) :=
    funext (lookupRow_correct φ (r*k+1) Fin.val query hq)
  rw [eq]
  apply stream_correct _ _ (by omega)
  rw [← eq]
  intro j
  exact lookupRow_arity ..

#print axioms lookupStream_correct
#print axioms lookupRow_correct
end Threshold.Layout
