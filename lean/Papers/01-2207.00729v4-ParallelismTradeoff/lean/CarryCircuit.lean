import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.Embedding
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IteratedAddition
import Core.ThresholdCircuit

/-! A two-layer, unweighted threshold circuit for all carries of the grouped
integer adder. Its inputs are the generate and propagate bits of each column. -/
namespace IteratedAddition
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset)
open Threshold (Gate Net)

def flags (n B : Nat) (a : Nat → Nat) : Word (n + n) := fun i =>
  Fin.addCases (fun j => decide (B ≤ a j)) (fun j => decide (B ≤ a j + 1)) i

/-- Slot zero reads the generate bit at i. The remaining slots read the
propagate bits for the strictly intermediate columns, in order. -/
def carrySource (i t : Fin n) (j : Fin (t.val-i.val)) : Fin (n+n) :=
  if j.val = 0 then Fin.castAdd n i
  else Fin.natAdd n ⟨i.val+j.val, by have := j.isLt; have := t.isLt; omega⟩

def carryTerm (i t : Fin n) : Gate (n+n) :=
  if i.val < t.val then Gate.andGate (List.ofFn (carrySource i t)) else Gate.orGate []

def carryCircuit (n : Nat) : Net (n + n) n :=
  .seq (.bank fun u : Fin (n * n) => carryTerm (offset u) (block u))
    (.bank fun t => Gate.orGate (List.ofFn (address t)))

private theorem evalTerm (a : Nat → Nat) (i t : Fin n) :
    (carryTerm i t).eval (flags n B a) = true ↔
    i.val < t.val ∧ B ≤ a i ∧ ∀ j : Fin n, i.val < j.val → j.val < t.val → B ≤ a j + 1 := by
  by_cases hit : i.val < t.val
  · simp only [carryTerm, hit, ite_true, Gate.eval_andGate, List.all_eq_true, List.mem_ofFn,
      true_and]
    constructor
    · intro h
      have gen := h (carrySource i t ⟨0,by omega⟩) ⟨⟨0,by omega⟩,rfl⟩
      refine ⟨by simpa [carrySource, flags] using gen, fun j lo hi => ?_⟩
      let slot : Fin (t.val-i.val) := ⟨j.val-i.val, by omega⟩
      have ne : slot.val ≠ 0 := by dsimp [slot]; omega
      have eq : carrySource i t slot = Fin.natAdd n j := by
        simp only [carrySource, ne, ite_false]
        exact congrArg (Fin.natAdd n) (Fin.ext (by dsimp [slot]; omega))
      have prop := h (Fin.natAdd n j) ⟨slot,eq⟩
      simpa only [flags, Fin.addCases_right, decide_eq_true_eq] using prop
    · rintro ⟨gen,prop⟩ _ ⟨j,rfl⟩
      by_cases lo : j.val = 0
      · simpa [carrySource, lo, flags] using gen
      · simp only [carrySource, lo, ite_false, flags, Fin.addCases_right, decide_eq_true_eq]
        have bound : i.val+j.val < t.val := by have := j.isLt; omega
        exact prop ⟨_, Nat.lt_trans bound t.isLt⟩ (by change i.val < i.val+j.val; omega) bound
  · simp [carryTerm, hit]

theorem carryCircuit_correct (a : Nat → Nat) (t : Fin n) :
    (carryCircuit n).eval (flags n B a) t = decide (Carry B a t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [carryCircuit, Net.eval, Gate.eval_orGate, List.any_eq_true, List.mem_ofFn,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    simp only [SharedDNF.Embedding.offset_address, SharedDNF.Embedding.block_address,
      evalTerm] at h
    exact ⟨⟨i.val, h.1⟩, h.2.1, fun j hj =>
      h.2.2 ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ hj j.isLt⟩
  · rintro ⟨i, gen, prop⟩
    let u : Fin n := ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩
    refine ⟨address t u, ⟨u, rfl⟩, ?_⟩
    simp only [SharedDNF.Embedding.offset_address, SharedDNF.Embedding.block_address, evalTerm]
    exact ⟨i.isLt, gen, fun j h1 h2 => prop ⟨j.val, h2⟩ h1⟩

theorem carryCircuit_cost (n : Nat) :
    (carryCircuit n).size = n * n + n ∧ (carryCircuit n).depth = 2 := ⟨rfl, rfl⟩

#print axioms carryCircuit_correct
#print axioms carryCircuit_cost
end IteratedAddition
