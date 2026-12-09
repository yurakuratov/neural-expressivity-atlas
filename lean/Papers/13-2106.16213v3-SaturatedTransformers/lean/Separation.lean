import Papers.«13-2106.16213v3-SaturatedTransformers».lean.SaturatedMajority
import CslibFrontier.Computability.Circuit.Boolean.Majority

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace Saturated

private def negateInputs (n : Nat) : Circuit Unbounded.signature n n :=
  Circuit.pi fun i => Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not fun _ => i

private theorem negates (x : BitString n) :
    (negateInputs n).eval Unbounded.interpretation x = fun i => !x i := by
  simp [negateInputs, Circuit.eval_oneGate]

theorem strict_outside : Language.ofSlices strictMajority ∉ AC0 := by
  intro h
  apply majority_notMem_AC0
  obtain ⟨d, size, poly, circuits⟩ := ConstDepth.mem_iff.1 h
  refine ConstDepth.mem_iff.2 ⟨d+2, fun n => n + size n + 1, by fun_prop, fun n => ?_⟩
  obtain ⟨C, correct, depth, gates⟩ := circuits n
  rw [Language.slice_ofSlices] at correct
  let φ := Signature.Hom.id Unbounded.signature
  refine ⟨Unbounded.notCircuit φ (C.comp (negateInputs n)), fun x => ?_, ?_, ?_⟩
  · funext j
    rw [Unbounded.eval_notCircuit, Circuit.eval_comp, negates, correct, Language.slice_ofSlices]
    change (! strictMajority n (fun i => !x i)) = majority n x
    rw [
        strictMajority_not, Bool.not_not]
  · have dn : (negateInputs n).depth ≤ 1 := Circuit.depth_pi_le _ (fun _ => by simp)
    have hc := Circuit.depth_comp_le C (negateInputs n)
    have hnot := Unbounded.depth_notCircuit_le (φ := φ) (C.comp (negateInputs n))
    omega
  · simp [negateInputs, Circuit.size_comp]
    omega

private theorem counts_partition (xs : List Bool) :
    xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

theorem majority_language :
    Language.ofSlices (fun _ x => accepts majorityHead (List.ofFn x)) =
      Language.ofSlices strictMajority := by
  congr 1
  funext n x
  apply Bool.eq_iff_iff.mpr
  rw [one_head_strict_majority, decide_eq_true_eq, strictMajority_eq_true_iff]
  have part := counts_partition (List.ofFn x)
  rw [BitString.count_true_ofFn, List.length_ofFn] at part
  rw [BitString.count_true_ofFn]
  omega

/-- Even the single-layer binary-head subfamily of the paper's dyadic transformers
escapes AC⁰. The witness uses the shared one-head strict-majority construction.
Length zero has an empty vector of inputs and the witness rejects it. -/
theorem one_layer_not_subset_AC0 :
    ¬ {L : Language Bool | ∃ h : BinaryHead,
      L = Language.ofSlices (fun _ x => accepts h (List.ofFn x))} ⊆ AC0 := by
  intro all
  exact strict_outside (all ⟨majorityHead, majority_language.symm⟩)

#print axioms strict_outside
#print axioms majority_language
#print axioms one_layer_not_subset_AC0
end Saturated
