import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdStream
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.Transformer

namespace SharedDNF.Transformer
open Threshold (Net)
open Threshold.Layout
open Threshold.Prefix (levels focus focus_spec readCVP cvp)
open FloatAccumulator (width)
open AttentionHead (Arithmetic)

/-- Each bit of Theorem 1 as a circuit in the paper's single-output serialized
grammar. The output has at most one more gate than the §5 construction. -/
theorem serialized_theorem_one (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) (hp : width s ≤ c*n.log2) (hK : ∀ L ∈ layers, L.heads ≤ K)
    (i : Fin (n*width s)) :
    let net := circuit n φ op layers
    let p := focus (Threshold.Layout.compile net) (port net i)
    (∀ x, readCVP (cvp p.2 x) = some (run op layers (embedded φ x) i)) ∧
      p.1+1 - n*k ≤ sizeBound k K layers.length c n + 1 ∧
      levels p.2 (Fin.last p.1) ≤ 3 + (9 + 2*(FloatSumCircuit.circuit n s).depth)*layers.length := by
  let net := circuit n φ op layers
  have bounds := theorem_one φ op layers hp hK
  have covered : Covered net 0 1 :=
    ⟨covered_dnf _, covered_of_le _ (by rw [Net.ofDNF_depth]; decide)⟩
  have depth := compile_depth_of_covered net covered i
  have size : net.size ≤ sizeBound k K layers.length c n := bounds.2.1
  have cost : net.depth ≤ _ := bounds.2.2
  let p := focus (Threshold.Layout.compile net) (port net i)
  have spec (x : Word (n*k)) := focus_spec (Threshold.Layout.compile net) x (port net i)
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [Threshold.Prefix.readCVP_last]
    exact congrArg some (((spec x).1.trans (compile_eval net x i)).trans (congrFun (bounds.1 x) i))
  · change p.1+1 - n*k ≤ _
    have hs : p.1+1 ≤ max (n*k+1) (n*k+1+net.size) := (spec (fun _ => false)).2.2
    omega
  · exact Nat.le_trans (spec (fun _ => false)).2.1 (Nat.max_le.mpr ⟨by omega, Nat.le_trans depth cost⟩)

/-- The indexed writer emits a standard single-output circuit string that
the reference parser evaluates to the selected transformer output bit. -/
theorem streamed_bit (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) (i : Fin (n*width s)) (x : Word (n*k))
    (hA : 0 < A) (ha : ∀ j, (netRow (circuit n φ op layers) j).arity ≤ A) :
    let net := circuit n φ op layers
    let tokens := outputStream (n*k) net.size A (n*k+1+net.size) (port net i).val (netRow net)
    readCVP (tokens.trace ++ Threshold.Prefix.assignment x) = some (run op layers (embedded φ x) i) := by
  let net := circuit n φ op layers
  dsimp only
  rw [outputStream_correct net i ha hA]
  have result := (focus_spec (Threshold.Layout.compile net) x (port net i)).1
  exact (Threshold.Prefix.readCVP_last _ x).trans (congrArg some
    ((result.trans (compile_eval net x i)).trans (congrFun (correct φ op layers x) i)))

#print axioms streamed_bit
#print axioms serialized_theorem_one
end SharedDNF.Transformer
