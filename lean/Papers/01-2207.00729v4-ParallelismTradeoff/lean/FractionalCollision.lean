import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalProfile
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CircuitAdvice

/-! A pair of depth-one threshold circuits with opposed outputs and identical
first-layer observations at the final token under exact saturated attention. -/
namespace Threshold.FractionalAttention.Profile
open Prefix

def leftCircuit : Circuit 7 8 :=
  Circuit.inputs.snoc ⟨.atLeast,1,[1,3,4,6]⟩ (by decide)
def rightCircuit : Circuit 7 8 :=
  Circuit.inputs.snoc ⟨.atLeast,1,[2,1,5,6]⟩ (by decide)
def assignmentBits : SharedDNF.Word 7 := fun j => j.val==2
def leftWord := cvp leftCircuit assignmentBits
def rightWord := cvp rightCircuit assignmentBits

private def leftSites : Token → List Nat
  | .input => [1, 2, 3, 4, 5, 6, 7]
  | .dir .atLeast => [8]
  | .dir .atMost => []
  | .one => [9, 14, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 33]
  | .zero => [10, 11, 12, 31, 32, 34, 35, 36, 37]
  | .arg => [13, 15, 19, 24]

private def rightSites : Token → List Nat
  | .one => [9, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 33]
  | .arg => [13, 16, 18, 24]
  | s => leftSites s

private theorem left_sites (s : Token) : sites leftWord s=leftSites s := by
  cases s with
  | dir d => cases d <;> rfl
  | _ => rfl

private theorem right_sites (s : Token) : sites rightWord s=rightSites s := by
  cases s with
  | dir d => cases d <;> rfl
  | _ => rfl

theorem witness_profile : Same leftWord rightWord := by
  intro s
  rw [left_sites,right_sites]
  cases s with
  | dir d => cases d <;> rfl
  | _ => rfl

theorem witness_outputs :
    levels leftCircuit (Fin.last 7)=1 ∧ levels rightCircuit (Fin.last 7)=1 ∧
    eval leftCircuit assignmentBits (Fin.last 7)=false ∧ eval rightCircuit assignmentBits (Fin.last 7)=true := by
  simp only [leftCircuit,rightCircuit,levels,eval,appendValue,Fin.lastCases_last]
  decide

/-- Each head may choose its query from the entire local embedding (length,
position, symbol). Values are linear in the one-hot token and its position.
Numerators use common denominators at fixed length. The readout can inspect
the exact numerator and winner count of every coordinate separately. -/
structure Layer (heads keys values : Nat) (α : Type) where
  head : Fin heads → Nat → Nat → Token → Head Int keys
  posStep : Fin heads → Nat → Int
  valueBase : Fin heads → Fin values → Nat → Token → Int
  valueStep : Fin heads → Fin values → Nat → Int
  pool : Nat → Nat → Token → (Fin heads → Fin values → Int × Nat) → α

noncomputable def Layer.atToken (layer : Layer h k v α) (w : List Token) (i : Nat) (s : Token) : α :=
  let N := w.length
  layer.pool N i s fun a f => readHead
    (FractionalAttention.score (layer.head a N i s) (layer.posStep a N))
    (layer.valueBase a f N) (layer.valueStep a f N) w

/-- At equal local embeddings, an entire layer has the same hidden state
on words with equal per-symbol profiles. Pooling may be any function. -/
theorem Layer.atToken_same (layer : Layer h k v α) (len : u.length=v'.length)
    (same : Same u v') (i : Nat) (s : Token) :
    layer.atToken u i s=layer.atToken v' i s := by
  unfold Layer.atToken
  dsimp only
  rw [len]
  congr 1
  funext a f
  exact readHead_same (fun _ _ _ => Int.le_trans) (score_order _ _) same _ _

noncomputable def Layer.readLast (layer : Layer h k v α) (w : List Token) :=
  w.getLast?.map (layer.atToken w w.length)

theorem last_collision (layer : Layer h k v α) : layer.readLast leftWord=layer.readLast rightWord := by
  have len : leftWord.length=rightWord.length := by decide
  have token : leftWord.getLast?=rightWord.getLast? := by decide
  unfold Layer.readLast
  rw [token,len]
  exact congrArg (fun f => rightWord.getLast?.map f) (funext (layer.atToken_same len witness_profile _))

theorem no_one_layer (layer : Layer h k v Bool) : ¬ SolvesCVP 1 layer.readLast := by
  intro all
  obtain ⟨dl,dr,left,right⟩ := witness_outputs
  have atLeft := all leftCircuit assignmentBits (Nat.le_of_eq dl)
  have atRight := all rightCircuit assignmentBits (Nat.le_of_eq dr)
  change layer.readLast leftWord=_ at atLeft
  change layer.readLast rightWord=_ at atRight
  rw [last_collision,atRight,left,right] at atLeft
  contradiction

#print axioms witness_profile
#print axioms witness_outputs
#print axioms Layer.atToken_same
#print axioms no_one_layer
end Threshold.FractionalAttention.Profile
