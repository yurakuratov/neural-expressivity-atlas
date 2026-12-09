import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AttentionScores
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatSumCircuit
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ParallelCircuit

/-! The normalizing constants in Definition 8. Rows contain scores for a
fixed query and all keys. Each row has one Definition 15 float sum. -/
namespace SharedDNF.AttentionNormalization
open Embedding (address block offset token)
open FloatAccumulator (width pack)
open Threshold (Net)

def scoreRow (score : Word (width s) → Word (width s) → Word (width s))
    (h : Word (n * width s)) (i : Fin n) : Word (n * width s) := fun u =>
  score (token h i) (token h (block u)) (offset u)

def rowSums (n s : Nat) : Net ((n*n) * width s) (n * width s) :=
  let arrange : Fin (n * (n * width s)) → Fin ((n*n) * width s) := fun u =>
    AttentionScores.scoreBit (block u) (block (offset u)) (offset (offset u))
  .seq (.wires arrange) ((FloatSumCircuit.circuit n s).parallel n)

def matrixRow (matrix : Word ((n*n) * p)) (i : Fin n) : Word (n*p) := fun u =>
  matrix (AttentionScores.scoreBit i (block u) (offset u))

theorem rowSums_eval (matrix : Word ((n*n) * width s)) (i : Fin n) :
    token ((rowSums n s).eval matrix) i = pack s (FloatSumCircuit.sumSpec (matrixRow matrix i)) := by
  simp only [rowSums, Net.eval, Net.parallel_eval, FloatSumCircuit.correct]
  apply congrArg (fun x => pack s (FloatSumCircuit.sumSpec x))
  funext u
  simp [token, matrixRow]

theorem rowSums_cost (n s : Nat) : (rowSums n s).depth = (FloatSumCircuit.circuit n s).depth ∧
    (rowSums n s).size = n * (FloatSumCircuit.circuit n s).size := by
  simp [rowSums, Net.size, Net.depth, Net.parallel_cost]

def circuit (n s : Nat) (score : Word (width s) → Word (width s) → Word (width s)) :
    Net (n * width s) (n * width s) :=
  .seq (.ofDNF (AttentionScores.circuit n score)) (rowSums n s)

theorem correct (score : Word (width s) → Word (width s) → Word (width s))
    (h : Word (n * width s)) (i : Fin n) :
    token ((circuit n s score).eval h) i =
      pack s (FloatSumCircuit.sumSpec (scoreRow score h i)) := by
  simp only [circuit, Net.eval, Net.ofDNF_correct, rowSums_eval]
  apply congrArg (fun x => pack s (FloatSumCircuit.sumSpec x))
  funext u
  simp only [matrixRow, AttentionScores.eval_score, scoreRow]

theorem depth_bound (n s : Nat) (score : Word (width s) → Word (width s) → Word (width s)) :
    (circuit n s score).depth ≤ 23 := by
  simp only [circuit, Net.depth, Net.ofDNF_depth, (rowSums_cost ..).1]
  have := (FloatSumCircuit.cost n s).1
  omega

theorem poly_size (score : Word (width s) → Word (width s) → Word (width s))
    (hp : width s ≤ c*n.log2) :
    (circuit n s score).size ≤ n*n*(3*(c*n) + n^(c+c)) + n*FloatSumCircuit.polynomialBound c n := by
  simp only [circuit, Net.size, Net.ofDNF_size, (rowSums_cost ..).2]
  exact Nat.add_le_add (AttentionScores.poly_size score hp hp)
    (Nat.mul_le_mul_left n (FloatSumCircuit.poly_size (Nat.le_refl n) hp))

#print axioms correct
#print axioms depth_bound
#print axioms poly_size
end SharedDNF.AttentionNormalization
