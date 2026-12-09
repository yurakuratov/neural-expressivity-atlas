import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IntegerAdder
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedLayout

/-! Direct addresses for every gate and wire of the radix-column counting
stage of the iterated integer adder (Appendix A, Lemma 5). -/
namespace IntegerAdder
open Threshold Threshold.Layout
open SharedDNF.Embedding (address block offset)
open SharedDNF.UniformDNF (Schedule)

private def boundRow (n k : Nat) (dir : Direction) (u : Fin (d*M)) : Row :=
  ⟨dir, (offset u).val, n*(2^k-1), fun j => (columnSource (block u) j).val⟩

private def matchRow (base bankSize i : Nat) : Row :=
  ⟨.atLeast, 2, 2, fun j => if j.val = 0 then base+i else base+bankSize+i⟩

/-- All three banks have the same number of gates. The two inequalities
refer directly to the original bits; the equality gate reads those two flags. -/
def countsRow (n d k M : Nat) : Fin (counts n d k M).size → Row :=
  Fin.addCases (Fin.addCases (boundRow n k .atLeast) (boundRow n k .atMost))
    (fun u => matchRow (n*(d*k)+1) (d*M) u.val)

theorem countsRow_correct (n d k M : Nat) (j : Fin (counts n d k M).size) :
    countsRow n d k M j = netRow (counts n d k M) j := by
  let base := n*(d*k)+1
  have flag (dir : Direction) (u : Fin (d*M)) :
      boundRow n k dir u = Row.ofGate (⟨dir, (offset u).val, columnWires n k (block u)⟩ : Gate _) Fin.val := by
    rw [columnWires_indexed, ofFn_row]
    rfl
  refine Fin.addCases (fun f => ?_) (fun u => ?_) j
  · exact Fin.addCases (fun i => by simpa [countsRow, netRow, counts, row] using flag .atLeast i)
      (fun i => by simpa [countsRow, netRow, counts, row] using flag .atMost i) f
  · simp only [countsRow, netRow, counts, row, Fin.addCases_right, output]
    unfold matchRow Row.ofGate Gate.andGate
    congr 1
    funext v
    refine Fin.cases ?_ (fun l => ?_) v
    · simp
    · have eq : l = 0 := Fin.ext (by omega)
      subst l; simp [Net.size, Nat.add_assoc, -Fin.natAdd_eq_addNat]

def countsStream (n d k M : Nat) :=
  let C := counts n d k M
  let inputs := n*(d*k)
  stream inputs C.size (max 2 (n*(2^k-1))) (inputs+1+C.size) (countsRow n d k M)

theorem countsStream_correct (n d k M : Nat) :
    (countsStream n d k M).trace = Prefix.encode (compile (counts n d k M)) := by
  have eq := funext (countsRow_correct n d k M)
  unfold countsStream
  rw [eq]
  apply stream_correct _ _ (by omega)
  rw [← eq]
  intro j
  refine Fin.addCases (fun f => ?_) (fun u => ?_) j
  · exact Fin.addCases (fun i => by simp [countsRow, boundRow]; omega)
      (fun i => by simp [countsRow, boundRow]; omega) f
  · simp [countsRow, matchRow]; omega

/-- At the adder's radix k = floor(log₂ n)+1, all layout dimensions are
bounded by a polynomial in the number of summands and digit columns. -/
def columnEnvelope (n d : Nat) := 16*(n+d+2)^3

theorem column_clock (n d : Nat) :
    let k := n.log2+1
    let M := n*2^k+1
    let size := (counts n d k M).size
    streamTicks (n*(d*k)) size (max 2 (n*(2^k-1))) (n*(d*k)+1+size) <
      2^(3*((columnEnvelope n d+1).log2+1)+3) := by
  let v := n+d+2
  let k := n.log2+1
  let M := n*2^k+1
  have hv : 2 ≤ v := by dsimp [v]; omega
  have hn : n ≤ v := by dsimp [v]; omega
  have hd : d ≤ v := by dsimp [v]; omega
  have hk : k ≤ v := by have := Nat.log2_le_self n; dsimp [k,v]; omega
  have rad : 2^k ≤ 2*v := by
    have small : 2^n.log2 ≤ n+1 := by
      by_cases h : n = 0
      · simp [h]
      · exact Nat.le_succ_of_le (Nat.log2_self_le h)
    dsimp [k]; rw [Nat.pow_succ]; omega
  have vv : v ≤ v*v := by simpa using Nat.mul_le_mul_left v (show 1 ≤ v by omega)
  have vvv := Nat.mul_le_mul_right v vv
  have hm : M ≤ 3*(v*v) := by
    have h := Nat.mul_le_mul hn rad
    rw [Nat.mul_left_comm v 2] at h
    dsimp [M]; omega
  have bank := Nat.mul_le_mul hd hm
  rw [Nat.mul_left_comm v 3] at bank
  have inp := Nat.mul_le_mul hn (Nat.mul_le_mul hd hk)
  have ar := Nat.mul_le_mul_left n (Nat.sub_le (2^k) 1)
  change streamTicks (n*(d*k)) ((counts n d k M).size) (max 2 (n*(2^k-1)))
      (n*(d*k)+1+(counts n d k M).size) < _
  apply stream_clock_fits
  all_goals change _ ≤ 16*v^3
  all_goals simp only [counts, Net.size, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] at *
  all_goals dsimp only [M] at hm
  all_goals omega

#print axioms column_clock
#print axioms countsStream_correct
end IntegerAdder
