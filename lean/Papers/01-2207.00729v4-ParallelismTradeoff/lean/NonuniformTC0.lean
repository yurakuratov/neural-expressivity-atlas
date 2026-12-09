import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.Transformer

/-! Circuit families for functions with multiple output bits (§5, footnote 14).
The family index is the token count. A fixed positive input width per token
changes bit length by a constant factor. -/
namespace Threshold
open SharedDNF (Word)

inductive Polynomial : (Nat → Nat) → Prop where
  | constant (a : Nat) : Polynomial (fun _ => a)
  | variable : Polynomial id
  | plus : Polynomial f → Polynomial g → Polynomial (fun n => f n + g n)
  | times : Polynomial f → Polynomial g → Polynomial (fun n => f n * g n)
  | power : Polynomial f → (d : Nat) → Polynomial (fun n => f n ^ d)

/-- A fixed polynomial is bounded at every length by a power of n+2. -/
theorem Polynomial.power_bound (h : Polynomial f) : ∃ D, ∀ n, f n ≤ (n+2)^D := by
  induction h with
  | constant v =>
    exact ⟨v,fun n => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) v)⟩
  | «variable» => exact ⟨1,fun n => by simp⟩
  | plus _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨max a b + 1,fun n => ?_⟩
    have x := Nat.le_trans (ha n) (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_max_left a b))
    have y := Nat.le_trans (hb n) (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_max_right a b))
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.add_le_add x y) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  | times _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,fun n => by rw [Nat.pow_add]; exact Nat.mul_le_mul (ha n) (hb n)⟩
  | power _ d ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a*d,fun n => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (ha n) d⟩

theorem Polynomial.log_bound (h : Polynomial f) :
    ∃ A, ∀ n, (f n).log2 ≤ A*(n.log2+2) := by
  obtain ⟨A,bound⟩ := h.power_bound
  refine ⟨A,fun n => ?_⟩
  have pow : n+2 ≤ 2^(n.log2+2) := by
    have low := Nat.lt_log2_self (n := n)
    rw [Nat.pow_succ]; omega
  have cap : f n ≤ 2^(A*(n.log2+2)) := calc
    _ ≤ (n+2)^A := bound n
    _ ≤ (2^(n.log2+2))^A := Nat.pow_le_pow_left pow A
    _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm]
  by_cases z : f n=0
  · simp [z]
  · have pos := Nat.two_pow_pos (A*(n.log2+2))
    exact Nat.le_of_lt_succ ((Nat.log2_lt z).2 (by rw [Nat.pow_succ]; omega))

def NonuniformTC0 {inputs outputs : Nat → Nat}
    (f : (n : Nat) → Word (inputs n) → Word (outputs n)) : Prop :=
  ∃ C : (n : Nat) → Net (inputs n) (outputs n),
    (∀ n x, (C n).eval x = f n x) ∧
    (∃ P, Polynomial P ∧ ∀ n, (C n).size ≤ P n) ∧
    ∃ D, ∀ n, (C n).depth ≤ D

end Threshold

namespace SharedDNF.Transformer
open Threshold (Polynomial NonuniformTC0)
open FloatAccumulator (width)
open AttentionHead (Arithmetic)

theorem sizeBound_polynomial (k K d c : Nat) : Polynomial (sizeBound k K d c) := by
  have N : Polynomial (fun n => n) := .variable
  have one : Polynomial (fun n => n+1) := .plus N (.constant 1)
  have P : Polynomial (fun n => c*n) := .times (.constant c) N
  have T : Polynomial (fun n => (n+1)^c) := .power one c
  have W : Polynomial (fun n => c*n + 2*(n+1)^c + n + 2) :=
    .plus (.plus (.plus P (.times (.constant 2) T)) N) (.constant 2)
  have M : Polynomial (fun n => n*(2*(n+1))+1) :=
    .plus (.times N (.times (.constant 2) one)) (.constant 1)
  have adder : Polynomial (fun n => IntegerAdder.gateCount
      (c*n + 2*(n+1)^c + n + 2) (n+1) (n*(2*(n+1))+1)) :=
    .plus (.plus (.plus (.plus (.times (.constant 3) (.times W M)) (.times W (.times M M)))
      (.times W W)) (.times (.constant 4) W)) (.times (.constant 5) (.times W one))
  have sum : Polynomial (FloatSumCircuit.polynomialBound c) :=
    .plus (.times (.constant 2) (.plus (.plus (.times N (.plus (.plus P T) W))
      (.plus (.constant 1) adder)) (.plus (.plus (.times (.constant 2) W) (.times P W)) P)))
      (.plus (.constant 1) (.times (.constant 3) P))
  have lookup (A : Nat) : Polynomial (tableBound A c) :=
    .plus (.plus (.times (.constant A) P) (.power one (A*c))) P
  have head : Polynomial (headBound c) :=
    .plus (.plus (.times (.times N N) (.plus (.times (.constant 3) P) (.power N (c+c))))
      (.times (.times N N) (lookup 3))) (.times (.constant 2) (.times N sum))
  have layer : Polynomial (layerBound K c) := .plus (.times (.constant K) head) (.times N (lookup (K+1)))
  exact .plus (.times N (.plus (.constant (k+2^k)) P)) (.times (.constant d) layer)

private def prefixBound (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => max (prefixBound f m) (f m)

private theorem le_prefix (f : Nat → Nat) (h : i < m) : f i ≤ prefixBound f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prefixBound]
    by_cases last : i = m
    · subst i; exact Nat.le_max_right ..
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)

/-- Corollary 1.1. Precision need only be logarithmic from a cutoff onward.
The finite prefix is absorbed into a constant in both resource bounds. -/
theorem corollary_one_one (s : Nat → Nat)
    (φ : (n : Nat) → Word k → Nat → Word (width (s n)))
    (op : (n : Nat) → Arithmetic (width (s n)))
    (layers : (n : Nat) → List (Layer (s n)))
    (hp : ∃ c start, ∀ n, start ≤ n → width (s n) ≤ c * n.log2)
    (hD : ∀ n, (layers n).length ≤ d) (hK : ∀ n L, L ∈ layers n → L.heads ≤ K) :
    NonuniformTC0 (inputs := fun n => n*k) (outputs := fun n => n*width (s n))
      (fun n x => run (op n) (layers n) (embedded (φ n) x)) := by
  obtain ⟨c, start, hp⟩ := hp
  let C := fun n => circuit n (φ n) (op n) (layers n)
  let smallSize := prefixBound (fun n => (C n).size) start
  let smallDepth := prefixBound (fun n => (C n).depth) start
  refine ⟨C, fun n x => correct (φ n) (op n) (layers n) x, ⟨fun n => smallSize + sizeBound k K d c n,
    .plus (.constant _) (sizeBound_polynomial ..), ?_⟩, ⟨max smallDepth (3+49*d), ?_⟩⟩
  · intro n
    by_cases h : n < start
    · exact Nat.le_trans (le_prefix (fun t => (C t).size) h) (Nat.le_add_right smallSize _)
    · have sim := theorem_one (φ n) (op n) (layers n) (hp n (by omega)) (hK n)
      have bound := Nat.mul_le_mul_right (layerBound K c n) (hD n)
      have actual : (C n).size ≤ sizeBound k K (layers n).length c n := sim.2.1
      exact Nat.le_trans actual (Nat.le_trans (Nat.add_le_add_left bound _)
        (Nat.le_add_left (sizeBound k K d c n) smallSize))
  · intro n
    by_cases h : n < start
    · exact Nat.le_trans (le_prefix (fun t => (C t).depth) h) (Nat.le_max_left ..)
    · have sim := theorem_one (φ n) (op n) (layers n) (hp n (by omega)) (hK n)
      have sum := (FloatSumCircuit.cost n (s n)).1
      have per : 9+2*(FloatSumCircuit.circuit n (s n)).depth ≤ 49 := by omega
      exact Nat.le_trans sim.2.2 (Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul per (hD n)) 3) (Nat.le_max_right ..))

#print axioms sizeBound_polynomial
#print axioms corollary_one_one
end SharedDNF.Transformer
