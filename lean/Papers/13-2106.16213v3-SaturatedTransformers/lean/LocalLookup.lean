import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SharedDNF

namespace Saturated
open SharedDNF

/-- Lemma 2, including zero output bits. No output requires no gates. -/
theorem local_lookup (f : Word c → Word d) :
    ∃ C : Circuit c d, (∀ x, C.eval x = f x) ∧
      C.size ≤ (2^c + c + 1) * d ∧ C.DepthAtMost 3 := by
  cases d with
  | zero =>
    let C : Circuit c 0 := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    exact ⟨C, fun _ => funext fun i => i.elim0, by simp [C, Circuit.size], C.depthAtMost_three⟩
  | succ d =>
    obtain ⟨C, correct, size, depth⟩ := lemma_one f
    refine ⟨C, correct, ?_, depth⟩
    rw [size, Nat.add_mul, Nat.one_mul]
    have h := Nat.mul_le_mul_left (2^c + c) (Nat.succ_le_succ (Nat.zero_le d))
    simp only [Nat.succ_eq_add_one] at h
    omega

/-- Corollary 2.1 on encoded words. c bounds the bit width and a,b bound
the size-preserving output length, with its finite initial exceptions absorbed
in b. The polynomial is explicit and independent of the local truth tables. -/
theorem polynomial_local_lookup (c a b : Nat) (k m : Nat → Nat)
    (inputs : ∀ n, k n ≤ c * n.log2) (outputs : ∀ n, m n ≤ a * k n + b)
    (f : (n : Nat) → Word (k n) → Word (m n)) :
    ∀ n, ∃ C : Circuit (k n) (m n), (∀ x, C.eval x = f n x) ∧
      C.size ≤ ((n+1)^c + c*n + 1) * (a*(c*n) + b) ∧ C.DepthAtMost 3 := by
  intro n
  obtain ⟨C, correct, size, depth⟩ := local_lookup (f n)
  have kn := Nat.le_trans (inputs n) (Nat.mul_le_mul_left c (Nat.log2_le_self n))
  have base : 2^n.log2 ≤ n+1 := by
    cases n with
    | zero => simp [Nat.log2_zero]
    | succ n => exact Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero n)) (by omega)
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (inputs n)
  rw [Nat.mul_comm c, Nat.pow_mul] at pow
  have term := Nat.le_trans pow (Nat.pow_le_pow_left base c)
  exact ⟨C, correct, Nat.le_trans size (Nat.mul_le_mul (by omega)
    (Nat.le_trans (outputs n) (Nat.add_le_add_right (Nat.mul_le_mul_left a kn) b))), depth⟩

#print axioms local_lookup
#print axioms polynomial_local_lookup
end Saturated
