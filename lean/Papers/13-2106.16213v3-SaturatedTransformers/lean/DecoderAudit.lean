import Core.LegacyRat
import Papers.«13-2106.16213v3-SaturatedTransformers».lean.SaturatedMajority

namespace Saturated
open Std.Internal

/-- Theorem 1 assigns every zero token rational zero, independent of its prime.
Both words therefore give the same first-position residual and attention value. -/
theorem prime_decoder_collision :
    ((Std.Internal.mkRat 0 1, Std.Internal.mkRat 0 1 / Std.Internal.mkRat 1 1) =
     (Std.Internal.mkRat 0 1, (Std.Internal.mkRat 0 1 + Std.Internal.mkRat 0 1) / Std.Internal.mkRat 2 1)) := by decide

/-- A selected prime also enters the divisor for an unrelated reason: for word 01
the printed prime encoding gives (0 + 1/3)/2, whose denominator includes p₁. -/
theorem false_prime_in_average :
    (Std.Internal.mkRat 1 3 / Std.Internal.mkRat 2 1).den = 6 ∧ 2 ∣ (Std.Internal.mkRat 1 3 / Std.Internal.mkRat 2 1).den := by decide

/-- Appendix, binary word 01 in little-endian order: its integer is 2,
but the reduced numerator of its rational average 2/2 is 1. -/
theorem rational_numerator_fails :
    (Std.Internal.mkRat 2 1 / Std.Internal.mkRat 2 1).num ≠ 2 := by decide

/-- At length three, word 100 gives integer 1 and reciprocal 1/4.
The printed rescaling of the reduced numerator returns 3/4. -/
theorem dyadic_rescaling_fails :
    let inv := reciprocal 3
    let u := (Std.Internal.mkRat inv.numerator inv.denominator).num
    Std.Internal.mkRat 3 4 * Std.Internal.mkRat u 1 ≠ Std.Internal.mkRat 1 1 := by
  simp only [reciprocal, show (3:Nat).log2 = 1 by
    have lo := (Nat.le_log2 (by decide : 3 ≠ 0)).2 (by decide : 2^1 ≤ 3)
    have hi := (Nat.log2_lt (by decide : 3 ≠ 0)).2 (by decide : 3 < 2^2)
    omega,Dyadic.denominator]
  decide

/-- Repair the recovery equation using the whole average, both fields, and
the actual truncated factor. This algebraic identity does not bound runtime. -/
theorem undo_dyadic_scale (n w : Nat) (hn : 0 < n) :
    ((2^(n.log2+1) / n) * w) / (2^(n.log2+1) / n) = w := by
  have pos := Nat.div_pos (Nat.le_of_lt (Nat.lt_log2_self (n := n))) hn
  rw [Nat.mul_comm, Nat.mul_div_cancel _ pos]

#print axioms prime_decoder_collision
#print axioms false_prime_in_average
#print axioms rational_numerator_fails
#print axioms dyadic_rescaling_fails
#print axioms undo_dyadic_scale
end Saturated
