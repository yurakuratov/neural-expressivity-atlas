import Core.Word

namespace BinaryWord
open SharedDNF (Word)

def bits (w v : Nat) : Word w := fun i => v.testBit i

/-- Read a little-endian bit string as an unsigned integer. -/
def value : {w : Nat} → Word w → Nat
  | 0, _ => 0
  | _ + 1, x => 2 * value (fun i => x i.succ) + (x 0).toNat

theorem value_lt (x : Word w) : value x < 2 ^ w := by
  induction w with
  | zero => exact Nat.zero_lt_one
  | succ w ih =>
    have := ih (fun i => x i.succ)
    have := (x 0).toNat_le
    rw [value, Nat.pow_succ]
    omega

theorem bits_value (x : Word w) : bits w (value x) = x := by
  induction w with
  | zero => exact funext fun i => i.elim0
  | succ w ih =>
    funext i
    have low : (x 0).toNat < 2 ^ 1 := by have := (x 0).toNat_le; omega
    change (2 ^ 1 * value (fun j => x j.succ) + (x 0).toNat).testBit i = _
    rw [Nat.testBit_two_pow_mul_add _ low]
    refine Fin.cases ?_ (fun j => ?_) i
    · cases h : x 0 <;> simp
    · simpa [bits, Fin.val_succ] using congrFun (ih (fun j => x j.succ)) j

theorem value_bits (w v : Nat) : value (bits w v) = v % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < w
  · have := congrFun (bits_value (bits w v)) ⟨i, h⟩
    simpa [bits, Nat.testBit_mod_two_pow, h] using this
  · have hlt := Nat.lt_of_lt_of_le (value_lt (bits w v)) (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i))
    simp [Nat.testBit_lt_two_pow hlt, Nat.testBit_mod_two_pow, h]

end BinaryWord
