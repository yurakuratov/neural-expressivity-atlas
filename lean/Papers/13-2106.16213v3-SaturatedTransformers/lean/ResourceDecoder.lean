import Papers.«13-2106.16213v3-SaturatedTransformers».lean.DecoderAudit
import Papers.«13-2106.16213v3-SaturatedTransformers».lean.Representation
import Core.BinaryWord

namespace Saturated
open SharedDNF

/-- Nonnegative reduced numerator and denominator. -/
def fraction (p q : Nat) := (p / p.gcd q, q / p.gcd q)

theorem fraction_fields (p q : Nat) (hq : 0 < q) :
    0 < (fraction p q).2 ∧ (fraction p q).1*q = p*(fraction p q).2 := by
  let g := p.gcd q
  have a : p/g*g = p := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have b : q/g*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have pos : 0 < q/g := by
    by_cases h : q/g=0
    · rw [h,Nat.zero_mul] at b; omega
    · exact Nat.pos_of_ne_zero h
  refine ⟨pos,?_⟩
  change p/g*q = p*(q/g)
  calc
    _ = p/g*((q/g)*g) := congrArg (fun x => p/g*x) b.symm
    _ = (p/g*g)*(q/g) := by rw [Nat.mul_assoc, Nat.mul_comm g, ← Nat.mul_assoc]
    _ = _ := by rw [a]

/-- Clearing a reduced fraction's denominator recovers the scaled integer;
then remove the common positive multiplier and unpack exactly n bits. -/
theorem decode_average (w : Word n) (a D : Nat) (ha : 0 < a) (hD : 0 < D) :
    let v := fraction (BinaryWord.value w * a) D
    BinaryWord.bits n (v.1*D/v.2/a) = w := by
  dsimp only
  obtain ⟨pos,clear⟩ := fraction_fields (BinaryWord.value w * a) D hD
  rw [clear,Nat.mul_div_cancel _ pos,Nat.mul_div_cancel _ ha,BinaryWord.bits_value]

theorem decode_rational_average (w : Word n) (hn : 0 < n) :
    let v := fraction (BinaryWord.value w) n
    BinaryWord.bits n (v.1*n/v.2) = w := by
  simpa using decode_average w 1 n (by decide) hn

theorem decode_truncated_average (w : Word n) (hn : 0 < n) :
    let D := 2^(n.log2+1)
    let a := D/n
    let v := fraction (BinaryWord.value w*a) D
    BinaryWord.bits n (v.1*D/v.2/a) = w :=
  decode_average w _ _ (Nat.div_pos (Nat.le_of_lt Nat.lt_log2_self) hn) (Nat.two_pow_pos _)

/-- Explicitly materializing the binary embeddings of the all-ones word writes
at least 1+2+...+n bits (position i carries 2^(i-1)). -/
def embeddingWrites : Nat → Nat
  | 0 => 0
  | n+1 => embeddingWrites n + (n+1)

theorem embedding_writes_exact (n : Nat) : 2*embeddingWrites n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [embeddingWrites,Nat.mul_add,ih,Nat.succ_mul]; simp [Nat.mul_succ,Nat.succ_mul]; omega

theorem explicit_embeddings_not_linear (C cutoff : Nat) :
    ∃ n ≥ cutoff, C*n < embeddingWrites n := by
  let n := 2*C+cutoff+1
  have h : 2*C < n+1 := by dsimp [n]; omega
  have gap := Nat.mul_lt_mul_of_pos_left h (by dsimp [n]; omega : 0<n)
  rw [Nat.mul_comm n (2*C),Nat.mul_assoc,← embedding_writes_exact] at gap
  exact ⟨n,by dsimp [n]; omega,by omega⟩

/-- Third positional embedding in Appendix B, with positions numbered from one. -/
def dyadicPositionScale (j : Fin n) : Dyadic := ⟨((2:Nat)^bits (j.val+1) : Nat),0⟩
private def sixTokens (j : Fin 6) : Dyadic := ⟨if j.val=0 then 2 else if j.val<3 then 4 else 8,0⟩
private theorem log_eq (n k : Nat) (h : 0<n) (lo : 2^k ≤ n) (hi : n < 2^(k+1)) : n.log2 = k := by
  have a := (Nat.le_log2 (by omega : n ≠ 0)).2 lo
  have b := (Nat.log2_lt (by omega : n ≠ 0)).2 hi
  omega
/-- At length six the three largest values tie. The truncated reciprocal of three
is 1/4, so this head yields 6. The displayed value in the appendix is 8. -/
theorem scale_head_at_six :
    reduce (dyadicSum (List.ofFn fun j => multiply (saturated 6 dyadicPositionScale j) (dyadicPositionScale j))) =
      ⟨6,0⟩ := by
  have encoded : @dyadicPositionScale 6 = sixTokens := by
    funext j
    obtain ⟨v,hv⟩ := j
    have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold dyadicPositionScale sixTokens bits
    all_goals dsimp only
    all_goals first
      | rw [log_eq _ 0 (by decide) (by decide) (by decide)]
      | rw [log_eq _ 1 (by decide) (by decide) (by decide)]
      | rw [log_eq _ 2 (by decide) (by decide) (by decide)]
    all_goals decide +revert
  rw [encoded]
  have ties : (List.finRange 6).countP (wins sixTokens) = 3 := by decide +kernel
  simp only [saturated,ties,reciprocal,log_eq 3 1 (by decide) (by decide) (by decide)]
  decide +kernel

#print axioms scale_head_at_six
#print axioms decode_rational_average
#print axioms decode_truncated_average
#print axioms explicit_embeddings_not_linear
end Saturated
