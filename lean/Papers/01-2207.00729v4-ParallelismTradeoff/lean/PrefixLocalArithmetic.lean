import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixPrecision

/-! Binary work-tape implementations of the local numeric primitives used by
the unpadded evaluator. The sum itself is the Appendix A primitive. -/
namespace Threshold.Prefix.PositionAttention.Local
open Threshold.Layout (Shape)
open AdviceGrid.Local (sub div rem power leBit eqBit boolIf wholeExpr)
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAddition (GridFloat)

structure FloatExpr (α : Type) where
  magnitude : Shape α
  exponent : Shape α

def FloatExpr.value (r : FloatExpr α) (v : α → Nat) : GridFloat :=
  ⟨r.magnitude.value v,r.exponent.value v⟩

private abbrev branch (test left right : Shape α) := Shape.ifZero test left right

/-- Both fields returned by truncation of a signed-grid product, specialized
to the nonnegative operands used by these heads. -/
def truncateExpr (b a off E : Shape α) : FloatExpr α :=
  let d := sub (a.log2+off) b
  let small := leBit d (2*E)
  let magnitude := boolIf (leBit d off) (a*power E (sub off d)) (div a (power a (sub d off)))
  ⟨branch a 0 (boolIf small magnitude E),branch a 0 (boolIf small d (2*E))⟩

private theorem power_fits (h : k≤b) : 2^k≤limit b := by
  have mag := (roundedBit_fits b 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at mag
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h) mag

theorem truncate_expr_correct (b a off E : Shape α) (v : α → Nat) (fmt : E.value v=limit (b.value v)) :
    (truncateExpr b a off E).value v=compact (b.value v) (a.value v) (off.value v) := by
  let A := a.value v
  let B := b.value v
  let K := off.value v
  let D := A.log2+K-B
  have eq := fun (p q : Shape α) => (show (leBit p q).value v=(decide (p.value v≤q.value v)).toNat by simp)
  have iff (t s z : Shape α) : (branch t s z).value v=(if t.value v=0 then s.value v else z.value v) := rfl
  have pow (p k : Shape α) : (power p k).value v=Arithmetic.cappedPower (p.value v) (k.value v) := rfl
  have unif (p q s z : Shape α) :
      (boolIf (leBit p q) s z).value v=(if p.value v≤q.value v then s.value v else z.value v) := by
    rw [AdviceGrid.Local.boolIf_spec _ _ _ _ (eq p q)]; simp
  simp only [truncateExpr,FloatExpr.value]
  have outer (t : Shape α) : (branch a 0 t).value v=(if a.value v=0 then 0 else t.value v) := rfl
  simp only [outer]
  simp only [unif,Shape.value_mul,pow,fmt]
  simp only [show ∀ t k : Shape α, (div t k).value v=t.value v/k.value v from fun _ _ => rfl,pow]
  change ⟨((if A=0 then 0 else if D≤2*limit B then
    (if D≤K then A*Arithmetic.cappedPower (limit B) (K-D) else A/Arithmetic.cappedPower A (D-K))
    else limit B : Nat) : Int),
    if A=0 then 0 else if D≤2*limit B then D else 2*limit B⟩=compact B A K
  by_cases zeroA : A=0
  · simp [zeroA,compact,zero]
  have align := alignment_space B A K zeroA
  have left := power_fits (shift_bounds B A K).1
  change 2^(K-D)≤limit B at left
  have right : 2^(D-K)≤A := align.2
  simp [compact,zeroA,Arithmetic.cappedPower,left,right,D]
  split <;> simp_all

/-- Decode the nearest index directly from an exponent and significand.
The argument width bounds the divisor used by the local register program. -/
def indexExpr (b E magnitude exponent fallback : Shape α) : Shape α :=
  branch magnitude fallback (div (sub E (magnitude.log2+exponent)) (b+1))

theorem index_expr_correct (b E m off N : Shape α) (v : α → Nat) (fmt : E.value v=limit (b.value v)) :
    (indexExpr b E m off N).value v=firstPosition (b.value v) (N.value v) ⟨m.value v,off.value v⟩ := by
  change (if m.value v=0 then _ else _)=_
  by_cases z : m.value v=0 <;> simp [z,firstPosition,fmt,gap] <;> split <;> omega

/-- The first term of a normalized position head is a bounded product
with a positional exponent. The expression below constructs its actual fields. -/
def termExpr (b E m j : Shape α) : FloatExpr α :=
  ⟨div (power E b) m,sub (sub E b) ((b+1)*j)⟩

theorem term_expr_correct (b E m j : Shape α) (v : α → Nat) (fmt : E.value v=limit (b.value v)) :
    (termExpr b E m j).value v=contribution (b.value v) (m.value v) (j.value v) := by
  have k := power_fits (Nat.le_refl (b.value v))
  simp [termExpr,FloatExpr.value,fmt,contribution,Arithmetic.cappedPower,k,gap]

/-- Fixed binary programs with an ordinary logarithmic bound in total
token length for every finite composition of the displayed formulas. -/
theorem local_program (e : Shape (Fin k)) {P : Nat → Nat} (poly : Polynomial P) :
    let block := (AdviceGrid.Local.code e).block
    let entry := (block.asm Fin.succ (0 : Fin (block.size+1))).entry
    ∃ K, ∀ N (v : Fin k → Nat), (∀ j, v j≤P N) →
      ∃ out : Data (AdviceGrid.Local.registers e), out.regs (AdviceGrid.Local.result e)=e.value v ∧
        Steps (physicalStep block.program) (Within (K*(N.log2+2)))
          (SharedDNF.UniformDNF.Controller.CounterMachine.encode
            ((Assign.store (AdviceGrid.Local.initial e v)).atPC entry)) []
          (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store out).atPC 0)) ∧
        physicalStep block.program
          (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store out).atPC 0))=none := by
  intro block entry
  obtain ⟨A,execute⟩ := AdviceGrid.Local.binary_program e
  obtain ⟨B,limitP⟩ := poly.log_bound
  refine ⟨A*(B+1),?_⟩
  intro N v h
  obtain ⟨out,value,trace,halt⟩ := execute (P N) v h
  refine ⟨out,value,trace.mono ?_,halt⟩
  intro s ok j
  have bound : (P N).log2+2≤(B+1)*(N.log2+2) := by have := limitP N; rw [Nat.add_mul,Nat.one_mul]; omega
  exact Nat.le_trans (ok j) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left A bound)

#print axioms truncate_expr_correct
#print axioms local_program
end Threshold.Prefix.PositionAttention.Local
