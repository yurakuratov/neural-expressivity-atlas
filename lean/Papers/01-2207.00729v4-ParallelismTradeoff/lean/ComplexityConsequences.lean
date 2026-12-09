import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformTransformer

/-! The conditional completeness argument in §2. The class inclusion is
the premise supplied by the uniform simulation. The reduction type must
preserve membership in the upper-bound class for the exclusion to follow.
The class separations and the cited hardness results are external premises. -/
namespace Threshold.Consequences

abbrev ProblemClass (Problem : Type u) := Problem → Prop

def Included (small large : ProblemClass Problem) := ∀ p, small p → large p

def HardFor (reduce : Problem → Problem → Prop) (C : ProblemClass Problem) (x : Problem) :=
  ∀ p, C p → reduce p x

def ClosedUnder (C : ProblemClass Problem) (reduce : Problem → Problem → Prop) :=
  ∀ p q, reduce p q → C q → C p

theorem transformer_reduces_to_hard_problem (simulation : Included T U) (ambient : Included U C)
    (hard : HardFor reduce C x) : ∀ p, T p → reduce p x :=
  fun p represented => hard p (ambient p (simulation p represented))

theorem hard_problem_exclusion (simulation : Included T U) (closure : ClosedUnder U reduce)
    (separation : ¬Included C U) (hard : HardFor reduce C x) : ¬T x := by
  intro model
  exact separation (fun p hp => closure p x (hard p hp) (simulation x model))

#print axioms transformer_reduces_to_hard_problem
#print axioms hard_problem_exclusion
end Threshold.Consequences
