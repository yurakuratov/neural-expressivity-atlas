import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceRowEvaluation

/-! Correctness of the fixed attention evaluator on the padded binary advice. -/
namespace Threshold.Prefix.AdviceGrid
open SharedDNF (Word)

/-- After the input-loading round, each further pair of attention layers
settles all gates at the next depth. Padding rows duplicate the final node. -/
theorem ready_value (c : Circuit n (g+1)) (x : Word n) (d : Nat)
    (r : row<width (budget c)) (h : i<width (budget c)*width (budget c))
    (ready : levels c (rowIndex g row)≤d) :
    states (tape c x) (d+1) (atCell (budget c) row 3 i)=eval c x (rowIndex g row) := by
  induction d generalizing row i with
  | zero =>
    rw [states,step_node c x _ r h]
    have spec := node_spec c x (rowIndex g row)
    cases e : node c (rowIndex g row) with
    | input j => simp only [e] at spec; exact spec.1.symm
    | gate a => simp only [e,GateLevel] at spec; omega
  | succ d ih =>
    rw [states,step_node c x _ r h]
    have spec := node_spec c x (rowIndex g row)
    cases e : node c (rowIndex g row) with
    | input j => simp only [e] at spec; exact spec.1.symm
    | gate a =>
      simp only [e] at spec
      rw [spec.1]
      have agree : a.inputs.countP (fun j => states (tape c x) (d+1) (atCell (budget c) j.val 3 0))
          =a.inputs.countP (eval c x) := by
        apply List.countP_congr
        intro j hj
        have level := level_ge _ (List.mem_map_of_mem (f:=levels c) hj)
        have gateDepth := spec.2
        unfold GateLevel at gateDepth
        have index : rowIndex g j.val=j := Fin.ext (Nat.min_eq_right (by omega))
        have col := Nat.lt_of_lt_of_le j.isLt (capacity c).2
        have area : 0<width (budget c)*width (budget c) :=
          Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        have old := ih col area (by rw [index]; omega)
        rw [index] at old
        simp only [old]
      unfold Gate.eval
      dsimp only
      rw [agree]

/-- The last bit on the tape belongs to the node lane of the last row. -/
theorem run_correct (c : Circuit n (g+1)) (x : Word n)
    (ready : levels c (Fin.last g)≤d) :
    run (d+1) (tape c x)=eval c x (Fin.last g) := by
  let q := budget c
  let B := width q
  let A := B*B
  have pos : 0<B := Nat.two_pow_pos _
  have area : 0<A := Nat.mul_pos pos pos
  have fit : g+1≤B := (capacity c).2
  have index : rowIndex g (B-1)=Fin.last g := Fin.ext (Nat.min_eq_left (by omega))
  have endpoint : atCell q (B-1) 3 (A-1)=(tape c x).length-1 := by
    have last := congrArg (A*·) (show 4*(B-1)+3+1=4*B by omega)
    rw [Nat.mul_succ] at last
    rw [tape_length]
    change start q+A*(4*(B-1)+3)+(A-1)=start q+start q-1
    conv => rhs; lhs; arg 2; rw [start_eq]
    change start q+A*(4*(B-1)+3)+(A-1)=start q+A*(4*B)-1
    omega
  rw [run,←endpoint,ready_value c x d (by change B-1<B; omega) (by change A-1<A; omega)
    (by rw [index]; exact ready),index]

/-- The same evaluator works for every family of the given depth. Only
the appended binary advice varies with the circuit family and input length. -/
theorem evaluates_with_polynomial_advice {g P : Nat → Nat}
    (family : ∀ n, Circuit n (g n+1))
    (depth : ∀ n, levels (family n) (Fin.last (g n))≤d)
    (simple : ∀ n, Simple (family n)) (poly : Polynomial P)
    (size : ∀ n, g n+1-n≤P n) :
    ∃ a : Nat → List Bool, (∃ Q, Polynomial Q ∧ ∀ n, (a n).length≤Q n) ∧
      ∀ n (x : Word n), run (d+1) (List.ofFn x ++ a n)=eval (family n) x (Fin.last (g n)) :=
  ⟨fun n => advice (family n), polynomial_length family simple poly size,
    fun n x => run_correct (family n) x (depth n)⟩

#print axioms run_correct
#print axioms evaluates_with_polynomial_advice
end Threshold.Prefix.AdviceGrid
