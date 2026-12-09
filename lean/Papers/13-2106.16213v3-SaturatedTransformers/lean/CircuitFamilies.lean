import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.NonuniformTC0
import Papers.«13-2106.16213v3-SaturatedTransformers».lean.Representation

namespace Saturated
variable {arity : Nat → Nat}
open Threshold SharedDNF
open SharedDNF.Embedding (address token)

/-- A batch of one-bit questions at each length, sharing one polynomial size
bound and one constant depth bound. Labels need not be effectively enumerable. -/
def Batch {I : Nat → Type} (f : (n : Nat) → I n → Word (arity n) → Bool) : Prop :=
  ∃ P, Polynomial P ∧ ∃ D, ∀ n i, ∃ C : Net (arity n) 1,
    (∀ x, C.eval x 0 = f n i x) ∧ C.size ≤ P n ∧ C.depth ≤ D

theorem batch_reindex {I J : Nat → Type} {f : (n : Nat) → I n → Word (arity n) → Bool}
    (hf : Batch f) (g : ∀ n, J n → I n) : Batch (fun n j => f n (g n j)) := by
  obtain ⟨P,h,D,cs⟩ := hf
  exact ⟨P,h,D,fun n j => cs n (g n j)⟩

theorem batch_inputs : Batch (I := fun n => Fin (arity n)) (fun n i (x : Word (arity n)) => x i) :=
  ⟨fun _ => 0, .constant 0, 0,fun _ i => ⟨.wires (fun _ => i),fun _ => rfl,Nat.le_refl _,Nat.le_refl _⟩⟩

theorem batch_const {I : Nat → Type} (b : ∀ n, I n → Bool) :
    Batch (fun n i (_ : Word (arity n)) => b n i) := by
  refine ⟨fun _ => 1,.constant 1,1,fun n i => ?_⟩
  let C : Net (arity n) 1 := .bank fun _ => if b n i then Gate.andGate [] else Gate.orGate []
  exact ⟨C,fun x => by cases h : b n i <;> simp [C,h,Net.eval],Nat.le_refl _,Nat.le_refl _⟩

/-- Plug a polynomial batch of bit producers into each bounded-depth consumer.
Both sides use the same global input, so arbitrary overlapping fan-in is legal. -/
theorem batch_compose {I : Nat → Type} {w : Nat → Nat}
    (f : (n : Nat) → I n → Fin (w n) → Word (arity n) → Bool)
    (hf : Batch (fun n (p : I n × Fin (w n)) => f n p.1 p.2))
    (wp : Polynomial W) (wc : ∀ n, w n ≤ W n)
    (C : (n : Nat) → I n → Net (w n) 1)
    (sp : Polynomial S) (sc : ∀ n i, (C n i).size ≤ S n) (dc : ∀ n i, (C n i).depth ≤ D) :
    Batch (fun n i x => (C n i).eval (fun j => f n i j x) 0) := by
  classical
  obtain ⟨P,hP,E,cs⟩ := hf
  refine ⟨_, .plus (.times wp hP) sp, E+D, fun n i => ?_⟩
  let B := fun j : Fin (w n) => Classical.choose (cs n (i,j))
  have hB := fun j => Classical.choose_spec (cs n (i,j))
  let wires : Net (w n * 1) (w n) := .wires fun j => address j (0 : Fin 1)
  refine ⟨.seq (Net.bundle B) (.seq wires (C n i)),fun x => ?_,?_,?_⟩
  · have h (j : Fin (w n)) : (Net.bundle B).eval x (address j 0) = f n i j x := by
      exact (congrFun (Net.bundle_eval B x j) 0).trans ((hB j).1 x)
    change (C n i).eval (fun j => (Net.bundle B).eval x (address j 0)) 0 = _
    simp only [h]
  · have cost := Net.bundle_cost B (fun j => (hB j).2.1) (fun j => (hB j).2.2)
    simp only [Net.size,wires,Nat.zero_add]
    exact Nat.add_le_add (Nat.le_trans cost.1 (Nat.mul_le_mul_right _ (wc n))) (sc n i)
  · have cost := Net.bundle_cost B (fun j => (hB j).2.1) (fun j => (hB j).2.2)
    simp only [Net.depth,wires,Nat.zero_add]
    exact Nat.add_le_add cost.2 (dc n i)

theorem log_width_poly (c : Nat) : Polynomial (fun n => c*(n+2)) :=
  .times (.constant c) (.plus .variable (.constant 2))

theorem exp_width_poly (c n : Nat) : 2^(c*scale n) ≤ (4*(n+1))^c := by
  have base : 2^n.log2 ≤ n+1 := by
    by_cases h : n=0
    · simp [h,Nat.log2_zero]
    · exact Nat.le_succ_of_le (Nat.log2_self_le h)
  rw [Nat.pow_mul']
  apply Nat.pow_le_pow_left
  unfold scale
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul_left 4 base

theorem batch_table {I : Nat → Type} {w : Nat → Nat}
    (f : (n : Nat) → I n → Fin (w n) → Word (arity n) → Bool)
    (hf : Batch (fun n (p : I n × Fin (w n)) => f n p.1 p.2))
    (hw : ∀ n, w n ≤ K*scale n) (g : ∀ n, I n → Word (w n) → Bool) :
    Batch (fun n i x => g n i (fun j => f n i j x)) := by
  let C := fun n (i : I n) => Net.ofDNF (compile (fun y (_ : Fin 1) => g n i y))
  have wle (n) := Nat.le_trans (hw n) (Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.log2_le_self n) 2))
  have cost (n) (i : I n) : (C n i).size ≤ K*(n+2)+(4*(n+1))^K+1 := by
    rw [Net.ofDNF_size,(lemma_one_compile _).2.1]
    have exp := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (hw n)) (exp_width_poly K n)
    have := wle n; omega
  have poly : Polynomial (fun n => K*(n+2)+(4*(n+1))^K+1) :=
    .plus (.plus (log_width_poly K) (.power (.times (.constant 4) (.plus .variable (.constant 1))) K)) (.constant 1)
  have result := batch_compose f hf (log_width_poly K) wle C poly cost (fun _ _ => Nat.le_refl 3)
  simpa only [C,Net.ofDNF_correct,compile_correct] using result

/-- A nonuniform constant-depth circuit computing a bounded binary sum, followed
by any Boolean test on the output. Input bits may themselves be batch circuits. -/
theorem batch_sum {I : Nat → Type} (w t : Nat → Nat) (hw : ∀ n, w n ≤ K*scale n)
    (ht : ∀ n, t n ≤ A*scale n)
    (f : (n : Nat) → I n → Word (arity n) → Word (n*w n))
    (hf : Batch (fun n (l : I n × Fin (n*w n)) x => f n l.1 x l.2))
    (g : ∀ n, I n → Word (t n) → Bool) :
    Batch (fun n i x => g n i ((IntegerAdder.sumNet n (w n) (t n)).eval (f n i x))) := by
  let C := fun n (l : I n × Fin (t n)) =>
    Net.seq (IntegerAdder.sumNet n (w n) (t n)) (Net.wires (fun _ : Fin 1 => l.2))
  have wle n := Nat.le_trans (hw n) (Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.log2_le_self n) 2))
  have tle n := Nat.le_trans (ht n) (Nat.mul_le_mul_left A (Nat.add_le_add_right (Nat.log2_le_self n) 2))
  let M := fun n => n*(2*(n+1))+1
  let G := fun n => 1 + IntegerAdder.gateCount (A*(n+2)) (n+1) (M n)
  have mpoly : Polynomial M :=
    .plus (.times .variable (.times (.constant 2) (.plus .variable (.constant 1)))) (.constant 1)
  have T := log_width_poly A
  have tm := Polynomial.times T mpoly
  have gp : Polynomial G := .plus (.constant 1) (.plus (.plus (.plus (.plus
    (.times (.constant 3) tm) (.times T (.times mpoly mpoly))) (.times T T)) (.times (.constant 4) T))
    (.times (.constant 5) (.times T (.plus .variable (.constant 1)))))
  have sc n (l : I n × Fin (t n)) : (C n l).size ≤ G n := by
    exact Nat.le_trans (IntegerAdder.sumNet_cost ..).2 (Nat.add_le_add_left
      (IntegerAdder.gateCount_le (tle n) (Nat.le_refl _) (Nat.le_refl _)) 1)
  have dc n (l : I n × Fin (t n)) : (C n l).depth ≤ 10 := Nat.le_of_eq (IntegerAdder.sumNet_cost ..).1
  have bits := batch_compose (fun n (l : I n × Fin (t n)) b x => f n l.1 x b)
    (batch_reindex hf (fun n (p : (I n × Fin (t n)) × Fin (n*w n)) => (p.1.1,p.2))) (.times .variable (log_width_poly K))
    (fun n => Nat.mul_le_mul_left n (wle n)) C gp sc dc
  exact batch_table _ bits ht g

#print axioms batch_sum
end Saturated
