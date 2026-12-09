import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PolynomialAdvice
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixCompiler

/-! Corollary 3.2 for single-output languages in the paper's directed-graph
model. The input DAG may use arbitrary natural thresholds and may designate
an input or any internal gate as its output. -/
namespace Threshold.Prefix.AdviceGrid
open SharedDNF (Word)
open Threshold.Layout

/-- In the paper's directed graph model a gate has at most one incoming
edge from any particular source. Shared sources between gates are allowed. -/
def GraphEdges (C : Net n m) := ∀ j, (List.ofFn (netRow C j).source).Nodup

private theorem lower_simple (r : Row) (bounds : r.AllSources (· < g)) (one : Fin g)
    (edges : (List.ofFn r.source).Nodup) : (r.lower bounds one).val.inputs.Nodup := by
  unfold Row.lower
  split
  · let inputs := List.ofFn fun i => (⟨r.source i,bounds i⟩ : Fin g)
    have project : inputs.map Fin.val=List.ofFn r.source := by
      apply List.ext_getElem <;> simp [inputs]
    exact List.Pairwise.of_map Fin.val (fun _ _ h eq => h (congrArg Fin.val eq)) (project ▸ edges)
  · cases r.direction <;> simp [Gate.notGate]

private theorem attach_simple (c : Circuit n b) (ok : Simple c) (s : Script b k)
    (edges : ∀ j, (s j).val.inputs.Nodup) : Simple (attach c k s) := by
  induction k with
  | zero => exact ok
  | succ k ih => exact ⟨ih _ (fun j => edges j.castSucc),edges (Fin.last k)⟩

private theorem compile_simple (C : Net n m) (edges : GraphEdges C) : Simple (compile C) := by
  apply attach_simple
  · exact ⟨True.intro,List.Pairwise.nil⟩
  · intro j; exact lower_simple _ _ _ (edges j)

private theorem focus_simple (c : Circuit n g) (i : Fin g) (s : Simple c) : Simple (focus c i).2 := by
  induction c with
  | inputs => exact ⟨True.intro,by simp []⟩
  | snoc c gate bound ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [focus_last]; exact s
    · rw [focus_old]; exact ih j s.1

/-- One fixed transformer (chosen by depth) recognizes the language of the
given family. The binary advice depends only on length. The threshold
compiler handles cutoffs beyond the fan-in before building the advice. -/
theorem language_inclusion (L : (n : Nat) → Word n → Bool) (C : ∀ n, Net n 1)
    (recognizes : ∀ n x, (C n).eval x 0=L n x) (graph : ∀ n, GraphEdges (C n))
    (depth : ∀ n, (C n).depth≤D) (poly : Polynomial P) (size : ∀ n, (C n).size≤P n) :
    (∃ K, ∀ op, Local.ComputesField op K) ∧
    ∃ rounds, (layers rounds).length=2*(D+2) ∧
      ∃ a : Nat → List Bool, (∃ Q, Polynomial Q ∧ ∀ n, (a n).length≤Q n) ∧
        ∀ n x, classify rounds (List.ofFn x ++ a n)=L n x := by
  let pick := fun n => focus (compile (C n)) (port (C n) 0)
  let family := fun n => (pick n).2
  have spec := fun n x => focus_spec (compile (C n)) x (port (C n) 0)
  have ready (n) : levels (family n) (Fin.last (pick n).1)≤D+1 := by
    have h := (spec n (fun _ => false)).2.1
    have b := compile_depth (C n) 0
    exact Nat.le_trans h (Nat.max_le.mpr ⟨by omega,by have := depth n; omega⟩)
  have simple (n) : Simple (family n) := focus_simple _ _ (compile_simple (C n) (graph n))
  have bound (n) : (pick n).1+1-n≤P n+1 := by
    have h := (spec n (fun _ => false)).2.2
    change (pick n).1+1≤max (n+1) (n+1+(C n).size) at h
    have := size n; omega
  obtain ⟨num,machines,a,pa,answer⟩ :=
    corollary_three_two family ready simple (.plus poly (.constant 1)) bound
  refine ⟨machines,D+2,num,a,pa,?_⟩
  intro n x
  exact (answer n x).trans ((spec n x).1.trans ((compile_eval (C n) x 0).trans (recognizes n x)))

#print axioms language_inclusion
end Threshold.Prefix.AdviceGrid
