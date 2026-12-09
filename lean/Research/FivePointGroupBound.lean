import Research.OneLayerGroupBound

/-! One-layer lower bounds for the alternating and symmetric groups on
five points. The hard words use even permutations fixing the fifth point.
The map from A₄ × ℤ₅ forgets the residue; only a bit of the answer is needed. -/
namespace Research.FivePointGroupBound
open TetrahedralGroup
open OneLayerGroupBound
open Threshold.Prefix.AdviceGrid (normalizedHead normalizer)

inductive Family where | alternating | symmetric
abbrev Map5 := Fin 5 → Fin 5

def inversions (f : Map5) : Nat :=
  ((List.finRange 5).map fun i =>
    (List.finRange 5).countP (fun j => decide (i<j ∧ f j<f i))).sum

def Permutation (g : Family) := {f : Map5 //
  (∀ i j, f i=f j → i=j) ∧ (g=.alternating → inversions f % 2=0)}

/-- Ordered composition, with the rightmost factor acting first. -/
def ordered (xs : List (Permutation g)) : Map5 :=
  xs.foldl (fun acc p => acc ∘ p.val) id

def liftFour (s : Symbol) (i : Fin 5) : Fin 5 :=
  if h : i.val<4 then (action s ⟨i.val,h⟩).castSucc else 4

private theorem valid (s : Symbol) :
    (∀ i j, liftFour s i=liftFour s j → i=j) ∧ inversions (liftFour s)%2=0 := by
  cases s with | mk p r z =>
    cases p
    decide +revert

def letter (g : Family) (s : Symbol) : Permutation g :=
  ⟨liftFour s,(valid s).1,fun _ => (valid s).2⟩

private theorem lift_mul (a b : Symbol) : liftFour (mul a b)=liftFour a ∘ liftFour b := by
  funext i
  by_cases h : i.val<4
  · simp [liftFour,h,action_mul]
  · simp [liftFour,h,show ¬(4 : Fin 5).val<4 by decide]

private theorem mapped_product (g : Family) (xs : List Symbol) :
    ordered (xs.map (letter g))=liftFour (product xs) := by
  have run (ys : List Symbol) (a : Symbol) :
      (ys.map (letter g)).foldl (fun (acc : Map5) p => acc ∘ p.val) (liftFour a) =
      liftFour (ys.foldl mul a) := by
    induction ys generalizing a with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.foldl_cons]
      exact lift_mul a y ▸ ih (mul a y)
  have start : liftFour unit=id := by funext i; decide +revert
  simpa only [ordered,product,←start] using run xs unit

def FinalAt (l : LayerOn (Permutation g)) (n : Nat) : Prop :=
  ∀ xs last, xs.length+1=n →
    (l.eval (xs++[last]) (last,xs.length)).val=ordered (xs++[last])

def PrefixAt (l : LayerOn (Permutation g)) (n : Nat) : Prop :=
  ∀ xs : List (Permutation g), xs.length=n → ∀ i : Fin xs.length,
    (l.eval xs (xs[i],i.val)).val=ordered (xs.take (i.val+1))

private theorem prefix_final (h : PrefixAt l n) : FinalAt l n := by
  intro xs last len
  have lt : xs.length < (xs++[last]).length := by simp
  have eq := h (xs++[last]) (by simpa using len) ⟨xs.length,lt⟩
  simpa [List.take_of_length_le (l:=xs++[last]) (i:=xs.length+1) (by simp)] using eq

/-- Does the permutation move point zero? The two hard-word products
give different answers even after the residue has been discarded. -/
private def moved (f : Map5) := decide (f 0 ≠ 0)

private def restrictLayer (g : Family) (l : LayerOn (Permutation g)) : Layer :=
  let tag := Prod.map (letter g) id
  ⟨l.bits,l.heads.map (fun h => ⟨fun q k => h.score (tag q) (tag k),
    fun q k => h.value (tag q) (tag k)⟩),
    fun q hs => if moved (l.activate (tag q) hs).val then translate else unit⟩

private theorem observe (g : Family) (l : LayerOn (Permutation g)) (xs : List Symbol) (q : Token) :
    moved (liftFour ((restrictLayer g l).eval xs q)) =
      moved (l.eval (xs.map (letter g)) (Prod.map (letter g) id q)).val := by
  have project (v : Bool) : moved (liftFour (if v then translate else unit))=v := by
    cases v <;> decide
  simp [restrictLayer,LayerOn.eval,List.zipIdx_map,normalizedHead,
    Threshold.Prefix.AdviceGrid.normalizer,List.map_map,Function.comp_def,project]

/-- Holds for both group alphabets, even if the layer is chosen for this length. -/
theorem five_point_head_bound (g : Family) (k : Nat) (l : LayerOn (Permutation g))
    (h : FinalAt l (3*k+1)) : 2^k ≤ (2*k+1)^(2*l.heads.length) := by
  have bound := observed_head_bound (restrictLayer g l) k (fun s => moved (liftFour s))
    (by intro b; cases b <;> decide) (by
      intro xs last len
      
      rw [observe,←mapped_product g,List.map_append,List.map_singleton]
      have eq := h (xs.map (letter g)) (letter g last) (by simpa using len)
      simpa using congrArg moved eq)
  simpa [restrictLayer] using bound

private theorem exclusions (g : Family) (H : Nat) :
    ∃ n, ∀ l : LayerOn (Permutation g), l.heads.length ≤ H → ¬ FinalAt l n := by
  obtain ⟨k,hk⟩ := exponential_witness H
  refine ⟨3*k+1,fun l hs correct => ?_⟩
  have bound := five_point_head_bound g k l correct
  have cap := Nat.pow_le_pow_right (by omega : 0<2*k+1) (Nat.mul_le_mul_left 2 hs)
  exact Nat.not_lt_of_ge (Nat.le_trans bound cap) hk

private theorem prefix_exclusions (g : Family) (H : Nat) :
    ∃ n, ∀ l : LayerOn (Permutation g), l.heads.length ≤ H → ¬ PrefixAt l n := by
  obtain ⟨n,h⟩ := exclusions g H
  exact ⟨n,fun l hs p => h l hs (prefix_final p)⟩

theorem A5_final_impossible (H : Nat) :
    ∃ n, ∀ l : LayerOn (Permutation .alternating), l.heads.length ≤ H → ¬ FinalAt l n :=
  exclusions .alternating H

theorem A5_prefix_impossible (H : Nat) :
    ∃ n, ∀ l : LayerOn (Permutation .alternating), l.heads.length ≤ H → ¬ PrefixAt l n :=
  prefix_exclusions .alternating H

theorem S5_final_impossible (H : Nat) :
    ∃ n, ∀ l : LayerOn (Permutation .symmetric), l.heads.length ≤ H → ¬ FinalAt l n :=
  exclusions .symmetric H

theorem S5_prefix_impossible (H : Nat) :
    ∃ n, ∀ l : LayerOn (Permutation .symmetric), l.heads.length ≤ H → ¬ PrefixAt l n :=
  prefix_exclusions .symmetric H

#print axioms five_point_head_bound
#print axioms A5_final_impossible
#print axioms A5_prefix_impossible
#print axioms S5_final_impossible
#print axioms S5_prefix_impossible
end Research.FivePointGroupBound
