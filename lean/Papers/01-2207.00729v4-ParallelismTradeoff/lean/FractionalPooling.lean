import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalQuery

/-! First-layer pooling on fractional embeddings. Once the head coordinates
are fixed, a threshold of a linear form in the residual embedding is a
single affine comparison in the query position, for each symbol and field. -/
namespace Threshold.FractionalAttention.Profile
open Prefix

abbrev Coordinates (h v : Nat) := Fin h → Fin v → Int × Nat

/-- For each query symbol, Q gives an affine query line. Each pool field
has an affine comparison when the head outputs and query symbol are fixed.
Allowing both coefficients to depend arbitrarily on those outputs includes
thresholds of linear combinations of exact rational means. -/
structure ThresholdLayer (h keys values fields : Nat) where
  query : Fin h → Token → QueryLine keys
  step : Fin h → Int
  base : Fin h → Fin values → Token → Int
  delta : Fin h → Fin values → Int
  threshold : Token → Fin fields → Coordinates h values → Test

namespace ThresholdLayer

noncomputable def coordinates (l : ThresholdLayer h k v f) (w : List Token) (s : Token) (i : Nat) :
    Coordinates h v := fun a c =>
  readHead (score ((l.query a s).head i) (l.step a)) (l.base a c) (l.delta a c) w

noncomputable def state (l : ThresholdLayer h k v f) (w : List Token) (s : Token) (i : Nat) : Fin f → Bool := by
  classical
  exact fun c => decide ((l.threshold s c (l.coordinates w s i)).holds i)

theorem state_same (l : ThresholdLayer h k v f) (same : Same u w) (s : Token) (i : Nat) :
    l.state u s i=l.state w s i := by
  have coords : l.coordinates u s i=l.coordinates w s i := by
    funext a c
    exact readHead_same (fun _ _ _ => Int.le_trans) (score_order _ _) same _ _
  unfold state
  rw [coords]

private def lines (l : ThresholdLayer h k v f) :=
  alphabet.flatMap fun s => (List.finRange h).map fun a => (l.query a s,l.step a)

private noncomputable def testsAt (l : ThresholdLayer h k v f) (w : List Token) (i : Nat) :=
  alphabet.flatMap fun s => (List.finRange f).map fun c => l.threshold s c (l.coordinates w s i)

private theorem symbol_mem (s : Token) : s∈alphabet :=
  List.count_pos_iff.mp (by rw [alphabet_exact]; decide)

/-- A pool has 6*f threshold tests after the heads are fixed. A group of
6*f+1 windows suffices for this second application of the interval bound. -/
def groupSize (fields : Nat) := 6*fields+1
def windowCount (heads fields : Nat) := (146*(6*heads)+1)*groupSize fields

/-- For any disjoint ordered windows, one window has the same complete
first-layer state throughout for each fixed query symbol. Its location may
depend on the word and the layer. Its existence is uniform in input length. -/
theorem constant_window (l : ThresholdLayer h k v f) (w : List Token) (lo hi : Nat → Nat)
    (span : ∀ i<windowCount h f,lo i≤hi i)
    (sep : ∀ i j, i<j → j<windowCount h f → hi i≤lo j) :
    ∃ j<windowCount h f, ∀ s, ∀ i, lo j≤i → i≤hi j → l.state w s (lo j)=l.state w s i := by
  let groups := 146*(6*h)+1
  let width := groupSize f
  let start := fun g => g*width
  let stop := fun g => start g+(width-1)
  have pos : 0<width := by simp [width,groupSize]
  have range (g : Nat) (hg : g<groups) : stop g<windowCount h f := by
    have z := Nat.mul_le_mul_right width (show g+1≤groups by omega)
    change g*width+(width-1)<groups*width
    rw [Nat.succ_mul] at z
    omega
  have order (g m : Nat) (lt : g<m) : stop g<start m := by
    have z := Nat.mul_le_mul_right width (show g+1≤m by omega)
    rw [Nat.succ_mul] at z
    change g*width+(width-1)<m*width; omega
  have inside (a b : Nat) (ab : a≤b) (bb : b<windowCount h f) : lo a≤lo b ∧ hi a≤hi b := by
    rcases Nat.lt_or_eq_of_le ab with lt|rfl
    · have bridge := sep a b lt bb
      exact ⟨Nat.le_trans (span a (by omega)) bridge,Nat.le_trans bridge (span b bb)⟩
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  have spans (g : Nat) (hg : g<groups) : lo (start g)≤hi (stop g) :=
    Nat.le_trans (inside _ _ (Nat.le_add_right ..) (range g hg)).1 (span _ (range g hg))
  have count : (lines l).length=6*h := by simp [lines,alphabet]; omega
  obtain ⟨g,hg,quiet⟩ := common_head_window (lines l) w (fun g => lo (start g)) (fun g => hi (stop g))
    (by rw [count]; exact Nat.lt_succ_self _) spans (fun a b ab hb => sep _ _ (order a b ab)
      (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (range b hb)))
  let anchor := lo (start g)
  have coords (s : Token) (i : Nat) (low : anchor≤i) (high : i≤hi (stop g)) :
      l.coordinates w s anchor=l.coordinates w s i := by
    funext a c
    have key : (l.query a s,l.step a)∈lines l :=
      List.mem_flatMap.mpr ⟨s,symbol_mem s,List.mem_map.mpr ⟨a,List.mem_ofFn.mpr ⟨a,rfl⟩,rfl⟩⟩
    exact quiet _ key i low high _ _
  let off := fun t => start g+t
  have bound (t : Nat) (ht : t<width) : off t≤stop g := by dsimp only [off,stop]; omega
  have slot (t : Nat) (ht : t<width) := Nat.lt_of_le_of_lt (bound t ht) (range g hg)
  have poolSize : (testsAt l w anchor).length=6*f := by simp [testsAt,alphabet]; omega
  obtain ⟨t,ht,flat⟩ := quiet_window (testsAt l w anchor) (fun t => lo (off t)) (fun t => hi (off t))
    (show (testsAt l w anchor).length<width by rw [poolSize]; exact Nat.lt_succ_self _)
    (fun t ht => span _ (slot t ht)) (fun a b ab hb => sep _ _ (Nat.add_lt_add_left ab _) (slot b hb))
  refine ⟨off t,slot t ht,?_⟩
  intro s i low high
  have left : anchor≤lo (off t) := (inside _ _ (Nat.le_add_right ..) (slot t ht)).1
  have right : hi (off t)≤hi (stop g) := (inside _ _ (bound t ht) (range g hg)).2
  have a := coords s _ left (Nat.le_trans (span _ (slot t ht)) right)
  have b := coords s _ (Nat.le_trans left low) (Nat.le_trans high right)
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [state,decide_eq_true_eq]
  rw [←a,←b]
  exact flat _ (List.mem_flatMap.mpr ⟨s,symbol_mem s,List.mem_map.mpr ⟨c,List.mem_ofFn.mpr ⟨c,rfl⟩,rfl⟩⟩)
    i low high

#print axioms state_same
#print axioms constant_window
end ThresholdLayer
end Threshold.FractionalAttention.Profile
