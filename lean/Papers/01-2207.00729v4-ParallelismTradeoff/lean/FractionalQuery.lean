import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalCollision

/-! As a query of a fixed symbol moves across the word, only scores at
symbol endpoints are needed to determine its entire saturated head. -/
namespace Threshold.FractionalAttention.Profile
open Prefix

def Endpoint (w : List Token) (s : Token) (j : Nat) :=
  (stats (sites w s)).first=some j ∨ (stats (sites w s)).last=some j

def EndpointOrder {S : Type} [LE S] (w : List Token) (a b : Token → Nat → S) :=
  ∀ s i, Endpoint w s i → ∀ t j, Endpoint w t j → (a s i≤a t j ↔ b s i≤b t j)

private theorem representative (d : Trend) (h : i∈sites w s) :
    ∃ j, Endpoint w s j ∧ j∈sites w s ∧ ∀ k∈sites w s, d.before k j := by
  obtain ⟨j,chosen,mem,bound⟩ := endpoint_spec d _ _ h
  refine ⟨j,?_,mem,bound⟩
  cases d with
  | up => exact Or.inr chosen
  | down | flat => exact Or.inl chosen

private theorem top_transfer {S : Type} [LE S] (tr : ∀ a b c : S, a≤b → b≤c → a≤c)
    {a b : Token → Nat → S} (one : Ordered a d) (two : Ordered b d)
    (same : EndpointOrder w a b) (ip : i∈sites w s) (top : Ceiling a w (a s i)) :
    Ceiling b w (b s i) := by
  obtain ⟨p,pe,pm,pmax⟩ := representative (d s) ip
  intro t k km
  obtain ⟨q,qe,qm,qmax⟩ := representative (d t) km
  have ai_p := (one s i p).2 (pmax i ip)
  have aq_p := tr _ _ _ (top t q qm) ai_p
  have bq_p := (same t q qe s p pe).1 aq_p
  have bp_i := (two s p i).2 ((one s p i).1 (top s p pm))
  exact tr _ _ _ ((two t k q).2 (qmax k km)) (tr _ _ _ bq_p bp_i)

/-- Equal local score trends and equal endpoint comparisons give the same
actual winning *positions*, including ties with the global maximum. -/
theorem winners_by_endpoints {S : Type} [LE S] (tr : ∀ a b c : S, a≤b → b≤c → a≤c)
    {a b : Token → Nat → S} (one : Ordered a d) (two : Ordered b d)
    (same : EndpointOrder w a b) (s : Token) : winners a w s=winners b w s := by
  classical
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨top_transfer tr one two same hi,
    top_transfer tr two one (fun t j ht u k hu => (same t j ht u k hu).symm) hi⟩

/-- The actual Q projection of a one-hot symbol and a varying position.
Numerators and a position-independent common denominator describe rational
weights at fixed word length. -/
structure QueryLine (r : Nat) where
  base : Fin r → Int
  delta : Fin r → Int
  keySymbol : Fin r → Token → Int
  keyPosition : Fin r → Int

def QueryLine.head (q : QueryLine r) (i : Nat) : Head Int r :=
  ⟨fun l => q.base l+(i : Int)*q.delta l,q.keySymbol,q.keyPosition⟩

structure Line where
  base : Int
  delta : Int

def Line.atPos (l : Line) (i : Nat) := l.base+(i : Int)*l.delta

def QueryLine.atKey (q : QueryLine r) (step : Int) (s : Token) (k : Nat) : Line :=
  let key := fun l => q.keySymbol l s+q.keyPosition l*position step k
  ⟨((List.finRange r).map fun l => q.base l*key l).sum,
   ((List.finRange r).map fun l => q.delta l*key l).sum⟩

theorem QueryLine.score_line (q : QueryLine r) (step : Int) (s : Token) (k i : Nat) :
    score (q.head i) step s k=(q.atKey step s k).atPos i := by
  let key := fun l => q.keySymbol l s+q.keyPosition l*position step k
  suffices h : ∀ xs : List (Fin r),
      ((xs.map fun l => (q.base l+(i : Int)*q.delta l)*key l).foldr (·+·) 0)=
        (xs.map fun l => q.base l*key l).sum+(i : Int)*(xs.map fun l => q.delta l*key l).sum by
    exact h (List.finRange r)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.foldr_cons,List.sum_cons]
    rw [ih]
    simp only [Int.add_mul,Int.mul_add,Int.mul_assoc]
    omega

/-- One comparison between endpoint scores is monotone in one of the two
directions. The Boolean tie convention is fixed by the non-strict order. -/
theorem Line.comparison_monotone (a b : Line) :
    (∀ i j : Nat, i≤j → a.atPos j≤b.atPos j → a.atPos i≤b.atPos i) ∨
    (∀ i j : Nat, i≤j → a.atPos i≤b.atPos i → a.atPos j≤b.atPos j) := by
  have form (i : Nat) : a.atPos i≤b.atPos i ↔ (i : Int)*(a.delta-b.delta)≤b.base-a.base := by
    unfold atPos; rw [Int.mul_sub]; omega
  by_cases sign : 0≤a.delta-b.delta
  · left; intro i j ij
    rw [form,form]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (show (i : Int)≤j by omega) sign)
  · right; intro i j ij
    rw [form,form]
    exact Int.le_trans (Int.mul_le_mul_of_nonpos_right (show (i : Int)≤j by omega) (show a.delta-b.delta≤0 by omega))

def endKeys (w : List Token) := alphabet.flatMap fun s =>
  let p := stats (sites w s)
  [(s,p.first.getD 0),(s,p.last.getD 0)]

private theorem mem_endKeys (h : Endpoint w s j) : (s,j)∈endKeys w := by
  have mem : s∈alphabet := List.count_pos_iff.mp (by rw [alphabet_exact]; decide)
  apply List.mem_flatMap.mpr
  refine ⟨s,mem,?_⟩
  rcases h with h|h <;> simp [h]

abbrev Test := Line × Line
def Test.holds (test : Test) (i : Nat) := test.1.atPos i≤test.2.atPos i

/-- Twelve keys suffice, the first and last of each symbol. Two auxiliary
tests on positions zero and one determine the sign of the key slope,
including the equality case. Defaults for missing symbols are harmless. -/
def QueryLine.tests (q : QueryLine r) (step : Int) (w : List Token) : List Test :=
  let line (k : Token × Nat) := q.atKey step k.1 k.2
  let a := q.atKey step .input 0
  let b := q.atKey step .input 1
  [(a,b),(b,a)] ++ (endKeys w).flatMap (fun k => (endKeys w).map fun m => (line k,line m))

theorem QueryLine.test_count (q : QueryLine r) (step : Int) (w : List Token) :
    (q.tests step w).length=146 := by
  simp [tests,endKeys,alphabet]

private theorem trend_identified (x y : Trend) (inc : x.before 0 1 ↔ y.before 0 1)
    (dec : x.before 1 0 ↔ y.before 1 0) : x=y := by
  cases x <;> cases y <;> simp_all [Trend.before]

/-- A fixed list of 146 affine comparisons determines the complete winner
list for each symbol, at every position of queries of a given symbol. -/
theorem QueryLine.winners_stable (q : QueryLine r) (step : Int) (w : List Token)
    (agree : ∀ p∈q.tests step w, p.holds i ↔ p.holds j) (s : Token) :
    winners (score (q.head i) step) w s=winners (score (q.head j) step) w s := by
  let A := score (q.head i) step
  let B := score (q.head j) step
  let D := trend (slope (q.head i) step)
  let E := trend (slope (q.head j) step)
  have ordA : Ordered A (fun _ => D) := score_order _ _
  have ordB : Ordered B (fun _ => E) := score_order _ _
  have cmp (s : Token) (k : Nat) (t : Token) (m : Nat)
      (mem : (q.atKey step s k,q.atKey step t m)∈q.tests step w) :
      A s k≤A t m ↔ B s k≤B t m := by
    have h := agree _ mem
    simpa only [A,B,score_line,Test.holds] using h
  have sign : D=E := trend_identified D E
    ((ordA .input 0 1).symm.trans ((cmp .input 0 .input 1 (by simp [tests])).trans (ordB .input 0 1)))
    ((ordA .input 1 0).symm.trans ((cmp .input 1 .input 0 (by simp [tests])).trans (ordB .input 1 0)))
  apply winners_by_endpoints (fun _ _ _ => Int.le_trans) ordA (sign ▸ ordB)
  intro t k tk u m um
  apply cmp
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(t,k),mem_endKeys tk,List.mem_map.mpr ⟨(u,m),mem_endKeys um,rfl⟩⟩

theorem QueryLine.read_stable (q : QueryLine r) (step : Int) (w : List Token)
    (agree : ∀ p∈q.tests step w, p.holds i ↔ p.holds j) (base : Token → Int) (delta : Int) :
    readHead (score (q.head i) step) base delta w=readHead (score (q.head j) step) base delta w := by
  simp only [readHead,q.winners_stable step w agree]

/-- On an interval whose endpoints agree on each test, every point sees the
same head output. A single comparison cannot change and then change back. -/
theorem Test.between (p : Test) (left : lo≤i) (right : i≤hi) (agree : p.holds lo ↔ p.holds hi) :
    p.holds lo ↔ p.holds i := by
  rcases p.1.comparison_monotone p.2 with dec|inc
  · exact ⟨fun h => dec _ _ right (agree.1 h),dec _ _ left⟩
  · exact ⟨inc _ _ left,fun h => agree.2 (inc _ _ right h)⟩

private theorem subset_size (xs ys : List Nat) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have ay := sub (List.mem_cons_self ..)
    have tail : xs ⊆ ys.erase a := by
      intro x hx
      apply (List.mem_erase_of_ne (show x≠a by rintro rfl; exact fresh hx)).2
      exact sub (List.mem_cons_of_mem _ hx)
    have small := ih (ys.erase a) rest tail
    have len := List.length_erase_of_mem ay
    have pos := List.length_pos_of_mem ay
    simp only [List.length_cons]; omega

private theorem Test.unique_change (p : Test) (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (first : ¬(p.holds a ↔ p.holds b)) : p.holds c ↔ p.holds d := by
  rcases p.1.comparison_monotone p.2 with dec|inc
  · change ∀ i j : Nat, i≤j → p.holds j → p.holds i at dec
    have back := dec _ _ ab
    have gap := dec _ _ bc
    have last := dec _ _ cd
    exact ⟨fun h => False.elim (first ⟨fun _ => gap h,back⟩),last⟩
  · change ∀ i j : Nat, i≤j → p.holds i → p.holds j at inc
    have front := inc _ _ ab
    have gap := inc _ _ bc
    by_cases hb : p.holds b
    · exact ⟨inc _ _ cd,fun _ => gap hb⟩
    · exact False.elim (first ⟨front,fun h => False.elim (hb h)⟩)

/-- More disjoint ordered windows than affine tests guarantees a window
on which every test is constant, including its two endpoints. -/
theorem quiet_window (tests : List Test) (lo hi : Nat → Nat) (many : tests.length<n)
    (span : ∀ k<n,lo k≤hi k) (sep : ∀ k m, k<m → m<n → hi k≤lo m) :
    ∃ k<n, ∀ p∈tests, ∀ i, lo k≤i → i≤hi k → (p.holds (lo k) ↔ p.holds i) := by
  classical
  let changes (p : Test) (k : Nat) := k<n ∧ ¬(p.holds (lo k) ↔ p.holds (hi k))
  let pick (p : Test) : Option Nat := if h : ∃ k, changes p k then some h.choose else none
  let bad := tests.filterMap pick
  have size : bad.length≤tests.length := List.length_filterMap_le .. 
  have vacant : ∃ k<n, k∉bad := by
    apply Classical.byContradiction
    intro no
    have sub : List.range n ⊆ bad := by
      intro k mem
      exact Classical.byContradiction (fun h => no ⟨k,List.mem_range.mp mem,h⟩)
    have bound := subset_size _ _ List.nodup_range sub
    simp only [List.length_range] at bound; omega
  obtain ⟨k,kn,clean⟩ := vacant
  refine ⟨k,kn,?_⟩
  intro p hp i li ri
  apply p.between li ri
  apply Classical.byContradiction
  intro fails
  have hit : ∃ m, changes p m := ⟨k,kn,fails⟩
  obtain ⟨mn,mc⟩ := hit.choose_spec
  have picked : hit.choose ∈ bad := List.mem_filterMap.mpr ⟨p,hp,by simp [pick,hit]⟩
  rcases Nat.lt_trichotomy k hit.choose with earlier|eq|later
  · exact mc (p.unique_change (span k kn) (sep _ _ earlier mn) (span _ mn) fails)
  · exact clean (eq ▸ picked)
  · exact fails (p.unique_change (span _ mn) (sep _ _ later kn) (span k kn) mc)

/-- Simultaneous window for all supplied query lines. In an h-head first
layer, the six query symbols contribute at most 6*h lines. Values and the
number of value coordinates do not affect the bound. -/
theorem common_head_window (heads : List (QueryLine r × Int)) (w : List Token) (lo hi : Nat → Nat)
    (many : 146*heads.length<n) (span : ∀ k<n,lo k≤hi k)
    (sep : ∀ k m, k<m → m<n → hi k≤lo m) :
    ∃ k<n, ∀ h∈heads, ∀ i, lo k≤i → i≤hi k → ∀ base delta,
      readHead (score (h.1.head (lo k)) h.2) base delta w =
      readHead (score (h.1.head i) h.2) base delta w := by
  let tests := heads.flatMap (fun h => h.1.tests h.2 w)
  have size : tests.length=146*heads.length := by
    change (heads.flatMap _).length=_
    clear tests many
    induction heads with
    | nil => simp
    | cons h hs ih => simp only [List.flatMap_cons,List.length_append,QueryLine.test_count,
        List.length_cons,ih,Nat.mul_succ]; omega
  obtain ⟨k,kn,quiet⟩ := quiet_window tests lo hi (by omega) span sep
  refine ⟨k,kn,?_⟩
  intro h mem i left right base delta
  exact h.1.read_stable h.2 w (fun p hp => quiet p (List.mem_flatMap.mpr ⟨h,mem,hp⟩) i left right) base delta

#print axioms winners_by_endpoints
#print axioms QueryLine.score_line
#print axioms Line.comparison_monotone
#print axioms QueryLine.test_count
#print axioms QueryLine.read_stable
#print axioms common_head_window
end Threshold.FractionalAttention.Profile
