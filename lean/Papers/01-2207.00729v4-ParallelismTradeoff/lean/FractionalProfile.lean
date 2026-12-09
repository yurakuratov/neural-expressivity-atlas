import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalCoordinates

/-! At a fixed first-layer query, the score is affine in the position of a
key with a given symbol. A saturated head averages over all maximum-score
keys. We retain their count and sum of one-based positions for each symbol. -/
namespace Threshold.FractionalAttention.Profile
open Prefix

def sitesFrom (s : Token) : Nat → List Token → List Nat
  | _, [] => []
  | i, t::ts =>
    let tail := sitesFrom s (i+1) ts
    if t=s then i::tail else tail

def sites (w : List Token) (s : Token) := sitesFrom s 1 w

structure Stats where
  first : Option Nat
  last : Option Nat
  count : Nat
  total : Nat
  deriving DecidableEq, Repr

def stats (xs : List Nat) : Stats := ⟨xs.min?, xs.max?, xs.length, xs.sum⟩
def Same (u v : List Token) := ∀ s, stats (sites u s) = stats (sites v s)

/-- Order of the scores within one symbol class at a fixed query. -/
inductive Trend where | flat | up | down

def Trend.before : Trend → Nat → Nat → Prop
  | .flat, _, _ => True
  | .up, i, j => i ≤ j
  | .down, i, j => j ≤ i

def Trend.endpoint (d : Trend) (p : Stats) := match d with
  | .up => p.last
  | .flat | .down => p.first

private theorem min_cases (a b : Nat) : min a b=a ∨ min a b=b := by omega
private theorem max_cases (a b : Nat) : max a b=a ∨ max a b=b := by omega

theorem endpoint_spec (d : Trend) (xs : List Nat) (i : Nat) (h : i ∈ xs) :
    ∃ j, d.endpoint (stats xs) = some j ∧ j ∈ xs ∧ ∀ k ∈ xs, d.before k j := by
  cases d with
  | up =>
    cases e : xs.max? with
    | none => simp_all
    | some j =>
      have spec := List.max?_eq_some_iff.mp e
      exact ⟨j,e,spec⟩
  | down =>
    cases e : xs.min? with
    | none => simp_all
    | some j =>
      have spec := List.min?_eq_some_iff.mp e
      exact ⟨j,e,spec⟩
  | flat =>
    cases e : xs.min? with
    | none => simp_all
    | some j => exact ⟨j,e,List.min?_mem e,fun _ _ => trivial⟩

private theorem endpoint_mem (d : Trend) (xs : List Nat) (h : d.endpoint (stats xs)=some j) : j∈xs := by
  cases d with
  | up => exact List.max?_mem h
  | down | flat => exact List.min?_mem h

variable {S : Type} [LE S] {score : Token → Nat → S} {d : Token → Trend}
def Ordered (score : Token → Nat → S) (d : Token → Trend) :=
  ∀ s i j, score s i ≤ score s j ↔ (d s).before i j

/-- Direct argmax test against every key in the word, including all ties. -/
def Ceiling (score : Token → Nat → S) (w : List Token) (z : S) :=
  ∀ s j, j ∈ sites w s → score s j ≤ z

private theorem ceiling_transport (tr : ∀ a b c : S, a≤b → b≤c → a≤c)
    (ord : Ordered score d) (same : Same u v) (h : Ceiling score u z) : Ceiling score v z := by
  intro s i hi
  obtain ⟨j,hj,_,bound⟩ := endpoint_spec (d s) _ i hi
  rw [←same s] at hj
  exact tr _ _ _ ((ord s i j).2 (bound i hi)) (h s j (endpoint_mem _ _ hj))

noncomputable def winners (score : Token → Nat → S) (w : List Token) (s : Token) : List Nat := by
  classical
  exact (sites w s).filter (fun j => decide (Ceiling score w (score s j)))

private theorem mem_winners : i ∈ winners score w s ↔ i ∈ sites w s ∧ Ceiling score w (score s i) := by
  classical simp [winners]

private theorem sites_ordered (s : Token) (w : List Token) (p : Nat) :
    (sitesFrom s p w).Nodup ∧ ∀ i ∈ sitesFrom s p w, p≤i := by
  induction w generalizing p with
  | nil => simp [sitesFrom]
  | cons t w ih =>
    obtain ⟨nd,bound⟩ := ih (p+1)
    by_cases eq : t=s
    · simp only [sitesFrom,eq,ite_true,List.nodup_cons,List.mem_cons]
      exact ⟨⟨fun mem => by have := bound _ mem; omega,nd⟩,fun i h => by
        rcases h with rfl|mem
        · exact Nat.le_refl _
        · have := bound _ mem; omega⟩
    · simp only [sitesFrom,eq,ite_false]
      exact ⟨nd,fun i h => Nat.le_trans (Nat.le_succ _) (bound i h)⟩

private theorem sites_nodup (w : List Token) (s : Token) : (sites w s).Nodup :=
  (sites_ordered s w 1).1

private theorem unique_winner (d : Trend) (nonflat : d≠.flat) (bound : ∀ k∈sites w s, d.before k j)
    (jmem : j∈sites w s) (ord : ∀ i k, score s i≤score s k ↔ d.before i k)
    (top : Ceiling score w (score s j)) : winners score w s=[j] := by
  have mem := mem_winners.mpr ⟨jmem,top⟩
  have only (i) (hi : i∈winners score w s) : i=j := by
    obtain ⟨ih,itop⟩ := mem_winners.mp hi
    have a := (ord j i).1 (itop s j jmem)
    have b := bound i ih
    cases d with
    | flat => exact False.elim (nonflat rfl)
    | up => exact Nat.le_antisymm b a
    | down => exact Nat.le_antisymm a b
  have nd : (winners score w s).Nodup := by classical exact (sites_nodup w s).filter _
  cases e : winners score w s with
  | nil => simp_all
  | cons k tail =>
    have eq := only k (by simp [e])
    subst k
    rw [e,List.nodup_cons] at nd
    cases tail with
    | nil => rfl
    | cons x xs => have := only x (by simp [e]); simp_all

/-- Counts and position sums of the actual winning keys depend only on four
per-symbol statistics. The score codomain and the query are arbitrary. -/
theorem winning_moments (tr : ∀ a b c : S, a≤b → b≤c → a≤c)
    (ord : Ordered score d) (same : Same u v) (s : Token) :
    let a := winners score u s
    let b := winners score v s
    (a.length,a.sum)=(b.length,b.sum) := by
  dsimp only
  have ce (z : S) : Ceiling score u z ↔ Ceiling score v z :=
    ⟨ceiling_transport tr ord same,ceiling_transport tr ord (fun t => (same t).symm)⟩
  by_cases empty : sites u s=[]
  · have len := congrArg Stats.count (same s)
    change (sites u s).length=(sites v s).length at len
    have emp : sites v s=[] := by simpa [empty] using len.symm
    simp [winners,empty,emp]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨j,ej,ju,bu⟩ := endpoint_spec (d s) _ i hi
  have ejv := ej
  rw [same s] at ejv
  have jv := endpoint_mem _ _ ejv
  obtain ⟨k,ek,_,bv⟩ := endpoint_spec (d s) _ j jv
  rw [ejv] at ek
  obtain rfl := Option.some.inj ek
  by_cases top : Ceiling score u (score s j)
  · have topv := (ce _).1 top
    by_cases flat : d s=.flat
    · have all (w : List Token) (h : Ceiling score w (score s j)) : winners score w s=sites w s := by
        classical
        apply List.filter_eq_self.mpr
        intro n _
        apply decide_eq_true
        intro t x hx
        exact tr _ _ _ (h t x hx) ((ord s j n).2 (by simp [flat,Trend.before]))
      rw [all u top,all v topv]
      exact congrArg (fun p : Stats => (p.count,p.total)) (same s)
    · rw [unique_winner _ flat bu ju (ord s) top,unique_winner _ flat bv jv (ord s) topv]
  · have noneAt (w : List Token) (bound : ∀ k∈sites w s,(d s).before k j)
        (h : ¬Ceiling score w (score s j)) : winners score w s=[] := by
      classical
      apply List.filter_eq_nil_iff.mpr
      intro n hn win
      apply h
      intro t x hx
      exact tr _ _ _ (of_decide_eq_true win t x hx) ((ord s n j).2 (bound n hn))
    rw [noneAt u bu top,noneAt v bv (fun h => top ((ce _).2 h))]

/-- With rational query and key coefficients, the common positive score
denominator can be suppressed. This head operates on the numerators. The
one-based position step may carry its own numerator. -/
def slope (h : Head Int r) (step : Int) : Int :=
  ((List.finRange r).map fun l => h.query l * (h.keyPosition l * position step 1)).foldr (·+·) 0

theorem affine_score (h : Head Int r) (step : Int) (s : Token) (i : Nat) :
    FractionalAttention.score h step s i =
      FractionalAttention.score h step s 0 + slope h step * (i : Int) := by
  induction i with
  | zero => simp
  | succ n ih =>
    have shift := score_translate integer_laws h step s n 1
    change FractionalAttention.score h step s (n+1)=FractionalAttention.score h step s n+slope h step at shift
    rw [shift,ih,Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_assoc]

def trend (slope : Int) : Trend := if slope=0 then .flat else if 0<slope then .up else .down

theorem score_order (h : Head Int r) (step : Int) :
    Ordered (FractionalAttention.score h step) (fun _ => trend (slope h step)) := by
  intro s i j
  rw [affine_score h step s i,affine_score h step s j]
  let m := slope h step
  change _+m*(i : Int)≤_+m*(j : Int) ↔ (trend m).before i j
  by_cases z : m=0
  · simp [z,trend,Trend.before]
  by_cases pos : 0<m
  · simp only [trend,z,ite_false,pos,ite_true,Trend.before]
    constructor
    · intro t
      have := Int.le_of_mul_le_mul_left (show m*(i : Int)≤m*(j : Int) by omega) pos
      omega
    · intro t
      have := Int.mul_le_mul_of_nonneg_left (show (i : Int)≤j by omega) (Int.le_of_lt pos)
      omega
  · simp only [trend,z,ite_false,pos,Trend.before]
    constructor
    · intro t
      have le : -m*(j : Int)≤ -m*(i : Int) := by simp only [Int.neg_mul]; omega
      have := Int.le_of_mul_le_mul_left le (by omega)
      omega
    · intro t
      have := Int.mul_le_mul_of_nonpos_left (show m≤0 by omega) (show (j : Int)≤i by omega)
      omega

def alphabet : List Token := [.input,.dir .atLeast,.dir .atMost,.arg,.one,.zero]

theorem alphabet_exact (s : Token) : alphabet.count s=1 := by
  cases s with
  | dir d => cases d <;> decide
  | _ => decide

/-- Exact numerator sum and winner count. For value denominator D the
normalized scalar is numerator / (D * count) on a nonempty input. -/
noncomputable def readHead (score : Token → Nat → S) (base : Token → Int) (step : Int)
    (w : List Token) : Int × Nat :=
  let xs := fun s => winners score w s
  (((alphabet.map fun s => ((xs s).map fun (i : Nat) => base s+step*(i : Int)).sum)).sum,
   (alphabet.map fun s => (xs s).length).sum)

private theorem affine_sum (xs : List Nat) (a b : Int) :
    (xs.map fun (i : Nat) => a+b*(i : Int)).sum=a*(xs.length : Int)+b*(xs.sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Int.natCast_add,Int.natCast_succ,
      Int.mul_add,Int.mul_one]
    omega

theorem readHead_same (tr : ∀ a b c : S, a≤b → b≤c → a≤c)
    (ord : Ordered score d) (same : Same u v) (base : Token → Int) (step : Int) :
    readHead score base step u=readHead score base step v := by
  have moms := winning_moments tr ord same
  have counts (s : Token) := congrArg Prod.fst (moms s)
  have totals (s : Token) := congrArg Prod.snd (moms s)
  dsimp only at counts totals
  simp only [readHead,affine_sum,counts,totals]

#print axioms winning_moments
#print axioms score_order
#print axioms readHead_same
end Threshold.FractionalAttention.Profile
