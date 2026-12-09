import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalDepthOne

/-! Instantiate the two-layer lower bound at the exact coordinate i/N.
The matrices use common positive denominators. Query, key, value and pool
rows below retain their integer numerators across all positions of a word.
The positive score denominator is common to all compared keys. -/
namespace Threshold.FractionalAttention.Profile
open Prefix

/-- A numerator row on the one-hot symbol vector and one position field. -/
structure Row where
  symbol : Token → Int
  pos : Int

/-- Applying the row to (oneHot s,i/N) with weight denominator D gives
this numerator divided by N*D. -/
def Row.num (a : Row) (N : Nat) (s : Token) (i : Nat) : Int :=
  a.symbol s*(N : Int)+a.pos*(i : Int)

structure Matrix (rows : Nat) where
  row : Fin rows → Row
  denom : Nat
  positive : 0<denom

structure Projections (keys values : Nat) where
  Q : Matrix keys
  K : Matrix keys
  V : Matrix values

def Projections.line (p : Projections k v) (N : Nat) (s : Token) : QueryLine k :=
  ⟨fun l => (p.Q.row l).symbol s*(N : Int),fun l => (p.Q.row l).pos,
   fun l t => (p.K.row l).symbol t*(N : Int),fun l => (p.K.row l).pos⟩

def Projections.dot (p : Projections k v) (N : Nat) (s t : Token) (i j : Nat) :=
  ((List.finRange k).map fun l => (p.Q.row l).num N s i*(p.K.row l).num N t j).sum

private theorem unit_position (i : Nat) : position (1 : Int) i=(i : Int) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [position,ih,Int.natCast_succ]

theorem Projections.exact_score (p : Projections k v) (N : Nat) (s t : Token) (i j : Nat) :
    score ((p.line N s).head i) 1 t j=p.dot N s t i j := by
  let terms := fun l => (p.Q.row l).num N s i*(p.K.row l).num N t j
  change ((List.finRange k).map _).foldr (·+·) 0=_
  have entry (l : Fin k) :
      ((p.line N s).head i).query l *
        (((p.line N s).head i).keySymbol l t + ((p.line N s).head i).keyPosition l*position 1 j)=terms l := by
    simp only [line,QueryLine.head,terms,Row.num,unit_position,Int.mul_comm (i : Int)]
  change ((List.finRange k).map _).foldr (·+·) 0=((List.finRange k).map terms).sum
  simp only [entry]
  induction (List.finRange k) with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- An unreduced rational numerator and positive denominator for pooling.
A head with no winner is assigned the totalized value zero. -/
structure Fraction where
  num : Int
  den : Nat
  positive : 0<den

def Fraction.ofPair (n : Int) (d : Nat) : Fraction :=
  if h : 0<d then ⟨n,d,h⟩ else ⟨0,1,by decide⟩

def Fraction.add (a b : Fraction) : Fraction :=
  ⟨a.num*b.den+b.num*a.den,a.den*b.den,Nat.mul_pos a.positive b.positive⟩

/-- Each pooling row has a shared weight denominator, which cancels in
the threshold comparison with zero. A bias can be added to every symbol
coefficient. -/
structure RationalLayer (h k v f : Nat) where
  projections : Fin h → Projections k v
  residual : Fin f → Row
  weight : Fin f → Fin h → Fin v → Int

def RationalLayer.headTotal (l : RationalLayer h k v f) (N : Nat) (c : Fin f)
    (heads : Coordinates h v) : Fraction :=
  ((List.finRange h).flatMap fun a => (List.finRange v).map fun b =>
    let (num,count) := heads a b
    Fraction.ofPair (l.weight c a b*num) (N*(l.projections a).V.denom*count)).foldr Fraction.add ⟨0,1,by decide⟩

/-- Compare (residual.num/N) + total with zero by cross multiplication. -/
def RationalLayer.poolTest (l : RationalLayer h k v f) (N : Nat) (s : Token) (c : Fin f)
    (heads : Coordinates h v) : Test :=
  let total := l.headTotal N c heads
  let row := l.residual c
  (⟨0,0⟩,⟨row.symbol s*(N : Int)*total.den+total.num*(N : Int),row.pos*total.den⟩)

def RationalLayer.compile (l : RationalLayer h k v f) (N : Nat) : ThresholdLayer h k v f where
  query a := (l.projections a).line N
  step _ := 1
  base a c s := ((l.projections a).V.row c).symbol s*(N : Int)
  delta a c := ((l.projections a).V.row c).pos
  threshold := l.poolTest N

theorem RationalLayer.pool_exact (l : RationalLayer h k v f) (N i : Nat) (s : Token) (c : Fin f)
    (heads : Coordinates h v) :
    let total := l.headTotal N c heads
    (l.poolTest N s c heads).holds i ↔ 0≤(l.residual c).num N s i*total.den+total.num*(N : Int) := by
  dsimp only [poolTest,Test.holds,Line.atPos,Row.num]
  simp only [Int.mul_zero,Int.add_zero,Int.add_mul,Int.mul_comm (i : Int) (_*_),
    Int.mul_right_comm _ (i : Int)]
  omega

theorem RationalLayer.head_exact (l : RationalLayer h k v f) (w : List Token) (s : Token) (i : Nat)
    (a : Fin h) (c : Fin v) :
    (l.compile w.length).coordinates w s i a c=
      readHead (fun t j => (l.projections a).dot w.length s t i j)
        (fun t => ((l.projections a).V.row c).symbol t*(w.length : Int))
        ((l.projections a).V.row c).pos w := by
  unfold ThresholdLayer.coordinates
  simp only [compile]
  congr 1
  funext t j
  exact Projections.exact_score ..

theorem no_rational_two_layer (l : RationalLayer h k v f) (s : Saturated (Fin f → Bool) h' v') :
    ¬ SolvesCVP 1 (fun w => (l.compile w.length).runTwo s.reader w) :=
  no_length_family l.compile (fun _ => s.reader)

#print axioms Projections.exact_score
#print axioms RationalLayer.head_exact
#print axioms RationalLayer.pool_exact
#print axioms no_rational_two_layer
end Threshold.FractionalAttention.Profile
