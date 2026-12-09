import Std

/-! A concrete A₄ × ℤ₅ alphabet. Four points are the two-bit vectors.
Composition acts on the rightmost operand first. -/
namespace Research.TetrahedralGroup
abbrev Point := Bool × Bool

local instance (P : Point → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff _ Prod.forall.symm

local instance (P : Point → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff _ Prod.exists.symm

local instance (P : Fin 3 → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (P 0 ∨ P 1 ∨ P 2) (by
    constructor
    · rintro (h|h|h) <;> exact ⟨_,h⟩
    · rintro ⟨⟨v,hv⟩,h⟩
      have cases : v=0 ∨ v=1 ∨ v=2 := by omega
      rcases cases with h|h|h <;> subst v <;> first | exact Or.inl ‹_› | exact Or.inr (Or.inl ‹_›) | exact Or.inr (Or.inr ‹_›))

def add (p q : Point) : Point := (p.1 ^^ q.1,p.2 ^^ q.2)
def turn (p : Point) : Point := (p.2,p.1 ^^ p.2)
def rotate (r : Fin 3) (p : Point) : Point :=
  if r=0 then p else if r=1 then turn p else turn (turn p)

structure Symbol where
  shift : Point
  rot : Fin 3
  residue : Fin 5
  deriving DecidableEq, Repr

def unit : Symbol := ⟨(false,false),0,0⟩
def mul (a b : Symbol) : Symbol :=
  ⟨add a.shift (rotate a.rot b.shift),a.rot+b.rot,a.residue+b.residue⟩

def point (i : Fin 4) : Point := (decide (2≤i.val),decide (i.val%2=1))
def label (p : Point) : Fin 4 := ⟨2*p.1.toNat+p.2.toNat,by cases p with | mk x y => cases x <;> cases y <;> decide⟩
def action (a : Symbol) (i : Fin 4) := label (add a.shift (rotate a.rot (point i)))

theorem action_mul (a b : Symbol) (i : Fin 4) :
    action (mul a b) i = action a (action b i) := by
  cases a with | mk p r z =>
    cases b with | mk q s w =>
      change label (add (add p (rotate r q)) (rotate (r+s) (point i))) =
        label (add p (rotate r (point (label (add q (rotate s (point i)))))))
      decide +revert

/-- An explicit even permutation test, using the six possible inversions. -/
def evenImages (a b c d : Fin 4) : Prop :=
  [a,b,c,d].Nodup ∧ ((decide (b<a)).toNat + (decide (c<a)).toNat +
    (decide (d<a)).toNat + (decide (c<b)).toNat +
    (decide (d<b)).toNat + (decide (d<c)).toNat)%2=0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
/-- The image consists of exactly all even permutations on four points. -/
theorem represents_A4 (a b c d : Fin 4) :
    evenImages a b c d ↔ ∃ p : Point, ∃ r : Fin 3,
      let f := action ⟨p,r,0⟩
      [f 0,f 1,f 2,f 3]=[a,b,c,d] := by
  unfold evenImages
  dsimp only
  decide +revert

theorem faithful (p q : Point) (r s : Fin 3) :
    (∀ i, action ⟨p,r,0⟩ i=action ⟨q,s,0⟩ i) → p=q ∧ r=s := by decide +revert

def product (xs : List Symbol) := xs.foldl mul unit
def translate : Symbol := ⟨(true,false),0,0⟩
def cycle : Symbol := ⟨(false,false),1,0⟩

theorem noncommuting_words :
    product [translate,cycle,unit] ≠ product [cycle,translate,unit] := by decide

#print axioms represents_A4
#print axioms action_mul
end Research.TetrahedralGroup
