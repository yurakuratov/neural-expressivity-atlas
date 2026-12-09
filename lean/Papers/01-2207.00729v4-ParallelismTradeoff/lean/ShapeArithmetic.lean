import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterAssignments
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.NonuniformTC0

/-! Compile fixed arithmetic formulas for circuit dimensions to unit-counter
instructions. The input registers are preserved. Temporary registers depend
on the formula, and each holds a polynomial in the largest input. -/
namespace Threshold.Layout
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine

inductive Shape (α : Type) where
  | lit (n : Nat)
  | var (i : α)
  | operation (op : Assign.Operation) (x y : Shape α)
  | ifZero (test zero positive : Shape α)

namespace Shape
abbrev bin (op : Op) (x y : Shape α) := operation (.arith op) x y
abbrev bit (x i : Shape α) := operation .bit x i

instance : OfNat (Shape α) n := ⟨.lit n⟩
abbrev log2 (x : Shape α) := operation .logarithm x 0

instance : Add (Shape α) := ⟨.bin .plus⟩
instance : Mul (Shape α) := ⟨.bin .times⟩

/-- The exponent is fixed when constructing the register program. -/
def pow (x : Shape α) : Nat → Shape α
  | 0 => 1
  | k+1 => pow x k * x

def value (v : α → Nat) : Shape α → Nat
  | .lit n => n
  | .var i => v i
  | .operation op x y => op.value (value v x) (value v y)
  | .ifZero t z p => if value v t = 0 then value v z else value v p

@[simp] theorem value_lit : value v (.lit n) = n := rfl
@[simp] theorem value_var (i : α) : value v (.var i) = v i := rfl
@[simp] theorem value_nat {v : α → Nat} (n : Nat) : value v (OfNat.ofNat n : Shape α) = n := rfl
@[simp] theorem value_add (x y : Shape α) : value v (x+y) = value v x + value v y := rfl
@[simp] theorem value_mul (x y : Shape α) : value v (x*y) = value v x * value v y := rfl
@[simp] theorem value_pow (x : Shape α) (k : Nat) : value v (x.pow k) = (value v x)^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow,value_mul,ih,Nat.pow_succ]

def map (f : α → β) : Shape α → Shape β
  | .var j => .var (f j)
  | .lit n => .lit n
  | .operation op x y => .operation op (map f x) (map f y)
  | .ifZero t x y => .ifZero (map f t) (map f x) (map f y)

theorem value_map (e : Shape α) (f : α → β) (v : β → Nat) :
    (e.map f).value v = e.value (v ∘ f) := by
  induction e <;> simp_all [map,value,Function.comp_apply]

def bound (N : Nat) : Shape α → Nat
  | .var _ => N
  | .lit n => n
  | .operation _ x y => bound N x + bound N y + bound N x * bound N y
  | .ifZero t x y => bound N t + bound N x + bound N y

theorem bound_mono (e : Shape α) (h : A ≤ B) : e.bound A ≤ e.bound B := by
  induction e with
  | lit _ => exact Nat.le_refl _
  | var _ => exact h
  | operation _ _ _ ih jh => exact Nat.add_le_add (Nat.add_le_add ih jh) (Nat.mul_le_mul ih jh)
  | ifZero _ _ _ ih jh kh => exact Nat.add_le_add (Nat.add_le_add ih jh) kh

theorem bound_poly (e : Shape α) (P : Polynomial f) : Polynomial (fun n => e.bound (f n)) := by
  induction e with
  | var => exact P
  | lit v => exact .constant v
  | operation _ _ _ ih jh => exact .plus (.plus ih jh) (.times ih jh)
  | ifZero _ _ _ ih jh kh => exact .plus (.plus ih jh) kh

private theorem arith_le (op : Op) (hx : x ≤ a) (hy : y ≤ b) : op.apply x y ≤ a+b+a*b := by
  have product := Nat.mul_le_mul hx hy
  have div := Nat.div_le_self x y
  have rem := Nat.mod_le x y
  cases op
  · change x+y ≤ _; omega
  · change x*y ≤ _; omega
  · change x-y ≤ _; omega
  · change x/y ≤ _; omega
  · change x%y ≤ _; omega

private theorem op_le (op : Assign.Operation) (hx : x ≤ a) (hy : y ≤ b) :
    op.value x y ≤ a+b+a*b := by
  cases op with
  | arith op => exact arith_le op hx hy
  | cappedPower => exact Nat.le_trans (Arithmetic.cappedPower_le x y) (by omega)
  | logarithm => exact Nat.le_trans (Nat.log2_le_self x) (by omega)
  | bit =>
    change (x.testBit y).toNat ≤ _
    cases x with
    | zero => simp
    | succ x => have := ((x+1).testBit y).toNat_le; omega

theorem value_le (e : Shape α) (h : ∀ i, v i ≤ N) : e.value v ≤ e.bound N := by
  induction e with
  | var i => exact h i
  | lit n => exact Nat.le_refl _
  | operation op x y ih jh => exact op_le op ih jh
  | ifZero t x y _ jh kh => simp only [value,bound]; split <;> omega

/-- Scratch registers strictly above the result register. -/
def extra : Shape α → Nat
  | .lit _ | .var _ => 0
  | .operation _ x y => max x.extra (1+y.extra)
  | .ifZero t x y => max t.extra (max x.extra y.extra)

def code (e : Shape α) (addr : α → Fin R) (base : Nat) (room : base+e.extra < R) : Assign.Code R :=
  let dst : Fin R := ⟨base,by omega⟩
  match e with
  | .lit n => Assign.set dst (.const n)
  | .var i => Assign.set dst (.reg (addr i))
  | .operation op x y =>
    have h : base+max x.extra (1+y.extra) < R := room
    let right : Fin R := ⟨base+1,by omega⟩
    (code x addr base (by omega)).seq ((code y addr (base+1) (by omega)).seq
      (.assign op dst (.reg dst) (.reg right)))
  | .ifZero t x y =>
    have h : base+max t.extra (max x.extra y.extra) < R := room
    (code t addr base (by omega)).seq (.ifZero dst (code x addr base (by omega)) (code y addr base (by omega)))

/-- The compiler leaves every lower register untouched, even across a branch. -/
theorem code_spec (e : Shape α) (addr : α → Fin R) (base : Nat) (room : base+e.extra < R)
    (low : ∀ i, (addr i).val<base) (d : Data R) (read : ∀ i, d.regs (addr i)=v i)
    (bounded : ∀ i, v i ≤ N) (cap : e.bound N ≤ M) :
    let c := e.code addr base room
    c.Safe d M ∧ (c.eval d).regs ⟨base,by omega⟩ = e.value v ∧
      ∀ i : Fin R, i.val<base → (c.eval d).regs i=d.regs i := by
  induction e generalizing base d with
  | lit n =>
    simp only [code,Assign.set,Assign.Code.Safe,Assign.Operand.val,Assign.Operation.value,Op.apply,
      Nat.zero_le, true_and,Assign.Code.eval,Data.write,put_get,value]
    refine ⟨⟨cap,cap⟩,rfl,fun i hi => ite_eq_right ?_⟩
    intro eq; exact (Nat.ne_of_lt hi) (congrArg Fin.val eq)
  | var j =>
    simp only [code,Assign.set,Assign.Code.Safe,Assign.Operand.val,Assign.Operation.value,Op.apply,
      Nat.zero_le,true_and,Assign.Code.eval,Data.write,put_get,value,read]
    have fit := Nat.le_trans (bounded j) cap
    refine ⟨⟨fit,fit⟩,rfl,fun i hi => ite_eq_right ?_⟩
    intro eq; exact (Nat.ne_of_lt hi) (congrArg Fin.val eq)
  | operation op x y left right =>
    change base+max x.extra (1+y.extra)<R at room
    change x.bound N+y.bound N+x.bound N*y.bound N ≤ M at cap
    let dx := (x.code addr base (by omega)).eval d
    obtain ⟨sx,vx,keepx⟩ := left base (by omega) low d read (by omega)
    obtain ⟨sy,vy,keepy⟩ := right (base+1) (by omega) (fun i => by have := low i; omega) dx
      (fun i => (keepx (addr i) (low i)).trans (read i)) (by omega)
    let dst : Fin R := ⟨base,by omega⟩
    let other : Fin R := ⟨base+1,by omega⟩
    let dy := (y.code addr (base+1) (by omega)).eval dx
    have xx : dy.regs dst=x.value v := (keepy dst (by dsimp [dst]; omega)).trans vx
    have yy : dy.regs other=y.value v := vy
    have fx := x.value_le bounded
    have fy := y.value_le bounded
    have result := Nat.le_trans (op_le op fx fy) cap
    refine ⟨⟨sx,sy,?_⟩,?_,?_⟩
    · change dy.regs dst ≤ M ∧ dy.regs other ≤ M ∧ op.value (dy.regs dst) (dy.regs other) ≤ M
      rw [xx,yy]; exact ⟨by omega,by omega,result⟩
    · change (dy.write dst (op.value (dy.regs dst) (dy.regs other))).regs dst = op.value _ _
      simp [Data.write,xx,yy]
    · intro i hi
      have ne : i≠dst := fun h => by subst i; exact Nat.lt_irrefl _ hi
      change (dy.write dst _).regs i=_
      simp only [Data.write,put,ite_eq_right ne]
      exact (keepy i (by omega)).trans (keepx i hi)
  | ifZero t x y test left right =>
    change base+max t.extra (max x.extra y.extra)<R at room
    change t.bound N + x.bound N + y.bound N ≤ M at cap
    let dt := (t.code addr base (by omega)).eval d
    obtain ⟨st,vt,keep⟩ := test base (by omega) low d read (by omega)
    have rd i : dt.regs (addr i)=v i := (keep _ (low i)).trans (read i)
    simp only [code,Assign.Code.Safe,Assign.Code.eval,value,vt]
    by_cases h : t.value v=0
    · simp only [h,ite_eq_left] at *
      obtain ⟨ok,val,kept⟩ := left base (by omega) low dt rd (by omega)
      exact ⟨⟨st,ok⟩,val,fun i hi => (kept i hi).trans (keep i hi)⟩
    · simp only [h] at *
      obtain ⟨ok,val,kept⟩ := right base (by omega) low dt rd (by omega)
      exact ⟨⟨st,ok⟩,val,fun i hi => (kept i hi).trans (keep i hi)⟩

end Shape
end Threshold.Layout
