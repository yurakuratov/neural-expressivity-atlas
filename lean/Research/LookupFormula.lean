import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LocalLookupProgram
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ShapeArithmetic

/-! Schedule a local word formula in a fixed register frame. Evaluating
the larger operand first reduces scratch usage even for division, where
the final instruction must preserve operand order. -/
namespace Research.LookupFormula
open Threshold.Layout (Shape)
open SharedDNF.UniformDNF.Controller.CounterMachine

def extra : Shape α → Nat
  | .operation _ x y => if extra x < extra y then max (extra y) (1+extra x) else max (extra x) (1+extra y)
  | .ifZero t x y => max (extra t) (max (extra x) (extra y))
  | _ => 0

structure Evaluation (e : Shape α) (addr : α → Fin R) (base : Nat) (valid : base<R) where
  code : Assign.Code R
  correct : ∀ {M N v} (d : Data R), (∀ i, (addr i).val<base) → (∀ i, d.regs (addr i)=v i) →
    (∀ i, v i≤N) → e.bound N≤M → code.Safe d M ∧ (code.eval d).regs ⟨base,valid⟩=e.value v ∧
    ∀ j : Fin R, j.val<base → (code.eval d).regs j=d.regs j

private def leaf (e : Shape α) (addr : α → Fin R) (base : Nat) (h : base+e.extra<R) :
    Evaluation e addr base (by omega) :=
  ⟨e.code addr base h,fun d lo read bound cap => e.code_spec addr base h lo d read bound cap⟩

private def pair (x y : Shape α) (op : Assign.Operation) (rev : Bool)
    (a : Evaluation x addr base h) (b : Evaluation y addr (base+1) h')
    : Evaluation (if rev then .operation op y x else .operation op x y) addr base h := by
  let dst : Fin _ := ⟨base,h⟩
  let tmp : Fin _ := ⟨base+1,h'⟩
  let l := if rev then tmp else dst
  let r := if rev then dst else tmp
  refine ⟨a.code.seq (b.code.seq (.assign op dst (.reg l) (.reg r))),?_⟩
  intro M N v d lo read bound cap
  have cx : x.bound N≤M := by cases rev <;> simp [Shape.bound] at cap <;> omega
  have cy : y.bound N≤M := by cases rev <;> simp [Shape.bound] at cap <;> omega
  obtain ⟨sa,va,ka⟩ := a.correct d lo read bound cx
  obtain ⟨sb,vb,kb⟩ := b.correct (a.code.eval d) (fun i => by have := lo i; omega)
    (fun i => (ka _ (lo i)).trans (read i)) bound cy
  let z := b.code.eval (a.code.eval d)
  have vx : z.regs dst=x.value v := (kb dst (by simp [dst])).trans va
  have vy : z.regs tmp=y.value v := vb
  have result := (if rev then Shape.operation op y x else Shape.operation op x y).value_le bound
  have eq : op.value (z.regs l) (z.regs r) = (if rev then Shape.operation op y x else Shape.operation op x y).value v := by
    cases rev <;> simp [l,r,vx,vy,Shape.value]
  refine ⟨⟨sa,sb,?_,?_,eq ▸ Nat.le_trans result cap⟩,?_,?_⟩
  · change z.regs l≤M
    cases rev <;> simp only [l,Bool.false_eq_true,ite_false,ite_true,vx,vy]
    · exact Nat.le_trans (x.value_le bound) cx
    · exact Nat.le_trans (y.value_le bound) cy
  · change z.regs r≤M
    cases rev <;> simp only [r,Bool.false_eq_true,ite_false,ite_true,vx,vy]
    · exact Nat.le_trans (y.value_le bound) cy
    · exact Nat.le_trans (x.value_le bound) cx
  · exact (put_get ..).trans eq
  · intro i hi
    have ne : i≠dst := fun hh => Nat.ne_of_lt hi (congrArg Fin.val hh)
    change (z.write dst _).regs i=_
    simp only [Data.write,put,ite_eq_right ne]
    exact (kb i (by omega)).trans (ka i hi)

def compile (e : Shape α) (addr : α → Fin R) (base : Nat) (room : base+extra e<R) :
    Evaluation e addr base (by omega) :=
  match e with
  | .lit n => leaf (.lit n) addr base room
  | .var j => leaf (.var j) addr base room
  | .operation op x y => by
    by_cases swap : extra x < extra y
    · simp only [extra,ite_eq_left swap] at room
      exact pair y x op true (compile y addr base (by omega)) (compile x addr (base+1) (by omega))
    · simp only [extra,ite_eq_right swap] at room
      exact pair x y op false (compile x addr base (by omega)) (compile y addr (base+1) (by omega))
  | .ifZero t x y => by
    change base+max (extra t) (max (extra x) (extra y))<R at room
    let a := compile t addr base (by omega)
    let b := compile x addr base (by omega)
    let c := compile y addr base (by omega)
    let dst : Fin R := ⟨base,by omega⟩
    refine ⟨a.code.seq (.ifZero dst b.code c.code),?_⟩
    intro M N v d lo read bound cap
    change t.bound N+x.bound N+y.bound N≤M at cap
    obtain ⟨ok,val,keep⟩ := a.correct (M:=M) d lo read bound (by omega)
    have read' i := (keep (addr i) (lo i)).trans (read i)
    change (a.code.eval d).regs dst = _ at val
    simp only [Shape.value,Assign.Code.Safe,Assign.Code.eval,val]
    split
    · obtain ⟨ok',out,kept⟩ := b.correct (M:=M) _ lo read' bound (by omega)
      exact ⟨⟨ok,ok'⟩,out,fun j hj => (kept j hj).trans (keep j hj)⟩
    · obtain ⟨ok',out,kept⟩ := c.correct (M:=M) _ lo read' bound (by omega)
      exact ⟨⟨ok,ok'⟩,out,fun j hj => (kept j hj).trans (keep j hj)⟩

end Research.LookupFormula
