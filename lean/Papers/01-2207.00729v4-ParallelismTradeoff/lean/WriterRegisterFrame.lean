import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixGateQuery

namespace Threshold.Layout.TapeWriter.Frame
open SharedDNF.UniformDNF.Controller.CounterMachine
open Assign (Operand Operation Code)

/-- A caller's named registers followed by the private registers of a
subroutine. Both use the same physical input. -/
def join (d : Data R) (z : Data S) : Data (R+S) := ⟨z.input,Fin.addCases d.regs z.regs⟩

abbrev left (S : Nat) (i : Fin R) : Fin (R+S) := i.castAdd S
abbrev right (R : Nat) (j : Fin S) : Fin (R+S) := Fin.natAdd R j

@[simp] theorem left_reg (d : Data R) (z : Data S) (i : Fin R) : (join d z).regs (left S i)=d.regs i :=
  by simp [join,left]
@[simp] theorem right_reg (d : Data R) (z : Data S) (i : Fin S) : (join d z).regs (right R i)=z.regs i :=
  by simp [join,right]

theorem fits (d : Data R) (z : Data S) (hd : d.Fits M) (hz : z.Fits M) : (join d z).Fits M :=
  Fin.addCases (fun i => by simpa using hd i) (fun j => by simpa using hz j)

private theorem right_inj (R : Nat) (i j : Fin S) (h : right R i=right R j) : i=j := by
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem apart (i : Fin R) (j : Fin S) : left S i≠right R j := by
  intro h; have e : i.val=R+j.val := congrArg Fin.val h; have := i.isLt; omega

theorem write_right (d : Data R) (z : Data S) (i : Fin S) (v : Nat) :
    (join d z).write (right R i) v=join d (z.write i v) := by
  apply Data.eq_regs
  · rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simp only [LookupWires.reg_write,ite_eq_right (apart j i),left_reg]
    · by_cases h : j=i
      · subst j; simp [LookupWires.reg_write]
      · simp only [LookupWires.reg_write,ite_eq_right h,ite_eq_right (fun e => h (right_inj R j i e)),right_reg]

theorem write_left (d : Data R) (z : Data S) (i : Fin R) (v : Nat) :
    (join d z).write (left S i) v=join (d.write i v) z := by
  apply Data.eq_regs
  · rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · by_cases h : j=i
      · subst j; simp [LookupWires.reg_write]
      · have ne : left S j≠left S i := fun eq => h (Fin.ext (congrArg (fun q : Fin (R+S) => q.val) eq))
        simp only [LookupWires.reg_write,ite_eq_right h,ite_eq_right ne,left_reg]
    · simp only [LookupWires.reg_write,ite_eq_right (Ne.symm (apart i j)),right_reg]

/-- Relocate an actual subroutine or a wipe to the private registers. -/
def call (R : Nat) (b : Block S) : Block ((R+S)+5) := (b.rename (right R)).rename Assign.reg

theorem call_run (d : Data R) {z e : Data S} (fit : d.Fits M) {b : Block S} (go : Exec M b z ts e) :
    Exec M (call R b) (Assign.store (join d z)) ts (Assign.store (join d e)) := by
  have overlay (x : Data S) : (join d z).overlay (right R) x=join d x := by
    apply overlay_eq (right_inj R) _ _ _ rfl (fun j => (right_reg ..).symm)
    refine Fin.addCases (fun i _ => ?_) (fun j miss => False.elim (miss j rfl))
    rw [left_reg,left_reg]
  have exec := go.rename (right R) (right_inj R) (join d z) (fits d z fit go.start)
  rw [overlay,overlay] at exec
  exact Assign.store_run exec

private def liftOp (f : Fin R → Fin W) : Operand R → Operand W
  | .const n => .const n
  | .reg i => .reg (f i)

def load (dst : Fin S) (op : Operation) (x y : Operand R) : Block ((R+S)+5) :=
  (Code.assign op (right R dst) (liftOp (left S) x) (liftOp (left S) y)).block

def save (dst : Fin R) (op : Operation) (x y : Operand S) : Block ((R+S)+5) :=
  (Code.assign op (left S dst) (liftOp (right R) x) (liftOp (right R) y)).block

theorem load_run (d : Data R) (z : Data S) (hd : d.Fits M) (hz : z.Fits M) (dst : Fin S) (op : Operation)
    (x y : Operand R) (hx : x.val d≤M) (hy : y.val d≤M) (h : op.value (x.val d) (y.val d)≤M) :
    Exec M (load dst op x y) (Assign.store (join d z)) [] (Assign.store (join d (z.write dst (op.value (x.val d) (y.val d))))) := by
  have val (o : Operand R) : (liftOp (left S) o).val (join d z)=o.val d := by cases o <;> simp [liftOp,Operand.val]
  let code := Code.assign op (right R dst) (liftOp (left S) x) (liftOp (left S) y)
  have exec := (code.run (join d z) (fits d z hd hz) (by simp only [code,Code.Safe,val]; exact ⟨hx,hy,h⟩)).1
  simpa only [code,Code.eval,val,write_right] using! exec

theorem save_run (d : Data R) (z : Data S) (hd : d.Fits M) (hz : z.Fits M) (dst : Fin R) (op : Operation)
    (x y : Operand S) (hx : x.val z≤M) (hy : y.val z≤M) (h : op.value (x.val z) (y.val z)≤M) :
    Exec M (save dst op x y) (Assign.store (join d z)) [] (Assign.store (join (d.write dst (op.value (x.val z) (y.val z))) z)) := by
  have val (o : Operand S) : (liftOp (right R) o).val (join d z)=o.val z := by cases o <;> simp [liftOp,Operand.val]
  let code := Code.assign op (left S dst) (liftOp (right R) x) (liftOp (right R) y)
  have exec := (code.run (join d z) (fits d z hd hz) (by simp only [code,Code.Safe,val]; exact ⟨hx,hy,h⟩)).1
  simpa only [code,Code.eval,val,write_left] using! exec

end Threshold.Layout.TapeWriter.Frame
