import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterController

/-! Non-destructive arithmetic on the named registers of a counter program.
Five shared scratch registers suffice, including when the destination is an
operand. All instructions assemble to the existing binary work tapes. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine.Assign

private def setNat (i : Fin R) : Nat → Block R
  | 0 => .skip
  | k+1 => .seq (setNat i k) (.inc i)

private theorem literal_run (s : Data R) (i : Fin R) (h : s.Fits M) (cap : s.regs i+k ≤ M) :
    Exec M (setNat i k) s [] (s.write i (s.regs i+k)) := by
  induction k with
  | zero => simp only [Nat.add_zero,write_current]; exact .skip h
  | succ k ih =>
    have same : (s.write i (s.regs i+k)).inc i = s.write i (s.regs i+(k+1)) := by
      simp [Data.inc,Data.write,Nat.add_assoc]
    exact .seq (ih (by omega)) (same ▸ Exec.inc (write_fits h (by omega)) (same ▸ write_fits h cap))

def clear (i : Fin R) : Block R := .loop (.dec i) .skip

theorem clear_run (d : Data R) (i : Fin R) (ok : d.Fits M) :
    Exec M (clear i) d [] (d.write i 0) := by
  generalize count : d.regs i = k
  induction k generalizing d with
  | zero =>
    rw [← count,write_current]
    exact .stop ok (by simp [Probe.take,count])
  | succ k ih =>
    have cap : k ≤ M := by have := ok i; omega
    have take : (Probe.dec i).take d = some (d.write i k) := by simp [Probe.take,count,Data.write]
    have rest := ih (d.write i k) (write_fits ok cap) (by simp [Data.write])
    simpa [clear,Data.write] using Exec.again (u := []) ok take (.skip (write_fits ok cap)) rest

private def transfer (i j : Fin R) : Block R := .loop (.dec i) (.inc j)

private theorem transfer_run (s : Data R) (i j : Fin R) (ne : i ≠ j) (ok : s.Fits M)
    (cap : s.regs j+s.regs i ≤ M) :
    Exec M (transfer i j) s [] ((s.write i 0).write j (s.regs j+s.regs i)) := by
  generalize cnt : s.regs i = a at cap ⊢
  induction a generalizing s with
  | zero =>
    rw [Nat.add_zero,← cnt,write_current,write_current]
    exact .stop ok (by simp [Probe.take,cnt])
  | succ a ih =>
    let t := s.write i a
    have small : a ≤ M := by omega
    have v : t.regs j = s.regs j := by simp [t,Data.write,put,Ne.symm ne]
    have inc : t.inc j = t.write j (s.regs j+1) := by simp [Data.inc,Data.write,v]
    have fit : (t.inc j).Fits M := inc ▸ write_fits (write_fits ok small) (by omega)
    have vc : (t.inc j).regs i = a := by rw [inc]; simp [t,Data.write,put,ne]
    have recurred := ih (t.inc j) fit vc (by rw [inc]; simp [Data.write]; omega)
    have finish : (((t.inc j).write i 0).write j ((t.inc j).regs j+a)) =
        (s.write i 0).write j (s.regs j+(a+1)) := by
      refine Data.eq_regs ?_ ?_
      · rfl
      · intro x
        by_cases e : x = i <;> by_cases f : x = j <;>
        simp_all [Data.inc,t,Data.write,put,Nat.add_assoc,Nat.add_comm]
    rw [finish] at recurred
    exact Exec.again (u := []) ok (by simp [Probe.take,cnt,Data.write]) (.inc (write_fits ok small) fit) recurred

inductive Operand (R : Nat) where
  | const (n : Nat)
  | reg (i : Fin R)

def Operand.val (d : Data R) : Operand R → Nat
  | .const n => n
  | .reg i => d.regs i

/-- Four arithmetic scratch cells plus one extra for evaluating the second
operand without disturbing the first. -/
def store (d : Data R) : Data (R+5) := ⟨d.input,Fin.addCases d.regs (fun _ => 0)⟩

def reg (i : Fin R) : Fin (R+5) := i.castAdd 5

private def tmp (i : Fin 5) : Fin (R+5) := Fin.natAdd R i

@[simp] theorem store_reg (d : Data R) (i : Fin R) : (store d).regs (reg i) = d.regs i :=
  by simp [store,reg]
@[simp] private theorem store_tmp (d : Data R) (i : Fin 5) : (store d).regs (tmp i) = 0 :=
  by simp [store,tmp]

theorem store_fits (h : d.Fits M) : (store d).Fits M :=
  Fin.addCases (fun i => by simpa [store] using h i) (fun i => by simp [store])

theorem store_write (d : Data R) (i : Fin R) (v : Nat) : store (d.write i v) = (store d).write (reg i) v := by
  apply Data.eq_regs
  · rfl
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · by_cases e : j=i
    · simp [e,Data.write,store,reg,put]
    · have ne : Fin.castAdd 5 j ≠ Fin.castAdd 5 i := fun h => e (Fin.ext (congrArg (fun z : Fin (R+5) => z.val) h))
      simp [Data.write,store,reg,put,e,ne]
  · have ne : Fin.natAdd R j ≠ reg i := by intro eq; have val := congrArg Fin.val eq; change R+j.val=i.val at val; omega
    simp [store,Data.write,put,ne]

private def readAt (v : Operand R) (base : Nat) (h : base+4 ≤ R+5) : Block (R+5) :=
  match v with
  | .const n => setNat ⟨base,by omega⟩ n
  | .reg i => expression (.input .one) (fun _ => reg i) base h

private theorem readAt_run (v : Operand R) (base : Nat) (h : base+4 ≤ R+5) (s : Data (R+5))
    (d : Data R) (hd : ∀ i, s.regs (reg i) = d.regs i) (wb : R ≤ base) (ok : s.Fits M) (free : s.Free base)
    (cap : v.val d ≤ M) :
    Exec M (readAt v base h) s [] (s.write ⟨base,by omega⟩ (v.val d)) := by
  cases v with
  | const n =>
    have empty := free (⟨base,by omega⟩ : Fin (R+5)) (Nat.le_refl _)
    simpa [readAt,Operand.val,empty] using literal_run s ⟨base,by omega⟩ ok (k := n) (by simpa [empty,Operand.val] using cap)
  | reg i =>
    exact expression_run (.input .one) (fun _ => reg i) base h s ok
      (fun _ => by have := i.isLt; change i.val < base; omega) (fun _ => hd i) free cap

/-- Binary arithmetic, bit selection and floor logarithm share four work registers. -/
inductive Operation where
  | arith (op : Op)
  | bit
  | logarithm
  | cappedPower

def Operation.value : Operation → Nat → Nat → Nat
  | .arith op => op.apply
  | .bit => fun a b => (a.testBit b).toNat
  | .cappedPower => Arithmetic.cappedPower
  | .logarithm => fun a _ => a.log2

private def Operation.block : Operation → Block 4
  | .arith op => Arithmetic.eval op
  | .bit => Arithmetic.digit
  | .cappedPower => Arithmetic.cappedPowerBlock
  | .logarithm => Arithmetic.logarithm

def binary (op : Operation) (dst : Fin R) (x y : Operand R) : Block (R+5) :=
  .seq (readAt x R (by omega)) (.seq (readAt y (R+1) (by omega))
    (.seq (op.block.rename (port R (by omega))) (.seq (clear (reg dst)) (transfer (tmp 0) (reg dst)))))

theorem binary_run (op : Operation) (dst : Fin R) (x y : Operand R) (d : Data R)
    (hd : d.Fits M) (hx : x.val d ≤ M) (hy : y.val d ≤ M) (hz : op.value (x.val d) (y.val d) ≤ M) :
    Exec M (binary op dst x y) (store d) [] (store (d.write dst (op.value (x.val d) (y.val d)))) := by
  let s := store d
  have ok := store_fits hd
  have free : s.Free R := by
    refine Fin.addCases (fun i h => False.elim (by have := i.isLt; change R ≤ i.val at h; omega))
      (fun _ _ => store_tmp ..)
  let s1 := s.write (tmp 0) (x.val d)
  have low (i : Fin R) : reg i ≠ tmp (R := R) 0 := by
    intro eq; have := congrArg Fin.val eq; change i.val = R+0 at this; omega
  have fields (i : Fin R) : s1.regs (reg i) = d.regs i := by simp [s1,s,Data.write,put,low]
  have free1 : s1.Free (R+1) := by
    intro i hi
    have ne : i ≠ tmp 0 := by intro eq; subst i; change R+1 ≤ R+0 at hi; omega
    simp [s1,Data.write,put,ne,free i (by omega)]
  let z := op.value (x.val d) (y.val d)
  have calcRun : Exec M op.block (Arithmetic.frame (small d.input) ⟨x.val d,y.val d,0,0⟩) []
      (Arithmetic.frame (small d.input) ⟨z,0,0,0⟩) := by
    cases op with
    | arith a => exact Arithmetic.eval_run a (fun i => i.elim0) hx hy hz
    | bit => exact Arithmetic.digit_run (fun i => i.elim0) hx hy
    | cappedPower => exact Arithmetic.cappedPower_run (fun i => i.elim0) hx hy
    | logarithm => exact Arithmetic.logarithm_run (fun i => i.elim0) hx hy
  have calcStep := call_run (s := s) (base := R) (by omega) ok free hx hy calcRun
  let v := s.write (tmp 0) z
  have vr := clear_run v (reg dst) calcStep.finish
  let empty := v.write (reg dst) 0
  have old : empty.regs (tmp 0) = z := by simp [empty,v,Data.write,put,Ne.symm (low dst)]
  have emp : empty.regs (reg dst) = 0 := by simp [empty,Data.write]
  have moved := transfer_run empty (tmp 0) (reg dst) (Ne.symm (low dst)) vr.finish (by simpa [old,emp] using hz)
  have finish : (empty.write (tmp 0) 0).write (reg dst) (empty.regs (reg dst)+empty.regs (tmp 0)) =
      store (d.write dst z) := by
    rw [old,emp,Nat.zero_add,store_write]
    apply Data.eq_regs
    · rfl
    intro i; by_cases a : i=reg dst <;> by_cases b : i=tmp 0 <;> simp_all [s,empty,v,Data.write,put]
  rw [finish] at moved
  exact .seq (readAt_run x R (by omega) s d (store_reg d) (by omega) ok free hx)
    (.seq (readAt_run y (R+1) (by omega) s1 d fields (by omega) (write_fits ok hx) free1 hy)
      (.seq calcStep (.seq vr moved)))

/-- Execute an existing program on the named registers, preserving the five
zero scratch registers needed by subsequent arithmetic assignments. -/
theorem store_run {d e : Data R} (run : Exec M b d ts e) :
    Exec M (b.rename reg) (store d) ts (store e) := by
  have inj (i j : Fin R) (h : reg i=reg j) : i=j := Fin.ext (congrArg (fun q : Fin (R+5) => q.val) h)
  have overlay (u : Data R) : (store d).overlay reg u = store u := by
    apply overlay_eq inj _ _ _ rfl
    · intro i; exact (store_reg u i).symm
    · refine Fin.addCases (fun i off => False.elim (off i rfl)) (fun i _ => ?_)
      exact (store_tmp d i).trans (store_tmp u i).symm
  simpa only [overlay] using run.rename reg inj (store d) (store_fits run.start)

/-- Bounded assignments and non-destructive tests on named registers. -/
inductive Code (R : Nat) where
  | skip
  | assign (op : Operation) (dst : Fin R) (x y : Operand R)
  | seq (a b : Code R)
  | ifZero (test : Fin R) (zero positive : Code R)

def Code.eval (p : Code R) (d : Data R) : Data R :=
  match p with
  | .skip => d
  | .assign op i x y => d.write i (op.value (x.val d) (y.val d))
  | .seq a b => b.eval (a.eval d)
  | .ifZero i z p => if d.regs i = 0 then z.eval d else p.eval d

def Code.Safe (p : Code R) (d : Data R) (M : Nat) : Prop :=
  match p with
  | .skip => True
  | .assign op _ x y => x.val d ≤ M ∧ y.val d ≤ M ∧ op.value (x.val d) (y.val d) ≤ M
  | .seq a b => a.Safe d M ∧ b.Safe (a.eval d) M
  | .ifZero i z p => if d.regs i = 0 then z.Safe d M else p.Safe d M

def Code.block : Code R → Block (R+5)
  | .skip => .skip
  | .assign op i x y => binary op i x y
  | .seq a b => .seq a.block b.block
  | .ifZero i z p => .branch (.dec (reg i)) ((Block.inc (reg i)).seq p.block) z.block

theorem Code.run (p : Code R) (d : Data R) (fit : d.Fits M) (ok : p.Safe d M) :
    Exec M p.block (store d) [] (store (p.eval d)) ∧ (p.eval d).Fits M := by
  induction p generalizing d with
  | skip => exact ⟨.skip (store_fits fit),fit⟩
  | assign op dst x y => exact ⟨binary_run op dst x y d fit ok.1 ok.2.1 ok.2.2,write_fits fit ok.2.2⟩
  | seq a b ia ib =>
    obtain ⟨left,f⟩ := ia d fit ok.1
    obtain ⟨right,g⟩ := ib _ f ok.2
    exact ⟨.seq left right,g⟩
  | ifZero i z p iz ip =>
    cases val : d.regs i with
    | zero =>
      obtain ⟨run,last⟩ := iz d fit (by simpa only [Code.Safe,val,ite_true] using ok)
      simp only [Code.eval,val,ite_true]
      exact ⟨.no (by simp [Probe.take,val]) run,last⟩
    | succ n =>
      obtain ⟨run,last⟩ := ip d fit (by simpa only [Code.Safe,val,Nat.succ_ne_zero,ite_false] using ok)
      let s := store d
      have count : s.regs (reg i)=n+1 := (store_reg ..).trans val
      have take : (Probe.dec (reg i)).take s = some (s.write (reg i) n) := by simp [Probe.take,count,Data.write]
      have restore : (s.write (reg i) n).inc (reg i)=s := by
        simp only [Data.write,Data.inc,put_get,put_twice,← count,put_self]
      have bound := fit i
      have inc := Exec.inc (r := reg i) (write_fits (i := reg i) (store_fits fit) (show n ≤ M by omega))
        (show ((s.write (reg i) n).inc (reg i)).Fits M by rw [restore]; exact store_fits fit)
      rw [restore] at inc
      simp only [Code.eval,val,Nat.succ_ne_zero,ite_false]
      exact ⟨.yes (store_fits fit) take (.seq inc run),last⟩

def set (i : Fin R) (v : Operand R) : Code R := .assign (.arith .plus) i v (.const 0)

def zeros (R : Nat) (xs : List Unit := []) : Data R := ⟨xs,fun _ => 0⟩

/-- Reset a subroutine's register file before its next invocation. -/
def wipe : (R : Nat) → Block R
  | 0 => .skip
  | R+1 => (Assign.clear 0).seq (wipe R).lift

theorem wipe_run (d : Data R) (fit : d.Fits M) : Exec M (wipe R) d [] (zeros R d.input) := by
  induction R with
  | zero =>
    have e : zeros 0 d.input=d := Data.eq_regs rfl fun i => i.elim0
    rw [e]; exact .skip fit
  | succ R ih =>
    let tail : Data R := ⟨d.input,fun i => d.regs i.succ⟩
    have front : d.write 0 0=tail.push 0 := by
      refine Data.eq_regs rfl ?_
      exact Fin.cases rfl (fun i => by simp [Data.write,put,Data.push,tail,Fin.succ_ne_zero])
    have done' : (zeros R tail.input).push 0 = zeros (R+1) d.input := Data.eq_regs rfl (Fin.cases rfl (fun _ => rfl))
    have step := Assign.clear_run d 0 fit
    rw [front] at step
    exact .seq step (done' ▸ (ih tail (fun i => fit i.succ)).push (Nat.zero_le M))

/-- Clear the listed registers and preserve all other values. -/
def clearSlots : List (Fin R) → Block R
  | [] => .skip
  | i::tl => (Assign.clear i).seq (clearSlots tl)

def cleared (slots : List (Fin R)) (d : Data R) : Data R :=
  ⟨d.input,fun i => if i ∈ slots then 0 else d.regs i⟩

theorem clearSlots_run (slots : List (Fin R)) (d : Data R) (fit : d.Fits M) :
    Exec M (clearSlots slots) d [] (cleared slots d) := by
  induction slots generalizing d with
  | nil =>
    have eq : cleared [] d=d := Data.eq_regs rfl fun _ => rfl
    rw [eq]; exact .skip fit
  | cons i tl ih =>
    have eq : cleared tl (d.write i 0)=cleared (i::tl) d := by
      refine Data.eq_regs rfl ?_
      intro j; by_cases e : j=i <;> by_cases h : j ∈ tl <;> simp [cleared,Data.write,put,e,h]
    exact .seq (Assign.clear_run d i fit) (eq ▸ ih _ (write_fits fit (Nat.zero_le _)))

/-- Consume a finite selector by unit decrements, then run the selected
branch with the selector register cleared. Out-of-range values use fallback. -/
def dispatch (slot : Fin R) : {n : Nat} → (Fin n → Block R) → Block R → Block R
  | 0, _, fallback => fallback
  | _+1, cases, fallback =>
    .branch (.dec slot) (dispatch slot (fun i => cases i.succ) fallback) (cases 0)

theorem dispatch_run (slot : Fin R) (cases : Fin n → Block R) (fallback : Block R)
    (s : Data R) (i : Fin n) (h : s.regs slot = i.val) (ok : s.Fits M)
    (branch : Exec M (cases i) (s.write slot 0) out finish) :
    Exec M (dispatch slot cases fallback) s out finish := by
  induction n generalizing s with
  | zero => exact i.elim0
  | succ n ih =>
    revert h branch
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h branch
      have zero : s.write slot 0 = s := (congrArg (s.write slot) h.symm).trans (write_current s slot)
      rw [zero] at branch
      exact .no (by simp [Probe.take,h]) branch
    · intro h branch
      let t := s.write slot j.val
      have ht : t.Fits M := write_fits ok (by have := ok slot; change s.regs slot = j.val+1 at h; omega)
      apply Exec.yes ok (show (Probe.dec slot).take s = some t by simp [Probe.take,h,t,Data.write])
      apply ih (fun z => cases z.succ) t j (by simp [t,Data.write]) ht
      simpa [t,Data.write] using branch

#print axioms binary_run
end SharedDNF.UniformDNF.Controller.CounterMachine.Assign
