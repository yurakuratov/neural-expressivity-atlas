import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterAssignments

/-! Compile a finite, deterministic, one-tape decider to the unit-counter
machine. Zero denotes blank. The tape is unbounded in both directions.
A space bound includes the finite input and every cell visited during the run. -/
namespace SharedDNF.TapeDecider
open UniformDNF.Controller (Op)
open UniformDNF.Controller.CounterMachine
open Assign (Operand)

abbrev Digit := Fin 3

structure Tape where
  left : List Digit
  head : Digit
  right : List Digit
  deriving Repr, DecidableEq

inductive Motion where | left | stay | right
  deriving Repr, DecidableEq

def Tape.move (t : Tape) (w : Digit) : Motion → Tape
  | .left => ⟨t.left.tail,t.left.headD 0,w :: t.right⟩
  | .stay => {t with head := w}
  | .right => ⟨w :: t.left,t.right.headD 0,t.right.tail⟩

def Tape.cells (t : Tape) := t.left.length + 1 + t.right.length

inductive Action (Q : Nat) where
  | halt (result : Bool)
  | step (state : Fin Q) (write : Digit) (motion : Motion)

abbrev Table (Q : Nat) := Fin Q → Digit → Action Q

/-- Finite halting runs; both the starting tape and the tape at the halt
transition are included in the space check. -/
inductive Runs (δ : Table Q) (space : Nat) : Fin Q → Tape → Bool → Prop where
  | halt (fit : t.cells ≤ space) (stop : δ q t.head = .halt b) : Runs δ space q t b
  | step (fit : t.cells ≤ space) (go : δ q t.head = .step q' w dir)
      (rest : Runs δ space q' (t.move w dir) b) : Runs δ space q t b

theorem Runs.start (run : Runs δ space q t b) : t.cells ≤ space := by cases run <;> assumption

def packed : List Digit → Nat
  | [] => 0
  | a :: xs => 3*packed xs + a.val

theorem packed_lt (xs : List Digit) : packed xs < 3^xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih => simp only [packed,List.length_cons,Nat.pow_succ]; have := a.isLt; omega

private theorem top (xs : List Digit) : packed xs % 3 = (xs.headD 0).val := by
  cases xs with
  | nil => rfl
  | cons a xs => simp [packed,Nat.mod_eq_of_lt a.isLt]

private theorem pop (xs : List Digit) : packed xs / 3 = packed xs.tail := by
  cases xs with
  | nil => rfl
  | cons a xs => simp [packed,Nat.mul_add_div (by decide : 0 < 3),Nat.div_eq_of_lt a.isLt]

def label (q : Fin Q) (a : Digit) : Fin (Q*3) :=
  ⟨3*q.val+a.val, by have := a.isLt; have := q.isLt; omega⟩

def atLabel (δ : Fin Q → Digit → α) (i : Fin (Q*3)) : α :=
  δ ⟨i.val/3, Nat.div_lt_of_lt_mul (Nat.mul_comm Q 3 ▸ i.isLt)⟩ ⟨i.val%3, Nat.mod_lt _ (by decide)⟩

theorem at_label (δ : Fin Q → Digit → α) (q : Fin Q) (a : Digit) : atLabel δ (label q a) = δ q a := by
  unfold atLabel
  congr 1 <;> apply Fin.ext <;> simp [label,Nat.mul_add_div (by decide : 0<3),Nat.div_eq_of_lt a.isLt,Nat.mod_eq_of_lt a.isLt]

/-- Named registers are the combined state/symbol, packed left and right
stacks, and a one-bit loop flag. Five arithmetic scratch registers follow. -/
def frame (xs : List Unit) (pc l r flag : Nat) : Data 4 :=
  Arithmetic.frame (small xs) ⟨pc,l,r,flag⟩

private theorem four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun e => e.elim0))))

private theorem fit_frame (a : pc ≤ M) (b : l ≤ M) (c : r ≤ M) (d : f ≤ M) :
    (frame xs pc l r f).Fits M := four a b c d

private theorem eq_frame (s t : Data 4) (inp : s.input=t.input) (a : s.regs 0=t.regs 0)
    (b : s.regs 1=t.regs 1) (c : s.regs 2=t.regs 2) (d : s.regs 3=t.regs 3) : s=t :=
  Data.eq_regs inp (four a b c d)

@[simp] theorem w0 : (frame xs p l r f).write 0 v = frame xs v l r f := eq_frame _ _ rfl rfl rfl rfl rfl
@[simp] private theorem w1 : (frame xs p l r f).write 1 v = frame xs p v r f := eq_frame _ _ rfl rfl rfl rfl rfl
@[simp] private theorem w2 : (frame xs p l r f).write 2 v = frame xs p l v f := eq_frame _ _ rfl rfl rfl rfl rfl
@[simp] private theorem w3 : (frame xs p l r f).write 3 v = frame xs p l r v := eq_frame _ _ rfl rfl rfl rfl rfl
@[simp] private theorem r0 : (frame xs p l r f).regs 0 = p := rfl
@[simp] private theorem r1 : (frame xs p l r f).regs 1 = l := rfl
@[simp] private theorem r2 : (frame xs p l r f).regs 2 = r := rfl
@[simp] private theorem r3 : (frame xs p l r f).regs 3 = f := rfl

private def next (q : Fin Q) := Assign.Code.seq (Assign.Code.assign (.arith .plus) 0 (.reg 0) (.const (3*q.val)))
  (Assign.set (3 : Fin 4) (.const 1))

private def shift (q : Fin Q) (w : Digit) (fromStack toStack : Fin 4) : Assign.Code 4 :=
  .seq (.assign (.arith .times) toStack (.reg toStack) (.const 3))
    (.seq (.assign (.arith .plus) toStack (.reg toStack) (.const w.val))
      (.seq (.assign (.arith .remainder) 0 (.reg fromStack) (.const 3))
        (.seq (.assign (.arith .quotient) fromStack (.reg fromStack) (.const 3)) (next q))))

def action : Action Q → Assign.Code 4
  | .halt b => .seq (Assign.set 1 (.const 0)) (.seq (Assign.set 2 (.const 0)) (Assign.set 0 (.const b.toNat)))
  | .step q w .stay => .seq (Assign.set 0 (.const w.val)) (next q)
  | .step q w .left => shift q w 1 2
  | .step q w .right => shift q w 2 1

def config (xs : List Unit) (q : Fin Q) (t : Tape) (flag : Nat) :=
  frame xs (label q t.head).val (packed t.left) (packed t.right) flag

def after (xs : List Unit) (t : Tape) : Action Q → Data 4
  | .halt b => frame xs b.toNat 0 0 0
  | .step q w dir => config xs q (t.move w dir) 1

private theorem action_eval (xs : List Unit) (t : Tape) (a : Action Q) :
    (action a).eval (frame xs 0 (packed t.left) (packed t.right) 0) = after xs t a := by
  cases a with
  | halt b => simp [action,after,Assign.Code.eval,Assign.set,Operand.val,Assign.Operation.value,Op.apply]
  | step q w dir => cases dir <;>
      simp [action,after,config,Tape.move,shift,next,Assign.Code.eval,Assign.set,Operand.val,
        Assign.Operation.value,Op.apply,packed,label,pop,top,Nat.mul_comm,Nat.add_comm]

private theorem stack_bounds (t : Tape) (fit : t.cells ≤ space) :
    packed t.left < 3^space ∧ packed t.right < 3^space := by
  unfold Tape.cells at fit
  exact ⟨Nat.lt_of_lt_of_le (packed_lt _) (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.lt_of_lt_of_le (packed_lt _) (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem action_safe (a : Action Q) (t : Tape) (fit : t.cells ≤ space)
    (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) :
    (action a).Safe (frame xs 0 (packed t.left) (packed t.right) 0) M := by
  have extra (ys : List Digit) (h : ys.length+1 ≤ space) (w : Digit) :
      3*packed ys+w.val ≤ M := Nat.le_trans (Nat.le_of_lt (packed_lt (w::ys)))
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) cap)
  have bound := stack_bounds t fit
  unfold Tape.cells at fit
  cases a with
  | halt b => cases b <;> simp [action,Assign.set,Assign.Code.Safe,Operand.val,Assign.Operation.value,Op.apply] <;> omega
  | step q w dir =>
    have l := extra t.left (by omega) w
    have r := extra t.right (by omega) w
    have qi := q.isLt
    have wi := w.isLt
    have pl := Nat.div_le_self (packed t.left) 3
    have pr := Nat.div_le_self (packed t.right) 3
    cases dir <;> simp [action,shift,next,Assign.set,Assign.Code.eval,Assign.Code.Safe,Operand.val,
      Assign.Operation.value,Op.apply] <;> omega

def simulator (δ : Table Q) : Block 9 :=
  .loop (.dec (Assign.reg 3)) (Assign.dispatch (Assign.reg 0) (fun i => (action (atLabel δ i)).block) .skip)

theorem config_fits (fit : t.cells ≤ space) (flagFit : flag ≤ M) (cap : 3^space ≤ M)
    (labels : Q*3 ≤ M) (q : Fin Q) : (config xs q t flag).Fits M := by
  have h := stack_bounds t fit
  exact fit_frame (Nat.le_trans (Nat.le_of_lt (label q t.head).isLt) labels) (by omega) (by omega) flagFit

theorem action_run (a : Action Q) (fit : t.cells ≤ space) (cap : 3^space ≤ M) (labels : Q*3 ≤ M)
    (three : 3 ≤ M) :
    Exec M (action a).block (Assign.store (frame xs 0 (packed t.left) (packed t.right) 0))
      [] (Assign.store (after xs t a)) := by
  have bounds := stack_bounds t fit
  have checked := (Assign.Code.run _ _ (fit_frame (Nat.zero_le M) (by omega) (by omega) (Nat.zero_le M))
    (action_safe a t fit cap labels three (xs := xs))).1
  rwa [action_eval] at checked

theorem take_flag (q : Fin Q) (t : Tape) :
    (Probe.dec (Assign.reg 3)).take (Assign.store (config xs q t 1)) = some (Assign.store (config xs q t 0)) := by
  have eq := Assign.store_write (config xs q t 1) 3 0
  rw [config,w3] at eq
  unfold config
  rw [eq]
  simp [Probe.take,Data.write]

theorem flag_zero (xs : List Unit) (b : Bool) :
    (Probe.dec (Assign.reg 3)).take (Assign.store (frame xs b.toNat 0 0 0)) = none := rfl

/-- A bounded run of any finite transition table is simulated by a fixed
counter block. The machine halts with the Boolean result and clears both
packed stacks, the control flag and all arithmetic scratch registers. -/
theorem simulator_run (δ : Table Q) (run : Runs δ space q t b) (xs : List Unit)
    (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) :
    Exec M (simulator δ) (Assign.store (config xs q t 1)) []
      (Assign.store (frame xs b.toNat 0 0 0)) := by
  have iteration (q : Fin Q) (t : Tape) (ok : t.cells ≤ space) :
      Exec M (Assign.dispatch (Assign.reg 0) (fun i => (action (atLabel δ i)).block) .skip)
        (Assign.store (config xs q t 0)) [] (Assign.store (after xs t (δ q t.head))) := by
    apply Assign.dispatch_run (i := label q t.head) _ _ _ _ rfl
      (Assign.store_fits (config_fits ok (Nat.zero_le _) cap labels q))
    rw [← Assign.store_write,config,w0,at_label]
    exact action_run _ ok cap labels three
  induction run with
  | @halt q b t fit stop =>
    have one := iteration q t fit
    rw [stop] at one
    have bounds := stack_bounds _ fit
    refine Exec.again (u := []) (Assign.store_fits (fit_frame (Nat.le_trans (Nat.le_of_lt (label q t.head).isLt) labels)
      (by omega) (by omega) (by omega))) (take_flag _ _) one (.stop one.finish ?_)
    simp [Probe.take,after]
  | @step q q2 w dir b t fit go rest ih =>
    have one := iteration q t fit
    rw [go] at one
    have bounds := stack_bounds _ fit
    exact Exec.again (u := []) (Assign.store_fits (fit_frame (Nat.le_trans (Nat.le_of_lt (label q t.head).isLt) labels)
      (by omega) (by omega) (by omega))) (take_flag _ _) one ih

/-- Input bits are bracketed by the digit 2, with bit zero nearest the
head. The machine begins on the left delimiter. -/
def digit (x j : Nat) : Digit := ⟨(x.testBit j).toNat,by cases x.testBit j <;> decide⟩
private def suffix (x j l : Nat) : List Digit := (List.range' j l).map (digit x) ++ [2]

def inputTape (x k : Nat) : Tape := ⟨[],2,suffix x 0 k⟩

def wordTape (w : Word k) : Tape :=
  ⟨[],2,List.ofFn (fun i => (⟨(w i).toNat,by cases w i <;> decide⟩ : Digit)) ++ [2]⟩

theorem inputTape_bits (x k : Nat) : inputTape x k = wordTape (BinaryWord.bits k x) := by
  have eq : (List.range' 0 k).map (digit x) =
      List.ofFn (fun i : Fin k => digit x i.val) := by
    apply List.ext_getElem <;> simp [List.getElem_range']
  simp [inputTape,wordTape,suffix,eq,digit,BinaryWord.bits]

private theorem suffix_lt (x j l : Nat) (h : j+l=k) : packed (suffix x j l) < 3^(k+1) := by
  apply Nat.lt_of_lt_of_le (packed_lt _)
  apply Nat.pow_le_pow_right (by decide)
  simp [suffix]; omega

private def insertBit : Assign.Code 4 :=
  .seq (.assign .bit 3 (.reg 0) (.reg 1))
    (.seq (.assign (.arith .times) 2 (.reg 2) (.const 3))
      (.assign (.arith .plus) 2 (.reg 2) (.reg 3)))

def initializeTape (q : Fin Q) : Block 9 :=
  (Assign.set (2 : Fin 4) (.const 2)).block.seq ((.loop (.dec (Assign.reg 1)) insertBit.block : Block 9).seq
    ((Assign.set 0 (.const (label q 2).val)).seq (Assign.set (3 : Fin 4) (.const 1))).block)

theorem initialize_run (q : Fin Q) (xs : List Unit) (hx : x ≤ M) (hk : k ≤ M)
    (cap : 3^(k+1) ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) :
    Exec M (initializeTape q) (Assign.store (frame xs x k 0 0)) [] (Assign.store (config xs q (inputTape x k) 1)) := by
  have loop (j l flag : Nat) (ends : j+l=k) (hf : flag ≤ M) :
      Exec M (.loop (.dec (Assign.reg 1)) insertBit.block)
        (Assign.store (frame xs x j (packed (suffix x j l)) flag)) []
        (Assign.store (frame xs x 0 (packed (suffix x 0 k)) (if j=0 then flag else (x.testBit 0).toNat))) := by
    induction j generalizing l flag with
    | zero =>
      simp at ends; subst l; simp only [ite_true]
      exact .stop (Assign.store_fits (fit_frame hx (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt (suffix_lt _ _ _ (Nat.zero_add _))) cap) hf))
        (by simp [Probe.take])
    | succ j ih =>
      let r := packed (suffix x (j+1) l)
      have shift : packed (suffix x j (l+1)) = 3*r+(x.testBit j).toNat := by
        simp [suffix,List.range'_succ,packed,r,digit]
      have newFit := Nat.le_trans (Nat.le_of_lt (suffix_lt x j (l+1) (by omega : j+(l+1)=k))) cap
      rw [shift] at newFit
      have bit : (x.testBit j).toNat ≤ M := by omega
      have fit := fit_frame (xs := xs) hx (l := j+1) (by omega) (r := r) (by omega) hf
      have take : (Probe.dec (Assign.reg 1)).take (Assign.store (frame xs x (j+1) r flag)) =
          some (Assign.store (frame xs x j r flag)) := by
        rw [← w1 (p := x) (l := j+1) (v := j) (xs := xs) (r := r) (f := flag),Assign.store_write]
        simp [Probe.take,Data.write]
      have safe : insertBit.Safe (frame xs x j r flag) M := by
        simp [insertBit,Assign.Code.Safe,Assign.Code.eval,Operand.val,Assign.Operation.value,Op.apply]
        omega
      have body := (insertBit.run _ (fit_frame hx (by omega) (by omega) hf) safe).1
      simp [insertBit,Assign.Code.eval,Operand.val,Assign.Operation.value,Op.apply] at body
      have rest := ih (l+1) _ (by omega) bit
      rw [shift] at rest
      have finalFlag : (if j=0 then (x.testBit j).toNat else (x.testBit 0).toNat) = (x.testBit 0).toNat := by
        split <;> simp_all
      rw [finalFlag] at rest
      exact Exec.again (u := []) (Assign.store_fits fit) take body (by simpa [Nat.mul_comm r 3] using rest)
  have initial := (Assign.Code.run (Assign.set (2 : Fin 4) (.const 2)) _
    (fit_frame (xs := xs) hx hk (Nat.zero_le _) (Nat.zero_le _)) (by simp [Assign.set,Assign.Code.Safe,Operand.val,Assign.Operation.value,Op.apply]; omega)).1
  simp [Assign.Code.eval,Assign.set,Operand.val,Assign.Operation.value,Op.apply] at initial
  have scan := loop k 0 0 (Nat.add_zero _) (Nat.zero_le _)
  have rfit := Nat.le_trans (Nat.le_of_lt (suffix_lt x 0 k (Nat.zero_add _))) cap
  let flag := if k=0 then 0 else (x.testBit 0).toNat
  have hf : flag ≤ M := by dsimp [flag]; split <;> cases x.testBit 0 <;> simp <;> omega
  have qfit := Nat.le_trans (Nat.le_of_lt (label q 2).isLt) labels
  let setControl := (Assign.set 0 (.const (label q 2).val)).seq (Assign.set (3 : Fin 4) (.const 1))
  have control := (setControl.run (frame xs x 0 (packed (suffix x 0 k)) flag)
    (fit_frame hx (Nat.zero_le _) rfit hf) (by
      simp [setControl,Assign.Code.Safe,Assign.Code.eval,Assign.set,Operand.val,Assign.Operation.value,Op.apply]; omega)).1
  simp only [setControl,Assign.Code.eval,Assign.set,Operand.val,Assign.Operation.value,Op.apply,w0,w3] at control
  exact Exec.seq initial (.seq scan control)

/-- From a binary row number and its width to a single decision bit,
including leading zeros in the word and inputs of width zero. -/
def decideWord (δ : Table Q) (q : Fin Q) := (initializeTape q).seq (simulator δ)

theorem decideWord_run (δ : Table Q) (run : Runs δ space q (inputTape x k) b) (xs : List Unit)
    (hx : x ≤ M) (hk : k ≤ M) (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) :
    Exec M (decideWord δ q) (Assign.store (frame xs x k 0 0)) [] (Assign.store (frame xs b.toNat 0 0 0)) := by
  have initSpace := run.start
  simp [inputTape,Tape.cells,suffix] at initSpace
  have fits := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ space)) cap
  exact .seq (initialize_run q xs hx hk fits labels three) (simulator_run δ run xs cap labels three)

theorem input_registers (xs : List Unit) (x k : Nat) (j : Fin 9) :
    (Assign.store (frame xs x k 0 0)).regs j = if j.val=0 then x else if j.val=1 then k else 0 := by
  refine Fin.addCases (m := 4) (n := 5) (fun i => ?_) (fun i => ?_) j
  · exact four (P := fun i => (Assign.store (frame xs x k 0 0)).regs (i.castAdd 5) =
      if (i.castAdd 5).val=0 then x else if (i.castAdd 5).val=1 then k else 0) rfl rfl rfl rfl i
  · simp [Assign.store,show 4+i.val ≠ 1 by omega]

#print axioms decideWord_run
#print axioms simulator_run
end SharedDNF.TapeDecider
