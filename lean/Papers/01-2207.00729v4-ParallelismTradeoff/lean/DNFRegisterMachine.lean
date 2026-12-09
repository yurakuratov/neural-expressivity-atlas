import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DNFController

/-! Compile the controller into finite control with explicitly numbered registers.
Only a fixed register file is live while instructions run. -/

namespace SharedDNF.UniformDNF.Controller
open Serialization

abbrev Store (R w : Nat) := Fin R → BitVec w

private def setReg (s : Store R w) (i : Fin R) (v : BitVec w) : Store R w :=
  fun j => if j = i then v else s j

inductive Instr (R : Nat) where
  | load (dst : Fin R) (v : Input)
  | calc (op : Op) (left right : Fin R)

def Instr.step (env : Input → BitVec w) (s : Store R w) : Instr R → Store R w
  | .load dst v => setReg s dst (env v)
  | .calc op i j => setReg s i (BitVec.ofNat w (op.apply (s i).toNat (s j).toNat))

theorem Expr.weight_pos (e : Expr) : 0 < e.weight := by
  induction e <;> simp_all [weight] <;> omega

/-- The result is written at b. Compile the right operand one register higher
so that its computation preserves the left operand. -/
def Expr.compileInto (e : Expr) (b : Nat) (h : b + e.weight ≤ R) : List (Instr R) :=
  let dst : Fin R := ⟨b, by have := e.weight_pos; omega⟩
  match e with
  | .input v => [.load dst v]
  | .bin op x y =>
    have room : b + (x.weight + y.weight) ≤ R := h
    have := x.weight_pos
    have := y.weight_pos
    x.compileInto b (by omega) ++ y.compileInto (b+1) (by omega) ++
      [.calc op dst ⟨b+1, by omega⟩]

private def loadEnv (w : Nat) (env : Input → Nat) (i : Input) := BitVec.ofNat w (env i)

theorem Expr.compileInto_correct (e : Expr) (b : Nat) (h : b + e.weight ≤ R) (s : Store R w) :
    let after := (e.compileInto b h).foldl (fun st ins => ins.step (loadEnv w env) st) s
    (∀ i : Fin R, i.val = b → after i = e.wordEval w env) ∧
    ∀ i : Fin R, i.val < b → after i = s i := by
  induction e generalizing b s with
  | input v =>
    constructor
    · intro i hi
      simp [compileInto, Instr.step, setReg, ← hi, wordEval, loadEnv]
    · intro i hi
      have ne : ∀ j : Fin R, j.val = b → i ≠ j := by intro j hj eq; subst j; omega
      have hb : b < R := by have := (Expr.input v).weight_pos; omega
      simp [compileInto, Instr.step, setReg, ne ⟨b, hb⟩ rfl]
  | bin op x y ix iy =>
    have hx := x.weight_pos
    have hy := y.weight_pos
    change b + (x.weight + y.weight) ≤ R at h
    let left := (x.compileInto b (by omega : b + x.weight ≤ R)).foldl
      (fun st ins => ins.step (loadEnv w env) st) s
    let right := (y.compileInto (b+1) (by omega : b+1+y.weight ≤ R)).foldl
      (fun st ins => ins.step (loadEnv w env) st) left
    have lx := ix b (by omega) s
    have ry := iy (b+1) (by omega) left
    let i : Fin R := ⟨b, by omega⟩
    let j : Fin R := ⟨b+1, by omega⟩
    have lval : right i = x.wordEval w env := (ry.2 i (by dsimp [i]; omega)).trans (lx.1 i rfl)
    have rval : right j = y.wordEval w env := ry.1 j rfl
    simp only [compileInto, List.foldl_append, List.foldl_cons, List.foldl_nil, Instr.step]
    change (∀ z : Fin R, z.val = b → setReg right i _ z = _) ∧ _
    constructor
    · intro z hz
      have eq : z = i := Fin.ext hz
      rw [eq, setReg, ite_eq_left rfl]
      change BitVec.ofNat w (op.apply (right i).toNat (right j).toNat) = _
      rw [lval, rval]; rfl
    · intro z hz
      have ne : z ≠ i := by intro eq; subst z; exact (Nat.lt_irrefl b) hz
      change setReg right i _ z = _
      simp only [setReg, ne, ite_false]
      exact (ry.2 z (by omega)).trans (lx.2 z hz)

inductive Machine (R : Nat) where
  | write (token : Option Token)
  | branch (setup : List (Instr R)) (test : Test) (x y : Fin R) (yes no : Machine R)

def Machine.run (env : Input → BitVec w) (oracle : Nat → Nat → Bool) (s : Store R w) :
    Machine R → Option Token
  | .write token => token
  | .branch setup test x y yes no =>
    let s' := setup.foldl (fun st ins => ins.step env st) s
    if test.apply oracle (s' x).toNat (s' y).toNat then yes.run env oracle s' else no.run env oracle s'

def Code.registers : Code → Nat
  | .write _ => 0
  | .branch _ x y yes no => max (x.weight + y.weight) (max yes.registers no.registers)

def Code.compileMachine (p : Code) (h : p.registers ≤ R) : Machine R :=
  match p with
  | .write tok => .write tok
  | .branch test x y yes no =>
    have bounds : max (x.weight + y.weight) (max yes.registers no.registers) ≤ R := h
    have := x.weight_pos
    have := y.weight_pos
    .branch (x.compileInto 0 (by omega) ++ y.compileInto 1 (by omega))
      test ⟨0, by omega⟩ ⟨1, by omega⟩ (yes.compileMachine (by omega)) (no.compileMachine (by omega))

theorem Code.compileMachine_correct (p : Code) (h : p.registers ≤ R) (s : Store R w) :
    (p.compileMachine h).run (loadEnv w env) q s =
      p.run (fun e => (e.wordEval w env).toNat) q := by
  induction p generalizing s with
  | write => rfl
  | branch test x y yes no iy ino =>
    have bounds : max (x.weight + y.weight) (max yes.registers no.registers) ≤ R := h
    have := x.weight_pos
    have := y.weight_pos
    let afterX := (x.compileInto 0 (by omega : 0+x.weight ≤ R)).foldl
      (fun st ins => ins.step (loadEnv w env) st) s
    have hx := x.compileInto_correct 0 (by omega : 0+x.weight ≤ R) (env := env) s
    have hy := y.compileInto_correct 1 (by omega : 1+y.weight ≤ R) (env := env) afterX
    simp only [compileMachine, Machine.run, Code.run, List.foldl_append, iy, ino]
    have lx : afterX ⟨0, by omega⟩ = _ := hx.1 ⟨0, by omega⟩ rfl
    rw [hy.2 _ (by decide : 0 < 1), lx, hy.1 ⟨1, by omega⟩ rfl]

def machine : Machine program.registers := program.compileMachine (Nat.le_refl _)

def wordBits (k m : Nat) := clockBits k m * program.weight

/-- The physical register file starts at zero at each tick and is independent
of the emitted prefix. The five input ports include the current clock. -/
def controller (k m : Nat) (q : Nat → Nat → Bool) : Schedule (ticks k m) :=
  ⟨fun t => machine.run (loadEnv (wordBits k m) (Input.value k m t)) q (fun _ => 0)⟩

theorem controller_trace (q : Nat → Nat → Bool) :
    (controller k m q).trace = (generator k m q).trace := by
  unfold Schedule.trace
  apply Schedule.filter_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  exact (program.compileMachine_correct (Nat.le_refl _) _).trans (word_program_correct (Nat.le_of_lt ht') q)

theorem register_generator (f : Word k → Word m) (hq : Answers q f) :
    ∃ C : Circuit k m, (controller k m q).trace = serialize C ∧
      (∀ x, C.eval x = f x) ∧ C.size = k + 2^k + m ∧ C.DepthAtMost 3 := by
  rw [controller_trace]
  exact fixed_width_generator f hq

/-- No preceding output tokens are available to the driver. Once the clock
reaches the stop value, the driver halts without incrementing it. -/
def next (k m : Nat) (q : Nat → Nat → Bool) (clock : BitVec (clockBits k m)) :
    Option (Option Token × BitVec (clockBits k m)) :=
  if clock.toNat < ticks k m then some ((controller k m q).read clock.toNat, clock + 1) else none

/-- The token list is an observation of the run outside the machine. -/
inductive Reached (k m : Nat) (q : Nat → Nat → Bool) :
    BitVec (clockBits k m) → List Token → Prop where
  | start : Reached k m q 0 []
  | step : Reached k m q t out → next k m q t = some (tok, t') →
      Reached k m q t' (out ++ tok.toList)

theorem reaches_prefix (q : Nat → Nat → Bool) (ht : t ≤ ticks k m) :
    Reached k m q (BitVec.ofNat (clockBits k m) t)
      ((List.range t).filterMap (controller k m q).read) := by
  induction t with
  | zero => exact .start
  | succ t ih =>
    have lt : t < ticks k m := by omega
    have fits := Nat.lt_of_lt_of_le lt (Nat.le_of_lt (clock_fits k m))
    rw [List.range_succ, List.filterMap_append]
    apply Reached.step (ih (Nat.le_of_lt lt))
    simp [next, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, lt, BitVec.ofNat_add]
    <;> rfl

theorem halts_with_serialization (f : Word k → Word m) (hq : Answers q f) :
    ∃ clock, Reached k m q clock (serialize (circuit f)) ∧ next k m q clock = none := by
  refine ⟨BitVec.ofNat _ (ticks k m), ?_, ?_⟩
  · have run := reaches_prefix q (Nat.le_refl (ticks k m))
    change Reached k m q _ (controller k m q).trace at run
    rwa [controller_trace, generator_trace f hq] at run
  · simp [next, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (clock_fits k m)]

/-- Scratch registers, five input words and two driver words (clock and stop).
Instruction and branch positions are finite control shared by all input lengths. -/
def dataBits (k m : Nat) :=
  (program.registers + 5) * wordBits k m + 2 * clockBits k m

theorem dataBits_bound : ∃ A : Nat, ∀ k m, dataBits k m ≤ A * (k + (m+1).log2 + 1) := by
  let factor := (program.registers + 5) * program.weight + 2
  refine ⟨factor * 8, fun k m => ?_⟩
  have hw : clockBits k m ≤ 8 * (k + (m+1).log2 + 1) := by unfold clockBits; omega
  have heq : dataBits k m = factor * clockBits k m := by
    unfold dataBits wordBits factor
    rw [Nat.add_mul ((program.registers + 5) * program.weight) 2]
    rw [Nat.mul_assoc (program.registers + 5), Nat.mul_comm program.weight (clockBits k m)]
  rw [heq, Nat.mul_assoc]
  exact Nat.mul_le_mul_left factor hw

/-- With the rule k = floor(log₂(n^c)) fixed, the controller's data bits
are logarithmic in unary input length n and in the number of outputs. -/
theorem log_width_space (c : Nat) :
    ∃ A : Nat, ∀ n m, 0 < n →
      dataBits ((n^c).log2) m ≤ A * (n.log2 + (m+1).log2 + 1) := by
  obtain ⟨B, hB⟩ := dataBits_bound
  refine ⟨B * (c+1), fun n m hn => ?_⟩
  have hk : (n^c).log2 ≤ c * (n.log2 + 1) := by
    by_cases hc : c = 0
    · simp [hc, show Nat.log2 1 = 0 from Nat.log2_two_pow (n := 0)]
    have hlt := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := n)) hc
    rw [← Nat.pow_mul'] at hlt
    exact Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos hn))).mpr hlt)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (hB _ _) (Nat.mul_le_mul_left B _)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
  omega

#print axioms log_width_space
#print axioms halts_with_serialization
#print axioms dataBits_bound
#print axioms register_generator

end SharedDNF.UniformDNF.Controller
