import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformDNF

/-! A single finite register program for the fixed-width generator. The program
has arithmetic and binary digit instructions and calls the supplied output-bit
subroutine. Its syntax is independent of both the width and the clock value. -/

namespace SharedDNF.UniformDNF.Controller

open Serialization

inductive Input where
  | width | outputs | rows | clock | one

def Input.value (k m t : Nat) : Input → Nat
  | .width => k
  | .outputs => m
  | .rows => 2^k
  | .clock => t
  | .one => 1

inductive Op where
  | plus | times | minus | quotient | remainder

def Op.apply : Op → Nat → Nat → Nat
  | .plus => Nat.add
  | .times => Nat.mul
  | .minus => Nat.sub
  | .quotient => (· / ·)
  | .remainder => (· % ·)

inductive Expr where
  | input (v : Input)
  | bin (op : Op) (x y : Expr)

def Expr.eval (env : Input → Nat) : Expr → Nat
  | .input v => env v
  | .bin op x y => op.apply (x.eval env) (y.eval env)

def Expr.weight : Expr → Nat
  | .input _ => 1
  | .bin _ x y => x.weight + y.weight

/-- Each input or intermediate result is written to a register of w bits. -/
def Expr.wordEval (w : Nat) (env : Input → Nat) : Expr → BitVec w
  | .input v => BitVec.ofNat w (env v)
  | .bin op x y => BitVec.ofNat w (op.apply (x.wordEval w env).toNat (y.wordEval w env).toNat)

private theorem op_bound (op : Op) (a b : Nat) : op.apply a b < (a+1)*(b+1) := by
  have hdiv := Nat.div_le_self a b
  have hmod := Nat.mod_le a b
  cases op <;> simp [Op.apply, Nat.mul_add, Nat.add_mul] <;> omega

theorem Expr.eval_bound (e : Expr) (h : ∀ v, env v < 2^b) :
    e.eval env < 2^(b * e.weight) := by
  induction e with
  | input v => simpa [eval, weight] using h v
  | bin op x y hx hy =>
    simp only [eval, weight, Nat.mul_add, Nat.pow_add]
    exact Nat.lt_of_lt_of_le (op_bound ..) (Nat.mul_le_mul hx hy)

theorem Expr.wordEval_exact (e : Expr) (h : ∀ v, env v < 2^b) (hw : b * e.weight ≤ w) :
    (e.wordEval w env).toNat = e.eval env := by
  have fits := Nat.lt_of_lt_of_le (e.eval_bound h) (Nat.pow_le_pow_right (by decide) hw)
  cases e with
  | input v => exact Nat.mod_eq_of_lt fits
  | bin op x y =>
    have bound : b*x.weight + b*y.weight ≤ w := by simpa [weight, Nat.mul_add] using hw
    simp only [wordEval, BitVec.toNat_ofNat, wordEval_exact x (w := w) h (by omega),
      wordEval_exact y (w := w) h (by omega)]
    exact Nat.mod_eq_of_lt fits

inductive Test where
  | less | digit | query

def Test.apply (oracle : Nat → Nat → Bool) : Test → Nat → Nat → Bool
  | .less => fun a b => decide (a < b)
  | .digit => Nat.testBit
  | .query => oracle

inductive Code where
  | write (token : Option Token)
  | branch (test : Test) (x y : Expr) (yes no : Code)

def Code.run (read : Expr → Nat) (oracle : Nat → Nat → Bool) : Code → Option Token
  | .write token => token
  | .branch test x y yes no =>
    if test.apply oracle (read x) (read y) then yes.run read oracle else no.run read oracle

def Code.weight : Code → Nat
  | .write _ => 1
  | .branch _ x y yes no => max (max x.weight y.weight) (max yes.weight no.weight)

theorem Code.run_exact (p : Code) (h : ∀ v, env v < 2^b) (hw : b * p.weight ≤ w) :
    p.run (fun e => (e.wordEval w env).toNat) oracle = p.run (Expr.eval env) oracle := by
  induction p with
  | write => rfl
  | branch test x y yes no ihy ihn =>
    have limit (v) (hv : v ≤ (Code.branch test x y yes no).weight) : b*v ≤ w :=
      Nat.le_trans (Nat.mul_le_mul_left b hv) hw
    simp only [weight] at limit
    simp only [run, x.wordEval_exact h (limit _ (by omega)), y.wordEval_exact h (limit _ (by omega)),
      ihy (limit _ (by omega)), ihn (limit _ (by omega))]

private abbrev one := Expr.input .one
private abbrev add := Expr.bin .plus
private abbrev mul := Expr.bin .times

/-- Construct finite code for a timed output port. These constructors elaborate
the program once. Only first-order expressions and branches remain at runtime. -/
private structure Port where
  duration : Expr
  code : Expr → Code

private def emit (token : Token) : Port := ⟨one, fun _ => .write (some token)⟩
private def seq (a b : Port) : Port :=
  ⟨add a.duration b.duration, fun t =>
    .branch .less t a.duration (a.code t) (b.code (.bin .minus t a.duration))⟩

private def repeatPort (n w : Expr) (body : Expr → Expr → Code) : Port :=
  ⟨mul n w, fun t => body (.bin .quotient t w) (.bin .remainder t w)⟩

private def pointerPort (cap a : Expr) : Port :=
  seq (emit .arg) ⟨cap, fun t => .branch .less t a (.write (some .one)) (.write none)⟩

private def outputPort : Port :=
  let k := Expr.input .width
  let m := Expr.input .outputs
  let rows := Expr.input .rows
  let cap := add (add k k) rows
  let p := add one cap
  let inputs := repeatPort k one fun _ _ => .write (some .input)
  let negs := repeatPort k (add one p) fun i => (seq (emit .neg) (pointerPort cap i)).code
  let terms := repeatPort rows (add one (mul k p)) fun r => (seq (emit .conj)
    (repeatPort k p fun i t => .branch .digit r i ((pointerPort cap i).code t)
      ((pointerPort cap (add k i)).code t))).code
  let outputs := repeatPort m (add one (mul rows p)) fun j => (seq (emit .disj)
    (repeatPort rows p fun r t => .branch .query r j
      ((pointerPort cap (add (add k k) r)).code t) (.write none))).code
  seq (seq (seq inputs negs) terms) outputs

def program := outputPort.code (.input .clock)

def duration := outputPort.duration

theorem duration_correct : duration.eval (Input.value k m t) = ticks k m := rfl

private structure Models (env : Input → Nat) (q : Nat → Nat → Bool) (p : Port) (s : Schedule n) : Prop where
  duration : p.duration.eval env = n
  read : ∀ t, (p.code t).run (Expr.eval env) q = s.read (t.eval env)

private theorem emit_models (tok : Token) (h : env .one = 1) :
    Models env q (emit tok) (Schedule.atom tok) := ⟨h, fun _ => rfl⟩

private theorem seq_models (ha : Models env q a x) (hb : Models env q b y) :
    Models env q (seq a b) (x.append y) := by
  constructor
  · simp [seq, Expr.eval, Op.apply, ha.duration, hb.duration]
  · intro t
    simp [seq, Code.run, Test.apply, ha.read, hb.read, Expr.eval, Op.apply, ha.duration, Schedule.append]

private theorem repeat_models (hn : n.eval env = count) (hw : w.eval env = width)
    (hbody : ∀ i t, (code i t).run (Expr.eval env) q = (body (i.eval env)).read (t.eval env)) :
    Models env q (repeatPort n w code) (Schedule.loop (w := width) count body) := by
  constructor
  · simp [repeatPort, Expr.eval, Op.apply, hn, hw]
  · intro t
    simp [repeatPort, hbody, Expr.eval, Op.apply, hw, Schedule.loop]

private theorem pointer_models (hone : env .one = 1) (a cap : Expr) :
    Models env q (pointerPort cap a) (pointerSlot (cap.eval env) (a.eval env)) := by
  apply seq_models (emit_models _ hone)
  exact ⟨rfl, fun t => by simp [Code.run, Test.apply]⟩

private theorem port_models (k m t : Nat) (q : Nat → Nat → Bool) :
    Models (Input.value k m t) q outputPort (generator k m q) := by
  let env := Input.value k m t
  have hone : env .one = 1 := rfl
  apply seq_models
  · apply seq_models
    · apply seq_models
      · apply repeat_models rfl rfl
        intro i t; rfl
      · apply repeat_models rfl rfl
        intro i t
        exact (seq_models (emit_models _ hone) (pointer_models hone _ _)).read t
    · apply repeat_models rfl rfl
      intro r t
      apply (seq_models (emit_models _ hone) _).read
      apply repeat_models rfl rfl
      intro i u
      simp only [Code.run, Test.apply]
      split
      · exact (pointer_models hone _ _).read u
      · exact (pointer_models hone _ _).read u
  · apply repeat_models rfl rfl
    intro j t
    apply (seq_models (emit_models _ hone) _).read
    apply repeat_models rfl rfl
    intro r u
    simp only [Code.run, Test.apply]
    split
    · exact (pointer_models hone _ _).read u
    · rfl

theorem program_correct (k m t : Nat) (q : Nat → Nat → Bool) :
    program.run (Expr.eval (Input.value k m t)) q = (generator k m q).read t :=
  (port_models k m t q).read (.input .clock)

theorem inputs_fit (ht : t ≤ ticks k m) : ∀ v, Input.value k m t v < 2^clockBits k m := by
  have hclock := clock_fits k m
  have he : k + 1 ≤ clockBits k m := by unfold clockBits; omega
  have hp : 2^(k+1) ≤ 2^clockBits k m := Nat.pow_le_pow_right (by decide) he
  have hr := Nat.two_pow_pos k
  have hk := Nat.lt_two_pow_self (n := k)
  have hm := Nat.lt_log2_self (n := m+1)
  have hm' : 2^((m+1).log2 + 1) ≤ 2^clockBits k m :=
    Nat.pow_le_pow_right (by decide) (by unfold clockBits; omega)
  rw [Nat.pow_succ] at hp
  intro v
  cases v <;> simp [Input.value] <;> omega

/-- One fixed program works for all widths. Its finite scratch expression tree
is fixed; every register may use B times its fixed weight in bits, where
B = O(k + log(m+1)). The output-bit subroutine is charged separately. -/
theorem word_program_correct (ht : t ≤ ticks k m) (query : Nat → Nat → Bool) :
    program.run (fun e => (e.wordEval (clockBits k m * program.weight)
      (Input.value k m t)).toNat) query = (generator k m query).read t :=
  (program.run_exact (inputs_fit ht) (Nat.le_refl _)).trans (program_correct k m t query)

#print axioms word_program_correct

end SharedDNF.UniformDNF.Controller
