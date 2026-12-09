import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterExpressions

/-! Compile the finite branching controller used by Lemma 2. Each tick
evaluates its operands on binary work tapes and emits at most one token.
The caller supplies a finite block implementing the function-bit query. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine
open Serialization

def Data.Free (s : Data S) (base : Nat) := ∀ i : Fin S, base ≤ i.val → s.regs i = 0

private theorem write_ne (s : Data S) (e : i ≠ j) (v : Nat) : (s.write j v).regs i = s.regs i := by
  simp [Data.write, put, e]

theorem write_current (s : Data S) (i : Fin S) : s.write i (s.regs i) = s := by
  simp [Data.write]

private theorem write_take (s : Data S) (i : Fin S) (h : s.regs i = 0) :
    (Probe.dec i).take (s.write i 1) = some s := by
  simp [Probe.take, Data.write, h ▸ put_self s.regs i]

def codeNeed : Code → Nat
  | .write _ => 0
  | .branch _ x y a b => max (max (need x) (need y+1)) (max (codeNeed a) (codeNeed b))

def codePeak (env : Input → Nat) : Code → Nat
  | .write _ => 0
  | .branch _ x y a b => max (max (peak env x) (peak env y)) (max (codePeak env a) (codePeak env b))

theorem codePeak_bound (p : Code) (h : ∀ i, env i < 2^w) :
    codePeak env p < 2^(w*p.weight) := by
  induction p with
  | write t => exact Nat.two_pow_pos _
  | branch t x y a b ia ib =>
    have lim (v : Nat) (hv : v ≤ (Code.branch t x y a b).weight) :
        2^(w*v) ≤ 2^(w*(Code.branch t x y a b).weight) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hv)
    have xcap := Nat.lt_of_lt_of_le (peak_bound x h) (lim _ (by simp only [Code.weight]; omega))
    have ycap := Nat.lt_of_lt_of_le (peak_bound y h) (lim _ (by simp only [Code.weight]; omega))
    have acap := Nat.lt_of_lt_of_le ia (lim _ (by simp only [Code.weight]; omega))
    have bcap := Nat.lt_of_lt_of_le ib (lim _ (by simp only [Code.weight]; omega))
    simp only [codePeak]; omega

private def predBlock (query : Block S) (base : Nat) (room : base+4 ≤ S) : Test → Block S
  | .less => Arithmetic.less.rename (port base room)
  | .digit => Arithmetic.digit.rename (port base room)
  | .query => query

/-- The query implementation is charged the same space bound as the caller.
Its result is one bit; the operand and scratch registers are reusable. -/
def AnswersAt (query : Block S) (q : Nat → Nat → Bool) (base M : Nat) (room : base+4 ≤ S)
    (context : Data S → Prop) :=
  ∀ (s : Data S) (x y : Nat), context s → s.Fits M → s.Free base → x ≤ M → y ≤ M →
    let f := port base room
    Exec M query ((s.write (f 0) x).write (f 1) y) [] (s.write (f 0) (q x y).toNat)

private theorem pred_run {query : Block S} {s : Data S} (t : Test) (answers : AnswersAt query q base M room context) (allowed : context s)
    (hs : s.Fits M) (free : s.Free base) (hx : x ≤ M) (hy : y ≤ M) :
    let f := port base room
    Exec M (predBlock query base room t) ((s.write (f 0) x).write (f 1) y) []
      (s.write (f 0) (t.apply q x y).toNat) := by
  cases t with
  | less => exact call_run room hs free hx hy (Arithmetic.less_run (fun i => i.elim0) hx hy)
  | digit => exact call_run room hs free hx hy (Arithmetic.digit_run (fun i => i.elim0) hx hy)
  | query => exact answers s x y allowed hs free hx hy

def code (p : Code) (query : Block S) (addr : Input → Fin S) (base : Nat)
    (room : base+codeNeed p ≤ S) : Block S :=
  match p with
  | .write none => .skip
  | .write (some t) => .emit t
  | .branch test x y a b =>
    have cap : base+max (max (need x) (need y+1)) (max (codeNeed a) (codeNeed b)) ≤ S := room
    have := four_le_need x
    let i := port base (by omega : base+4 ≤ S) 0
    .seq (expression x addr base (by omega)) (.seq (expression y addr (base+1) (by omega))
      (.seq (predBlock query base (by omega) test) (.branch (.dec i)
        (code a query addr base (by omega)) (code b query addr base (by omega)))))

theorem code_run {query : Block S} (p : Code) (answers : AnswersAt query q base M h4 context) (addr : Input → Fin S)
    (room : base+codeNeed p ≤ S) (s : Data S) (allowed : context s) (hs : s.Fits M) (low : ∀ i, (addr i).val < base)
    (reads : ∀ i, s.regs (addr i) = env i) (free : s.Free base) (cap : codePeak env p ≤ M) :
    Exec M (code p query addr base room) s (p.run (Expr.eval env) q).toList s := by
  induction p with
  | write tok => cases tok <;> first | exact .skip hs | exact .emit hs
  | branch test x y a b ia ib =>
    have space : base+max (max (need x) (need y+1)) (max (codeNeed a) (codeNeed b)) ≤ S := room
    simp only [codePeak] at cap
    let i := port base h4 0
    have val : i.val = base := rfl
    have hx := eval_le_peak (env := env) x
    have hy := eval_le_peak (env := env) y
    have hzero := free i (Nat.le_of_eq val.symm)
    let sx := s.write i (x.eval env)
    have rx (j : Input) : sx.regs (addr j) = env j := by
      have ne : addr j ≠ i := by intro e; have := congrArg Fin.val e; have := low j; omega
      exact (write_ne s ne _).trans (reads j)
    have fx : sx.Free (base+1) := by
      intro j hj
      have ne : j ≠ i := by intro e; subst j; omega
      exact (write_ne s ne _).trans (free _ (by omega))
    have left := expression_run x addr base (by omega) s hs low reads free (by omega)
    have right := expression_run y addr (base+1) (by omega) sx (write_fits hs (by omega))
      (fun j => Nat.lt_succ_of_lt (low j)) rx fx (by omega)
    have testRun := pred_run test answers allowed hs free (x := x.eval env) (y := y.eval env) (by omega) (by omega)
    simp only [code, Code.run]
    refine Exec.seq (u := []) left (Exec.seq (u := []) right (Exec.seq (u := []) testRun ?_))
    change Exec M (.branch (.dec i) _ _) (s.write i (test.apply q (x.eval env) (y.eval env)).toNat) _ s
    cases e : test.apply q (x.eval env) (y.eval env) with
    | false =>
      simp only [Bool.toNat_false, Bool.false_eq_true, ite_false]
      rw [← hzero, write_current]
      exact .no (by simp [Probe.take, hzero]) (ib (by omega) (by omega))
    | true =>
      simp only [Bool.toNat_true, ite_true]
      have fits := testRun.finish
      rw [e] at fits
      exact .yes fits (write_take s i hzero) (ia (by omega) (by omega))

#print axioms code_run
end SharedDNF.UniformDNF.Controller.CounterMachine
