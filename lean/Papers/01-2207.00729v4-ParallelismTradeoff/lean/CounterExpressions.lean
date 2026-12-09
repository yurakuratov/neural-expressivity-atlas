import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterArithmetic
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterRegisters

/-! Compilation of the actual expression language of the §6 DNF driver.
An expression leaves one result at its base address and releases all higher
temporaries. Input registers lie below the base, so operands may reuse them. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine
open Arithmetic (Values frame)

def Data.write (s : Data R) (i : Fin R) (n : Nat) : Data R := {s with regs := put s.regs i n}

theorem write_fits {s : Data S} (h : s.Fits M) (hn : n ≤ M) : (s.write i n).Fits M := by
  intro j; simp only [Data.write, put]; split <;> first | exact hn | exact h _

def small (xs : List Unit) : Data 0 := ⟨xs, Fin.elim0⟩

private theorem four (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun i => i.elim0))))

/-- Install a checked four-counter routine at the listed addresses. -/
private theorem place_run (run : Exec M b (frame (small s.input) v) [] (frame (small s.input) w))
    (f : Fin 4 → Fin S) (hf : ∀ i j, f i = f j → i = j) (hs : s.Fits M)
    (reads : ∀ i, (frame (small s.input) v).regs i = s.regs (f i))
    (writes : ∀ i, (frame (small s.input) w).regs i = t.regs (f i))
    (keep : ∀ j, (∀ i, f i ≠ j) → s.regs j = t.regs j) (input : s.input = t.input) :
    Exec M (b.rename f) s [] t := by
  have result := run.rename f hf s hs
  rwa [overlay_eq hf s _ s rfl reads (fun _ _ => rfl), overlay_eq hf s _ t input writes keep] at result

def need : Expr → Nat
  | .input _ => 4
  | .bin _ x y => max 4 (max (need x) (need y+1))

theorem four_le_need (e : Expr) : 4 ≤ need e := by cases e <;> simp [need, Nat.le_max_left]

def port (base : Nat) (h : base+4 ≤ S) (i : Fin 4) : Fin S := ⟨base+i.val, by omega⟩

private theorem port_inj (h : base+4 ≤ S) : ∀ i j, port base h i = port base h j → i = j := by
  intro i j eq; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

private def copyPorts (src : Fin S) (base : Nat) (h : base+4 ≤ S) : Fin 4 → Fin S :=
  Fin.cases src (fun i => ⟨base+i.val, by omega⟩)

private theorem copy_inj (low : src.val < base) (h : base+4 ≤ S) :
    ∀ i j, copyPorts src base h i = copyPorts src base h j → i = j := by
  intro i; refine Fin.cases ?_ (fun i => ?_) i
  · intro j; refine Fin.cases (fun _ => rfl) (fun j e => ?_) j
    have eq := congrArg Fin.val e; change src.val = base+j.val at eq; omega
  · intro j; refine Fin.cases (fun e => ?_) (fun j e => ?_) j
    · have eq := congrArg Fin.val e; change base+i.val = src.val at eq; omega
    · exact congrArg Fin.succ (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))

def outputReg (e : Expr) (base : Nat) (h : base+need e ≤ S) : Fin S :=
  ⟨base, by have := four_le_need e; omega⟩

def expression (e : Expr) (addr : Input → Fin S) (base : Nat) (h : base+need e ≤ S) : Block S :=
  match e with
  | .input v => Arithmetic.copy.rename (copyPorts (addr v) base h)
  | .bin op x y =>
    have room : base + max 4 (max (need x) (need y+1)) ≤ S := h
    .seq (expression x addr base (by omega))
      (.seq (expression y addr (base+1) (by omega)) ((Arithmetic.eval op).rename (port base (by omega))))

private theorem copy_value {s : Data S} (low : src.val < base) (room : base+4 ≤ S) (hs : s.Fits M)
    (free : ∀ i : Fin S, base ≤ i.val → s.regs i = 0) :
    Exec M (Arithmetic.copy.rename (copyPorts src base room)) s []
      (s.write ⟨base,by omega⟩ (s.regs src)) := by
  let dst : Fin S := ⟨base,by omega⟩
  have ne : src ≠ dst := by intro e; have := congrArg Fin.val e; change _ = base at this; omega
  apply place_run (Arithmetic.copy_run (d := small s.input) (fun i => i.elim0) (hs src))
    _ (copy_inj low room) hs
  · apply four
    · rfl
    all_goals exact (free _ (by change base ≤ base+_; omega)).symm
  · apply four
    · change s.regs src = put s.regs dst (s.regs src) src; simp [put, ne]
    · exact (put_get ..).symm
    all_goals
      change 0 = put s.regs dst _ ⟨base+_,_⟩
      have sep (i : Fin S) (gt : base < i.val) : i ≠ dst := fun e => by subst i; exact Nat.lt_irrefl base gt
      rw [put, ite_eq_right (sep _ (by dsimp; omega))]
      exact (free _ (by dsimp; omega)).symm
  · intro j hj
    have ne : j ≠ dst := Ne.symm (hj 1)
    simp [Data.write, put, ne, dst] at *
  · rfl

theorem call_run {s : Data S} {b : Block 4} (room : base+4 ≤ S)
    (hs : s.Fits M) (free : ∀ i : Fin S, base ≤ i.val → s.regs i = 0)
    (hx : x ≤ M) (hy : y ≤ M)
    (run : Exec M b (frame (small s.input) ⟨x,y,0,0⟩) [] (frame (small s.input) ⟨z,0,0,0⟩)) :
    let f := port base room
    Exec M (b.rename f) ((s.write (f 0) x).write (f 1) y) []
      (s.write (f 0) z) := by
  dsimp only
  let f := port base room
  have distinct (i j : Fin 4) (ne : i ≠ j) : f i ≠ f j := fun e => ne (port_inj room _ _ e)
  have empty (i : Fin 4) : s.regs (f i) = 0 := free _ (by dsimp [f,port]; omega)
  apply place_run (s := (s.write (f 0) x).write (f 1) y) run f (port_inj room) (write_fits (write_fits hs hx) hy)
  · apply four
    all_goals first | rfl | simp [Data.write, put, distinct 0 1 (by decide), distinct 2 0 (by decide),
      distinct 2 1 (by decide), distinct 3 0 (by decide), distinct 3 1 (by decide), empty, frame, Data.push] <;> rfl
  · apply four
    all_goals first | rfl | simp [Data.write, put, distinct 1 0 (by decide), distinct 2 0 (by decide),
      distinct 3 0 (by decide), empty, ← show f = port base room from rfl, frame, Data.push] <;> rfl
  · intro j hj; simp [Data.write, put, Ne.symm (hj 0), Ne.symm (hj 1), ← show f = port base room from rfl]
  · rfl

/-- Peak value over a syntax tree. This gives one bound covering every
temporary, including subexpressions used only as divisors or subtrahends. -/
def peak (env : Input → Nat) : Expr → Nat
  | .input i => env i
  | .bin op x y => max (op.apply (x.eval env) (y.eval env)) (max (peak env x) (peak env y))

theorem eval_le_peak (e : Expr) : e.eval env ≤ peak env e := by
  cases e <;> simp [Expr.eval, peak, Nat.le_max_left]

theorem peak_bound (e : Expr) (h : ∀ i, env i < 2^w) : peak env e < 2^(w*e.weight) := by
  induction e with
  | input i => simpa [peak, Expr.weight] using h i
  | bin op x y hx hy =>
    have cap := (Expr.bin op x y).eval_bound h
    have split : w*(x.weight+y.weight) = w*x.weight+w*y.weight := Nat.mul_add ..
    have lx : 2^(w*x.weight) ≤ 2^(w*(x.weight+y.weight)) := Nat.pow_le_pow_right (by decide) (by omega)
    have ly : 2^(w*y.weight) ≤ 2^(w*(x.weight+y.weight)) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Expr.eval, Expr.weight] at cap
    simp only [peak, Expr.weight]; omega

/-- All temporary cells above the result return to their initial zeros.
The program and its address layout are independent of the input values. -/
theorem expression_run (e : Expr) (addr : Input → Fin S) (base : Nat) (room : base+need e ≤ S)
    (s : Data S) (hs : s.Fits M) (low : ∀ i, (addr i).val < base)
    (reads : ∀ i, s.regs (addr i) = env i) (free : ∀ i : Fin S, base ≤ i.val → s.regs i = 0)
    (cap : peak env e ≤ M) :
    Exec M (expression e addr base room) s [] (s.write (outputReg e base room) (e.eval env)) := by
  induction e generalizing base s with
  | input v =>
    simpa only [← reads v, Expr.eval, expression, outputReg] using copy_value (src := addr v) (low v) room hs free
  | bin op x y ix iy =>
    have space : base+max 4 (max (need x) (need y+1)) ≤ S := room
    simp only [peak] at cap
    have xcap := eval_le_peak (env := env) x
    have ycap := eval_le_peak (env := env) y
    let left := outputReg x base (by omega : base+need x ≤ S)
    have lval : left.val = base := rfl
    let sx := s.write left (x.eval env)
    have readx (i : Input) : sx.regs (addr i) = env i := by
      have ne : addr i ≠ left := by have := low i; intro eq; have := congrArg Fin.val eq; omega
      simp [sx, Data.write, put, ne, reads]
    have freex (i : Fin S) (hi : base+1 ≤ i.val) : sx.regs i = 0 := by
      have ne : i ≠ left := by intro eq; subst i; omega
      simp [sx, Data.write, put, ne, free i (by omega)]
    have first := ix base (by omega) s hs low reads free (by omega)
    have second := iy (base+1) (by omega) sx (write_fits hs (by omega))
      (fun i => Nat.lt_succ_of_lt (low i)) readx freex (by omega)
    exact .seq first (.seq second (call_run (by omega) hs free (by omega) (by omega)
      (Arithmetic.eval_run op (fun i => i.elim0) (by omega) (by omega) (by omega))))

#print axioms expression_run
#print axioms peak_bound
end SharedDNF.UniformDNF.Controller.CounterMachine
