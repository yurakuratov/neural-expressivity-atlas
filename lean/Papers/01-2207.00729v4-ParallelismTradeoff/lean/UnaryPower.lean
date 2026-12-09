import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterBlocks

/-! Fixed-exponent preprocessing for the width rule k = floor(log₂(n^c)).
One pass over unary n initializes the loop counts. At each nesting level a
pair of counters runs down and restores its count. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine

def Data.push (x : Nat) (d : Data R) : Data (R+1) := ⟨d.input, Fin.cases x d.regs⟩

theorem push_fits {d : Data R} (h : x ≤ M) (hd : d.Fits M) : (d.push x).Fits M := by
  intro i; exact Fin.cases (motive := fun j => (d.push x).regs j ≤ M) h hd i

def Probe.lift : Probe R → Probe (R+1)
  | .read => .read
  | .dec i => .dec i.succ

def Block.lift : Block R → Block (R+1)
  | .skip => .skip
  | .inc r => .inc r.succ
  | .emit t => .emit t
  | .seq a b => .seq a.lift b.lift
  | .loop t a => .loop t.lift a.lift
  | .branch t a b => .branch t.lift a.lift b.lift

private theorem put_succ (f : Fin R → Nat) (i : Fin R) (x v : Nat) :
    put (Fin.cases x f) i.succ v = Fin.cases x (put f i v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [put, Ne.symm (Fin.succ_ne_zero i)]
  · by_cases e : k = i <;> simp [put, e]

private theorem put_zero (f : Fin R → Nat) (x v : Nat) :
    put (Fin.cases x f) 0 v = Fin.cases v f := by
  funext j; exact Fin.cases (by simp) (fun i => by simp [put, Fin.succ_ne_zero i]) j

theorem inc_push (d : Data R) (x : Nat) (i : Fin R) :
    (d.push x).inc i.succ = (d.inc i).push x := by simp [Data.inc, Data.push, put_succ]

theorem probe_push (t : Probe R) (d : Data R) (x : Nat) :
    t.lift.take (d.push x) = (t.take d).map (Data.push x) := by
  cases t with
  | read => cases e : d.input <;> simp [Probe.lift, Probe.take, Data.push, e]
  | dec i => cases e : d.regs i <;> simp [Probe.lift, Probe.take, Data.push, e, put_succ]

theorem Exec.push (run : Exec M b d out e) (hx : x ≤ M) :
    Exec M b.lift (d.push x) out (e.push x) := by
  induction run with
  | skip h => exact .skip (push_fits hx h)
  | @inc d r h h' =>
    rw [← inc_push]
    exact .inc (push_fits hx h) (inc_push .. ▸ push_fits hx h')
  | emit h => exact .emit (push_fits hx h)
  | seq _ _ a b => exact .seq a b
  | yes hd ht _ ih => exact .yes (push_fits hx hd) (by rw [probe_push, ht]; rfl) ih
  | no ht _ ih => exact .no (by rw [probe_push, ht]; rfl) ih
  | again hd ht _ _ ia ib => exact .again (push_fits hx hd) (by rw [probe_push, ht]; rfl) ia ib
  | stop hd ht => exact .stop (push_fits hx hd) (by rw [probe_push, ht]; rfl)

theorem front_inc (d : Data R) (hn : n+1 ≤ M) (hd : d.Fits M) :
    Exec M (.inc 0) (d.push n) [] (d.push (n+1)) := by
  have eq : (d.push n).inc 0 = d.push (n+1) := by simp [Data.push, Data.inc, put_zero]
  rw [← eq]
  exact .inc (push_fits (by omega) hd) (eq ▸ push_fits hn hd)

theorem front_take (d : Data R) (n : Nat) :
    (Probe.dec 0).take (d.push (n+1)) = some (d.push n) := by
  simp [Probe.take, Data.push, put_zero]

theorem front_empty (d : Data R) : (Probe.dec 0).take (d.push 0) = none := rfl

/-- Each successor level prepends a live count and its restoration register. -/
@[reducible] def slots : Nat → Nat
  | 0 => 1
  | c+1 => (slots c+1)+1

def counters (xs : List Unit) (n a : Nat) : (c : Nat) → Data (slots c)
  | 0 => ⟨xs, fun _ => a⟩
  | c+1 => ((counters xs n a c).push 0).push n

theorem counters_fit (c : Nat) (hn : n ≤ M) (ha : a ≤ M) :
    (counters xs n a c).Fits M := by
  induction c with
  | zero => exact fun _ => ha
  | succ c ih => exact push_fits hn (push_fits (Nat.zero_le _) ih)

def bump : (c : Nat) → Block (slots c)
  | 0 => .skip
  | c+1 => .seq (.inc 0) (bump c).lift.lift

private theorem bump_run (c : Nat) (hn : n+1 ≤ M) (ha : a ≤ M) :
    Exec M (bump c) (counters xs n a c) [] (counters xs (n+1) a c) := by
  induction c with
  | zero => exact .skip (fun _ => ha)
  | succ c ih =>
    exact .seq (front_inc _ hn (push_fits (Nat.zero_le _) (counters_fit c (by omega) ha)))
      ((ih.push (Nat.zero_le _)).push hn)

def populate (c : Nat) : Block (slots c) := .loop .read (bump c)

theorem populate_run (c : Nat) (xs : List Unit) (n : Nat) (h : n+xs.length ≤ M) :
    Exec M (populate c) (counters xs n 0 c) [] (counters [] (n+xs.length) 0 c) := by
  have readInput (ys : List Unit) (v : Nat) :
      (counters ys v 0 c).input = ys := by induction c <;> simp_all [counters, Data.push]
  have swap (ys zs : List Unit) (v : Nat) : {counters ys v 0 c with input := zs} = counters zs v 0 c := by
    clear readInput
    induction c with
    | zero => rfl
    | succ c ih => exact congrArg (fun d : Data (slots c) => (d.push 0).push v) ih
  induction xs generalizing n with
  | nil => exact .stop (counters_fit _ (by simpa using h) (Nat.zero_le _)) (by simp [Probe.take, readInput])
  | cons b xs ih =>
    have hn : n+1 ≤ M := by simp at h; omega
    have bound : n+1+xs.length ≤ M := by simp at h; omega
    have next := ih (n+1) bound
    have endeq : n+(b::xs).length = n+1+xs.length := by simp; omega
    rw [endeq]
    exact .again (counters_fit _ (by omega) (Nat.zero_le _)) (by simp [Probe.take, readInput, swap])
      (bump_run c hn (Nat.zero_le _)) next

def power : (c : Nat) → Block (slots c)
  | 0 => .inc 0
  | c+1 =>
    let count := Block.loop (.dec 0) (.seq (Block.inc 0).lift (power c).lift.lift)
    let restore := Block.loop (.dec (Fin.succ 0)) (.inc 0)
    .seq count restore

private theorem restore_run (d : Data R) (restored left : Nat) (hd : d.Fits M)
    (h : restored+left ≤ M) :
    Exec M (.loop (.dec (Fin.succ 0)) (.inc 0)) ((d.push left).push restored) []
      ((d.push 0).push (restored+left)) := by
  induction left generalizing restored with
  | zero =>
    exact .stop (push_fits h (push_fits (Nat.zero_le _) hd))
      (by change (Probe.dec 0).lift.take _ = _; rw [probe_push, front_empty]; rfl)
  | succ l ih =>
    have recurred := ih (restored+1) (by omega)
    rw [show restored+(l+1) = restored+1+l by omega]
    exact .again (push_fits (by omega) (push_fits (by omega) hd))
      (by change (Probe.dec 0).lift.take _ = _; rw [probe_push, front_take]; rfl)
      (front_inc _ (by omega) (push_fits (by omega) hd)) recurred

theorem power_run (c : Nat) (hn : n ≤ M) (ha : a+n^c ≤ M) :
    Exec M (power c) (counters xs n a c) [] (counters xs n (a+n^c) c) := by
  induction c generalizing a with
  | zero =>
    have eq : (counters xs n a 0).inc 0 = counters xs n (a+n^0) 0 := by
      unfold counters Data.inc; congr 1; funext i
      have h : i = 0 := Fin.ext (by change i.val = 0; have := i.isLt; change _ < 1 at this; omega)
      simp [h]
    rw [← eq]
    exact .inc (counters_fit _ hn (by omega)) (eq ▸ counters_fit _ hn ha)
  | succ c ih =>
    let count := Block.loop (.dec 0) (.seq (Block.inc 0).lift (power c).lift.lift)
    have drive (l u z : Nat) (total : l+u = n) (cap : z + l*n^c ≤ M) :
        Exec M count (((counters xs n z c).push u).push l) []
          (((counters xs n (z+l*n^c) c).push n).push 0) := by
      induction l generalizing u z with
      | zero =>
        simp at total cap ⊢
        subst u
        exact .stop (push_fits (Nat.zero_le _) (push_fits hn (counters_fit c hn cap))) (front_empty _)
      | succ l il =>
        rw [Nat.succ_mul] at cap ⊢
        have hcap : z+n^c ≤ M := by omega
        have inner := ((ih (a := z) hcap).push (show u+1 ≤ M by omega)).push (show l ≤ M by omega)
        have recurred := il (u+1) (z+n^c) (by omega) (by omega)
        rw [show z+(l*n^c+n^c) = z+n^c+l*n^c by omega]
        exact .again (push_fits (by omega) (push_fits (by omega) (counters_fit c hn (by omega))))
          (front_take _ _) (.seq ((front_inc _ (by omega) (counters_fit c hn (by omega))).push (by omega)) inner) recurred
    rw [Nat.pow_succ, Nat.mul_comm (n^c) n] at ha ⊢
    exact .seq (drive n 0 a (by omega) ha)
      (by simpa [counters] using restore_run (counters xs n (a+n*n^c) c) 0 n (counters_fit c hn ha) (by omega))

def accumulator : (c : Nat) → Fin (slots c)
  | 0 => 0
  | c+1 => (accumulator c).succ.succ

theorem read_accumulator (c : Nat) :
    (counters xs n a c).regs (accumulator c) = a := by
  induction c <;> simp_all [counters, accumulator, Data.push]

theorem dec_accumulator (c : Nat) :
    (Probe.dec (accumulator c)).take (counters xs n (a+1) c) = some (counters xs n a c) := by
  induction c with
  | zero =>
    simp only [Probe.take, read_accumulator]
    congr 2; funext i; have h : i = accumulator 0 := Fin.ext (by change i.val = 0; have := i.isLt; change _ < 1 at this; omega)
    simp [h, counters, accumulator]
  | succ c ih =>
    change ((Probe.dec (accumulator c)).lift.lift).take _ = _
    rw [counters, probe_push, probe_push, ih]; rfl

theorem empty_accumulator (c : Nat) :
    (Probe.dec (accumulator c)).take (counters xs n 0 c) = none := by
  simp [Probe.take, read_accumulator]

theorem power_preprocess (xs : List Unit) (c : Nat) :
    Exec (max xs.length (xs.length^c)) (.seq (populate c) (power c))
      (counters xs 0 0 c) [] (counters [] xs.length (xs.length^c) c) := by
  have prep := populate_run c xs 0 (M := max xs.length (xs.length^c)) (by simpa using Nat.le_max_left xs.length (xs.length^c))
  simp only [Nat.zero_add] at prep
  exact .seq prep (by simpa using power_run (xs := []) (a := 0) c (Nat.le_max_left xs.length (xs.length^c)) (by simpa using Nat.le_max_right xs.length (xs.length^c)))

#print axioms populate_run
#print axioms power_run
end SharedDNF.UniformDNF.Controller.CounterMachine
