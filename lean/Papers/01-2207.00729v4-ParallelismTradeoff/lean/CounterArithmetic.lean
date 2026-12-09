import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryPower

/-! Unit-counter implementations of the five arithmetic instructions in the
Lemma 2 controller. The first two counters hold the operands; two more
counters suffice for product, quotient, and remainder. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic

structure Values where
  x : Nat
  y : Nat
  q : Nat
  r : Nat
  deriving DecidableEq

inductive Slot where
  | x | y | q | r
  deriving DecidableEq

def Slot.addr : Slot → Fin (R+1+1+1+1)
  | .x => 0
  | .y => (0 : Fin (R+1+1+1)).succ
  | .q => (0 : Fin (R+1+1)).succ.succ
  | .r => (0 : Fin (R+1)).succ.succ.succ

def Values.get (v : Values) : Slot → Nat
  | .x => v.x | .y => v.y | .q => v.q | .r => v.r

def Values.set (v : Values) (i : Slot) (z : Nat) : Values :=
  match i with
  | .x => {v with x := z} | .y => {v with y := z}
  | .q => {v with q := z} | .r => {v with r := z}

private theorem Values.ext_get {v w : Values} (h : ∀ s, v.get s = w.get s) : v = w := by
  cases v; cases w; congr 1 <;> first | exact h .x | exact h .y | exact h .q | exact h .r

@[simp] private theorem get_set (v : Values) (i j : Slot) (n : Nat) :
    (v.set i n).get j = if j = i then n else v.get j := by cases i <;> cases j <;> rfl

private def Fits (v : Values) (M : Nat) := ∀ s, v.get s ≤ M

private theorem fits_set (h : Fits v M) (hn : n ≤ M) : Fits (v.set s n) M := by
  intro j; simp only [get_set]; split <;> first | exact hn | exact h _

def frame (d : Data R) (v : Values) : Data (R+1+1+1+1) :=
  ((((d.push v.r).push v.q).push v.y).push v.x)

private theorem frame_fits (hd : d.Fits M) (h : Fits v M) : (frame d v).Fits M :=
  push_fits (h .x) (push_fits (h .y) (push_fits (h .q) (push_fits (h .r) hd)))

private theorem take_pos (d : Data R) (i : Slot) (h : v.get i = n+1) :
    (Probe.dec i.addr).take (frame d v) = some (frame d (v.set i n)) := by
  cases v with
  | mk x y q r =>
    cases i with
    | x => change x = n+1 at h; subst x; exact front_take ..
    | y =>
      change y = n+1 at h; subst y
      change (Probe.dec (0 : Fin (R+1+1+1))).lift.take _ = _; rw [frame, probe_push, front_take]; rfl
    | q =>
      change q = n+1 at h; subst q
      change (Probe.dec (0 : Fin (R+1+1))).lift.lift.take _ = _; rw [frame, probe_push, probe_push, front_take]; rfl
    | r =>
      change r = n+1 at h; subst r
      change (Probe.dec (0 : Fin (R+1))).lift.lift.lift.take _ = _; rw [frame, probe_push, probe_push, probe_push, front_take]; rfl

private theorem take_zero (d : Data R) (i : Slot) (h : v.get i = 0) :
    (Probe.dec i.addr).take (frame d v) = none := by
  cases v with
  | mk x y q r =>
    cases i with
    | x => change x = 0 at h; subst x; rfl
    | y => change y = 0 at h; subst y; rfl
    | q => change q = 0 at h; subst q; rfl
    | r => change r = 0 at h; subst r; rfl

private theorem inc_run (s : Slot) (hd : d.Fits M) (h : Fits v M) (cap : v.get s+1 ≤ M) :
    Exec M (.inc s.addr) (frame d v) [] (frame d (v.set s (v.get s+1))) := by
  cases s with
  | x => exact front_inc _ cap (push_fits (h .y) (push_fits (h .q) (push_fits (h .r) hd)))
  | y => exact (front_inc _ cap (push_fits (h .q) (push_fits (h .r) hd))).push (h .x)
  | q => exact ((front_inc _ cap (push_fits (h .r) hd)).push (h .y)).push (h .x)
  | r => exact (((front_inc _ cap hd).push (h .q)).push (h .y)).push (h .x)

private def clear (s : Slot) : Block (R+1+1+1+1) := .loop (.dec s.addr) .skip

private theorem clear_run (s : Slot) (hd : d.Fits M) (h : Fits v M) :
    Exec M (clear s) (frame d v) [] (frame d (v.set s 0)) := by
  generalize eq : v.get s = n
  induction n generalizing v with
  | zero =>
    have id : v.set s 0 = v := Values.ext_get fun j => by by_cases e : j = s <;> simp [e, eq]
    rw [id]
    exact .stop (frame_fits hd h) (take_zero _ _ eq)
  | succ n ih =>
    have h' := fits_set (s := s) h (show n ≤ M by have := h s; omega)
    have recurred := ih h' (by simp)
    have id : (v.set s n).set s 0 = v.set s 0 := Values.ext_get fun j => by by_cases e : j = s <;> simp [e]
    rw [id] at recurred
    exact .again (frame_fits hd h) (take_pos _ _ eq) (.skip (frame_fits hd h')) recurred

private def move (i j : Slot) : Block (R+1+1+1+1) := .loop (.dec i.addr) (.inc j.addr)

/-- Consume one counter into another. The peak destination is its final sum. -/
private theorem move_run (ne : i ≠ j) (hd : d.Fits M) (h : Fits v M) (cap : v.get j+v.get i ≤ M) :
    Exec M (move i j) (frame d v) [] (frame d ((v.set i 0).set j (v.get j+v.get i))) := by
  generalize eq : v.get i = n at cap ⊢
  induction n generalizing v with
  | zero =>
    have id : (v.set i 0).set j (v.get j+0) = v := by
      apply Values.ext_get; intro k; by_cases a : k = i <;> by_cases b : k = j <;> simp_all
    rw [id]; exact .stop (frame_fits hd h) (take_zero _ _ eq)
  | succ n ih =>
    let a := v.set i n
    let w := a.set j (a.get j+1)
    have hi : n ≤ M := by have := h i; omega
    have aj : a.get j = v.get j := by simp [a, Ne.symm ne]
    have top : a.get j+1 ≤ M := by omega
    have wf : Fits w M := fits_set (fits_set h hi) top
    have wi : w.get i = n := by simp [w, a, ne]
    have wj : w.get j = v.get j+1 := by simp [w, aj]
    have recurred := ih wf wi (by omega)
    have id : (w.set i 0).set j (w.get j+n) = (v.set i 0).set j (v.get j+(n+1)) := by
      apply Values.ext_get; intro k
      by_cases e : k = j
      · simp [e, wj]; omega
      · by_cases f : k = i <;> simp [e, f, w, a, ne]
    rw [id] at recurred
    exact .again (frame_fits hd h) (take_pos _ _ eq) (inc_run j hd (fits_set h hi) top) recurred

private theorem fit4 (a : x ≤ M) (b : y ≤ M) (c : q ≤ M) (e : r ≤ M) : Fits ⟨x,y,q,r⟩ M := by
  intro s; cases s <;> assumption

local macro "bound" : tactic => `(tactic| ((try dsimp only [Values.set, Values.get]) <;> omega))
local macro "fits4" : tactic => `(tactic| (apply fit4 <;> bound))

private def subtract : Block (R+1+1+1+1) :=
  .loop (.dec Slot.y.addr) (.branch (.dec Slot.x.addr) .skip .skip)

private theorem subtract_run (hd : d.Fits M) (hx : x ≤ M) (hy : y ≤ M) :
    Exec M subtract (frame d ⟨x,y,0,0⟩) [] (frame d ⟨x-y,0,0,0⟩) := by
  induction y generalizing x with
  | zero => exact .stop (frame_fits hd (fit4 hx hy (by omega) (by omega))) (take_zero _ .y rfl)
  | succ y ih =>
    have h := fit4 hx hy (Nat.zero_le M) (Nat.zero_le M)
    have rest := ih (x := x-1) (by omega) (by omega)
    rw [show x-1-y = x-(y+1) by omega] at rest
    refine Exec.again (u := []) (frame_fits hd h) (take_pos _ .y rfl) ?_ rest
    cases x with
    | zero => exact .no (take_zero _ .x rfl) (.skip (frame_fits hd (by fits4)))
    | succ x =>
      exact .yes (frame_fits hd (by fits4)) (take_pos _ .x rfl)
        (.skip (frame_fits hd (by fits4)))

private def multiply : Block (R+1+1+1+1) :=
  let collect := Block.loop (.dec Slot.y.addr) (.seq (.inc Slot.q.addr) (.inc Slot.r.addr))
  .seq (.loop (.dec Slot.x.addr) (.seq collect (move .r .y)))
    (.seq (clear .y) (move .q .x))

private theorem multiply_run {d : Data R} (hd : d.Fits M) (hx : x ≤ M) (hy : y ≤ M) (hp : x*y ≤ M) :
    Exec M multiply (frame d ⟨x,y,0,0⟩) [] (frame d ⟨x*y,0,0,0⟩) := by
  let collect : Block (R+1+1+1+1) := .loop (.dec Slot.y.addr) (.seq (.inc Slot.q.addr) (.inc Slot.r.addr))
  have add (x l z t : Nat) (xb : x ≤ M) (cap : z+l ≤ M) (rCap : t+l ≤ M) :
      Exec M collect (frame d ⟨x,l,z,t⟩) [] (frame d ⟨x,0,z+l,t+l⟩) := by
    induction l generalizing z t with
    | zero => exact .stop (frame_fits hd (by fits4)) (take_zero _ .y rfl)
    | succ l ih =>
      have rest := ih (z+1) (t+1) (by omega) (by omega)
      rw [show z+1+l=z+(l+1) by omega, show t+1+l=t+(l+1) by omega] at rest
      exact .again (frame_fits hd (by fits4)) (take_pos _ .y rfl)
        (.seq (inc_run .q hd (by fits4) (by bound)) (inc_run .r hd (by fits4) (by bound))) rest
  have prodLoop (l z : Nat) (hl : l ≤ M) (cap : z+l*y ≤ M) :
      Exec M (.loop (.dec Slot.x.addr) (.seq collect (move .r .y)))
        (frame d ⟨l,y,z,0⟩) [] (frame d ⟨0,y,z+l*y,0⟩) := by
    induction l generalizing z with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero] at cap ⊢
      exact .stop (frame_fits hd (by fits4)) (take_zero d .x rfl)
    | succ l ih =>
      rw [Nat.succ_mul] at cap ⊢
      have rest := ih (z+y) (by omega) (by omega)
      rw [show z+y+l*y=z+(l*y+y) by omega] at rest
      have fill := add l y z 0 (by omega) (by omega) (by omega)
      simp only [Nat.zero_add] at fill
      have restore := move_run (i := .r) (j := .y) (by decide) hd (v := ⟨l,0,z+y,y⟩) (by fits4) (by bound)
      simp only [Values.set, Values.get, Nat.zero_add] at restore
      exact .again (frame_fits (v := ⟨l+1,y,z,0⟩) hd (by fits4)) (take_pos _ .x rfl) (.seq fill restore) rest
  have loop := prodLoop x 0 hx (by omega)
  simp only [Nat.zero_add] at loop
  refine .seq loop (.seq (clear_run .y hd (by fits4)) ?_)
  simpa [Values.set, Values.get] using
    move_run (i := .q) (j := .x) (v := ⟨0,0,x*y,0⟩) (by decide) hd (by fits4) (by bound)

/-- Count up the remainder while counting down the complementary part of
the divisor. At a full group, increment the quotient and reset the remainder. -/
private def divideLoop : Block (R+1+1+1+1) :=
  .loop (.dec Slot.x.addr) (.branch (.dec Slot.y.addr) (.inc Slot.r.addr)
    (.seq (.inc Slot.q.addr) (move .r .y)))

private theorem divide_loop_run (hd : d.Fits M) (hD : b+1 ≤ M) (hrem : r ≤ b)
    (cap : q*(b+1)+r+x ≤ M) :
    let total := q*(b+1)+r+x
    let rem := total % (b+1)
    Exec M divideLoop (frame d ⟨x,b-r,q,r⟩) []
      (frame d ⟨0,b-rem,total/(b+1),rem⟩) := by
  dsimp only
  induction x generalizing q r with
  | zero =>
    have qcap : q ≤ M := by rw [Nat.mul_succ] at cap; omega
    have rem : (q*(b+1)+r)%(b+1) = r := by simp [Nat.mul_comm q, Nat.add_mod, Nat.mod_eq_of_lt (show r < b+1 by omega)]
    have quot : (q*(b+1)+r)/(b+1) = q := by
      rw [Nat.mul_comm q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
    simp only [Nat.add_zero, rem, quot]
    exact .stop (frame_fits hd (by fits4)) (take_zero _ .x rfl)
  | succ x ih =>
    have qcap : q+1 ≤ M := by rw [Nat.mul_succ] at cap; omega
    by_cases full : r = b
    · subst r
      have same : (q+1)*(b+1)+0+x = q*(b+1)+b+(x+1) := by rw [Nat.succ_mul]; omega
      have rest := ih (q := q+1) (r := 0) (Nat.zero_le _) (by omega)
      rw [same] at rest
      simp only [Nat.sub_self, Nat.sub_zero] at *
      refine Exec.again (u := []) (frame_fits (v := ⟨x+1,0,q,b⟩) hd (by fits4)) (take_pos _ .x rfl) (.no (take_zero _ .y rfl)
        (.seq (inc_run .q hd (by fits4) (by bound)) ?_)) rest
      simpa [Values.get, Values.set] using
        move_run (i := .r) (j := .y) (v := ⟨x,0,q+1,b⟩) (by decide) hd (by fits4) (by bound)
    · have same : q*(b+1)+(r+1)+x = q*(b+1)+r+(x+1) := by omega
      have rest := ih (q := q) (r := r+1) (by omega) (by omega)
      rw [same] at rest
      exact .again (frame_fits hd (by fits4)) (take_pos _ .x rfl)
        (.yes (frame_fits hd (by fits4)) (take_pos _ .y (n := b-(r+1)) (by bound))
          (inc_run .r hd (by fits4) (by bound))) rest

private def divide (quotient : Bool) : Block (R+1+1+1+1) :=
  let result := if quotient then Slot.q else Slot.r
  let discard := if quotient then Slot.r else Slot.q
  .branch (.dec Slot.y.addr)
    (.seq divideLoop (.seq (clear .y) (.seq (clear discard) (move result .x))))
    (if quotient then clear .x else .skip)

private theorem divide_run (which : Bool) (hd : d.Fits M) (hx : x ≤ M) (hy : y ≤ M) :
    Exec M (divide which) (frame d ⟨x,y,0,0⟩) []
      (frame d ⟨if which then x/y else x%y,0,0,0⟩) := by
  cases y with
  | zero =>
    cases which
    · simpa [divide] using Exec.no (a := _) (take_zero d .y (v := ⟨x,0,0,0⟩) rfl)
        (Exec.skip (frame_fits hd (fit4 hx hy (by omega) (by omega))))
    · simpa [divide, Values.set] using Exec.no (a := _) (take_zero d .y (v := ⟨x,0,0,0⟩) rfl)
        (clear_run .x hd (fit4 hx hy (by omega) (by omega)))
  | succ b =>
    have boundQ := Nat.div_le_self x (b+1)
    have boundR := Nat.mod_lt x (Nat.succ_pos b)
    change x%(b+1) < b+1 at boundR
    have work := divide_loop_run (q := 0) (r := 0) hd hy (Nat.zero_le _) (by simpa using hx)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at work
    refine .yes (frame_fits hd (fit4 hx hy (by omega) (by omega))) (take_pos _ .y rfl)
      (.seq work (.seq (clear_run .y hd (by fits4)) ?_))
    cases which
    · refine .seq (clear_run .q hd (by fits4)) ?_
      simpa [Values.get, Values.set] using move_run (i := .r) (j := .x) (v := ⟨0,0,0,x%(b+1)⟩) (by decide) hd (by fits4) (by bound)
    · refine .seq (clear_run .r hd (by fits4)) ?_
      simpa [Values.get, Values.set] using move_run (i := .q) (j := .x) (v := ⟨0,0,x/(b+1),0⟩) (by decide) hd (by fits4) (by bound)

/-- Operands arrive in x and y; x holds the result and the other three
slots return to zero. The entire caller store and unread input are preserved. -/
def eval : Op → Block (R+1+1+1+1)
  | .plus => move .y .x
  | .minus => subtract
  | .times => multiply
  | .quotient => divide true
  | .remainder => divide false

theorem eval_run (op : Op) (hd : d.Fits M) (ha : a ≤ M) (hb : b ≤ M) (hout : op.apply a b ≤ M) :
    Exec M (eval op) (frame d ⟨a,b,0,0⟩) [] (frame d ⟨op.apply a b,0,0,0⟩) := by
  cases op with
  | plus => exact move_run (i := .y) (j := .x) (by decide) hd (fit4 ha hb (by omega) (by omega)) hout
  | minus => exact subtract_run hd ha hb
  | times => exact multiply_run hd ha hb hout
  | quotient => exact divide_run true hd ha hb
  | remainder => exact divide_run false hd ha hb

/-- Copy x into a fresh y, restoring x after the scan. -/
def copy : Block (R+1+1+1+1) :=
  .seq (.loop (.dec Slot.x.addr) (.seq (.inc Slot.y.addr) (.inc Slot.q.addr))) (move .q .x)

theorem copy_run (hd : d.Fits M) (ha : a ≤ M) :
    Exec M copy (frame d ⟨a,0,0,0⟩) [] (frame d ⟨a,a,0,0⟩) := by
  have loop (l t : Nat) (h : l+t = a) :
      Exec M (.loop (.dec Slot.x.addr) (.seq (.inc Slot.y.addr) (.inc Slot.q.addr)))
        (frame d ⟨l,t,t,0⟩) [] (frame d ⟨0,a,a,0⟩) := by
    induction l generalizing t with
    | zero => simp at h; subst t; exact .stop (frame_fits hd (by fits4)) (take_zero _ .x rfl)
    | succ l ih =>
      exact .again (frame_fits hd (by fits4)) (take_pos _ .x rfl)
        (.seq (inc_run .y hd (by fits4) (by bound)) (inc_run .q hd (by fits4) (by bound))) (ih (t+1) (by omega))
  refine .seq (loop a 0 (by omega)) ?_
  simpa [Values.get, Values.set] using
    move_run (i := .q) (j := .x) (v := ⟨0,a,a,0⟩) (by decide) hd (by fits4) (by bound)

/-- One halving pass alternates the remainder between zero and one.
The second operand is preserved as the outer bit-position counter. -/
private def parityLoop : Block (R+1+1+1+1) :=
  .loop (.dec Slot.x.addr) (.branch (.dec Slot.r.addr) (.inc Slot.q.addr) (.inc Slot.r.addr))

private theorem parity_loop_run (hd : d.Fits M) (hy : y ≤ M) (bit : r ≤ 1)
    (cap : q*2+r+x ≤ M) :
    let total := q*2+r+x
    Exec M parityLoop (frame d ⟨x,y,q,r⟩) [] (frame d ⟨0,y,total/2,total%2⟩) := by
  dsimp only
  induction x generalizing q r with
  | zero =>
    have rem : (q*2+r)%2 = r := by simp [Nat.add_mod, Nat.mod_eq_of_lt (show r < 2 by omega)]
    have quot : (q*2+r)/2 = q := by rw [Nat.mul_comm q, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega)]; omega
    simp only [Nat.add_zero, rem, quot]
    exact .stop (frame_fits hd (by fits4)) (take_zero _ .x rfl)
  | succ x ih =>
    by_cases e : r = 0
    · subst r
      have rest := ih (q := q) (r := 1) (by omega) (by omega)
      rw [show q*2+1+x = q*2+0+(x+1) by omega] at rest
      exact .again (frame_fits hd (by fits4)) (take_pos _ .x rfl)
        (.no (take_zero _ .r rfl) (inc_run .r hd (by fits4) (by bound))) rest
    · have one : r = 1 := by omega
      subst r
      have rest := ih (q := q+1) (r := 0) (by omega) (by omega)
      rw [show (q+1)*2+0+x = q*2+1+(x+1) by omega] at rest
      exact .again (frame_fits hd (by fits4)) (take_pos _ .x rfl)
        (.yes (frame_fits hd (by fits4)) (take_pos _ .r rfl) (inc_run .q hd (by fits4) (by bound))) rest

private def halve (keepParity : Bool) : Block (R+1+1+1+1) :=
  .seq parityLoop (if keepParity then .seq (clear .q) (move .r .x) else .seq (clear .r) (move .q .x))

private theorem halve_run (keepParity : Bool) (hd : d.Fits M) (hx : x ≤ M) (hy : y ≤ M) :
    Exec M (halve keepParity) (frame d ⟨x,y,0,0⟩) []
      (frame d ⟨if keepParity then x%2 else x/2,y,0,0⟩) := by
  have p := parity_loop_run (r := 0) (q := 0) hd hy (by decide) (by simpa using hx)
  simp only [Nat.zero_mul, Nat.zero_add] at p
  have hr := Nat.mod_le x 2
  have hq := Nat.div_le_self x 2
  cases keepParity with
  | false =>
    refine .seq p (.seq (clear_run .r hd (by fits4)) ?_)
    simpa [Values.get, Values.set] using move_run (i := .q) (j := .x) (v := ⟨0,y,x/2,0⟩) (by decide) hd (by fits4) (by bound)
  | true =>
    refine .seq p (.seq (clear_run .q hd (by fits4)) ?_)
    simpa [Values.get, Values.set] using move_run (i := .r) (j := .x) (v := ⟨0,y,0,x%2⟩) (by decide) hd (by fits4) (by bound)

/-- Shift right by repeated halving, then read the parity. All counters
remain bounded even if the requested bit index exceeds the operand width. -/
def digit : Block (R+1+1+1+1) := .seq (.loop (.dec Slot.y.addr) (halve false)) (halve true)

theorem digit_run (hd : d.Fits M) (ha : a ≤ M) (hb : b ≤ M) :
    Exec M digit (frame d ⟨a,b,0,0⟩) [] (frame d ⟨(a.testBit b).toNat,0,0,0⟩) := by
  have shift (x y : Nat) (hx : x ≤ M) (hy : y ≤ M) :
      Exec M (.loop (.dec Slot.y.addr) (halve false)) (frame d ⟨x,y,0,0⟩) [] (frame d ⟨x / 2^y,0,0,0⟩) := by
    induction y generalizing x with
    | zero => simp only [Nat.pow_zero, Nat.div_one]; exact .stop (frame_fits hd (by fits4)) (take_zero _ .y rfl)
    | succ y ih =>
      have rest := ih (x/2) (Nat.le_trans (Nat.div_le_self ..) hx) (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at rest
      exact .again (frame_fits (v := ⟨x,y+1,0,0⟩) hd (by fits4)) (take_pos _ .y rfl) (halve_run (y := y) false hd hx (by omega)) rest
  refine .seq (shift a b ha hb) ?_
  have par := halve_run (y := 0) true hd (Nat.le_trans (Nat.div_le_self a (2^b)) ha) (Nat.zero_le _)
  have eq : (a.testBit b).toNat = (a/2^b)%2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_lt (a/2^b) (by decide : 0 < 2)
    by_cases h : (a/2^b)%2 = 1 <;> simp [h] <;> omega
  simpa [eq] using par

private def bitLength (x : Nat) := if x=0 then 0 else x.log2+1

private theorem bitLength_half (x : Nat) : bitLength (x/2)=x.log2 := by
  conv => rhs; rw [Nat.log2_def]
  by_cases h : 2 ≤ x
  · simp [bitLength,h,show x/2≠0 by omega]
  · simp [bitLength,h,show x/2=0 by omega]

private def logLoop : Block (R+1+1+1+1) :=
  .loop (.dec Slot.x.addr) (.seq (.inc Slot.x.addr) (.seq (halve false) (.inc Slot.y.addr)))

private theorem log_loop_run (hd : d.Fits M) (cap : x+y ≤ M) :
    Exec M logLoop (frame d ⟨x,y,0,0⟩) [] (frame d ⟨0,y+bitLength x,0,0⟩) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    cases x with
    | zero =>
      simp only [bitLength]
      exact .stop (frame_fits hd (by fits4)) (take_zero _ .x rfl)
    | succ t =>
      have lt : (t+1)/2 < t+1 := by omega
      have recurred := ih _ lt (y := y+1) (by omega)
      rw [bitLength_half] at recurred
      have sum : y+1+(t+1).log2=y+bitLength (t+1) := by simp [bitLength,Nat.add_assoc,Nat.add_comm 1]
      rw [sum] at recurred
      exact Exec.again (u := []) (frame_fits (v := ⟨t+1,y,0,0⟩) hd (by fits4)) (take_pos _ .x rfl)
        (.seq (inc_run (v := ⟨t,y,0,0⟩) .x hd (by fits4) (by bound))
          (.seq (halve_run (x := t+1) (y := y) false hd (by omega) (by omega))
            (inc_run (v := ⟨(t+1)/2,y,0,0⟩) .y hd (by fits4) (by bound)))) recurred

/-- Floor logarithm in x, using the same four slots as bit selection.
Halving once before the loop also gives Lean's convention log2 0 = 0. -/
def logarithm : Block (R+1+1+1+1) :=
  .seq (clear .y) (.seq (halve false) (.seq logLoop (move .y .x)))

theorem logarithm_run (hd : d.Fits M) (ha : a ≤ M) (hb : b ≤ M) :
    Exec M logarithm (frame d ⟨a,b,0,0⟩) [] (frame d ⟨a.log2,0,0,0⟩) := by
  have loop := log_loop_run (x := a/2) (y := 0) hd (by omega)
  rw [bitLength_half,Nat.zero_add] at loop
  have cap := Nat.le_trans (Nat.log2_le_self a) ha
  refine .seq (clear_run .y hd (by fits4)) (.seq (halve_run (x := a) (y := 0) false hd ha (by omega)) (.seq loop ?_))
  simpa [Values.get,Values.set] using move_run (i := .y) (j := .x) (v := ⟨0,a.log2,0,0⟩) (by decide) hd (by fits4) (by bound)

/-- Determine strict order by consuming matching units and testing whether
any units remain in the second operand. -/
def less : Block (R+1+1+1+1) :=
  .seq (.loop (.dec Slot.x.addr) (.branch (.dec Slot.y.addr) .skip .skip))
    (.branch (.dec Slot.y.addr) (.seq (clear .y) (.inc Slot.x.addr)) .skip)

theorem less_run (hd : d.Fits M) (hx : x ≤ M) (hy : y ≤ M) :
    Exec M less (frame d ⟨x,y,0,0⟩) [] (frame d ⟨(decide (x<y)).toNat,0,0,0⟩) := by
  have loop (a b : Nat) (ha : a ≤ M) (hb : b ≤ M) :
      Exec M (.loop (.dec Slot.x.addr) (.branch (.dec Slot.y.addr) .skip .skip))
        (frame d ⟨a,b,0,0⟩) [] (frame d ⟨0,b-a,0,0⟩) := by
    induction a generalizing b with
    | zero => exact .stop (frame_fits hd (by fits4)) (take_zero _ .x rfl)
    | succ a ih =>
      have rest := ih (b-1) (by omega) (by omega)
      rw [show b-1-a = b-(a+1) by omega] at rest
      refine Exec.again (u := []) (frame_fits hd (by fits4)) (take_pos _ .x rfl) ?_ rest
      cases b with
      | zero => exact .no (take_zero _ .y rfl) (.skip (frame_fits hd (by fits4)))
      | succ b =>
        exact .yes (frame_fits hd (by fits4)) (take_pos _ .y rfl) (.skip (frame_fits hd (by fits4)))
  refine .seq (loop x y hx hy) ?_
  by_cases h : x < y
  · simp only [h, decide_true, Bool.toNat_true]
    exact .yes (frame_fits hd (by fits4)) (take_pos _ .y (n := y-x-1) (by bound))
      (.seq (clear_run .y hd (by fits4)) (inc_run .x hd (by fits4) (by bound)))
  · simp only [h, decide_false, Bool.toNat_false, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]
    exact .no (take_zero _ .y rfl) (.skip (frame_fits hd (by fits4)))

/-- Zero signals that the power of two would exceed the given cap. -/
def cappedPower (cap k : Nat) := if 2^k≤cap then 2^k else 0

theorem cappedPower_le (cap k : Nat) : cappedPower cap k≤cap := by
  unfold cappedPower; split <;> omega

private def doubleIntoR : Block (R+1+1+1+1) :=
  .loop (.dec Slot.q.addr) (.branch (.dec Slot.x.addr)
    (.seq (.inc Slot.r.addr) (.inc Slot.r.addr)) (.seq (clear .q) (clear .r)))

private theorem doubleIntoR_run (hd : d.Fits M) (hy : y≤M) (cap : x+q+r≤M) :
    Exec M doubleIntoR (frame d ⟨x,y,q,r⟩) []
      (frame d ⟨x-q,y,0,if q≤x then r+2*q else 0⟩) := by
  induction q generalizing x r with
  | zero =>
    simp only [Nat.sub_zero,Nat.zero_le,ite_true,Nat.mul_zero,Nat.add_zero]
    exact .stop (frame_fits hd (by fits4)) (take_zero _ .q rfl)
  | succ q ih =>
    cases x with
    | zero =>
      simp only [Nat.zero_sub]
      exact Exec.again (u:=[]) (frame_fits hd (by fits4)) (take_pos _ .q rfl)
        (.no (take_zero _ .x rfl) (.seq (clear_run .q hd (by fits4)) (clear_run .r hd (by fits4))))
        (.stop (frame_fits hd (by fits4)) (take_zero _ .q rfl))
    | succ x =>
      have recurred := ih (x:=x) (r:=r+1+1) (by omega)
      simp only [Nat.succ_sub_succ,Nat.succ_le_succ_iff,show r+1+1+2*q=r+2*(q+1) by omega] at recurred ⊢
      exact Exec.again (u:=[]) (frame_fits hd (by fits4)) (take_pos _ .q rfl)
        (.yes (frame_fits hd (by fits4)) (take_pos _ .x rfl)
          (.seq (inc_run .r hd (by fits4) (by bound)) (inc_run .r hd (by fits4) (by bound)))) recurred

private def growPower : Block (R+1+1+1+1) :=
  .loop (.dec Slot.y.addr) (.seq doubleIntoR (move .r .q))

private theorem growPower_run (hd : d.Fits M) (hy : y≤M) (cap : x+q≤M) :
    let p := q*2^y
    Exec M growPower (frame d ⟨x,y,q,0⟩) []
      (frame d ⟨if p≤x+q then x+q-p else 0,0,if p≤x+q then p else 0,0⟩) := by
  dsimp only
  induction y generalizing x q with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.le_add_left,ite_true,Nat.add_sub_cancel]
    exact .stop (frame_fits hd (by fits4)) (take_zero _ .y rfl)
  | succ y ih =>
    have pow : q*2^(y+1)=(2*q)*2^y := by rw [Nat.pow_succ,Nat.mul_comm (2^y),←Nat.mul_assoc,Nat.mul_comm q]
    rw [pow]
    let z := if q≤x then 2*q else 0
    have zv : z≤M := by dsimp [z]; split <;> omega
    have next := doubleIntoR_run (x:=x) (q:=q) (r:=0) hd (show y≤M by omega) (by omega)
    simp only [Nat.zero_add] at next
    have copy := move_run (v:=⟨x-q,y,0,z⟩) (i:=.r) (j:=.q) (by decide) hd (by fits4) (by bound)
    refine Exec.again (u:=[]) (frame_fits hd (by fits4)) (take_pos _ .y rfl) (.seq next copy) ?_
    by_cases h : q≤x
    · have sum : (x-q)+2*q=x+q := by omega
      simpa only [growPower,z,ite_eq_left h,sum,Values.get,Values.set,Nat.zero_add] using ih (x:=x-q) (q:=2*q) (by omega) (by omega)
    · have lt : x+q<(2*q)*2^y := Nat.lt_of_lt_of_le (by omega : x+q<2*q)
        (by simpa using Nat.mul_le_mul_left (2*q) (Nat.two_pow_pos y))
      simp only [ite_eq_right (Nat.not_le.mpr lt)]
      have recurred := ih (x:=0) (q:=0) (by omega) (by omega)
      simpa [growPower,z,h,Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.not_le.mp h)),Values.set,Values.get] using recurred

def cappedPowerBlock : Block (R+1+1+1+1) :=
  .branch (.dec Slot.x.addr)
    (.seq (.inc Slot.q.addr) (.seq growPower (.seq (clear .x) (move .q .x))))
    (clear .y)

theorem cappedPower_run (hd : d.Fits M) (ha : a≤M) (hb : b≤M) :
    Exec M cappedPowerBlock (frame d ⟨a,b,0,0⟩) [] (frame d ⟨cappedPower a b,0,0,0⟩) := by
  cases a with
  | zero =>
    simp only [cappedPower,ite_eq_right (Nat.not_le.mpr (Nat.two_pow_pos b))]
    exact .no (take_zero _ .x rfl) (clear_run .y hd (by fits4))
  | succ a =>
    have recurred := growPower_run (x:=a) (q:=1) hd hb (by omega)
    simp only [Nat.one_mul] at recurred
    let out := cappedPower (a+1) b
    let rest := if 2^b≤a+1 then a+1-2^b else 0
    have ho : out≤M := Nat.le_trans (cappedPower_le (a+1) b) ha
    have hr : rest≤M := by unfold rest; split; exact Nat.le_trans (Nat.sub_le ..) ha; exact Nat.zero_le _
    have mv := move_run (v:=⟨0,0,out,0⟩) (i:=.q) (j:=.x) (by decide) hd (by fits4) (by bound)
    exact .yes (frame_fits hd (by fits4)) (take_pos _ .x rfl)
      (.seq (inc_run .q hd (by fits4) (by bound))
        (.seq recurred (.seq (clear_run (v:=⟨rest,0,out,0⟩) .x hd (by fits4)) (by simpa [Values.get,Values.set] using mv))))

#print axioms cappedPower_run

#print axioms digit_run
#print axioms eval_run
end SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic
