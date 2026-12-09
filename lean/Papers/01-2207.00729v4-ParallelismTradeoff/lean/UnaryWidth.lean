import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryPower

/-! Turn the unary input into the exact width and row count needed by the
fixed-exponent generator. Every arithmetic update below assembles to unit
increments and conditional decrements. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine
namespace Width

abbrev Registers (R : Nat) := R+1+1+1+1

/-- From register zero upwards: width, row count, countdown to the next
power of two, transfer scratch, and the original counters. -/
def frame (d : Data R) (w r b t : Nat) : Data (Registers R) :=
  ((((d.push t).push b).push r).push w)

abbrev widthReg : Fin (Registers R) := 0
abbrev rowsReg : Fin (Registers R) := (0 : Fin (R+1+1+1)).succ
private abbrev waitReg : Fin (Registers R) := (0 : Fin (R+1+1)).succ.succ
private abbrev tempReg : Fin (Registers R) := (0 : Fin (R+1)).succ.succ.succ

private theorem fits (hd : d.Fits M) (hw : w ≤ M) (hr : r ≤ M) (hb : b ≤ M) (ht : t ≤ M) :
    (frame d w r b t).Fits M := push_fits hw (push_fits hr (push_fits hb (push_fits ht hd)))

private theorem incW (hd : d.Fits M) (hw : w+1 ≤ M) (hr : r ≤ M) (hb : b ≤ M) (ht : t ≤ M) :
    Exec M (.inc widthReg) (frame d w r b t) [] (frame d (w+1) r b t) :=
  front_inc _ hw (push_fits hr (push_fits hb (push_fits ht hd)))

private theorem incR (hd : d.Fits M) (hw : w ≤ M) (hr : r+1 ≤ M) (hb : b ≤ M) (ht : t ≤ M) :
    Exec M (.inc rowsReg) (frame d w r b t) [] (frame d w (r+1) b t) :=
  (front_inc _ hr (push_fits hb (push_fits ht hd))).push hw

private theorem incB (hd : d.Fits M) (hw : w ≤ M) (hr : r ≤ M) (hb : b+1 ≤ M) (ht : t ≤ M) :
    Exec M (.inc waitReg) (frame d w r b t) [] (frame d w r (b+1) t) :=
  ((front_inc _ hb (push_fits ht hd)).push hr).push hw

private theorem incT (hd : d.Fits M) (hw : w ≤ M) (hr : r ≤ M) (hb : b ≤ M) (ht : t+1 ≤ M) :
    Exec M (.inc tempReg) (frame d w r b t) [] (frame d w r b (t+1)) :=
  (((front_inc _ ht hd).push hb).push hr).push hw

/-- Use this rule in either direction: zero fails the probe, and a positive
counter is replaced by its predecessor. -/
private def takeNat (f : Nat → Data R) : Nat → Option (Data R)
  | 0 => none
  | n+1 => some (f n)

private theorem takeR (d : Data R) (w r b t : Nat) :
    (Probe.dec rowsReg).take (frame d w r b t) = takeNat (fun z => frame d w z b t) r := by
  change (Probe.dec 0).lift.take _ = _
  cases r <;> simp [frame, probe_push, front_take, front_empty, takeNat]

private theorem takeB (d : Data R) (w r b t : Nat) :
    (Probe.dec waitReg).take (frame d w r b t) = takeNat (fun z => frame d w r z t) b := by
  change (Probe.dec 0).lift.lift.take _ = _
  cases b <;> simp [frame, probe_push, front_take, front_empty, takeNat]

private theorem takeT (d : Data R) (w r b t : Nat) :
    (Probe.dec tempReg).take (frame d w r b t) = takeNat (fun z => frame d w r b z) t := by
  change (Probe.dec 0).lift.lift.lift.take _ = _
  cases t <;> simp [frame, probe_push, front_take, front_empty, takeNat]

private def doubleRows : Block (Registers R) :=
  let addTwo := Block.seq (.inc tempReg) (.seq (.inc tempReg) (.seq (.inc waitReg) (.inc waitReg)))
  .seq (.loop (.dec rowsReg) addTwo) (.loop (.dec tempReg) (.inc rowsReg))

private theorem double_run {d : Data R} (hd : d.Fits M) (hw : w ≤ M) (lim : 2*r ≤ M) :
    Exec M doubleRows (frame d w r 0 0) [] (frame d w (2*r) (2*r) 0) := by
  let addTwo : Block (Registers R) := .seq (.inc tempReg) (.seq (.inc tempReg) (.seq (.inc waitReg) (.inc waitReg)))
  have count (l u : Nat) (h : u+2*l = 2*r) :
      Exec M (.loop (.dec rowsReg) addTwo) (frame d w l u u) [] (frame d w 0 (2*r) (2*r)) := by
    induction l generalizing u with
    | zero =>
      simp at h; subst u
      exact .stop (fits hd hw (by omega) lim lim) (takeR ..)
    | succ l ih =>
      exact .again (fits hd hw (by omega) (by omega) (by omega)) (takeR ..)
        (.seq (incT hd hw (by omega) (by omega) (by omega))
          (.seq (incT hd hw (by omega) (by omega) (by omega))
            (.seq (incB hd hw (by omega) (by omega) (by omega)) (incB hd hw (by omega) (by omega) (by omega)))))
        (ih (u+2) (by omega))
  have move (l u : Nat) (h : u+l = 2*r) :
      Exec M (.loop (.dec tempReg) (.inc rowsReg)) (frame d w u (2*r) l) [] (frame d w (2*r) (2*r) 0) := by
    induction l generalizing u with
    | zero => simp at h; subst u; exact .stop (fits hd hw lim lim (by omega)) (takeT ..)
    | succ l ih =>
      exact .again (fits hd hw (by omega) lim (by omega)) (takeT ..)
        (incR hd hw (by omega) lim (by omega)) (ih (u+1) (by omega))
  exact .seq (count r 0 (by omega)) (move (2*r) 0 (by omega))

/-- Advance from a positive number v to v+1. A zero countdown marks the
last integer below the next power of two. -/
def tick : Block (Registers R) :=
  .branch (.dec waitReg) .skip
    (.seq (.inc widthReg) (.seq doubleRows (.branch (.dec waitReg) .skip .skip)))

private def remaining (v : Nat) := 2*2^v.log2-v-1

private theorem tick_run {d : Data R} (hd : d.Fits M) (hv : 0 < v) (lim : v+1 ≤ M) :
    Exec M tick (frame d v.log2 (2^v.log2) (remaining v) 0) []
      (frame d (v+1).log2 (2^(v+1).log2) (remaining (v+1)) 0) := by
  let r := 2^v.log2
  have hr : r ≤ v := Nat.log2_self_le (by omega)
  have hr0 : 0 < r := Nat.two_pow_pos _
  have hv2 : v < 2*r := by simpa [r, Nat.pow_succ, Nat.mul_comm] using Nat.lt_log2_self (n := v)
  have hw := Nat.log2_le_self v
  by_cases hit : v+1 = 2*r
  · have reset : remaining v = 0 := by unfold remaining; dsimp [r] at *; omega
    have power' : v+1 = 2^(v.log2+1) := by simpa [r, Nat.pow_succ, Nat.mul_comm] using hit
    have w' : (v+1).log2 = v.log2+1 := by rw [power', Nat.log2_two_pow]
    have b' : remaining (v+1) = 2*r-1 := by unfold remaining; rw [w', ← power', hit]; omega
    rw [reset, b', w', ← power']
    change Exec M tick (frame d v.log2 r 0 0) [] (frame d (v.log2+1) (v+1) (2*r-1) 0)
    rw [hit]
    have after := fits hd (show v.log2+1 ≤ M by omega) (show 2*r ≤ M by omega) (show 2*r-1 ≤ M by omega) (Nat.zero_le _)
    refine .no (takeB ..) (.seq (incW hd (by omega) (by omega) (by omega) (by omega))
      (.seq (double_run hd (by omega) (by omega)) (.yes (fits hd (by omega) (by omega) (by omega) (by omega)) ?_ (.skip after))))
    rw [takeB, show 2*r = (2*r-1)+1 by omega]; rfl
  · have nextlt : v+1 < 2^(v.log2+1) := by rw [Nat.pow_succ]; dsimp [r] at *; omega
    have w' : (v+1).log2 = v.log2 := by
      have upper := (Nat.log2_lt (Nat.succ_ne_zero v)).2 nextlt
      have lower := (Nat.le_log2 (Nat.succ_ne_zero v)).2 (Nat.le_trans hr (Nat.le_succ _))
      change (v+1).log2 < v.log2+1 at upper
      change v.log2 ≤ (v+1).log2 at lower
      omega
    have b' : remaining v = remaining (v+1)+1 := by unfold remaining; rw [w']; dsimp [r] at *; omega
    have fits' : remaining v ≤ M := by unfold remaining; dsimp [r] at *; omega
    rw [w']
    refine .yes (fits hd (by omega) (by omega) fits' (Nat.zero_le _)) ?_
      (.skip (fits hd (by omega) (by omega) (by omega) (Nat.zero_le _)))
    rw [takeB, b']; rfl

private def source (c : Nat) : Probe (Registers (slots c)) :=
  (Probe.dec (accumulator c)).lift.lift.lift.lift

private theorem source_succ (xs : List Unit) (n a c w r b t : Nat) :
    (source c).take (frame (counters xs n (a+1) c) w r b t) =
      some (frame (counters xs n a c) w r b t) := by
  simp [source, frame, probe_push, dec_accumulator]

private theorem source_zero (xs : List Unit) (n c w r b t : Nat) :
    (source c).take (frame (counters xs n 0 c) w r b t) = none := by
  simp [source, frame, probe_push, empty_accumulator]

private def extract (c : Nat) : Block (Registers (slots c)) :=
  .seq (.inc rowsReg) (.branch (source c) (.loop (source c) tick) .skip)

private theorem loop_run (c : Nat) (hn : n ≤ M) (v a : Nat) (pos : 0 < v) (cap : v+a ≤ M) :
    Exec M (.loop (source c) tick)
      (frame (counters xs n a c) v.log2 (2^v.log2) (remaining v) 0) []
      (frame (counters xs n 0 c) (v+a).log2 (2^(v+a).log2) (remaining (v+a)) 0) := by
  induction a generalizing v with
  | zero =>
    simp only [Nat.add_zero] at *
    have lr := Nat.log2_self_le (Nat.ne_of_gt pos)
    have width := Nat.log2_le_self v
    exact .stop (fits (counters_fit c hn (Nat.zero_le _)) (by omega) (by omega)
      (by unfold remaining; omega) (Nat.zero_le _)) (source_zero ..)
  | succ a ih =>
    have lr := Nat.log2_self_le (Nat.ne_of_gt pos)
    have width := Nat.log2_le_self v
    have recurred := ih (v+1) (by omega) (by omega)
    rw [show v+(a+1) = v+1+a by omega]
    exact .again (fits (counters_fit c hn (by omega)) (by omega) (by omega)
      (by unfold remaining; omega) (Nat.zero_le _)) (source_succ ..)
      (tick_run (counters_fit c hn (by omega)) pos (by omega)) recurred

private def waitAfter (a : Nat) := if a = 0 then 0 else remaining a

private theorem extract_run (c : Nat) (hn : n ≤ M) (ha : a ≤ M) (hM : 1 ≤ M) :
    Exec M (extract c) (frame (counters xs n a c) 0 0 0 0) []
      (frame (counters xs n 0 c) a.log2 (2^a.log2) (waitAfter a) 0) := by
  refine .seq (incR (counters_fit c hn ha) (Nat.zero_le _) hM (Nat.zero_le _) (Nat.zero_le _)) ?_
  cases a with
  | zero =>
    rw [show (0 : Nat).log2 = 0 by have := Nat.log2_le_self 0; omega]
    exact .no (source_zero ..) (.skip (fits (counters_fit c hn ha) (Nat.zero_le _) hM (Nat.zero_le _) (Nat.zero_le _)))
  | succ a =>
    have run := loop_run (xs := xs) c hn 1 a (by decide) (by omega)
    have eq : 1+a = a+1 := Nat.add_comm ..
    rw [eq] at run
    have one : (1 : Nat).log2 = 0 := Nat.log2_two_pow (n := 0)
    exact .yes (fits (counters_fit c hn ha) (Nat.zero_le _) hM (Nat.zero_le _) (Nat.zero_le _))
      (source_succ ..) (by simpa [waitAfter, show remaining 1 = 0 by simp [remaining, one], one] using run)

def init (c : Nat) : Block (Registers (slots c)) :=
  .seq ((populate c).seq (power c)).lift.lift.lift.lift (extract c)

def bound (n c : Nat) := max 1 (max n (n^c))

private theorem init_run (xs : List Unit) (c : Nat) :
    Exec (bound xs.length c) (init c) (frame (counters xs 0 0 c) 0 0 0 0) []
      (frame (counters [] xs.length 0 c) (xs.length^c).log2 (2^(xs.length^c).log2)
        (waitAfter (xs.length^c)) 0) := by
  let n := xs.length
  have hn : n ≤ bound n c := by unfold bound; omega
  have ha : n^c ≤ bound n c := by unfold bound; omega
  have prep := populate_run c xs 0 (M := bound n c) (by simpa using hn)
  simp only [Nat.zero_add] at prep
  have pwr := power_run (xs := []) (a := 0) c hn (by simpa using ha)
  simp only [Nat.zero_add] at pwr
  have first := Exec.seq prep pwr
  exact .seq ((((first.push (Nat.zero_le _)).push (Nat.zero_le _)).push (Nat.zero_le _)).push (Nat.zero_le _))
    (extract_run c hn ha (by unfold bound; omega))

theorem bound_bits (n c : Nat) : (bound n c).log2+2 ≤ (c+1)*(n.log2+1)+2 := by
  let k := (c+1)*(n.log2+1)
  have exponent : 0 < c+1 := by omega
  have lt := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := n)) (Nat.ne_of_gt exponent)
  rw [← Nat.pow_mul'] at lt
  have hn : n < 2^k := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ exponent))
  have hk : 0 < k := Nat.mul_pos exponent (Nat.succ_pos _)
  have one : 1 < 2^k := Nat.one_lt_two_pow (by omega)
  have hc : n^c < 2^k := by
    cases n with
    | zero => cases c <;> simp_all
    | succ m => exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ c)) lt
  have top : bound n c < 2^k := by unfold bound; omega
  have small := (Nat.log2_lt (show bound n c ≠ 0 by unfold bound; omega)).2 top
  change (bound n c).log2+2 ≤ k+2
  omega

private theorem boot (xs : List Unit) (c : Nat) : frame (counters xs 0 0 c) 0 0 0 0 = ⟨xs, fun _ => 0⟩ := by
  have zeros : counters xs 0 0 c = ⟨xs, fun _ => 0⟩ := by
    induction c with
    | zero => rfl
    | succ c ih =>
      simp only [counters, ih, Data.push]
      congr 1; funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [zeros]; unfold frame Data.push
  congr 1; funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.cases rfl (fun _ => rfl) m) l) j) i

theorem initialized (xs : List Unit) (c : Nat) :
    ∃ d, Exec (bound xs.length c) (init c) ⟨xs, fun _ => 0⟩ [] d ∧
      d.input = [] ∧ d.regs widthReg = (xs.length^c).log2 ∧
      d.regs rowsReg = 2^(xs.length^c).log2 :=
  ⟨_, boot xs c ▸ init_run xs c, by
    change (counters [] xs.length 0 c).input = []
    induction c <;> simp_all [counters, Data.push], rfl, rfl⟩

/-- For exponent one, the population counter retains the input length
alongside its logarithm. This form allows subsequent code to use both. -/
theorem length_log_run (xs : List Unit) :
    ∃ wait, Exec (bound xs.length 1) (init 1) ⟨xs,fun _ => 0⟩ []
      (frame (counters [] xs.length 0 1) xs.length.log2 (2^xs.length.log2) wait 0) := by
  refine ⟨waitAfter xs.length,?_⟩
  simpa only [boot,Nat.pow_one] using init_run xs 1

/-- A single finite tape machine for fixed c, on blank work tapes and unary
input of length n. The halted tapes contain the width and the number of DNF
rows in ordinary little-endian binary, with a uniform work-head bound. -/
theorem unary_width (c : Nat) (xs : List Unit) :
    let b := init c
    let entry := (b.asm Fin.succ (0 : Fin (b.size+1))).entry
    let boot : Data (Registers (slots c)) := ⟨xs, fun _ => 0⟩
    let k := (xs.length^c).log2
    ∃ stop : Physical (b.size+1) (Registers (slots c)),
      Steps (physicalStep b.program) (Within ((c+1)*(xs.length.log2+1)+2))
        (encode (boot.atPC entry)) [] stop ∧ physicalStep b.program stop = none ∧
      stop.tapes widthReg = Tape.tape [] (Tape.digits k) ∧
      stop.tapes rowsReg = Tape.tape [] (Tape.digits (2^k)) := by
  dsimp only
  obtain ⟨run,halt⟩ := compiled_run (init_run xs c)
  rw [boot] at run
  refine ⟨_, ?_, halt, rfl, rfl⟩
  exact run.mono (fun _ small i => Nat.le_trans (small i) (bound_bits _ _))

#print axioms unary_width
end Width
end SharedDNF.UniformDNF.Controller.CounterMachine
