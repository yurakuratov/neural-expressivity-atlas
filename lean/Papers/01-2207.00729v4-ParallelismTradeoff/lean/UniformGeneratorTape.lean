import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterController
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterExecution
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryWidth

/-! From unary input to the serialized Lemma 1 circuit, with the function
bit routine supplied as an ordinary bounded counter block. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine.Generator
open Serialization

abbrev core (c : Nat) := Width.Registers (slots c)
def base (c : Nat) := core c + 4
def registers (c extra : Nat) := base c + max (need duration) (max (codeNeed program) (4+extra))

theorem room (c extra : Nat) : base c+4 ≤ registers c extra := by unfold registers; omega
private theorem codeRoom (c extra : Nat) : base c+codeNeed program ≤ registers c extra := by unfold registers; omega
private theorem clockRoom (c extra : Nat) : core c+3+need duration ≤ registers c extra := by unfold registers base; omega

private def extend (c extra : Nat) (i : Fin (core c)) : Fin (registers c extra) :=
  ⟨i.val, by have := i.isLt; unfold registers base; omega⟩

def addr (c extra : Nat) : Input → Fin (registers c extra)
  | .width => extend c extra Width.widthReg
  | .rows => extend c extra Width.rowsReg
  | .outputs => ⟨core c, by unfold registers base; omega⟩
  | .one => ⟨core c+1, by unfold registers base; omega⟩
  | .clock => ⟨core c+2, by unfold registers base; omega⟩

def stopReg (c extra : Nat) : Fin (registers c extra) := ⟨core c+3, by unfold registers base; omega⟩

private theorem addr_low (i : Input) : (addr c extra i).val < (stopReg c extra).val := by
  have hw := (Width.widthReg (R := slots c)).isLt
  have hr := (Width.rowsReg (R := slots c)).isLt
  change _ < core c at hw hr
  cases i <;> dsimp only [addr, extend, stopReg] <;> omega

private theorem addr_stop (i : Input) : addr c extra i ≠ stopReg c extra := by
  intro e; have := addr_low (c := c) (extra := extra) i; rw [e] at this; omega

private def literal (i : Fin S) : Nat → Block S
  | 0 => .skip
  | n+1 => .seq (literal i n) (.inc i)

private theorem literal_run (i : Fin S) (n : Nat) (s : Data S) (hs : s.Fits M) (cap : s.regs i+n ≤ M) :
    Exec M (literal i n) s [] (s.write i (s.regs i+n)) := by
  induction n with
  | zero => simp only [Nat.add_zero, write_current]; exact .skip hs
  | succ n ih =>
    have eq : (s.write i (s.regs i+n)).inc i = s.write i (s.regs i+(n+1)) := by simp [Data.inc, Data.write, Nat.add_assoc]
    refine .seq (ih (by omega)) ?_
    rw [← eq]; exact .inc (write_fits hs (by omega)) (eq ▸ write_fits hs cap)

private def setup (c extra m : Nat) : Block (registers c extra) :=
  .seq ((Width.init c).rename (extend c extra)) (.seq (literal (addr c extra .outputs) m)
    (.seq (.inc (addr c extra .one)) (expression duration (addr c extra) (core c+3) (clockRoom c extra))))

/-- Positive slack accommodates a linear-space query subroutine with its
own constant factor. It changes the proof bound only. -/
def factor (slack : Nat) := duration.weight+program.weight+slack+1
def ceiling (c n m slack : Nat) := max (Width.bound n c) (2^(clockBits ((n^c).log2) m * factor slack))

private theorem env_bound {k : Nat} (hw : w ≤ factor slack) :
    2^(clockBits k m*w) ≤ max B (2^(clockBits k m*factor slack)) :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hw)) (Nat.le_max_right ..)

private def Reads (s : Data (registers c extra)) (k m t : Nat) :=
  ∀ v, s.regs (addr c extra v) = Input.value k m t v

def BitContext (c extra k m : Nat) (s : Data (registers c extra)) :=
  s.regs (addr c extra .width) = k ∧ s.regs (addr c extra .outputs) = m

private def blank (xs : List Unit) : Data S := ⟨xs, fun _ => 0⟩

private theorem init_exec (xs : List Unit) (c extra m slack : Nat) :
    let k := (xs.length^c).log2
    let M := ceiling c xs.length m slack
    ∃ s : Data (registers c extra), Reads s k m 0 ∧ s.Free (core c+3) ∧ s.Fits M ∧
      Exec M (setup c extra m) (blank xs) [] (s.write (stopReg c extra) (ticks k m)) := by
  let k := (xs.length^c).log2
  let M := ceiling c xs.length m slack
  obtain ⟨d,prep,_,width,rows⟩ := Width.initialized xs c
  have inj : ∀ i j, extend c extra i = extend c extra j → i = j := fun _ _ e => Fin.ext (congrArg (fun i : Fin (registers c extra) => i.val) e)
  let s0 := (blank xs).overlay (extend c extra) d
  have init := (prep.mono (Nat.le_max_left _ _ : Width.bound xs.length c ≤ M)).rename
    (extend c extra) inj (blank xs) (fun _ => Nat.zero_le _)
  rw [overlay_eq inj _ _ (blank xs) rfl (fun _ => rfl) (fun _ _ => rfl)] at init
  have hx : ∀ i : Fin (registers c extra), core c ≤ i.val → s0.regs i = 0 := by
    intro i hi; exact overlay_off _ _ fun j eq => by
      have := j.isLt; have h := congrArg Fin.val eq; change j.val = i.val at h; omega
  let out := addr c extra .outputs
  let one := addr c extra .one
  have out0 : s0.regs out = 0 := hx _ (Nat.le_refl _)
  have s0f : s0.Fits M := init.finish
  have onVal : one.val = core c+1 := rfl
  have outVal : out.val = core c := rfl
  have ne : one ≠ out := by intro e; have := congrArg Fin.val e; omega
  have limit := inputs_fit (k := k) (m := m) (t := 0) (Nat.zero_le _)
  have smallInputs : ∀ v, Input.value k m 0 v ≤ M := fun v => Nat.le_trans (Nat.le_of_lt (limit v))
    (by
      have le := env_bound (k := k) (m := m) (B := Width.bound xs.length c)
        (show 1 ≤ factor slack by unfold factor; omega)
      simpa [M, ceiling, k] using le)
  have load := literal_run out m s0 s0f (by simpa [out0,Input.value] using smallInputs .outputs)
  rw [out0, Nat.zero_add] at load
  let s1 := s0.write out m
  have one0 : s1.regs one = 0 := by simp [s1, Data.write, put, ne, hx one (by omega)]
  let s := s1.write one 1
  have inc : s1.inc one = s := by simp [Data.inc, s, Data.write, one0]
  have sf : s.Fits M := write_fits load.finish (smallInputs .one)
  have stepOne : Exec M (.inc one) s1 [] s := inc ▸ Exec.inc load.finish (inc ▸ sf)
  have read : Reads (c := c) (extra := extra) s k m 0 := by
    intro v
    have lifted (i : Fin (core c)) : s.regs (extend c extra i) = d.regs i := by
      have hi := i.isLt
      have eo : extend c extra i ≠ out := by intro e; have h := congrArg Fin.val e; change i.val = out.val at h; omega
      have es : extend c extra i ≠ one := by intro e; have h := congrArg Fin.val e; change i.val = one.val at h; omega
      simp [s, s1, Data.write, put, eo, es, s0, overlay_at inj]
    cases v with
    | width => exact (lifted _).trans width
    | rows => exact (lifted _).trans rows
    | outputs => change (s1.write one 1).regs out = m; simp [s1, Data.write, put, Ne.symm ne]
    | one => exact put_get ..
    | clock =>
      let t := addr c extra .clock
      have tv : t.val = core c+2 := rfl
      have tO : t ≠ out := by intro e; have := congrArg Fin.val e; omega
      have tI : t ≠ one := by intro e; have := congrArg Fin.val e; omega
      change s.regs t = 0
      simp [s, s1, Data.write, put, tO, tI, hx t (by omega)]
  have free : s.Free (core c+3) := by
    intro j hj
    have o : j ≠ out := by intro e; subst j; omega
    have l : j ≠ one := by intro e; subst j; omega
    simp [s,s1,Data.write,put,o,l,hx j (by omega)]
  have upper := peak_bound duration limit
  have le := env_bound (k := k) (m := m) (B := Width.bound xs.length c)
    (show duration.weight ≤ factor slack by unfold factor; omega)
  have expr := expression_run duration (addr c extra) (core c+3) (clockRoom c extra) s sf
    (fun v => addr_low v) read free (Nat.le_trans (Nat.le_of_lt upper) le)
  rw [duration_correct] at expr
  exact ⟨s,read,free,sf,.seq init (.seq load (.seq stepOne expr))⟩

private def loopBlock (c extra : Nat) (query : Block (registers c extra)) : Block (registers c extra) :=
  .loop (.dec (stopReg c extra))
    ((code program query (addr c extra) (base c) (codeRoom c extra)).seq (.inc (addr c extra .clock)))

private def state (s : Data (registers c extra)) (t remaining : Nat) :=
  (s.write (addr c extra .clock) t).write (stopReg c extra) remaining

private theorem tick_reads {s : Data (registers c extra)} (read : Reads s k m 0) (t l : Nat) :
    Reads (c := c) (extra := extra) (state s t l) k m t := by
  intro v
  have h := read v
  have before (i : Fin (core c)) : extend c extra i ≠ addr c extra .clock := by
    intro e; have eq := congrArg Fin.val e; change i.val = core c+2 at eq; have := i.isLt; omega
  cases v <;> simp only [state, Data.write, put, addr_stop, ite_false]
  · change (if extend c extra Width.widthReg = addr c extra .clock then t else s.regs _) = k
    rw [ite_eq_right (before _)]; exact h
  · change (if addr c extra .outputs = addr c extra .clock then t else s.regs _) = m
    rw [ite_eq_right (by intro e; have eq := congrArg Fin.val e; change core c = core c+2 at eq; omega)]; exact h
  · change (if extend c extra Width.rowsReg = addr c extra .clock then t else s.regs _) = _
    rw [ite_eq_right (before _)]; exact h
  · simp [Input.value]
  · change (if addr c extra .one = addr c extra .clock then t else s.regs _) = 1
    rw [ite_eq_right (by intro e; have eq := congrArg Fin.val e; change core c+1 = core c+2 at eq; omega)]; exact h

private theorem tick_free {s : Data (registers c extra)} (free : s.Free (core c+3)) (t l : Nat) :
    (state s t l).Free (base c) := by
  intro j hj
  change core c+4 ≤ j.val at hj
  have ns : j ≠ stopReg c extra := by intro e; subst j; change core c+4 ≤ core c+3 at hj; omega
  have nc : j ≠ addr c extra .clock := by intro e; subst j; change core c+4 ≤ core c+2 at hj; omega
  simp [state, Data.write, put, ns, nc, free j (by omega)]

private theorem tick_inc (s : Data (registers c extra)) (t l : Nat) :
    (state s t l).inc (addr c extra .clock) = state s (t+1) l := by
  refine Data.eq_regs ?_ ?_
  · rfl
  intro j
  have ne := addr_stop (c := c) (extra := extra) .clock
  by_cases a : j = addr c extra .clock <;> by_cases b : j = stopReg c extra <;>
    simp_all [state, Data.inc, Data.write, put]

private theorem loop_exec (xs : List Unit) (c extra m slack : Nat) (query : Block (registers c extra))
    (q : Nat → Nat → Bool) (s : Data (registers c extra))
    (answers : AnswersAt query q (base c) (ceiling c xs.length m slack) (room c extra)
      (BitContext c extra (xs.length^c).log2 m))
    (hs : s.Fits (ceiling c xs.length m slack)) (free : s.Free (core c+3)) (read : Reads s (xs.length^c).log2 m 0) :
    let k := (xs.length^c).log2
    let endTime := ticks k m
    Exec (ceiling c xs.length m slack) (loopBlock c extra query) (s.write (stopReg c extra) endTime)
      (generator k m q).trace (state s endTime 0) := by
  let k := (xs.length^c).log2
  let M := ceiling c xs.length m slack
  let endTime := ticks k m
  have le := env_bound (k := k) (m := m) (B := Width.bound xs.length c)
    (show program.weight ≤ factor slack by unfold factor; omega)
  have clock_le : endTime ≤ M := by
    have lim := env_bound (k := k) (m := m) (B := Width.bound xs.length c)
      (show 1 ≤ factor slack by unfold factor; omega)
    simp only [Nat.mul_one] at lim
    exact Nat.le_trans (Nat.le_of_lt (clock_fits k m)) lim
  have fit (t l : Nat) (ht : t ≤ M) (hl : l ≤ M) : (state s t l).Fits M := write_fits (write_fits hs ht) hl
  have drive (l t : Nat) (total : t+l = endTime) :
      Exec M (loopBlock c extra query) (state s t l) ((List.range' t l).filterMap (generator k m q).read)
        (state s endTime 0) := by
    induction l generalizing t with
    | zero =>
      simp only [Nat.add_zero, List.range'_zero, List.filterMap_nil] at *
      subst t
      exact .stop (fit _ _ clock_le (Nat.zero_le _)) (by simp [Probe.take, state, Data.write])
    | succ l ih =>
      have regs := tick_reads read t l
      have allowed : BitContext c extra k m (state s t l) := ⟨regs .width, regs .outputs⟩
      have localCap : codePeak (Input.value k m t) program ≤ M := Nat.le_trans
        (Nat.le_of_lt (codePeak_bound program (inputs_fit (by change t ≤ endTime; omega)))) le
      have tick := code_run program answers _ (codeRoom c extra) (state s t l) allowed (fit _ _ (by omega) (by omega))
        (fun i => Nat.lt_trans (addr_low i) (by change core c+3 < core c+4; omega)) regs (tick_free free t l) localCap
      rw [program_correct] at tick
      have nextTick : Exec M (.inc (addr c extra .clock)) (state s t l) [] (state s (t+1) l) := by
        rw [← tick_inc]; exact .inc (fit _ _ (by omega) (by omega)) (tick_inc .. ▸ fit _ _ (by omega) (by omega))
      have body := Exec.seq tick nextTick
      simp only [List.append_nil] at body
      have rest := ih (t+1) (by omega)
      rw [List.range'_succ]
      have printed (tok : Option Token) (tail : List Nat) (f : Nat → Option Token) (e : f t = tok) :
          (t::tail).filterMap f = tok.toList ++ tail.filterMap f := by cases tok <;> simp [e]
      rw [printed _ _ _ rfl]
      exact .again (fit t (l+1) (by omega) (by omega)) (by simp [Probe.take, state, Data.write]) body rest
  have run := drive endTime 0 (Nat.zero_add _)
  have z : s.regs (addr c extra .clock) = 0 := read .clock
  have start : state s 0 endTime = s.write (stopReg c extra) endTime := by unfold state; rw [← z, write_current]
  simpa only [Schedule.trace, List.range_eq_range', start] using run

/-- One finite transition table for fixed exponent, output arity and bit
subroutine. No parameter depending on unary input length is compiled in. -/
def writer (c extra m : Nat) (query : Block (registers c extra)) :=
  (setup c extra m).seq (loopBlock c extra query)

theorem writer_trace (xs : List Unit) (c extra m slack : Nat) (query : Block (registers c extra))
    (q : Nat → Nat → Bool)
    (answers : AnswersAt query q (base c) (ceiling c xs.length m slack) (room c extra)
      (BitContext c extra (xs.length^c).log2 m)) :
    let k := (xs.length^c).log2
    ∃ stop, Exec (ceiling c xs.length m slack) (writer c extra m query) (blank xs) (generator k m q).trace stop := by
  obtain ⟨s, read, free, fit, prep⟩ := init_exec xs c extra m slack
  exact ⟨_, .seq prep (loop_exec xs c extra m slack query q s answers fit free read)⟩

theorem space_bound (c slack : Nat) :
    ∃ A : Nat, ∀ n m, (ceiling c n m slack).log2+2 ≤ A*(n.log2+(m+1).log2+1) := by
  let D := (c+2)*8*factor slack
  refine ⟨D+(c+1)+2, fun n m => ?_⟩
  let v := n.log2+(m+1).log2+1
  let k := (n^c).log2
  have baseBound := Width.bound_bits n c
  have wk : k ≤ (Width.bound n c).log2 := by
    by_cases z : n^c = 0
    · have := Nat.log2_le_self (n^c); dsimp [k]; omega
    · apply (Nat.le_log2 (show Width.bound n c ≠ 0 by unfold Width.bound; omega)).2
      exact Nat.le_trans (Nat.log2_self_le z) (by unfold Width.bound; omega)
  have mono := Nat.mul_le_mul_left (c+1) (show n.log2+1 ≤ v by dsimp [v]; omega)
  have kcap : k ≤ (c+1)*v := by omega
  have nonzero : 1 ≤ v := by dsimp [v]; omega
  have plus : k+(m+1).log2+1 ≤ (c+2)*v := by rw [Nat.add_mul]; dsimp [v] at *; rw [Nat.add_mul] at kcap; omega
  have clk : clockBits k m ≤ (c+2)*8*v := by
    unfold clockBits; have := Nat.le_mul_of_pos_left v (show 0 < c+2 by omega)
    rw [Nat.mul_right_comm (c+2) 8 v]; omega
  have expo : clockBits k m*factor slack ≤ D*v := by
    simpa [D, Nat.mul_right_comm _ v (factor slack)] using Nat.mul_le_mul_right (factor slack) clk
  change (max (Width.bound n c) (2^(clockBits k m*factor slack))).log2+2 ≤ (D+(c+1)+2)*v
  rw [Nat.add_mul, Nat.add_mul D (c+1)]
  cases Nat.le_total (Width.bound n c) (2^(clockBits k m*factor slack)) with
  | inl h => rw [Nat.max_eq_right h, Nat.log2_two_pow]; omega
  | inr h => rw [Nat.max_eq_left h]; omega

private def entry (b : Block R) : Fin (b.size+1) := (b.table Fin.succ 0).entry

/-- Observable specification of the tape transducer on one input. -/
def Generates (b : Block R) (xs : List Unit) (cells : Nat) (f : Word k → Word m) : Prop :=
  ∃ (C : Circuit k m) (stop : Physical (b.size+1) R),
    Steps (physicalStep b.tableProgram) (Within cells) (encode ((blank (S := R) xs).atPC (entry b)))
      (serialize C) stop ∧ physicalStep b.tableProgram stop = none ∧
    (∀ x, C.eval x = f x) ∧ C.size = k+2^k+m ∧ C.DepthAtMost 3

/-- Run the materialized transition table on unary input. A finite fuel
limit makes this directly executable for individual examples. -/
def execute (b : Block R) (xs : List Unit) (fuel : Nat) : Option (List Token) :=
  let tab := b.table Fin.succ (0 : Fin (b.size+1))
  let rows := (Instruction.halt :: tab.rows).toArray
  let lookup : Program (b.size+1) R := fun i => rows[i.val]?.getD .halt
  ((Image.boot tab.entry xs).run lookup fuel []).map Prod.fst

theorem Generates.executable {b : Block R} {f : Word k → Word m} (spec : Generates b xs cells f) :
    ∃ (C : Circuit k m) (fuel : Nat), execute b xs fuel = some (serialize C) ∧
      (∀ x, C.eval x = f x) ∧ C.size = k+2^k+m ∧ C.DepthAtMost 3 := by
  obtain ⟨C,stop,path,halt,correct,size,depth⟩ := spec
  obtain ⟨fuel,last,executed,_⟩ := Image.run_complete path halt (Image.boot (entry b) xs)
    (Image.boot_correct _ _) []
  refine ⟨C,fuel,?_,correct,size,depth⟩
  change Option.map Prod.fst ((Image.boot (entry b) xs).run b.tableProgram fuel []) = _
  rw [executed]; rfl

/-- A corrected fixed-exponent version of Lemma 2 with a machine-level
hypothesis for the output-bit subroutine. One writer works for all unary
input lengths. Its halting run emits the DAG on which all claims are proved. -/
theorem fixed_exponent_generator (c m extra slack : Nat) (query : Block (registers c extra))
    (F : (k : Nat) → Word k → Word m) (q : Nat → Nat → Nat → Bool)
    (bitRun : ∀ n, AnswersAt query (q ((n^c).log2)) (base c) (ceiling c n m slack) (room c extra)
      (BitContext c extra (n^c).log2 m))
    (bitSpec : ∀ k, Answers (q k) (F k)) :
    ∃ A : Nat, ∀ xs : List Unit, Generates (writer c extra m query) xs
      (A*(xs.length.log2+(m+1).log2+1)) (F ((xs.length^c).log2)) := by
  obtain ⟨A,bound⟩ := space_bound c slack
  refine ⟨A, fun xs => ?_⟩
  let k := (xs.length^c).log2
  obtain ⟨st,run⟩ := writer_trace xs c extra m slack query (q k) (bitRun xs.length)
  obtain ⟨C,trace,eval,size,depth⟩ := fixed_width_generator (F k) (bitSpec k)
  rw [trace] at run
  obtain ⟨physical,halt⟩ := compiled_run run
  unfold Generates entry
  rw [tableProgram_eq, (table_correct _ Fin.succ 0).1]
  exact ⟨C,_,physical.mono (fun _ h i => Nat.le_trans (h i) (bound _ _)),halt,eval,size,depth⟩

/-- An executable output-bit subroutine for the family that copies the low
m input bits (zero-extending when m exceeds the input width). -/
def lowBits (m k : Nat) (x : Word k) : Word m :=
  fun j => if h : j.val < k then x ⟨j.val,h⟩ else false

def digitQuery (c extra : Nat) : Block (registers c extra) :=
  Arithmetic.digit.rename (port (base c) (room c extra))

theorem digitQuery_run (c extra k m M : Nat) :
    AnswersAt (digitQuery c extra) Nat.testBit (base c) M (room c extra) (BitContext c extra k m) :=
  fun _ _ _ _ hs free hx hy => call_run _ hs free hx hy (Arithmetic.digit_run (fun i => i.elim0) hx hy)

theorem lowBits_spec (k m : Nat) : Answers Nat.testBit (lowBits m k) := by
  intro r j
  unfold lowBits
  split
  · rfl
  · rename_i outside
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r.isLt
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt outside)))

/-- An unconditional family instance, including inputs shorter than the
number of output bits and the zero-width cases. -/
theorem lowBits_generator (c m : Nat) :
    ∃ A : Nat, ∀ xs : List Unit, Generates (writer c 0 m (digitQuery c 0)) xs
      (A*(xs.length.log2+(m+1).log2+1)) (lowBits m ((xs.length^c).log2)) :=
  fixed_exponent_generator c m 0 0 (digitQuery c 0) (lowBits m) (fun _ => Nat.testBit)
    (fun n => digitQuery_run c 0 ((n^c).log2) m (ceiling c n m 0)) (fun k => lowBits_spec k m)

#print axioms Generates.executable
#print axioms lowBits_generator
#print axioms fixed_exponent_generator
#print axioms digitQuery_run
#print axioms lowBits_spec
#print axioms writer_trace
end SharedDNF.UniformDNF.Controller.CounterMachine.Generator
