import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.BinaryCounterTape
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DNFRegisterMachine

/-! A fixed finite program of unit counter instructions simulates on one
binary work tape per counter. The unary input is read once, left to right,
and tokens go to a write-only output. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine
open Serialization
open Tape (WorkTape Phase)

inductive Instruction (Q R : Nat) where
  | inc (r : Fin R) (next : Fin Q)
  | dec (r : Fin R) (nonzero zero : Fin Q)
  | read (one blank : Fin Q)
  | emit (token : Token) (next : Fin Q)
  | halt

abbrev Program (Q R : Nat) := Fin Q → Instruction Q R

def put (f : Fin R → α) (r : Fin R) (v : α) := fun i => if i = r then v else f i

@[simp] theorem put_get (f : Fin R → α) (r : Fin R) (v : α) : put f r v r = v := by simp [put]

@[simp] theorem put_self (f : Fin R → α) (r : Fin R) : put f r (f r) = f := by
  funext i; by_cases h : i = r <;> simp [put, h]

@[simp] theorem put_twice (f : Fin R → α) (r : Fin R) (v w : α) :
    put (put f r v) r w = put f r w := by
  funext i; by_cases h : i = r <;> simp [put, h]

structure State (Q R : Nat) where
  pc : Fin Q
  input : List Unit
  regs : Fin R → Nat

def step (p : Program Q R) (s : State Q R) : Option (Option Token × State Q R) :=
  match p s.pc with
  | .inc r q => some (none, {s with pc := q, regs := put s.regs r (s.regs r + 1)})
  | .dec r a b => match s.regs r with
    | 0 => some (none, {s with pc := b})
    | n+1 => some (none, {s with pc := a, regs := put s.regs r n})
  | .read a b => match s.input with
    | [] => some (none, {s with pc := b})
    | _ :: tail => some (none, {s with pc := a, input := tail})
  | .emit t q => some (some t, {s with pc := q})
  | .halt => none

inductive Control (Q R : Nat) where
  | fetch (q : Fin Q)
  | work (r : Fin R) (phase : Phase) (ret : Fin Q)

structure Physical (Q R : Nat) where
  control : Control Q R
  input : List Unit
  tapes : Fin R → WorkTape

/-- Only the low cell is needed to test a canonical counter for zero.
Inside an instruction, only one work head moves per transition. -/
def physicalStep (p : Program Q R) (s : Physical Q R) : Option (Option Token × Physical Q R) :=
  match s.control with
  | .fetch pc =>
    match p pc with
    | .inc r q => some (none, {s with control := .work r .carry q})
    | .dec r a b =>
      if ((s.tapes r).right 0).isNone then some (none, {s with control := .fetch b})
      else some (none, {s with control := .work r .borrow a})
    | .read a b => match s.input with
      | [] => some (none, {s with control := .fetch b})
      | _ :: tail => some (none, {s with control := .fetch a, input := tail})
    | .emit t q => some (some t, {s with control := .fetch q})
    | .halt => none
  | .work _ .done q => some (none, {s with control := .fetch q})
  | .work r ph q => do
    let (ph', t) ← Tape.physicalStep ph (s.tapes r)
    return (none, {s with control := .work r ph' q, tapes := put s.tapes r t})

/-- The trace is a mathematical observation. Neither machine stores it. -/
inductive Steps (δ : S → Option (Option Token × S)) (ok : S → Prop) : S → List Token → S → Prop where
  | refl (h : ok s) : Steps δ ok s [] s
  | next (h : ok s) (tr : δ s = some (tok,u)) (tail : Steps δ ok u out v) :
      Steps δ ok s (tok.toList ++ out) v

theorem Steps.mono (run : Steps δ P s out e) (sub : ∀ x, P x → T x) : Steps δ T s out e := by
  induction run with
  | refl h => exact .refl (sub _ h)
  | next h tr _ ih => exact .next (sub _ h) tr ih

def Bounded (M : Nat) (s : State Q R) := ∀ i, s.regs i ≤ M

/-- Bounding the head at every step bounds the entire visited tape prefix.
The read-only input and write-only output are excluded. -/
def Within (B : Nat) (s : Physical Q R) := ∀ i, (s.tapes i).left.length + 1 ≤ B

def encode (s : State Q R) : Physical Q R :=
  ⟨.fetch s.pc, s.input, fun i => Tape.tape [] (Tape.digits (s.regs i))⟩

private theorem encode_ok {M : Nat} (s : State Q R) : Within (M.log2+2) (encode s) := by
  intro i; simp [encode, Tape.tape] <;> omega

private theorem steps_start (run : Steps δ ok s out v) : ok s := by cases run <;> assumption

private def active (s : State Q R) (r : Fin R) (q : Fin Q) (t : Tape.Config) : Physical Q R :=
  ⟨.work r t.phase q, s.input, put (encode s).tapes r (Tape.tape t.left t.right)⟩

private theorem active_ok {M : Nat} (hc : Tape.cells t ≤ b) (hb : b ≤ M.log2+2) :
    Within (M.log2+2) (active s r q t) := by
  intro i
  by_cases e : i = r
  · subst i
    simp [active, Tape.tape, Tape.cells] at *
    omega
  · simp [active, put, e, encode, Tape.tape] <;> omega

private theorem work_run {M : Nat} (run : Tape.Run b t u) (hb : b ≤ M.log2+2)
    (tail : Steps (physicalStep p) (Within (M.log2+2)) (active s r q u) out v) :
    Steps (physicalStep p) (Within (M.log2+2)) (active s r q t) out v := by
  induction run with
  | refl => exact tail
  | @next t u _ hc h _ ih =>
    have localStep := Tape.physical_step h
    have notDone : t.phase ≠ .done := by rintro e; cases t; subst_vars; contradiction
    have tr : physicalStep p (active s r q t) = some (none, active s r q u) := by
      cases e : t.phase <;> simp_all [physicalStep, active]
    exact Steps.next (tok := none) (active_ok hc hb) tr (ih tail)

private theorem start_eq (s : State Q R) (r : Fin R) (q : Fin Q) (ph : Phase) :
    active s r q ⟨ph,[],Tape.digits (s.regs r)⟩ =
      {(encode s) with control := .work r ph q} := by
  unfold active encode
  rw [put_self]

private theorem done_eq (s : State Q R) (r : Fin R) (q : Fin Q) (n : Nat) :
    active s r q ⟨.done, [], Tape.digits n⟩ =
      {(encode {s with pc := q, regs := put s.regs r n}) with control := .work r .done q} := by
  unfold active encode
  congr 1; funext i; by_cases e : i = r <;> simp [put, e]

theorem simulate (p : Program Q R) (run : Steps (step p) (Bounded M) s out v) :
    Steps (physicalStep p) (Within (M.log2+2)) (encode s) out (encode v) := by
  induction run with
  | refl => exact .refl (encode_ok _)
  | @next s tok u out v hs tr tail ih =>
    have hu := steps_start tail
    cases ins : p s.pc with
    | halt => simp [step, ins] at tr
    | emit t q =>
      simp [step, ins] at tr; obtain ⟨rfl,rfl⟩ := tr
      exact .next (encode_ok _) (by simp [physicalStep, encode, ins]) ih
    | read a b =>
      cases e : s.input <;> simp [step, ins, e] at tr <;> obtain ⟨rfl,rfl⟩ := tr <;>
        exact .next (encode_ok _) (by simp [physicalStep, encode, ins, e]) ih
    | inc r q =>
      simp [step, ins] at tr; obtain ⟨rfl,rfl⟩ := tr
      have hmax : s.regs r+1 ≤ M := by simpa using hu r
      have budget := (Nat.log2_lt (Nat.succ_ne_zero _)).2 (Nat.lt_of_le_of_lt hmax Nat.lt_log2_self)
      have resume : Steps (physicalStep p) (Within (M.log2+2))
          (active s r q ⟨.done, [], Tape.digits (s.regs r+1)⟩) out (encode v) := by
        rw [done_eq]; exact Steps.next (tok := none) (by intro i; simp [encode, Tape.tape]) rfl ih
      change (s.regs r+1).log2 < M.log2+1 at budget
      have inside := work_run (Tape.increment_run (s.regs r)) (by omega) resume
      rw [start_eq] at inside
      exact Steps.next (tok := none) (encode_ok _) (by simp [physicalStep, encode, ins, Tape.start]) inside
    | dec r a b =>
      cases e : s.regs r with
      | zero =>
        simp [step, ins, e] at tr; obtain ⟨rfl,rfl⟩ := tr
        exact Steps.next (tok := none) (encode_ok _) (by simp [physicalStep, encode, ins, e, Tape.digits, Tape.tape]) ih
      | succ n =>
        simp [step, ins, e] at tr; obtain ⟨rfl,rfl⟩ := tr
        have budget := (Nat.log2_lt (Nat.succ_ne_zero n)).2 (Nat.lt_of_le_of_lt (e ▸ hs r) Nat.lt_log2_self)
        have resume : Steps (physicalStep p) (Within (M.log2+2))
            (active s r a ⟨.done, [], Tape.digits n⟩) out (encode v) := by
          rw [done_eq]; exact Steps.next (tok := none) (by intro i; simp [encode, Tape.tape]) rfl ih
        change (n+1).log2 < M.log2+1 at budget
        have inside := work_run (Tape.decrement_run n) (by omega) resume
        rw [← e, start_eq] at inside
        have bit : ((Tape.digits (s.regs r))[0]?).isNone = false := by
          rw [e]; cases h : Tape.digits (n+1) with
          | nil => have := Tape.digits_value (n+1); simp [h, Tape.value] at this
          | cons => simp
        exact Steps.next (tok := none) (encode_ok _) (by simp [physicalStep, encode, ins, Tape.tape, bit, Tape.start]) inside

theorem halt_iff (p : Program Q R) (s : State Q R) :
    physicalStep p (encode s) = none ↔ step p s = none := by
  cases e : p s.pc <;> simp [physicalStep, encode, step, e]
  all_goals repeat' split
  all_goals simp

/-- Count the unary input on one binary tape. At end of input, control
transfers to the halt state with the low bit under the work head. -/
def unary : Program 3 1 := Fin.cases (.read 1 2) (Fin.cases (.inc 0 0) (fun _ => .halt))

private def unaryState (pc : Fin 3) (n : Nat) (input : List Unit) : State 3 1 :=
  ⟨pc,input,fun _ => n⟩

private theorem unary_steps (xs : List Unit) (n : Nat) (h : n+xs.length ≤ M) :
    Steps (step unary) (Bounded M) (unaryState 0 n xs) [] (unaryState 2 (n+xs.length) []) := by
  induction xs generalizing n with
  | nil => exact Steps.next (tok := none) (fun _ => h) rfl (.refl (fun _ => h))
  | cons b xs ih =>
    have h' : (n+1) + xs.length ≤ M := by simp only [List.length_cons] at h; omega
    have eq : put (fun _ : Fin 1 => n) 0 (n+1) = fun _ => n+1 := by
      funext i; have hi : i = 0 := Fin.ext (by omega); simp [hi]
    have tr : step unary (unaryState 1 n xs) = some (none, unaryState 0 (n+1) xs) := by
      change some (none, State.mk 0 xs (put (fun _ => n) 0 (n+1))) = _; rw [eq]; rfl
    have rest := ih (n+1) h'
    have endeq : n+(b::xs).length = n+1+xs.length := by simp; omega
    rw [endeq]
    exact Steps.next (tok := none) (fun _ => by change n ≤ M; omega) rfl
      (Steps.next (tok := none) (fun _ => by change n ≤ M; omega) tr rest)

theorem unary_input (xs : List Unit) :
    let s := encode (unaryState 0 0 xs)
    let t := encode (unaryState 2 xs.length [])
    Steps (physicalStep unary) (Within (xs.length.log2+2)) s [] t ∧
      physicalStep unary t = none ∧ Tape.value (Tape.digits xs.length) = xs.length := by
  refine ⟨?_, rfl, Tape.digits_value _⟩
  simpa using simulate unary (unary_steps xs 0 (M := xs.length) (by simp))

#print axioms simulate
#print axioms halt_iff
#print axioms unary_input
end SharedDNF.UniformDNF.Controller.CounterMachine
