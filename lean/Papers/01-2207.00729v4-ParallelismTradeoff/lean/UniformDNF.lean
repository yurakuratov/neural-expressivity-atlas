import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CircuitSerialization
import Core.BinaryWord

/-! Fixed-width streaming version of the truth table in §6. One clock tick
writes at most one grammar token. Silent ticks pad the loops to fixed lengths
so division and remainder suffice to locate a gate and its current argument.
The predicate for an output bit is a subroutine parameter. -/

namespace SharedDNF.UniformDNF

open Serialization

/-- A bounded clock and its write-only output port. The observable trace
below collects the emitted tokens for the specification. -/
structure Schedule (ticks : Nat) (α : Type := Token) where
  read : Nat → Option α

namespace Schedule

def trace (s : Schedule n α) := (List.range n).filterMap s.read

def atom (token : α) : Schedule 1 α := ⟨fun _ => some token⟩
def silent (n : Nat) : Schedule n α := ⟨fun _ => none⟩

def append (a : Schedule n α) (b : Schedule m α) : Schedule (n + m) α :=
  ⟨fun t => if t < n then a.read t else b.read (t - n)⟩

def loop (n : Nat) (body : Nat → Schedule w α) : Schedule (n * w) α :=
  ⟨fun t => (body (t / w)).read (t % w)⟩

theorem filter_congr {l : List α} {f g : α → Option β}
    (agree : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, agree a (by simp)]
    rw [ih (fun x hx => agree x (by simp [hx]))]

@[simp] theorem trace_atom (token : α) : (atom token).trace = [token] := rfl

@[simp] theorem trace_silent : (silent n (α := α)).trace = [] := by simp [trace, silent]

@[simp] theorem trace_append (a : Schedule n α) (b : Schedule m α) :
    (a.append b).trace = a.trace ++ b.trace := by
  simp only [trace, List.range_add, List.filterMap_append, List.filterMap_map]
  congr 1
  · exact filter_congr fun i hi => ite_eq_left (List.mem_range.mp hi)
  · apply filter_congr
    intro i _
    simp [append, Nat.not_lt_of_ge (Nat.le_add_right ..), Nat.add_sub_cancel_left]

@[simp] theorem trace_loop (n : Nat) (body : Nat → Schedule w α) :
    (loop n body).trace = (List.range n).flatMap fun i => (body i).trace := by
  induction n with
  | zero => simp [loop, trace]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← ih]
    simp only [trace, loop]
    rw [Nat.succ_mul, List.range_add, List.filterMap_append, List.filterMap_map]
    congr 1
    apply filter_congr
    intro i hi
    have lt := List.mem_range.mp hi
    have pos : w > 0 := by omega
    simp [Nat.mul_comm n w, Nat.mul_add_div pos, Nat.div_eq_of_lt lt,
      Nat.mod_eq_of_lt lt]

end Schedule

/-- All pointer slots have the same duration. A pointer to address zero emits
the ampersand on its first tick and stays silent during all padding ticks. -/
def pointerSlot (capacity address : Nat) : Schedule (1 + capacity) :=
  (Schedule.atom .arg).append ⟨fun t => if t < address then some .one else none⟩

theorem trace_pointerSlot (h : a ≤ cap) : (pointerSlot cap a).trace = pointer a := by
  obtain ⟨pad, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pointerSlot, Schedule.trace_append, Schedule.trace_atom]
  simp only [Schedule.trace, List.range_add, List.filterMap_append, List.filterMap_map]
  have left : (List.range a).filterMap (fun t => if t < a then some Token.one else none) =
      List.replicate a Token.one := by
    rw [Schedule.filter_congr (g := fun _ => some Token.one) (fun t ht => ite_eq_left (List.mem_range.mp ht))]
    simp [List.map_const']
  have right : (List.range pad).filterMap (fun i => if a + i < a then some Token.one else none) = [] := by
    simp [Nat.not_lt_of_ge (Nat.le_add_right ..)]
  simp [pointer, Function.comp_def, left, right]

def row (k : Nat) (r : Fin (2^k)) := BinaryWord.bits k r.val

def circuit (f : Word k → Word m) := compileRows (row k) f

theorem circuit_correct (f : Word k → Word m) (x : Word k) : (circuit f).eval x = f x :=
  compileRows_correct _ (fun y => ⟨⟨BinaryWord.value y, BinaryWord.value_lt y⟩, BinaryWord.bits_value y⟩) f x

/-- The query returns bit j of f evaluated on the k bits of the binary row number r. -/
def Answers (query : Nat → Nat → Bool) (f : Word k → Word m) :=
  ∀ (r : Fin (2^k)) (j : Fin m), query r.val j.val = f (row k r) j

def capacity (k : Nat) := k + k + 2^k

def ticks (k m : Nat) :=
  let p := 1 + capacity k
  k * 1 + k * (1 + p) + 2^k * (1 + k * p) + m * (1 + 2^k * p)

def generator (k m : Nat) (query : Nat → Nat → Bool) : Schedule (ticks k m) :=
  let cap := capacity k
  let inputs := Schedule.loop k fun _ => Schedule.atom .input
  let negs := Schedule.loop k fun i => (Schedule.atom .neg).append (pointerSlot cap i)
  let terms := Schedule.loop (2^k) fun r => (Schedule.atom .conj).append
    (Schedule.loop k fun i => pointerSlot cap (if r.testBit i then i else k + i))
  let outputs := Schedule.loop m fun j => (Schedule.atom .disj).append
    (Schedule.loop (2^k) fun r =>
      if query r j then pointerSlot cap (k + k + r) else Schedule.silent _)
  ((inputs.append negs).append terms).append outputs

private theorem ofFn_eq_map (g : Fin n → α) : List.ofFn g = (List.finRange n).map g := by
  apply List.ext_getElem <;> simp

private theorem flatRange (g : Nat → List α) :
    (List.range n).flatMap g = (List.finRange n).flatMap fun i => g i.val := by
  have h : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [h, List.flatMap_map]

private theorem flat_congr {xs : List α} {f g : α → List β} (eq : ∀ a, f a = g a) :
    xs.flatMap f = xs.flatMap g := congrArg (fun h => xs.flatMap h) (funext eq)

private theorem flat_select (xs : List α) (p : α → Bool) (f : α → List β) :
    (xs.flatMap fun a => if p a then f a else []) = (xs.filter p).flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h, ih]

/-- The write port produces exactly the serialization with the row number
as the offset of each AND gate. This includes empty input and output words. -/
theorem generator_trace (f : Word k → Word m) (hq : Answers query f) :
    (generator k m query).trace = serialize (circuit f) := by
  simp only [generator, Schedule.trace_append, Schedule.trace_loop, Schedule.trace_atom,
    serialize, nodes, List.flatMap_append, ofFn_eq_map, List.flatMap_map, flatRange]
  congr 1
  · congr 1
    · congr 1
      apply flat_congr
      intro i
      rw [trace_pointerSlot (by unfold capacity; have := Nat.zero_le (2^k); omega)]
      rfl
    · apply flat_congr
      intro r
      apply congrArg (List.cons Token.conj)
      simp only [circuit, compileRows, ofFn_eq_map, List.flatMap_map, List.map_map]
      apply flat_congr
      intro i
      rw [trace_pointerSlot (by unfold capacity; have := Nat.zero_le (2^k); split <;> omega)]
      cases e : r.val.testBit i.val <;>
        simp [literalFor, row, BinaryWord.bits, e, Circuit.literalNode, address]
  · apply flat_congr
    intro j
    apply congrArg (List.cons Token.disj)
    simp only [circuit, compileRows, List.flatMap_map]
    rw [← flat_select]
    apply flat_congr
    intro r
    cases e : f (row k r) j <;> simp [hq r j, e, Schedule.trace_silent,
      trace_pointerSlot (show k + k + r.val ≤ capacity k by unfold capacity; omega), address]

theorem fixed_width_generator (f : Word k → Word m) (hq : Answers query f) :
    ∃ C : Circuit k m, (generator k m query).trace = serialize C ∧
      (∀ x, C.eval x = f x) ∧ C.size = k + 2^k + m ∧ C.DepthAtMost 3 :=
  ⟨circuit f, generator_trace f hq, circuit_correct f, rfl, Circuit.depthAtMost_three _⟩

/-- Width sufficient for the current tick and the halting position. -/
def clockBits (k m : Nat) := 3 * (k + (m + 1).log2 + 1) + 5

theorem clock_fits (k m : Nat) : ticks k m < 2 ^ clockBits k m := by
  let e := k + (m + 1).log2 + 1
  let b := 2 ^ e
  have hb : 0 < b := Nat.two_pow_pos _
  have hr : 2^k ≤ b := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega : k ≤ e)
  have hk : k ≤ b := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hr
  have hm : m ≤ b := by
    have h := Nat.lt_log2_self (n := m + 1)
    have h' : 2 ^ ((m + 1).log2 + 1) ≤ b :=
      Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega : (m + 1).log2 + 1 ≤ e)
    omega
  have hp : 1 + capacity k ≤ 4 * b := by unfold capacity; omega
  have hb₂ : b ≤ b*b := by simpa using Nat.mul_le_mul_left b (show 1 ≤ b by omega)
  have hb₃ := Nat.mul_le_mul_right b hb₂
  have hneg := Nat.mul_le_mul hk (Nat.add_le_add_left hp 1)
  have hterm := Nat.mul_le_mul hr (Nat.add_le_add_left (Nat.mul_le_mul hk hp) 1)
  have hout := Nat.mul_le_mul hm (Nat.add_le_add_left (Nat.mul_le_mul hr hp) 1)
  have bound : ticks k m < 32 * (b*b*b) := by
    unfold ticks
    simp only [Nat.mul_one, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm b 4] at *
    omega
  change ticks k m < 2 ^ (3 * e + 5)
  rw [Nat.pow_add, Nat.mul_comm 3 e, Nat.pow_mul, show (2:Nat)^5 = 32 by decide]
  simpa [Nat.pow_succ, b, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using bound

/-- All successive states of the write port, including its halt state, can
be stored and recovered from a word of the stated width. -/
theorem clock_roundtrip (t : Nat) (ht : t ≤ ticks k m) :
    BinaryWord.value (BinaryWord.bits (clockBits k m) t) = t := by
  rw [BinaryWord.value_bits, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht (clock_fits k m))]

#print axioms clock_roundtrip
#print axioms fixed_width_generator

end SharedDNF.UniformDNF
