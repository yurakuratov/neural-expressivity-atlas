import Core.ThresholdCircuit

/-! Prefix-form threshold circuits and their unary token format (§§3, 7).
A circuit starts with all input ports. Gate sources refer to earlier nodes.
The assignment is appended as n binary tokens at the end of the CVP input. -/
namespace Threshold.Prefix

open SharedDNF (Word)

inductive Token where
  | input | dir (d : Direction) | one | zero | arg
  deriving DecidableEq, Repr

inductive Circuit (n : Nat) : Nat → Type where
  | inputs : Circuit n n
  | snoc (prev : Circuit n g) (gate : Gate g) (bound : gate.cutoff ≤ gate.inputs.length) :
      Circuit n (g+1)

def pointer (i : Nat) : List Token := .arg :: List.replicate i .one

def encodeGate (a : Gate g) : List Token :=
  .dir a.direction :: List.replicate a.cutoff .one ++
    List.replicate (a.inputs.length - a.cutoff) .zero ++ a.inputs.flatMap fun i => pointer i.val

def gates : Circuit n g → List Token
  | .inputs => []
  | .snoc c a _ => gates c ++ encodeGate a

def encode (c : Circuit n g) := List.replicate n Token.input ++ gates c

def assignment (x : Word n) : List Token := List.ofFn fun i => if x i then .one else .zero

def cvp (c : Circuit n g) (x : Word n) := encode c ++ assignment x

def appendValue (x : Fin g → α) (last : α) : Fin (g+1) → α := Fin.lastCases last x

def eval : Circuit n g → Word n → Word g
  | .inputs, x => x
  | .snoc c a _, x => let v := eval c x; appendValue v (a.eval v)

private def runOf (token : Token) : List Token → Nat × List Token
  | [] => (0, [])
  | h :: t =>
    if h = token then let (n, rest) := runOf token t; (n+1, rest) else (0, h :: t)

private def Stops (token : Token) : List Token → Prop
  | [] => True
  | t :: _ => t ≠ token

private theorem runOf_prefix (h : Stops tok rest) :
    runOf tok (List.replicate n tok ++ rest) = (n, rest) := by
  induction n with
  | zero => cases rest <;> simp_all [runOf, Stops]
  | succ n ih => simp [List.replicate_succ, runOf, ih]

private def readPointers (g : Nat) : Nat → List Token → Option (List (Fin g) × List Token)
  | 0, rest => some ([], rest)
  | count+1, .arg :: rest => do
    let (index, tail) := runOf .one rest
    if h : index < g then
      let (others, suffix) ← readPointers g count tail
      return (⟨index, h⟩ :: others, suffix)
    else none
  | _+1, _ => none

/-- A gate header or end of circuit delimits the final unary field. -/
private def Boundary : List Token → Prop
  | [] | .dir _ :: _ => True
  | _ => False

private theorem stops_ptrs (hb : Boundary suffix) (xs : List (Fin g))
    (h : token = .one ∨ token = .zero) : Stops token (xs.flatMap (fun i => pointer i.val) ++ suffix) := by
  cases xs with
  | nil => cases suffix with
    | nil => trivial
    | cons a t => rcases h with rfl | rfl <;> cases a <;> simp_all [Boundary, Stops]
  | cons i xs => rcases h with rfl | rfl <;> simp [pointer, Stops]

private theorem readPointers_correct (hb : Boundary suffix) (xs : List (Fin g)) :
    readPointers g xs.length (xs.flatMap (fun i => pointer i.val) ++ suffix) = some (xs, suffix) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, pointer, List.cons_append, List.append_assoc]
    have run := runOf_prefix (n := x.val) (stops_ptrs hb xs (Or.inl rfl))
    simp only [pointer] at run ih
    rw [readPointers, run]
    simp [x.isLt, ih]

def decodeGate (g : Nat) : List Token → Option (Gate g × List Token)
  | .dir d :: tail => do
    let (cutoff, rest) := runOf .one tail
    let (padding, args) := runOf .zero rest
    let (wires, suffix) ← readPointers g (cutoff + padding) args
    return (⟨d, cutoff, wires⟩, suffix)
  | _ => none

private theorem decodeGate_correct (hb : Boundary suffix) (a : Gate g) (h : a.cutoff ≤ a.inputs.length) :
    decodeGate g (encodeGate a ++ suffix) = some (a, suffix) := by
  let args := a.inputs.flatMap fun i => pointer i.val
  have hz : Stops .zero (args ++ suffix) := stops_ptrs hb _ (Or.inr rfl)
  have ho : Stops .one (List.replicate (a.inputs.length - a.cutoff) .zero ++ (args ++ suffix)) := by
    cases a.inputs.length - a.cutoff with
    | zero => exact stops_ptrs hb _ (Or.inl rfl)
    | succ _ => simp [List.replicate_succ, Stops]
  simp only [encodeGate, List.cons_append, List.append_assoc, decodeGate]
  rw [runOf_prefix ho, runOf_prefix hz]
  have eq : a.cutoff + (a.inputs.length - a.cutoff) = a.inputs.length := by omega
  simp [eq, args, readPointers_correct hb]

/-- Evaluate gates in serialization order. Fuel limits the parser even on
malformed strings. Running out of fuel with tokens still unread rejects. -/
def interpret : Nat → (g : Nat) → Word g → List Token → Option (List Bool)
  | _, g, values, [] => some (List.ofFn (n := g) values)
  | 0, _, _, _ :: _ => none
  | fuel+1, g, values, h :: tail => do
    let (a, rest) ← decodeGate g (h :: tail)
    interpret fuel (g+1) (appendValue values (a.eval values)) rest

private theorem interpret_gate (hb : Boundary rest) (a : Gate g) (h : a.cutoff ≤ a.inputs.length) :
    interpret (fuel+1) g v (encodeGate a ++ rest) =
      interpret fuel (g+1) (appendValue v (a.eval v)) rest := by
  have dec := decodeGate_correct hb a h
  cases a with | mk dir cutoff inputs =>
    simp only [encodeGate, List.cons_append] at dec ⊢
    rw [interpret, dec]
    rfl

theorem inputs_le_nodes (c : Circuit n g) : n ≤ g := by induction c <;> omega

private theorem interpret_prefix (c : Circuit n g) (x : Word n) (hb : Boundary tail) (hf : g-n ≤ fuel) :
    interpret fuel n x (gates c ++ tail) = interpret (fuel-(g-n)) g (eval c x) tail := by
  induction c generalizing fuel tail with
  | inputs => simp [gates, eval]
  | @snoc g c a h ih =>
    have nge := inputs_le_nodes c
    rw [gates, List.append_assoc, ih (by trivial : Boundary (encodeGate a ++ tail)) (by omega)]
    generalize eq : fuel - (g-n) = rem
    cases rem with
    | zero => omega
    | succ r =>
      rw [interpret_gate hb a h]
      have eq' : fuel - (g + 1 - n) = r := by omega
      rw [eq']; rfl

private def bit? : Token → Option Bool
  | .one => some true
  | .zero => some false
  | _ => none

private def readBody (n : Nat) (tail : List Token) : Option Bool := do
  let split := tail.length - n
  let values ← (tail.drop split).mapM bit?
  if h : values.length = n then
    let nodes ← interpret (tail.take split).length n (fun i => values[i.val]'(h ▸ i.isLt)) (tail.take split)
    nodes.getLast?
  else none

/-- Parse the input count, split off the assignment, and return the last
node's value. The input carries no auxiliary circuit, wire list or size. -/
def readCVP (tokens : List Token) : Option Bool :=
  let (n, tail) := runOf .input tokens
  readBody n tail

private theorem assignment_stops (x : Word n) : Stops .input (assignment x) := by
  cases n with
  | zero => simp [assignment, Stops]
  | succ n =>
    rw [assignment, List.ofFn_succ]
    cases h : x 0 <;> simp [Stops]

private theorem gates_stop_input (c : Circuit n g) (h : Stops .input tail) :
    Stops .input (gates c ++ tail) := by
  induction c generalizing tail with
  | inputs => exact h
  | snoc c a _ ih => rw [gates, List.append_assoc]; apply ih; simp [encodeGate, Stops]

private theorem assignment_bits (x : Word n) : (assignment x).mapM bit? = some (List.ofFn x) := by
  induction n with
  | zero => simp [assignment]
  | succ n ih =>
    rw [assignment, List.ofFn_succ, List.ofFn_succ (f := x)]
    have tail := ih (fun i => x i.succ)
    cases h : x 0 <;> simp_all [List.mapM_cons, bit?, assignment]

theorem gate_count_le_tokens (c : Circuit n g) : g - n ≤ (gates c).length := by
  induction c with
  | inputs => simp
  | snoc c a _ ih =>
    have pos : 0 < (encodeGate a).length := by simp [encodeGate]
    simp only [gates, List.length_append]
    omega

theorem readCVP_correct (c : Circuit n g) (x : Word n) :
    readCVP (cvp c x) = (List.ofFn (eval c x)).getLast? := by
  have start := runOf_prefix (n := n) (gates_stop_input c (assignment_stops x))
  simp only [readCVP, cvp, encode, List.append_assoc, start]
  have len : (assignment x).length = n := List.length_ofFn
  simp only [readBody, List.length_append, len, Nat.add_sub_cancel, List.drop_left,
    List.take_left, assignment_bits]
  have interp := interpret_prefix c x (tail := []) (by trivial) (gate_count_le_tokens c)
  simp only [List.append_nil] at interp
  simp [interp, interpret]

theorem readCVP_last (c : Circuit n (g+1)) (x : Word n) :
    readCVP (cvp c x) = some (eval c x (Fin.last g)) := by
  rw [readCVP_correct, List.getLast?_eq_getElem?]
  simp only [List.length_ofFn, Nat.add_one_sub_one, List.getElem?_ofFn, Nat.lt_succ_self, dite_eq_left]
  rfl

#print axioms readCVP_correct

end Threshold.Prefix
