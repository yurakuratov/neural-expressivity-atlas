import Core.LayeredCircuit

/-! Finite multi-output threshold circuits, with free fan-out and rewiring (§3).
Serial composition connects output ports to input ports. Parallel branches share
their inputs. The structural depth is an upper bound on input-to-output path length. -/
namespace Threshold

open SharedDNF (Word)

inductive Direction where | atLeast | atMost
  deriving DecidableEq, Repr

structure Gate (n : Nat) where
  direction : Direction
  cutoff : Nat
  inputs : List (Fin n)

namespace Gate

def eval (g : Gate n) (x : Word n) : Bool :=
  let count := g.inputs.countP x
  match g.direction with
  | .atLeast => decide (g.cutoff ≤ count)
  | .atMost => decide (count ≤ g.cutoff)

def andGate (wires : List (Fin n)) : Gate n := ⟨.atLeast, wires.length, wires⟩
def orGate (wires : List (Fin n)) : Gate n := ⟨.atLeast, 1, wires⟩
def notGate (i : Fin n) : Gate n := ⟨.atMost, 0, [i]⟩

@[simp] theorem eval_andGate (wires : List (Fin n)) (x : Word n) :
    (andGate wires).eval x = wires.all x := by
  apply Bool.eq_iff_iff.mpr
  simp only [andGate, eval, decide_eq_true_eq, List.all_eq_true]
  rw [← List.countP_eq_length]
  exact ⟨fun h => Nat.le_antisymm List.countP_le_length h, fun h => Nat.le_of_eq h.symm⟩

@[simp] theorem eval_orGate (wires : List (Fin n)) (x : Word n) :
    (orGate wires).eval x = wires.any x := by
  apply Bool.eq_iff_iff.mpr
  simp only [orGate, eval, decide_eq_true_eq, List.any_eq_true]
  exact List.countP_pos_iff

@[simp] theorem eval_notGate (i : Fin n) (x : Word n) : (notGate i).eval x = !(x i) := by
  cases h : x i <;> simp [notGate, eval, h]

end Gate

inductive Net : Nat → Nat → Type where
  | wires (source : Fin m → Fin n) : Net n m
  | bank (gates : Fin m → Gate n) : Net n m
  | seq (first : Net n k) (second : Net k m) : Net n m
  | fork (left : Net n k) (right : Net n m) : Net n (k + m)

namespace Net

def eval : Net n m → Word n → Word m
  | .wires f, x => x ∘ f
  | .bank gates, x => fun i => (gates i).eval x
  | .seq first second, x => second.eval (first.eval x)
  | .fork left right, x => fun i => Fin.addCases (left.eval x) (right.eval x) i

def size : Net n m → Nat
  | .wires _ => 0
  | .bank _ => m
  | .seq a b | .fork a b => a.size + b.size

def depth : Net n m → Nat
  | .wires _ => 0
  | .bank _ => 1
  | .seq a b => a.depth + b.depth
  | .fork a b => max a.depth b.depth

def literalPort : SharedDNF.Literal k g → Fin (k + g)
  | .positive i => Fin.castAdd g i
  | .negative i => Fin.natAdd k i

/-- Embed the existing NOT/AND/OR DAG into unweighted threshold gates. -/
def ofDNF (C : SharedDNF.Circuit k m) : Net k m :=
  .seq (.fork (.wires id) (.bank fun i => Gate.notGate (C.negInput i)))
    (.seq (.bank fun t => Gate.andGate ((C.termInputs t).map literalPort))
      (.bank fun j => Gate.orGate (C.outputInputs j)))

theorem ofDNF_correct (C : SharedDNF.Circuit k m) (x : Word k) :
    (ofDNF C).eval x = C.eval x := by
  let literals : Word (k + C.negations) := fun i =>
    Fin.addCases x (fun j => !(x (C.negInput j))) i
  have hLiteral (l : SharedDNF.Literal k C.negations) :
      literals (literalPort l) = C.evalLiteral x l := by
    cases l <;> simp only [literals, literalPort, Fin.addCases_left, Fin.addCases_right,
      SharedDNF.Circuit.evalLiteral]
  funext j
  simp only [ofDNF, eval, Gate.eval_andGate, Gate.eval_orGate, Gate.eval_notGate, List.all_map]
  apply congrArg ((C.outputInputs j).any)
  funext t
  exact congrArg ((C.termInputs t).all) (funext hLiteral)

theorem ofDNF_size (C : SharedDNF.Circuit k m) : (ofDNF C).size = C.size := by
  simp [size, ofDNF, SharedDNF.Circuit.size, Nat.add_assoc]

theorem ofDNF_depth (C : SharedDNF.Circuit k m) : (ofDNF C).depth = 3 := rfl

end Net
end Threshold
