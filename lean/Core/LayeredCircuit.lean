import Core.Word

namespace SharedDNF

/-- An AND input can read a primary input or the output of a NOT gate. -/
inductive Literal (inputs negations : Nat) where
  | positive (i : Fin inputs)
  | negative (i : Fin negations)
  deriving DecidableEq

/-- A layered circuit with numbered gates. Fan-in lists contain references:
two output gates may read the same AND gate. -/
structure Circuit (k m : Nat) where
  negations : Nat
  terms : Nat
  negInput : Fin negations → Fin k
  termInputs : Fin terms → List (Literal k negations)
  outputInputs : Fin m → List (Fin terms)

namespace Circuit

variable {k m : Nat} (C : Circuit k m)

def size := C.negations + C.terms + m

def evalLiteral (x : Word k) : Literal k C.negations → Bool
  | .positive i => x i
  | .negative i => !(x (C.negInput i))

def evalTerm (x : Word k) (t : Fin C.terms) : Bool :=
  (C.termInputs t).all (C.evalLiteral x)

def eval (x : Word k) (j : Fin m) : Bool :=
  (C.outputInputs j).any (C.evalTerm x)

def rewireLiteral (wire : Fin k → Fin r) : Literal k g → Literal r g
  | .positive i => .positive (wire i)
  | .negative i => .negative i

/-- Connect each primary input to a source wire. Several inputs may read the same wire. -/
def rewireInputs (wire : Fin k → Fin r) : Circuit r m where
  negations := C.negations
  terms := C.terms
  negInput i := wire (C.negInput i)
  termInputs t := (C.termInputs t).map (rewireLiteral wire)
  outputInputs := C.outputInputs

theorem rewireInputs_size (wire : Fin k → Fin r) : (C.rewireInputs wire).size = C.size := rfl

theorem rewireInputs_eval (wire : Fin k → Fin r) (x : Word r) :
    (C.rewireInputs wire).eval x = C.eval (x ∘ wire) := by
  have lit (l : Literal k C.negations) :
      (C.rewireInputs wire).evalLiteral x (rewireLiteral wire l) =
        C.evalLiteral (x ∘ wire) l := by cases l <;> rfl
  have term (t : Fin C.terms) :
      (C.rewireInputs wire).evalTerm x t = C.evalTerm (x ∘ wire) t := by
    simp only [evalTerm, rewireInputs, List.all_map]
    exact congrArg (List.all _) (funext lit)
  funext j
  exact congrArg ((C.outputInputs j).any) (funext term)

inductive Node where
  | input (i : Fin k)
  | neg (i : Fin C.negations)
  | term (t : Fin C.terms)
  | output (j : Fin m)

def literalNode : Literal k C.negations → C.Node
  | .positive i => .input i
  | .negative i => .neg i

/-- The edges read exactly the fan-ins used by the evaluator. -/
inductive Wire : C.Node → C.Node → Prop where
  | neg (i) : Wire (.input (C.negInput i)) (.neg i)
  | term {t l} : l ∈ C.termInputs t → Wire (C.literalNode l) (.term t)
  | output {j t} : t ∈ C.outputInputs j → Wire (.term t) (.output j)

inductive Path (start : C.Node) : C.Node → Nat → Prop where
  | refl : Path start start 0
  | step : Path start u n → C.Wire u v → Path start v (n + 1)

private def level : C.Node → Nat
  | .input _ => 0
  | .neg _ => 1
  | .term _ => 2
  | .output _ => 3

private theorem wire_increases {u v : C.Node} (edge : C.Wire u v) :
    C.level u < C.level v := by
  cases edge with
  | neg => exact Nat.zero_lt_succ _
  | @term t l _ => cases l <;> simp [literalNode, level]
  | output => exact Nat.lt_succ_self _

private theorem path_bound {u v : C.Node} {n} (p : C.Path u v n) :
    C.level u + n ≤ C.level v := by
  induction p with
  | refl => simp
  | step _ edge ih =>
    have := C.wire_increases edge
    omega

def DepthAtMost (d : Nat) : Prop :=
  ∀ (i : Fin k) (j : Fin m) (n : Nat), C.Path (.input i) (.output j) n → n ≤ d

theorem depthAtMost_three : C.DepthAtMost 3 := by
  intro i j n path
  simpa [level] using C.path_bound path

end Circuit

end SharedDNF
