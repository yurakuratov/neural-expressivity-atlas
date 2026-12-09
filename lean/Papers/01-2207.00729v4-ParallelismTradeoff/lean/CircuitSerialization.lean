import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SharedDNF

/-! Boolean gate serialization from §3, used by the construction in Lemma 2.
Addresses start at zero. All inputs precede the gates, and the final `m`
gates give the outputs in order. -/

namespace SharedDNF.Serialization

inductive Token where
  | input | neg | conj | disj | arg | one
  deriving DecidableEq, Repr

def pointer (address : Nat) : List Token :=
  .arg :: List.replicate address .one

inductive Gate where
  | input
  | neg (source : Nat)
  | conj (sources : List Nat)
  | disj (sources : List Nat)
  deriving Repr, DecidableEq

def Gate.tokens : Gate → List Token
  | .input => [.input]
  | .neg i => .neg :: pointer i
  | .conj args => .conj :: args.flatMap pointer
  | .disj args => .disj :: args.flatMap pointer

def Gate.sources : Gate → List Nat
  | .input => []
  | .neg i => [i]
  | .conj args | .disj args => args

variable {k m : Nat} (C : Circuit k m)

def address : C.Node → Nat
  | .input i => i.val
  | .neg i => k + i.val
  | .term t => k + C.negations + t.val
  | .output j => k + C.negations + C.terms + j.val

def gate : C.Node → Gate
  | .input _ => .input
  | .neg i => .neg (address C (.input (C.negInput i)))
  | .term t => .conj ((C.termInputs t).map fun l => address C (C.literalNode l))
  | .output j => .disj ((C.outputInputs j).map fun t => address C (.term t))

def nodes : List C.Node :=
  List.ofFn .input ++ List.ofFn .neg ++ List.ofFn .term ++ List.ofFn .output

def serialize : List Token := (nodes C).flatMap fun v => (gate C v).tokens

/-- The address in a pointer indexes the corresponding node in the emitted order. -/
theorem get_node (v : C.Node) : (nodes C)[address C v]? = some v := by
  cases v <;> simp [nodes, address, List.getElem?_append, Nat.add_assoc,
    Nat.add_sub_cancel_left, Nat.not_lt_of_ge (Nat.le_add_right ..)]

theorem wire_backward {u v : C.Node} (h : C.Wire u v) : address C u < address C v := by
  cases h with
  | neg i => simp [address]; have := (C.negInput i).isLt; omega
  | @term t l _ => cases l <;> simp [Circuit.literalNode, address] <;> omega
  | output => simp [address]; omega

/-- The serialized fan-ins have exactly the addresses of the circuit's actual wires. -/
theorem source_iff_wire (v : C.Node) (a : Nat) :
    a ∈ (gate C v).sources ↔ ∃ u, C.Wire u v ∧ address C u = a := by
  constructor
  · intro h
    cases v with
    | input => simp [gate, Gate.sources] at h
    | neg i =>
      obtain rfl : a = address C (.input (C.negInput i)) := by simpa [gate, Gate.sources] using h
      exact ⟨_, .neg i, rfl⟩
    | term t =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact ⟨_, .term hl, rfl⟩
    | output j =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      exact ⟨_, .output ht, rfl⟩
  · rintro ⟨u, h, rfl⟩
    cases h with
    | neg => simp [gate, Gate.sources]
    | term h => exact List.mem_map_of_mem h
    | output h => exact List.mem_map_of_mem h

theorem valid_pointer (v : C.Node) (a : Nat) (h : a ∈ (gate C v).sources) :
    a < address C v ∧ ∃ u, (nodes C)[a]? = some u ∧ C.Wire u v := by
  obtain ⟨u, hu, rfl⟩ := (source_iff_wire C v a).mp h
  exact ⟨wire_backward C hu, u, get_node C u, hu⟩

/-- One unary length input cannot select arbitrarily many input ports. Already
at n = 2, c log₂ n ranges over every positive integer as c varies. -/
theorem no_generator_for_all_widths (G : Nat → List Token) :
    ¬ ∀ c : Nat, 0 < c → c ≤ (G 2).count .input := by
  intro covers
  have := covers ((G 2).count .input + 1) (Nat.zero_lt_succ _)
  omega

#print axioms valid_pointer
#print axioms no_generator_for_all_widths

end SharedDNF.Serialization
