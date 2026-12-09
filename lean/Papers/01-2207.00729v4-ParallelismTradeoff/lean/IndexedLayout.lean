import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdStream
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ParallelCircuit

/-! Compose local gate-address algorithms along the same DAG used in the
semantic proof. Input ports may name arbitrary earlier gates. -/
namespace Threshold.Layout

structure Indexed (C : Net n m) (A : Nat) where
  read : Nat → (Fin n → Nat) → Fin C.size → Row
  correct : ∀ base wire j, read base wire j = row C base wire j
  bounded : ∀ base wire j, (read base wire j).arity ≤ A

namespace Indexed

def enlarge (x : Indexed C A) (h : A ≤ B) : Indexed C B :=
  ⟨x.read, x.correct, fun base wire j => Nat.le_trans (x.bounded base wire j) h⟩

def wires (f : Fin m → Fin n) : Indexed (.wires f) A :=
  ⟨fun _ _ j => j.elim0, fun _ _ j => j.elim0, fun _ _ j => j.elim0⟩

/-- Banks with a fixed small number of literal arguments can use their
gate definitions directly. Unbounded banks supply indexed algorithms. -/
def bank (g : Fin m → Gate n) (h : ∀ j, (g j).inputs.length ≤ A) : Indexed (.bank g) A :=
  ⟨fun _ wire j => Row.ofGate (g j) wire, fun _ _ _ => rfl, fun _ _ j => h j⟩

def seq {a : Net n m} {b : Net m p} (x : Indexed a A) (y : Indexed b A) :
    Indexed (.seq a b) A where
  read base wire := Fin.addCases (x.read base wire) (y.read (base+a.size) (output a base wire))
  correct base wire := Fin.addCases
    (fun i => by simpa [row] using x.correct base wire i)
    (fun i => by simpa [row] using y.correct (base+a.size) (output a base wire) i)
  bounded base wire := Fin.addCases
    (fun i => by simpa using x.bounded base wire i)
    (fun i => by simpa using y.bounded (base+a.size) (output a base wire) i)

def fork {a : Net n m} {b : Net n p} (x : Indexed a A) (y : Indexed b A) :
    Indexed (.fork a b) A where
  read base wire := Fin.addCases (x.read base wire) (y.read (base+a.size) wire)
  correct base wire := Fin.addCases
    (fun i => by simpa [row] using x.correct base wire i)
    (fun i => by simpa [row] using y.correct (base+a.size) wire i)
  bounded base wire := Fin.addCases
    (fun i => by simpa using x.bounded base wire i)
    (fun i => by simpa using y.bounded (base+a.size) wire i)

def tokens {C : Net n m} (x : Indexed C A) :=
  stream n C.size (max 1 A) (n+1+C.size) (x.read (n+1) Fin.val)

theorem tokens_correct {C : Net n m} (x : Indexed C A) :
    x.tokens.trace = Prefix.encode (compile C) := by
  unfold tokens
  rw [show x.read (n+1) Fin.val = netRow C from funext (x.correct _ _)]
  apply stream_correct _ _ (by omega)
  intro j
  rw [netRow, ← x.correct]
  exact Nat.le_trans (x.bounded ..) (Nat.le_max_right ..)

def bitTokens {C : Net n m} (x : Indexed C A) (i : Fin m) :=
  outputStream n C.size (max 1 A) (n+1+C.size) (port C i).val (x.read (n+1) Fin.val)

theorem bitTokens_correct {C : Net n m} (x : Indexed C A) (i : Fin m) :
    (x.bitTokens i).trace = Prefix.encode (Prefix.focus (compile C) (port C i)).2 := by
  unfold bitTokens
  rw [show x.read (n+1) Fin.val = netRow C from funext (x.correct _ _)]
  apply outputStream_correct _ _ _ (by omega)
  intro j
  rw [netRow, ← x.correct]
  exact Nat.le_trans (x.bounded ..) (Nat.le_max_right ..)

end Indexed

theorem ofFn_row (dir : Direction) (cut : Nat) (src : Fin l → Fin i) (wire : Fin i → Nat) :
    Row.ofGate (⟨dir, cut, List.ofFn src⟩ : Gate i) wire =
      ⟨dir, cut, l, wire ∘ src⟩ := by
  refine Row.eq_of_fields rfl rfl List.length_ofFn ?_
  intro a b eq
  simp only [Row.ofGate, List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
  exact congrArg wire (congrArg src (Fin.ext eq))

open SharedDNF.Embedding (address)

theorem parallel_bank_row (g : Fin l → Gate k) (c : Fin n) (b : Fin l)
    (base : Nat) (wire : Fin (n*k) → Nat) :
    row ((Net.bank g).parallel n) base wire (address c b)=Row.ofGate (g b) (wire ∘ address c) := by
  simp only [Net.parallel,row,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
  refine Row.eq_of_fields rfl rfl (by simp [Row.ofGate,Net.inBlock]) ?_
  intro i j eq
  simp only [Row.ofGate,Net.inBlock,List.get_eq_getElem,List.getElem_map,Function.comp_apply,eq]

theorem parallel_fork_left (a : Net k m) (b : Net k l) (base : Nat) (wire : Fin (r*k) → Nat) (c : Fin r) (j : Fin m) :
    output ((a.fork b).parallel r) base wire (address c (Fin.castAdd l j)) = output (a.parallel r) base wire (address c j) := by
  simp only [Net.parallel,output,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,Function.comp_apply,Fin.addCases_left]

theorem parallel_fork_right (a : Net k m) (b : Net k l) (base : Nat) (wire : Fin (r*k) → Nat) (c : Fin r) (j : Fin l) :
    output ((a.fork b).parallel r) base wire (address c (Fin.natAdd m j)) =
      output (b.parallel r) (base+(a.parallel r).size) wire (address c j) := by
  simp only [Net.parallel,output,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,Function.comp_apply,Fin.addCases_right]

end Threshold.Layout
