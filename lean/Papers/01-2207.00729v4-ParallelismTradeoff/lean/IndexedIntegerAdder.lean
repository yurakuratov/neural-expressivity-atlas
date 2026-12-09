import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformColumns
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedSelection

/-! Indexed incoming wires for every bank of the iterated integer adder.
Only the projections from neighboring totals need a predicate scan. -/
namespace IntegerAdder
open Threshold Threshold.Layout
open SharedDNF.Embedding (address block offset)

private def countIndex (n d k M : Nat) (hw : n*(2^k-1) ≤ A) (two : 2 ≤ A) :
    Indexed (counts n d k M) A := by
  let flags (dir : Direction) := fun u : Fin (d*M) =>
    (⟨dir, (offset u).val, columnWires n k (block u)⟩ : Gate (n*(d*k)))
  let indexed (dir : Direction) : Indexed (.bank (flags dir)) A := {
    read := fun _ wire u => ⟨dir, (offset u).val, n*(2^k-1), wire ∘ columnSource (block u)⟩
    correct := fun _ wire j => by simp [row, flags, columnWires_indexed, ofFn_row]
    bounded := fun _ _ _ => hw }
  exact (Indexed.fork (indexed .atLeast) (indexed .atMost)).seq (.bank _ (fun _ => two))

/-- An argument position in a projection is found by counting accepted pair
numbers. The scan registers stay below M² even for an empty projection. -/
def projectIndex (col : Fin r → Fin d) (pred : Fin r → Nat → Nat → Bool) (M : Nat) (h : M*M ≤ A) :
    Indexed (project col pred M) A where
  read _ wire j := Row.selected (M*M) (fun t => pred j (t/M) (t%M))
    (fun t => if ht : t < M*M then wire (address (col j) ⟨t,ht⟩) else 0)
  correct _ wire j := selected_ofGate _ _ _ _ (fun t => by simp [t.isLt])
  bounded _ _ _ := Nat.le_trans (scan_registers _ _ _).1 h

def carryIndex (d : Nat) (hd : d ≤ A) : Indexed (IteratedAddition.carryCircuit d) A := by
  let terms : Indexed (.bank (fun u : Fin (d*d) => IteratedAddition.carryTerm (offset u) (block u))) A := {
    read := fun _ wire u =>
      let i := offset u
      let t := block u
      if i.val < t.val then
        ⟨.atLeast, t.val-i.val, t.val-i.val, wire ∘ IteratedAddition.carrySource i t⟩
      else ⟨.atLeast, 1, 0, Fin.elim0⟩
    correct := fun _ wire u => by
      simp only [row, IteratedAddition.carryTerm]
      split
      · simp only [Gate.andGate, List.length_ofFn, ofFn_row]
      · refine Row.eq_of_fields ?_ ?_ ?_ ?_
        all_goals first | rfl | skip
        intro e; exact e.elim0
    bounded := fun _ _ u => by
      dsimp only
      split
      · change (block u).val-(offset u).val ≤ A
        have := (block u).isLt; omega
      · exact Nat.zero_le _ }
  let outs : Indexed (.bank fun t : Fin d => Gate.orGate (List.ofFn (address t : Fin d → Fin (d*d)))) A := {
    read := fun _ wire t => ⟨.atLeast,1,d,wire ∘ address t⟩
    correct := fun _ wire j => by simp only [row, Gate.orGate, ofFn_row]
    bounded := fun _ _ _ => hd }
  exact terms.seq outs

def adderArity (n d k : Nat) :=
  let M := n*2^k+1
  max 2 (max d (max (M*M) (n*(2^k-1))))

def circuitIndex (n d k : Nat) : Indexed (circuit n d k) (adderArity n d k) := by
  let A := adderArity n d k
  let M := n*2^k+1
  have cols : n*(2^k-1) ≤ A := by dsimp [A,adderArity]; omega
  have two : 2 ≤ A := by dsimp [A,adderArity]; omega
  have hd : d ≤ A := by dsimp [A,adderArity]; omega
  have hm : M*M ≤ A := by dsimp [A,adderArity,M]; omega
  let flags (bias : Nat) : Indexed (flagBank d M (2^k) bias) A := projectIndex _ _ M hm
  let vals (inc : Nat) : Indexed (digitBank d k M inc) A := by unfold digitBank; exact projectIndex (d := d) (r := d*k) block _ M hm
  let carry := (Indexed.fork (flags 0) (flags 1)).seq ((carryIndex d hd).seq
    (Indexed.fork (.wires id) (.bank (fun i : Fin d => Gate.notGate i) (fun _ => by change 1 ≤ A; omega))))
  let sel : Indexed (selectDigits d k) A := (Indexed.fork (.bank _ (fun _ => two)) (.bank _ (fun _ => two))).seq
    (.bank _ (fun _ => two))
  exact (countIndex n d k M cols two).seq ((Indexed.bank _ (fun _ => two)).seq
    ((carry.fork ((vals 0).fork (vals 1))).seq sel))

/-- Include zero padding and output cropping at the integer adder's actual radix. -/
def sumIndex (n width outBits : Nat) :
    Indexed (sumNet n width outBits) (adderArity n outBits (n.log2+1)) := by
  unfold sumNet
  exact (Indexed.fork (.wires _) (.bank _ (fun _ => Nat.zero_le _))).seq
    ((Indexed.wires _).seq ((circuitIndex ..).seq (.wires _)))

theorem sumIndex_tokens (n width outBits : Nat) :
    (sumIndex n width outBits).tokens.trace = Prefix.encode (compile (sumNet n width outBits)) :=
  Indexed.tokens_correct _

#print axioms sumIndex_tokens
end IntegerAdder
