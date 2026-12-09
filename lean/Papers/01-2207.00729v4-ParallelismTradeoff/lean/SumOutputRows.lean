import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumBankRows

namespace Threshold.Layout.SumBank
open SharedDNF.Embedding (address block offset)
open FloatAccumulator (width)

/-- An OR of the two polarity-selected candidates when the precision is
positive. The zero-precision circuit instead uses an empty OR. -/
def outputRow (s span addr : Nat) : Row :=
  if s=0 then ⟨.atLeast,1,0,Fin.elim0⟩ else
    ⟨.atLeast,1,2,fun j => if j.val=0 then addr-(span+span) else addr-span⟩

private def merge (p : Nat) : Net (p+p) p :=
  .bank fun j => Gate.orGate [Fin.castAdd p j,Fin.natAdd p j]

private theorem candidates (pos neg : Fin p → Gate k) (base : Nat) (wire : Fin (r*k) → Nat)
    (u : Fin (r*p)) :
    let a := (Net.bank pos).fork (.bank neg)
    let b := a.parallel r
    row ((merge p).parallel r) (base+b.size) (output b base wire) u =
      outputRow 1 (r*p) (base+b.size+u.val) := by
  dsimp only
  apply Row.eq_of_fields
  · rfl
  · rfl
  · simp [merge,Net.parallel,Net.inBlock,row,Row.ofGate,Gate.orGate,outputRow]
  intro i j eq
  have bound : i.val<2 := i.isLt
  have recover : (address (block u) (offset u)).val=u.val := Nat.div_add_mod ..
  rcases (show i.val=0 ∨ i.val=1 by omega) with h|h <;>
    simp only [row,merge,Net.parallel,output,Net.size,Row.ofGate,Gate.orGate,Net.inBlock,
      Function.comp_apply,List.map_cons,List.map_nil,List.get_eq_getElem,h,
      List.getElem_cons_zero,List.getElem_cons_succ,SharedDNF.Embedding.block_address,
      SharedDNF.Embedding.offset_address,Fin.addCases_left,Fin.addCases_right,recover,outputRow,
      Nat.add_zero] <;> simp [←eq,h] <;> omega

private theorem choose_row (r p base : Nat) (wire : Fin (r*((1+p)+p)) → Nat) (u : Fin (r*p)) :
    let C := (FloatSumCircuit.choose p).parallel r
    ∃ g : Fin C.size, g.val=C.size-r*p+u.val ∧
      row C base wire g=outputRow 1 (r*p) (base+g.val) := by
  unfold FloatSumCircuit.choose
  let inv := Gate.notGate (Fin.castAdd p (Fin.castAdd p (0 : Fin 1)))
  -- Name the three finite banks so their dependent gate indices stay aligned.
  let front := ((Net.wires (id : Fin ((1+p)+p) → _)).fork (.bank (fun _ : Fin 1 => inv))).parallel r
  let I := (1+p)+p
  let sign := Fin.castAdd p (Fin.castAdd p (0 : Fin 1))
  let pos := fun j : Fin p => Gate.andGate [Fin.natAdd I 0,Fin.castAdd 1 (Fin.castAdd p (Fin.natAdd 1 j))]
  let neg := fun j : Fin p => Gate.andGate [Fin.castAdd 1 sign,Fin.castAdd 1 (Fin.natAdd (1+p) j)]
  let both := ((Net.bank pos).fork (.bank neg)).parallel r
  let idx := Fin.natAdd front.size (Fin.natAdd both.size u)
  refine ⟨idx,?_,?_⟩
  · change front.size+(both.size+u.val)=(front.size+(both.size+r*p))-r*p+u.val
    omega
  · have atTail := candidates pos neg (base+front.size) (output front base wire) u
    change row (front.seq (both.seq ((merge p).parallel r))) base wire idx=_
    calc
      _ = row (both.seq ((merge p).parallel r)) (base+front.size) (output front base wire) (Fin.natAdd both.size u) := Fin.addCases_right ..
      _ = row ((merge p).parallel r) (base+front.size+both.size) (output both (base+front.size) (output front base wire)) u := Fin.addCases_right ..
      _ = _ := by rw [atTail]; dsimp only [idx,Fin.val_natAdd]; simp only [Nat.add_assoc,both]

private theorem prefix_choose (a : Net k ((1+width s)+width s)) (hs : s≠0) (base : Nat)
    (wire : Fin (n*k) → Nat) (u : Fin (n*width s)) :
    let C := (a.seq (FloatSumCircuit.choose (width s))).parallel n
    ∃ g : Fin C.size, g.val=C.size-n*width s+u.val ∧
      row C base wire g=outputRow s (n*width s) (base+g.val) := by
  let pre := a.parallel n
  let tailNet := (FloatSumCircuit.choose (width s)).parallel n
  obtain ⟨g,pos,gate⟩ := choose_row n (width s) (base+pre.size) (output pre base wire) u
  refine ⟨Fin.natAdd pre.size g,?_,?_⟩
  · have enough : n*width s ≤ tailNet.size := by
      simp [tailNet,FloatSumCircuit.choose,Net.parallel,Net.size]; omega
    change pre.size+g.val=pre.size+tailNet.size-n*width s+u.val
    change g.val=tailNet.size-n*width s+u.val at pos
    omega
  · change row (pre.seq tailNet) base wire (Fin.natAdd pre.size g)=_
    have atRow : row (pre.seq tailNet) base wire (Fin.natAdd pre.size g)=row tailNet (base+pre.size) (output pre base wire) g := Fin.addCases_right ..
    rw [atRow,gate]; simp [outputRow,hs,Nat.add_assoc]


theorem output_gate (n s base : Nat) (wire : Fin (n*(n*width s)) → Nat) (u : Fin (n*width s)) :
    let C := Bank n s
    ∃ g : Fin C.size, g.val=C.size-n*width s+u.val ∧
      row C base wire g=outputRow s (n*width s) (base+g.val) := by
  unfold Bank FloatSumCircuit.circuit
  split
  · rename_i z
    refine ⟨u,by simp [Net.parallel,Net.size],?_⟩
    apply Row.eq_of_fields (by simp [z,row,Net.parallel,Net.inBlock,Row.ofGate,Gate.orGate,outputRow])
      (by simp [z,row,Net.parallel,Net.inBlock,Row.ofGate,Gate.orGate,outputRow])
      (by simp [z,row,Net.parallel,Net.inBlock,Row.ofGate,Gate.orGate,outputRow])
    intro i; exact i.elim0
  · rename_i hs
    exact prefix_choose _ hs base wire u

/-- Membership of the final address interval is equivalent to being an
actual output port of the sum bank. -/
theorem is_output_iff (n s base : Nat) (wire : Fin (n*(n*width s)) → Nat) (g : Fin (Bank n s).size) :
    (Bank n s).size-n*width s ≤ g.val ↔ ∃ bit, output (Bank n s) base wire bit=base+g.val := by
  obtain ⟨enough,ports⟩ := Activation.sum_outputs n s n base wire
  change n*width s ≤ (Bank n s).size at enough
  change ∀ bit, output (Bank n s) base wire bit=base+(Bank n s).size-n*width s+bit.val at ports
  constructor
  · intro atEnd
    have inside := g.isLt
    let bit : Fin (n*width s) := ⟨g.val-((Bank n s).size-n*width s),by omega⟩
    exact ⟨bit,by rw [ports]; dsimp [bit]; omega⟩
  · rintro ⟨bit,eq⟩
    rw [ports] at eq; omega

theorem zero_body_size (n : Nat) : (Bank n 0).size-n*width 0=0 := by
  simp [Bank,FloatSumCircuit.circuit,Net.parallel,Net.size]

#print axioms output_gate
#print axioms is_output_iff
end Threshold.Layout.SumBank
