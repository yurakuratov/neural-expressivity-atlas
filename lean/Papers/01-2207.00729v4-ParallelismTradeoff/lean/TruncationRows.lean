import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumSelectionPorts

/-! Gate and wire addresses in the leading-bit, selection and output banks
of the Appendix A truncation circuit. -/
namespace Threshold.Layout.Truncation
open SharedDNF.Embedding (address block offset)
open FloatAccumulator (width magnitudeWidth)
open FloatTruncation (higherBit selectedGate source)

inductive GateIndex (copies w p : Nat) where
  | clear (copy : Fin copies) (bit : Fin w)
  | leading (copy : Fin copies) (bit : Fin w)
  | term (copy : Fin copies) (bit : Fin p) (top : Fin w)
  | out (copy : Fin copies) (bit : Fin p)

def GateIndex.index : GateIndex n w p → Nat
  | .clear c i => (address c i).val
  | .leading c i => n*w+(address c i).val
  | .term c b i => n*w+n*w+(address c (address b i)).val
  | .out c b => n*w+n*w+n*(p*w)+(address c b).val

def termRow (lead : Nat) (wire : Fin w → Nat) : FloatTruncation.Source w → Row
  | .inl false => ⟨.atLeast,1,0,Fin.elim0⟩
  | .inl true => ⟨.atLeast,1,1,fun _ => lead⟩
  | .inr bit => ⟨.atLeast,2,2,fun slot => if slot.val=0 then lead else wire bit⟩

def spec (neg : Bool) (base : Nat) (wire : Fin n → Fin w → Nat) : GateIndex n w (width s) → Row
  | .clear c i => ⟨.atMost,0,w-i.val-1,fun j => wire c (higherBit i j)⟩
  | .leading c i =>
    if i.val=0 then ⟨.atLeast,1,1,fun _ => base+(address c i).val⟩
    else ⟨.atLeast,2,2,fun j => if j.val=0 then base+(address c i).val else wire c i⟩
  | .term c b i => termRow (base+n*w+(address c i).val) (wire c) (source s neg i b)
  | .out c b => ⟨.atLeast,1,w,fun j => base+n*w+n*w+(address c (address b j)).val⟩

private theorem fork_id_left (C : Net k p) (base : Nat) (wire : Fin (n*k) → Nat) (c : Fin n) (b : Fin k) :
    output (((Net.wires id).fork C).parallel n) base wire (address c (Fin.castAdd p b))=wire (address c b) := by
  simp only [Net.parallel,output,Net.size,Function.comp_apply,SharedDNF.Embedding.block_address,
    SharedDNF.Embedding.offset_address,Fin.addCases_left,id_eq]

private theorem fork_id_right (C : Net k p) (base : Nat) (wire : Fin (n*k) → Nat) (c : Fin n) (b : Fin p) :
    output (((Net.wires id).fork C).parallel n) base wire (address c (Fin.natAdd k b))=output (C.parallel n) base wire (address c b) := by
  simp only [Net.parallel,output,Net.size,Function.comp_apply,SharedDNF.Embedding.block_address,
    SharedDNF.Embedding.offset_address,Fin.addCases_right,Nat.add_zero]

private def clear (w : Nat) : Net w w := .bank fun i => ⟨.atMost,0,FloatTruncation.above i⟩
private def test (w : Nat) (i : Fin w) : Gate (w+w) :=
  Gate.andGate (Fin.natAdd w i :: (if i.val=0 then [] else [Fin.castAdd w i]))

private theorem leadingRow (c : Fin n) (i : Fin w) (base : Nat) (wire : Fin (n*w) → Nat)
    (s : Nat) (neg : Bool) (first : Bool) :
    let gate : GateIndex n w (width s) := if first then .clear c i else .leading c i
    let C := (FloatTruncation.leading w).parallel n
    ∃ j : Fin C.size, j.val=gate.index ∧ row C base wire j=spec neg base (fun a b => wire (address a b)) gate := by
  let front := ((Net.wires id).fork (clear w)).parallel n
  let tests := (Net.bank (test w)).parallel n
  change ∃ j : Fin (front.seq tests).size, _ ∧ row (front.seq tests) base wire j=_
  cases first with
  | true =>
    let j := (((Fin.natAdd 0 (address c i)).castAdd 0).castAdd tests.size)
    refine ⟨j,by simp [j,GateIndex.index],?_⟩
    change row _ base wire _=spec neg base _ (.clear c i)
    have atGate : row (front.seq tests) base wire j = row ((clear w).parallel n) (base+0) wire (address c i) :=
      (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_right ..))
    rw [atGate]
    unfold clear
    rw [parallel_bank_row]
    refine Row.eq_of_fields rfl rfl (by simp [Row.ofGate,FloatTruncation.above,spec]) ?_
    intro a b eq
    simp only [Row.ofGate,FloatTruncation.above,List.get_eq_getElem,List.getElem_ofFn,spec,Function.comp_apply,eq]
    rfl
  | false =>
    let j := Fin.natAdd front.size (address c i)
    refine ⟨j,by simp [j,front,clear,Net.parallel,Net.size,GateIndex.index],?_⟩
    have atGate : row (front.seq tests) base wire j=row tests (base+front.size) (output front base wire) (address c i) := Fin.addCases_right ..
    rw [atGate]
    dsimp only [tests]
    rw [parallel_bank_row]
    change Row.ofGate (test w i) _=spec neg base _ (.leading c i)
    have clearWire : output front base wire (address c (Fin.natAdd w i))=base+(address c i).val :=
      fork_id_right (clear w) ..
    have inputWire : output front base wire (address c (Fin.castAdd w i))=wire (address c i) :=
      fork_id_left (clear w) ..
    by_cases zero : i.val=0
    · simp only [test,spec,zero,ite_true]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro a _ _
      have hb : a.val=0 := by have := a.isLt; change a.val<1 at this; omega
      simp only [Row.ofGate,Gate.andGate,List.get_eq_getElem,hb,List.getElem_cons_zero,Function.comp_apply,clearWire]
    · simp only [test,spec,zero,ite_false]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro a b eq
      have bound : a.val<2 := a.isLt
      rcases (show a.val=0 ∨ a.val=1 by omega) with h|h <;>
        simp only [Row.ofGate,Gate.andGate,Function.comp_apply,List.get_eq_getElem,h,←eq,List.getElem_cons_zero,
          List.getElem_cons_succ,clearWire,inputWire,
          ite_true,Nat.one_ne_zero,ite_false]

private theorem selected_row (i : Fin w) (src : FloatTruncation.Source w) (wire : Fin (w+w) → Nat) :
    Row.ofGate (selectedGate i src) wire =
      termRow (wire (Fin.natAdd w i)) (fun b => wire (Fin.castAdd w b)) src := by
  cases src with
  | inl b =>
    cases b
    · exact Row.eq_of_fields rfl rfl rfl (fun j => j.elim0)
    · refine Row.eq_of_fields rfl rfl rfl ?_
      intro j _ _
      have hj : j.val=0 := by have := j.isLt; change j.val<1 at this; omega
      simp [selectedGate,Row.ofGate,Gate.andGate,termRow]
  | inr b =>
    refine Row.eq_of_fields rfl rfl rfl ?_
    intro j k eq
    have bound : j.val<2 := j.isLt
    rcases (show j.val=0 ∨ j.val=1 by omega) with h|h <;>
      simp [Row.ofGate,selectedGate,Gate.andGate,termRow,←eq,h]

/-- The physical parallel layout, including every wire to its preceding adder. -/
theorem local_row (n w s base : Nat) (neg : Bool) (wire : Fin (n*w) → Nat) (gate : GateIndex n w (width s)) :
    let C := (FloatTruncation.circuit w s neg).parallel n
    ∃ j : Fin C.size, j.val=gate.index ∧ row C base wire j=spec neg base (fun c i => wire (address c i)) gate := by
  let p := width s
  let lead := FloatTruncation.leading w
  let front := ((Net.wires id).fork lead).parallel n
  let terms := (Net.bank fun u : Fin (p*w) => selectedGate (offset u) (source s neg (offset u) (block u))).parallel n
  let outs := (Net.bank fun b : Fin p => Gate.orGate (List.ofFn (fun i : Fin w => address b i))).parallel n
  let C := front.seq (terms.seq outs)
  have frontSize : front.size=n*w+n*w := by simp [front,lead,FloatTruncation.leading,Net.parallel,Net.size]
  have embed (t : Fin (lead.parallel n).size) :
      let g := ((Fin.natAdd 0 t).castAdd 0).castAdd (terms.seq outs).size
      row C base wire g=row (lead.parallel n) base wire t :=
    (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (show
      row (((Net.wires id : Net w w).parallel n).fork (lead.parallel n)) base wire (Fin.natAdd 0 t) =
      row (lead.parallel n) base wire t from Fin.addCases_right ..))
  have placed (first : Bool) (c : Fin n) (i : Fin w) :
      let kind : GateIndex n w p := if first then .clear c i else .leading c i
      ∃ j : Fin C.size, j.val=kind.index ∧ row C base wire j=spec neg base (fun c i => wire (address c i)) kind := by
    obtain ⟨t,num,ok⟩ := leadingRow c i base wire s neg first
    exact ⟨_,(Nat.zero_add t.val).trans num,(embed t).trans ok⟩
  change ∃ j : Fin C.size, _ ∧ row C base wire j=_
  cases gate with
  | clear c i => exact placed true c i
  | leading c i => exact placed false c i
  | term c b i =>
    let g := address c (address b i)
    let j := Fin.natAdd front.size (g.castAdd outs.size)
    refine ⟨j,by change front.size+g.val=_; rw [frontSize]; rfl,?_⟩
    have atGate : row C base wire j=row terms (base+front.size) (output front base wire) g :=
      (Fin.addCases_right ..).trans (Fin.addCases_left ..)
    rw [atGate]
    simp only [g,terms,parallel_bank_row,SharedDNF.Embedding.offset_address,SharedDNF.Embedding.block_address,selected_row,spec]
    have flag : output front base wire (address c (Fin.natAdd w i))=base+n*w+(address c i).val := by
      rw [show front = ((Net.wires id).fork lead).parallel n from rfl,fork_id_right]
      simp [lead,FloatTruncation.leading,Net.parallel,output,Net.size]
    simp only [Function.comp_apply,flag]
    apply congrArg (fun wr => termRow _ wr _)
    exact funext (fun _ => fork_id_left lead ..)
  | out c b =>
    let j := Fin.natAdd front.size (Fin.natAdd terms.size (address c b))
    refine ⟨j,?_,?_⟩
    · change front.size+(terms.size+(address c b).val)=_
      rw [frontSize]; simp only [terms,Net.parallel,Net.size,GateIndex.index,Nat.add_assoc,p]
    have atGate : row C base wire j=row outs (base+front.size+terms.size)
        (output terms (base+front.size) (output front base wire)) (address c b) :=
      (Fin.addCases_right ..).trans (Fin.addCases_right ..)
    rw [atGate]
    simp only [outs,parallel_bank_row]
    refine Row.eq_of_fields rfl rfl (by simp [Row.ofGate,Gate.orGate,spec]) ?_
    intro a d eq
    simp only [Row.ofGate,Gate.orGate,List.get_eq_getElem,List.getElem_ofFn,Function.comp_apply,
      terms,Net.parallel,output,spec,frontSize,Nat.add_assoc,eq]
    rfl


open ContributionRows (branchBase signSpan positive)
open SumSelection (truncSize)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (headSpan)

/-- A signed branch ends with the four truncation banks. -/
def start (neg : Bool) (n s base : Nat) :=
  branchBase neg n s base+signSpan n s-n*truncSize (magnitudeWidth n s+1) (width s)

theorem start_eq (neg : Bool) (n s base : Nat) :
    let w := magnitudeWidth n s+1
    start neg n s base=branchBase neg n s base+((FloatAccumulator.sumCircuit n s w neg).parallel n).size := by
  let w := magnitudeWidth n s+1
  have parts : signSpan n s=n*(FloatAccumulator.sumCircuit n s w neg).size+n*truncSize w (width s) := by
    cases neg with
    | false => simp [signSpan,positive,Net.size,Nat.mul_add,truncSize,(FloatTruncation.circuit_cost ..).2,w]
    | true =>
      rw [signSpan,←SumSelection.branch_sizes]
      simp [SumSelection.negative,Net.size,Nat.mul_add,truncSize,(FloatTruncation.circuit_cost ..).2,w]
  simp only [start,parts,(Net.parallel_cost ..).1,←Nat.add_assoc,Nat.add_sub_cancel,w]

/-- Input bit of a truncated copy, using the adder's stride before cropping. -/
def adderBit (n w origin c bit : Nat) :=
  let stride := w*(n.log2+1)
  origin-n*stride+(stride*c+bit)

private theorem signed_row (n s base : Nat) (neg : Bool) (wire : Fin (n*(n*width s)) → Nat)
    (gate : GateIndex n (magnitudeWidth n s+1) (width s)) :
    let w := magnitudeWidth n s+1
    let loc := start neg n s base
    let C := (FloatSumCircuit.signedCircuit n s).parallel n
    ∃ t : Fin C.size, base+t.val=loc+gate.index ∧
      row C base wire t=spec neg loc (fun c i => adderBit n w loc c.val i.val) gate := by
  let w := magnitudeWidth n s+1
  let branch := branchBase neg n s base
  let A := (FloatAccumulator.sumCircuit n s w neg).parallel n
  let T := (FloatTruncation.circuit w s neg).parallel n
  let loc := start neg n s base
  have fromAdder : (fun (c : Fin n) (i : Fin w) => output A branch wire (address c i)) =
      fun c i => adderBit n w loc c.val i.val := by
    funext c i
    rw [show loc=branch+A.size from start_eq ..]
    exact SumSelection.exact_bit ..
  obtain ⟨j,num,eq⟩ := local_row n w s loc neg (output A branch wire) gate
  rw [fromAdder] at eq
  let P := (positive n s).parallel n
  let N := (SumSelection.negative n s).parallel n
  let tailNet := (FloatSumCircuit.choose (width s)).parallel n
  let bank := (FloatSumCircuit.signedCircuit n s).parallel n
  have place (t : Fin (P.fork N).size) :
      row bank base wire ((t.castAdd 0).castAdd tailNet.size)=row (P.fork N) base wire t :=
    (Fin.addCases_left ..).trans (Fin.addCases_left ..)
  have reduce (v : Fin bank.size) (numV : base+v.val=loc+j.val)
      (atRow : row bank base wire v=row T loc (output A branch wire) j) :=
    And.intro (numV.trans (congrArg (loc+·) num)) (atRow.trans eq)
  have off : loc=branch+A.size := start_eq ..
  cases neg with
  | false =>
    let u := Fin.natAdd A.size (((Fin.natAdd 0 j).castAdd 0) : Fin ((0+T.size)+0))
    let t := (u : Fin P.size).castAdd N.size
    refine ⟨_,reduce ((t.castAdd 0).castAdd tailNet.size) ?_ ?_⟩
    · change base+(A.size+(0+j.val))=loc+j.val
      rw [off,Nat.zero_add,←Nat.add_assoc]; rfl
    · rw [place,off]
      exact (Fin.addCases_left ..).trans ((Fin.addCases_right ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_right ..)))
  | true =>
    have origin : branch=base+P.size := by change branchBase true n s base=_; rw [(Net.parallel_cost ..).1]; rfl
    let u := Fin.natAdd A.size j
    let t := Fin.natAdd P.size (u : Fin N.size)
    refine ⟨_,reduce ((t.castAdd 0).castAdd tailNet.size) ?_ ?_⟩
    · change base+(P.size+(A.size+j.val))=loc+j.val
      rw [off,origin,Nat.add_assoc,Nat.add_assoc]
    · rw [place,off,origin]
      exact (Fin.addCases_right ..).trans (Fin.addCases_right ..)

/-- For either sum, sign and truncation bank, the calculated absolute address
has the specified incoming wires in the full transformer circuit. -/
theorem full_row (stage : SumBank.Stage) (neg : Bool) (hs : s≠0) (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (gate : GateIndex n (magnitudeWidth n s+1) (width s)) :
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let loc := start neg n s base
    ∃ u : Fin full.size, n*k+1+u.val=loc+gate.index ∧
      netRow full u=spec neg loc (fun c i => adderBit n (magnitudeWidth n s+1) loc c.val i.val) gate := by
  have eq : SumBank.Bank n s=(FloatSumCircuit.signedCircuit n s).parallel n := by simp [SumBank.Bank,FloatSumCircuit.circuit,hs]
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  have placed := signed_row n s base neg (fun x => base-(n*n)*width s+x.val) gate
  dsimp only at placed
  rw [←eq] at placed
  obtain ⟨j,num,atRow⟩ := placed
  obtain ⟨u,abs,actual⟩ := SumBank.full_row stage φ op before L after head j
  exact ⟨u,abs.trans num,actual.trans atRow⟩

#print axioms full_row
end Threshold.Layout.Truncation
