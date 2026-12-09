import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumSelectionPorts

namespace Threshold.Layout.SumSelection
open SharedDNF.Embedding (address block offset)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open ContributionRows (signSpan)
open ScoreWires (headSpan)

inductive Internal (n p : Nat) where
  | invert (copy : Fin n)
  | candidate (neg : Bool) (copy : Fin n) (bit : Fin p)

def Internal.index : Internal n p → Nat
  | .invert c => c.val
  | .candidate ng c b => n+(if ng then n*p else 0)+(address c b).val

def start (n s base : Nat) := base+(signSpan n s+signSpan n s)

def localRow (base : Nat) (wire : Fin (n*((1+p)+p)) → Nat) : Internal n p → Row
  | .invert c => ⟨.atMost,0,1,fun _ => wire (address c (signPort p))⟩
  | .candidate ng c b => ⟨.atLeast,2,2,fun i =>
      if i.val=0 then (if ng then wire (address c (signPort p)) else base+c.val)
      else wire (address c (magnitudePort ng b))⟩

def spec (n s base : Nat) : Internal n (width s) → Row
  | .invert c => ⟨.atMost,0,1,fun _ => signAddress n s base c.val⟩
  | .candidate ng c b => ⟨.atLeast,2,2,fun i =>
      if i.val=0 then (if ng then signAddress n s base c.val else start n s base+c.val)
      else magnitudeAddress ng n s base c.val b.val⟩

private theorem internal_row (n p base : Nat) (wire : Fin (n*((1+p)+p)) → Nat) (gate : Internal n p) :
    let C := (FloatSumCircuit.choose p).parallel n
    ∃ j : Fin C.size, j.val=gate.index ∧ row C base wire j=localRow base wire gate := by
  let I := (1+p)+p
  let inv : Net I 1 := .bank fun _ => Gate.notGate (signPort p)
  let front := ((Net.wires id).fork inv).parallel n
  let pos := fun j : Fin p => Gate.andGate [Fin.natAdd I 0,Fin.castAdd 1 (magnitudePort false j)]
  let neg := fun j : Fin p => Gate.andGate [Fin.castAdd 1 (signPort p),Fin.castAdd 1 (magnitudePort true j)]
  let both := ((Net.bank pos).fork (.bank neg)).parallel n
  let merge := (Net.bank fun j : Fin p => Gate.orGate [Fin.castAdd p j, Fin.natAdd p j]).parallel n
  change ∃ j : Fin (front.seq (both.seq merge)).size, _ ∧ row _ base wire j=_
  cases gate with
  | invert c =>
    let g := Fin.natAdd 0 (address c (0 : Fin 1))
    let j := (g.castAdd 0).castAdd (both.seq merge).size
    refine ⟨j,by simp [Internal.index,j,g,address],?_⟩
    simp only [j,g,row,front,Net.parallel,Net.size,Fin.addCases_left,Fin.addCases_right,inv,
      SharedDNF.Embedding.block_address]
    refine Row.eq_of_fields rfl rfl rfl ?_
    intro i _ _
    have eq : i.val=0 := by have := i.isLt; change i.val<1 at this; omega
    simp [Row.ofGate,Gate.notGate,Net.inBlock,localRow]
  | candidate ng c b =>
    let g := address c b
    let P := (Net.bank pos).parallel n
    let N := (Net.bank neg).parallel n
    let make (t : Fin (P.fork N).size) := Fin.natAdd front.size ((t.castAdd 0).castAdd merge.size)
    have atGate (t : Fin (P.fork N).size) : row (front.seq (both.seq merge)) base wire (make t) =
        row (P.fork N) (base+front.size) (output front base wire) t :=
      (Fin.addCases_right ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_left ..))
    cases ng with
    | false =>
      refine ⟨make (g.castAdd N.size),by simp [make,Internal.index,front,inv,Net.parallel,Net.size,g],?_⟩
      rw [atGate]
      simp only [row,Fin.addCases_left,P,Net.parallel,g,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro i j eq
      have bound : i.val<2 := i.isLt
      rcases (show i.val=0 ∨ i.val=1 by omega) with h|h <;>
        simp only [Row.ofGate,pos,Gate.andGate,Net.inBlock,output,front,Net.parallel,Net.size,
          List.map_cons,List.map_nil,List.get_eq_getElem,h,←eq,List.getElem_cons_zero,List.getElem_cons_succ,
          Function.comp_apply,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,
          Fin.addCases_left,Fin.addCases_right,inv,localRow,Bool.false_eq_true,
          ↓reduceIte,Nat.one_ne_zero,id_eq,Nat.add_zero] <;> simp [address]
    | true =>
      refine ⟨make (Fin.natAdd P.size g),by simp [make,Internal.index,front,inv,P,Net.parallel,Net.size,g,Nat.add_assoc],?_⟩
      rw [atGate]
      simp only [row,Fin.addCases_right,N,Net.parallel,g,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro i j eq
      have bound : i.val<2 := i.isLt
      rcases (show i.val=0 ∨ i.val=1 by omega) with h|h <;>
        simp only [Row.ofGate,neg,Gate.andGate,Net.inBlock,output,front,Net.parallel,Net.size,
          List.map_cons,List.map_nil,List.get_eq_getElem,h,←eq,List.getElem_cons_zero,List.getElem_cons_succ,
          Function.comp_apply,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,
          Fin.addCases_left,localRow,↓reduceIte,Nat.one_ne_zero,id_eq]

theorem bank_row (n s base : Nat) (wire : Fin (n*(n*width s)) → Nat) (hs : s≠0) (gate : Internal n (width s)) :
    ∃ j : Fin (SumBank.Bank n s).size, base+j.val=start n s base+gate.index ∧
      row (SumBank.Bank n s) base wire j=spec n s base gate := by
  let a := (branches n s).parallel n
  let b := (FloatSumCircuit.choose (width s)).parallel n
  have sz : base+a.size=start n s base := congrArg (base+·) (branches_size n s)
  obtain ⟨g,idx,atRow⟩ := internal_row n (width s) (base+a.size) (output a base wire) gate
  have eq : SumBank.Bank n s=a.seq b := by unfold SumBank.Bank FloatSumCircuit.circuit; rw [ite_eq_right hs]; rfl
  rw [eq]
  refine ⟨Fin.natAdd a.size g,?_,?_⟩
  · change base+(a.size+g.val)=_; rw [←Nat.add_assoc,sz,idx]
  · have tail : row (a.seq b) base wire (Fin.natAdd a.size g)=row b (base+a.size) (output a base wire) g := Fin.addCases_right ..
    change row (a.seq b) base wire _=_
    rw [tail,atRow,sz]
    cases gate with
    | invert c => simp only [localRow,spec,a,sign_port]
    | candidate ng c bit => simp only [localRow,spec,a,sign_port,magnitude_port]

theorem full_row (stage : SumBank.Stage) (hs : s≠0) (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads) (gate : Internal n (width s)) :
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    ∃ u : Fin full.size, n*k+1+u.val=start n s base+gate.index ∧ netRow full u=spec n s base gate := by
  obtain ⟨j,addr,gateEq⟩ := bank_row n s _ _ hs gate
  obtain ⟨u,pos,actual⟩ := SumBank.full_row stage φ op before L after head j
  exact ⟨u,pos.trans addr,actual.trans gateEq⟩

#print axioms full_row
end Threshold.Layout.SumSelection
