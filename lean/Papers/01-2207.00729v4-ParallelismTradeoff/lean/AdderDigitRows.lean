import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderCarryRows

namespace Threshold.Layout.Adder.Digit
open SharedDNF.Embedding (address block offset)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width magnitudeWidth)
open ScoreWires (headSpan)
open Projection (carrySpan)

inductive GateIndex (n w : Nat) where
  | candidate (inc : Bool) (c : Fin n) (t : Fin w) (b : Fin (radixBits n))
  | result (c : Fin n) (t : Fin w) (b : Fin (radixBits n))

def bank (n w : Nat) := n*(w*radixBits n)
def candidates (n w : Nat) := carrySpan n w+bank n w+bank n w
def outputs (n w : Nat) := candidates n w+bank n w+bank n w

def GateIndex.index : GateIndex n w → Nat
  | .candidate inc c t b => candidates n w+(if inc then bank n w else 0)+(address c (address t b)).val
  | .result c t b => outputs n w+(address c (address t b)).val

def spec (first : Nat) : GateIndex n w → Row
  | .candidate inc c t b => ⟨.atLeast,2,2,fun j =>
    if j.val=0 then first+(if inc then Carry.carries n w else Carry.negatives n w)+(address c t).val
    else first+carrySpan n w+(if inc then bank n w else 0)+(address c (address t b)).val⟩
  | .result c t b => ⟨.atLeast,1,2,fun j =>
    first+candidates n w+(if j.val=0 then 0 else bank n w)+(address c (address t b)).val⟩

private theorem carry_ports (n w first : Nat) (wire : Fin (n*(w*(totals n*totals n))) → Nat) (c : Fin n) (t : Fin w) :
    let C := (carryNet n w).parallel n
    output C first wire (address c (Fin.castAdd w t))=first+Carry.carries n w+(address c t).val ∧
      output C first wire (address c (Fin.natAdd w t))=first+Carry.negatives n w+(address c t).val := by
  simp only [carryNet,Net.parallel,IntegerAdder.bothPolarities,output,SharedDNF.Embedding.block_address,
    SharedDNF.Embedding.offset_address,Fin.addCases_left,Fin.addCases_right,Function.comp_apply,id_eq,
    IntegerAdder.carryFlags,IntegerAdder.flagBank,IntegerAdder.project,IteratedAddition.carryCircuit,Net.parallel,output,Net.size,
    Nat.add_zero,Carry.carries,Carry.negatives,Carry.terms,Nat.add_assoc]
  constructor <;> first | trivial | rfl

private theorem sizeC (n w : Nat) : ((carryNet n w).parallel n).size=carrySpan n w := by
  simp only [carryNet,IntegerAdder.carryFlags,IntegerAdder.flagBank,IntegerAdder.project,IteratedAddition.carryCircuit,
    IntegerAdder.bothPolarities,Net.parallel,Net.size,carrySpan]; omega

private def forGate (w k : Nat) (inc : Bool) (j : Fin (w*k)) : Gate ((w+w)+(w*k+w*k)) :=
  if inc then Gate.andGate [Fin.castAdd _ (Fin.castAdd w (block j)),Fin.natAdd _ (Fin.natAdd (w*k) j)]
  else Gate.andGate [Fin.castAdd _ (Fin.natAdd w (block j)),Fin.natAdd _ (Fin.castAdd (w*k) j)]

private theorem choose_row (n w first : Nat) (wire : Fin (n*(w*(totals n*totals n))) → Nat) (inc : Bool)
    (c : Fin n) (t : Fin w) (b : Fin (radixBits n)) :
    let prior := ((carryNet n w).fork (digitNets n w)).parallel n
    let B := (Net.bank (forGate w (radixBits n) inc)).parallel n
    ∀ gateBase, row B gateBase (output prior first wire) (address c (address t b))=spec first (.candidate inc c t b) := by
  intro prior B gateBase
  dsimp only [B]; rw [parallel_bank_row]
  cases inc <;> refine Row.eq_of_fields rfl rfl rfl ?_
  all_goals
    intro j z eq
    have bound : j.val<2 := j.isLt
    rcases (show j.val=0 ∨ j.val=1 by omega) with h|h <;>
      simp only [forGate,ite_false,ite_true,Bool.false_eq_true,Row.ofGate,Gate.andGate,List.get_eq_getElem,←eq,h,List.getElem_cons_zero,
        List.getElem_cons_succ,Function.comp_apply,prior,SharedDNF.Embedding.block_address,spec,Nat.one_ne_zero,
        digitNets,Net.parallel,output,Net.size,IntegerAdder.digitBank,
        IntegerAdder.project,Nat.add_zero,SharedDNF.Embedding.offset_address,Fin.addCases_left,Fin.addCases_right] 
  all_goals first
    | exact (carry_ports n w first wire c t).1
    | exact (carry_ports n w first wire c t).2
    | (rw [sizeC] <;> rfl)

theorem tail_digit (n w first : Nat) (wire : Fin (n*(w*(totals n*totals n))) → Nat) (g : GateIndex n w) :
    ∃ u : Fin (tailNet n w).size, u.val=g.index ∧ row (tailNet n w) first wire u=spec first g := by
  let k := radixBits n
  let pre := ((carryNet n w).fork (digitNets n w)).parallel n
  let left := (Net.bank (forGate w k false)).parallel n
  let right := (Net.bank (forGate w k true)).parallel n
  let both := ((Net.bank (forGate w k false)).fork (Net.bank (forGate w k true))).parallel n
  let join := (Net.bank fun j : Fin (w*k) => Gate.orGate [Fin.castAdd (w*k) j,Fin.natAdd (w*k) j]).parallel n
  have preSz : pre.size=candidates n w := by
    change ((carryNet n w).parallel n).size+(bank n w+bank n w+0)+0=_
    rw [sizeC]; simp [candidates,Nat.add_assoc]
  let C := pre.seq (both.seq join)
  have atSel (u : Fin (both.seq join).size) :
      row C first wire (Fin.natAdd pre.size u)=row (both.seq join) (first+pre.size) (output pre first wire) u := Fin.addCases_right ..
  cases g with
  | candidate inc c t b =>
    let x := address c (address t b)
    cases inc with
    | false =>
      let u := ((x.castAdd right.size).castAdd 0).castAdd join.size
      refine ⟨Fin.natAdd pre.size u,?_,(atSel u).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans
        ((Fin.addCases_left ..).trans (choose_row n w first wire false c t b _))))⟩
      change pre.size+x.val=candidates n w+0+x.val; rw [preSz,Nat.add_zero]
    | true =>
      let u := ((Fin.natAdd left.size x).castAdd 0).castAdd join.size
      refine ⟨Fin.natAdd pre.size u,?_,(atSel u).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans
        ((Fin.addCases_right ..).trans (choose_row n w first wire true c t b _))))⟩
      change pre.size+(bank n w+x.val)=candidates n w+bank n w+x.val; rw [preSz,Nat.add_assoc]
  | result c t b =>
    let x := address c (address t b)
    let u := Fin.natAdd both.size x
    refine ⟨Fin.natAdd pre.size u,?_,(atSel u).trans ((Fin.addCases_right ..).trans ?_)⟩
    · change pre.size+(bank n w+bank n w+0+x.val)=outputs n w+x.val
      rw [preSz]; simp [outputs,Nat.add_assoc]
    · change row join _ (output both (first+pre.size) _) x=_
      simp only [join,x,parallel_bank_row]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro j z eq
      have bound : j.val<2 := j.isLt
      rcases (show j.val=0 ∨ j.val=1 by omega) with h|h <;>
        simp only [Row.ofGate,Gate.orGate,List.get_eq_getElem,←eq,h,List.getElem_cons_zero,List.getElem_cons_succ,Function.comp_apply,
          both,Net.parallel,output,Net.size,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,Fin.addCases_left,Fin.addCases_right,spec,preSz,Nat.add_zero,ite_true,ite_false,Nat.one_ne_zero]
      all_goals rfl

theorem full_digit (stage : SumBank.Stage) (neg : Bool) (hs : s≠0) (φ : Word k → Nat → Word (width s))
    (op : Arithmetic (width s)) (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (g : GateIndex n (magnitudeWidth n s+1)) :
    let w := magnitudeWidth n s+1
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let body := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let base := start neg n s body
    ∃ u : Fin full.size, n*k+1+u.val=base+tailOffset n w+g.index ∧ netRow full u=spec (base+tailOffset n w) g := by
  intro w full prior body base
  obtain ⟨j,num,digit⟩ := tail_digit n w (base+tailOffset n w) (fun x => base+pairsOffset n w+x.val) g
  obtain ⟨v,iv,tail⟩ := tail_row n w base (fun x => ContributionRows.orStart (ContributionRows.branchBase neg n s body) n (width s)+x.val) j
  obtain ⟨u,iu,actual⟩ := full_row stage neg hs φ op before L after head v
  refine ⟨u,?_,actual.trans (tail.trans digit)⟩
  change n*k+1+u.val=base+v.val at iu
  rw [iu,iv,num,Nat.add_assoc]

#print axioms full_digit
end Threshold.Layout.Adder.Digit
