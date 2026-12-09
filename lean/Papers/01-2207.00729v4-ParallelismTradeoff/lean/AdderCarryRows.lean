import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderProjectionRows

/-! Gates between the flag and digit projections. A carry term reads a
generate flag and the intervening propagate flags. Empty intervals have a
constant-false gate. -/
namespace Threshold.Layout.Adder.Carry
open SharedDNF.Embedding (address block offset)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width magnitudeWidth)
open ScoreWires (headSpan)

inductive GateIndex (n w : Nat) where
  | term (c : Fin n) (t i : Fin w)
  | carry (c : Fin n) (t : Fin w)
  | invert (c : Fin n) (t : Fin w)

def terms (n w : Nat) := n*w+n*w
def carries (n w : Nat) := terms n w+n*(w*w)
def negatives (n w : Nat) := carries n w+n*w

def GateIndex.index : GateIndex n w → Nat
  | .term c t i => terms n w+(address c (address t i)).val
  | .carry c t => carries n w+(address c t).val
  | .invert c t => negatives n w+(address c t).val

def spec (first : Nat) : GateIndex n w → Row
  | .term c t i =>
    if i.val<t.val then ⟨.atLeast,t.val-i.val,t.val-i.val,fun j =>
      (if j.val=0 then first else first+n*w)+(w*c.val+(i.val+j.val))⟩
    else ⟨.atLeast,1,0,Fin.elim0⟩
  | .carry c t => ⟨.atLeast,1,w,fun j => first+terms n w+(address c (address t j)).val⟩
  | .invert c t => ⟨.atMost,0,1,fun _ => first+carries n w+(address c t).val⟩

private def termBank (w : Nat) : Net (w+w) (w*w) := .bank fun u => IteratedAddition.carryTerm (offset u) (block u)
private def carryBank (w : Nat) : Net (w*w) w := .bank fun t => Gate.orGate (List.ofFn (address t))

private theorem flags_port (n w first : Nat) (wire : Fin (n*(w*(totals n*totals n))) → Nat) (c : Fin n) (i : Fin w) :
    let F := (IntegerAdder.carryFlags w (totals n) (2^radixBits n)).parallel n
    output F first wire (address c (Fin.castAdd w i))=first+(address c i).val ∧
      output F first wire (address c (Fin.natAdd w i))=first+n*w+(address c i).val := by
  simp only [IntegerAdder.carryFlags,parallel_fork_left,parallel_fork_right]
  exact ⟨rfl,rfl⟩

theorem tail_carry (n w first : Nat) (wire : Fin (n*(w*(totals n*totals n))) → Nat) (g : GateIndex n w) :
    ∃ u : Fin (tailNet n w).size, u.val=g.index ∧ row (tailNet n w) first wire u=spec first g := by
  let F := (IntegerAdder.carryFlags w (totals n) (2^radixBits n)).parallel n
  let T := (termBank w).parallel n
  let O := (carryBank w).parallel n
  let I := (IntegerAdder.bothPolarities w).parallel n
  let D := (digitNets n w).parallel n
  let S := (IntegerAdder.selectDigits w (radixBits n)).parallel n
  let C := (T.seq O).seq I
  let fw := output F first wire
  let tw := output T (first+F.size) fw
  let ow := output O (first+F.size+T.size) tw
  have fs : F.size=terms n w := by change n*w+n*w+0=_; simp [terms]
  have ts : T.size=n*(w*w) := rfl
  have os : O.size=n*w := rfl
  have atCore (x : Fin C.size) :
      let u := (((Fin.natAdd F.size x).castAdd D.size).castAdd 0).castAdd S.size
      row (tailNet n w) first wire u=row C (first+F.size) fw x :=
    (Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_right ..)))
  have place (j : Fin C.size) (pos : F.size+j.val=g.index) (ok : row C (first+F.size) fw j=spec first g) :
      ∃ u : Fin (tailNet n w).size, u.val=g.index ∧ row (tailNet n w) first wire u=spec first g :=
    ⟨_,pos,(atCore j).trans ok⟩
  cases g with
  | term c t i =>
    let x := address c (address t i)
    apply place ((x.castAdd O.size).castAdd I.size) (by change F.size+x.val=_; rw [fs]; rfl)
    have atT : row C (first+F.size) fw ((x.castAdd O.size).castAdd I.size)=row T (first+F.size) fw x :=
      (Fin.addCases_left ..).trans (Fin.addCases_left ..)
    rw [atT]
    simp only [T,termBank,x,parallel_bank_row,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
    by_cases h : i.val<t.val
    · simp only [IteratedAddition.carryTerm,h,ite_true,Gate.andGate,List.length_ofFn,ofFn_row,spec]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro j z eq
      change fw (address c (IteratedAddition.carrySource i t j))=_
      unfold IteratedAddition.carrySource
      by_cases zero : j.val=0
      · rw [ite_eq_left zero]; apply (flags_port n w first wire c i).1.trans
        simp only [←eq,zero,ite_true,Nat.add_zero]; rfl
      · rw [ite_eq_right zero]; apply (flags_port n w first wire c _).2.trans; simp only [←eq,ite_eq_right zero]; rfl
    · simp only [IteratedAddition.carryTerm,h,ite_false,spec]
      exact Row.eq_of_fields rfl rfl rfl (fun j => j.elim0)
  | carry c t =>
    let x := address c t
    apply place ((Fin.natAdd T.size x).castAdd I.size)
    · change F.size+(T.size+x.val)=carries n w+x.val; rw [fs,ts,←Nat.add_assoc]; rfl
    · have atO : row C (first+F.size) fw ((Fin.natAdd T.size x).castAdd I.size)=row O (first+F.size+T.size) tw x :=
        (Fin.addCases_left ..).trans (Fin.addCases_right ..)
      rw [atO]; simp only [O,carryBank,x,parallel_bank_row,Gate.orGate,ofFn_row]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro j z eq
      change first+F.size+(address c (address t j)).val=_
      rw [fs,show j=z from Fin.ext eq]; rfl
  | invert c t =>
    let x := address c t
    let y := (Fin.natAdd 0 x).castAdd 0
    apply place (Fin.natAdd (T.seq O).size y)
    · change F.size+(T.size+O.size+(0+x.val))=negatives n w+x.val
      rw [fs,ts,os]; simp [negatives,carries,Nat.add_assoc]
    · have atI : row C (first+F.size) fw (Fin.natAdd (T.seq O).size y)=
          row ((Net.bank (fun j : Fin w => Gate.notGate j)).parallel n) (first+F.size+(T.seq O).size+0) ow x :=
        (Fin.addCases_right ..).trans ((Fin.addCases_left ..).trans (Fin.addCases_right ..))
      rw [atI]; dsimp only [x]; rw [parallel_bank_row]
      refine Row.eq_of_fields rfl rfl rfl ?_
      intro j z _
      have hz : j.val=0 := Nat.lt_one_iff.mp j.isLt
      simp only [Row.ofGate,Gate.notGate,List.get_eq_getElem,hz,List.getElem_cons_zero,Function.comp_apply]
      change first+F.size+T.size+(address c t).val=_
      rw [fs,ts]; simp [spec,carries,Nat.add_assoc]

theorem full_carry (stage : SumBank.Stage) (neg : Bool) (hs : s≠0) (φ : Word k → Nat → Word (width s))
    (op : Arithmetic (width s)) (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (head : Fin L.heads)
    (g : GateIndex n (magnitudeWidth n s+1)) :
    let w := magnitudeWidth n s+1
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let body := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let base := start neg n s body
    ∃ u : Fin full.size, n*k+1+u.val=base+tailOffset n w+g.index ∧ netRow full u=spec (base+tailOffset n w) g := by
  intro w full prior body base
  obtain ⟨j,num,carry⟩ := tail_carry n w (base+tailOffset n w) (fun x => base+pairsOffset n w+x.val) g
  obtain ⟨v,iv,tail⟩ := tail_row n w base (fun x => ContributionRows.orStart (ContributionRows.branchBase neg n s body) n (width s)+x.val) j
  obtain ⟨u,iu,actual⟩ := full_row stage neg hs φ op before L after head v
  refine ⟨u,?_,actual.trans (tail.trans carry)⟩
  change n*k+1+u.val=base+v.val at iu
  rw [iu,iv,num,Nat.add_assoc]

#print axioms full_carry
end Threshold.Layout.Adder.Carry
