import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderTailReader

namespace Threshold.Layout.Adder
open SharedDNF.Embedding (address block offset)

def tailSize (n w : Nat) := Digit.outputs n w+Digit.bank n w

theorem adder_size (n w : Nat) :
    ((IntegerAdder.sumNet n w w).parallel n).size=tailOffset n w+tailSize n w := by
  simp only [IntegerAdder.sumNet,IntegerAdder.circuit,IntegerAdder.counts,IntegerAdder.pairs,IntegerAdder.carryFlags,
    IntegerAdder.flagBank,IntegerAdder.digitBank,IntegerAdder.project,IntegerAdder.bothPolarities,IntegerAdder.selectDigits,
    IteratedAddition.carryCircuit,Net.parallel,Net.size,tailOffset,pairsOffset,bankWidth,tailSize,Digit.outputs,
    Digit.candidates,Digit.bank,Projection.carrySpan,totals,radixBits,Nat.mul_one,Nat.add_zero,Nat.zero_add]
  omega

inductive TailGate (n w : Nat) where
  | scan (g : Projection.Gate n w)
  | direct (g : Tail.GateIndex n w)

def TailGate.index : TailGate n w → Nat | .scan g => g.index | .direct g => g.index

private theorem index2 (u : Fin (l*m)) : address (block u) (offset u)=u := Fin.ext (Nat.div_add_mod ..)

private theorem index3 (u : Fin (l*(m*p))) :
    address (block u) (address (block (offset u)) (offset (offset u)))=u := by rw [index2,index2]

/-- Decode every ordinal after the adjacent-pair gates, including all
boundaries between different banks and widths with no gates. -/
theorem TailGate.covers (x : Fin (tailSize n w)) : ∃ g : TailGate n w, g.index=x.val := by
  let f := n*w
  let t := n*(w*w)
  let d := Digit.bank n w
  let chain := f+f
  let carry := chain+t
  let neg := carry+f
  let digits := neg+f
  let one := digits+d
  let cand := one+d
  let cand1 := cand+d
  let outs := cand1+d
  have decode2 (origin : Nat) (lo : origin≤x.val) (hi : x.val<origin+f) :
      ∃ (c : Fin n) (i : Fin w), origin+(address c i).val=x.val := by
    let u : Fin f := ⟨x.val-origin,by omega⟩
    exact ⟨block u,offset u,by rw [index2]; dsimp only [u]; omega⟩
  have decode3 (m origin : Nat) (lo : origin≤x.val) (hi : x.val<origin+n*(w*m)) :
      ∃ (c : Fin n) (i : Fin w) (b : Fin m), origin+(address c (address i b)).val=x.val := by
    let u : Fin (n*(w*m)) := ⟨x.val-origin,by omega⟩
    exact ⟨block u,block (offset u),offset (offset u),by rw [index3]; dsimp only [u]; omega⟩
  by_cases h : x.val<f
  · obtain ⟨c,i,ok⟩ := decode2 0 (Nat.zero_le _) (by simpa using h)
    exact ⟨.scan (.flag false c i),ok⟩
  by_cases h1 : x.val<chain
  · obtain ⟨c,i,ok⟩ := decode2 f (by omega) h1
    exact ⟨.scan (.flag true c i),ok⟩
  by_cases h2 : x.val<carry
  · obtain ⟨c,i,b,ok⟩ := decode3 w chain (by omega) h2
    exact ⟨.direct (.carry (.term c i b)),ok⟩
  by_cases h3 : x.val<neg
  · obtain ⟨c,i,ok⟩ := decode2 carry (by omega) h3
    exact ⟨.direct (.carry (.carry c i)),ok⟩
  by_cases h4 : x.val<digits
  · obtain ⟨c,i,ok⟩ := decode2 neg (by omega) h4
    exact ⟨.direct (.carry (.invert c i)),ok⟩
  by_cases h5 : x.val<one
  · obtain ⟨c,i,b,ok⟩ := decode3 (radixBits n) digits (by omega) h5
    exact ⟨.scan (.digit false c i b),by change digits+0+_=x.val; rwa [Nat.add_zero]⟩
  by_cases h6 : x.val<cand
  · obtain ⟨c,i,b,ok⟩ := decode3 (radixBits n) one (by omega) h6
    exact ⟨.scan (.digit true c i b),ok⟩
  by_cases h7 : x.val<cand1
  · obtain ⟨c,i,b,ok⟩ := decode3 (radixBits n) cand (by omega) h7
    exact ⟨.direct (.digit (.candidate false c i b)),by change cand+0+_=x.val; rwa [Nat.add_zero]⟩
  by_cases h8 : x.val<outs
  · obtain ⟨c,i,b,ok⟩ := decode3 (radixBits n) cand1 (by omega) h8
    exact ⟨.direct (.digit (.candidate true c i b)),ok⟩
  obtain ⟨c,i,b,ok⟩ := decode3 (radixBits n) outs (by omega) x.isLt
  exact ⟨.direct (.digit (.result c i b)),ok⟩

/-- The exact adder in the signed sum splits into the column prefix and
the tail enumerated above. -/
theorem covers (u : Fin ((IntegerAdder.sumNet n w w).parallel n).size) :
    (∃ g : ColumnGate n w, g.index=u.val) ∨ (∃ g : TailGate n w, tailOffset n w+g.index=u.val) := by
  by_cases h : u.val<tailOffset n w
  · exact .inl (ColumnGate.index_surjective ⟨u.val,h⟩)
  · have limit := Nat.lt_of_lt_of_eq u.isLt (adder_size n w)
    obtain ⟨g,idx⟩ := TailGate.covers (n := n) (w := w) ⟨u.val-tailOffset n w,by omega⟩
    exact .inr ⟨g,by dsimp only at idx; omega⟩

#print axioms covers
end Threshold.Layout.Adder
