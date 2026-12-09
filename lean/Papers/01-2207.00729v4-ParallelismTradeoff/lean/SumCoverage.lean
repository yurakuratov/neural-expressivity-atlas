import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedTruncation

/-! A partition of the actual gate ordinals of a parallel floating-point sum.
The bank offset may be the location of either sum inside an attention head. -/
namespace Threshold.Layout.SumBank
open FloatAccumulator (width magnitudeWidth)
open SharedDNF.Embedding (address block offset)
open ContributionRows (LiteralGate signSpan branchBase orStart gateAddr)

abbrev AdderOrdinal (n s : Nat) :=
  let w := magnitudeWidth n s+1
  Fin ((IntegerAdder.sumNet n w w).parallel n).size

inductive BranchGate (n s : Nat) where
  | literal (g : LiteralGate n (width s))
  | contribution (copy token : Fin n) (bit : Fin (magnitudeWidth n s+1))
  | adder (g : AdderOrdinal n s)
  | truncation (g : Truncation.GateIndex n (magnitudeWidth n s+1) (width s))

def BranchGate.addr (neg : Bool) (base : Nat) : BranchGate n s → Nat
  | .literal g => branchBase neg n s base+g.index
  | .contribution c t b => gateAddr (branchBase neg n s base) n (width s) (magnitudeWidth n s+1) c t b
  | .adder j => Adder.start neg n s base+j.val
  | .truncation g => Truncation.start neg n s base+g.index

private theorem flat {k m : Nat} (x : Fin (k*m)) : address (block x) (offset x)=x :=
  Fin.ext (Nat.div_add_mod ..)

theorem branch_cover (neg : Bool) (n s base a : Nat)
    (lo : branchBase neg n s base ≤ a) (hi : a < branchBase neg n s base+signSpan n s) :
    ∃ g : BranchGate n s, g.addr neg base=a := by
  let loc := branchBase neg n s base
  let p := width s
  let w := magnitudeWidth n s+1
  change loc ≤ a at lo
  change a < loc+signSpan n s at hi
  by_cases hnot : a<loc+n*(n*p)
  · let x : Fin (n*(n*p)) := ⟨a-loc,by omega⟩
    refine ⟨.literal (.negation (block x) (offset x)),?_⟩
    change loc+(address (block x) (offset x)).val=a
    rw [flat]; dsimp [x]; omega
  by_cases hand : a<orStart loc n p
  · change a<loc+n*(n*p)+n*(n*2^p) at hand
    let x : Fin (n*(n*2^p)) := ⟨a-(loc+n*(n*p)),by omega⟩
    refine ⟨.literal (.term (block x) (offset x)),?_⟩
    change loc+(n*(n*p)+(address (block x) (offset x)).val)=a
    rw [flat]; dsimp [x]; omega
  by_cases hor : a<Adder.start neg n s base
  · change a<orStart loc n p+n*(n*w) at hor
    let x : Fin (n*(n*w)) := ⟨a-orStart loc n p,by omega⟩
    refine ⟨.contribution (block x) (block (offset x)) (offset (offset x)),?_⟩
    change orStart loc n p+(n*w)*(block x).val+
      (w*(block (offset x)).val+(offset (offset x)).val)=a
    have h : (n*w)*(block x).val+(w*(block (offset x)).val+(offset (offset x)).val)=x.val := by
      change (address (block x) (address (block (offset x)) (offset (offset x)))).val=x.val
      rw [flat,flat]
    rw [Nat.add_assoc,h]; dsimp [x]; omega
  by_cases hadd : a<Truncation.start neg n s base
  · rw [←Adder.end_eq] at hadd
    exact ⟨.adder ⟨a-Adder.start neg n s base,by omega⟩,by change _+(a-Adder.start neg n s base)=a; omega⟩
  let cut := Truncation.start neg n s base
  have span : loc+signSpan n s ≤ cut+n*SumSelection.truncSize w p := by
    dsimp only [cut,Truncation.start,w,p,loc]; omega
  let j : Fin (n*SumSelection.truncSize w p) := ⟨a-cut,by omega⟩
  obtain ⟨g,hg⟩ := Truncation.GateIndex.index_surjective j
  refine ⟨.truncation g,?_⟩
  change cut+g.index=a
  rw [hg]; dsimp only [j]; change ¬a<cut at hadd; omega

inductive Interior (n s : Nat) where
  | branch (neg : Bool) (g : BranchGate n s)
  | selector (g : SumSelection.Internal n (width s))

def Interior.addr (base : Nat) : Interior n s → Nat
  | .branch neg g => g.addr neg base
  | .selector g => SumSelection.start n s base+g.index

theorem interior_cover (n s base a : Nat) (lo : base≤a)
    (hi : a<base+((Bank n s).size-n*width s)) :
    s≠0 ∧ ∃ g : Interior n s, g.addr base=a := by
  have pos : s≠0 := by rintro rfl; rw [zero_body_size] at hi; omega
  refine ⟨pos,?_⟩
  by_cases first : a<base+signSpan n s
  · obtain ⟨g,hg⟩ := branch_cover false n s base a lo first
    exact ⟨.branch false g,hg⟩
  by_cases second : a<base+signSpan n s+signSpan n s
  · obtain ⟨g,hg⟩ := branch_cover true n s base a (Nat.le_of_not_gt first) second
    exact ⟨.branch true g,hg⟩
  let r : ScoreWires.WidthRule := ⟨0,s⟩
  have bits : r.bits n=s := by simp [r,ScoreWires.WidthRule.bits]
  have sz := SumSelection.body_size r n (bits ▸ pos)
  dsimp only at sz
  rw [bits] at sz
  rw [Bank,(Net.parallel_cost ..).1] at hi
  rw [sz] at hi
  let j : Fin (n+n*width s+n*width s) := ⟨a-SumSelection.start n s base,by unfold SumSelection.start; omega⟩
  obtain ⟨g,hg⟩ := SumSelection.Internal.index_surjective j
  refine ⟨.selector g,?_⟩
  change SumSelection.start n s base+g.index=a
  rw [hg]; dsimp only [j,SumSelection.start]; omega

/-- Every ordinal of the constructed sum is an interior gate at positive
precision or an actual terminal output gate, including at zero precision. -/
theorem all_gates (n s base : Nat) (j : Fin (Bank n s).size) :
    (s≠0 ∧ ∃ g : Interior n s, g.addr base=base+j.val) ∨
    ∃ bit : Fin (n*width s), j.val=(Bank n s).size-n*width s+bit.val ∧
      ∀ wire, row (Bank n s) base wire j=outputRow s (n*width s) (base+j.val) := by
  by_cases inside : j.val<(Bank n s).size-n*width s
  · exact .inl (interior_cover n s base _ (Nat.le_add_right ..) (Nat.add_lt_add_left inside base))
  right
  have bound := j.isLt
  let bit : Fin (n*width s) := ⟨j.val-((Bank n s).size-n*width s),by omega⟩
  have eq : j.val=(Bank n s).size-n*width s+bit.val := by dsimp only [bit]; omega
  refine ⟨bit,eq,?_⟩
  intro wire
  obtain ⟨z,hz,hr⟩ := output_gate n s base wire bit
  have same : j=z := Fin.ext (eq.trans hz.symm)
  simpa only [same] using hr

/-- The classification applies to the absolute address of either sum in
any layer. In the terminal case it also identifies the full transformer's row. -/
theorem full_sum_cover (stage : Stage)
    (φ : SharedDNF.Word k → Nat → SharedDNF.Word (width s))
    (op : SharedDNF.AttentionHead.Arithmetic (width s))
    (before : List (SharedDNF.Transformer.Layer s)) (L : SharedDNF.Transformer.Layer s)
    (after : List (SharedDNF.Transformer.Layer s)) (head : Fin L.heads) :
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := start stage n s (n*k+1+prior.size+head.val*ScoreWires.headSpan n s)
    ∀ u : Fin full.size, let a := n*k+1+u.val
    base≤a → a<base+(Bank n s).size →
    (s≠0 ∧ ∃ g : Interior n s, g.addr base=a) ∨
      ∃ bit : Fin (n*width s), a=base+((Bank n s).size-n*width s)+bit.val ∧
        netRow full u=outputRow s (n*width s) a := by
  intro full prior base u a lo hi
  let j : Fin (Bank n s).size := ⟨a-base,by omega⟩
  have addr : base+j.val=a := by dsimp only [j]; omega
  rcases all_gates n s base j with inside | ⟨bit,place,answer⟩
  · exact .inl (addr ▸ inside)
  · obtain ⟨v,hv,rowEq⟩ := full_row stage φ op before L after head j
    have same : v=u := Fin.ext (Nat.add_left_cancel (hv.trans addr))
    refine .inr ⟨bit,by omega,?_⟩
    rw [←same,rowEq,answer,addr]

#print axioms full_sum_cover
#print axioms all_gates
end Threshold.Layout.SumBank
