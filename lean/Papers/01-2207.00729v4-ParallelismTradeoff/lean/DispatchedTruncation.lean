import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TruncationReader
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderColumnReader

namespace Threshold.Layout.Truncation
open FormulaReader (Expr Description Describes env)
open ScoreWires (WidthRule headSpan)
open Dimensions (fields ScoreMachine)
open FloatAccumulator (width magnitudeWidth)
open ContributionRows (branchBase signSpan gateAddr)
open ContributionRows.Literals (regionStart bodyPart)
open SharedDNF.Embedding (address block offset)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.UniformDNF.Controller.CounterMachine (Block)
open Regions (Region)

theorem GateIndex.index_lt (g : GateIndex n w p) : g.index<n*SumSelection.truncSize w p := by
  simp only [SumSelection.truncSize,Nat.mul_add]
  cases g with
  | clear c i => have := (address c i).isLt; simp only [GateIndex.index]; omega
  | leading c i => have := (address c i).isLt; simp only [GateIndex.index]; omega
  | term c b i => have := (address c (address b i)).isLt; simp only [GateIndex.index]; omega
  | out c b => exact Nat.add_lt_add_left (address c b).isLt _

theorem GateIndex.index_surjective (j : Fin (n*SumSelection.truncSize w p)) : ∃ g : GateIndex n w p, g.index=j.val := by
  have flat {a b : Nat} (x : Fin (a*b)) : (address (block x) (offset x)).val=x.val := Nat.div_add_mod ..
  have bound := j.isLt
  simp only [SumSelection.truncSize,Nat.mul_add] at bound
  by_cases first : j.val<n*w
  · let x : Fin (n*w) := ⟨j.val,first⟩
    exact ⟨.clear (block x) (offset x),flat x⟩
  by_cases second : j.val<n*w+n*w
  · let x : Fin (n*w) := ⟨j.val-n*w,by omega⟩
    exact ⟨.leading (block x) (offset x),by simp only [GateIndex.index,flat,x]; omega⟩
  by_cases third : j.val<n*w+n*w+n*(p*w)
  · let x : Fin (n*(p*w)) := ⟨j.val-(n*w+n*w),by omega⟩
    have inner : address (block (offset x)) (offset (offset x))=offset x := Fin.ext (flat _)
    exact ⟨.term (block x) (block (offset x)) (offset (offset x)),by simp only [GateIndex.index,inner,flat,x]; omega⟩
  · let x : Fin (n*p) := ⟨j.val-(n*w+n*w+n*(p*w)),by omega⟩
    exact ⟨.out (block x) (offset x),by simp only [GateIndex.index,flat,x]; omega⟩

private def lookupSize (n s : Nat) :=
  n*(n*width s)+n*(n*2^width s)+n*(n*(magnitudeWidth n s+1))

private theorem branch_space (n s : Nat) :
    lookupSize n s+n*SumSelection.truncSize (magnitudeWidth n s+1) (width s) ≤ signSpan n s := by
  let r : WidthRule := ⟨0,s⟩
  have bits : r.bits n=s := by simp [r,ScoreWires.WidthRule.bits]
  have val := (ContributionRows.span_value (n := n) r).symm.trans (Dimensions.signedBranch_value r)
  rw [bits] at val
  simp only [signSpan,val,Nat.mul_add,lookupSize,SumSelection.truncSize,Nat.add_assoc]
  omega

private def field (f : Dimensions.Formula) : Expr := f.map FormulaReader.Argument.field

private def spanE (r : WidthRule) : Expr := (.var (.field .length))*field (Dimensions.signedBranchSize r)
private def truncE (r : WidthRule) : Expr :=
  let w := field (Dimensions.accumulatorWidth r)
  let p := field (Dimensions.stateWidth r)
  (.var (.field .length))*(w+w+p*w+p)

private def midExpr (r : WidthRule) (bank : Expr) := bank+spanE r
private def endExpr (r : WidthRule) (bank : Expr) := midExpr r bank+spanE r
private def cutExpr (r : WidthRule) (bank : Expr) (neg : Bool) :=
  Shape.bin .minus (if neg then endExpr r bank else midExpr r bank) (truncE r)

def route (r : WidthRule) (bank : Expr) (previous : Description) : Description :=
  let cut0 := cutExpr r bank false
  let cut1 := cutExpr r bank true
  SumSelection.before (midExpr r bank) (SumSelection.before cut0 previous (description r cut0 0))
    (SumSelection.before cut1 previous (SumSelection.before (endExpr r bank) (description r cut1 1) previous))

private theorem span_value (r : WidthRule) : (spanE r).value (env n a j)=signSpan n (r.bits n) := by
  have fv (f : Dimensions.Formula) : (field f).value (env n a j)=f.value (fields n) := f.value_map ..
  rw [spanE,Shape.value_mul,fv,ContributionRows.span_value]; rfl

private theorem mid_value (r : WidthRule) (bank : Expr) (org : bank.value (env n a j)=base) :
    (midExpr r bank).value (env n a j)=base+signSpan n (r.bits n) := by rw [midExpr,Shape.value_add,org,span_value]

private theorem end_value (r : WidthRule) (bank : Expr) (org : bank.value (env n a j)=base) :
    (endExpr r bank).value (env n a j)=base+signSpan n (r.bits n)+signSpan n (r.bits n) := by
  rw [endExpr,Shape.value_add,mid_value r bank org,span_value]

private theorem cut_value (r : WidthRule) (bank : Expr) (neg : Bool) (org : bank.value (env n a j)=base) :
    (cutExpr r bank neg).value (env n a j)=start neg n (r.bits n) base := by
  have fv (f : Dimensions.Formula) : (field f).value (env n a j)=f.value (fields n) := f.value_map ..
  have tr : (truncE r).value (env n a j)=n*SumSelection.truncSize (magnitudeWidth n (r.bits n)+1) (width (r.bits n)) := by
    simp only [truncE,Shape.value_mul,Shape.value_add,fv,Dimensions.stateWidth_value,Dimensions.accumulatorWidth_value]; rfl
  cases neg with
  | false => change (midExpr r bank).value _-(truncE r).value _=_; rw [mid_value r bank org,tr]; rfl
  | true => change (endExpr r bank).value _-(truncE r).value _=_; rw [end_value r bank org,tr]; rfl

theorem routing (r : WidthRule) (bank : Expr) (previous : Description)
    (org : bank.value (env n a j)=base) (gate : Row) :
    Describes (route r bank previous) n a j gate ↔
      if a<base+signSpan n (r.bits n) then
        (if a<start false n (r.bits n) base then Describes previous n a j gate
         else Describes (description r (cutExpr r bank false) 0) n a j gate)
      else (if a<start true n (r.bits n) base then Describes previous n a j gate else
        if a<base+signSpan n (r.bits n)+signSpan n (r.bits n) then Describes (description r (cutExpr r bank true) 1) n a j gate
        else Describes previous n a j gate) := by
  simp only [route,SumSelection.before_spec,mid_value r bank org,end_value r bank org,cut_value r bank _ org]

theorem hits (r : WidthRule) (bank : Expr) (previous : Description) (n base wanted : Nat) (neg : Bool)
    (g : GateIndex n (magnitudeWidth n (r.bits n)+1) (width (r.bits n))) :
    let s := r.bits n
    let loc := start neg n s base
    let addr := loc+g.index
    bank.value (env n addr wanted)=base →
    Describes (route r bank previous) n addr wanted (spec neg loc (fun c i => adderBit n (magnitudeWidth n s+1) loc c.val i.val) g) := by
  intro s loc addr org
  rw [routing r bank previous org _]
  have bound : g.index<n*SumSelection.truncSize (magnitudeWidth n s+1) (width s) := g.index_lt
  have room := branch_space n s
  cases neg with
  | false =>
    have hi : addr<base+signSpan n s := by change base+signSpan n s- _ +g.index<_; omega
    rw [ite_eq_left hi,ite_eq_right (show ¬addr<loc from Nat.not_lt_of_ge (Nat.le_add_right ..))]
    exact describes r n loc wanted false _ _ g (cut_value r bank false org) rfl
  | true =>
    have lo : base+signSpan n s ≤ addr := by change _≤base+signSpan n s+signSpan n s- _ +g.index; omega
    have hi : addr<base+signSpan n s+signSpan n s := by change base+signSpan n s+signSpan n s- _ +g.index<_; omega
    rw [ite_eq_right (Nat.not_lt_of_ge lo),ite_eq_right (show ¬addr<loc from Nat.not_lt_of_ge (Nat.le_add_right ..)),ite_eq_left hi]
    exact describes r n loc wanted true _ _ g (cut_value r bank true org) rfl

def combined (r : WidthRule) (k : Nat) (hs : List Nat) :=
  let src := regionStart r k hs
  route r src (Adder.route r src (SumSelection.combined r k hs))

theorem previous (r : WidthRule) (k : Nat) (hs : List Nat) (n base wanted : Nat)
    (g : SumSelection.Target n (width (r.bits n))) (gate : Row)
    (org : (regionStart r k hs).value (env n (g.addr base) wanted)=base)
    (ok : Describes (SumSelection.combined r k hs) n (g.addr base) wanted gate) :
    Describes (combined r k hs) n (g.addr base) wanted gate := by
  let s := r.bits n
  have room := branch_space n s
  have kept := Adder.preserves r _ _ g gate org ok
  rw [combined,routing _ _ _ org]
  cases g with
  | literal neg t =>
    have lt : t.index<lookupSize n s := by
      cases t with
      | negation c i => have bound : (address c i).val<n*(n*width s) := (address c i).isLt
                        change (address c i).val<_; unfold lookupSize; omega
      | term c i => have bound : (address c i).val<n*(n*2^width s) := (address c i).isLt
                    change n*(n*width s)+(address c i).val<_; unfold lookupSize; omega
    cases neg with
    | false =>
      have mid : base+t.index<base+signSpan n s := by omega
      have cut : base+t.index<start false n s base := by change _<base+signSpan n s-_; omega
      rw [ite_eq_left (show (SumSelection.Target.literal false t).addr base<_ from mid),
        ite_eq_left (show (SumSelection.Target.literal false t).addr base<_ from cut)]; exact kept
    | true =>
      have mid : ¬base+signSpan n s+t.index<base+signSpan n s := by omega
      have cut : base+signSpan n s+t.index<start true n s base := by change _<base+signSpan n s+signSpan n s-_; omega
      rw [ite_eq_right (show ¬(SumSelection.Target.literal true t).addr base<_ from mid),
        ite_eq_left (show (SumSelection.Target.literal true t).addr base<_ from cut)]; exact kept
  | selector t =>
    let endPos := base+signSpan n s+signSpan n s
    let a := (SumSelection.Target.selector t).addr base
    have hi : endPos ≤ a := by change base+signSpan n s+signSpan n s≤base+(signSpan n s+signSpan n s)+_; omega
    have mid : ¬a<base+signSpan n s := by dsimp only [endPos] at hi; omega
    have cut : ¬a<start true n s base := by change ¬a<endPos-_; omega
    rw [ite_eq_right mid,ite_eq_right cut,ite_eq_right (Nat.not_lt_of_ge hi)]; exact kept

/-- The combined program retains the literal and sign selector queries. -/
theorem reads_previous (r : WidthRule) (k : Nat) (hs : List Nat) :
    let d := combined r k hs
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine)
      (other : Region → Block (ArithmeticReader.registers r k hs d)) (xs : List Unit) (stage : SumBank.Stage)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (g : SumSelection.Target xs.length (width (r.bits xs.length))) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ width (r.bits xs.length) →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      ∃ u : Fin full.size, n*k+1+u.val=g.addr base ∧ LocalBanks.Reads (reserve := FormulaReader.scratch d)
        r k hs (ArithmeticReader.machine r k hs d embedding δ other) xs (g.addr base) wanted A (netRow full u) :=
  SumSelection.dispatched_selection_with r k hs (combined r k hs) (previous r k hs)

private theorem misses_or (n s base : Nat) (neg : Bool) (g : GateIndex n (magnitudeWidth n s+1) (width s)) :
    ¬∃ (other : Bool) (copy tok : Fin n) (col : Fin (magnitudeWidth n s+1)),
      start neg n s base+g.index=gateAddr (branchBase other n s base) n (width s) (magnitudeWidth n s+1) copy tok col := by
  rintro ⟨other,copy,tok,col,eq⟩
  have ⟨lo,hi⟩ := ContributionRows.gate_interval copy tok col (width s) (branchBase other n s base)
  rw [←eq] at lo hi
  have room := branch_space n s
  have bound := g.index_lt
  change _<branchBase other n s base+n*(n*width s)+n*(n*2^width s)+n*(n*(magnitudeWidth n s+1)) at hi
  change branchBase other n s base+n*(n*width s)+n*(n*2^width s)≤_ at lo
  cases neg <;> cases other <;>
    simp only [start,lookupSize,branchBase,ite_false,ite_true,Bool.false_eq_true,signSpan] at lo hi room <;> omega

private theorem in_branches (n s base : Nat) (neg : Bool) (gate : GateIndex n (magnitudeWidth n s+1) (width s)) :
    let addr := start neg n s base+gate.index
    base≤addr ∧ addr<base+(signSpan n s+signSpan n s) := by
  have bound := gate.index_lt
  have room := branch_space n s
  cases neg <;> simp only [start,branchBase,ite_true,ite_false,Bool.false_eq_true,signSpan] at * <;> omega

/-- The slot bound used by the tape program includes every incoming wire
and the first ordinal beyond the fan-in, including nullary gates. -/
theorem arity_le (neg : Bool) (base : Nat) (wire : Fin n → Fin (magnitudeWidth n s+1) → Nat)
    (gate : GateIndex n (magnitudeWidth n s+1) (width s)) :
    (spec neg base wire gate).arity ≤ magnitudeWidth n s+1 := by
  have two : 2 ≤ magnitudeWidth n s+1 := by unfold magnitudeWidth; omega
  cases gate with
  | clear c i => change magnitudeWidth n s+1-i.val-1≤_; omega
  | leading c i => by_cases z : i.val=0 <;> simp only [spec,z,ite_true,ite_false] <;> omega
  | term c b i =>
    simp only [spec]
    cases FloatTruncation.source s neg i b with
    | inl z => cases z <;> simp only [termRow] <;> omega
    | inr bit => exact two
  | out c b => exact Nat.le_refl _

/-- One program on unary sequence length and a binary gate address and slot
reads every truncation row and every incoming wire, across the entire stack. -/
theorem dispatched_truncation (r : WidthRule) (k : Nat) (hs : List Nat) :
    let d := combined r k hs
    ∃ A, ∀ (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine)
      (other : Region → Block (ArithmeticReader.registers r k hs d)) (xs : List Unit) (stage : SumBank.Stage) (neg : Bool)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (gate : GateIndex xs.length (magnitudeWidth xs.length (r.bits xs.length)+1) (width (r.bits xs.length)))
      (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ magnitudeWidth xs.length (r.bits xs.length)+1 →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      let addr := start neg n s base+gate.index
      ∃ u : Fin full.size, n*k+1+u.val=addr ∧ LocalBanks.Reads (reserve := FormulaReader.scratch d)
        r k hs (ArithmeticReader.machine r k hs d embedding δ other) xs addr wanted A (netRow full u) := by
  obtain ⟨A,read⟩ := ArithmeticReader.reads_body r k hs (combined r k hs) (Dimensions.accumulatorWidth r)
  refine ⟨A,?_⟩
  intro embedding δ other xs stage neg φ op before L after head gate wanted arch pos slot
  let n := xs.length
  let s := r.bits n
  let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let addr := start neg n s base+gate.index
  let e := Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,org,size⟩ := ContributionRows.Literals.body_region r k n hs stage φ op before L after head arch
  have limits : base≤addr ∧ addr<base+(Regions.size r k e).value (fields n) := by
    rw [size]
    have body := ContributionRows.Literals.branch_span_le_body r n pos
    have ⟨lo,hi⟩ := in_branches n s base neg gate
    exact ⟨lo,Nat.lt_of_lt_of_le hi (Nat.add_le_add_left body _)⟩
  have origin := (ContributionRows.Literals.regionStart_value r k n addr wanted hs pre post e split
    (org ▸ limits.1) (org ▸ limits.2)).trans org
  obtain ⟨u,num,actual⟩ := full_row stage neg pos φ op before L after head gate
  refine ⟨u,num,read embedding δ other xs addr wanted before.length head.val stage pre post (netRow full u)
    split (org ▸ limits.1) (org ▸ limits.2) (by rwa [Dimensions.accumulatorWidth_value]) ?_ (org ▸ misses_or n s base neg gate)⟩
  rw [actual]
  exact hits r _ _ n base wanted neg gate origin

#print axioms GateIndex.index_surjective
#print axioms reads_previous
#print axioms dispatched_truncation
end Threshold.Layout.Truncation
