import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionLiterals

/-! Compute the signed lookup NOT and AND rows from unary length, absolute
gate address and argument ordinal, including the truth-table literal order. -/
namespace Threshold.Layout.ContributionRows.Literals
open FloatAccumulator (width magnitudeWidth)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.Embedding (address block offset)
open ScoreWires (WidthRule headSpan)
open Dimensions (Formula fields)
open FormulaReader (Description)

private abbrev E := FormulaReader.Expr
private def lift (f : Formula) : E := f.map FormulaReader.Argument.field
private theorem lift_value (f : Formula) : (lift f).value (FormulaReader.env n a j)=f.value (fields n) :=
  f.value_map ..

private def location (r : WidthRule) (bankStart : E) : E :=
  let mid := bankStart+(.var (.field .length))*lift (Dimensions.signedBranchSize r)
  .ifZero (.bin .minus mid (.var .address)) mid (bankStart)

theorem literal_before_end (gate : LiteralGate n (width s)) : gate.index < signSpan n s := by
  have enough := branch_fits n s
  cases gate with
  | negation c i =>
    exact Nat.lt_of_lt_of_le (address c i).isLt (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) enough))
  | term c t =>
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (address c t).isLt (n*(n*width s))) (Nat.le_trans (Nat.le_add_right ..) enough)

theorem literal_misses_or (n s base : Nat) (neg : Bool) (gate : LiteralGate n (width s)) :
    ¬ ∃ (other : Bool) (copy tok : Fin n) (col : Fin (magnitudeWidth n s+1)),
      branchBase neg n s base+gate.index=gateAddr (branchBase other n s base) n (width s) (magnitudeWidth n s+1) copy tok col := by
  rintro ⟨other,copy,tok,col,eq⟩
  let p := width s
  let w := magnitudeWidth n s+1
  let S := signSpan n s
  have lt : gate.index<n*(n*p)+n*(n*2^p) := by
    cases gate with
    | negation c i => exact Nat.lt_of_lt_of_le (address c i).isLt (Nat.le_add_right ..)
    | term c t => exact Nat.add_lt_add_left (address c t).isLt _
  have enough : n*(n*p)+n*(n*2^p)+n*(n*w) ≤ S := branch_fits n s
  have ⟨lo,hi⟩ := gate_interval copy tok col p (branchBase other n s base)
  rw [←eq] at lo hi
  change branchBase other n s base+n*(n*p)+n*(n*2^p) ≤ branchBase neg n s base+gate.index at lo
  change branchBase neg n s base+gate.index < branchBase other n s base+n*(n*p)+n*(n*2^p)+n*(n*w) at hi
  cases neg <;> cases other <;> simp only [branchBase,Bool.false_eq_true,ite_false,ite_true] at lo hi <;>
    change n*(n*p)+n*(n*2^p)+n*(n*w) ≤ n*(positive n s).size at enough <;> omega

private theorem location_correct (r : WidthRule) (n wanted base : Nat) (bankStart : E) (neg : Bool)
    (gate : LiteralGate n (width (r.bits n)))
    (org : bankStart.value (FormulaReader.env n (branchBase neg n (r.bits n) base+gate.index) wanted)=base) :
    let loc := branchBase neg n (r.bits n) base
    (location r bankStart).value (FormulaReader.env n (loc+gate.index) wanted)=loc := by
  let s := r.bits n
  let mid := base+signSpan n s
  let loc := branchBase neg n s base
  let addr := loc+gate.index
  let v := FormulaReader.env n addr wanted
  have bound := literal_before_end gate
  change gate.index < signSpan n s at bound
  change bankStart.value v=base at org
  have value : (location r bankStart).value v=(if mid≤addr then mid else base) := by
    unfold location
    change (if (_ : Nat)-addr=0 then _ else _) = _
    simp only [Nat.sub_eq_zero_iff_le,Shape.value_add,Shape.value_mul,Shape.value_var,org,v,lift_value,span_value,
      FormulaReader.env,fields,mid,signSpan,s]
  dsimp only
  change (location r bankStart).value v=loc
  rw [value]
  cases neg with
  | false =>
    change (if base+signSpan n s≤base+gate.index then _ else _)=base
    rw [ite_eq_right (by omega)]
  | true =>
    change (if mid≤mid+gate.index then mid else base)=mid
    rw [ite_eq_left (Nat.le_add_right ..)]

def description (r : WidthRule) (bankStart : E) : Description :=
  let n : E := .var (.field .length)
  let p := lift (Dimensions.stateWidth r)
  let rows := lift (Dimensions.rows r)
  let addr : E := .var .address
  let slot : E := .var .slot
  let loc := location r bankStart
  let terms := loc+n*(n*p)
  let choose (inv term : E) := Shape.ifZero (.bin .minus terms addr) term inv
  let ix := Shape.bin .minus addr terms
  let word := Shape.bin .remainder ix rows
  let digit := Shape.bit word (.bin .minus (.bin .minus p 1) slot)
  let inputBase := Shape.bin .minus (bankStart) ((n*n)*p)
  let termWire := (Shape.ifZero digit loc inputBase)+(p*(.bin .quotient ix rows)+slot)
  ⟨choose 1 0,choose 0 p,choose 1 p,choose (inputBase+(.bin .minus addr loc)) termWire⟩

private structure Values where
  direction : Nat
  cutoff : Nat
  arity : Nat
  source : Nat

private def values (d : Description) (v : FormulaReader.Argument → Nat) : Values :=
  ⟨d.direction.value v,d.cutoff.value v,d.arity.value v,d.source.value v⟩

private theorem values_eq (r : WidthRule) (n addr slot loc : Nat) (bankStart : E)
    (h : (location r bankStart).value (FormulaReader.env n addr slot)=loc) :
    let p := width (r.bits n)
    let terms := loc+n*(n*p)
    let x := addr-terms
    let input := bankStart.value (FormulaReader.env n addr slot)-(n*n)*p
    values (description r bankStart) (FormulaReader.env n addr slot) =
      if terms ≤ addr then
        ⟨0,p,p,(if (x%(2^p)).testBit (p-1-slot) then input else loc)+(p*(x/(2^p))+slot)⟩
      else ⟨1,0,1,input+(addr-loc)⟩ := by
  let v := FormulaReader.env n addr slot
  have cond (t y z : E) : (Shape.ifZero t y z).value v=(if t.value v=0 then y.value v else z.value v) := rfl
  have op (o) (x y : E) : (Shape.bin o x y).value v=o.apply (x.value v) (y.value v) := rfl
  have bit (x y : E) : (Shape.bit x y).value v=((x.value v).testBit (y.value v)).toNat := rfl
  have subz (x y : Nat) : x.sub y=0 ↔ x≤y := Nat.sub_eq_zero_iff_le
  dsimp only
  change values _ v=_
  simp only [values,description,cond,op,bit,v,h,lift_value,Shape.value_add,Shape.value_mul,
    Shape.value_var,FormulaReader.env,fields,Dimensions.stateWidth_value,Dimensions.rows_value,
    SharedDNF.UniformDNF.Controller.Op.apply,subz,show (0 : E).value v=0 from rfl,show (1 : E).value v=1 from rfl]
  have swap (b : Bool) (x y : Nat) :
      (if b.toNat=0 then x else y)=(if b then y else x) := by cases b <;> rfl
  simp only [swap]
  split <;> rfl

private theorem quotient_term (c : Fin n) (t : Fin (n*2^p)) :
    (address c t).val / 2^p = n*c.val+(block t).val ∧
    (address c t).val % 2^p = (offset t).val := by
  have pos := Nat.two_pow_pos p
  change ((n*2^p)*c.val+t.val)/2^p = n*c.val+t.val/2^p ∧
    ((n*2^p)*c.val+t.val)%2^p = t.val%2^p
  rw [show n*2^p*c.val=2^p*(n*c.val) by rw [←Nat.mul_assoc,Nat.mul_comm (2^p) n],Nat.mul_add_div pos,Nat.mul_add_mod]
  exact ⟨rfl,rfl⟩

theorem describes (r : WidthRule) (n wanted base : Nat) (bankStart : FormulaReader.Expr) (neg : Bool)
    (gate : LiteralGate n (width (r.bits n)))
    (org : bankStart.value (FormulaReader.env n (branchBase neg n (r.bits n) base+gate.index) wanted)=base) :
    let loc := branchBase neg n (r.bits n) base
    FormulaReader.Describes (description r bankStart) n (loc+gate.index) wanted (gate.spec base loc) := by
  let s := r.bits n
  let p := width s
  let loc := branchBase neg n s base
  have eq := values_eq r n (loc+gate.index) wanted loc bankStart (location_correct r n wanted base bankStart neg gate org)
  let d := description r bankStart
  dsimp only at eq ⊢
  rw [org] at eq
  cases gate with
  | negation c i =>
    let x := (address c i).val
    have lt : x<n*(n*p) := (address c i).isLt
    change values d _ = (if loc+n*(n*p) ≤ loc+x then _ else _) at eq
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left] at eq
    exact ⟨congrArg Values.direction eq,congrArg Values.cutoff eq,congrArg Values.arity eq,fun _ _ => congrArg Values.source eq⟩
  | term c t =>
    let x := (address c t).val
    let first := loc+n*(n*p)
    have addr : loc+(LiteralGate.term c t : LiteralGate n p).index=first+x := (Nat.add_assoc ..).symm
    rw [addr] at eq
    change values d _ = (if first ≤ first+x then _ else _) at eq
    rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left] at eq
    obtain ⟨q,m⟩ := quotient_term c t
    refine ⟨?_,?_,?_,?_⟩
    · rw [addr]; exact congrArg Values.direction eq
    · rw [addr]; exact congrArg Values.cutoff eq
    · rw [addr]; exact congrArg Values.arity eq
    intro b hb
    rw [addr]
    have source := congrArg Values.source eq
    change _ = (if (x%2^p).testBit (p-1-wanted) then base-n*n*p else loc)+(p*(x/2^p)+wanted) at source
    change x/2^p=_ at q
    change x%2^p=_ at m
    change (values d (FormulaReader.env n (first+x) wanted)).source=_
    rw [source,m,q,←hb]
    change _ = (if (offset t).val.testBit (p-1-b.val) then base-n*n*p else loc)+((n*p)*c.val+(p*(block t).val+b.val))
    have flatten : p*(n*c.val+(block t).val)+b.val = (n*p)*c.val+(p*(block t).val+b.val) := by
      rw [Nat.mul_add,←Nat.mul_assoc p n,Nat.mul_comm p n,Nat.add_assoc]
    exact congrArg (_+·) flatten

def regionStart (r : WidthRule) (k : Nat) (hs : List Nat) : FormulaReader.Expr :=
  let widths := (Regions.table hs).map (Regions.size r k)
  (Dimensions.Routing.seek .start 0 0 widths).map (fun
    | none => .address
    | some f => .field f)

theorem regionStart_value (r : WidthRule) (k n addr wanted : Nat) (hs : List Nat)
    (pre post : List Regions.Region) (e : Regions.Region) (split : Regions.table hs=pre++e::post)
    (lo : Regions.span r k n pre ≤ addr)
    (hi : addr < Regions.span r k n pre+(Regions.size r k e).value (fields n)) :
    (regionStart r k hs).value (FormulaReader.env n addr wanted)=Regions.span r k n pre := by
  let rebind : Option Dimensions.Field → FormulaReader.Argument := fun
    | none => .address
    | some f => .field f
  have env : FormulaReader.env n addr wanted ∘ rebind=Dimensions.Routing.env n addr := by
    funext i; cases i <;> rfl
  unfold regionStart
  rw [Shape.value_map,env,split,List.map_append,List.map_cons]
  have zero : (0 : Dimensions.Routing.Term).value (Dimensions.Routing.env n addr)=0 := rfl
  exact (Dimensions.Routing.seek_hit _ _ _ .start 0 0
    (by simpa only [zero,Nat.zero_add] using! lo)
    (by simpa only [zero,Nat.zero_add] using! hi)).trans (Nat.zero_add _)

def bodyPart : SumBank.Stage → Regions.HeadPart
  | .normalizer => .normalizerBody
  | .weighted => .weightedBody

theorem body_region (r : WidthRule) (k n : Nat) (hs : List Nat) (stage : SumBank.Stage)
    (φ : Word k → Nat → Word (width (r.bits n))) (op : Arithmetic (width (r.bits n)))
    (before : List (Layer (r.bits n))) (L : Layer (r.bits n)) (after : List (Layer (r.bits n))) (head : Fin L.heads)
    (profile : (before++L::after).map Layer.heads=hs) :
    let s := r.bits n
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let e := Regions.Region.head before.length head.val (bodyPart stage)
    ∃ pre post, Regions.table hs=pre++e::post ∧ Regions.span r k n pre=base ∧
      (Regions.size r k e).value (fields n)=n*(FloatSumCircuit.circuit n s).size-n*width s := by
  let s := r.bits n
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let e := Regions.Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,origin⟩ := Regions.head_interval r k n (before.map Layer.heads) L.heads (after.map Layer.heads) head (bodyPart stage)
  simp only [List.map_append,List.map_cons] at profile
  rw [profile,List.length_map] at split
  rw [←ScoreWires.prefix_size (n := n) φ op before] at origin
  have start : Regions.span r k n pre=base := by
    rw [origin]; cases stage <;> simp only [base,bodyPart,Regions.offset,SumBank.start,Nat.add_assoc] <;> rfl
  have size : (Regions.size r k e).value (fields n)=n*(FloatSumCircuit.circuit n s).size-n*width s := by
    cases stage <;> exact Regions.stage_width ..
  exact ⟨pre,post,split,start,size⟩

theorem branch_span_le_body (r : WidthRule) (n : Nat) (pos : r.bits n≠0) :
    signSpan n (r.bits n)+signSpan n (r.bits n) ≤ n*(FloatSumCircuit.circuit n (r.bits n)).size-n*width (r.bits n) := by
  rw [←Dimensions.sum_value (r := r) (n := n)]
  change _ ≤ n*(if r.bits n=0 then _ else _)-_
  rw [ite_eq_right pos]
  let p := width (r.bits n)
  change _ ≤ n*(2*(Dimensions.signedBranchSize r).value (fields n)+(1+3*p))-n*p
  simp only [span_value,Nat.two_mul,show 3*p=p+(p+p) by omega,Nat.mul_add,Nat.mul_one,signSpan]
  omega

theorem literal_in_body (r : WidthRule) (n base : Nat) (pos : r.bits n≠0) (neg : Bool)
    (gate : LiteralGate n (width (r.bits n))) :
    let loc := branchBase neg n (r.bits n) base
    base ≤ loc+gate.index ∧ loc+gate.index < base+(n*(FloatSumCircuit.circuit n (r.bits n)).size-n*width (r.bits n)) := by
  have size := branch_span_le_body r n pos
  have lt := literal_before_end gate
  cases neg <;> simp only [branchBase,Bool.false_eq_true,ite_false,ite_true,signSpan] at * <;> omega

/-- Identify the sum body in the absolute-address table. The resulting
description can also run directly on the dispatcher's saved registers. -/
theorem in_stack (r : WidthRule) (k : Nat) (hs : List Nat) (n wanted : Nat) (stage : SumBank.Stage) (neg : Bool)
    (φ : Word k → Nat → Word (width (r.bits n))) (op : Arithmetic (width (r.bits n)))
    (before : List (Layer (r.bits n))) (L : Layer (r.bits n)) (after : List (Layer (r.bits n)))
    (head : Fin L.heads) (gate : LiteralGate n (width (r.bits n)))
    (profile : (before++L::after).map Layer.heads=hs) (pos : r.bits n≠0) :
    let s := r.bits n
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let prior := SharedDNF.Transformer.circuit n φ op before
    let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
    let addr := branchBase neg n s base+gate.index
    let e := Regions.Region.head before.length head.val (bodyPart stage)
    ∃ u : Fin full.size, n*k+1+u.val=addr ∧
      FormulaReader.Describes (description r (regionStart r k hs)) n addr wanted (netRow full u) ∧
      ∃ pre post, Regions.table hs=pre++e::post ∧ Regions.span r k n pre=base ∧
        addr<base+(Regions.size r k e).value (fields n) := by
  let s := r.bits n
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
  let addr := branchBase neg n s base+gate.index
  let e := Regions.Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,start,size⟩ := body_region r k n hs stage φ op before L after head profile
  have ⟨lo,hi⟩ := literal_in_body r n base pos neg gate
  have fits : addr<base+(Regions.size r k e).value (fields n) := size ▸ hi
  have org := regionStart_value r k n addr wanted hs pre post e split (start ▸ lo) (start ▸ fits)
  obtain ⟨u,loc,rowEq⟩ := full_literal_row stage neg pos φ op before L after head gate
  exact ⟨u,loc,rowEq ▸ describes r n wanted base _ neg gate (org.trans start),pre,post,split,start,fits⟩

/-- A single fixed machine reads all signed-contribution NOT and AND gates
in all heads, with logarithmic space per work tape. -/
theorem literal_reader (r : WidthRule) (k : Nat) (hs : List Nat) :
    ∃ A, ∀ (xs : List Unit) (stage : SumBank.Stage) (neg : Bool)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads) (gate : LiteralGate xs.length (width (r.bits xs.length))) (wanted : Nat),
      (before++L::after).map Layer.heads=hs → r.bits xs.length≠0 → wanted ≤ width (r.bits xs.length) →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      let addr := branchBase neg n s base+gate.index
      ∃ u : Fin full.size, n*k+1+u.val=addr ∧
        FormulaReader.Reads (description r (regionStart r k hs)) xs addr wanted (A*(n.log2+2)+2) (netRow full u) := by
  let cap := Dimensions.prefixEnd r k hs+Dimensions.stateWidth r
  obtain ⟨A,reads⟩ := FormulaReader.logspace (description r (regionStart r k hs)) cap
  refine ⟨A,?_⟩
  intro xs stage neg φ op before L after head gate wanted profile pos slot
  let n := xs.length
  obtain ⟨u,addr,spec,_⟩ := in_stack r k hs n wanted stage neg φ op before L after head gate profile pos
  refine ⟨u,addr,reads xs _ wanted _ ?_ ?_ spec⟩
  · rw [←addr,Shape.value_add,Dimensions.prefix_value,←profile,←ScoreWires.prefix_size (n := n) φ op (before++L::after)]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt u.isLt) _) (Nat.le_add_right ..)
  · exact Nat.le_trans slot (Nat.le_trans (Nat.le_of_eq (Dimensions.stateWidth_value r).symm) (Nat.le_add_left ..))

#print axioms literal_reader
#print axioms describes
end Threshold.Layout.ContributionRows.Literals
