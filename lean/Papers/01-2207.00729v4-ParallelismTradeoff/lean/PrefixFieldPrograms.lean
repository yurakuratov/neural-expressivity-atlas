import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixLocalArithmetic

/-! Field programs for the routing activation and the four update heads.
Token and role tags are small integers. Every formula can be passed directly
to the binary work-tape compiler in PrefixLocalArithmetic. -/
namespace Threshold.Prefix.Routing.Programs
open Threshold.Layout (Shape)
open AdviceGrid.Local (sub div rem power eqBit leBit boolIf wholeExpr unscaleExpr_spec)
open PositionAttention (precision limit gap firstPosition)
open PositionAttention.Local (indexExpr index_expr_correct)
open FloatAddition (GridFloat)
open SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic (cappedPower)

def tokenTag : Token → Nat
  | .input => 1 | .dir .atLeast => 2 | .dir .atMost => 3
  | .arg => 4 | .zero => 5 | .one => 6

def roleTag : Role → Nat
  | .skip => 0 | .input _ => 1 | .gate _ .atLeast _ => 2 | .gate _ .atMost _ => 3
  | .wire .. => 4 | .assignment _ false => 5 | .assignment _ true => 6

def address : Role → Nat
  | .skip => 0 | .input j | .gate j .. | .assignment j _ | .wire j _ => j

def operand : Role → Nat
  | .gate _ _ k | .wire _ k => k
  | _ => 0

structure LabelExpr (α : Type) where
  tag : Shape α
  address : Shape α
  operand : Shape α

private theorem choose_le (a b x y : Shape α) (v : α → Nat) :
    (boolIf (leBit a b) x y).value v=(if a.value v≤b.value v then x.value v else y.value v) := by
  rw [AdviceGrid.Local.boolIf_spec _ _ _ _ (AdviceGrid.Local.le_val a b)]; simp
private theorem choose_eq (a b x y : Shape α) (v : α → Nat) :
    (boolIf (eqBit a b) x y).value v=(if a.value v=b.value v then x.value v else y.value v) := by
  rw [AdviceGrid.Local.boolIf_spec _ _ _ _ (AdviceGrid.Local.eq_val a b)]; simp

/-- The arithmetic inputs are the results of the four count/position
decodings. No rule, source, cutoff or owner is supplied to the activation. -/
def labelExpr (p t N inputs rank boundary : Shape α) : LabelExpr α :=
  let stop := sub N inputs
  let assignment (yes no : Shape α) := boolIf (leBit stop p) yes no
  let field := sub (boolIf (leBit stop boundary) stop boundary) (p+1)
  let unary (yes no : Shape α) := boolIf (leBit t 1) no (boolIf (leBit t 4) yes no)
  ⟨assignment (boolIf (eqBit t 6) 6 5) (boolIf (leBit t 4) t 0),
   assignment (sub p stop) (boolIf (eqBit t 4) (sub rank 1) (boolIf (leBit t 3) rank 0)),
   assignment 0 (unary field 0)⟩

private def label (p : Nat) (t : Token) (N n r next : Nat) : Role :=
  let stop := N-n
  let field := min stop next-(p+1)
  if stop≤p then .assignment (p-stop) (t==.one) else
    match t with
    | .input => .input r | .dir dir => .gate r dir field | .arg => .wire (r-1) field | _ => .skip

private theorem label_spec (p t N n r next : Shape α) (s : Token) (v : α → Nat) (h : t.value v=tokenTag s) :
    let z := labelExpr p t N n r next
    let l := label (p.value v) s (N.value v) (n.value v) (r.value v) (next.value v)
    z.tag.value v=roleTag l ∧ z.address.value v=address l ∧ z.operand.value v=operand l := by
  have five : (5 : Shape α).value v=5 := rfl
  have six : (6 : Shape α).value v=6 := rfl
  dsimp only
  cases s <;> (try rename_i d; cases d) <;> by_cases tail : N.value v-n.value v≤p.value v <;>
    simp [labelExpr,label,choose_eq,choose_le,h,tail,tokenTag,roleTag,address,operand,five,six,Nat.min_def] <;> rfl

private abbrev reg (i : Fin 14) : Shape (Fin 14) := .var i

/-- The bounded fields passed to the routing activation: residual data, the
format, and the magnitude and exponent fields of each of the five heads. -/
def inputs (b p : Nat) (t : Token) (z : RoutingHeads) : Fin 14 → Nat := fun i =>
  [p,tokenTag t,b,limit b,z.lengthFlag.mantissa.toNat,z.lengthFlag.exponentOffset,
   z.inputs.mantissa.toNat,z.inputs.exponentOffset,z.nodes.mantissa.toNat,z.nodes.exponentOffset,
   z.prior.mantissa.toNat,z.prior.exponentOffset,z.boundary.mantissa.natAbs,z.boundary.exponentOffset][i.val]!

private def fixed (m e : Fin 14) := wholeExpr (reg 3) (sub (reg 3) (reg 2)) (reg e) (reg m)
private def unit : Shape (Fin 14) := power (reg 3) (reg 2)
def lengthExpr := div unit (fixed 4 5)
def countExpr (m e : Fin 14) (len : Shape (Fin 14)) := div (fixed m e) (div unit len)
def next := indexExpr (reg 2) (reg 3) (reg 12) (reg 13) lengthExpr

inductive Field where | tag | address | operand | finalNode
def routingFormula : Field → Shape (Fin 14)
  | .finalNode => sub (countExpr 8 9 lengthExpr) 1
  | f =>
    let r := labelExpr (reg 0) (reg 1) lengthExpr (countExpr 6 7 lengthExpr) (countExpr 10 11 (reg 0)) next
    match f with | .tag => r.tag | .address => r.address | _ => r.operand

def outputField (r : Role × Nat) : Field → Nat
  | .tag => roleTag r.1 | .address => address r.1 | .operand => operand r.1 | .finalNode => r.2

theorem scale_bound (b : Nat) (xs : List α) (s val : α → Bool) (fit : xs.length<2^b) :
    unitsAt b (AdviceGrid.normalizedHead b xs s val)≤limit b := by
  rw [unitsAt,limit,AdviceGrid.normalizedHead_units _ _ _ fit]
  have h := Nat.mul_le_mul_right (2^b/(xs.filter s).length) (List.countP_le_length (l:=xs.filter s) (p:=val))
  have max := (roundedBit_fits b 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at max
  exact Nat.le_trans h (Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..) max)

theorem decoded_values (w : List Token) (p : Nat) :
    let b := precision w.length
    let z := observe w p
    let v := inputs b p (raw w p) z
    lengthExpr.value v=lengthValue b z.lengthFlag ∧
    (countExpr 6 7 lengthExpr).value v=unitsAt b z.inputs/(2^b/lengthValue b z.lengthFlag) ∧
    (countExpr 8 9 lengthExpr).value v=unitsAt b z.nodes/(2^b/lengthValue b z.lengthFlag) ∧
    (countExpr 10 11 (reg 0)).value v=unitsAt b z.prior/(2^b/p) ∧
    next.value v=firstPosition b (lengthValue b z.lengthFlag) z.boundary := by
  intro b z
  let t := raw w p
  let v := inputs b p t z
  have bitBound := (roundedBit_fits b 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at bitBound
  have u : unit.value v=2^b := by change cappedPower (limit b) b=_; simp [cappedPower,limit,bitBound]
  have fit : (List.range w.length).length<2^b := by simpa using (PositionAttention.precision_bounds w.length).2.1
  have read (m e : Fin 14) (flag : GridFloat) (hm : (reg m).value v=flag.mantissa.toNat)
      (he : (reg e).value v=flag.exponentOffset) (hf : unitsAt b flag≤limit b) :
      (fixed m e).value v=unitsAt b flag :=
    unscaleExpr_spec (reg 3) (sub (reg 3) (reg 2)) _ _ v _ flag rfl he hm hf
  have l := read 4 5 z.lengthFlag rfl rfl (scale_bound b _ _ _ fit)
  have inp := read 6 7 z.inputs rfl rfl (scale_bound b _ _ _ fit)
  have nodes := read 8 9 z.nodes rfl rfl (scale_bound b _ _ _ fit)
  have prior := read 10 11 z.prior rfl rfl (scale_bound b _ _ _ fit)
  have len : lengthExpr.value v=lengthValue b z.lengthFlag := by simp [lengthExpr,u,l,lengthValue]
  have nx : next.value v=firstPosition b (lengthValue b z.lengthFlag) z.boundary := by
    rw [next,index_expr_correct _ _ _ _ _ _ rfl,len]
    change firstPosition b _ ⟨(z.boundary.mantissa.natAbs : Int),z.boundary.exponentOffset⟩=_
    simp only [firstPosition,Int.natAbs_natCast]
    have test : ((z.boundary.mantissa.natAbs : Int)=0) ↔ z.boundary.mantissa=0 := by omega
    simp only [test]
  exact ⟨len,by change (fixed 6 7).value v/(unit.value v/lengthExpr.value v)=_; rw [inp,u,len],
    by change (fixed 8 9).value v/(unit.value v/lengthExpr.value v)=_; rw [nodes,u,len],
    by change (fixed 10 11).value v/(unit.value v/p)=_; rw [prior,u],nx⟩

theorem routing_formula_correct (w : List Token) (p : Nat) (f : Field) :
    let b := precision w.length
    let z := observe w p
    let t := raw w p
    (routingFormula f).value (inputs b p t z)=outputField (decodeHeads b p t z) f := by
  intro b z t
  let v := inputs b p t z
  obtain ⟨len,inp,nodes,prior,nx⟩ := decoded_values w p
  change lengthExpr.value v=_ at len
  have rs := label_spec (reg 0) (reg 1) lengthExpr (countExpr 6 7 lengthExpr) (countExpr 10 11 (reg 0)) next t v rfl
  rw [inp,prior,len,nx] at rs
  cases f with
  | tag => exact rs.1
  | address => exact rs.2.1
  | operand => exact rs.2.2
  | finalNode =>
    change (countExpr 8 9 lengthExpr).value v-1=_
    rw [nodes]
    rfl

/-- Selection and value projections for either of the two update targets.
'first' is the position-zero flag retained from the embedding. -/
inductive Access where | ruleMask | ruleValue | hitMask | sentinel | target

def accessInputs (q k : Cell) (j : Nat) (first : Bool) : Fin 9 → Nat := fun i =>
  [roleTag k.role,address k.role,operand k.role,k.signal.toNat,first.toNat,j,roleTag q.role,
   operand q.role,q.finalNode][i.val]!

def accessFormula (op : Access) (last : Shape (Fin 9)) : Shape (Fin 9) :=
  let r : Fin 9 → Shape (Fin 9) := Shape.var
  let tag := r 0
  let idx := eqBit (r 1) (r 5)
  match op with
  | .ruleMask => boolIf (leBit tag 1) 0 (boolIf (eqBit tag 4) 0 idx)
  | .ruleValue => boolIf (leBit tag 1) 0 (boolIf (leBit tag 3) (4*r 2+tag) (eqBit tag 6))
  | .hitMask => boolIf (r 4) 1 (boolIf (eqBit tag 4) (boolIf idx (r 3) 0) 0)
  | .sentinel => r 4
  | .target => boolIf (eqBit (r 6) 4) (r 7) last

def accessMeaning (q k : Cell) (j : Nat) (first : Bool) : Access → Nat
  | .ruleMask => (hasRule j k).toNat | .ruleValue => ruleValue k
  | .hitMask => (first || hit j k).toNat | .sentinel => first.toNat
  | .target => target q.finalNode q.role

theorem access_formula_correct (q k : Cell) (j : Nat) (first : Bool) (op : Access)
    (last : Shape (Fin 9)) (lastVal : last.value (accessInputs q k j first)=q.finalNode) :
    (accessFormula op last).value (accessInputs q k j first)=accessMeaning q k j first op := by
  let v := accessInputs q k j first
  have r (i : Fin 9) : (Shape.var i).value v=v i := rfl
  have s0 : v 0=roleTag k.role := rfl
  have s1 : v 1=address k.role := rfl
  have s2 : v 2=operand k.role := rfl
  have s3 : v 3=k.signal.toNat := rfl
  have s4 : v 4=first.toNat := rfl
  have s5 : v 5=j := rfl
  have s6 : v 6=roleTag q.role := rfl
  have s7 : v 7=operand q.role := rfl
  have six : (6 : Shape (Fin 9)).value v=6 := rfl
  have equal (i j : Nat) : (decide (i≤j)).toNat*(decide (j≤i)).toNat=(decide (i=j)).toNat := by
    rcases Nat.lt_trichotomy i j with h|h|h <;> simp_all [Nat.le_of_lt,Nat.not_le_of_gt,Nat.ne_of_lt,Nat.ne_of_gt]
  change (accessFormula op last).value v=_
  change last.value v=q.finalNode at lastVal
  cases op <;> simp only [accessFormula,choose_le,choose_eq,
    Shape.value_add,Shape.value_mul,r,s0,s1,s2,s3,s4,s5,s6,s7,lastVal,
    AdviceGrid.Local.boolIf_spec (v:=v) _ _ first (.var (4 : Fin 9)) s4]
  all_goals simp only [accessMeaning]
  case target =>
    cases h : q.role with
    | gate i d cut => cases d <;> rfl
    | assignment i bit => cases bit <;> rfl
    | _ => rfl
  all_goals
    simp only [hasRule,ruleValue,hit]
    cases h : k.role with
    | gate i d cut => cases d <;> simp [roleTag,address,operand,gateCode,s1,s5,h] <;> cases first <;> simp_all []
    | assignment i bit => cases bit <;> simp [roleTag,address,s0,s1,s5,h] <;> cases first <;> simp_all []
    | wire i src => simp [roleTag,address,s0,h] <;> cases first <;> cases k.signal <;> simp_all [] <;> by_cases eq : i=j <;> simp [eq]
    | input i => simp [roleTag] <;> cases first <;> simp_all []
    | skip => simp [roleTag] <;> cases first <;> simp_all []

def decision (code hits : Shape α) : Shape α :=
  let t := rem code 4
  boolIf (eqBit t 0) 0 (boolIf (eqBit t 1) 1
    (boolIf (eqBit t 2) (leBit (div code 4) hits) (leBit hits (div code 4))))

theorem decision_spec (code hits : Shape α) (v : α → Nat) :
    (decision code hits).value v=(decideNode (code.value v) (hits.value v)).toNat := by
  simp only [decision,choose_eq,AdviceGrid.Local.le_val]
  change (if code.value v%4=0 then 0 else if code.value v%4=1 then 1 else
    if code.value v%4=2 then _ else _)=_
  generalize h : code.value v%4=t at *
  unfold decideNode
  rw [h]
  change (if t=0 then 0 else if t=1 then 1 else if t=2 then _ else _)=_
  cases t with
  | zero => rfl
  | succ t => cases t with
    | zero => rfl
    | succ t => cases t <;> rfl

/-- The two head results suffice to compute the output bit. The whole
descriptor fits the format whenever it is the unique rule at a valid node. -/
def updateExpr (b E ruleM ruleE flagM flagE : Shape α) :=
  let code := wholeExpr E E ruleE ruleM
  let units := wholeExpr E (sub E b) flagE flagM
  decision code (sub (div (power E b) units) 1)

theorem update_formula_correct (b E rm re fm fe : Shape α) (v : α → Nat)
    (rule flag : GridFloat) (fmt : E.value v=limit (b.value v))
    (rM : rm.value v=rule.mantissa.toNat) (rE : re.value v=rule.exponentOffset)
    (fM : fm.value v=flag.mantissa.toNat) (fE : fe.value v=flag.exponentOffset)
    (okR : AdviceGrid.whole (b.value v) rule≤E.value v) (okF : unitsAt (b.value v) flag≤E.value v) :
    (updateExpr b E rm re fm fe).value v=
      (decideNode (AdviceGrid.whole (b.value v) rule) (lengthValue (b.value v) flag-1)).toNat := by
  have ruleSpec := AdviceGrid.Local.wholeExpr_spec E E re rm v _ rule fmt rE rM okR
  have flagSpec := unscaleExpr_spec E (sub E b) fe fm v _ flag (by change E.value v-b.value v=_; rw [fmt]) fE fM okF
  have k := (roundedBit_fits (b.value v) 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at k
  simp [updateExpr,decision_spec,ruleSpec,flagSpec,fmt,limit,cappedPower,k,lengthValue,unitsAt]

#print axioms routing_formula_correct
#print axioms access_formula_correct
#print axioms update_formula_correct
end Threshold.Prefix.Routing.Programs
