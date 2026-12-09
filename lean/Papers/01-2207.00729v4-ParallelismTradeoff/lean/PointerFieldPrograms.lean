import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DepthOnePrefix
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.GridDivision

/-! Fixed register expressions for the depth-one evaluator. Each expression
compiles to a binary work-tape program. The first-layer score and projection
use the raw query and key fields; the pointer tests use the head outputs. -/
namespace Threshold.Prefix.PointerPrograms
open Threshold.Layout (Shape)
open AdviceGrid.Local (sub div rem power eqBit leBit boolIf wholeExpr)
open Routing.Programs (tokenTag FieldRun fieldBound field_poly)
open PositionAttention (precision limit)
open SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic (cappedPower)
open FloatAddition (GridFloat)
open BoundaryAttention (Key makeKey)
open PointerSlots

abbrev whenLE (a b yes no : Shape α) := boolIf (leBit a b) yes no
abbrev whenEq (a b yes no : Shape α) := boolIf (eqBit a b) yes no
abbrev minimum (a b : Shape α) := whenLE a b a b
@[simp] theorem value_le (a b yes no : Shape α) (v : α → Nat) :
    (whenLE a b yes no).value v=if a.value v≤b.value v then yes.value v else no.value v := by
  rw [whenLE,AdviceGrid.Local.boolIf_spec _ _ _ _ (AdviceGrid.Local.le_val _ _)]; simp
@[simp] theorem value_eq (a b yes no : Shape α) (v : α → Nat) :
    (whenEq a b yes no).value v=if a.value v=b.value v then yes.value v else no.value v := by
  rw [whenEq,AdviceGrid.Local.boolIf_spec _ _ _ _ (AdviceGrid.Local.eq_val _ _)]; simp
@[simp] theorem value_min (a b : Shape α) (v : α → Nat) :
    (minimum a b).value v=min (a.value v) (b.value v) := by rw [minimum,value_le]; split <;> omega
@[simp] theorem value_sub (a b : Shape α) (v : α → Nat) : (sub a b).value v=a.value v-b.value v := rfl
@[simp] theorem value_div (a b : Shape α) (v : α → Nat) : (div a b).value v=a.value v/b.value v := rfl
@[simp] theorem value_rem (a b : Shape α) (v : α → Nat) : (rem a b).value v=a.value v%b.value v := rfl
@[simp] theorem value_power (a b : Shape α) (v : α → Nat) :
    (power a b).value v=cappedPower (a.value v) (b.value v) := rfl
@[simp] theorem value_log (a : Shape α) (v : α → Nat) : a.log2.value v=(a.value v).log2 := rfl
@[simp] theorem value_bit (a b : Shape α) (v : α → Nat) :
    (a.bit b).value v=((a.value v).testBit (b.value v)).toNat := rfl

theorem format_power (N i : Nat) :
    cappedPower (limit (precision N)) (i%AdviceGrid.bits N)=2^(i%AdviceGrid.bits N) := by
  let W := AdviceGrid.bits N
  have h := Nat.mod_lt i (show 0<W from Nat.zero_lt_succ _)
  have bound := (roundedBit_fits (precision N) 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at bound
  apply ite_eq_left
  apply Nat.le_trans _ bound
  apply Nat.pow_le_pow_right (by decide)
  change i%W≤2*W+2
  omega

def windowExpr (W E t : Shape α) :=
  let lanes := power E (rem t W)
  W*(lanes+rem (div t W) lanes)

theorem window_expr (W E t : Shape α) (v : α → Nat)
    (hw : W.value v=AdviceGrid.bits N) (he : E.value v=limit (precision N)) :
    (windowExpr W E t).value v=window (AdviceGrid.bits N) (t.value v) := by
  simp [windowExpr,hw,he,format_power,window]

inductive KeyField where | magnitude | exponent | projection

def keyExpr (field : KeyField) (W E t query j symbol bias parity : Shape α) (upper : Bool) :=
  let start := whenEq query 4 0 (windowExpr W E t)
  let u := if upper then start+W else start
  let control (yes no : Shape α) := whenEq (rem j 2) parity yes no
  match field with
  | .magnitude => control (whenEq j parity 4 0+whenEq symbol 1 0 2) (sub (j+bias) u)
  | .exponent => control E 0
  | .projection => control 0 (whenEq symbol 6 (power E (rem j W)) 0)

def keyResult (b : Nat) (key : Key) : KeyField → Nat
  | .magnitude => (key.score b).mantissa.toNat
  | .exponent => (key.score b).exponentOffset
  | .projection => key.value

private theorem token_tests (s : Token) :
    (tokenTag s=1 ↔ s=.input) ∧ (tokenTag s=4 ↔ s=.arg) ∧ (tokenTag s=6 ↔ s=.one) := by
  cases s with
  | dir d => cases d <;> decide
  | _ => decide

theorem key_expr (f : KeyField) (W E t q j s bias c : Shape α) (upper : Bool) (v : α → Nat)
    (hw : W.value v=AdviceGrid.bits w.length) (he : E.value v=limit (precision w.length))
    (hq : q.value v=tokenTag (Routing.raw w (t.value v))) (hs : s.value v=tokenTag (Routing.raw w (j.value v))) :
    let start := rawRequest w (t.value v)
    let u := if upper then start+AdviceGrid.bits w.length else start
    (keyExpr f W E t q j s bias c upper).value v=keyResult (precision w.length)
      (makeKey (AdviceGrid.bits w.length) u (bias.value v) (c.value v) (j.value v) (Routing.raw w (j.value v))) f := by
  intro start u
  have query := (token_tests (Routing.raw w (t.value v))).2.1
  have tok := token_tests (Routing.raw w (j.value v))
  have win := window_expr W E t v hw he
  cases upper <;> cases f <;> by_cases same : j.value v%2=c.value v <;>
    simp [keyExpr,keyResult,makeKey,Key.score,Key.value,same,win,start,u,rawRequest,
      hw,he,hq,hs,query,tok.1,tok.2.2,format_power,show (6 : Shape α).value v=6 from rfl] <;> omega

/-- Representative within the unary pointer interval, using only bounded
capped powers and the two endpoints computed by delimiter heads. -/
def repExpr (W p j : Shape α) :=
  let q := div j W
  let l := q.log2
  let lanes := power (q+1) l
  let period := W*lanes
  let r := W*sub q lanes+l
  let start := p+1
  let a := period*div start period+r
  whenLE W j (whenLE start a a (a+period)) p

theorem rep_expr (W p j : Shape α) (v : α → Nat) :
    (repExpr W p j).value v=representative (W.value v) (p.value v) (j.value v) := by
  let q := j.value v/W.value v
  have cap : 2^q.log2≤q+1 := by
    by_cases h : q=0
    · simp [h]
    · exact Nat.le_succ_of_le (Nat.log2_self_le h)
  by_cases large : W.value v≤j.value v <;>
    simp [repExpr,representative,large,show j.value v<W.value v ↔ ¬W.value v≤j.value v by omega,
      firstResidue,span,residue,level,←show q=j.value v/W.value v from rfl,cappedPower,cap]

/-- Nonnegative value-coordinate product after division. -/
theorem weighted_expr (b E m off value : Shape α) (v : α → Nat) (z : GridFloat) (k : Key)
    (fmt : E.value v=limit (b.value v))
    (wt : (⟨(m.value v : Int),off.value v⟩ : GridFloat)=BoundaryAttention.normalizedWeight (b.value v) (k.score (b.value v)) z)
    (proj : value.value v=k.value) :
    (PositionAttention.Local.truncateExpr b (m*value) off E).value v=BoundaryAttention.weighted (b.value v) z k := by
  rw [PositionAttention.Local.truncate_expr_correct _ _ _ _ _ fmt,PositionAttention.compact_correct,
    BoundaryAttention.weighted,←wt,Shape.value_mul,proj]
  simp [FloatAddition.encode,Int.mul_right_comm]

/-- Every fixed formula here has one halting logarithmic-space field machine
on polynomially bounded input registers. -/
theorem field_machine (e : Shape (Fin k)) : ∃ K, ∀ N (v : Fin k → Nat),
    (∀ i, v i≤fieldBound N) → FieldRun e v (e.value v) (K*(N.log2+2)) :=
  PositionAttention.Local.local_program e field_poly

#print axioms key_expr
#print axioms rep_expr
#print axioms weighted_expr
end Threshold.Prefix.PointerPrograms
