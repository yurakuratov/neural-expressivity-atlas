import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PointerActivation

/-! All inputs to the wire activation are raw head results, the embedding,
or the common format. There are 14 routing fields, four reverse-head fields
and 24 window fields. The compiled local machine takes this fixed layout. -/
namespace Threshold.Prefix.PointerPrograms
open Threshold.Layout (Shape)
open Routing
open Routing.Programs (FieldRun fieldBound)
open SharedDNF (Word)
open PointerSlots (previous backHead capacity reverseIndex rawRequest active)
open BoundaryAttention (observeWindow WindowHeads)
open PositionAttention (precision limit firstPosition)
open AdviceGrid (bits)
open AdviceGrid.Local (sub div power)
open FloatAddition (GridFloat)

private def pair (a b : Fin k → α) : Fin (k+k) → α := Fin.addCases a b
private def side (high : Bool) (i : Fin k) : Fin (k+k) := if high then Fin.natAdd k i else Fin.castAdd k i

private theorem lookup (a b : Fin k → α) (h : Bool) (i : Fin k) :
    pair a b (side h i)=(if h then b i else a i) := by cases h <;> simp only [pair,side,Bool.false_eq_true,ite_false,ite_true,Fin.addCases_left,Fin.addCases_right]

private def floatFields (f : GridFloat) (abs : Bool) : Fin 2 → Nat :=
  pair (fun _ : Fin 1 => if abs then f.mantissa.natAbs else f.mantissa.toNat) (fun _ => f.exponentOffset)

private def bankFields (bank : Fin 2 → Fin 3 → GridFloat) : Fin 12 → Nat :=
  let group (c : Fin 2) := pair (fun i => (bank c i).mantissa.toNat) (fun i => (bank c i).exponentOffset)
  pair (group 0) (group 1)

private def sym (arg : Bool) (s : Token) := if arg then s==.arg else s != .one

def activationInputs (w : List Token) (t : Nat) : Fin 42 → Nat :=
  let b := precision w.length
  let z := observeWindow w (rawRequest w t)
  let back (arg : Bool) := floatFields (backHead w t (sym arg)) true
  Fin.addCases (m:=14) (n:=28) (motive:=fun _ => Nat) (Routing.Programs.inputs b t (raw w t) (observe w t))
    (Fin.addCases (m:=4) (n:=24) (motive:=fun _ => Nat) (pair (back false) (back true)) (pair (bankFields z.lower) (bankFields z.upper)))

private def routePort (i : Fin 14) : Fin 42 := Fin.castAdd 28 i
private def backPort (arg exp : Bool) : Shape (Fin 42) :=
  .var (Fin.natAdd 14 (Fin.castAdd 24 (side arg (side exp (0 : Fin 1)))))
private def windowPort (upper : Bool) (c : Fin 2) (i : Fin 3) (exp : Bool) : Shape (Fin 42) :=
  .var (Fin.natAdd 14 (Fin.natAdd 4 (side upper (side (decide (c.val=1)) (side exp i)))))
private def routedExpr (e : Shape (Fin 14)) := e.map routePort

private theorem routed_expr (e : Shape (Fin 14)) (w : List Token) (t : Nat) :
    (routedExpr e).value (activationInputs w t)=
      e.value (Routing.Programs.inputs (precision w.length) t (raw w t) (observe w t)) := by
  rw [routedExpr,Shape.value_map]
  congr 1; funext i; simp [routePort,activationInputs]

private theorem back_port (w : List Token) (t : Nat) (arg exp : Bool) :
    let f := backHead w t (sym arg)
    (backPort arg exp).value (activationInputs w t)=if exp then f.exponentOffset else f.mantissa.natAbs := by
  cases arg <;> cases exp <;> simp only [backPort,activationInputs,Shape.value_var,Fin.addCases_right,Fin.addCases_left,lookup,floatFields,Bool.false_eq_true,ite_true,ite_false]

private theorem window_port (w : List Token) (t : Nat) (upper : Bool) (c : Fin 2) (i : Fin 3) (exp : Bool) :
    let z := observeWindow w (rawRequest w t)
    let f := (if upper then z.upper else z.lower) c i
    (windowPort upper c i exp).value (activationInputs w t)=if exp then f.exponentOffset else f.mantissa.toNat := by
  have casesC : c=0 ∨ c=1 := by
    have rng := c.isLt
    by_cases h : c.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change c.val=1; omega))
  rcases casesC with rfl|rfl <;> cases upper <;> cases exp <;> simp only [windowPort,activationInputs,bankFields,lookup,Shape.value_var,Fin.addCases_right,Bool.false_eq_true,ite_false,ite_true] <;> rfl

private def N := routedExpr Routing.Programs.lengthExpr
private def n := routedExpr (Routing.Programs.countExpr 6 7 Routing.Programs.lengthExpr)
private def b := routedExpr (.var 2)
private def E := routedExpr (.var 3)
private def W := div (sub b 2) 2
private def backExpr (arg : Bool) :=
  let M := sub (power E W) 1
  let j := PositionAttention.Local.indexExpr b E (backPort arg false) (backPort arg true) M
  whenLE M j N (sub (sub M 1) j)

def flagFormula := activeExpr N n W (routedExpr (.var 0)) (routedExpr (Routing.Programs.routingFormula .finalNode))
  (sub (routedExpr (Routing.Programs.countExpr 10 11 (.var 0))) 1)
  (backExpr true) (backExpr false) (routedExpr Routing.Programs.next)
  (sub (windowFields N n E (windowPort false)) (windowFields N n E (windowPort true)))

theorem flag_value (c : Circuit m g) (x : Word m) (t : Nat) :
    let w := cvp c x
    flagFormula.value (activationInputs w t)=(active w m (outputNode w) t).toNat := by
  intro w
  let v := activationInputs w t
  have ⟨ln,inp,_,prior,nx⟩ := Routing.Programs.decoded_values w t
  have len : N.value v=w.length := (routed_expr _ _ _).trans (ln.trans (length_value w.length))
  have ct : n.value v=m := by
    rw [n,routed_expr,inp]
    simpa only [observe,length_value,DepthOne.inputCount,countPrefix,unitsAt,all_mask] using DepthOne.input_count c x
  have pb : b.value v=precision w.length := (routed_expr _ _ _).trans rfl
  have pe : E.value v=limit (precision w.length) := (routed_expr _ _ _).trans rfl
  have width : W.value v=bits w.length := by simp [W,pb,precision,Nat.mul_comm 2]
  have capP : 2^(bits w.length)≤limit (precision w.length) := by
    have h := (roundedBit_fits (precision w.length) 1 true).1
    simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold precision; omega)) h
  have left (arg : Bool) : (backExpr arg).value v=(previous w t (sym arg)).getD w.length := by
    let f := backHead w t (sym arg)
    let M := sub (power E W) 1
    have mc : M.value v=capacity w.length := by simp [M,width,pe,capacity,
      SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower,capP]
    have idx := PositionAttention.Local.index_expr_correct b E (backPort arg false) (backPort arg true) M v
      (by rw [pb,pe])
    rw [back_port,back_port] at idx
    simp only [Bool.false_eq_true,ite_false,ite_true,pb,mc] at idx
    have same : firstPosition (precision w.length) (capacity w.length) ⟨(f.mantissa.natAbs : Int),f.exponentOffset⟩=
        firstPosition (precision w.length) (capacity w.length) f := by
      simp only [firstPosition,Int.natAbs_natCast]
      have z : (f.mantissa.natAbs : Int)=0 ↔ f.mantissa=0 := by omega
      simp only [z]
    rw [same] at idx
    unfold backExpr
    rw [value_le,idx,mc,len,value_sub,value_sub,mc,idx]
    unfold previous
    by_cases h : firstPosition (precision w.length) (capacity w.length) f<capacity w.length
    · simp [h,Nat.not_le.mpr h,f,reverseIndex]
    · simp [h,Nat.le_of_not_gt h,f]
  apply active_expr _ _ _ _ _ _ _ _ _ _ v w m (outputNode w) t len ct width
  · exact (routed_expr _ _ _).trans rfl
  · rw [routed_expr,Routing.Programs.routing_formula_correct,decode_correct]; rfl
  · rw [value_sub,routed_expr,prior]; rfl
  · exact left true
  · exact left false
  · rw [routed_expr,nx]; simp [observe,length_value,nextBoundary]
  · intro present
    let z := observeWindow w (rawRequest w t)
    have lay := BoundaryAttention.cvp_layout c x
    have long : 2≤w.length := by have := lay.1; change 2*m≤w.length at this; omega
    have bank (u : Bool) : (windowFields N n E (windowPort u)).value v=
        BoundaryAttention.collect w.length m (if u then z.upper else z.lower) := by
      have spec := window_fields N n E (windowPort u) v (if u then z.upper else z.lower)
      rw [len,ct] at spec
      apply spec
      · intro parity i; exact ⟨window_port w t u parity i false,window_port w t u parity i true⟩
      · intro parity; rw [pe]
        cases u <;> exact selected_fits w lay long _ parity
    rw [value_sub,bank,bank]; rfl

private theorem cases_bound (a : Fin k → Nat) (b : Fin m → Nat) (bound : Nat)
    (ha : ∀ i, a i≤bound) (hb : ∀ i, b i≤bound) :
    ∀ i, Fin.addCases (motive:=fun _ => Nat) a b i≤bound := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [Fin.addCases_left] using ha i
  | right i => simpa only [Fin.addCases_right] using hb i

theorem activation_bounded (w : List Token) (t : Nat) (ht : t<w.length) :
    ∀ i, activationInputs w t i≤fieldBound w.length := by
  let N := w.length
  let b := precision N
  have reverse (arg : Bool) : AdviceGrid.FitsFormat b (backHead w t (sym arg)) :=
    FloatAddition.truncate_fits (by omega) _
  have back (arg : Bool) : ∀ i, floatFields (backHead w t (sym arg)) true i≤fieldBound N := by
    have h := Routing.Programs.fields (reverse arg)
    exact cases_bound (k:=1) (m:=1) _ _ _ (fun _ => h.1) (fun _ => h.2.2)
  have bank (z : Fin 2 → Fin 3 → GridFloat) (hz : ∀ c j, AdviceGrid.FitsFormat b (z c j)) :
      ∀ i, bankFields z i≤fieldBound N := by
    have group (c : Fin 2) := cases_bound (fun i => (z c i).mantissa.toNat) (fun i => (z c i).exponentOffset)
      (fieldBound N) (fun i => (Routing.Programs.fields (hz c i)).2.1)
      (fun i => (Routing.Programs.fields (hz c i)).2.2)
    exact cases_bound _ _ _ (group 0) (group 1)
  exact cases_bound _ _ _ (Routing.Programs.routing_inputs w t ht)
    (cases_bound _ _ _ (cases_bound _ _ _ (back false) (back true)) (cases_bound _ _ _
      (bank _ (fun _ _ => FloatAddition.truncate_fits (by omega) _))
      (bank _ (fun _ _ => FloatAddition.truncate_fits (by omega) _))))

theorem flag_machine : ∃ K, ∀ {m g} (c : Circuit m g) (x : Word m) (t : Nat), t<(cvp c x).length →
    let w := cvp c x
    FieldRun flagFormula (activationInputs w t) (active w m (outputNode w) t).toNat (K*(w.length.log2+2)) := by
  obtain ⟨K,execute⟩ := field_machine flagFormula
  refine ⟨K,?_⟩
  intro m g c x t ht w
  rw [←flag_value c x t]
  exact execute w.length _ (activation_bounded w t ht)

#print axioms flag_machine
#print axioms flag_value
end Threshold.Prefix.PointerPrograms
