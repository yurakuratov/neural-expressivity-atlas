import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PointerMachine

/-! Work-tape executions for the raw score fields and the final threshold
decision of the same two-layer network used in the all-depth theorem. -/
namespace Threshold.Prefix.PointerPrograms
open Threshold.Layout (Shape)
open SharedDNF (Word)
open AdviceGrid.Local (sub div power wholeExpr)
open AdviceGrid (bits FitsFormat)
open PositionAttention (precision limit numberHead)
open Routing
open Routing.Programs (FieldRun fieldBound tokenTag decision decision_spec)
open BoundaryAttention (makeKey)
open FloatAddition (GridFloat)

private abbrev reg (i : Fin k) : Shape (Fin k) := .var i

def keyFormula (f : KeyField) (upper : Bool) := keyExpr f (reg (0 : Fin 8)) (reg 1) (reg 2) (reg 3)
  (reg 4) (reg 5) (reg 6) (reg 7) upper

def keyInputs (w : List Token) (t j : Nat) (bias : Fin 3) (c : Fin 2) : Fin 8 → Nat :=
  fun i => [bits w.length,limit (precision w.length),t,tokenTag (raw w t),j,tokenTag (raw w j),3+bias.val,c.val][i.val]!

def rawKey (w : List Token) (t j : Nat) (bias : Fin 3) (c : Fin 2) (upper : Bool) :=
  let start := PointerSlots.rawRequest w t
  makeKey (bits w.length) (if upper then start+bits w.length else start) (3+bias.val) c.val j (raw w j)

theorem key_machine (f : KeyField) (upper : Bool) : ∃ K, ∀ w t j bias c, t<w.length → j<w.length →
    FieldRun (keyFormula f upper) (keyInputs w t j bias c)
      (keyResult (precision w.length) (rawKey w t j bias c upper) f) (K*(w.length.log2+2)) := by
  obtain ⟨K,execute⟩ := field_machine (keyFormula f upper)
  refine ⟨K,?_⟩
  intro w t j bias c ht hj
  let v := keyInputs w t j bias c
  have value := key_expr f (reg (0 : Fin 8)) (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) (reg 6) (reg 7)
    upper v (w:=w) rfl rfl rfl rfl
  change (keyFormula f upper).value v=keyResult _ (rawKey w t j bias c upper) f at value
  rw [←value]
  apply execute w.length
  intro i
  let ns := [bits w.length,limit (precision w.length),t,tokenTag (raw w t),j,tokenTag (raw w j),3+bias.val,c.val]
  have idx : i.val<ns.length := i.isLt
  change ns[i.val]!≤_
  rw [getElem!_pos ns i.val idx]
  have mem := List.getElem_mem idx
  have small := Routing.Programs.small w.length
  have qt := Routing.Programs.tag_small (raw w t)
  have kt := Routing.Programs.tag_small (raw w j)
  have hw := Nat.log2_le_self w.length
  have bt := bias.isLt
  have pt := c.isLt
  simp only [ns,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h <;> rw [h] <;> unfold bits at * <;> omega

def readoutFormula : Shape (Fin 7) :=
  let b := reg 0
  let E := reg 1
  let N := reg 2
  let rule := wholeExpr E E (reg 4) (reg 3)
  let units := wholeExpr E (sub E b) (reg 6) (reg 5)
  decision rule (div units (div (power E b) N))

def readoutInputs (s : DepthOne.FirstLayer) (q : Cell) : Fin 7 → Nat :=
  let b := precision s.rules.length
  let rule := numberHead b s.rules (hasRule q.finalNode) ruleValue
  let flags := AdviceGrid.normalizedHead b s.flags (fun _ => true) id
  fun i => [b,limit b,s.size,rule.mantissa.toNat,rule.exponentOffset,flags.mantissa.toNat,flags.exponentOffset][i.val]!

theorem readout_value (c : Circuit m (g+1)) (x : Word m) (q : Cell) :
    let w := cvp c x
    let s := DepthOne.first w
    q∈s.rules → readoutFormula.value (readoutInputs s q)=(DepthOne.second s q).toNat := by
  intro w s mem
  let N := w.length
  let b := precision N
  let v := readoutInputs s q
  have size : s.size=N := length_value _
  have len : s.rules.length=N := by simp [s,DepthOne.first,initialCells,N]
  have rules : s.rules=image (roles c++assigned x) g (fun _ => false) := by
    change initialCells (cvp c x)=_
    rw [initial_roles,output_node,routed,raw_layer_correct]
  have out : q.finalNode=g := by rw [rules] at mem; obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem; rfl
  let rule := numberHead b s.rules (hasRule q.finalNode) ruleValue
  let flags := AdviceGrid.normalizedHead b s.flags (fun _ => true) id
  have flen : s.flags.length=N := by simp [s,DepthOne.first,N]
  have desc : AdviceGrid.whole b rule=descriptor x (node c (Fin.last g)) := by
    dsimp only [rule,b]; rw [←len,rules,out]; exact rule_head_value c x (Fin.last g) g _
  have bound := code_fits c x (Fin.last g)
  have cap : AdviceGrid.whole b rule≤limit b := by
    rw [desc]; unfold limit FloatAddition.signedLimit
    rw [show b+2-1=b+1 by omega]
    exact Nat.le_sub_one_of_lt bound
  have scale := Routing.Programs.scale_bound b s.flags (fun _ => true) id
    (by rw [flen]; exact (PositionAttention.precision_bounds N).2.1)
  have ports : v=fun i => [b,limit b,N,rule.mantissa.toNat,rule.exponentOffset,flags.mantissa.toNat,flags.exponentOffset][i.val]! := by
    simp only [v,readoutInputs,len,size,rule,flags,b]
  have fm : (reg (5 : Fin 7)).value v=flags.mantissa.toNat := by rw [ports]; rfl
  have fe : (reg (6 : Fin 7)).value v=flags.exponentOffset := by rw [ports]; rfl
  have bm : (reg (0 : Fin 7)).value v=b := by rw [ports]; rfl
  have em : (reg (1 : Fin 7)).value v=limit b := by rw [ports]; rfl
  have nm : (reg (2 : Fin 7)).value v=N := by rw [ports]; rfl
  have readRule := AdviceGrid.Local.wholeExpr_spec (reg (1 : Fin 7)) (reg 1) (reg 4) (reg 3) v b rule em
    (by rw [ports]; rfl) (by rw [ports]; rfl) (em ▸ cap)
  have readFlags := AdviceGrid.Local.unscaleExpr_spec (reg (1 : Fin 7)) (sub (reg 1) (reg 0)) (reg 6) (reg 5)
    v (limit b-b) flags (by rw [value_sub,em,bm]) fe fm (by rw [em]; exact scale)
  have powerFit := (roundedBit_fits b 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at powerFit
  change 2^b≤limit b at powerFit
  change readoutFormula.value v=(DepthOne.second s q).toNat
  simp only [readoutFormula,decision_spec,readRule,value_div,readFlags,value_power,em,bm,nm,
      SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower,ite_eq_left powerFit]
  simp [DepthOne.second,DepthOne.countFlags,unitsAt,len,size,b,rule,flags]

theorem readout_machine : ∃ K, ∀ {m g} (c : Circuit m (g+1)) (x : Word m) (q : Cell),
    let w := cvp c x
    let s := DepthOne.first w
    q∈s.rules → FieldRun readoutFormula (readoutInputs s q) (DepthOne.second s q).toNat (K*(w.length.log2+2)) := by
  obtain ⟨K,execute⟩ := field_machine readoutFormula
  refine ⟨K,?_⟩
  intro m g c x q w s mem
  let N := w.length
  let b := precision N
  let v := readoutInputs s q
  let rule := numberHead b s.rules (hasRule q.finalNode) ruleValue
  let flags := AdviceGrid.normalizedHead b s.flags (fun _ => true) id
  have size : s.size=N := length_value _
  have len : s.rules.length=N := by simp [s,DepthOne.first,initialCells,N]
  have ports : v=fun i => [b,limit b,N,rule.mantissa.toNat,rule.exponentOffset,flags.mantissa.toNat,flags.exponentOffset][i.val]! := by
    simp only [v,readoutInputs,len,size,rule,flags,b]
  have valid : FitsFormat b rule := FloatAddition.truncate_fits (by omega) _
  have validF : FitsFormat b flags := AdviceGrid.head_fits ..
  have value := readout_value c x q mem
  rw [←value]
  apply execute N
  intro i
  let ns := [b,limit b,N,rule.mantissa.toNat,rule.exponentOffset,flags.mantissa.toNat,flags.exponentOffset]
  have idx : i.val<ns.length := i.isLt
  change v i≤_
  rw [ports]
  change ns[i.val]!≤_
  rw [getElem!_pos ns i.val idx]
  have members := List.getElem_mem idx
  have sm := Routing.Programs.small N
  have sr := Routing.Programs.fields valid
  have sf := Routing.Programs.fields validF
  simp only [ns,List.mem_cons,List.not_mem_nil,or_false] at members
  rcases members with h|h|h|h|h|h|h <;> rw [h] <;> (try dsimp only [b]) <;> omega

#print axioms key_machine
#print axioms readout_machine
end Threshold.Prefix.PointerPrograms
