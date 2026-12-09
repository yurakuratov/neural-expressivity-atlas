import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixFieldPrograms

/-! Binary field widths, bounded local programs and their connection to
the same raw routing layer and synchronous updates used in the CVP proof. -/
namespace Threshold.Prefix.Routing.Programs
open SharedDNF (Word)
open FloatAddition (GridFloat)
open PositionAttention (limit precision numberHead mark)
open AdviceGrid (FitsFormat)
open Threshold.Layout (Shape)
open SharedDNF.UniformDNF.Controller.CounterMachine

def fieldBound (N : Nat) := 64*((N+1)*(N+1))+16
theorem field_poly : Polynomial fieldBound :=
  let plus : Polynomial (fun N => N+1) := .plus .variable (.constant 1)
  .plus (.times (.constant 64) (.times plus plus)) (.constant 16)

theorem small (N : Nat) : N+6≤fieldBound N ∧ precision N≤fieldBound N ∧
    2*limit (precision N)≤fieldBound N := by
  have sq : N+1≤(N+1)*(N+1) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N+1) (show 1≤N+1 by omega)
  have fmt := PositionAttention.limit_polynomial N
  have lg := Nat.log2_le_self N
  unfold fieldBound
  have bits : precision N=2*(N.log2+1)+2 := rfl
  omega

theorem fields (h : FitsFormat (precision N) f) :
    f.mantissa.natAbs≤fieldBound N ∧ f.mantissa.toNat≤fieldBound N ∧ f.exponentOffset≤fieldBound N := by
  have cap := (small N).2.2
  have ⟨m,e⟩ := h
  change f.mantissa.natAbs≤limit (precision N) at m
  change f.exponentOffset≤2*limit (precision N) at e
  omega

private theorem route_bounds (w : List Token) (p : Nat) (hp : p<w.length) :
    let r := route w p
    roleTag r≤6 ∧ address r≤w.length ∧ operand r≤w.length := by
  have rank := List.countP_le_length (l:=w.take p) (p:=isNode)
  have k : ones ((w.drop (p+1)).take (w.length-w.count .input-(p+1)))≤w.length := by
    unfold ones
    have := (List.takeWhile_prefix (l:=(w.drop (p+1)).take (w.length-w.count .input-(p+1))) (· == Token.one)).sublist.length_le
    simp only [List.length_take,List.length_drop] at this; omega
  simp only [List.length_take] at rank
  simp only [route]
  split
  next =>
    cases h : w[p]?.getD .zero with
    | dir d => cases d <;> simp [tag,roleTag,address,operand,k] <;> omega
    | _ => simp [tag,roleTag,address,operand] <;> omega
  next =>
    cases (w[p]?.getD .zero==.one) <;> simp [roleTag,address,operand] <;> omega

theorem head_format (w : List Token) (p : Nat) :
    let b := precision w.length
    let z := observe w p
    FitsFormat b z.lengthFlag ∧ FitsFormat b z.inputs ∧ FitsFormat b z.nodes ∧
      FitsFormat b z.prior ∧ FitsFormat b z.boundary :=
  ⟨AdviceGrid.head_fits ..,AdviceGrid.head_fits ..,AdviceGrid.head_fits ..,
    AdviceGrid.head_fits ..,FloatAddition.truncate_fits (by omega) _⟩

theorem tag_small (t : Token) : tokenTag t≤6 := by
  cases t with
  | dir d => cases d <;> decide
  | _ => decide

theorem routing_inputs (w : List Token) (p : Nat) (ok : p<w.length) (i : Fin 14) :
    inputs (precision w.length) p (raw w p) (observe w p) i≤fieldBound w.length := by
  let b := precision w.length
  let z := observe w p
  let v := inputs b p (raw w p) z
  obtain ⟨l,n,g,r,boundary⟩ := head_format w p
  have h₁ := fields l; have h₂ := fields n; have h₃ := fields g
  have h₄ := fields r; have h₅ := fields boundary
  have smalls := small w.length
  have t := tag_small (raw w p)
  change v i≤_
  let nums := [p,tokenTag (raw w p),b,limit b,z.lengthFlag.mantissa.toNat,z.lengthFlag.exponentOffset,
    z.inputs.mantissa.toNat,z.inputs.exponentOffset,z.nodes.mantissa.toNat,z.nodes.exponentOffset,
    z.prior.mantissa.toNat,z.prior.exponentOffset,z.boundary.mantissa.natAbs,z.boundary.exponentOffset]
  have fit : i.val<nums.length := i.isLt
  change nums[i.val]!≤_
  rw [getElem!_pos nums i.val fit]
  have mem := List.getElem_mem fit
  simp only [nums,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> (try dsimp only [b,z]) <;> omega

/-- A halting physical execution of a particular field program, including
the claimed output and the bound on each binary work tape. -/
def FieldRun (e : Shape (Fin k)) (v : Fin k → Nat) (out bound : Nat) :=
  let block := (AdviceGrid.Local.code e).block
  let entry := (block.asm Fin.succ (0 : Fin (block.size+1))).entry
  ∃ endState : Data (AdviceGrid.Local.registers e),
    endState.regs (AdviceGrid.Local.result e)=out ∧
    Steps (physicalStep block.program) (Within bound)
      (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store (AdviceGrid.Local.initial e v)).atPC entry)) []
      (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store endState).atPC 0)) ∧
    physicalStep block.program (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store endState).atPC 0))=none

theorem routing_machine (f : Field) : ∃ K, ∀ w p, p<w.length →
    let b := precision w.length
    let z := observe w p
    let t := raw w p
    FieldRun (routingFormula f) (inputs b p t z) (outputField (decodeHeads b p t z) f)
      (K*(w.length.log2+2)) := by
  obtain ⟨K,run⟩ := PositionAttention.Local.local_program (routingFormula f) field_poly
  refine ⟨K,?_⟩
  intro w p hp
  dsimp only
  rw [←routing_formula_correct w p f]
  exact run w.length _ (routing_inputs w p hp)

/-- The fields copied to the update stage remain bounded on every round. -/
theorem cell_bounds (w : List Token) (t : Nat) (c : Cell) (h : c ∈ states w t) :
    roleTag c.role≤6 ∧ address c.role≤w.length ∧ operand c.role≤w.length ∧ c.finalNode≤w.length := by
  rw [states_image] at h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hp := List.mem_range.mp hi
  rw [attentionRole_eq _ _ hp]
  have := route_bounds w i hp
  have grade := prefix_value w w.length (Nat.le_refl _) isNode
  rw [List.take_length] at grade
  have top := List.countP_le_length (l:=w) (p:=isNode)
  exact ⟨this.1,this.2.1,this.2.2,by change outputNode w≤_; unfold outputNode; omega⟩

/-- Mask, value and address computations on the actual cells in any round. -/
theorem access_machine (op : Access) : ∃ K, ∀ w t q k j first,
    q ∈ states w t → k ∈ states w t → j≤w.length →
    FieldRun (accessFormula op (.var 8)) (accessInputs q k j first) (accessMeaning q k j first op)
      (K*(w.length.log2+2)) := by
  obtain ⟨K,run⟩ := PositionAttention.Local.local_program (accessFormula op (.var 8)) field_poly
  refine ⟨K,?_⟩
  intro w t q k j first hq hk hj
  rw [←access_formula_correct q k j first op (.var 8) rfl]
  apply run w.length
  have a := cell_bounds w t q hq
  have b := cell_bounds w t k hk
  have cap := (small w.length).1
  have bit (x : Bool) : x.toNat≤1 := by cases x <;> decide
  have sig := bit k.signal
  have fst := bit first
  intro i
  let nums := [roleTag k.role,address k.role,operand k.role,k.signal.toNat,first.toNat,j,
    roleTag q.role,operand q.role,q.finalNode]
  have fit : i.val<nums.length := i.isLt
  change nums[i.val]!≤_
  rw [getElem!_pos nums i.val fit]
  have mem := List.getElem_mem fit
  simp only [nums,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h <;> rw [h] <;> omega

theorem targets_bounded (w : List Token) (t : Nat) (q : Cell) (hq : q ∈ states w t) :
    target q.finalNode q.role≤w.length ∧ q.finalNode≤w.length := by
  obtain ⟨_,_,arg,last⟩ := cell_bounds w t q hq
  exact ⟨by cases h : q.role <;> simp_all [target,operand],last⟩

def flag (cs : List Cell) (j : Nat) :=
  AdviceGrid.normalizedHead (precision cs.length) (mark cs) (fun z => z.1 || hit j z.2) Prod.fst

def rule (cs : List Cell) (j : Nat) := numberHead (precision cs.length) cs (hasRule j) ruleValue

private def updateInputs (cs : List Cell) (j : Nat) : Fin 6 → Nat := fun i =>
  let b := precision cs.length
  let r := rule cs j
  let f := flag cs j
  [b,limit b,r.mantissa.toNat,r.exponentOffset,f.mantissa.toNat,f.exponentOffset][i.val]!

def updateFormula : Shape (Fin 6) := updateExpr (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

theorem update_machine : ∃ K, ∀ {n g} (c : Circuit n g) (x : Word n) (j : Fin g) (last : Nat) (v : Nat → Bool),
    let cs := image (roles c++assigned x) last v
    FieldRun updateFormula (updateInputs cs j.val) (nodeValue x v (node c j)).toNat
      (K*((cvp c x).length.log2+2)) := by
  obtain ⟨K,run⟩ := PositionAttention.Local.local_program updateFormula field_poly
  refine ⟨K,?_⟩
  intro n g c x j last v cs
  let N := cs.length
  let b := precision N
  have len : N=(cvp c x).length := by simp only [N,cs,image,List.length_map,←route_spec c x,List.length_range]
  let r := rule cs j.val
  let f := flag cs j.val
  let args := updateInputs cs j.val
  have fitsR : FitsFormat b r := FloatAddition.truncate_fits (by omega) _
  have fitsF : FitsFormat b f := AdviceGrid.head_fits ..
  have nfit := (PositionAttention.precision_bounds N).2.1
  have flagFit : unitsAt b f≤limit b := by
    apply scale_bound
    have same (xs : List Cell) : (mark xs).length=xs.length := by cases xs <;> simp [mark]
    rw [same]
    exact nfit
  have ruleFit : AdviceGrid.whole b r≤limit b := by
    have rd := rule_head_value c x j last v
    have cap := code_fits c x j
    rw [←len] at cap
    change AdviceGrid.whole b r=_ at rd
    rw [rd]
    simp only [limit,FloatAddition.signedLimit,show b+2-1=b+1 by omega]
    change descriptor x (node c j)<2^(b+1) at cap
    omega
  have val := update_formula_correct (.var (0 : Fin 6)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    args r f rfl rfl rfl rfl rfl ruleFit flagFit
  change updateFormula.value args=(query cs j.val).toNat at val
  rw [←query_correct c x j last v,←len]
  change FieldRun updateFormula args (query cs j.val).toNat _
  rw [←val]
  apply run N args
  have hf := fields fitsF; have hr := fields fitsR; have h := small N
  intro i
  let nums := [b,limit b,r.mantissa.toNat,r.exponentOffset,f.mantissa.toNat,f.exponentOffset]
  have idx : i.val<nums.length := i.isLt
  change nums[i.val]!≤_
  rw [getElem!_pos nums i.val idx]; have mem := List.getElem_mem idx
  simp only [nums,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with t|t|t|t|t|t <;> rw [t] <;> (try dsimp only [b]) <;> omega

#print axioms routing_machine
#print axioms access_machine
#print axioms update_machine
end Threshold.Prefix.Routing.Programs
