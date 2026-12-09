import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PointerHits
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixEvaluator

/-! Evaluate a depth-one threshold circuit on its original serialization.
The first layer produces a gate description and a wire flag at each token.
The second reads the output rule and counts the true flags in parallel. -/
namespace Threshold.Prefix.DepthOne
open SharedDNF (Word)
open Routing
open PointerSlots (active wanted inputBit)
open PositionAttention (precision numberHead)

def inputCount (w : List Token) :=
  countPrefix w.length w.length (fun j => raw w j==.input)

theorem input_count (c : Circuit n g) (x : Word n) : inputCount (cvp c x)=n := by
  have noInputs : (assignment x).count .input=0 := by
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
    cases b : x j <;> simp [b] at hj
  rw [inputCount,prefix_value _ _ (Nat.le_refl _) (· == .input),List.take_length,
    ←List.count_eq_countP,cvp,List.count_append,(code_props c).2.1,noInputs,Nat.add_zero]

private theorem at_role (c : Circuit n g) (x : Word n) (p last j : Nat) :
    let w := cvp c x
    let r := attentionRole w p
    hit j ⟨r,last,inputBit x (target last r),inputBit x last⟩=wanted c x j p := by
  intro w r
  have cnt : countPrefix w.length w.length (fun k => raw w k==.input)=n := input_count c x
  dsimp only [r,attentionRole,wanted]
  rw [cnt]
  by_cases boundary : w.length-n≤p
  · simp [boundary,hit,PointerSlots.stop,Nat.not_lt.mpr boundary,w]
  · have before := Nat.lt_of_not_ge boundary
    cases tok : raw w p <;>
      simp [boundary,before,hit,target,PointerSlots.stop,PointerSlots.owner,PointerSlots.source,tok,w] at *

theorem wire_count (c : Circuit n g) (x : Word n) (out : Nat) :
    let w := cvp c x
    (List.range w.length).countP (active w n out)=
      (image (roles c++assigned x) out (inputBit x)).countP (hit out) := by
  intro w
  rw [PointerSlots.counts_match c x out,←raw_layer_correct c x,image,List.countP_map,List.countP_map]
  apply List.countP_congr
  intro p _
  exact (at_role c x p out out) ▸ Iff.rfl

theorem primary_value (c : Circuit n g) (x : Word n) (j : Fin g) (h : levels c j=0) :
    inputBit x j.val=eval c x j := by
  induction c with
  | inputs => simp [inputBit,j.isLt,eval]
  | snoc c a legal ih =>
    induction j using Fin.lastCases with
    | last => simp [levels,appendValue,GateLevel] at h
    | cast i =>
      simp only [levels,eval,appendValue,Fin.lastCases_castSucc] at h ⊢
      exact ih i h

theorem depth_one_node (c : Circuit n g) (x : Word n) (j : Fin g) (h : levels c j≤1) :
    nodeValue x (inputBit x) (node c j)=eval c x j := by
  have spec := node_spec c x j
  cases e : node c j with
  | input i => simp only [e] at spec; exact spec.1.symm
  | gate a =>
    simp only [e] at spec
    have agree : a.inputs.countP (fun k => inputBit x k.val)=a.inputs.countP (eval c x) := by
      apply List.countP_congr
      intro k mem
      have dep := level_ge _ (List.mem_map_of_mem (f:=levels c) mem)
      have depth := spec.2
      unfold GateLevel at depth
      rw [primary_value c x k (by omega)]
    simp only [spec.1,nodeValue,Gate.eval,agree]

/-- Two synchronous fields per position and a length broadcast. -/
structure FirstLayer where
  rules : List Cell
  flags : List Bool
  size : Nat

def first (w : List Token) : FirstLayer :=
  ⟨initialCells w,(List.range w.length).map (active w (inputCount w) (outputNode w)),
   lengthValue (precision w.length) (lengthHead w.length (precision w.length))⟩

def countFlags (N : Nat) (flags : List Bool) :=
  let b := precision N
  unitsAt b (AdviceGrid.normalizedHead b flags (fun _ => true) id)/(2^b/N)

theorem count_flags (flags : List Bool) :
    countFlags flags.length flags=flags.countP id := by
  simp only [countFlags,unitsAt,PositionAttention.limit]; rw [AdviceGrid.normalizedHead_units _ _ _
      (PositionAttention.precision_bounds _).2.1,List.filter_eq_self.mpr (by simp)]
  cases flags with
  | nil => simp
  | cons a xs =>
    exact Nat.mul_div_cancel _ (Nat.div_pos (Nat.le_of_lt (PositionAttention.precision_bounds _).2.1)
      (Nat.zero_lt_succ _))

def second (s : FirstLayer) (q : Cell) :=
  let b := precision s.rules.length
  decideNode (AdviceGrid.whole b (numberHead b s.rules (hasRule q.finalNode) ruleValue))
    (countFlags s.size s.flags)

def run (w : List Token) : Option Bool :=
  let s := first w
  (s.rules.map (second s)).getLast?

theorem solves : SolvesCVP 1 run := by
  intro n g c x depth
  let w := cvp c x
  let rs := roles c++assigned x
  let s := first w
  have rules : s.rules=image rs g (fun _ => false) := by
    change initialCells w=_
    rw [initial_roles,output_node,routed,raw_layer_correct]
  have count : countFlags s.size s.flags=(image rs g (inputBit x)).countP (hit g) := by
    dsimp only [s,first]
    rw [length_value,input_count,output_node]
    have len : ((List.range w.length).map (active w n g)).length=w.length := by simp
    rw [show countFlags w.length ((List.range w.length).map (active w n g))=_ from len ▸ count_flags ((List.range w.length).map (active w n g)),List.countP_map]
    exact wire_count c x g
  have every (q : Cell) (hq : q∈s.rules) : second s q=eval c x (Fin.last g) := by
    rw [rules] at hq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
    rw [second,count,rules]
    change decideNode (AdviceGrid.whole _ (numberHead _ _ (hasRule (Fin.last g).val) _)) _=_
    rw [rule_head_value c x (Fin.last g) g (fun _ => false)]
    exact (decide_count c x (Fin.last g) g (inputBit x)).trans (depth_one_node c x _ depth)
  have nonempty : s.rules≠[] := by
    intro nil
    have len := congrArg List.length nil
    have num := node_count c x
    have bound := List.countP_le_length (p:=isNode) (l:=cvp c x)
    change (initialCells (cvp c x)).length=0 at len
    simp only [initialCells,List.length_map,List.length_range] at len
    omega
  change (s.rules.map (second s)).getLast?=_
  rw [List.getLast?_map]
  cases last : s.rules.getLast? with
  | none => exact False.elim (nonempty (List.getLast?_eq_none_iff.mp last))
  | some q => exact congrArg some (every q (List.mem_of_getLast? last))

#print axioms wire_count
#print axioms solves
end Threshold.Prefix.DepthOne
