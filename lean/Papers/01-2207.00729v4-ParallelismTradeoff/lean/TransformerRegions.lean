import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.GlobalGateRouting
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WeightRows

/-! A static dispatch table for a fixed architecture. Each head contributes
four consecutive stages, with each sum divided at its final output bank. -/
namespace Threshold.Layout.Regions
open ScoreWires (WidthRule headSpan)
open Dimensions (Formula fields stateWidth sumSize)
open FloatAccumulator (width)
open SharedDNF.Transformer (Layer)

inductive HeadPart where | score | normalizerBody | normalizerOutput | weight | weightedBody | weightedOutput
  deriving Repr, DecidableEq
inductive Region where
  | inputs | anchor | embedding
  | head (layer index : Nat) (part : HeadPart)
  | activation (layer heads : Nat)
  deriving Repr, DecidableEq

def size (r : WidthRule) (k : Nat) (region : Region) : Formula :=
  let n : Formula := .var .length
  let p := stateWidth r
  match region with
  | .inputs => n * .lit k
  | .anchor => 1
  | .embedding => n*(.lit (k+2^k)+p)
  | .head _ _ .score => n*n*((p+p)+(Dimensions.rows r).pow 2+p)
  | .head _ _ .weight => n*n*((p+(p+p))+(Dimensions.rows r).pow 3+p)
  | .head _ _ .normalizerBody | .head _ _ .weightedBody => .bin .minus (n*sumSize r) (n*p)
  | .head _ _ .normalizerOutput | .head _ _ .weightedOutput => n*p
  | .activation _ h => n*(.lit (h+1)*p+(Dimensions.rows r).pow (h+1)+p)

def parts (l i : Nat) : List Region :=
  [.head l i .score,.head l i .normalizerBody,.head l i .normalizerOutput,
   .head l i .weight,.head l i .weightedBody,.head l i .weightedOutput]
def heads (l i : Nat) : Nat → List Region
  | 0 => []
  | h+1 => parts l i ++ heads l (i+1) h
def layers (l : Nat) : List Nat → List Region
  | [] => []
  | h::tl => heads l 0 h ++ .activation l h :: layers (l+1) tl

def table (hs : List Nat) : List Region := [.inputs,.anchor,.embedding] ++ layers 0 hs

def span (r : WidthRule) (k n : Nat) (xs : List Region) :=
  Dimensions.Routing.span n (xs.map (size r k))

theorem span_append : span r k n (a++b)=span r k n a+span r k n b := by
  induction a with
  | nil => simp [span,Dimensions.Routing.span]
  | cons j tl ih =>
    change _ + span r k n (tl++b) = (_+span r k n tl)+span r k n b
    rw [ih,Nat.add_assoc]

theorem span_cons : span r k n (a::b)=(size r k a).value (fields n)+span r k n b := rfl

private theorem body_fit (n s : Nat) : n*width s ≤ n*(FloatSumCircuit.circuit n s).size := by
  have enough := (Activation.sum_outputs n s n 0 (fun _ => 0)).1
  rwa [(Net.parallel_cost ..).1] at enough

theorem stage_width (r : WidthRule) (n k l i : Nat) (part : HeadPart) :
    let s := r.bits n
    let p := width s
    (size r k (.head l i part)).value (fields n)=match part with
      | .score => Weight.scoreSize n p
      | .normalizerBody | .weightedBody => n*(FloatSumCircuit.circuit n s).size-n*p
      | .normalizerOutput | .weightedOutput => n*p
      | .weight => n*n*((p+(p+p))+2^(p+(p+p))+p) := by
  have cube : width (r.bits n)*3=width (r.bits n)+(width (r.bits n)+width (r.bits n)) := by omega
  cases part <;> simp only [size,Shape.value_add,Shape.value_mul,Shape.value_pow,Shape.value_var,fields,
    Dimensions.stateWidth_value,Dimensions.rows_value,←Nat.pow_mul,Nat.mul_two,cube,
    Weight.scoreSize] <;> (change n*(sumSize r).value (fields n)-n*width (r.bits n)=_; rw [Dimensions.sum_value])

theorem parts_span (r : WidthRule) (k n l i : Nat) : span r k n (parts l i)=headSpan n (r.bits n) := by
  simp only [parts,span_cons,stage_width,headSpan,Weight.scoreSize,show span r k n []=0 from rfl]
  have := body_fit n (r.bits n)
  omega

theorem heads_span (r : WidthRule) (k n l i h : Nat) : span r k n (heads l i h)=h*headSpan n (r.bits n) := by
  induction h generalizing i with
  | zero => simp [heads,span,Dimensions.Routing.span]
  | succ h ih => rw [heads,span_append,parts_span,ih,Nat.succ_mul,Nat.add_comm]

theorem layers_span (r : WidthRule) (k n l : Nat) (hs : List Nat) :
    span r k n (layers l hs)=(hs.map (ScoreWires.layerSize n (r.bits n))).sum := by
  induction hs generalizing l with
  | nil => rfl
  | cons h tl ih =>
    rw [layers,span_append,heads_span,span_cons,ih]
    simp only [size,Shape.value_add,Shape.value_mul,Shape.value_pow,Shape.value_var,Shape.value_lit,fields,
      Dimensions.stateWidth_value,Dimensions.rows_value,List.map_cons,List.sum_cons,ScoreWires.layerSize,
      ←Nat.pow_mul]
    rw [Nat.mul_comm (width (r.bits n)) (h+1)]; omega

theorem table_span (r : WidthRule) (k n : Nat) (hs : List Nat) :
    span r k n (table hs)=n*k+1+ScoreWires.prefixSize k n (r.bits n) hs := by
  rw [table,span_append,layers_span]
  change (n*k+(1+(n*((k+2^k)+width (r.bits n))+0)))+_=_
  unfold ScoreWires.prefixSize; omega

theorem covers_circuit (r : WidthRule) (k n : Nat)
    (φ : SharedDNF.Word k → Nat → SharedDNF.Word (width (r.bits n)))
    (op : SharedDNF.AttentionHead.Arithmetic (width (r.bits n))) (ls : List (Layer (r.bits n))) :
    span r k n (table (ls.map Layer.heads))=n*k+1+(SharedDNF.Transformer.circuit n φ op ls).size := by
  rw [table_span,ScoreWires.prefix_size]

private theorem heads_add (l i x y : Nat) : heads l i (x+y)=heads l i x ++ heads l (i+x) y := by
  induction x generalizing i with
  | zero => simp [heads]
  | succ x ih => rw [Nat.succ_add,heads,heads,ih,List.append_assoc]; simp [Nat.add_comm,Nat.add_left_comm]

private theorem layers_append (l : Nat) (a b : List Nat) :
    layers l (a++b)=layers l a++layers (l+a.length) b := by
  induction a generalizing l with
  | nil => simp [layers]
  | cons h tl ih => simp only [List.cons_append,layers,ih,List.append_assoc,List.length_cons,Nat.add_assoc,
      Nat.add_comm 1 tl.length]

private def earlier : HeadPart → List HeadPart
  | .score => []
  | .normalizerBody => [.score]
  | .normalizerOutput => [.score,.normalizerBody]
  | .weight => [.score,.normalizerBody,.normalizerOutput]
  | .weightedBody => [.score,.normalizerBody,.normalizerOutput,.weight]
  | .weightedOutput => [.score,.normalizerBody,.normalizerOutput,.weight,.weightedBody]

private def later : HeadPart → List HeadPart
  | .score => [.normalizerBody,.normalizerOutput,.weight,.weightedBody,.weightedOutput]
  | .normalizerBody => [.normalizerOutput,.weight,.weightedBody,.weightedOutput]
  | .normalizerOutput => [.weight,.weightedBody,.weightedOutput]
  | .weight => [.weightedBody,.weightedOutput]
  | .weightedBody => [.weightedOutput]
  | .weightedOutput => []

def offset (part : HeadPart) (n s : Nat) :=
  let p := width s
  let score := Weight.scoreSize n p
  let norm := n*(FloatSumCircuit.circuit n s).size
  let weight := n*n*((p+(p+p))+2^(p+(p+p))+p)
  match part with
  | .score => 0
  | .normalizerBody => score
  | .normalizerOutput => score+(norm-n*p)
  | .weight => score+norm
  | .weightedBody => score+norm+weight
  | .weightedOutput => score+norm+weight+(norm-n*p)

/-- The static table entry for any head stage starts at the corresponding
absolute address in its layer. Includes zero-width stages. -/
theorem head_interval (r : WidthRule) (k n : Nat) (before : List Nat) (h : Nat)
    (after : List Nat) (i : Fin h) (part : HeadPart) :
    ∃ a b, table (before++h::after)=a++Region.head before.length i.val part::b ∧
      span r k n a=n*k+1+ScoreWires.prefixSize k n (r.bits n) before+i.val*headSpan n (r.bits n)+offset part n (r.bits n) := by
  let l := before.length
  let early := (earlier part).map (Region.head l i.val)
  let late := (later part).map (Region.head l i.val)
  have split : parts l i.val=early++Region.head l i.val part::late := by cases part <;> rfl
  have remain : heads l 0 h=heads l 0 i.val++parts l i.val++heads l (i.val+1) (h-i.val-1) := by
    have count : h=i.val+((h-i.val-1)+1) := by have := i.isLt; omega
    conv => lhs; rw [count,heads_add,heads]
    simp [List.append_assoc]
  refine ⟨table before++heads l 0 i.val++early,late++heads l (i.val+1) (h-i.val-1)++(.activation l h::layers (l+1) after),?_,?_⟩
  · unfold table; rw [layers_append]
    simp only [Nat.zero_add,layers,←show l=before.length from rfl,remain,split,List.append_assoc,List.cons_append]
  · rw [span_append,span_append,table_span,heads_span]
    have := body_fit n (r.bits n)
    cases part <;> simp only [early,earlier,List.map_nil,List.map_cons,span_cons,offset,stage_width,
      show span r k n []=0 from rfl,Nat.add_zero] <;> omega

theorem activation_interval (r : WidthRule) (k n : Nat) (before : List Nat) (h : Nat) (after : List Nat) :
    ∃ a b, table (before++h::after)=a++Region.activation before.length h::b ∧
      span r k n a=n*k+1+ScoreWires.prefixSize k n (r.bits n) before+h*headSpan n (r.bits n) := by
  refine ⟨table before++heads before.length 0 h,layers (before.length+1) after,?_,?_⟩
  · simp [table,layers_append,layers,List.append_assoc]
  · rw [span_append,table_span,heads_span]

#print axioms covers_circuit
#print axioms head_interval
end Threshold.Layout.Regions
