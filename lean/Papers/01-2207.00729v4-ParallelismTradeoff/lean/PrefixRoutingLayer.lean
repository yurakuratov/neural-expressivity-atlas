import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixNodeLayout
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixGather

/-! A common reading of all first-layer heads. The activation receives the
length through the normalized position-zero flag. It sees only its residual
symbol, position, arithmetic format and five parallel head outputs. -/
namespace Threshold.Prefix.Routing
open SharedDNF (Word)
open FloatAddition (GridFloat)
open PositionAttention (precision limit positionalHead firstPosition)
open AdviceGrid (normalizedHead unscale normalizedHead_units)

def unitsAt (b : Nat) := unscale (limit b-b)
def lengthValue (b : Nat) (flag : GridFloat) := 2^b/unitsAt b flag

def lengthHead (N b : Nat) := normalizedHead b (List.range N) (fun _ => true) (fun j => decide (j=0))

theorem length_value (N : Nat) : lengthValue (precision N) (lengthHead N (precision N))=N := by
  rw [lengthValue,lengthHead,unitsAt,limit,normalizedHead_units _ _ _ (by simpa using (PositionAttention.precision_bounds N).2.1)]
  rw [List.filter_eq_self.mpr (by simp),List.length_range]
  cases N with
  | zero => simp
  | succ n =>
    have one : (List.range (n+1)).countP (fun j => decide (j=0))=1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [List.range_succ,List.countP_append,ih]; simp
    rw [one,Nat.one_mul,PositionAttention.reciprocal_count (Nat.zero_lt_succ _) (Nat.le_refl _)]

structure RoutingHeads where
  lengthFlag : GridFloat
  inputs : GridFloat
  nodes : GridFloat
  prior : GridFloat
  boundary : GridFloat

def observe (w : List Token) (p : Nat) : RoutingHeads :=
  let b := precision w.length
  let keys := List.range w.length
  ⟨lengthHead w.length b,
   normalizedHead b keys (fun _ => true) (fun j => raw w j==.input),
   normalizedHead b keys (fun _ => true) (fun j => isNode (raw w j)),
   normalizedHead b keys (fun j => decide (j<p)) (fun j => isNode (raw w j)),
   positionalHead b keys (fun j => decide (p+1≤j ∧ raw w j≠.one))⟩

def decodeHeads (b p : Nat) (t : Token) (z : RoutingHeads) : Role × Nat :=
  let N := lengthValue b z.lengthFlag
  let n := unitsAt b z.inputs/(2^b/N)
  let nodes := unitsAt b z.nodes/(2^b/N)
  let rank := unitsAt b z.prior/(2^b/p)
  let stop := N-n
  let field := min stop (firstPosition b N z.boundary)-(p+1)
  let role := if stop≤p then Role.assignment (p-stop) (t==.one) else
    match t with
    | .input => .input rank | .dir dir => .gate rank dir field
    | .arg => .wire (rank-1) field | _ => .skip
  (role,nodes-1)

theorem all_mask (b N : Nat) (v : Nat → Bool) :
    normalizedHead b (List.range N) (fun j => decide (j<N)) v=
    normalizedHead b (List.range N) (fun _ => true) v := by
  have eq {β : Type} (f : Bool → Nat → β) :
      (List.range N).map (fun j => f (decide (j<N)) j)=(List.range N).map (f true) := by
    apply List.map_congr_left
    intro j mem; simp [List.mem_range.mp mem]
  have sums : AdviceGrid.normalizer b (List.range N) (fun j => decide (j<N))=
      AdviceGrid.normalizer b (List.range N) (fun _ => true) := by
    unfold AdviceGrid.normalizer; rw [eq (fun flag _ => AdviceGrid.scoreFloat b flag)]
  unfold normalizedHead; rw [sums]
  dsimp only
  apply congrArg (FloatAddition.iteratedSum _ _)
  apply List.map_congr_left; intro j m; simp [List.mem_range.mp m]

theorem decode_correct (w : List Token) (p : Nat) :
    decodeHeads (precision w.length) p (raw w p) (observe w p)=
      (attentionRole w p,countPrefix w.length w.length (fun j => isNode (raw w j))-1) := by
  simp only [decodeHeads,observe,length_value,attentionRole,countPrefix,unitsAt,nextBoundary,all_mask]
  rfl

#print axioms decode_correct
end Threshold.Prefix.Routing
