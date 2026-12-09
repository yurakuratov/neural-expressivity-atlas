import Research.IndexedTracker
import Research.PositionlessAttention

/-! Realize the indexed constructions in the very same full-attention
layer semantics used by the positionless lower bound. The change of
embedding is explicit at the network input. -/
namespace Research.TrackingNetwork
open PositionlessAttention (Head Network)
open IndexedTracker
open Threshold.Prefix
open PositionAttention (precision limit)
open PrefixCounting (decoder inputs)
open FloatAddition (GridFloat)
open TetrahedralGroup (Symbol product)

def indexed (n : Nat) (x : Nat → α) := (List.range n).map (fun i => (i,x i))

structure Plan (α β : Type) where
  heads : List (Head (Nat × α))
  activate : Nat × α → List GridFloat → β

def cutoff (inclusive : Bool) (i : Nat) := if inclusive then i+1 else i

def binary (b : Nat) (inclusive : Bool) (p : α → Bool) : Head (Nat × α) :=
  let score (q k : Nat × α) := decide (k.1 < cutoff inclusive q.1)
  ⟨fun q k => AdviceGrid.scoreFloat b (score q k),
   fun q k total => roundedBit b (AdviceGrid.whole b total) (score q k && p k.2)⟩

theorem binary_eval (n i : Nat) (x : Nat → α) (inc : Bool) (p : α → Bool) :
    let b := precision n
    (binary b inc p).eval (b+2) (limit b) (indexed n x) (i,x i) =
    PrefixCounting.head n (cutoff inc i) (p ∘ x) := by
  simp [binary,Head.eval,indexed,PrefixCounting.head,AdviceGrid.normalizedHead,
    AdviceGrid.normalizer,List.map_map,Function.comp_def,limit]

def compile (b : Nat) : Layer α β → Plan α β
  | .localMap f => ⟨[],fun q _ => f q.2⟩
  | .count inc p => ⟨[binary b inc p],fun q ys =>
      decoder.value (inputs (cutoff inc q.1) b (ys.head?.getD ⟨0,0⟩))⟩
  | .combine f l r =>
    let left := compile b l
    let right := compile b r
    ⟨left.heads++right.heads, fun q ys =>
      f (left.activate q (ys.take left.heads.length))
        (right.activate q (ys.drop left.heads.length))⟩

def Plan.outputs (plan : Plan α β) (b : Nat) (xs : List (Nat × α)) (q : Nat × α) :=
  plan.heads.map (fun h => h.eval (b+2) (limit b) xs q)

theorem compile_correct (l : Layer α β) (n i : Nat) (x : Nat → α) :
    let b := precision n
    let plan := compile b l
    plan.activate (i,x i) (plan.outputs b (indexed n x) (i,x i)) = l.eval n x i := by
  dsimp only
  induction l with
  | localMap => rfl
  | count inc p =>
    simp [compile,Plan.outputs,binary_eval,Layer.eval,PrefixCounting.countAt,cutoff]
  | combine f l r hl hr =>
    simp only [compile,Plan.outputs,List.map_append,Layer.eval]
    rw [←List.length_map (f:=fun h : Head (Nat × _) => h.eval (precision n+2) (limit (precision n)) (indexed n x) (i,x i))
      (as:=(compile (precision n) l).heads)]
    simp only [List.take_left,List.drop_left]
    rw [←hl,←hr]
    rfl

theorem compiled_heads (l : Layer α β) (b : Nat) : (compile b l).heads.length=l.heads := by
  induction l <;> simp_all [compile,Layer.heads]

def realize (l : Layer α β) (n : Nat) : PositionlessAttention.Layer (Nat × α) (Nat × β) :=
  let b := precision n
  let plan := compile b l
  ⟨b+2,limit b,plan.heads,fun q ys => (q.1,plan.activate q ys)⟩

theorem one_layer (l : Layer α β) (n : Nat) (x : Nat → α) :
    (indexed n x).map ((realize l n).atQuery (indexed n x)) =
    indexed n (fun i => l.eval n x i) := by
  unfold indexed
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact congrArg (fun y => (i,y)) (compile_correct l n i x)

def tracker (n : Nat) : Network (Nat × Symbol) (Nat × Symbol) :=
  .layer (.layer (.embed id) (realize firstLayer n)) (realize secondLayer n)

theorem network_A4Z5 (n : Nat) (x : Nat → Symbol) :
    (((tracker n).eval (indexed n x)).map Prod.snd) =
      (List.range n).map (fun i => product ((List.range (i+1)).map x)) := by
  simp only [tracker,Network.eval,List.map_id,one_layer]
  rw [←indexed_A4Z5]
  simp [indexed,List.map_map,Function.comp_def,twoLayers]

theorem network_z60 (n : Nat) (x : Nat → Fin 60) :
    let net := Network.layer (.embed id) (realize z60Layer n)
    ((net.eval (indexed n x)).map Prod.snd) =
      (List.range n).map (fun i => ((List.range (i+1)).map x).foldl (· + ·) 0) := by
  simp only [Network.eval,List.map_id,one_layer]
  rw [←indexed_z60]
  simp [indexed,List.map_map,Function.comp_def]

def countLayer : Layer Bool Nat := .count true id
def parityLayer : Layer Bool Bool := countLayer.map (fun c => decide (c%2=1))

theorem network_counts (n : Nat) (x : Nat → Bool) :
    let net := Network.layer (.embed id) (realize countLayer n)
    ((net.eval (indexed n x)).map Prod.snd) =
      (List.range n).map (fun i => (List.range (i+1)).countP x) := by
  simp only [Network.eval,List.map_id,one_layer]
  simp only [indexed,List.map_map,Function.comp_def]
  apply List.map_congr_left
  exact fun _ h => PrefixCounting.countAt_correct (List.mem_range.mp h) x

theorem network_parity (n : Nat) (x : Nat → Bool) :
    let net := Network.layer (.embed id) (realize parityLayer n)
    ((net.eval (indexed n x)).map Prod.snd) =
      (List.range n).map (fun i => ((List.range (i+1)).map x).foldr Bool.xor false) := by
  simp only [Network.eval,List.map_id,one_layer]
  simp only [indexed,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i h
  change decide (PrefixCounting.countAt n (i+1) x % 2=1) = _
  rw [PrefixCounting.countAt_correct (List.mem_range.mp h),←PrefixCounting.xor_of_count]
  simp [List.countP_map,Function.comp_def]

private theorem last_prefix (f : Nat → α) (n : Nat) :
    (((List.range n).map (fun i => f (i+1))).getLast?).getD (f 0)=f n := by
  cases n with
  | zero => rfl
  | succ i => simp [List.range_succ]

theorem network_final_parity (n : Nat) (x : Nat → Bool) :
    let net := Network.layer (.embed id) (realize parityLayer n)
    (((net.eval (indexed n x)).map Prod.snd).getLast?).getD false =
      ((List.range n).map x).foldr Bool.xor false := by
  dsimp only
  rw [network_parity]
  exact last_prefix (fun k => ((List.range k).map x).foldr Bool.xor false) n

theorem network_final_z60 (n : Nat) (x : Nat → Fin 60) :
    let net := Network.layer (.embed id) (realize z60Layer n)
    (((net.eval (indexed n x)).map Prod.snd).getLast?).getD 0 =
      ((List.range n).map x).foldl (· + ·) 0 := by
  dsimp only
  rw [network_z60]
  exact last_prefix (fun k => ((List.range k).map x).foldl (· + ·) 0) n

theorem network_final_A4Z5 (n : Nat) (x : Nat → Symbol) :
    ((((tracker n).eval (indexed n x)).map Prod.snd).getLast?).getD TetrahedralGroup.unit =
      product ((List.range n).map x) := by
  rw [network_A4Z5]
  exact last_prefix (fun k => product ((List.range k).map x)) n

example : PrefixCounting.run [true,false,true,true] id = [1,1,2,3] := by
  rw [PrefixCounting.prefix_count]
  decide

example : PrefixCounting.parityRun [true,false,true,true] = [true,true,false,true] := by
  rw [PrefixCounting.prefix_parity]
  decide

#print axioms network_final_parity
#print axioms network_final_z60
#print axioms network_final_A4Z5
#print axioms network_counts
#print axioms network_parity
#print axioms network_A4Z5
#print axioms network_z60
end Research.TrackingNetwork
