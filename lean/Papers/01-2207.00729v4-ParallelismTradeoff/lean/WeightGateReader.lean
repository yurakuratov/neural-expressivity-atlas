import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.WeightRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.RoutedLookupReader

namespace Threshold.Layout.Weight
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open LocalLookup (Answers)
open Dimensions (Formula fields stateWidth prefixEnd headSize sumSize)
open RoutedLookup (PortField)
open ScoreWires (WidthRule headSpan)
open FloatAccumulator (width)

private def wiring : Shape PortField :=
  let n : Shape PortField := .var (.saved 0)
  let p : Shape PortField := .var (.saved 1)
  let prior : Shape PortField := .var (.saved 2)
  let scoreEnd : Shape PortField := .var (.saved 3)
  let normalEnd : Shape PortField := .var (.saved 4)
  let x : Shape PortField := .var .raw
  let pair := Shape.bin .quotient x (p+(p+p))
  let arg := Shape.bin .remainder x (p+(p+p))
  let score := Shape.bin .minus scoreEnd (n*n*p) + (p*pair+arg)
  let norm := Shape.bin .minus normalEnd (n*p) + (p*Shape.bin .quotient pair n+Shape.bin .minus arg p)
  let state := Shape.bin .minus prior (n*p) + (p*Shape.bin .remainder pair n+Shape.bin .minus (Shape.bin .minus arg p) p)
  .ifZero (.bin .minus p arg) (.ifZero (.bin .minus (p+p) arg) state norm) score

private def scoreCount (r : WidthRule) : Formula :=
  let n : Formula := .var .length
  let p := stateWidth r
  n*n*((p+p)+(Dimensions.rows r).pow 2+p)

private theorem score_value (r : WidthRule) (n : Nat) :
    (scoreCount r).value (fields n)=scoreSize n (width (r.bits n)) := by
  simp only [scoreCount,scoreSize,Shape.value_add,Shape.value_mul,Shape.value_pow,Shape.value_var,fields,
    Dimensions.stateWidth_value,Dimensions.rows_value,←Nat.pow_mul,Nat.mul_two]

def layout (r : WidthRule) (k : Nat) (hs : List Nat) (head : Nat) : RoutedLookup.Layout :=
  let n : Formula := .var .length
  let p := stateWidth r
  let prior := prefixEnd r k hs
  let scoreEnd := prior+Shape.lit head * headSize r+scoreCount r
  let normalEnd := scoreEnd+n*sumSize r
  { copies := n*n, bits := p+(p+p), outputs := p, origin := normalEnd,
    aux := fun j => match j.val with | 0 => n | 1 => p | 2 => prior | 3 => scoreEnd | _ => normalEnd,
    wire := wiring }

def rows (r : WidthRule) := (Dimensions.rows r).pow 3

theorem origin_value (r : WidthRule) (k : Nat) (hs : List Nat) (head n : Nat) :
    let s := r.bits n
    let prior := n*k+1+ScoreWires.prefixSize k n s hs
    (layout r k hs head).origin.value (fields n) =
      prior+head*headSpan n s+scoreSize n (width s)+n*(FloatSumCircuit.circuit n s).size := by
  simp only [layout,Shape.value_add,Shape.value_mul,Shape.value_var,Shape.value_lit,fields,Dimensions.prefix_value,
    Dimensions.head_value,score_value,Dimensions.sum_value]

theorem wire_value (r : WidthRule) (k : Nat) (hs : List Nat) (head n : Nat)
    (x : Fin ((n*n)*(width (r.bits n)+(width (r.bits n)+width (r.bits n))))) :
    let s := r.bits n
    let prior := n*k+1+ScoreWires.prefixSize k n s hs
    let scoreEnd := prior+head*headSpan n s+scoreSize n (width s)
    RoutedLookup.wire (layout r k hs head) n x =
      source n (width s) prior scoreEnd (scoreEnd+n*(FloatSumCircuit.circuit n s).size) x.val := by
  let p := width (r.bits n)
  let prior := n*k+1+ScoreWires.prefixSize k n (r.bits n) hs
  let scoreEnd := prior+head*headSpan n (r.bits n)+scoreSize n p
  let normalEnd := scoreEnd+n*(FloatSumCircuit.circuit n (r.bits n)).size
  let v := RoutedLookup.portValue (layout r k hs head) n x.val
  have v0 : v (.saved 0)=n := rfl
  have v1 : v (.saved 1)=p := rfl
  have v2 : v (.saved 2)=prior := Dimensions.prefix_value ..
  have v3 : v (.saved 3)=scoreEnd := by
    change (prefixEnd r k hs+Shape.lit head * headSize r+scoreCount r).value (fields n)=_
    simp only [Shape.value_add,Shape.value_mul,Shape.value_lit,Dimensions.prefix_value,Dimensions.head_value,score_value]
    rfl
  have v4 : v (.saved 4)=normalEnd := origin_value ..
  change wiring.value v=source n p prior scoreEnd normalEnd x.val
  simp only [wiring,source,Shape.value,v0,v1,v2,v3,v4,
    show v .raw=x.val from rfl]
  let lane := x.val%(p+(p+p))
  change (if p-lane=0 then (if p+p-lane=0 then _ else _) else _) =
    (if lane<p then _ else if lane<p+p then _ else _)
  simp only [Nat.sub_eq_zero_iff_le,←Nat.not_lt,ite_not]
  rfl

theorem weight_reader (r : WidthRule) (k : Nat) (hs : List Nat) (head L : Nat)
    (δ : LocalLookup.Program Q) (entry : Fin Q) :
    ∃ A, ∀ (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (i : Fin layer.heads) (g : Fin (Bank xs.length op).size) (wanted : Nat),
      before.map Layer.heads=hs → i.val=head →
      let n := xs.length
      let s := r.bits n
      let p := width s
      wanted ≤ lookupArity (p+(p+p)) →
      (∀ w, Answers δ (L*((p+(p+p))+1)) entry w (List.ofFn (SharedDNF.AttentionHead.weight op w))) →
      let C := SharedDNF.Transformer.circuit n φ op before
      let scoreEnd := n*k+1+C.size+i.val*headSpan n s+scoreSize n p
      let origin := scoreEnd+n*(FloatSumCircuit.circuit n s).size
      let full := SharedDNF.Transformer.circuit n φ op (before++layer::after)
      ∃ u : Fin full.size, n*k+1+u.val=origin+g.val ∧
        RoutedLookup.Reads (layout r k hs head) δ entry xs (origin+g.val) wanted (A*(n.log2+2)+2) (netRow full u) := by
  let b := layout r k hs head
  obtain ⟨A,bound⟩ := (RoutedLookup.budget_poly b (rows r) L Q).log_bound
  refine ⟨A,?_⟩
  intro xs φ op before layer after i g wanted profile idx
  dsimp only
  intro ord computes
  let n := xs.length
  let s := r.bits n
  let p := width s
  let prior := n*k+1+(SharedDNF.Transformer.circuit n φ op before).size
  have start : n*k+1+ScoreWires.prefixSize k n s hs=prior := by rw [←profile,←ScoreWires.prefix_size φ op]
  let scoreEnd := prior+i.val*headSpan n s+scoreSize n p
  let origin := scoreEnd+n*(FloatSumCircuit.circuit n s).size
  have endAddr : b.origin.value (fields n)=origin := by rw [origin_value,start,←idx]
  have nr : (rows r).value (fields n)=2^(p+(p+p)) := by
    rw [rows,Shape.value_pow,Dimensions.rows_value,←Nat.pow_mul]; congr 1; change p*3=p+(p+p); omega
  obtain ⟨u,num,gate⟩ := full_row (n := n) φ op before layer after i g
  obtain ⟨z,run,_,read⟩ := RoutedLookup.reader_run b (rows r) L δ entry xs (SharedDNF.AttentionHead.weight op) g wanted rfl rfl rfl nr ord computes
  have wires (x : Fin ((n*n)*(p+(p+p)))) : RoutedLookup.wire b n x = source n p prior scoreEnd origin x.val := by
    rw [wire_value,start,←idx]
  have ans := RoutedLookup.to_tapes (b := b) (δ := δ) (entry := entry) (xs := xs)
    (address := b.origin.value (fields n)+g.val) (wanted := wanted) run (Nat.add_le_add_right (bound n) 2) read
  change RoutedLookup.Reads b δ entry xs (b.origin.value (fields n)+g.val) wanted _ (row _ _ _ g) at ans
  rw [funext wires,endAddr,←gate] at ans
  exact ⟨u,num,ans⟩

#print axioms weight_reader
end Threshold.Layout.Weight
