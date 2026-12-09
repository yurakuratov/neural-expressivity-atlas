import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ActivationRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.RoutedLookupReader

namespace Threshold.Layout.Activation
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open LocalLookup (Answers)
open Dimensions (Formula stateWidth prefixEnd headSize fields)
open RoutedLookup (PortField)
open ScoreWires (WidthRule headSpan)
open FloatAccumulator (width)

private def wiring (heads : Nat) : Shape PortField :=
  let n : Shape PortField := .var (.saved 0)
  let p : Shape PortField := .var (.saved 1)
  let start : Shape PortField := .var (.saved 2)
  let stride : Shape PortField := .var (.saved 3)
  let x : Shape PortField := .var .raw
  let w := Shape.lit (heads+1)*p
  let tok := Shape.bin .quotient x w
  let arg := Shape.bin .remainder x w
  let head := Shape.bin .quotient arg p
  let bit := Shape.bin .remainder arg p
  Shape.bin .minus (start+head*stride) (n*p) + (p*tok+bit)

def layout (r : WidthRule) (k : Nat) (hs : List Nat) (heads : Nat) : RoutedLookup.Layout :=
  let n : Formula := .var .length
  let p := stateWidth r
  let start := prefixEnd r k hs
  let stride := headSize r
  { copies := n, bits := Shape.lit (heads+1)*p, outputs := p, origin := start+Shape.lit heads*stride,
    aux := fun j => match j.val with | 0 => n | 1 => p | 2 => start | 3 => stride | _ => 0,
    wire := wiring heads }

def rows (r : WidthRule) (heads : Nat) := (Dimensions.rows r).pow (heads+1)

theorem origin_value (r : WidthRule) (k : Nat) (hs : List Nat) (heads n : Nat) :
    (layout r k hs heads).origin.value (fields n) =
      n*k+1+ScoreWires.prefixSize k n (r.bits n) hs+heads*headSpan n (r.bits n) := by
  simp only [layout,Shape.value_add,Shape.value_mul,Shape.value_lit,Dimensions.prefix_value,Dimensions.head_value]

theorem wire_value (r : WidthRule) (k : Nat) (hs : List Nat) (heads n : Nat)
    (x : Fin (n*((heads+1)*width (r.bits n)))) :
    RoutedLookup.wire (layout r k hs heads) n x =
      source n (width (r.bits n)) heads (n*k+1+ScoreWires.prefixSize k n (r.bits n) hs) (headSpan n (r.bits n)) x.val := by
  change source n ((stateWidth r).value (fields n)) heads ((prefixEnd r k hs).value (fields n))
    ((headSize r).value (fields n)) x.val = _
  rw [Dimensions.stateWidth_value, Dimensions.prefix_value, Dimensions.head_value]

/-- A fixed reader for an activation bank after the specified architecture
prefix. The source addresses and thresholds refer to the complete transformer. -/
theorem activation_reader (r : WidthRule) (k : Nat) (hs : List Nat) (heads L : Nat)
    (δ : LocalLookup.Program Q) (entry : Fin Q) :
    ∃ A, ∀ (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (g : Fin (Bank xs.length layer).size) (wanted : Nat),
      before.map Layer.heads=hs → layer.heads=heads → wanted ≤ lookupArity ((layer.heads+1)*width (r.bits xs.length)) →
      (∀ w, Answers δ (L*((layer.heads+1)*width (r.bits xs.length)+1)) entry w (List.ofFn (layer.activation w))) →
      let n := xs.length
      let C := SharedDNF.Transformer.circuit n φ op before
      let origin := n*k+1+C.size+heads*headSpan n (r.bits n)
      let full := SharedDNF.Transformer.circuit n φ op (before++layer::after)
      ∃ u : Fin full.size, n*k+1+u.val=origin+g.val ∧
        RoutedLookup.Reads (layout r k hs heads) δ entry xs (origin+g.val) wanted (A*(n.log2+2)+2) (netRow full u) := by
  let b := layout r k hs heads
  obtain ⟨A,bound⟩ := (RoutedLookup.budget_poly b (rows r heads) L Q).log_bound
  refine ⟨A,?_⟩
  intro xs φ op before layer after g wanted profile count ord computes
  let n := xs.length
  let s := r.bits n
  let p := width s
  let base := n*k+1+(SharedDNF.Transformer.circuit n φ op before).size
  have start : n*k+1+ScoreWires.prefixSize k n s hs=base := by rw [←profile,←ScoreWires.prefix_size φ op]
  have endAddr : b.origin.value (fields n)=base+layer.heads*headSpan n s := by rw [origin_value,start,count]
  have bits : b.bits.value (fields n)=(layer.heads+1)*p := by rw [count]; rfl
  have nr : (rows r heads).value (fields n)=2^((layer.heads+1)*p) := by
    rw [count,rows,Shape.value_pow,Dimensions.rows_value,←Nat.pow_mul,Nat.mul_comm (width (r.bits n))]
  obtain ⟨u,num,gate⟩ := full_row (n := n) φ op before layer after g
  obtain ⟨z,run,_,read⟩ := RoutedLookup.reader_run b (rows r heads) L δ entry xs layer.activation g wanted rfl bits rfl nr ord computes
  have wires (x : Fin (n*((layer.heads+1)*p))) : RoutedLookup.wire b n x =
      source n p layer.heads base (headSpan n s) x.val := by
    subst heads; rw [wire_value,start]
  have ans := RoutedLookup.to_tapes (b := b) (δ := δ) (entry := entry) (xs := xs) (address := b.origin.value (fields n)+g.val) (wanted := wanted) run (Nat.add_le_add_right (bound n) 2) read
  change RoutedLookup.Reads b δ entry xs (b.origin.value (fields n)+g.val) wanted _ (row _ _ _ g) at ans
  rw [funext wires,endAddr,←gate] at ans
  have addressEq := congrArg (fun h => base+h*headSpan n s+g.val) count
  refine ⟨u,num.trans addressEq,?_⟩
  change RoutedLookup.Reads b δ entry xs (base+heads*headSpan n s+g.val) wanted _ _
  rw [←addressEq]
  exact ans

#print axioms activation_reader
end Threshold.Layout.Activation
