import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumOutputRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FormulaGateReader

namespace Threshold.Layout.SumBank
open SharedDNF (Word)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.Transformer (Layer)
open Dimensions (Field Formula fields)
open FormulaReader (Argument Expr Description)
open FloatAccumulator (width)
open ScoreWires (WidthRule headSpan)

def outputDescription (r : WidthRule) : Description :=
  let s := (Dimensions.precision r).map Argument.field
  let span := (Shape.var (.field .length) : Expr) * (Dimensions.stateWidth r).map Argument.field
  let gap := Shape.ifZero (.var .slot) (span+span) span
  ⟨0,1,.ifZero s 0 2,.bin .minus (.var .address) gap⟩

theorem describes (r : WidthRule) (n addr wanted : Nat) :
    FormulaReader.Describes (outputDescription r) n addr wanted (outputRow (r.bits n) (n*width (r.bits n)) addr) := by
  let v := FormulaReader.env n addr wanted
  have dims : v ∘ Argument.field = fields n := rfl
  have s : ((Dimensions.precision r).map Argument.field).value v = r.bits n := by
    rw [Shape.value_map,dims,Dimensions.precision_value]
  have span : ((Shape.var (.field .length) : Expr)*(Dimensions.stateWidth r).map Argument.field).value v = n*width (r.bits n) := by
    rw [Shape.value_mul,Shape.value_map,dims,Dimensions.stateWidth_value]; rfl
  have arity : (outputDescription r).arity.value v = if r.bits n=0 then 0 else 2 := by
    change (if _=0 then 0 else 2)=_; rw [s]
  have source : (outputDescription r).source.value v = addr-(if wanted=0 then n*width (r.bits n)+n*width (r.bits n) else n*width (r.bits n)) := by
    change addr-(if wanted=0 then _ else _) = _
    rw [Shape.value_add,span]
  by_cases h : r.bits n=0
  · rw [outputRow,ite_eq_left h]
    exact ⟨rfl,rfl,arity.trans (ite_eq_left h),fun i => i.elim0⟩
  · rw [outputRow,ite_eq_right h]
    refine ⟨rfl,rfl,arity.trans (ite_eq_right h),?_⟩
    intro j eq; rw [←eq] at source
    change (outputDescription r).source.value v=_
    rw [source]
    by_cases e : j.val=0 <;> simp only [e,ite_true,ite_false]

theorem output_in_stack (stage : Stage) (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (i : Fin L.heads) (bit : Fin (n*width s)) :
    let prior := SharedDNF.Transformer.circuit n φ op before
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    let origin := start stage n s (n*k+1+prior.size+i.val*headSpan n s)
    let addr := origin+((Bank n s).size-n*width s)+bit.val
    ∃ u : Fin full.size, n*k+1+u.val=addr ∧ netRow full u=outputRow s (n*width s) addr ∧
      ∀ wire, output (Bank n s) origin wire bit=addr := by
  let prior := SharedDNF.Transformer.circuit n φ op before
  let origin := start stage n s (n*k+1+prior.size+i.val*headSpan n s)
  obtain ⟨g,loc,gate⟩ := output_gate n s origin (fun x => origin-(n*n)*width s+x.val) bit
  obtain ⟨u,num,whole⟩ := full_row stage φ op before L after i g
  have place : origin+g.val=origin+((Bank n s).size-n*width s)+bit.val := by rw [loc,Nat.add_assoc]
  refine ⟨u,num.trans place,whole.trans (gate.trans (congrArg (outputRow s (n*width s)) place)),?_⟩
  intro wire
  obtain ⟨enough,ports⟩ := Activation.sum_outputs n s n origin wire
  rw [ports]; change origin+(Bank n s).size-n*width s+bit.val=origin+((Bank n s).size-n*width s)+bit.val
  change n*width s ≤ (Bank n s).size at enough; omega

/-- One machine reads the rounding output gates of both sums in all heads
and layers. Its finite program depends only on the precision rule. -/
theorem output_reader (r : WidthRule) (k : Nat) (profile : List Nat) :
    ∃ A, ∀ (xs : List Unit) (stage : Stage)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (i : Fin L.heads) (bit : Fin (xs.length*width (r.bits xs.length))) (wanted : Nat),
      (before++L::after).map Layer.heads=profile → wanted ≤ 2 →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let origin := start stage n s (n*k+1+prior.size+i.val*headSpan n s)
      let addr := origin+((Bank n s).size-n*width s)+bit.val
      ∃ u : Fin full.size, n*k+1+u.val=addr ∧
        FormulaReader.Reads (outputDescription r) xs addr wanted (A*(n.log2+2)+2) (netRow full u) := by
  let cap := Dimensions.prefixEnd r k profile + 2
  obtain ⟨A,reads⟩ := FormulaReader.logspace (outputDescription r) cap
  refine ⟨A,?_⟩
  intro xs stage φ op before L after i bit wanted arch slot
  let n := xs.length
  let s := r.bits n
  let prior := SharedDNF.Transformer.circuit n φ op before
  let origin := start stage n s (n*k+1+prior.size+i.val*headSpan n s)
  let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
  obtain ⟨u,address,whole,_⟩ := output_in_stack (n := n) stage φ op before L after i bit
  have total : cap.value (fields n)=n*k+1+full.size+2 := by
    rw [Shape.value_add,Dimensions.prefix_value,←arch]
    change _+ScoreWires.prefixSize k n s _+2=_
    rw [←ScoreWires.prefix_size (n := n) φ op (before++L::after)]
  refine ⟨u,address,?_⟩
  apply reads
  · rw [←address,total]; have := u.isLt; change _ < full.size at this; omega
  · rw [total]; omega
  · rw [whole]; exact describes ..

#print axioms output_reader
end Threshold.Layout.SumBank
