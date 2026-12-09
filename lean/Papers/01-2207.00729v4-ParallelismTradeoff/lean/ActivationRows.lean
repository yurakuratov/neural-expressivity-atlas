import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TransformerLayerRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LookupBankTape

/-! Absolute addresses of the residual and head inputs of every activation
lookup in the serialized transformer. -/
namespace Threshold.Layout.Activation
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset block_address offset_address)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open ScoreWires (headSpan)

/-- A parallel bank of floating-point sums ends in one gate per output bit,
including at zero magnitude precision. -/
theorem sum_outputs (n s r : Nat) (base : Nat) (wire : Fin (r*(n*width s)) → Nat) :
    let C := (FloatSumCircuit.circuit n s).parallel r
    r*width s ≤ C.size ∧ ∀ u, output C base wire u = base+C.size-r*width s+u.val := by
  unfold FloatSumCircuit.circuit
  split
  · simp [Net.parallel,Net.size,output]
  · simp only [FloatSumCircuit.signedCircuit,FloatSumCircuit.choose,Net.parallel,Net.size,output]
    constructor
    · omega
    · intro u; omega

private theorem seq_tail (a : Net l m) (b : Net m o)
    (tail : ∀ base wire, o ≤ b.size ∧ ∀ u, output b base wire u=base+b.size-o+u.val)
    (base : Nat) (wire : Fin l → Nat) :
    o ≤ (a.seq b).size ∧ ∀ u, output (a.seq b) base wire u=base+(a.seq b).size-o+u.val := by
  obtain ⟨enough,last⟩ := tail (base+a.size) (output a base wire)
  exact ⟨Nat.le_trans enough (Nat.le_add_left ..),fun u => by simpa only [Nat.add_assoc,Net.size] using! last u⟩

theorem row_sum_outputs (n s base : Nat) (wire : Fin ((n*n)*width s) → Nat) :
    let C := SharedDNF.AttentionNormalization.rowSums n s
    n*width s ≤ C.size ∧ ∀ u, output C base wire u=base+C.size-n*width s+u.val :=
  seq_tail _ _ (sum_outputs n s n) base wire

theorem head_outputs (n s : Nat) (op : Arithmetic (width s)) (score : SharedDNF.AttentionHead.Score (width s))
    (base : Nat) (wire : Fin (n*width s) → Nat) :
    n*width s ≤ headSpan n s ∧ ∀ u, output (SharedDNF.AttentionHead.circuit n s op score) base wire u =
      base+headSpan n s-n*width s+u.val := by
  rw [←ScoreWires.head_size op score]
  exact seq_tail _ _ (seq_tail _ _ (row_sum_outputs n s)) base wire

private theorem bundle_output (f : Fin h → Net k m) (uniform : ∀ i, (f i).size=stride)
    (i : Fin h) (b : Fin m) (base : Nat) (wire : Fin k → Nat) :
    output (Net.bundle f) base wire (address i b) = output (f i) (base+i.val*stride) wire b := by
  induction h generalizing base with
  | zero => exact i.elim0
  | succ h ih =>
    revert i
    refine Fin.cases ?_ (fun j => ?_)
    · simp only [Net.bundle,output,Function.comp_apply,block_address,offset_address,Fin.cases_zero,
        Fin.addCases_left,Fin.val_zero,Nat.zero_mul,Nat.add_zero]
    · simp only [Net.bundle,output,Function.comp_apply,block_address,offset_address,Fin.cases_succ,Fin.addCases_right]
      rw [ih _ (fun l => uniform l.succ),uniform,Fin.val_succ,Nat.succ_mul]
      congr 1; omega

/-- The flat lookup port selects a token, then a word, then a bit. Word zero
is the residual. Each subsequent word comes from the end of one head. -/
def source (n p heads start stride port : Nat) :=
  let w := (heads+1)*p
  let tok := port/w
  let arg := port%w
  start+(arg/p)*stride-n*p + (p*tok+arg%p)

private abbrev context (n : Nat) (L : Layer s) (op : Arithmetic (width s)) :=
  Net.fork (Net.wires (id : Fin (n*width s) → _))
    (Net.bundle (fun j => SharedDNF.AttentionHead.circuit n s op (L.score j)))

private theorem context_size (L : Layer s) (op : Arithmetic (width s)) :
    (context n L op).size=L.heads*headSpan n s :=
  (Nat.zero_add _).trans (ScoreWires.bundle_size _ (fun j => ScoreWires.head_size op (L.score j)))

theorem port_source (L : Layer s) (op : Arithmetic (width s)) (start : Nat) (wire : Fin (n*width s) → Nat)
    (prior : ∀ v, wire v=start-n*width s+v.val) (x : Fin (n*((L.heads+1)*width s))) :
    output (context n L op) start wire (Layer.ports n (width s) L.heads (block x) (offset x)) =
      source n (width s) L.heads start (headSpan n s) x.val := by
  let tok := block x
  let arg := offset x
  let bit := offset arg
  let port := address tok bit
  change output (context n L op) start wire (Fin.cases _ _ (block arg)) =
    start+(block arg).val*headSpan n s-n*width s+port.val
  generalize eq : block arg = lane
  revert eq
  refine Fin.cases ?_ (fun j _ => ?_) lane
  · intro _
    simpa only [Fin.cases_zero,context,output,Fin.addCases_left,Function.comp_apply,id_eq,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using prior port
  · simp only [Fin.cases_succ,output,Fin.addCases_right,Net.size,Nat.add_zero]
    rw [bundle_output _ (fun j => ScoreWires.head_size op (L.score j)),(head_outputs n s op (L.score j) _ wire).2,
      Fin.val_succ]
    have plus : (j.val+1)*headSpan n s=j.val*headSpan n s+headSpan n s := Nat.succ_mul ..
    rw [plus,Nat.add_assoc]

abbrev Bank (n : Nat) (L : Layer s) := LookupWires.Bank n L.activation

/-- Lift a gate of the activation lookup to the full stack. Its raw external
ports use the numeric source formula above, and its internal pointers are
already absolute. -/
theorem full_row (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (g : Fin (Bank n L).size) :
    let C := SharedDNF.Transformer.circuit n φ op before
    let start := n*k+1+C.size
    let origin := start+L.heads*headSpan n s
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    ∃ u : Fin full.size, n*k+1+u.val=origin+g.val ∧ netRow full u =
      row (Bank n L) origin (fun x => source n (width s) L.heads start (headSpan n s) x.val) g := by
  let C := SharedDNF.Transformer.circuit n φ op before
  let start := n*k+1+C.size
  let ctx := context n L op
  let wire := output C (n*k+1) Fin.val
  let select := Net.wires (fun x => Layer.ports n (width s) L.heads (block x) (offset x))
  let v := Fin.natAdd ctx.size (Fin.natAdd select.size g)
  let t := Fin.natAdd C.size v
  have enough : C.size ≤ t.val := Nat.le_add_right ..
  obtain ⟨u,num,atRow⟩ := ScoreWires.whole_layer_row (n := n) φ op before L after t enough
  have addr (x) : output select (start+ctx.size) (output ctx start wire) x =
      source n (width s) L.heads start (headSpan n s) x.val :=
    port_source L op start wire (ScoreWires.transformer_tail φ op before (n*k+1) Fin.val).2 x
  have inside : netRow (C.seq (L.circuit n op)) t = row (Bank n L) (start+ctx.size)
      (output select (start+ctx.size) (output ctx start wire)) g := by
    change row (C.seq (L.circuit n op)) _ _ (Fin.natAdd C.size v) = _
    rw [show row (C.seq (L.circuit n op)) _ _ (Fin.natAdd C.size v)=row (L.circuit n op) start wire v from Fin.addCases_right ..]
    rw [show row (L.circuit n op) start wire v=row (select.seq (Bank n L)) (start+ctx.size) (output ctx start wire) (Fin.natAdd select.size g) from Fin.addCases_right ..]
    exact Fin.addCases_right ..
  refine ⟨u,?_,atRow.trans ?_⟩
  · change n*k+1+u.val=start+L.heads*headSpan n s+g.val
    rw [num]; change n*k+1+(C.size+(ctx.size+(0+g.val)))=_
    rw [context_size]; dsimp [start]; omega
  · rw [inside,funext addr,context_size]

#print axioms full_row
end Threshold.Layout.Activation
