import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderProjectionRows

/-! Space bound for the prepared carry-flag and candidate-digit readers in
the two integer adders of each floating-point sum. -/
namespace Threshold.Layout.Adder.Projection
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF (Word)
open FloatAccumulator (width magnitudeWidth)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open ScoreWires (headSpan WidthRule)

theorem origin_end (g : Gate n w) (base : Nat) :
    g.origin base+totals n*totals n ≤ base+tailOffset n w := by
  let P := totals n*totals n
  have ct : g.copy<n ∧ g.col<w := by cases g <;> exact ⟨Fin.isLt _,Fin.isLt _⟩
  have term : P*g.col+P≤w*P := by
    rw [←Nat.mul_succ,Nat.mul_comm w P]; exact Nat.mul_le_mul_left P ct.2
  have copy : (w*P)*g.copy+w*P≤n*(w*P) := by
    rw [←Nat.mul_succ,Nat.mul_comm n (w*P)]; exact Nat.mul_le_mul_left _ ct.1
  change base+pairsOffset n w+(w*P)*g.copy+P*g.col+P≤base+(pairsOffset n w+n*(w*P))
  omega

def envelope (r : WidthRule) (k : Nat) (heads : List Nat) : Dimensions.Formula :=
  let B : Dimensions.Formula := (.var .power)*2
  let M : Dimensions.Formula := (.var .length)*B+1
  Dimensions.prefixEnd r k heads+M+B+Dimensions.accumulatorWidth r+(.var .logarithm)+M*M+3

theorem envelope_bound (r : WidthRule) (k : Nat) (heads : List Nat) (n : Nat) :
    (Dimensions.prefixEnd r k heads).value (Dimensions.fields n)+totals n+2^radixBits n+
      (magnitudeWidth n (r.bits n)+1)+n.log2+totals n*totals n+3≤(envelope r k heads).bound (n+1) := by
  let w := magnitudeWidth n (r.bits n)+1
  let E := envelope r k heads
  let N := fun n => E.bound (n+1)
  have high := E.value_le (Dimensions.fields_bound (n := n))
  simp only [E,envelope,Shape.value_add,Shape.value_mul,Shape.value_var,Dimensions.accumulatorWidth_value] at high
  have radix : Dimensions.fields n .power*2=2^radixBits n := (Nat.pow_succ ..).symm
  let B := Dimensions.fields n .power*2
  let m := n*B+1
  change (Dimensions.prefixEnd r k heads).value (Dimensions.fields n)+m+B+w+n.log2+m*m+3≤N n at high
  dsimp only [m,B] at high
  rw [radix] at high
  change (Dimensions.prefixEnd r k heads).value (Dimensions.fields n)+totals n+2^radixBits n+w+n.log2+totals n*totals n+3≤N n at high
  exact high

/-- The same two finite instruction tables serve all lengths, heads, layers
and signs. The caller supplies the decoded parameters and pair-bank origin. -/
theorem prepared_projections (r : WidthRule) (k : Nat) (heads : List Nat) :
    ∃ A, ∀ (n : Nat) (stage : SumBank.Stage) (neg : Bool)
      (φ : Word k → Nat → Word (width (r.bits n))) (op : Arithmetic (width (r.bits n)))
      (before : List (Layer (r.bits n))) (L : Layer (r.bits n)) (after : List (Layer (r.bits n)))
      (head : Fin L.heads) (g : Gate n (magnitudeWidth n (r.bits n)+1)) (xs : List Unit) (wanted : Nat),
      (before++L::after).map Layer.heads=heads → r.bits n≠0 → wanted≤totals n*totals n →
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let body := SumBank.start stage n (r.bits n) (n*k+1+prior.size+head.val*headSpan n (r.bits n))
      let base := start neg n (r.bits n) body
      let prog := reader g.kind
      let init := initial g.kind xs (totals n) (2^radixBits n) g.col g.bit g.bias wanted (g.origin base)
      ∃ u : Fin full.size, n*k+1+u.val=base+tailOffset n (magnitudeWidth n (r.bits n)+1)+g.index ∧
        ∃ out, Steps (physicalStep prog.tableProgram) (Within (A*(n.log2+2)+2))
          (encode (init.atPC (prog.table Fin.succ 0).entry)) [] (encode ((Assign.store out).atPC 0)) ∧
          physicalStep prog.tableProgram (encode ((Assign.store out).atPC 0))=none ∧ reports (kind := g.kind) out (netRow full u) wanted := by
  let E := envelope r k heads
  let N := fun n => E.bound (n+1)
  let cap := fun n => N n+(formula .flag).bound (N n)+(formula .digit).bound (N n)
  have pn : Polynomial N := E.bound_poly (.plus .variable (.constant 1))
  have pc : Polynomial cap := .plus (.plus pn ((formula .flag).bound_poly pn)) ((formula .digit).bound_poly pn)
  obtain ⟨A,cells⟩ := pc.log_bound
  refine ⟨A,?_⟩
  intro n stage neg φ op before L after head g xs wanted arch pos slot full prior body base prog init
  let w := magnitudeWidth n (r.bits n)+1
  obtain ⟨u,loc,actual⟩ := full_projection stage neg pos φ op before L after head g
  change n*k+1+u.val=base+tailOffset n w+g.index at loc
  have valid : n*k+1+u.val < (Dimensions.prefixEnd r k heads).value (Dimensions.fields n) := by
    rw [Dimensions.prefix_value,←arch,←ScoreWires.prefix_size (n := n) φ op (before++L::after)]
    exact Nat.add_lt_add_left u.isLt _
  have high := envelope_bound r k heads n
  change (Dimensions.prefixEnd r k heads).value (Dimensions.fields n)+totals n+2^radixBits n+w+n.log2+totals n*totals n+3≤N n at high
  have coords : g.col<w ∧ g.bit<radixBits n ∧ g.bias≤1 := by
    cases g with
    | flag inc c t => exact ⟨t.isLt,Nat.zero_lt_succ _,inc.toNat_le⟩
    | digit inc c t b => exact ⟨t.isLt,b.isLt,inc.toNat_le⟩
  have last := origin_end g base
  have hb : totals n+2^radixBits n+g.col+g.bit+g.bias≤N n := by unfold radixBits at coords; omega
  have endN : (Dimensions.prefixEnd r k heads).value (Dimensions.fields n)≤N n := by
    apply Nat.le_trans _ high
    simp only [Nat.add_assoc]; exact Nat.le_add_right ..
  have below := Nat.le_trans (Nat.le_of_lt valid) endN
  rw [loc] at below
  have spaceN := Nat.le_trans last (Nat.le_trans (Nat.le_add_right _ g.index) below)
  have slots : totals n*totals n+1≤N n := Nat.le_trans (Nat.add_le_add (Nat.le_add_left ..) (by decide : 1≤3)) high
  obtain ⟨out,run,ok⟩ := read_spec g.kind xs (totals n) (2^radixBits n) g.col g.bit g.bias wanted (g.origin base) (N n)
    hb spaceN (Nat.le_trans (Nat.succ_le_succ slot) slots)
  have room : N n+(formula g.kind).bound (N n)≤cap n := by cases g.kind <;> dsimp only [cap] <;> omega
  obtain ⟨go,halt⟩ := compiled_run (run.mono room)
  refine ⟨u,loc,out,?_,?_,actual ▸ ok⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact go.mono (fun _ bounded i => Nat.le_trans (bounded i) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

#print axioms prepared_projections
end Threshold.Layout.Adder.Projection
