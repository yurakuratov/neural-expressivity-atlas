import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SumCoverage
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedIntegerAdder

/-! A single unary length and absolute-address reader for every gate of the
normalizing or weighted sum in an arbitrary head of the transformer. -/
namespace Threshold.Layout
open FloatAccumulator (width magnitudeWidth)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.UniformDNF.Controller.CounterMachine (Block)
open ScoreWires (WidthRule headSpan)
open Dimensions (ScoreMachine fields)
open Regions (Region)
open ContributionRows (branchBase gateAddr)
open ContributionRows.Literals (bodyPart regionStart)
open FormulaReader (Describes env)

theorem LocalBanks.Reads.mono {r k hs reserve prog xs addr wanted A B row}
    (h : LocalBanks.Reads (reserve := reserve) r k hs prog xs addr wanted A row) (le : A≤B) :
    LocalBanks.Reads (reserve := reserve) r k hs prog xs addr wanted B row := by
  obtain ⟨out,path,halt,go,ok⟩ := h
  exact ⟨out,path.mono (fun _ fit i => Nat.le_trans (fit i)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 2)),halt,go.mono le,ok⟩

namespace SumBank
open Adder (completeDescription)
open Adder.Projection (machine reserve)

/-- The space constant and physical program are fixed before the unary
length, layer, head, sum stage, gate address and incoming-wire ordinal. -/
theorem dispatched_sum (r : WidthRule) (k : Nat) (hs : List Nat)
    (embedding : ScoreMachine) (δ : LocalBanks.Stage → ScoreMachine) :
    let d := completeDescription r k hs
    ∃ A, ∀ (other : Region → Block (Adder.Projection.registers r k hs d)) (xs : List Unit) (stage : Stage)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (before : List (Layer (r.bits xs.length))) (L : Layer (r.bits xs.length)) (after : List (Layer (r.bits xs.length)))
      (head : Fin L.heads), (before++L::after).map Layer.heads=hs →
      let n := xs.length
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := start stage n s (n*k+1+prior.size+head.val*headSpan n s)
      ∀ u : Fin full.size, let a := n*k+1+u.val
      base≤a → a<base+(Bank n s).size → ∀ wanted≤(netRow full u).arity,
        LocalBanks.Reads (reserve := reserve r d) r k hs (machine r k hs d embedding δ other) xs a wanted A (netRow full u) := by
  intro d
  let cap := Dimensions.stateWidth r+Dimensions.accumulatorWidth r+2
  obtain ⟨F,formula⟩ := Adder.Projection.dispatched_gate r k hs d cap
  obtain ⟨I,integer⟩ := Adder.dispatched_integer_adder r k hs
  obtain ⟨_,B,T,earlier⟩ := LocalBanks.earlier_regions r k hs embedding δ 0 (reserve r d)
  refine ⟨F+I+B+T,?_⟩
  intro other xs stage φ op before L after head arch n s full prior base u a lo hi wanted slot
  let p := width s
  let w := magnitudeWidth n s+1
  let prog := machine r k hs d embedding δ other
  obtain ⟨_,contribution,terminal⟩ := earlier (Adder.Projection.handler r k hs d other)
  have same (v : Fin full.size) {x : Nat} (loc : n*k+1+v.val=x) (eq : x=a) : v=u :=
    Fin.ext (Nat.add_left_cancel (loc.trans eq))
  have accept (C x : Nat) (v : Fin full.size) (eq : x=a) (loc : n*k+1+v.val=x) (bound : C≤F+I+B+T)
      (ok : LocalBanks.Reads (reserve := reserve r d) r k hs prog xs x wanted C (netRow full v)) :
      LocalBanks.Reads (reserve := reserve r d) r k hs prog xs a wanted (F+I+B+T) (netRow full u) :=
    eq ▸ same v loc eq ▸ ok.mono bound
  by_cases inside : a<base+((Bank n s).size-n*p)
  case neg =>
    let b : Fin (n*p) := ⟨a-(base+((Bank n s).size-n*p)),by omega⟩
    have eq : base+((Bank n s).size-n*p)+b.val=a := by dsimp only [b]; omega
    obtain ⟨z,hz,rz⟩ := output_gate n s base (fun x => base-(n*n)*p+x.val) b
    obtain ⟨v,hv,rv⟩ := full_row stage φ op before L after head z
    have hv' : base+z.val=a := by rw [hz,←Nat.add_assoc]; exact eq
    have rowEq := same v hv hv' ▸ rv.trans rz
    have bound : wanted≤2 := by
      rw [rowEq] at slot
      by_cases zero : s=0 <;> simp only [outputRow,zero,ite_true,ite_false] at slot <;> omega
    obtain ⟨v,loc,ok⟩ := terminal xs stage φ op before L after head b wanted arch bound
    exact accept T _ v eq loc (by omega) ok
  obtain ⟨pos,g,hg⟩ := interior_cover n s base a lo inside
  by_cases ad : ∃ (neg : Bool) (j : AdderOrdinal n s), a=Adder.start neg n s base+j.val
  · obtain ⟨neg,j,eq⟩ := ad
    obtain ⟨v,loc,run⟩ := integer embedding δ other xs stage neg φ op before L after head arch pos j
    exact accept I _ v eq.symm loc (by omega) (run wanted (same v loc eq.symm ▸ slot))
  by_cases hit : ∃ (neg : Bool) (c t : Fin n) (b : Fin w), a=gateAddr (branchBase neg n s base) n p w c t b
  · obtain ⟨neg,c,t,b,eq⟩ := hit
    obtain ⟨v,loc,rowEq⟩ := ContributionRows.full_row stage neg pos φ op before L after head c t b
    have actual := same v loc eq.symm ▸ rowEq
    have bound : wanted≤2^p := by rw [actual] at slot; exact Nat.le_trans slot (scan_registers ..).1
    obtain ⟨v,loc,ok⟩ := contribution xs stage neg φ op before L after head c t b wanted arch pos bound
    exact accept B _ v eq.symm loc (by omega) ok
  let e := Region.head before.length head.val (bodyPart stage)
  obtain ⟨pre,post,split,origin,size⟩ := ContributionRows.Literals.body_region r k n hs stage φ op before L after head arch
  have body : a<base+(n*(FloatSumCircuit.circuit n s).size-n*p) := by
    rwa [Bank,(Net.parallel_cost ..).1] at inside
  have org := (ContributionRows.Literals.regionStart_value r k n a wanted hs pre post e split
    (origin ▸ lo) (origin ▸ (size ▸ body))).trans origin
  have capEq : cap.value (fields n)=p+w+2 := by
    simp only [cap,Shape.value_add,Dimensions.stateWidth_value,Dimensions.accumulatorWidth_value]; rfl
  have call (arity : (netRow full u).arity≤p+w+2) (desc : Describes (Truncation.combined r k hs) n a wanted (netRow full u)) :=
    (formula embedding δ other xs stage φ op before L after head wanted arch pos u lo body
      (capEq ▸ Nat.le_trans slot arity) hit (fun _ => Adder.describes_outside r k hs n base a wanted _ org ad desc)).mono
      (show F≤F+I+B+T by omega)
  have target (t : SumSelection.Target n p) (eq : t.addr base=a) := by
    have atGate := Truncation.previous r k hs n base wanted t _ (eq ▸ org)
      (SumSelection.describes_target r k n base wanted hs t (eq ▸ org))
    exact eq ▸ atGate
  cases g with
  | selector g =>
    obtain ⟨v,loc,rv⟩ := SumSelection.full_row stage pos φ op before L after head g
    have actual := same v loc hg ▸ rv
    apply call
    · rw [actual]; cases g <;> simp only [SumSelection.spec] <;> omega
    · rw [actual]; exact target (.selector g) hg
  | branch neg g =>
    cases g with
    | adder j => exact False.elim (ad ⟨neg,j,hg.symm⟩)
    | contribution c t b => exact False.elim (hit ⟨neg,c,t,b,hg.symm⟩)
    | literal g =>
      obtain ⟨v,loc,rv⟩ := ContributionRows.full_literal_row stage neg pos φ op before L after head g
      have actual := same v loc hg ▸ rv
      apply call
      · rw [actual]; cases g <;> simp only [ContributionRows.LiteralGate.spec] <;> omega
      · rw [actual]; exact target (.literal neg g) hg
    | truncation g =>
      obtain ⟨v,loc,rv⟩ := Truncation.full_row stage neg pos φ op before L after head g
      have actual := same v loc hg ▸ rv
      apply call
      · rw [actual]; exact Nat.le_trans (Truncation.arity_le ..) (by omega)
      · change Truncation.start neg n s base+g.index=a at hg
        rw [actual]; exact hg ▸ Truncation.hits r _ _ n base wanted neg g (hg ▸ org)

#print axioms dispatched_sum
end SumBank
end Threshold.Layout
