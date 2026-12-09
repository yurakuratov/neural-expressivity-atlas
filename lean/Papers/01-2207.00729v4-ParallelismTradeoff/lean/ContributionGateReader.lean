import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionScan
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryDimensions

/-! Read the metadata and absolute source addresses of contribution lookup
OR gates, given the precision, column, ordinal and first term address. -/
namespace Threshold.Layout.ContributionRows
open FloatAccumulator (width magnitudeWidth contributionBit)
open FloatAccumulator.Contribution (params scanProgram scan_run budget)
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)

def initial (xs : List Unit) (s col wanted origin : Nat) : Data 41 :=
  let counters := CounterSelection.registers (params xs s col) 0 0 0 (wanted+1)
  Assign.store ((((Assign.store counters).push 0).push (2^width s)).push origin)

private def collect : Assign.Code 36 := [
  Assign.set 6 (.reg 4), .assign (.arith .plus) 7 (.reg 0) (.reg 5),
  Assign.set 8 (.const 0), Assign.set 9 (.const 1)].foldr .seq .skip

def reader (negate : Bool) : Block 41 :=
  ((scanProgram negate).lift.rename Assign.reg).seq collect.block

def reports (out : Data 36) (gate : Row) (wanted : Nat) :=
  out.regs 8=(match gate.direction with | .atLeast => 0 | .atMost => 1) ∧
  out.regs 9=gate.cutoff ∧ out.regs 6=gate.arity ∧
  ∀ j : Fin gate.arity, j.val=wanted → out.regs 7=gate.source j

theorem read_spec (negate : Bool) (xs : List Unit) (s col wanted origin : Nat)
    (want : wanted+1 ≤ M) (addr : origin+2^width s ≤ M) (hc : col ≤ M) (hs : s ≤ M)
    (room : ∀ r<2^width s, budget negate r s col ≤ M) :
    ∃ out, Exec M (reader negate) (initial xs s col wanted origin) [] (Assign.store out) ∧
      reports out (spec negate s col origin) wanted := by
  let keep := fun r => contributionBit negate (SharedDNF.wordAt (width s) r) col
  let lim := 2^width s
  let tally := scan keep wanted lim
  let mid := (((Assign.store (CounterSelection.state (params xs s col) keep wanted lim)).push 0).push 0).push origin
  have cap : lim ≤ M := Nat.le_trans (Nat.le_add_left ..) addr
  have org : origin ≤ M := Nat.le_trans (Nat.le_add_right ..) addr
  have run := (scan_run negate xs s col wanted want cap hc hs room).push org
  have fit : mid.Fits M := run.finish
  have count : mid.regs 4=tally.hits := rfl
  have pick : mid.regs 5=tally.selected := rfl
  have src : mid.regs 0=origin := rfl
  have ⟨_,selected⟩ := scan_registers keep wanted lim
  have finalAddr : origin+tally.selected ≤ M := Nat.le_trans (Nat.add_le_add_left selected origin) addr
  have safe : collect.Safe mid M := by
    simp +decide [collect,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,
      Assign.Operation.value,SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,
      LookupWires.reg_write]
    exact ⟨fit 4,⟨fit 0,fit 5,by rwa [src,pick]⟩,by omega⟩
  refine ⟨collect.eval mid,(Assign.store_run run).seq (collect.run mid fit safe).1,?_⟩
  simp only [reports,spec,Row.selected]
  simp +decide only [collect,List.foldr,Assign.set,Assign.Code.eval,Assign.Operation.value,
    SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write,
    ite_eq_left,ite_eq_right,count,pick,src,true_and]
  constructor
  · exact (scan_hits keep wanted lim).trans (scan_hits keep 0 lim).symm
  · intro j hj; rw [hj]; rfl

def envelope (r : ScoreWires.WidthRule) (k : Nat) (heads : List Nat) : Dimensions.Formula :=
  Dimensions.prefixEnd r k heads + 6*Dimensions.rows r + 5*Dimensions.precision r + .var .length + 12

theorem terms_before_output (copy tok : Fin n) (w p base col : Nat) :
    firstTerm base n p copy tok + 2^p ≤ gateAddr base n p w copy tok col := by
  let rows := 2^p
  have tokenEnd : rows*tok.val+rows ≤ rows*n := by
    rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ tok.isLt
  rw [Nat.mul_comm rows n] at tokenEnd
  have copyEnd : (n*rows)*copy.val+n*rows ≤ n*(n*rows) := by
    rw [←Nat.mul_succ,Nat.mul_comm n (n*rows)]
    exact Nat.mul_le_mul_left _ copy.isLt
  unfold firstTerm gateAddr
  dsimp only [rows] at tokenEnd copyEnd
  omega

/-- One polynomial envelope bounds coordinates and every candidate in a scan. -/
theorem numeric_bounds (r : ScoreWires.WidthRule) (k : Nat) (heads : List Nat) (n addr wanted : Nat)
    (col : Fin (magnitudeWidth n (r.bits n)+1))
    (valid : addr < (Dimensions.prefixEnd r k heads).value (Dimensions.fields n))
    (slot : wanted ≤ 2^width (r.bits n)) :
    let s := r.bits n
    let N := (envelope r k heads).bound (n+1)
    n+1 ≤ N ∧ addr ≤ N ∧ wanted+1 ≤ N ∧ col.val ≤ N ∧ s ≤ N ∧
      ∀ t<2^width s, FloatAccumulator.Contribution.scale t s col ≤ N := by
  let s := r.bits n
  have high := (envelope r k heads).value_le (Dimensions.fields_bound (n := n))
  simp only [envelope,Shape.value_add,Shape.value_mul,Shape.value_var,
    Dimensions.rows_value,Dimensions.precision_value,Dimensions.fields] at high
  change (Dimensions.prefixEnd r k heads).value (Dimensions.fields n)+6*2^width s+5*s+n+12 ≤
    (envelope r k heads).bound (n+1) at high
  have pow : 2^(s+1) ≤ 2^width s := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have smallPow : 2^s ≤ 2^(s+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hc := col.isLt
  change col.val < s + 2*(2^s-1)+(n.log2+1)+1 at hc
  have logLE := Nat.log2_le_self n
  change wanted ≤ 2^width s at slot
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ s ≤ _ ∧ ∀ t<2^width s, _ ≤ _
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro t ht; change t+col.val+(s+s+2)+2^(s+1)+2 ≤ _; omega

/-- At logarithmic precision the prepared reader uses logarithmic workspace
in sequence length throughout the entire scan, for a fixed architecture. -/
theorem contribution_reader_logspace (r : ScoreWires.WidthRule) (k : Nat) (heads : List Nat) (negate : Bool) :
    ∃ A, ∀ (n : Nat) (stage : SumBank.Stage)
      (φ : Word k → Nat → Word (width (r.bits n))) (op : Arithmetic (width (r.bits n)))
      (before : List (Layer (r.bits n))) (L : Layer (r.bits n)) (after : List (Layer (r.bits n)))
      (head : Fin L.heads) (copy tok : Fin n) (col : Fin (magnitudeWidth n (r.bits n)+1))
      (xs : List Unit) (wanted : Nat),
      (before++L::after).map Layer.heads=heads → r.bits n≠0 → wanted ≤ 2^width (r.bits n) →
      let s := r.bits n
      let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
      let prior := SharedDNF.Transformer.circuit n φ op before
      let base := SumBank.start stage n s (n*k+1+prior.size+head.val*ScoreWires.headSpan n s)
      let loc := branchBase negate n s base
      let origin := firstTerm loc n (width s) copy tok
      let prog := reader negate
      ∃ u : Fin full.size, n*k+1+u.val=gateAddr loc n (width s) (magnitudeWidth n s+1) copy tok col ∧
        ∃ out, Steps (physicalStep prog.tableProgram) (Within (A*(n.log2+2)+2))
          (encode ((initial xs s col wanted origin).atPC (prog.table Fin.succ 0).entry)) []
          (encode ((Assign.store out).atPC 0)) ∧
          physicalStep prog.tableProgram (encode ((Assign.store out).atPC 0))=none ∧
          reports out (netRow full u) wanted := by
  let cap := envelope r k heads
  let N := fun n => cap.bound (n+1)
  let M := fun n => N n + (FloatAccumulator.Contribution.query negate).bound (N n)
  have polyN : Polynomial N := cap.bound_poly (.plus .variable (.constant 1))
  have polyM : Polynomial M := .plus polyN ((FloatAccumulator.Contribution.query negate).bound_poly polyN)
  obtain ⟨A,cells⟩ := polyM.log_bound
  refine ⟨A,?_⟩
  intro n stage φ op before L after head copy tok col xs wanted arch pos slot
  let s := r.bits n
  let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
  let prior := SharedDNF.Transformer.circuit n φ op before
  let base := SumBank.start stage n s (n*k+1+prior.size+head.val*ScoreWires.headSpan n s)
  let loc := branchBase negate n s base
  obtain ⟨u,located,gate⟩ := full_row stage negate pos φ op before L after head copy tok col
  change n*k+1+u.val = gateAddr loc n (width s) _ copy tok col at located
  have valid : n*k+1+u.val < (Dimensions.prefixEnd r k heads).value (Dimensions.fields n) := by
    rw [Dimensions.prefix_value,←arch,←ScoreWires.prefix_size (n := n) φ op (before++L::after)]
    exact Nat.add_lt_add_left u.isLt _
  have ⟨_,addrN,wantN,colN,sN,scales⟩ := numeric_bounds r k heads n _ wanted col valid slot
  have roomN : N n ≤ M n := Nat.le_add_right ..
  have endLE := terms_before_output copy tok (magnitudeWidth n s+1) (width s) loc col
  rw [←located] at endLE
  have room (t : Nat) (ht : t<2^width s) : budget negate t s col ≤ M n :=
    Nat.add_le_add (scales t ht) ((FloatAccumulator.Contribution.query negate).bound_mono (scales t ht))
  change _ ≤ N n at addrN wantN colN sN
  obtain ⟨out,go,ok⟩ := read_spec negate xs s col wanted (firstTerm loc n (width s) copy tok)
    (M := M n) (by omega) (by omega) (by omega) (by omega) room
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨u,located,out,?_,?_,gate ▸ ok⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

#print axioms contribution_reader_logspace
end Threshold.Layout.ContributionRows
