import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FormulaSelection
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderColumns
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedSelection
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryDimensions

/-! Read a carry flag or candidate digit from the adder's bank of adjacent
column totals. The scan returns the fan-in and the absolute source of the
requested occurrence, even when the preceding candidates were skipped. -/
namespace Threshold.Layout.Adder.Projection
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF.Embedding (address block offset)
open SharedDNF.UniformDNF.Controller (Op)

inductive Kind where | flag | digit

/-- The five parameters after the cursor are the number of totals, radix,
column, bit position and carry-in. -/
def formula (kind : Kind) : FormulaSelection.Formula 5 :=
  let cursor := Shape.var (0 : Fin 6)
  let M := Shape.var (1 : Fin 6)
  let B := Shape.var (2 : Fin 6)
  let col := Shape.var (3 : Fin 6)
  let bit := Shape.var (4 : Fin 6)
  let inc := Shape.var (5 : Fin 6)
  let now := Shape.bin .quotient cursor M
  let prev := Shape.bin .remainder cursor M
  let localSum := Shape.bin .remainder now B + .ifZero col 0 (Shape.bin .quotient prev B) + inc
  match kind with
  | .flag => .ifZero (Shape.bin .minus B localSum) 1 0
  | .digit => Shape.bit (Shape.bin .remainder localSum B) bit

def keep (kind : Kind) (B col b inc now prev : Nat) : Bool :=
  let sum := IntegerAdder.localValue B col now prev+inc
  match kind with
  | .flag => decide (B≤sum)
  | .digit => (sum%B).testBit b

private def args (M B col b inc : Nat) : Fin 5 → Nat :=
  Fin.cases M (Fin.cases B (Fin.cases col (Fin.cases b (fun _ => inc))))

private theorem decision (kind : Kind) (M B col b inc i : Nat) :
    (formula kind).value (Fin.cases i (args M B col b inc))=(keep kind B col b inc (i/M) (i%M)).toNat := by
  cases kind with
  | digit => rfl
  | flag =>
    change (if B-(IntegerAdder.localValue B col (i/M) (i%M)+inc)=0 then 1 else 0)=_
    simp only [Nat.sub_eq_zero_iff_le]; split <;> rename_i h <;> simp [keep,h]

abbrev regs (kind : Kind) := FormulaSelection.size (formula kind)+4+5+1+1+1
private def collect (kind : Kind) : Assign.Code (regs kind) :=
  .assign (.arith .plus) 0 (.reg 0) (.reg 5)

def reader (kind : Kind) : Block (regs kind+5) :=
  ((FormulaSelection.program (formula kind)).lift.rename Assign.reg).seq (collect kind).block

def initial (kind : Kind) (xs : List Unit) (M B col b inc wanted origin : Nat) :=
  let d := FormulaSelection.params (formula kind) xs (args M B col b inc)
  Assign.store ((((Assign.store (CounterSelection.registers d 0 0 0 (wanted+1))).push 0).push (M*M)).push origin)

def spec (kind : Kind) (M B col b inc origin : Nat) :=
  Row.selected (M*M) (fun i => keep kind B col b inc (i/M) (i%M)) (origin+·)

def reports {kind : Kind} (out : Data (regs kind)) (gate : Row) (wanted : Nat) :=
  gate.direction=.atLeast ∧ gate.cutoff=1 ∧ out.regs 4=gate.arity ∧
    ∀ j : Fin gate.arity, j.val=wanted → out.regs 0=gate.source j

theorem read_spec (kind : Kind) (xs : List Unit) (M B col b inc wanted origin N : Nat)
    (bounds : M+B+col+b+inc≤N) (span : origin+M*M≤N) (slot : wanted+1≤N) :
    let cap := N+(formula kind).bound N
    ∃ out, Exec cap (reader kind) (initial kind xs M B col b inc wanted origin) [] (Assign.store out) ∧
      reports (kind := kind) out (spec kind M B col b inc origin) wanted := by
  intro cap
  let v := args M B col b inc
  let accept := fun i => keep kind B col b inc (i/M) (i%M)
  let lim := M*M
  let d := FormulaSelection.params (formula kind) xs v
  let total := scan accept wanted lim
  let mid := (((Assign.store (CounterSelection.state d accept wanted lim)).push 0).push 0).push origin
  have nm : N≤cap := Nat.le_add_right ..
  have pars (j) : v j≤N := by
    revert j
    refine Fin.cases (by change M≤N; omega) ?_
    refine Fin.cases (by change B≤N; omega) ?_
    refine Fin.cases (by change col≤N; omega) ?_
    refine Fin.cases (by change b≤N; omega) ?_
    refine Fin.cases (by change inc≤N; omega) ?_
    exact fun j => j.elim0
  have run := (FormulaSelection.run (formula kind) xs v accept wanted lim N cap pars (by dsimp [lim]; omega) nm
    (by omega) (Nat.le_add_left ..) (fun i _ => decision kind M B col b inc i)).push (show origin≤cap by omega)
  have fit : mid.Fits cap := run.finish
  have count : mid.regs 4=total.hits := by cases kind <;> rfl
  have pick : mid.regs 5=total.selected := by cases kind <;> rfl
  have org : mid.regs 0=origin := rfl
  have ⟨_,sel⟩ := scan_registers accept wanted lim
  have last : origin+total.selected≤cap := by change (scan accept wanted lim).selected≤lim at sel; dsimp only [total,lim] at *; omega
  have safe : (collect kind).Safe mid cap := ⟨fit 0,fit 5,by change mid.regs 0+mid.regs 5≤cap; rwa [org,pick]⟩
  refine ⟨_,(Assign.store_run run).seq ((collect kind).run mid fit safe).1,rfl,rfl,?_,?_⟩
  · have ne : (4 : Fin (regs kind))≠0 := by cases kind <;> decide
    change (mid.write 0 _).regs 4=_
    simp only [Data.write,put,ite_eq_right ne,count]
    exact (scan_hits accept wanted lim).trans (scan_hits accept 0 lim).symm
  · intro j hj
    change (mid.write 0 (mid.regs 0+mid.regs 5)).regs 0=_
    simp only [Data.write,put_get,org,pick,spec,Row.selected,hj]
    rfl

/-- The source bank is contiguous for each copy, with M² pair gates per column. -/
theorem project_row (kind : Kind) (copies M B inc base : Nat) (col : Fin r → Fin d) (bit : Fin r → Nat)
    (c : Fin copies) (j : Fin r) :
    let C := IntegerAdder.project col (fun u => keep kind B (col u) (bit u) inc) M
    ∀ gateBase, row (C.parallel copies) gateBase (fun x => base+x.val) (address c j)=
      spec kind M B (col j) (bit j) inc (base+(d*(M*M))*c.val+(M*M)*(col j).val) := by
  intro C gateBase
  unfold C IntegerAdder.project
  rw [parallel_bank_row]
  symm
  apply selected_ofGate
  intro t
  simp [address,Nat.add_assoc]

#print axioms read_spec
end Threshold.Layout.Adder.Projection
