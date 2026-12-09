import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceTransformer
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ShapeArithmetic

/-! Fixed local programs for the advice evaluator. A register initially holds
each numeric input field in binary. The compiler gives a halting binary-tape
execution and bounds every work head throughout that execution. -/
namespace Threshold.Prefix.AdviceGrid.Local
open Threshold.Layout (Shape)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAddition (GridFloat)

abbrev sub (a b : Shape α) := Shape.bin .minus a b
abbrev div (a b : Shape α) := Shape.bin .quotient a b
abbrev rem (a b : Shape α) := Shape.bin .remainder a b
abbrev power (cap k : Shape α) := Shape.operation .cappedPower cap k
abbrev leBit (a b : Shape α) : Shape α := .ifZero (sub a b) 1 0
abbrev eqBit (a b : Shape α) : Shape α := leBit a b * leBit b a
abbrev boolIf (c yes no : Shape α) : Shape α := .ifZero c no yes

@[simp] private theorem sub_val (a b : Shape α) : (sub a b).value v=a.value v-b.value v := rfl
@[simp] private theorem div_val (a b : Shape α) : (div a b).value v=a.value v/b.value v := rfl
@[simp] private theorem rem_val (a b : Shape α) : (rem a b).value v=a.value v%b.value v := rfl
@[simp] private theorem log_val (a : Shape α) : a.log2.value v=(a.value v).log2 := rfl
@[simp] private theorem power_val (a b : Shape α) :
    (power a b).value v=Arithmetic.cappedPower (a.value v) (b.value v) := rfl
@[simp] theorem le_val (a b : Shape α) :
    (leBit a b).value v=(decide (a.value v≤b.value v)).toNat := by
  change (if a.value v-b.value v=0 then 1 else 0)=_
  by_cases h : a.value v≤b.value v <;> simp [Nat.sub_eq_zero_iff_le,h]
@[simp] theorem eq_val (a b : Shape α) :
    (eqBit a b).value v=(decide (a.value v=b.value v)).toNat := by
  simp only [eqBit,Shape.value_mul,le_val]
  rcases Nat.lt_trichotomy (a.value v) (b.value v) with h|h|h <;>
    simp_all [Nat.le_of_lt,Nat.not_le_of_gt,Nat.ne_of_lt,Nat.ne_of_gt]

@[simp] private theorem val0 (v : α → Nat) : ((0 : Shape α).value v)=0 := rfl
@[simp] private theorem val1 (v : α → Nat) : ((1 : Shape α).value v)=1 := rfl
@[simp] private theorem val2 (v : α → Nat) : ((2 : Shape α).value v)=2 := rfl
@[simp] private theorem val3 (v : α → Nat) : ((3 : Shape α).value v)=3 := rfl
@[simp] private theorem val4 (v : α → Nat) : ((4 : Shape α).value v)=4 := rfl

private structure PlaceExpr (α : Type) where
  side : Shape α
  base : Shape α
  row : Shape α
  lane : Shape α
  index : Shape α

private def place (p : Shape α) : PlaceExpr α :=
  let e := p.log2
  let w := power (p+1) (div (sub e 2) 3)
  let base := power (p+1) e
  let offset := sub p base
  let group := div offset (w*w)
  ⟨w,base,div group 4,rem group 4,rem offset (w*w)⟩

private theorem place_spec (p : Shape α) (v : α → Nat) :
    let z := place p
    Place.mk (z.side.value v) (z.base.value v) (z.row.value v) (z.lane.value v) (z.index.value v)
      =locate (p.value v) := by
  let n := p.value v
  have bound : 2^n.log2≤n+1 := by
    by_cases hn : n=0
    · simp [hn]
    · exact Nat.le_succ_of_le (Nat.log2_self_le hn)
  have side := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show (n.log2-2)/3≤n.log2 by omega)) bound
  simp [place,locate,Arithmetic.cappedPower,←show n=p.value v from rfl,bound,side]

inductive Window where
  | node | input | hits | cutoff
  deriving DecidableEq

def Window.bounds : Window → Nat → Nat × Nat
  | .node => nodeWindow | .input => inputWindow | .hits => rowWindow false | .cutoff => rowWindow true

private def window (kind : Window) (p : Shape α) : Shape α × Shape α :=
  let z := place p
  let col := rem z.index z.side
  let A := z.side*z.side
  let lo := z.base+A*(4*z.row)
  match kind with
  | .node => (z.base+A*(4*col+3),1)
  | .input => (col,1)
  | .hits => (lo,2*A)
  | .cutoff => (lo+2*A,2*A)

private theorem window_spec (kind : Window) (p : Shape α) (v : α → Nat) :
    ((window kind p).1.value v,(window kind p).2.value v)=kind.bounds (p.value v) := by
  have spec := place_spec p v
  have side := congrArg Place.side spec
  have base := congrArg Place.base spec
  have row := congrArg Place.row spec
  have ix := congrArg Place.index spec
  dsimp only at side base row ix
  cases kind <;> simp [window,Window.bounds,nodeWindow,inputWindow,rowWindow,side,base,row,ix]

def score (kind : Window) (query key : Shape α) : Shape α :=
  let (lo,len) := window kind query
  leBit lo key*leBit (key+1) (lo+len)

theorem score_spec (kind : Window) (p k : Shape α) (v : α → Nat) :
    (score kind p k).value v =
      (decide ((kind.bounds (p.value v)).1≤k.value v ∧
        k.value v<(kind.bounds (p.value v)).1+(kind.bounds (p.value v)).2)).toNat := by
  have s := window_spec kind p v
  have lo := congrArg Prod.fst s
  have len := congrArg Prod.snd s
  dsimp only at lo len
  simp only [score,Shape.value_mul,le_val,Shape.value_add,val1,lo,len]
  by_cases h : (kind.bounds (p.value v)).1≤k.value v <;>
    by_cases kFit : k.value v<(kind.bounds (p.value v)).1+(kind.bounds (p.value v)).2 <;>
    simp [h,kFit,show ∀ a b : Nat, a+1≤b ↔ a<b from fun _ _ => Iff.rfl]

/-- The guarded divisor yields zero on a shift beyond the operand width. -/
private def quotientPow (x k : Shape α) := div x (power x k)

private theorem quotientPow_spec (x k : Shape α) (v : α → Nat) :
    (quotientPow x k).value v=shiftQuot (x.value v) (k.value v) := by
  simp only [quotientPow,div_val,power_val,shiftQuot_eq,Arithmetic.cappedPower]
  split
  · rfl
  next h => simp [Nat.div_eq_of_lt (Nat.not_le.mp h)]

private def magLE (x a y b : Shape α) :=
  boolIf (leBit b a) (leBit x (quotientPow y (sub a b)))
    (.ifZero x 1 (leBit (quotientPow (sub x 1) (sub b a)+1) y))

theorem boolIf_spec (s t : Shape α) (b : Bool) (e : Shape α)
    (h : e.value v=b.toNat) :
    (boolIf e s t).value v=if b then s.value v else t.value v := by
  simp only [Shape.value,h]; cases b <;> rfl

private theorem magLE_spec (x a y b : Shape α) (v : α → Nat) :
    (magLE x a y b).value v=(magnitudeLE (x.value v) (a.value v) (y.value v) (b.value v)).toNat := by
  have branch (q l r : Shape α) : (Shape.ifZero q l r).value v=(if q.value v=0 then l.value v else r.value v) := rfl
  rw [magLE,boolIf_spec _ _ _ _ (le_val _ _)]
  by_cases ord : b.value v≤a.value v <;> by_cases z : x.value v=0 <;>
    simp [ord,z,magnitudeLE,quotientPow_spec,branch,Nat.sub_eq_zero_iff_le,show ∀ a b : Nat,a+1≤b ↔ a<b from fun _ _ => Iff.rfl] <;> split <;> simp_all [Nat.not_le_of_gt,Nat.not_lt_of_ge]

def signedLE (negX x a negY y b : Shape α) :=
  boolIf negX (boolIf negY (magLE y b x a) 1) (boolIf negY 0 (magLE x a y b))

theorem signedLE_spec (nx x a ny y b : Shape α) (u w : GridFloat) (v : α → Nat)
    (hx : nx.value v=(decide (u.mantissa<0)).toNat) (hy : ny.value v=(decide (w.mantissa<0)).toNat)
    (mx : x.value v=u.mantissa.natAbs) (my : y.value v=w.mantissa.natAbs)
    (ex : a.value v=u.exponentOffset) (ey : b.value v=w.exponentOffset) :
    (signedLE nx x a ny y b).value v=(floatLE u w).toNat := by
  rw [signedLE,boolIf_spec _ _ _ _ hx,boolIf_spec _ _ _ _ hy,boolIf_spec _ _ _ _ hy]
  by_cases n : u.mantissa<0 <;> by_cases m : w.mantissa<0 <;>
    simp [floatLE,n,m,magLE_spec,mx,my,ex,ey] <;> rfl

def gatherSignal (p symbol nodePositive inputPositive : Shape α) : Shape α :=
  let l := (place p).lane
  boolIf (eqBit l 0) (symbol*nodePositive)
    (boolIf (eqBit l 1) (symbol*inputPositive) (boolIf (eqBit l 2) symbol 0))

theorem gatherSignal_spec (p symbol a b : Shape α) (t : TokenState) (s x : GridFloat)
    (v : α → Nat) (pos : p.value v=t.position) (raw : symbol.value v=t.symbol.toNat)
    (h₁ : a.value v=(decide (0<s.mantissa)).toNat) (h₂ : b.value v=(decide (0<x.mantissa)).toNat) :
    (gatherSignal p symbol a b).value v=(gatherLayer.activate t s x).toNat := by
  have lane := congrArg Place.lane (place_spec p v)
  dsimp only at lane
  simp only [gatherSignal,boolIf_spec _ _ _ _ (eq_val _ _),Shape.value_mul,raw,h₁,h₂,lane,pos,
    gatherLayer,decide_eq_true_eq,val1,val2]
  change (if (locate t.position).lane=0 then _ else if (locate t.position).lane=1 then _
    else if (locate t.position).lane=2 then _ else 0)=_
  split <;> repeat' first | split | rfl
  all_goals cases t.symbol <;> simp

/-- A formula compiled once for all binary inputs. -/
def registers (e : Shape (Fin k)) := k+(e.extra+1)
private def port (e : Shape (Fin k)) (i : Fin k) : Fin (registers e) := i.castAdd _
def result (e : Shape (Fin k)) : Fin (registers e) := ⟨k,by unfold registers; omega⟩
def code (e : Shape (Fin k)) :=
  e.code (port e) k (show k+e.extra<registers e by unfold registers; omega)
def initial (e : Shape (Fin k)) (v : Fin k → Nat) : Data (registers e) :=
  ⟨[],Fin.addCases v (fun _ => 0)⟩

/-- A single finite instruction table, fed binary field tapes, halts with
the formula value in its result register. Every head stays in logarithmic
space even when a requested power exceeds its cap. -/
theorem binary_program (e : Shape (Fin k)) :
    let program := (code e).block
    let entry := (program.asm Fin.succ (0 : Fin (program.size+1))).entry
    ∃ K, ∀ N (v : Fin k → Nat), (∀ j, v j≤N) →
      ∃ out : Data (registers e),
        out.regs (result e)=e.value v ∧
        Steps (physicalStep program.program) (Within (K*(N.log2+2)))
          (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store (initial e v)).atPC entry))
          [] (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store out).atPC 0)) ∧
        physicalStep program.program (SharedDNF.UniformDNF.Controller.CounterMachine.encode
          ((Assign.store out).atPC 0))=none := by
  intro program entry
  let cap := fun N => N+e.bound N
  have poly : Polynomial cap := .plus .variable (e.bound_poly .variable)
  obtain ⟨A,lim⟩ := poly.log_bound
  refine ⟨A+1,?_⟩
  intro N v bound
  let start := initial e v
  have fit : start.Fits (cap N) := by
    intro j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [start,initial,cap] using Nat.le_trans (bound j) (Nat.le_add_right N (e.bound N))
    · simp [start,initial]
  have check := e.code_spec (port e) k (by unfold registers; omega)
    (fun i => i.isLt) start (v:=v) (by intro i; simp [start,initial,port]) bound
    (show e.bound N≤cap N by dsimp [cap]; omega)
  obtain ⟨valid,value,_⟩ := check
  obtain ⟨run,_⟩ := (code e).run start fit valid
  have trace := compiled_run run
  refine ⟨(code e).eval start,value,trace.1.mono ?_,trace.2⟩
  intro state ok i
  have head := ok i
  have h := lim N
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- Unpack the integer denominator by bounded power operations. The left
shift is needed only when the mantissa is positive and the result fits cap. -/
def wholeExpr (cap lim exponent magnitude : Shape α) :=
  boolIf (leBit exponent lim) (quotientPow magnitude (sub lim exponent))
    (magnitude*power cap (sub exponent lim))

theorem unscaleExpr_spec (cap lim exponent magnitude : Shape α) (v : α → Nat) (offset : Nat) (f : GridFloat)
    (e : lim.value v=offset) (off : exponent.value v=f.exponentOffset)
    (mag : magnitude.value v=f.mantissa.toNat) (fit : unscale offset f≤cap.value v) :
    (wholeExpr cap lim exponent magnitude).value v=unscale offset f := by
  rw [wholeExpr,boolIf_spec _ _ _ _ (le_val _ _)]
  simp only [e,off,quotientPow_spec,sub_val,mag,shiftQuot_eq,Shape.value_mul,power_val]
  unfold unscale at *
  by_cases p : f.exponentOffset≤offset
  · simp [p]
  · simp only [p,ite_false,decide_false,Bool.false_eq_true] at *
    by_cases m : f.mantissa.toNat=0
    · simp [m]
    · have h := Nat.mul_le_mul_right (2^(f.exponentOffset-offset))
          (show 1≤f.mantissa.toNat by omega)
      simp only [Nat.one_mul] at h
      simp [Arithmetic.cappedPower,Nat.le_trans h fit]

theorem wholeExpr_spec (cap lim exponent magnitude : Shape α) (v : α → Nat) (b : Nat) (f : GridFloat)
    (e : lim.value v=FloatAddition.signedLimit (b+2)) (off : exponent.value v=f.exponentOffset)
    (mag : magnitude.value v=f.mantissa.toNat) (fit : whole b f≤cap.value v) :
    (wholeExpr cap lim exponent magnitude).value v=whole b f :=
  unscaleExpr_spec _ _ _ _ _ _ f e off mag fit

private theorem unit_le_limit (b : Nat) : 2^b≤FloatAddition.signedLimit (b+2) := by
  have := Nat.two_pow_pos b
  simp only [FloatAddition.signedLimit,show b+2-1=b+1 by omega,Nat.pow_succ]; omega

structure Fields where
  query : TokenState
  key : TokenState
  first : GridFloat
  second : GridFloat
  precision : Nat

/-- Numeric fields of the fixed-size local argument tuple. Position, signs,
magnitudes and exponent offsets are ordinary binary fields. The last two
registers give the arithmetic format used by the summation primitive. -/
def Fields.read (a : Fields) : Fin 14 → Nat := fun i =>
  [a.query.position,a.key.position,a.query.symbol.toNat,(decide (a.first.mantissa<0)).toNat,
   a.first.mantissa.natAbs,a.first.exponentOffset,(decide (a.second.mantissa<0)).toNat,
   a.second.mantissa.natAbs,a.second.exponentOffset,a.key.symbol.toNat,a.key.signal.toNat,
   a.query.signal.toNat,a.precision,FloatAddition.signedLimit (a.precision+2)][i.val]!

private abbrev reg (i : Fin 14) : Shape (Fin 14) := .var i
private def positive (negative magnitude : Shape α) : Shape α :=
  boolIf negative 0 (.ifZero magnitude 0 1)
private theorem positive_spec (negative magnitude : Shape α) (z : Int) (v : α → Nat)
    (neg : negative.value v=(decide (z<0)).toNat) (mag : magnitude.value v=z.natAbs) :
    (positive negative magnitude).value v=(decide (0<z)).toNat := by
  rw [positive,boolIf_spec _ _ _ _ neg]
  cases z with
  | ofNat n => cases n <;> simp [Shape.value,mag] <;> split <;> simp_all <;> omega
  | negSucc n => simp [Shape.value]

/-- Each local output is a field of an embedding, a head, an activation,
or a residual. Division and bit multiplication return a rounded float. -/
inductive FieldOp where
  | position | symbol | zero | stateValue | inputValue
  | score (w : Window)
  | gather | compare
  | weightMagnitude | weightOffset | integerOffset

def formula : FieldOp → Shape (Fin 14)
  | .position => reg 0 | .symbol => reg 2 | .zero => 0
  | .stateValue => reg 10 | .inputValue => reg 9
  | .score w => score w (reg 0) (reg 1)
  | .gather => gatherSignal (reg 0) (reg 2) (positive (reg 3) (reg 4)) (positive (reg 6) (reg 7))
  | .compare => boolIf (reg 2)
      (signedLE (reg 3) (reg 4) (reg 5) (reg 6) (reg 7) (reg 8))
      (signedLE (reg 6) (reg 7) (reg 8) (reg 3) (reg 4) (reg 5))
  | .weightMagnitude =>
      let mag := boolIf (reg 3) 0 (reg 4)
      let m := wholeExpr (reg 13) (reg 13) (reg 5) mag
      boolIf (reg 11) (boolIf (reg 10) (div (power (reg 13) (reg 12)) m) 0) 0
  | .weightOffset => sub (reg 13) (reg 12)
  | .integerOffset => reg 13

/-- For weighting, the query and key signal registers carry the score and
the projected value, and the first float carries the summed normalizer. -/
def meaning (a : Fields) : FieldOp → Nat
  | .position => a.query.position | .symbol => a.query.symbol.toNat | .zero => 0
  | .stateValue => a.key.signal.toNat | .inputValue => a.key.symbol.toNat
  | .score w => ((windowHead w.bounds TokenState.signal).score a.query a.key).toNat
  | .gather => (gatherLayer.activate a.query a.first a.second).toNat
  | .compare => (compareLayer.activate a.query a.first a.second).toNat
  | .weightMagnitude => (roundedBit a.precision (whole a.precision a.first)
      (a.query.signal && a.key.signal)).mantissa.toNat
  | .weightOffset => FloatAddition.signedLimit (a.precision+2)-a.precision
  | .integerOffset => FloatAddition.signedLimit (a.precision+2)

theorem formula_correct (op : FieldOp) (a : Fields)
    (den : op=.weightMagnitude → whole a.precision a.first≤FloatAddition.signedLimit (a.precision+2)) :
    (formula op).value a.read=meaning a op := by
  cases op with
  | score w => exact score_spec w (reg 0) (reg 1) a.read
  | gather =>
    exact gatherSignal_spec (reg 0) (reg 2) _ _ a.query a.first a.second a.read rfl rfl
      (positive_spec (reg 3) (reg 4) _ _ rfl rfl) (positive_spec (reg 6) (reg 7) _ _ rfl rfl)
  | compare =>
    rw [formula,boolIf_spec (v:=a.read) _ _ a.query.symbol _ rfl,
      signedLE_spec _ _ _ _ _ _ a.first a.second _ rfl rfl rfl rfl rfl rfl,
      signedLE_spec _ _ _ _ _ _ a.second a.first _ rfl rfl rfl rfl rfl rfl]
    cases b : a.query.symbol <;> simp [meaning,compareLayer,b]
  | weightMagnitude =>
    have mag : (boolIf (reg 3) 0 (reg 4)).value a.read=a.first.mantissa.toNat := by
      rw [boolIf_spec _ _ (decide (a.first.mantissa<0)) _ rfl]
      change (if decide (a.first.mantissa<0) then 0 else a.first.mantissa.natAbs)=_
      cases a.first.mantissa <;> simp <;> omega
    rw [formula,boolIf_spec (v:=a.read) _ _ a.query.signal _ rfl,
      boolIf_spec (v:=a.read) _ _ a.key.signal _ rfl,div_val,power_val,
      wholeExpr_spec (reg 13) (reg 13) (reg 5) _ a.read a.precision a.first rfl rfl mag (den rfl)]
    change (if a.query.signal then if a.key.signal then
      Arithmetic.cappedPower (FloatAddition.signedLimit (a.precision+2)) a.precision / _ else 0 else 0)=_
    cases h : a.query.signal <;> cases k : a.key.signal <;>
      simp [meaning,roundedBit,h,k,Arithmetic.cappedPower,unit_le_limit,-Int.natCast_ediv,-Int.natCast_pow]
  | _ => rfl

#print axioms formula_correct
#print axioms binary_program
end Threshold.Prefix.AdviceGrid.Local
