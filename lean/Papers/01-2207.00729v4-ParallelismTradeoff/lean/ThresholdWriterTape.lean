import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdStream
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryPower

/-! Emitting the §3 threshold grammar on the finite counter machine.
The six output symbols of the existing machine can be relabeled bijectively. -/
namespace Threshold.Layout.TapeWriter
open SharedDNF.UniformDNF.Controller.CounterMachine
abbrev Symbol := SharedDNF.Serialization.Token
open Threshold.Prefix (Token)

def symbol : Token → Symbol
  | .input => .input
  | .dir .atLeast => .conj
  | .dir .atMost => .disj
  | .arg => .arg
  | .one => .one
  | .zero => .neg

def token : Symbol → Token
  | .input => .input
  | .conj => .dir .atLeast
  | .disj => .dir .atMost
  | .arg => .arg
  | .one => .one
  | .neg => .zero

@[simp] theorem token_symbol (t : Token) : token (symbol t) = t := by
  cases t with | dir d => cases d <;> rfl | _ => rfl

private def unary (s : Symbol) : Block (R+1) := .loop (.dec 0) (.emit s)
private def clear : Block (R+1) := .loop (.dec 0) .skip

private theorem unary_run (s : Symbol) (d : Data R) (ok : d.Fits M) (h : l ≤ M) :
    Exec M (unary s) (d.push l) (List.replicate l s) (d.push 0) := by
  induction l with
  | zero => exact .stop (push_fits h ok) (front_empty _)
  | succ l ih =>
    have hl : l ≤ M := by omega
    rw [List.replicate_succ]
    exact Exec.again (u := [s]) (push_fits h ok) (front_take _ _) (.emit (push_fits hl ok)) (ih hl)

private theorem clear_run (d : Data R) (ok : d.Fits M) (h : l ≤ M) :
    Exec M clear (d.push l) [] (d.push 0) := by
  induction l with
  | zero => exact .stop (push_fits h ok) (front_empty _)
  | succ l ih =>
    have hl : l ≤ M := by omega
    exact Exec.again (u := []) (push_fits h ok) (front_take _ _) (.skip (push_fits hl ok)) (ih hl)

/-- A decreasing physical counter drives the loop. The logical state may
contain a cursor and scratch registers, and emits one chunk each iteration. -/
theorem countdown (body : Block R) (state : Nat → Data R) (chunk : Nat → List Symbol)
    (cap : l ≤ M) (fit : ∀ j ≤ l, (state j).Fits M)
    (step : ∀ j < l, Exec M body (state j) (chunk j) (state (j+1))) :
    Exec M (.loop (.dec 0) body.lift) ((state 0).push l)
      ((List.range l).flatMap chunk) ((state l).push 0) := by
  have loop (j a : Nat) (endAt : j+a=l) : Exec M (.loop (.dec 0) body.lift)
      ((state j).push a) ((List.range' j a).flatMap chunk) ((state l).push 0) := by
    induction a generalizing j with
    | zero =>
      simp at endAt; subst j
      exact .stop (push_fits (Nat.zero_le _) (fit _ (Nat.le_refl _))) (front_empty _)
    | succ a ih =>
      exact Exec.again (push_fits (by omega) (fit _ (by omega))) (front_take _ _)
        ((step j (by omega)).push (by omega)) (ih (j+1) (by omega))
  simpa only [List.range_eq_range'] using loop 0 l (Nat.zero_add _)

private theorem enumerate (body : Block R) (state : Nat → Data R) (chunk : Fin l → List Symbol)
    (cap : l ≤ M) (fit : ∀ j ≤ l, (state j).Fits M)
    (step : ∀ j : Fin l, Exec M body (state j.val) (chunk j) (state (j.val+1))) :
    Exec M (.loop (.dec 0) body.lift) ((state 0).push l)
      ((List.finRange l).flatMap chunk) ((state l).push 0) := by
  let atIndex (j : Nat) := if h : j < l then chunk ⟨j,h⟩ else []
  have main := countdown body state atIndex cap fit (fun j hj => by simpa [atIndex,hj] using step ⟨j,hj⟩)
  have num : List.range l = (List.finRange l).map Fin.val := by apply List.ext_getElem <;> simp
  simpa [num, List.flatMap_map, atIndex] using main

/-- For source slot j the caller receives j and a zero register, and
returns the source address in that register. Remaining metadata is preserved. -/
def LoadsSource (load : Block (R+1+1)) (r : Row) (d : Data R) (M : Nat) :=
  ∀ j : Fin r.arity, Exec M load ((d.push j.val).push 0) [] ((d.push j.val).push (r.source j))

private def arguments (load : Block (R+1+1)) : Block (R+1+1+1) :=
  .loop (.dec 0) (load.seq ((.emit .arg : Block _).seq ((unary .one).seq (.inc (0 : Fin (R+1)).succ)))).lift

private theorem arguments_run (load : Block (R+1+1)) (r : Row) (d : Data R) (ok : d.Fits M)
    (cap : r.arity ≤ M) (src : LoadsSource load r d M) :
    Exec M (arguments load) (((d.push 0).push 0).push r.arity)
      (((List.finRange r.arity).flatMap fun j => Prefix.pointer (r.source j)).map symbol)
      (((d.push r.arity).push 0).push 0) := by
  rw [List.map_flatMap]
  apply enumerate (state := fun j => (d.push j).push 0) (cap := cap)
  · exact fun j hj => push_fits (Nat.zero_le M) (push_fits (Nat.le_trans hj cap) ok)
  · intro idx
    have read := src idx
    have fits : r.source idx ≤ M := read.finish 0
    have send := Exec.seq (Exec.emit (tok := (.arg : Symbol)) read.finish)
      (Exec.seq (unary_run .one (d.push idx.val) (push_fits (Nat.le_trans (Nat.le_of_lt idx.isLt) cap) ok) fits)
        ((front_inc d (Nat.le_trans idx.isLt cap) ok).push (Nat.zero_le M)))
    simpa [Prefix.pointer, symbol, Block.lift] using Exec.seq read send

def directionFlag : Direction → Nat
  | .atLeast => 0
  | .atMost => 1

private def direction : Block (R+1) := .branch (.dec 0) (.emit .disj) (.emit .conj)

private theorem direction_run (dir : Direction) (d : Data R) (fit : d.Fits M) (flag : directionFlag dir ≤ M) :
    Exec M direction (d.push (directionFlag dir)) [symbol (.dir dir)] (d.push 0) := by
  cases dir with
  | atLeast => exact .no (front_empty _) (.emit (push_fits (Nat.zero_le _) fit))
  | atMost => exact .yes (push_fits flag fit) (front_take _ 0) (.emit (push_fits (Nat.zero_le _) fit))

/-- Scratch register order from the front: direction bit, ones, zeros,
remaining arguments, current pointer, increasing argument slot. -/
def prepared (d : Data R) (r : Row) :=
  (((((d.push 0).push 0).push r.arity).push (r.arity-r.cutoff)).push r.cutoff).push (directionFlag r.direction)

def blank (d : Data R) :=
  (((((d.push 0).push 0).push 0).push 0).push 0).push 0

def emitRow (load : Block (R+1+1)) : Block (R+6) :=
  let args := (arguments load).seq clear.lift.lift
  let zeros := (unary .neg).seq args.lift
  let ones := (unary .one).seq zeros.lift
  direction.seq ones.lift

theorem emitRow_run (load : Block (R+1+1)) (r : Row) (d : Data R) (ok : d.Fits M)
    (flag : directionFlag r.direction ≤ M) (arity : r.arity ≤ M) (cut : r.cutoff ≤ r.arity)
    (source : LoadsSource load r d M) :
    Exec M (emitRow load) (prepared d r) (r.tokens.map symbol) (blank d) := by
  have z := Nat.zero_le M
  have cutFit := Nat.le_trans cut arity
  have zeroFit := Nat.le_trans (Nat.sub_le r.arity r.cutoff) arity
  let start := (((d.push 0).push 0).push r.arity)
  have startFit : start.Fits M := push_fits arity (push_fits z (push_fits z ok))
  have dir := direction_run r.direction ((start.push (r.arity-r.cutoff)).push r.cutoff)
    (push_fits cutFit (push_fits zeroFit startFit)) flag
  have ones := unary_run .one (start.push (r.arity-r.cutoff)) (push_fits zeroFit startFit) cutFit
  have zeros := unary_run .neg start startFit zeroFit
  have args := Exec.seq (arguments_run load r d ok arity source) (((clear_run d ok arity).push z).push z)
  have run := Exec.seq dir ((Exec.seq ones ((Exec.seq zeros (args.push z)).push z)).push z)
  simpa [emitRow,Row.tokens,symbol,prepared,blank,start,List.append_assoc] using run

private def underRow (b : Block R) : Block (R+6) := b.lift.lift.lift.lift.lift.lift

private theorem underBlank {b : Block R} (run : Exec M b d out e) :
    Exec M (underRow b) (blank d) out (blank e) :=
  ((((((run.push (Nat.zero_le M)).push (Nat.zero_le M)).push (Nat.zero_le M)).push
    (Nat.zero_le M)).push (Nat.zero_le M)).push (Nat.zero_le M))

private theorem blank_fit (ok : d.Fits M) : (blank d).Fits M := (underBlank (Exec.skip ok)).start

/-- Row metadata and source computations use the current row index. The
writer itself has a fixed instruction table, independent of the row count. -/
structure Supplies («meta» : Block (R+1+6)) (source : Block (R+1+1+1))
    (rows : Fin l → Row) (d : Data R) (M : Nat) : Prop where
  metadata : ∀ j, Exec M «meta» (blank (d.push j.val)) [] (prepared (d.push j.val) (rows j))
  sources : ∀ j, LoadsSource source (rows j) (d.push j.val) M

def emitCircuit («meta» : Block (R+1+6)) (source : Block (R+1+1+1)) : Block (R+9) :=
  let body := «meta».seq ((emitRow source).seq (underRow (.inc 0)))
  let gates := (.loop (.dec 0) body.lift : Block _).seq (underRow clear).lift
  (unary .input).seq gates.lift

def start (d : Data R) (inputs count : Nat) := ((blank (d.push 0)).push count).push inputs

theorem emitCircuit_run {rows : Fin l → Row} (sup : Supplies «meta» source rows d M) (ok : d.Fits M) (hi : n ≤ M)
    (hg : l ≤ M) (valid : ∀ j : Fin l, (rows j).cutoff ≤ (rows j).arity) :
    Exec M (emitCircuit «meta» source) (start d n l)
      ((List.replicate n Token.input ++ (List.finRange l).flatMap (fun j => (rows j).tokens)).map symbol)
      (start d 0 0) := by
  let state := fun j => blank (d.push j)
  have fit (j) (h : j ≤ l) : (state j).Fits M := blank_fit (push_fits (Nat.le_trans h hg) ok)
  let body := «meta».seq ((emitRow source).seq (underRow (.inc 0)))
  have step (j : Fin l) : Exec M body (state j.val) ((rows j).tokens.map symbol) (state (j.val+1)) := by
    have hdr := sup.metadata j
    have caps := hdr.finish
    have arity : (rows j).arity ≤ M := caps ((0 : Fin (_+1)).succ.succ.succ)
    have flag : directionFlag (rows j).direction ≤ M := caps 0
    have advance := underBlank (front_inc d (Nat.le_trans j.isLt hg) ok)
    simpa [body,state] using Exec.seq hdr (Exec.seq (emitRow_run source (rows j) (d.push j.val)
      (push_fits (Nat.le_trans (Nat.le_of_lt j.isLt) hg) ok) flag arity (valid j) (sup.sources j)) advance)
  have gates := enumerate body state (fun j => (rows j).tokens.map symbol) hg fit step
  have close := Exec.seq gates ((underBlank (clear_run d ok hg)).push (Nat.zero_le M))
  have inputs := unary_run .input ((state 0).push l) (push_fits hg (fit 0 (Nat.zero_le _))) hi
  simpa [emitCircuit, start, body, state, List.map_flatMap, symbol] using Exec.seq inputs (close.push (Nat.zero_le M))

#print axioms emitCircuit_run
end Threshold.Layout.TapeWriter
