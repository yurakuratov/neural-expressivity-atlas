import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixCompiler
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformDNF

/-! Stream the §3 threshold grammar from indexed gate descriptors. The clock
visits a rectangular layout and writes at most one token per tick. Its code
consults one row and at most one argument address at a time. -/
namespace Threshold.Layout
open Prefix
open SharedDNF.UniformDNF (Schedule)

private def copies (n : Nat) (a : α) : Schedule n α := ⟨fun _ => some a⟩

private theorem copies_trace (n : Nat) (a : α) : (copies n a).trace = List.replicate n a := by
  simp [copies, Schedule.trace, List.map_const']

/-- Pad a shorter program with silent ticks up to the common slot width. -/
private def pad (cap : Nat) (s : Schedule n α) : Schedule cap α :=
  ⟨fun t => if t < n then s.read t else none⟩

private theorem pad_trace (s : Schedule n α) (h : n ≤ cap) : (pad cap s).trace = s.trace := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
  change (s.append (Schedule.silent p)).trace = _
  simp

private def finLoop (n : Nat) (body : Fin n → Schedule w α) : Schedule (n*w) α :=
  Schedule.loop n fun i => if h : i < n then body ⟨i,h⟩ else Schedule.silent w

private theorem finLoop_trace (body : Fin n → Schedule w α) :
    (finLoop n body).trace = (List.finRange n).flatMap (fun i => (body i).trace) := by
  have h : List.range n = (List.finRange n).map Fin.val := by apply List.ext_getElem <;> simp
  simp [finLoop, Schedule.trace_loop, h, List.flatMap_map]

/-- Normalize a cutoff without building its source list. -/
def Row.normalized (r : Row) (one : Nat) : Row :=
  if r.cutoff ≤ r.arity then r else match r.direction with
    | .atMost => ⟨.atLeast, 0, 0, Fin.elim0⟩
    | .atLeast => ⟨.atMost, 0, 1, fun _ => one⟩

def Row.tokens (r : Row) : List Token :=
  .dir r.direction :: List.replicate r.cutoff .one ++ List.replicate (r.arity-r.cutoff) .zero ++
    (List.finRange r.arity).flatMap fun i => pointer (r.source i)

private theorem ofFn_map (f : Fin n → α) : List.ofFn f = (List.finRange n).map f := by
  apply List.ext_getElem <;> simp

theorem Row.normalize_tokens (r : Row) (h : r.AllSources (· < g)) (one : Fin g) :
    (r.normalized one.val).tokens = encodeGate (r.lower h one).val := by
  unfold normalized lower
  split
  · simp [tokens, encodeGate, ofFn_map, List.flatMap_map]
  · cases r.direction <;> simp [tokens, encodeGate, Gate.notGate, List.finRange_succ]

private def writePointer (cap ptr : Nat) : Schedule (1+cap) Token :=
  (Schedule.atom .arg).append (pad cap (copies ptr .one))

private theorem pointer_trace (h : ptr ≤ cap) : (writePointer cap ptr).trace = pointer ptr := by
  simp [writePointer, pad_trace _ h, copies_trace, pointer]

def rowTicks (A P : Nat) := 1+A+A+A*(1+P)

def writeRow (A P : Nat) (r : Row) : Schedule (rowTicks A P) Token :=
  let header := ((Schedule.atom (.dir r.direction)).append (pad A (copies r.cutoff .one))).append
    (pad A (copies (r.arity-r.cutoff) .zero))
  header.append (pad (A*(1+P)) (finLoop r.arity fun i => writePointer P (r.source i)))

theorem row_trace (ok : r.cutoff ≤ r.arity) (ha : r.arity ≤ A) (hp : r.AllSources (· ≤ P)) :
    (writeRow A P r).trace = r.tokens := by
  simp only [writeRow, Schedule.trace_append, Schedule.trace_atom,
    pad_trace _ (Nat.le_trans ok ha), pad_trace _ (by omega : r.arity-r.cutoff ≤ A),
    pad_trace _ (Nat.mul_le_mul_right (1+P) ha), copies_trace, finLoop_trace, pointer_trace (hp _)]
  rfl

theorem normalized_trace {r : Row} (ha : r.arity ≤ A) (hA : 0 < A) (hp : r.AllSources (· ≤ P)) (hon : one ≤ P) :
    (writeRow A P (r.normalized one)).trace = (r.normalized one).tokens := by
  unfold Row.normalized
  split
  · exact row_trace ‹_› ha hp
  · cases r.direction
    · exact row_trace (Nat.zero_le _) hA (fun _ => hon)
    · exact row_trace (Nat.zero_le _) (Nat.zero_le _) (fun i => i.elim0)

theorem attach_tokens (start : Circuit n base) (s : Script base count) :
    encode (attach start count s) = encode start ++
      (List.finRange count).flatMap fun i => encodeGate (s i).val := by
  induction count with
  | zero => simp [attach]
  | succ count ih =>
    simp only [attach, encode, gates, ← List.append_assoc]
    rw [show List.replicate n Token.input ++ gates (attach start count (fun i => s i.castSucc)) = _
      from ih (fun i => s i.castSucc)]
    simp [encode, List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.append_assoc]

def streamTicks (inputs gates A P : Nat) := inputs+1+gates*rowTicks A P

/-- The constant-true node follows the input prefix, hence its address is n.
Gates keep their original order in the stream. -/
def stream (n size A P : Nat) (table : Fin size → Row) : Schedule (streamTicks n size A P) Token :=
  ((copies n Token.input).append (Schedule.atom (.dir .atLeast))).append
    (finLoop size fun j => writeRow A P ((table j).normalized n))

theorem stream_correct (C : Net n m) (ha : ∀ j, (netRow C j).arity ≤ A) (hA : 0 < A) :
    (stream n C.size A (n+1+C.size) (netRow C)).trace = encode (compile C) := by
  rw [compile, attach_tokens]
  simp only [stream, Schedule.trace_append, copies_trace, Schedule.trace_atom, finLoop_trace]
  congr 1
  apply congrArg ((List.finRange C.size).flatMap)
  funext j
  have hp : (netRow C j).AllSources (· ≤ n+1+C.size) := fun i => by
    have := source_lt C (base := n+1) (wire := Fin.val) (fun i => Nat.lt_succ_of_lt i.isLt) j i
    change (netRow C j).source i < n+1+j.val at this
    omega
  exact (normalized_trace (ha j) hA hp (by omega : n ≤ n+1+C.size)).trans
    (Row.normalize_tokens (netRow C j) (g := n+1+j.val) _ ⟨n, by omega⟩)

private theorem focus_attach_tokens (start : Circuit n base) (s : Script base count)
    (i : Fin (base+count)) :
    encode (focus (attach start count s) i).2 =
      if h : i.val < base then encode (focus start ⟨i.val,h⟩).2 else
        encode start ++ (List.finRange count).flatMap fun j =>
          if base+j.val ≤ i.val then encodeGate (s j).val else [] := by
  induction count with
  | zero => simp [attach]
  | succ count ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [attach]
      apply Eq.trans (b := encode ((attach start count fun i => s i.castSucc).snoc (s (Fin.last count)).val (s (Fin.last count)).property))
      · exact congrArg (fun p : (g : Nat) × Circuit n (g+1) => encode p.2) (focus_last _ _ _)
      rw [show encode ((attach start count fun i => s i.castSucc).snoc (s (Fin.last count)).val (s (Fin.last count)).property) =
        encode (attach start count fun i => s i.castSucc) ++ encodeGate (s (Fin.last count)).val
        by simp [encode, gates, List.append_assoc]]
      rw [attach_tokens]
      have all (j : Fin (count+1)) : base+j.val ≤ base+count := by omega
      simp [Fin.last, Nat.not_lt_of_ge (Nat.le_add_right ..), all, List.finRange_succ_last,
        List.flatMap_append, List.flatMap_map, List.append_assoc]
    · simp only [attach]
      rw [focus_old, ih]
      simp only [Fin.val_castSucc]
      split
      · rfl
      · have past : ¬ base+count ≤ j.val := by omega
        simp [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, Fin.last, past]

/-- Emit just the selected single-output prefix. If the port is a primary
input, finish with one unary identity gate. For a gate output, skip every
subsequent gate without changing any address. -/
def outputStream (n size A P target : Nat) (table : Fin size → Row) :
    Schedule (n + (1+rowTicks A P) + size*rowTicks A P) Token :=
  let head : Schedule (1+rowTicks A P) Token :=
    if target < n then (Schedule.silent 1).append
      (writeRow A P ⟨.atLeast, 1, 1, fun _ => target⟩)
    else (Schedule.atom (.dir .atLeast)).append (Schedule.silent _)
  ((copies n Token.input).append head).append (finLoop size fun j =>
    if n+1+j.val ≤ target then writeRow A P ((table j).normalized n) else Schedule.silent _)

theorem outputStream_correct (C : Net n m) (i : Fin m)
    (ha : ∀ j, (netRow C j).arity ≤ A) (hA : 0 < A) :
    (outputStream n C.size A (n+1+C.size) (port C i).val (netRow C)).trace =
      encode (focus (compile C) (port C i)).2 := by
  have full (j : Fin C.size) : (writeRow A (n+1+C.size) ((netRow C j).normalized n)).trace =
      encodeGate ((script C j).val) := by
    have hp : (netRow C j).AllSources (· ≤ n+1+C.size) := fun u => Nat.le_trans
      (Nat.le_of_lt (source_lt C (fun i => Nat.lt_succ_of_lt i.isLt) j u))
      (Nat.add_le_add_left (Nat.le_of_lt j.isLt) _)
    exact (normalized_trace (ha j) hA hp (by omega : n ≤ n+1+C.size)).trans
      (Row.normalize_tokens _ _ ⟨n, by omega⟩)
  rw [compile, focus_attach_tokens]
  simp only [outputStream, Schedule.trace_append, copies_trace, finLoop_trace]
  generalize ht : (port C i).val = target
  have skipAll : (List.finRange C.size).flatMap (fun _ => ([] : List Token)) = [] := by
    induction List.finRange C.size <;> simp_all
  by_cases input : target < n
  · have skip (j : Fin C.size) : ¬ n+1+j.val ≤ target := by omega
    have w : (writeRow A (n+1+C.size) ⟨.atLeast, 1, 1, fun _ => target⟩).trace =
        Row.tokens ⟨.atLeast, 1, 1, fun _ => target⟩ :=
      row_trace (Nat.le_refl _) hA (fun _ => by change target ≤ _; omega)
    have f : focus (baseCircuit n) (⟨target, by omega⟩ : Fin (n+1)) =
        focus (Circuit.inputs (n := n)) ⟨target,input⟩ := focus_old _ _ _ ⟨target,input⟩
    rw [dite_eq_left (by omega : target < n+1), f]
    simp [input, skip, w, Schedule.trace_append, Row.tokens, List.finRange_succ, focus,
      encode, gates, encodeGate, skipAll]
  · by_cases atOne : target = n
    · clear ht; subst target
      have skip (j : Fin C.size) : ¬ n+1+j.val ≤ n := by omega
      rw [dite_eq_left (Nat.lt_succ_self n)]
      change _ = encode (focus (baseCircuit n) (Fin.last n)).2
      rw [baseCircuit, focus_last]
      simp [skip, skipAll, encode, gates, encodeGate]
    · have past : ¬ target < n+1 := by omega
      simp only [input, ite_false, Schedule.trace_append,
        Schedule.trace_atom, Schedule.trace_silent, List.append_nil, dite_eq_right past]
      congr 1
      apply congrArg ((List.finRange C.size).flatMap)
      funext j
      split <;> simp [full]

/-- The same single-output stream as a compact row table. The first row is
the shared true gate, or a one-wire identity when the selected port is an input. -/
def outputRow (n g target : Nat) (table : Fin g → Row) : Fin (min g (target-n)+1) → Row :=
  Fin.cases (if target < n then ⟨.atLeast,1,1,fun _ => target⟩ else ⟨.atLeast,0,0,Fin.elim0⟩)
    (fun j => (table ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left ..)⟩).normalized n)

theorem outputRow_valid (n g target : Nat) (table : Fin g → Row) (j : Fin (min g (target-n)+1)) :
    (outputRow n g target table j).cutoff ≤ (outputRow n g target table j).arity := by
  refine Fin.cases ?_ (fun t => ?_) j
  · simp only [outputRow, Fin.cases_zero]; split <;> exact Nat.le_refl _
  · simp only [outputRow, Fin.cases_succ, Row.normalized]
    split
    · assumption
    · split <;> exact Nat.zero_le _

private theorem take_rows (f : Fin g → List α) (l : Nat) :
    (List.finRange (min g l)).flatMap (fun j => f ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left ..)⟩) =
    (List.finRange g).flatMap (fun j => if j.val < l then f j else []) := by
  let F (j : Nat) := if hj : j < g then f ⟨j,hj⟩ else []
  have range (a : Nat) : List.range a = (List.finRange a).map Fin.val := by
    apply List.ext_getElem <;> simp
  have eq (a : Nat) : (List.range (min a l)).flatMap F =
      (List.range a).flatMap (fun j => if j < l then F j else []) := by
    induction a with
    | zero => simp
    | succ a ih =>
      by_cases h : a < l
      · rw [Nat.min_eq_left h]
        change (List.map _ _).flatten = (List.map _ _).flatten
        apply congrArg List.flatten
        apply List.map_congr_left
        intro j hj
        simp [Nat.lt_of_lt_of_le (List.mem_range.mp hj) h]
      · have low : l ≤ a := by omega
        simpa [List.range_succ, Nat.min_eq_right low, Nat.min_eq_right (Nat.le_succ_of_le low),
          List.flatMap_append, h] using ih
  simpa [range, List.flatMap_map, F, Nat.lt_of_lt_of_le _ (Nat.min_le_left g l), Fin.isLt]
    using eq g

theorem outputRow_trace (C : Net n m) (i : Fin m) (table : Fin C.size → Row)
    (correct : ∀ j, table j = netRow C j) :
    List.replicate n Token.input ++
      (List.finRange _).flatMap (fun j => (outputRow n C.size (port C i).val table j).tokens) =
      encode (focus (compile C) (port C i)).2 := by
  have rowEq (j : Fin C.size) : ((table j).normalized n).tokens = encodeGate ((script C j).val) := by
    rw [correct]
    exact Row.normalize_tokens _ _ ⟨n, by omega⟩
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  simp only [outputRow, Fin.cases_zero, Fin.cases_succ]
  rw [take_rows (fun j => ((table j).normalized n).tokens)]
  rw [compile, focus_attach_tokens]
  generalize ht : (port C i).val = target
  by_cases input : target < n
  · have skip (j : Fin C.size) : ¬ j.val < target-n := by omega
    have f : focus (baseCircuit n) (⟨target, by omega⟩ : Fin (n+1)) =
        focus (Circuit.inputs (n := n)) ⟨target,input⟩ := focus_old _ _ _ ⟨target,input⟩
    rw [dite_eq_left (by omega : target < n+1), f]
    rw [ite_eq_left input]
    have empty : (List.finRange C.size).flatMap (fun _ => ([] : List Token)) = [] := by induction List.finRange C.size <;> simp_all
    simp [skip, empty, Row.tokens, List.finRange_succ, focus, encode, gates, encodeGate]
  · by_cases atOne : target = n
    · clear ht; subst target
      rw [dite_eq_left (Nat.lt_succ_self n)]
      change _ = encode (focus (baseCircuit n) (Fin.last n)).2
      rw [baseCircuit, focus_last]
      rw [ite_eq_right input]
      simp [Row.tokens, encode, gates, encodeGate]
    · rw [ite_eq_right input, dite_eq_right (by omega : ¬ target < n+1)]
      change List.replicate n Token.input ++ ([.dir .atLeast] ++ _) =
        (List.replicate n Token.input ++ [.dir .atLeast]) ++ _
      rw [List.append_assoc]
      congr 2
      apply congrArg ((List.finRange C.size).flatMap)
      funext j
      rw [rowEq]
      by_cases h : j.val < target-n
      · simp [h, show n+1+j.val ≤ target by omega]
      · simp [h, show ¬ n+1+j.val ≤ target by omega]

/-- At the last physical address the row table serializes every gate, even
when the network has no output ports. -/
theorem outputRow_full (C : Net n m) :
    List.replicate n Token.input ++ (List.finRange _).flatMap
      (fun j => (outputRow n C.size (n+C.size) (netRow C) j).tokens) = encode (compile C) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  simp only [outputRow, Fin.cases_zero, Fin.cases_succ]
  rw [take_rows (fun j => ((netRow C j).normalized n).tokens)]
  rw [compile, attach_tokens]
  simp only [Nat.not_lt.mpr (Nat.le_add_right n C.size), ite_false, Nat.add_sub_cancel_left,
    Fin.isLt, ite_true]
  change List.replicate n Token.input ++ ([.dir .atLeast] ++ _) =
    (List.replicate n Token.input ++ [.dir .atLeast]) ++ _
  rw [List.append_assoc]
  congr 2
  apply congrArg ((List.finRange C.size).flatMap)
  funext j
  exact Row.normalize_tokens _ _ ⟨n,by omega⟩

/-- If all layout parameters fit below B, every clock position, including
the halt tick, is bounded by a cubic polynomial in B. Row access has its
own cost; the clock is independent of the already written output. -/
theorem streamTicks_le (hi : n ≤ B) (hg : g ≤ B) (ha : A ≤ B) (hp : P ≤ B) :
    streamTicks n g A P ≤ 8 * (B+1)^3 := by
  let v := B+1
  have hv : 1 ≤ v := by dsimp [v]; omega
  have hv₂ : v ≤ v*v := by simpa using Nat.mul_le_mul_left v hv
  have hv₃ := Nat.mul_le_mul_right v hv₂
  have a : A ≤ v := by dsimp [v]; omega
  have dims : A*(1+P) ≤ v*v := Nat.mul_le_mul a (by dsimp [v]; omega)
  have row : rowTicks A P ≤ 4*(v*v) := by unfold rowTicks; omega
  have total : g*rowTicks A P ≤ v*(4*(v*v)) := Nat.mul_le_mul (Nat.le_trans hg (Nat.le_succ _)) row
  unfold streamTicks
  change _ ≤ 8*v^3
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm v 4] at *
  omega

theorem stream_clock_fits (hi : n ≤ B) (hg : g ≤ B) (ha : A ≤ B) (hp : P ≤ B) :
    streamTicks n g A P < 2^(3*((B+1).log2+1)+3) := by
  apply Nat.lt_of_le_of_lt (streamTicks_le hi hg ha hp)
  have pow := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := B+1)) (by decide : 3 ≠ 0)
  rw [Nat.pow_add, Nat.pow_mul', show (2:Nat)^3 = 8 by decide, Nat.mul_comm _ 8]
  exact Nat.mul_lt_mul_of_pos_left pow (by decide)

theorem output_clock_fits (hi : n ≤ B) (hg : g+1 ≤ B) (ha : A ≤ B) (hp : P ≤ B) :
    n + (1+rowTicks A P) + g*rowTicks A P < 2^(3*((B+1).log2+1)+3) := by
  have cap := stream_clock_fits hi hg ha hp
  unfold streamTicks at cap
  rw [Nat.succ_mul] at cap
  omega

#print axioms stream_correct
#print axioms outputStream_correct
#print axioms stream_clock_fits
end Threshold.Layout
