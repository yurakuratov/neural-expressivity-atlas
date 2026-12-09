import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdLayout

/-! Turn addressed threshold rows into a §3 prefix circuit. An out-of-range
threshold is constant. One shared true node suffices to express both constants
using only legal cutoff fields, including for networks with zero inputs. -/
namespace Threshold.Layout
open Prefix
open SharedDNF (Word)

abbrev LegalGate (g : Nat) := {a : Gate g // a.cutoff ≤ a.inputs.length}

def Row.lower (r : Row) (h : r.AllSources (· < g)) (one : Fin g) : LegalGate g :=
  if ok : r.cutoff ≤ r.arity then
    ⟨⟨r.direction, r.cutoff, List.ofFn (fun i => ⟨r.source i, h i⟩)⟩, by simpa using ok⟩
  else match r.direction with
    | .atMost => ⟨⟨.atLeast, 0, []⟩, Nat.zero_le _⟩
    | .atLeast => ⟨Gate.notGate one, Nat.zero_le _⟩

theorem Row.lower_eval (r : Row) (h : r.AllSources (· < g)) (one : Fin g)
    (mem : Nat → Bool) (hon : mem one = true) :
    (r.lower h one).val.eval (fun i => mem i) = r.eval mem := by
  have count : (List.ofFn (mem ∘ r.source)).count true ≤ r.arity :=
    by simpa using (List.count_le_length (a := true) (l := List.ofFn (mem ∘ r.source)))
  unfold lower
  split
  · unfold Gate.eval Row.eval
    have eq : (List.ofFn fun i => (⟨r.source i, h i⟩ : Fin g)).countP (fun i => mem i.val) =
        (List.ofFn (mem ∘ r.source)).count true := by
      rw [← count_true]
      congr 1
      apply List.ext_getElem <;> simp [Function.comp_def]
    rw [eq]; rfl
  · cases d : r.direction <;> simp [Gate.eval, Gate.notGate, hon, Row.eval, d] <;> omega

private theorem max_le (xs : List Nat) (h : ∀ i ∈ xs, i ≤ b) : xs.foldr max 0 ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    exact Nat.max_le.mpr ⟨h _ (by simp), ih (fun i hi => h _ (by simp [hi]))⟩

theorem Row.lower_level (r : Row) (h : r.AllSources (· < g)) (one : Fin g)
    (level : Nat → Nat) (anchor : r.cutoff ≤ r.arity ∨ level one ≤ b)
    (bound : r.AllSources (fun i => level i ≤ b)) :
    GateLevel (r.lower h one).val (fun i => level i) ≤ b+1 := by
  apply Nat.succ_le_succ
  apply max_le
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  unfold lower at hi
  split at hi
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hi; exact bound s
  · cases dir : r.direction <;> simp_all [Gate.notGate]

abbrev Script (base count : Nat) := (j : Fin count) → LegalGate (base+j.val)

def attach (start : Circuit n base) : (count : Nat) → Script base count → Circuit n (base+count)
  | 0, _ => start
  | count+1, f =>
    let a := f (Fin.last count)
    (attach start count (fun i => f i.castSucc)).snoc a.val a.property

private def toNatFn (default : α) (f : Fin g → α) (j : Nat) :=
  if h : j < g then f ⟨j, h⟩ else default

@[simp] private theorem toNatFn_apply (v : Fin g → α) (i : Fin g) :
    toNatFn d v i.val = v i := dite_eq_left i.isLt

private theorem attached_equations (start : Circuit n base) (s : Script base count)
    (ann : {a : Nat} → Circuit n a → Fin a → α)
    (localValue : {a : Nat} → Gate a → (Fin a → α) → α)
    (snoc : ∀ {a} (c : Circuit n a) (gate : LegalGate a),
      ann (c.snoc gate.val gate.property) = appendValue (ann c) (localValue gate.val (ann c)))
    (default : α) :
    let val := toNatFn default (ann (attach start count s))
    (∀ i : Fin base, val i = ann start i) ∧
    (∀ j : Fin count, val (base+j.val) = localValue (s j).val (fun i => val i)) := by
  induction count with
  | zero => exact ⟨fun i => toNatFn_apply _ _, fun j => j.elim0⟩
  | succ count ih =>
    let prev := attach start count (fun i => s i.castSucc)
    let old := toNatFn default (ann prev)
    let curr := toNatFn default (ann (attach start (count+1) s))
    have prior (i : Fin (base+count)) : curr i.val = old i.val := by
      change toNatFn _ (ann (prev.snoc _ _)) _ = _
      rw [snoc prev (s (Fin.last count))]
      have eq : toNatFn default (appendValue (ann prev) (localValue (s (Fin.last count)).val (ann prev)))
          i.castSucc.val = _ := toNatFn_apply _ _
      exact eq.trans ((Fin.lastCases_castSucc ..).trans (toNatFn_apply _ i).symm)
    obtain ⟨source, gates⟩ := ih (fun i => s i.castSucc)
    refine ⟨fun i => (prior ⟨i.val, by omega⟩).trans (source i), ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change curr (base+count) = _
      have endpos : curr (base+count) = localValue (s (Fin.last count)).val (ann prev) := by
        change toNatFn _ (ann (prev.snoc _ _)) _ = _
        rw [snoc prev (s (Fin.last count))]
        exact (toNatFn_apply _ (Fin.last _)).trans (Fin.lastCases_last ..)
      rw [endpos]
      apply congrArg (localValue _)
      funext i
      exact ((prior i).trans (toNatFn_apply _ i)).symm
    · change curr (base+i.val) = _
      refine ((prior ⟨base+i.val, by omega⟩).trans (gates i)).trans ?_
      apply congrArg (localValue _)
      funext u
      exact (prior ⟨u.val, by have := u.isLt; omega⟩).symm

def baseCircuit (n : Nat) : Circuit n (n+1) :=
  Circuit.inputs.snoc ⟨.atLeast, 0, []⟩ (Nat.zero_le _)

def netRow (C : Net n m) := row C (n+1) Fin.val

def script (C : Net n m) : Script (n+1) C.size := fun j =>
  (netRow C j).lower (source_lt C (fun i => Nat.lt_succ_of_lt i.isLt) j) ⟨n, by omega⟩

/-- All primary inputs, one shared true node, then exactly the network's
gates. The designated output addresses may coincide or name primary inputs. -/
def compile (C : Net n m) : Circuit n (n+1+C.size) := attach (baseCircuit n) _ (script C)

def port (C : Net n m) (i : Fin m) : Fin (n+1+C.size) :=
  ⟨output C (n+1) Fin.val i, output_lt C (fun j => Nat.lt_succ_of_lt j.isLt) i⟩

def valueAt (C : Net n m) (x : Word n) := toNatFn false (Prefix.eval (compile C) x)
def levelAt (C : Net n m) := toNatFn 0 (levels (compile C))

private theorem eval_eqs (C : Net n m) (x : Word n) :
    (∀ i : Fin (n+1), valueAt C x i = Prefix.eval (baseCircuit n) x i) ∧
    (∀ j : Fin C.size, valueAt C x (n+1+j.val) = (script C j).val.eval (fun i => valueAt C x i)) :=
  attached_equations (baseCircuit n) (script C) (fun c => Prefix.eval c x)
    Gate.eval (fun _ _ => rfl) false

private theorem depth_eqs (C : Net n m) :
    (∀ i : Fin (n+1), levelAt C i = levels (baseCircuit n) i) ∧
    (∀ j : Fin C.size, levelAt C (n+1+j.val) = GateLevel (script C j).val (fun i => levelAt C i)) :=
  attached_equations (baseCircuit n) (script C) levels GateLevel (fun _ _ => rfl) 0

theorem compile_eval (C : Net n m) (x : Word n) (i : Fin m) :
    Prefix.eval (compile C) x (port C i) = C.eval x i := by
  let mem := valueAt C x
  obtain ⟨base, hs⟩ := eval_eqs C x
  have one : mem n = true :=
    (base (Fin.last n)).trans (by simp [baseCircuit, Prefix.eval, Gate.eval, appendValue])
  have inputs : mem ∘ Fin.val (n := n) = x := by
    funext j
    exact (base j.castSucc).trans (by simp [baseCircuit, Prefix.eval, appendValue])
  have gates (j : Fin C.size) : mem (n+1+j.val) = (netRow C j).eval mem :=
    (hs j).trans (Row.lower_eval _ _ _ mem one)
  have result := eval_output C mem gates
  rw [inputs] at result
  exact (toNatFn_apply (d := false) _ (port C i)).symm.trans (congrFun result i)

theorem input_level (C : Net n m) (i : Fin n) : levelAt C i.val = 0 :=
  ((depth_eqs C).1 i.castSucc).trans (by simp [baseCircuit, levels, appendValue])

theorem gate_level (C : Net n m) (j : Fin C.size) (b : Nat)
    (ok : (netRow C j).cutoff ≤ (netRow C j).arity ∨ 1 ≤ b)
    (h : (netRow C j).AllSources (fun i => levelAt C i ≤ b)) : levelAt C (n+1+j.val) ≤ b+1 := by
  obtain ⟨base, hs⟩ := depth_eqs C
  have anchor : levelAt C n = 1 := (base (Fin.last n)).trans (by simp [baseCircuit, levels, GateLevel, appendValue])
  exact Nat.le_trans (Nat.le_of_eq (hs j)) (Row.lower_level _ _ _ _ (ok.imp_right (fun hb => Nat.le_trans (Nat.le_of_eq anchor) hb)) h)

theorem compile_depth (C : Net n m) (i : Fin m) :
    levels (compile C) (port C i) ≤ 1 + C.depth := by
  have bound := levels_output C (levelAt C) (D := 1) (floor := 1) (base := n+1) (wire := Fin.val)
    (fun j => by rw [input_level]; decide) (covered_of_le _ (Nat.le_refl _)) (fun j b hb => gate_level C j b hb.symm) i
  exact Nat.le_trans (Nat.le_of_eq (toNatFn_apply (d := 0) _ (port C i)).symm) bound

theorem compile_depth_of_covered (C : Net n m) (h : Covered C 0 1) (i : Fin m) :
    levels (compile C) (port C i) ≤ C.depth := by
  have bound := levels_output C (levelAt C) (D := 0) (floor := 1) (base := n+1) (wire := Fin.val)
    (fun j => Nat.le_of_eq (input_level C j)) h (fun j b hb => gate_level C j b hb.symm) i
  exact Nat.le_trans (Nat.le_of_eq (toNatFn_apply (d := 0) _ (port C i)).symm)
    (by simpa only [Nat.zero_add, levelAt, port] using bound)

#print axioms compile_depth_of_covered
#print axioms compile_eval
#print axioms compile_depth
end Threshold.Layout
