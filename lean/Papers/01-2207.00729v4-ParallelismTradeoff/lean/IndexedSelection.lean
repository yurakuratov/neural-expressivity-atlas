import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdLayout

/-! Enumerate the incoming wires of a filtered unbounded-fan-in gate by
rescanning candidate numbers. The cursor, number of retained candidates and
selected address suffice; no list of matching candidates is stored. -/
namespace Threshold.Layout

structure MatchState where
  hits : Nat
  selected : Nat
  deriving DecidableEq, Repr

def MatchState.next (s : MatchState) (wanted cursor : Nat) (keep : Bool) :=
  if keep then ⟨s.hits+1, if s.hits = wanted then cursor else s.selected⟩ else s

/-- State after the first t steps of a scan, starting with two zero registers. -/
def scan (keep : Nat → Bool) (wanted : Nat) : Nat → MatchState
  | 0 => ⟨0,0⟩
  | t+1 => (scan keep wanted t).next wanted t (keep t)

theorem scan_hits (keep : Nat → Bool) (wanted t : Nat) :
    (scan keep wanted t).hits = ((List.range t).filter keep).length := by
  induction t with
  | zero => rfl
  | succ t ih => cases h : keep t <;> simp [scan, MatchState.next, List.range_succ, h, ih]

theorem scan_select (keep : Nat → Bool) (wanted t : Nat)
    (h : wanted < ((List.range t).filter keep).length) :
    (scan keep wanted t).selected = ((List.range t).filter keep)[wanted] := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    cases hit : keep t
    · simpa [List.range_succ, hit, scan, MatchState.next] using ih (by simpa [List.range_succ, hit] using h)
    · simp only [scan, MatchState.next, hit, ite_true, scan_hits]
      simp only [List.range_succ, List.filter_append, List.filter_cons, hit, ite_true, List.filter_nil]
      rw [List.getElem_append]
      split
      · rename_i eq; have last : ¬ wanted < ((List.range t).filter keep).length := by omega
        simp [last]
      · rename_i ne
        have low : wanted < ((List.range t).filter keep).length := by
          simp [List.range_succ, hit] at h; omega
        simp [low, ih low]

theorem scan_registers (keep : Nat → Bool) (wanted t : Nat) :
    (scan keep wanted t).hits ≤ t ∧ (scan keep wanted t).selected ≤ t := by
  induction t with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ t ih =>
    cases flag : keep t <;> simp only [scan, MatchState.next, flag, ite_false, ite_true, Bool.false_eq_true]
    · exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
    · split <;> omega

private theorem range_vals (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- A raw OR gate whose wires come from matching indices below a known
bound. The predicate and address functions can be supplied by local programs. -/
def Row.selected (bound : Nat) (keep : Nat → Bool) (address : Nat → Nat) : Row :=
  ⟨.atLeast, 1, (scan keep 0 bound).hits, fun i => address (scan keep i.val bound).selected⟩

/-- Correctness of index-based selection for ordinary list-based threshold
banks, including an empty list of matches. -/
theorem selected_ofGate (keep : Nat → Bool) (addr : Fin b → Fin n)
    (address : Nat → Nat) (wire : Fin n → Nat) (haddr : ∀ i, address i.val = wire (addr i)) :
    Row.selected b keep address = Row.ofGate
      (Gate.orGate (((List.finRange b).filter (fun i => keep i.val)).map addr)) wire := by
  let xs := (List.finRange b).filter fun i => keep i.val
  have eq : (List.range b).filter keep = xs.map Fin.val := by
    rw [range_vals, List.filter_map]; rfl
  have len : (scan keep 0 b).hits = (xs.map addr).length := by simp [scan_hits, eq]
  have point (i : Fin (scan keep 0 b).hits) (j : Fin (xs.map addr).length) (same : i.val = j.val) :
      address (scan keep i.val b).selected = wire ((xs.map addr).get j) := by
    have hi : i.val < ((List.range b).filter keep).length := scan_hits keep 0 b ▸ i.isLt
    rw [scan_select keep i.val b hi]
    simp only [eq, List.getElem_map, List.get_eq_getElem]
    simp only [haddr, same]
  exact Row.eq_of_fields rfl rfl len point

#print axioms selected_ofGate
end Threshold.Layout
