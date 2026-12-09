import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PointerOwnership

/-! Count the true occurrences for a single output gate. Each incoming
wire has its own representative even when two wires have the same source. -/
namespace Threshold.Prefix.PointerSlots
open AdviceGrid (bits)
open BoundaryAttention (observeWindow packed)
open SharedDNF (Word)

def pick (w : List Token) (n t : Nat) : Option Nat := do
  let p ← origin w n t
  if t=representative (bits w.length) p (localSource w n t p) then some p else none

theorem pick_spec (w : List Token) (n t p : Nat) :
    pick w n t=some p ↔ pointerAt w n p ∧ t=slotFor w n p := by
  constructor
  · intro h
    unfold pick at h
    cases eq : origin w n t with
    | none => rw [eq] at h; contradiction
    | some q =>
      rw [eq] at h
      change (if t=_ then some q else none)=some p at h
      split at h
      next same =>
        obtain rfl := Option.some.inj h
        rw [local_source _ _ _ _ eq] at same
        exact ⟨((origin_spec ..).1 eq).1,same⟩
      next => contradiction
  · rintro ⟨ptr,rfl⟩
    have found := (slot_correct _ _ _ ptr).1
    unfold pick; rw [found]
    change (if slotFor w n p=_ then some p else none)=some p
    rw [local_source _ _ _ _ found]; simp [slotFor]

/-- Only the window request depends on the residual position and symbol.
All length, origin, right-boundary and packed-window heads run in parallel.
The remaining tests are local to the token. -/
def active (w : List Token) (n out t : Nat) :=
  match pick w n t with
  | none => false
  | some p =>
    let j := localSource w n t p
    decide (owner w t=out ∧ j<n) &&
      (packed w.length n (observeWindow w (rawRequest w t))).testBit ((stop w n+j)%bits w.length)

def inputBit (x : Word n) (j : Nat) := if hj : j<n then x ⟨j,hj⟩ else false

def wanted (c : Circuit n g) (x : Word n) (out p : Nat) :=
  let w := cvp c x
  decide (p<stop w n ∧ Routing.raw w p=.arg ∧ owner w p=out) && inputBit x (source w n p)

theorem active_spec (c : Circuit n g) (x : Word n) (out t : Nat) :
    let w := cvp c x
    active w n out t ↔ ∃ p, wanted c x out p ∧ t=slotFor w n p := by
  intro w
  have agreeAt (p : Nat) (hit : pick w n t=some p) :
       active w n out t=wanted c x out p := by
    obtain ⟨ptr,loc⟩ := (pick_spec _ _ _ _).1 hit
    have prop := slot_correct w n p ptr
    rw [←loc] at prop
    have localEq := local_source _ _ _ _ prop.1
    have ownerEq := rank_same _ _ _ _ prop.1
    let j := source w n p
    change (match pick w n t with | none => false | some q => _)=_
    simp only [hit,localEq,ownerEq]
    change (decide (owner w p=out ∧ j<n) && _)=(decide (p<stop w n ∧ Routing.raw w p=.arg ∧ owner w p=out) && inputBit x j)
    by_cases under : j<n
    · have read := BoundaryAttention.assignment_bit c x ⟨j,under⟩ (rawRequest w t) prop.2
      change (packed w.length n (observeWindow w (rawRequest w t))).testBit ((stop w n+j)%bits w.length)=_ at read
      rw [read]; simp [ptr.1,ptr.2,inputBit,under]
    · simp [under,inputBit]
  constructor
  · intro h
    cases found : pick w n t with
    | none => simp [active,found] at h
    | some p => exact ⟨p,agreeAt p found ▸ h,((pick_spec ..).1 found).2⟩
  · rintro ⟨p,accept,loc⟩
    have ptr : pointerAt w n p := by
      obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp accept
      have facts := of_decide_eq_true ok
      exact ⟨facts.1,facts.2.1⟩
    exact (agreeAt p ((pick_spec ..).2 ⟨ptr,loc⟩)).symm ▸ accept

private theorem count_once (xs : List Nat) (nd : xs.Nodup) (j : Nat) :
    xs.count j=if j∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    by_cases eq : a=j
    · subst a; simp [ih unique,fresh]
    · simp [ih unique,eq,Ne.symm eq]

theorem counts_match (c : Circuit n g) (x : Word n) (out : Nat) :
    let w := cvp c x
    (List.range w.length).countP (active w n out)=(List.range w.length).countP (wanted c x out) := by
  intro w
  let xs := (List.range w.length).filter (wanted c x out)
  let ys := (List.range w.length).filter (active w n out)
  let rep := slotFor w n
  have ptr (p : Nat) (mem : p∈xs) : pointerAt w n p := by
    obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2
    have facts := of_decide_eq_true ok
    exact ⟨facts.1,facts.2.1⟩
  have nd : (xs.map rep).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb ab eq
    have fitA : a<xs.length := by simpa using ha
    have fitB : b<xs.length := by simpa using hb
    have A := (slot_correct _ _ _ (ptr _ (List.getElem_mem fitA))).1
    have B := (slot_correct _ _ _ (ptr _ (List.getElem_mem fitB))).1
    simp only [List.getElem_map] at eq
    change slotFor w n xs[a]=slotFor w n xs[b] at eq
    rw [eq,B] at A
    have unique : xs.Nodup := List.nodup_range.filter _
    exact (List.pairwise_iff_getElem (l:=xs)).mp unique a b fitA fitB ab (Option.some.inj A).symm
  have same (t : Nat) : t∈ys ↔ t∈xs.map rep := by
    constructor
    · intro mem
      obtain ⟨p,hit,whereAt⟩ := (active_spec c x out t).1 (List.mem_filter.mp mem).2
      obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp hit
      have facts := of_decide_eq_true ok
      have bound : p<w.length := Nat.lt_of_lt_of_le facts.1 (Nat.sub_le ..)
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr bound,hit⟩,whereAt.symm⟩
    · intro mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      have found := (slot_correct _ _ _ (ptr p hp)).1
      have upper := ((origin_spec ..).1 found).2.2
      have fin := (segment _ _ _ (ptr p hp)).1
      have bound : rep p<w.length := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt upper fin) (Nat.sub_le ..)
      exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,(active_spec c x out _).2 ⟨p,(List.mem_filter.mp hp).2,rfl⟩⟩
  have perm : ys.Perm (xs.map rep) := List.perm_iff_count.mpr fun t => by
    rw [count_once ys (List.nodup_range.filter _) t,count_once _ nd t]
    simp only [same t]
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact perm.length_eq.trans (List.length_map rep)

#print axioms active_spec
#print axioms counts_match
end Threshold.Prefix.PointerSlots
