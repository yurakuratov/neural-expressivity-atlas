module

public import Research.LanguageFamilies.CopyBit
public import Research.LanguageFamilies.ScanPeriod

@[expose] public section

/-!
p = k + 1 data bits and one temporary bit. Reading b stores bit zero in
the temporary. The next p letters a copy values from each successor
one slot to the left. The auxiliary control only sees a bounded suffix.
-/
namespace NNExpressivity.Families.Rotate
open NumericDelta DeltaCopy
noncomputable section

abbrev Phase (k : ℕ) := Fin (k+1)
abbrev Index (k : ℕ) := Fin (k+2)
abbrev Tape (k : ℕ) := Index k → Bool
abbrev State (k : ℕ) := Phase k × Tape k

def block (k : ℕ) : List Char := 'b' :: List.replicate (k+1) 'a'

variable {k : ℕ}

def tick (i : Phase k) (a : Char) : Phase k :=
  if a = 'b' then 0 else ⟨min k (i.val+1),by omega⟩

def src (i : Phase k) (a : Char) : Index k := if a = 'b' then 0 else i.succ

def dst (i : Phase k) (a : Char) : Index k := if a = 'b' then Fin.last (k+1) else i.castSucc

theorem different (i : Phase k) (a : Char) : src i a ≠ dst i a := by
  intro e
  have eq := congrArg Fin.val e
  by_cases h : a = 'b' <;> simp [src,dst,h] at eq

def advance (s : State k) (a : Char) : State k :=
  (tick s.1 a,fun j => if j = dst s.1 a then s.2 (src s.1 a) else s.2 j)

def net (k : ℕ) : Recurrent Char (State k) where
  init := (0,fun j => decide (j.val = 0))
  update := advance
  read := fun s => s.2 0

def rotator (k : ℕ) (α : ℝ) : RoundedDelta (Phase k) Bool 1 1 (k+2) where
  init := (0,fun _ _ => (net k).init.2)
  decode := dec
  encode := enc
  control a h := (tick h a,fun _ => instruction α (src h a) (dst h a))
  read s := s.2 0 0 0

def unpack (s : DeltaNet.Fixed (Phase k) Bool 1 1 (k+2)) : State k :=
  (s.1,s.2 0 0)

theorem rotator_exact (k : ℕ) (α : ℝ) (ha : 99/100 ≤ α) (ha' : α ≤ 1) :
    (rotator k α).machine.accepts = (net k).accepts := by
  have eq (w : List Char) :
      unpack ((rotator k α).machine.run w) = (net k).run w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [show (rotator k α).machine.run (w ++ [a]) =
          (rotator k α).machine.update ((rotator k α).machine.run w) a by
          simp only [Recurrent.run,List.foldl_append,List.foldl_cons,List.foldl_nil],
        show (net k).run (w ++ [a]) = advance ((net k).run w) a by
          simp only [Recurrent.run,List.foldl_append,List.foldl_cons,List.foldl_nil]; rfl,← ih]
      refine Prod.ext rfl (funext fun j => ?_)
      exact DeltaCopy.copy α ha ha' _ _ (different _ a)
        (((rotator k α).machine.run w).2 0 0) j
  ext w
  change (unpack ((rotator k α).machine.run w)).2 0 = true ↔ ((net k).run w).2 0 = true
  rw [eq]

end
end NNExpressivity.Families.Rotate

/-!
Reading one block rotates the k + 1 data bits by one slot. After b and
then r letters a, the first r slots hold their successors modulo k + 1,
the later data slots are unchanged and the temporary slot holds the
old bit zero.
-/
namespace NNExpressivity.Families.Rotate

theorem rotated_slot {k : ℕ} (s : State k) (a : Char) (j : Index k) :
    (advance s a).2 j = if j = dst s.1 a then s.2 (src s.1 a) else s.2 j := rfl

theorem tick_b_val {k : ℕ} (i : Phase k) : (tick i 'b').val = 0 := by
  simp [tick]

theorem tick_a_val {k : ℕ} (i : Phase k) :
    (tick i 'a').val = min k (i.val+1) := by
  simp [tick]

theorem dst_b_val {k : ℕ} (i : Phase k) : (dst i 'b').val = k+1 := by
  simp [dst]

theorem dst_a_val {k : ℕ} (i : Phase k) : (dst i 'a').val = i.val := by
  simp [dst]

theorem src_b_eq {k : ℕ} (i : Phase k) : src i 'b' = 0 := by
  simp [src]

theorem src_a_val {k : ℕ} (i : Phase k) : (src i 'a').val = i.val+1 := by
  simp [src]

theorem foldl_replicate_snoc {σ : Type*} (f : σ → Char → σ) (r : ℕ) :
    ∀ s : σ, (List.replicate (r+1) 'a').foldl f s =
      f ((List.replicate r 'a').foldl f s) 'a' := by
  induction r with
  | zero => intro s; rfl
  | succ r ih => intro s; exact ih (f s 'a')

/-- The state `t` is reached from `s` by b followed by r letters a. -/
abbrev RotatedStage {k : ℕ} (s t : State k) (r : ℕ) : Prop :=
  t.1.val = min k r ∧ ∀ j : Index k, t.2 j =
    if j.val < r then
      s.2 ⟨(j.val+1) % (k+1),Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.succ_pos k))⟩
    else if j.val = k+1 then s.2 0 else s.2 j

theorem rotated_start {k : ℕ} (s : State k) :
    RotatedStage s (advance s 'b') 0 := by
  refine ⟨?_,fun j => ?_⟩
  · have h := tick_b_val s.1
    change (tick s.1 'b').val = min k 0
    omega
  · rw [rotated_slot]
    by_cases e : j = dst s.1 'b'
    · have h : j.val = k+1 := (congrArg Fin.val e).trans (dst_b_val s.1)
      rw [ite_eq_left e,src_b_eq,ite_eq_right (Nat.not_lt_zero j.val),ite_eq_left h]
    · have h : ¬ j.val = k+1 :=
        fun h => e (Fin.ext (h.trans (dst_b_val s.1).symm))
      rw [ite_eq_right e,ite_eq_right (Nat.not_lt_zero j.val),ite_eq_right h]

theorem rotated_step {k : ℕ} (s t : State k) (r : ℕ) (hr : r+1 ≤ k+1)
    (ht : RotatedStage s t r) : RotatedStage s (advance t 'a') (r+1) := by
  obtain ⟨hc,hm⟩ := ht
  have hcr : t.1.val = r := by omega
  refine ⟨?_,fun j => ?_⟩
  · have h := tick_a_val t.1
    change (tick t.1 'a').val = min k (r+1)
    omega
  · rw [rotated_slot]
    by_cases e : j = dst t.1 'a'
    · have hj : j.val = r :=
        (congrArg Fin.val e).trans ((dst_a_val t.1).trans hcr)
      have hsrc : (src t.1 'a').val = r+1 := by
        have h := src_a_val t.1
        omega
      rw [ite_eq_left e,ite_eq_left (show j.val < r+1 by omega),hm (src t.1 'a'),
        ite_eq_right (show ¬ (src t.1 'a').val < r by omega)]
      by_cases hk : r = k
      · rw [ite_eq_left (show (src t.1 'a').val = k+1 by omega)]
        have hz : (0 : Index k).val = 0 := rfl
        have hv : (j.val+1) % (k+1) = 0 := by
          rw [hj,hk,Nat.mod_self]
        exact congrArg s.2 (Fin.ext (hz.trans hv.symm))
      · rw [ite_eq_right (show ¬ (src t.1 'a').val = k+1 by omega)]
        have hv : (j.val+1) % (k+1) = r+1 := by
          rw [hj]
          exact Nat.mod_eq_of_lt (by omega)
        exact congrArg s.2 (Fin.ext (hsrc.trans hv.symm))
    · have hj : ¬ j.val = r :=
        fun h => e (Fin.ext (h.trans ((dst_a_val t.1).trans hcr).symm))
      rw [ite_eq_right e,hm j]
      by_cases hl : j.val < r
      · rw [ite_eq_left hl,ite_eq_left (show j.val < r+1 by omega)]
      · rw [ite_eq_right hl,ite_eq_right (show ¬ j.val < r+1 by omega)]

theorem rotated_after {k : ℕ} (s : State k) (r : ℕ) (hr : r ≤ k+1) :
    RotatedStage s
      ((List.replicate r 'a').foldl advance (advance s 'b')) r := by
  induction r with
  | zero => exact rotated_start s
  | succ r ih =>
    rw [foldl_replicate_snoc advance r (advance s 'b')]
    exact rotated_step s _ r hr (ih (by omega))

theorem rotated {k : ℕ} (s : State k) (i : Phase k) :
    ((block k).foldl advance s).2 i.castSucc =
      s.2 ⟨(i.val+1) % (k+1),Nat.lt_succ_of_lt (Nat.mod_lt (i.val+1) (Nat.succ_pos k))⟩ := by
  obtain ⟨_,hm⟩ := rotated_after s (k+1) (Nat.le_refl (k+1))
  have h := hm i.castSucc
  exact h.trans (ite_eq_left (show i.castSucc.val < k+1 from i.isLt))

end NNExpressivity.Families.Rotate

/-!
The phase of the rotating controller is determined by a suffix of k letters.
Hence the gated delta machine with exact nearest-value rounding belongs to
the window class with numeric rounding.
-/
namespace NNExpressivity.Families.Rotate
open NumericDelta DeltaCopy
noncomputable section

/-- Two phases merge once the counter has had time to saturate. A letter b
resets both phases, and any other letter increases both up to the cap k. -/
theorem tick_merge {k : ℕ} (xs : List Char) (p q : Phase k)
    (h : k ≤ xs.length + min p.val q.val) :
    xs.foldl tick p = xs.foldl tick q := by
  induction xs generalizing p q with
  | nil =>
    have hp := p.isLt
    have hq := q.isLt
    simp only [List.length_nil] at h
    change p = q
    apply Fin.ext
    omega
  | cons a xs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    by_cases ha : a = 'b'
    · have e (r : Phase k) : tick r a = 0 := ite_eq_left ha
      rw [e p, e q]
    · have e (r : Phase k) : (tick r a).val = min k (r.val + 1) := by
        have hr : tick r a = ⟨min k (r.val + 1), by omega⟩ := ite_eq_right ha
        exact congrArg Fin.val hr
      apply ih
      rw [e p, e q]
      simp only [List.length_cons] at h
      omega

theorem tick_local (k : ℕ) : Local (tick (k:=k)) :=
  ⟨k, fun xs h p q => tick_merge xs p q (by omega)⟩

theorem numeric (k : ℕ) {decay : Set ℝ} (α : ℝ) (ha : 99/100 ≤ α) (ha' : α ≤ 1)
    (hd : α ∈ decay) : (net k).accepts ∈ Window decay true := by
  refine ⟨Phase k, Bool, inferInstance, inferInstance, 1, 1, k+2, rotator k α,
    tick_local k, ?_, rotator_exact k α ha ha'⟩
  intro s
  refine ⟨⟨fun a i => ⟨?_, ?_, hd, ?_⟩⟩, fun _ => ⟨dec_injective, dec_minimizes⟩⟩
  · exact DeltaCopy.norm α (src s.1 a) (dst s.1 a) (different s.1 a)
  · change 0 < α
    linarith
  · change (19/20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    exact ⟨by norm_num, by norm_num⟩

end
end NNExpressivity.Families.Rotate

/-! Block periods separate rounded delta memories from local cell
tables over any one fixed alphabet. -/
namespace NNExpressivity.Families.Rotate

open Periods NumericDelta

theorem bit (k n : ℕ) (i : Phase k) :
    ((net k).run (copies (block k) n)).2 i.castSucc =
      decide ((n+i.val) % (k+1) = 0) := by
  induction n generalizing i with
  | zero =>
    change decide (i.val = 0) = decide ((0+i.val) % (k+1) = 0)
    rw [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [run_next]
    let j : Phase k := ⟨(i.val+1) % (k+1),Nat.mod_lt _ (Nat.succ_pos k)⟩
    change ((block k).foldl advance ((net k).run (copies (block k) n))).2 i.castSucc = _
    rw [rotated]
    change ((net k).run (copies (block k) n)).2 j.castSucc = _
    rw [ih]
    have eq : (n+j.val) % (k+1) = (n+1+i.val) % (k+1) := by
      change (n+(i.val+1) % (k+1)) % (k+1) = _
      rw [Nat.add_mod_mod,show n+(i.val+1) = n+1+i.val by omega]
    rw [eq]

theorem period_iff (k n : ℕ) :
    copies (block k) n ∈ (net k).accepts ↔ n % (k+1) = 0 := by
  have hn := bit k n 0
  change ((net k).run (copies (block k) n)).2 0 = true ↔ _
  exact (iff_of_eq (congrArg (· = true) hn)).trans decide_eq_true_iff

theorem outside (V : Type) [Fintype V] :
    (net (Fintype.card V).factorial).accepts ∉ Mamba1 V := by
  let k := (Fintype.card V).factorial
  rintro ⟨T,h,n,w,M,e⟩
  let r := w + Fintype.card V + 1
  let t := r * (k+1)
  have ht : r ≤ t := by unfold t; rw [Nat.mul_succ]; omega
  have cond := block_period M (block k) (List.cons_ne_nil _ _) t ht
  change (M.machine.accepts = (net k).accepts) at e
  rw [e,period_iff,period_iff] at cond
  have hp := Nat.factorial_pos (Fintype.card V)
  have he : (t+k) % (k+1) = 0 := cond.mp (Nat.mul_mod_left r (k+1))
  rw [Nat.add_mod,show t % (k+1) = 0 from Nat.mul_mod_left r (k+1),Nat.zero_add,
    Nat.mod_mod,Nat.mod_eq_of_lt (Nat.lt_succ_self k)] at he
  exact (Nat.ne_of_gt hp) he

theorem numeric_not_scan (V : Type) [Fintype V] {decay : Set ℝ}
    (α : ℝ) (ha : 99/100 ≤ α) (ha' : α ≤ 1) (hd : α ∈ decay) :
    ¬ Window decay true ⊆ Mamba1 V :=
  fun sub => outside V (sub (numeric _ α ha ha' hd))

end NNExpressivity.Families.Rotate
