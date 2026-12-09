import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceAttention

namespace Threshold.Prefix.AdviceGrid

/-- Count selected columns in one row of the threshold lane. -/
theorem count_below (n t : Nat) :
    (List.range n).countP (fun j => decide (j<t))=min n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : n<t <;> simp [h] <;> omega

theorem count_column (n j : Nat) (v : Nat → Bool) :
    (List.range n).countP (fun i => decide (j=i) && v i)=if j<n then (v j).toNat else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases eq : j=n
    · subst j; cases h : v n <;> simp [h]
    · by_cases lt : j<n <;> simp [eq,lt,show (j<n+1)=(j<n) by apply propext; omega]

def activeWire (w : Nat) (sources : List (Fin g)) (v : Nat → Bool) (i : Nat) :=
  (((sources[i/w]?).map Fin.val)==some (i%w)) && v (i%w)

/-- Every listed occurrence occupies its own block of w columns. A source
listed twice therefore contributes twice to the threshold count. -/
theorem count_wires (w : Nat) (sources : List (Fin g)) (v : Nat → Bool)
    (size : sources.length≤w) (nodes : g≤w) (pos : 0<w) :
    (List.range (w*w)).countP (activeWire w sources v)=sources.countP (fun j => v j.val) := by
  have prefixCount (t : Nat) : (List.range (w*t)).countP (activeWire w sources v)=
      (sources.take t).countP (fun j => v j.val) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,List.range_add,List.countP_append,ih,List.take_add_one,List.countP_append]
      apply Nat.add_left_cancel_iff.mpr
      rw [List.countP_map]
      let source := sources[t]?
      have cols : (List.range w).countP (activeWire w sources v ∘ (w*t+·))=
          (List.range w).countP (fun j => (source.map Fin.val==some j) && v j) := by
        apply List.countP_congr
        intro j hj; have h := List.mem_range.mp hj
        simp [activeWire,Function.comp_apply,Nat.mul_add_div pos,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,source]
      rw [cols]
      change _=source.toList.countP _
      cases eq : source with
      | none => simp
      | some j =>
        have fit := Nat.lt_of_lt_of_le j.isLt nodes
        simp only [Option.map_some,Option.toList_some,List.countP_cons,List.countP_nil,Nat.zero_add]
        have convert (i : Nat) : (((some j).map Fin.val)==some i)=decide (j.val=i) := by
          by_cases h : j.val=i <;> simp [h]
        simp only [Option.map_some] at convert; simp only [convert,count_column,ite_eq_left fit]
        cases v j.val <;> rfl
  simpa [List.take_of_length_le size] using prefixCount w

#print axioms count_wires
end Threshold.Prefix.AdviceGrid
