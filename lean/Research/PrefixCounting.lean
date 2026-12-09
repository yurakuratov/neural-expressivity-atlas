import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixSpace

/-! Advice-free single-layer prefix counting with paper 01's rounded general
similarity head. Positions are zero based. The embedding supplies the index
and token, and the same decoder runs independently at every query. -/
namespace Research.PrefixCounting
open Threshold.Prefix
open PositionAttention (precision limit)
open FloatAddition (GridFloat)
open Threshold.Layout (Shape)
open AdviceGrid.Local (div rem sub power wholeExpr)
open Routing.Programs (fieldBound FieldRun)

/-- The residual position supplies k = i+1. Only the arithmetic format and
two compact fields of the rounded head are additionally available locally. -/
def inputs (k b : Nat) (f : GridFloat) : Fin 5 → Nat :=
  fun j => [k,b,limit b,f.mantissa.toNat,f.exponentOffset][j.val]!

private abbrev reg (i : Fin 5) : Shape (Fin 5) := .var i

def decoder : Shape (Fin 5) :=
  div (wholeExpr (reg 2) (sub (reg 2) (reg 1)) (reg 4) (reg 3))
    (div (power (reg 2) (reg 1)) (reg 0))

def head (n k : Nat) (v : Nat → Bool) :=
  AdviceGrid.normalizedHead (precision n) (List.range n) (fun j => decide (j < k)) v

def countAt (n k : Nat) (v : Nat → Bool) : Nat :=
  decoder.value (inputs k (precision n) (head n k v))

theorem decoder_correct (n k : Nat) (v : Nat → Bool) :
    countAt n k v = Routing.countPrefix n k v := by
  let b := precision n
  let f := head n k v
  let x := inputs k b f
  have fit : (List.range n).length < 2^b := by simpa using (PositionAttention.precision_bounds n).2.1
  have read := AdviceGrid.Local.unscaleExpr_spec (reg 2) (sub (reg 2) (reg 1))
    (reg 4) (reg 3) x (limit b-b) f rfl rfl rfl (Routing.Programs.scale_bound b _ _ _ fit)
  have bound := (roundedBit_fits b 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at bound
  have unit : (power (reg 2) (reg 1)).value x=2^b := by
    change SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower (limit b) b=_
    simp [SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower,limit,bound]
  change (wholeExpr _ _ _ _).value x / ((power _ _).value x / k) = _
  rw [read,unit]
  rfl

theorem countAt_correct (hk : k ≤ n) (v : Nat → Bool) :
    countAt n k v = (List.range k).countP v :=
  (decoder_correct ..).trans (Routing.prefix_correct hk v)

/-- One simultaneous run, with a Boolean value projection at each key. -/
def run (xs : List α) (p : α → Bool) : List Nat :=
  let v := fun j => (xs[j]?.map p).getD false
  (List.range xs.length).map fun i => countAt xs.length (i+1) v

theorem prefix_count (xs : List α) (p : α → Bool) :
    run xs p = (List.range xs.length).map (fun i => (xs.take (i+1)).countP p) := by
  apply List.map_congr_left
  intro i mem
  have hi : i+1 ≤ xs.length := List.mem_range.mp mem
  rw [countAt_correct hi]
  have entries : (List.range (i+1)).map (fun j => (xs[j]?.map p).getD false) =
      (xs.take (i+1)).map p := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hi]
    · intro j h _
      have hj : j<xs.length := Nat.lt_of_lt_of_le (by simpa using h) hi
      simp [List.getElem?_eq_getElem hj]
  have eq := congrArg (List.countP id) entries
  simpa only [List.countP_map,Function.comp_def,id_eq] using eq

/-- The independent reference is XOR-fold on the actual input prefix. -/
theorem xor_of_count (bits : List Bool) :
    decide (bits.countP id % 2 = 1) = bits.foldr Bool.xor false := by
  induction bits with
  | nil => rfl
  | cons b xs ih =>
    rw [List.foldr_cons,←ih,List.countP_cons]
    cases b <;> simp <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

def parityRun (bits : List Bool) := (run bits id).map (fun c => decide (c%2=1))

theorem prefix_parity (bits : List Bool) :
    parityRun bits = (List.range bits.length).map
      (fun i => (bits.take (i+1)).foldr Bool.xor false) := by
  simp [parityRun,prefix_count,List.map_map,Function.comp_def,xor_of_count]

/-- Final classification, including the prescribed empty-word answer. -/
def finalParity (bits : List Bool) :=
  decide (countAt bits.length bits.length (fun j => bits[j]?.getD false) % 2 = 1)

theorem final_parity (bits : List Bool) : finalParity bits = bits.foldr Bool.xor false := by
  rw [finalParity,countAt_correct (Nat.le_refl _),←xor_of_count]
  have entries : (List.range bits.length).map (fun j => bits[j]?.getD false)=bits := by
    apply List.ext_getElem
    · simp
    · intro j h _
      have hj : j<bits.length := by simpa using h
      simp [List.getElem?_eq_getElem hj]
  have eq := congrArg (List.countP id) entries
  simpa [List.countP_map,Function.comp_def] using congrArg (fun c => decide (c%2=1)) eq

theorem fields_fit (hk : k≤n) (v : Nat → Bool) (j : Fin 5) :
    inputs k (precision n) (head n k v) j ≤ fieldBound n := by
  have small := Routing.Programs.small n
  have hf := Routing.Programs.fields (AdviceGrid.head_fits (b:=precision n)
    (List.range n) (fun t => decide (t<k)) v)
  let f := head n k v
  change _ ∧ f.mantissa.toNat ≤ _ ∧ f.exponentOffset ≤ _ at hf
  let fs := [k,precision n,limit (precision n),f.mantissa.toNat,f.exponentOffset]
  have h : j.val < fs.length := j.isLt
  change fs[j.val]! ≤ _
  rw [getElem!_pos fs j.val h]
  have m := List.getElem_mem h
  simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e|e|e|e <;> rw [e] <;> omega

/-- The two readouts compile once, with logarithmic space in input length. -/
theorem decoder_machine (parity : Bool) :
    let e := if parity then rem decoder 2 else decoder
    ∃ K, ∀ n k (v : Nat → Bool), k≤n →
      FieldRun e (inputs k (precision n) (head n k v))
        (if parity then (List.range k).countP v % 2 else (List.range k).countP v)
        (K*(n.log2+2)) := by
  intro e
  obtain ⟨K,execute⟩ := PositionAttention.Local.local_program e Routing.Programs.field_poly
  refine ⟨K,?_⟩
  intro n k v hk
  have h := execute n _ (fields_fit hk v)
  have val := countAt_correct hk v
  cases parity
  · exact val ▸ h
  · change FieldRun _ _ (countAt n k v % 2) _ at h
    rwa [val] at h

/-- Each input to the decoder is compact. The index and exact output fit
in floor(log₂ n)+1 bits, and each rounded field has an affine log width. -/
theorem precision_budget (hk : k≤n) (v : Nat → Bool) :
    let b := precision n
    b+2 = 2*n.log2+6 ∧
    k < 2^(n.log2+1) ∧ countAt n k v < 2^(n.log2+1) ∧
    AdviceGrid.FitsFormat b (head n k v) ∧
    AdviceGrid.FitsFormat b (AdviceGrid.normalizer b (List.range n) (fun j => decide (j<k))) := by
  dsimp only
  have index := Nat.lt_of_le_of_lt hk (Nat.lt_log2_self (n:=n))
  have len := List.countP_le_length (l:=List.range k) (p:=v)
  rw [List.length_range] at len
  rw [countAt_correct hk]
  exact ⟨by unfold precision AdviceGrid.bits; omega,index,Nat.lt_of_le_of_lt len index,
    AdviceGrid.head_fits ..,AdviceGrid.normalizer_fits ..⟩

def scoreExpr : Shape (Fin 2) := AdviceGrid.Local.leBit (.var 0 + 1) (.var 1)
def scoreInputs (j k : Nat) : Fin 2 → Nat := fun t => if t=0 then j else k

theorem score_machine : ∃ K, ∀ n j k, j<n → k≤n →
    FieldRun scoreExpr (scoreInputs j k) (decide (j<k)).toNat (K*(n.log2+2)) := by
  obtain ⟨K,run⟩ := PositionAttention.Local.local_program scoreExpr Routing.Programs.field_poly
  refine ⟨K,?_⟩
  intro n j k hj hk
  have small := (Routing.Programs.small n).1
  have fit (t : Fin 2) : scoreInputs j k t ≤ fieldBound n := by
    unfold scoreInputs
    split <;> omega
  have eq : scoreExpr.value (scoreInputs j k) = (decide (j<k)).toNat := by
    rw [scoreExpr,AdviceGrid.Local.le_val]
    rfl
  rw [←eq]
  exact run n _ fit

#print axioms precision_budget
#print axioms score_machine
#print axioms prefix_count
#print axioms prefix_parity
#print axioms final_parity
#print axioms decoder_machine
end Research.PrefixCounting
