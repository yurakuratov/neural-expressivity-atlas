import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixAttentionRouting

/-! A head counts qualifying argument occurrences using the first token as
a sentinel. Another head reads an integer descriptor at a unique matching
key. Both use binary similarities and the same format as the routing layer. -/
namespace Threshold.Prefix.PositionAttention
open AdviceGrid (normalizedHead normalizedHead_units unscale normalizer whole normalizer_correct)

def mark : List α → List (Bool × α)
  | [] => []
  | x::xs => (true,x)::xs.map (false,·)

/-- The projection is the binary position-zero flag. Its rounded normalized
weight determines the number of selected non-sentinel keys. -/
def countOthers (xs : List α) (s : α → Bool) :=
  let b := precision xs.length
  let f := normalizedHead b (mark xs) (fun k => k.1 || s k.2) Prod.fst
  2^b/(unscale (limit b-b) f)-1

theorem countOthers_correct (xs : List α) (s : α → Bool) :
    countOthers xs s=xs.tail.countP s := by
  cases xs with
  | nil =>
    simp only [countOthers,limit]; rw [normalizedHead_units _ _ _ (by change 0<2^(precision 0); exact Nat.two_pow_pos _)]
    simp [mark]
  | cons x tail =>
    let N := (x::tail).length
    let ks := (mark (x::tail)).filter (fun k => k.1 || s k.2)
    have hlen : (mark (x::tail)).length=N := by simp [mark,N]
    have fit := Nat.lt_of_le_of_lt (Nat.le_of_eq hlen) (precision_bounds N).2.1
    have members : ks=(true,x)::(tail.filter s).map (false,·) := by
      simp only [ks,mark,List.filter_cons,Bool.true_or,ite_true]
      congr 1
      clear hlen fit
      induction tail with
      | nil => rfl
      | cons a t ih => cases h : s a <;> simp [h,ih]
    have size : ks.length=tail.countP s+1 := by simp [members,List.countP_eq_length_filter]
    have one : ks.countP Prod.fst=1 := by simp [members,List.countP_map,Function.comp_def]
    have cap : ks.length≤N := Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq hlen)
    simp only [countOthers,limit]; rw [normalizedHead_units _ _ _ fit]
    change 2^(precision N)/(ks.countP Prod.fst*(2^(precision N)/ks.length))-1=_
    rw [one,Nat.one_mul,reciprocal_count (by omega) cap,size]; rfl

/-- Multiply a normalized binary score by an integer value and truncate
the product to the target float fields. -/
def weighted (b m v : Nat) :=
  FloatAddition.truncate (b+2) (limit b) (((2^b/m)*v*2^(limit b-b) : Nat) : Int)

def numberHead (b : Nat) (xs : List α) (score : α → Bool) (v : α → Nat) :=
  let m := whole b (normalizer b xs score)
  FloatAddition.iteratedSum (b+2) (limit b)
    (xs.map fun j => if score j then weighted b m (v j) else zero)

private theorem selected_sum (b m : Nat) (xs : List α) (s : α → Bool) (v : α → Nat) :
    ((xs.map fun j => if s j then weighted b m (v j) else zero).map FloatAddition.encode).sum =
      ((((xs.filter s).map v).map (weighted b m)).map FloatAddition.encode).sum := by
  induction xs with
  | nil => rfl
  | cons j xs ih => cases h : s j <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,h,
      ite_true,ite_false,Bool.false_eq_true,ih] <;> simp [zero,FloatAddition.encode]

theorem read_number (xs : List α) (s : α → Bool) (v : α → Nat) (fit : xs.length<2^b)
    (unique : (xs.filter s).map v=[z]) (value : z<2^(b+1)) :
    whole b (numberHead b xs s v)=z := by
  have hl := congrArg List.length unique
  simp only [List.length_map,List.length_cons,List.length_nil,←List.countP_eq_length_filter] at hl
  have gapBound := (roundedBit_fits b 1 true).2
  change limit b-b+b=limit b at gapBound
  have exactProduct : FloatAddition.encode (weighted b 1 z)=((z*2^(limit b) : Nat) : Int) := by
    rw [weighted,Nat.div_one,Nat.mul_comm (2^b) z,Nat.mul_assoc,←Nat.pow_add,show b+(limit b-b)=limit b by omega]
    apply truncate_scaled_exact (by omega) (by simpa using value) (by omega)
  rw [AdviceGrid.whole_value,numberHead,normalizer_correct xs s fit,hl,
    FloatAddition.iteratedSum,selected_sum,unique,List.map_cons,List.map_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Int.add_zero,exactProduct,
    truncate_scaled_exact (by omega) (by simpa using value) (by omega : limit b≤2*limit b)]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

#print axioms countOthers_correct
#print axioms read_number
end Threshold.Prefix.PositionAttention
