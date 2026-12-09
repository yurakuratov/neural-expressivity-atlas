import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixWeight

/-! The complete normalized product on a raw key has a fixed binary-tape
program. Its inputs are the local score, projected coordinate, format and
the already summed normalizer. This also checks their field-width bounds. -/
namespace Threshold.Prefix.PointerPrograms
open Threshold.Layout (Shape)
open AdviceGrid (FitsFormat bits)
open AdviceGrid.Local (sub)
open PositionAttention (precision limit)
open PositionAttention.Local (FloatExpr truncateExpr)
open Routing.Programs (FieldRun fieldBound)
open BoundaryAttention (Key norm normalizedWeight weighted divide roundWeight unitsExpr)
open FloatAddition (GridFloat)

private def roundedExpr (b E : Shape α) (q : FloatExpr α) : FloatExpr α :=
  let u := unitsExpr b E q.magnitude q.exponent
  ⟨.ifZero u q.magnitude u,.ifZero u q.exponent (sub E b)⟩

private theorem rounded_expr (b E : Shape α) (q : FloatExpr α) (v : α → Nat) (fmt : E.value v=limit (b.value v)) :
    (roundedExpr b E q).value v=roundWeight (b.value v) (q.value v) := by
  let u := Routing.unitsAt (b.value v) (q.value v)
  let L := limit (b.value v)
  have pos : 0<L := by
    have cap := (roundedBit_fits (b.value v) 1 true).1
    simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at cap
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) cap
  have eq := BoundaryAttention.units_expr b E q.magnitude q.exponent v fmt
  change (unitsExpr b E q.magnitude q.exponent).value v=min L u at eq
  have branch (a x y : Shape α) : (Shape.ifZero a x y).value v=if a.value v=0 then x.value v else y.value v := rfl
  have same : min L u=0 ↔ u=0 := by omega
  dsimp only [roundedExpr,FloatExpr.value]
  simp only [branch,eq,same,value_sub,fmt]
  change (⟨((if u=0 then _ else min L u : Nat) : Int),if u=0 then _ else _⟩ : GridFloat)=if u=0 then _ else _
  split <;> simp_all [Nat.min_comm] <;> rfl

private abbrev reg (i : Fin 7) : Shape (Fin 7) := .var i

def productFields : FloatExpr (Fin 7) :=
  let q := BoundaryAttention.quotientExpr (reg 0) (reg 1) (reg 2) (reg 3) (reg 4) (reg 5)
  let w := roundedExpr (reg 0) (reg 1) q
  truncateExpr (reg 0) (w.magnitude*reg 6) w.exponent (reg 1)

def productFormula (exp : Bool) := if exp then productFields.exponent else productFields.magnitude

def productInputs (b : Nat) (k : Key) (z : GridFloat) : Fin 7 → Nat := fun i =>
  [b,limit b,(k.score b).mantissa.toNat,(k.score b).exponentOffset,z.mantissa.toNat,z.exponentOffset,k.value][i.val]!

private theorem product_value (b : Nat) (k : Key) (z : GridFloat) (nz : 0≤z.mantissa) :
    productFields.value (productInputs b k z)=weighted b z k := by
  let v := productInputs b k z
  let q := BoundaryAttention.quotientExpr (reg 0) (reg 1) (reg 2) (reg 3) (reg 4) (reg 5)
  let w := roundedExpr (reg 0) (reg 1) q
  have qval := BoundaryAttention.quotient_expr (reg 0) (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) v rfl
  change q.value v=divide b ⟨((k.score b).mantissa.toNat : Int),(k.score b).exponentOffset⟩
    ⟨(z.mantissa.toNat : Int),z.exponentOffset⟩ at qval
  have kn : 0≤(k.score b).mantissa := by cases k <;> exact Int.natCast_nonneg _
  rw [Int.toNat_of_nonneg kn,Int.toNat_of_nonneg nz] at qval
  have wt : w.value v=normalizedWeight b (k.score b) z := (rounded_expr (reg 0) (reg 1) q v rfl).trans
    (congrArg (roundWeight b) qval)
  exact weighted_expr (reg 0) (reg 1) w.magnitude w.exponent (reg 6) v z k rfl wt rfl

private theorem norm_nonneg (b : Nat) (xs : List Key) : 0≤(norm b xs).mantissa := by
  have pos (k : Key) : 0≤FloatAddition.encode (k.score b) := by
    cases k <;> apply Int.mul_nonneg <;> exact Int.natCast_nonneg _
  have sum (ys : List Key) : 0≤((ys.map (Key.score b)).map FloatAddition.encode).sum := by
    induction ys with
    | nil => exact Int.le_refl _
    | cons k ys ih => exact Int.add_nonneg (pos k) ih
  dsimp only [norm,FloatAddition.iteratedSum,FloatAddition.truncate]
  split
  · exact Int.tdiv_nonneg (sum xs) (Int.natCast_nonneg _)
  · exact Int.natCast_nonneg _

theorem raw_key_fits (w : List Token) (t j : Nat) (i : Fin 3) (c : Fin 2) (upper : Bool) (hj : j<w.length) :
    let k := rawKey w t j i c upper
    let b := precision w.length
    FitsFormat b (k.score b) ∧ k.value≤limit b := by
  intro k b
  have cap := (BoundaryAttention.size_bounds w.length).2.2.1
  have le : w.length+5≤limit b := by
    change w.length+5<2^(b+1) at cap
    change w.length+5≤2^(b+2-1)-1
    rw [show b+2-1=b+1 by omega]; omega
  have ib := i.isLt
  have dataCap : 2^(j%bits w.length)≤limit b := by
    have h := format_power w.length j
    unfold SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic.cappedPower at h
    split at h
    · assumption
    · have := Nat.two_pow_pos (j%bits w.length); omega
  unfold k rawKey BoundaryAttention.makeKey
  split
  · simp only [Key.score,Key.value,FitsFormat,Int.natAbs_natCast]
    change (_≤limit b ∧ limit b≤2*limit b) ∧ 0≤limit b
    split <;> split <;> omega
  · simp only [Key.score,Key.value,FitsFormat,Int.natAbs_natCast]
    change (_≤limit b ∧ 0≤2*limit b) ∧ _≤limit b
    by_cases bit : Routing.raw w j=.one <;> simp only [bit,ite_true,ite_false] <;> omega

theorem product_machine (exp : Bool) : ∃ K, ∀ w t j i c upper, j<w.length →
    let b := precision w.length
    let key := rawKey w t j i c upper
    let z := norm b ((List.range w.length).map fun idx => rawKey w t idx i c upper)
    let product := weighted b z key
    FieldRun (productFormula exp) (productInputs b key z) (if exp then product.exponentOffset else product.mantissa.toNat)
      (K*(w.length.log2+2)) := by
  obtain ⟨K,execute⟩ := field_machine (productFormula exp)
  refine ⟨K,?_⟩
  intro w t j i c upper hj b key z product
  have val := product_value b key z (norm_nonneg ..)
  have selected : (productFormula exp).value (productInputs b key z)=
      (if exp then product.exponentOffset else product.mantissa.toNat) := by
    cases exp
    · exact congrArg (fun f : GridFloat => f.mantissa.toNat) val
    · exact congrArg GridFloat.exponentOffset val
  rw [←selected]
  apply execute w.length
  intro idx
  let ns := [b,limit b,(key.score b).mantissa.toNat,(key.score b).exponentOffset,z.mantissa.toNat,z.exponentOffset,key.value]
  have ix : idx.val<ns.length := idx.isLt
  change ns[idx.val]!≤_
  rw [getElem!_pos ns idx.val ix]
  have mem := List.getElem_mem ix
  have kf := raw_key_fits w t j i c upper hj
  change FitsFormat b (key.score b) ∧ key.value≤limit b at kf
  have fine := Routing.Programs.fields kf.1
  have zfine := Routing.Programs.fields (show FitsFormat b z from FloatAddition.truncate_fits (by omega) _)
  have sm := Routing.Programs.small w.length
  change _ ∧ b≤_ ∧ 2*limit b≤_ at sm
  simp only [ns,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h <;> rw [h] <;> omega

#print axioms raw_key_fits
#print axioms product_machine
end Threshold.Prefix.PointerPrograms
