import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatAddition
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IntegerAdder

/-! Encode and accumulate the signed integers of Appendix A. Each float has two
signed-magnitude fields of one sign bit and `s` magnitude bits. The circuit adds
the residues modulo a power of two. Its width is chosen so the signed result is
the exact integer sum, including cancellation. -/
namespace FloatAccumulator

open SharedDNF (Word)
open SharedDNF.Embedding (address token)
open Threshold (Net)
open FloatAddition (GridFloat)

abbrev width (s : Nat) := (s + 1) + (s + 1)
def limit (s : Nat) := 2 ^ s - 1

def field (x : Word (s + 1)) : Int :=
  let mag : Int := BinaryWord.value (fun i : Fin s => x i.succ)
  if x 0 then -mag else mag

def packField (s : Nat) (z : Int) : Word (s + 1) := fun i =>
  Fin.cases (decide (z < 0)) (BinaryWord.bits s z.natAbs) i

theorem field_bound (x : Word (s + 1)) : (field x).natAbs ≤ limit s := by
  have h := BinaryWord.value_lt (fun i : Fin s => x i.succ)
  unfold field limit
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega

theorem field_pack {s : Nat} (z : Int) (hz : z.natAbs ≤ limit s) : field (packField s z) = z := by
  have lt : z.natAbs < 2 ^ s := by have := Nat.two_pow_pos s; unfold limit at hz; omega
  simp only [field, packField, Fin.cases_zero, Fin.cases_succ, BinaryWord.value_bits,
    Nat.mod_eq_of_lt lt, decide_eq_true_eq]
  split <;> omega

def unpack (x : Word (width s)) : GridFloat :=
  let m := field (fun i => x (Fin.castAdd (s+1) i))
  let e := field (fun i => x (Fin.natAdd (s+1) i))
  ⟨m, (e + (limit s : Int)).toNat⟩

def pack (s : Nat) (g : GridFloat) : Word (width s) := fun i =>
  Fin.addCases (packField s g.mantissa) (packField s ((g.exponentOffset : Int) - limit s)) i

theorem unpack_pack (g : GridFloat) (hm : g.mantissa.natAbs ≤ limit s)
    (he : g.exponentOffset ≤ 2 * limit s) : unpack (pack s g) = g := by
  have habs : ((g.exponentOffset : Int) - limit s).natAbs ≤ limit s := by omega
  simp only [pack, unpack, Fin.addCases_left, Fin.addCases_right, field_pack _ hm,
    field_pack _ habs, Int.sub_add_cancel]
  rfl

def encoded (x : Word (width s)) := FloatAddition.encode (unpack x)

theorem encoded_bound (x : Word (width s)) : (encoded x).natAbs ≤ limit s * 2 ^ (2 * limit s) := by
  let m := field (fun i => x (Fin.castAdd (s+1) i))
  let e := field (fun i => x (Fin.natAdd (s+1) i))
  have eh := field_bound (fun i => x (Fin.natAdd (s+1) i))
  have off : (e + (limit s : Int)).toNat ≤ 2 * limit s := by change e.natAbs ≤ limit s at eh; omega
  change (m * ((2 ^ (e + (limit s : Int)).toNat : Nat) : Int)).natAbs ≤ _
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (field_bound _) (Nat.pow_le_pow_right (by decide) off)

def total (x : Word (n * width s)) : Int :=
  (List.ofFn (fun i => encoded (token x i))).sum

/-- Space for the mantissa, the exponent shift, the sum of `n` terms, and its sign. -/
def magnitudeWidth (n s : Nat) := s + 2 * limit s + (n.log2 + 1)

private theorem sum_bound {xs : List Int} (h : ∀ z ∈ xs, z.natAbs ≤ L) :
    xs.sum.natAbs ≤ xs.length * L := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have head := h z (by simp)
    have tail := ih (fun a ha => h a (by simp [ha]))
    have triangle := Int.natAbs_add_le z zs.sum
    omega

theorem total_bound (x : Word (n * width s)) : (total x).natAbs < 2 ^ magnitudeWidth n s := by
  have h : (total x).natAbs ≤ n * (limit s * 2 ^ (2 * limit s)) := by
    unfold total
    apply Nat.le_trans (sum_bound (xs := List.ofFn fun i : Fin n => encoded (token x i))
      (L := limit s * 2 ^ (2 * limit s)) ?_) (by simp)
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact encoded_bound _
  have hl : limit s ≤ 2 ^ s := Nat.sub_le ..
  calc
    _ ≤ _ := h
    _ ≤ n * (2 ^ s * 2 ^ (2 * limit s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
    _ < 2 ^ (n.log2 + 1) * (2 ^ s * 2 ^ (2 * limit s)) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ = _ := by rw [Nat.mul_comm, ← Nat.pow_add, ← Nat.pow_add]; rfl

def residue (w : Nat) (z : Int) := (BitVec.ofInt w z).toNat

theorem residue_lt (w : Nat) (z : Int) : residue w z < 2 ^ w := (BitVec.ofInt w z).isLt

private theorem sum_residues (w : Nat) (zs : List Int) :
    (zs.map (residue w)).sum % 2 ^ w = residue w zs.sum := by
  induction zs with
  | nil => simp [residue]
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, residue, BitVec.ofInt_add, BitVec.toNat_add]
    exact (Nat.add_mod_mod ..).symm.trans (congrArg (fun y => (residue w z + y) % 2 ^ w) ih)

/-- Signed binary digit with sign extension. A negative integer -(m+1)
has precisely the complemented bits of m. -/
def signedDigit : Int → Nat → Bool
  | .ofNat a, i => a.testBit i
  | .negSucc a, i => !a.testBit i

private theorem signedDigit_correct (z : Int) (i : Nat) (hi : i < w) :
    (BitVec.ofInt w z).getLsbD i = signedDigit z i := by
  cases z <;> simp only [signedDigit, Int.ofNat_eq_natCast, BitVec.ofInt_natCast, BitVec.ofInt_negSucc_eq_not_ofNat,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]

/-- Query one bit of a shifted summand without constructing its (possibly
polynomial-width) unsigned residue. Only the two short input fields and bit
indices enter this calculation. -/
def contributionBit (negate : Bool) (x : Word (width s)) (i : Nat) : Bool :=
  let f := unpack x
  if i < f.exponentOffset then false else
    signedDigit (if negate then -f.mantissa else f.mantissa) (i-f.exponentOffset)

theorem contributionBit_correct (negate : Bool) (x : Word (width s)) (i : Fin w) :
    contributionBit negate x i = BinaryWord.bits w (residue w (if negate then -encoded x else encoded x)) i := by
  let f := unpack x
  let m := if negate then -f.mantissa else f.mantissa
  have eq : (if negate then -encoded x else encoded x) = m * ((2^f.exponentOffset : Nat) : Int) := by
    cases negate <;> simp [m, encoded, FloatAddition.encode, f, Int.neg_mul]
  have pow : BitVec.ofNat w (2^f.exponentOffset) = BitVec.twoPow w f.exponentOffset := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow]
  rw [eq]
  change _ = (BitVec.ofInt w _).getLsbD i
  rw [BitVec.ofInt_mul, BitVec.ofInt_natCast, pow, BitVec.mul_twoPow_eq_shiftLeft, BitVec.getLsbD_shiftLeft]
  rw [signedDigit_correct m _ (by have := i.isLt; omega)]
  change (if i.val < f.exponentOffset then false else signedDigit m _) = _
  by_cases h : i.val < f.exponentOffset <;> simp [h, i.isLt] <;> rfl

/-- Parallel applications of Lemma 1 followed by the unsigned modular adder. -/
def sumCircuit (n s w : Nat) (negate : Bool) : Net (n * width s) w :=
  let contribution := fun (word : Word (width s)) (_ : Nat) (i : Fin w) => contributionBit negate word i
  .seq (.ofDNF (SharedDNF.Embedding.circuit n contribution)) (IntegerAdder.sumNet n w w)

theorem sumCircuit_correct (x : Word (n * width s)) (w : Nat) (negate : Bool) :
    (sumCircuit n s w negate).eval x =
    BinaryWord.bits w (residue w (if negate then -total x else total x)) := by
  let f := fun (v : Word (width s)) (_ : Nat) => BinaryWord.bits w
    (residue w (if negate then -(encoded v) else encoded v))
  let terms := List.ofFn fun i => encoded (token x i)
  let zs := terms.map fun z => if negate then -z else z
  have rows : List.ofFn (IntegerAdder.rowValues ((SharedDNF.Embedding.circuit n f).eval x)) =
      zs.map (residue w) := by
    apply List.ext_getElem (by simp [zs, terms])
    intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, zs, terms, IntegerAdder.rowValues]
    have wordEq (i : Fin n) : token ((SharedDNF.Embedding.circuit n f).eval x) i = f (token x i) (i.val + 1) :=
      funext fun b => SharedDNF.Embedding.eval_position f x i b
    rw [wordEq]
    exact (BinaryWord.value_bits ..).trans (Nat.mod_eq_of_lt (residue_lt ..))
  have signSum : zs.sum = if negate then -total x else total x := by
    change (terms.map _).sum = if negate then -terms.sum else terms.sum
    induction terms with
    | nil => simp
    | cons z zs ih => cases negate <;> simp_all [Int.neg_add]
  have same : (fun (v : Word (width s)) (_ : Nat) (i : Fin w) => contributionBit negate v i) = f :=
    funext fun v => funext fun _ => funext fun i => contributionBit_correct negate v i
  unfold sumCircuit
  rw [same]
  change (IntegerAdder.sumNet n w w).eval ((Net.ofDNF (SharedDNF.Embedding.circuit n f)).eval x) = _
  rw [Net.ofDNF_correct, IntegerAdder.sumNet_correct, rows, ← signSum, ← sum_residues w zs]
  funext b
  simp [BinaryWord.bits, b.isLt]

theorem sumCircuit_signed (x : Word (n * width s)) :
    let w := magnitudeWidth n s + 1
    (BitVec.ofNat w (BinaryWord.value ((sumCircuit n s w false).eval x))).toInt = total x := by
  simp only [sumCircuit_correct, Bool.false_eq_true, ite_false, BinaryWord.value_bits]
  rw [Nat.mod_eq_of_lt (residue_lt ..)]
  simp only [residue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals
    have h := total_bound x
    simp only [Nat.add_sub_cancel]
    have castPow : (2 : Int) ^ magnitudeWidth n s = ((2 ^ magnitudeWidth n s : Nat) : Int) :=
      (Int.natCast_pow ..).symm
    rw [castPow]
    omega

#print axioms contributionBit_correct
#print axioms sumCircuit_correct
#print axioms sumCircuit_signed
end FloatAccumulator
