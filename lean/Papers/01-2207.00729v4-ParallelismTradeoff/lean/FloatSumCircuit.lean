import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatTruncation

/-! The constant-depth float summation circuit of Appendix A. The positive
and negated sums are accumulated in parallel. The sign bit of the exact sum
selects the correct magnitude for truncation. -/
namespace FloatSumCircuit
open SharedDNF (Word)
open SharedDNF.Embedding (token)
open Threshold (Gate Net)
open FloatAccumulator (width limit magnitudeWidth sumCircuit total residue pack unpack)

private def join (x : Word k) (y : Word m) : Word (k + m) := fun i => Fin.addCases x y i

def choose (r : Nat) : Net ((1+r)+r) r :=
  let sign : Fin ((1+r)+r) := Fin.castAdd r (Fin.castAdd r (0 : Fin 1))
  let I := (1+r)+r
  let negated : Net I 1 := .bank fun _ => Gate.notGate sign
  let pos := fun j : Fin r => Gate.andGate
    [Fin.natAdd I 0, Fin.castAdd 1 (Fin.castAdd r (Fin.natAdd 1 j))]
  let neg := fun j : Fin r => Gate.andGate
    [Fin.castAdd 1 sign, Fin.castAdd 1 (Fin.natAdd (1+r) j)]
  .seq (.fork (.wires id) negated) (.seq (.fork (.bank pos) (.bank neg))
    (.bank fun j => Gate.orGate [Fin.castAdd r j, Fin.natAdd r j]))

private theorem choose_correct (b : Bool) (pos neg : Word r) :
    (choose r).eval (join (join (fun _ : Fin 1 => b) pos) neg) = if b then neg else pos := by
  funext j
  simp only [choose, Net.eval, Gate.eval_orGate, Gate.eval_andGate, Gate.eval_notGate,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
    Fin.addCases_left, Fin.addCases_right, Function.comp_apply, id_eq, join]
  cases b <;> simp

def signedCircuit (n s : Nat) : Net (n * width s) (width s) :=
  let m := magnitudeWidth n s
  let sign : Net (m+1) 1 := .wires fun _ => Fin.last m
  let pos := Net.seq (sumCircuit n s (m+1) false) (.fork sign (FloatTruncation.circuit (m+1) s false))
  let neg := Net.seq (sumCircuit n s (m+1) true) (FloatTruncation.circuit (m+1) s true)
  .seq (.fork pos neg) (choose (width s))

def circuit (n s : Nat) : Net (n * width s) (width s) :=
  if s = 0 then .bank (fun _ => Gate.orGate []) else signedCircuit n s

def sumSpec (x : Word (n * width s)) : FloatAddition.GridFloat :=
  FloatAddition.iteratedSum (s+1) (limit s) (List.ofFn fun i => unpack (token x i))

theorem spec_eq (x : Word (n * width s)) :
    sumSpec x = FloatAddition.truncate (s+1) (limit s) (total x) := by
  unfold sumSpec FloatAddition.iteratedSum total
  congr 2
  exact List.ext_getElem (by simp) (fun _ _ _ => by simp [FloatAccumulator.encoded])

private theorem signed_correct (hs : 0 < s) (x : Word (n * width s)) :
    (signedCircuit n s).eval x = pack s (sumSpec x) := by
  let m := magnitudeWidth n s
  let z := total x
  have bound : z.natAbs < 2 ^ m := FloatAccumulator.total_bound x
  have wide : z.natAbs < 2 ^ (m+1) := Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))
  let posBits := BinaryWord.bits (m+1) (residue (m+1) z)
  let negBits := BinaryWord.bits (m+1) (residue (m+1) (-z))
  have signed : (BitVec.ofInt (m+1) z).toInt = z := by
    apply BitVec.toInt_ofInt_eq_self (by omega)
    all_goals simp only [Nat.add_sub_cancel]; rw [show (2 : Int)^m = ((2^m : Nat) : Int) from
      (Int.natCast_pow ..).symm]; omega
  have sign : posBits (Fin.last m) = decide (z < 0) := by
    change (BitVec.ofInt (m+1) z).msb = _
    rw [BitVec.msb_eq_toInt, signed]
  have mag (y : Int) (hy : 0 ≤ y) (hy' : y.natAbs < 2 ^ (m+1)) :
      residue (m+1) y = y.natAbs := by
    have eq := Int.natAbs_of_nonneg hy
    unfold residue
    conv => lhs; rw [← eq, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hy'
  rw [spec_eq]
  change (choose (width s)).eval (join (join (fun _ : Fin 1 => ((sumCircuit n s (m+1) false).eval x) (Fin.last m))
    ((FloatTruncation.circuit (m+1) s false).eval ((sumCircuit n s (m+1) false).eval x)))
    ((FloatTruncation.circuit (m+1) s true).eval ((sumCircuit n s (m+1) true).eval x))) = _
  simp only [choose_correct, FloatAccumulator.sumCircuit_correct, Bool.false_eq_true, ite_false,
    ite_true]
  change (if posBits (Fin.last m) then (FloatTruncation.circuit (m+1) s true).eval negBits
    else (FloatTruncation.circuit (m+1) s false).eval posBits) = _
  rw [sign]
  have rounded := FloatTruncation.circuit_correct hs (Nat.zero_lt_succ m) z wide
  by_cases hz : z < 0
  · have hn : residue (m+1) (-z) = z.natAbs := by simpa using mag (-z) (by omega) (by simpa using wide)
    simpa [hz, negBits, hn] using rounded
  · simpa [hz, posBits, mag z (by omega) wide] using rounded

private theorem zeroSpec (x : Word (n * width 0)) : sumSpec x = ⟨0, 0⟩ := by
  have allZero (y : Word (width 0)) : FloatAccumulator.encoded y = 0 := by
    have h := FloatAccumulator.encoded_bound y
    simp [limit] at h
    omega
  have tz : total x = 0 := by
    simp only [total, allZero]
    have zeros (k : Nat) : (List.ofFn (fun _ : Fin k => (0 : Int))).sum = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.ofFn_succ, ih]
    exact zeros n
  rw [spec_eq, tz]
  simp [FloatAddition.truncate, FloatAddition.mantissa, FloatAddition.signedSize, limit]

/-- The circuit produces the bits of Definition 15, including overflow saturation. -/
theorem correct (x : Word (n * width s)) :
    (circuit n s).eval x = pack s (sumSpec x) := by
  by_cases hs : s = 0
  · subst s
    rw [zeroSpec]
    funext j
    have wire (b : Fin (width 0)) : pack 0 ⟨0, 0⟩ b = false := by
      refine Fin.addCases ?_ ?_ b <;> intro i <;>
        have : i = 0 := Fin.ext (by omega) <;> subst i <;> decide
    simp [circuit, Net.eval, wire]
  · simpa only [circuit, ite_eq_right hs] using signed_correct (Nat.pos_of_ne_zero hs) x

/-- Decoding the circuit's output gives the semantic float, including at sign-only precision. -/
theorem unpack_correct (x : Word (n * width s)) :
    unpack ((circuit n s).eval x) = sumSpec x := by
  rw [correct]
  by_cases hs : s = 0
  · subst s
    rw [zeroSpec]
    apply FloatAccumulator.unpack_pack <;> decide
  · have fits := FloatAddition.truncate_fits (q := s+1) (by omega) (total x)
    rw [spec_eq]
    exact FloatAccumulator.unpack_pack _ fits.1 fits.2

/-- Parameters bound the arity, input width, truth table rows, and integer register width. -/
def sizeBound (n P T W : Nat) : Nat :=
  let M := n * (2*(n+1)) + 1
  let accumulator := n * (P + T + W) + (1 + IntegerAdder.gateCount W (n+1) M)
  2 * (accumulator + (2*W + P*W + P)) + (1 + 3*P)

private theorem sumCost (n s w : Nat) (sign : Bool) :
    (sumCircuit n s w sign).depth = 13 ∧
    (sumCircuit n s w sign).size ≤ n * (width s + 2 ^ width s + w) +
      (1 + IntegerAdder.gateCount w (n+1) (n * (2*(n+1)) + 1)) := by
  have h := IntegerAdder.sumNet_cost n w w
  simp only [sumCircuit, Net.depth, Net.size, Net.ofDNF_depth, Net.ofDNF_size,
    SharedDNF.Embedding.circuit_size, h.1]
  exact ⟨True.intro, Nat.add_le_add_left h.2 _⟩

private theorem chooseCost (r : Nat) : (choose r).depth = 3 ∧ (choose r).size = 1 + 3*r := by
  simp only [choose, Net.depth, Net.size]
  constructor <;> omega

/-- Exact gate count for layout calculations. The adder allocates one
counting threshold per possible column total, including total zero. -/
def exactSize (n s : Nat) :=
  let p := width s
  let w := magnitudeWidth n s + 1
  let k := n.log2 + 1
  let acc := n*(p+2^p+w) + (1+IntegerAdder.gateCount w k (n*2^k+1))
  if s=0 then p else 2*(acc+(w+w+p*w+p))+(1+3*p)

theorem exact_size (n s : Nat) : (circuit n s).size = exactSize n s := by
  let w := magnitudeWidth n s+1
  let k := n.log2+1
  have adder : (IntegerAdder.sumNet n w w).size = 1+IntegerAdder.gateCount w k (n*2^k+1) := by
    simp only [IntegerAdder.sumNet,Net.size,(IntegerAdder.circuit_cost ..).2,IntegerAdder.gateCount,
      Nat.zero_add,Nat.add_zero,k]
  have acc (b : Bool) : (sumCircuit n s w b).size =
      n*(width s+2^width s+w) + (1+IntegerAdder.gateCount w k (n*2^k+1)) := by
    simp only [sumCircuit,Net.size,Net.ofDNF_size,SharedDNF.Embedding.circuit_size,adder]
  by_cases h : s=0
  · simp only [circuit,exactSize,ite_eq_left h,Net.size]
  · simp only [circuit,exactSize,ite_eq_right h,signedCircuit,Net.size,(chooseCost ..).2,
      (FloatTruncation.circuit_cost ..).2,Nat.zero_add]
    change ((_+_)+(_+_))+_ = 2*(_+_)+_
    rw [acc false,acc true]
    dsimp only [w,k]; omega

theorem cost (n s : Nat) : (circuit n s).depth ≤ 20 ∧
    (circuit n s).size ≤ sizeBound n (width s) (2 ^ width s) (magnitudeWidth n s + 1) := by
  let w := magnitudeWidth n s + 1
  by_cases hs : s = 0
  · simp only [circuit, ite_eq_left hs, Net.depth, Net.size, sizeBound]
    constructor <;> omega
  · have p := sumCost n s w false
    have m := sumCost n s w true
    have pt := FloatTruncation.circuit_cost w s false
    have mt := FloatTruncation.circuit_cost w s true
    have sel := chooseCost (width s)
    simp only [circuit, ite_eq_right hs, signedCircuit, Net.depth, Net.size]
    change max ((sumCircuit n s w false).depth + max 0 (FloatTruncation.circuit w s false).depth)
      ((sumCircuit n s w true).depth + (FloatTruncation.circuit w s true).depth) + _ ≤ 20 ∧
      (sumCircuit n s w false).size + (0 + (FloatTruncation.circuit w s false).size) +
      ((sumCircuit n s w true).size + (FloatTruncation.circuit w s true).size) + _ ≤ sizeBound _ _ _ w
    simp only [sizeBound, pt.2, mt.2, sel.2, sel.1, pt.1, mt.1, p.1, m.1]
    constructor <;> omega

private theorem bound_mono {n n' P P' T T' W W' : Nat}
    (hn : n ≤ n') (hp : P ≤ P') (ht : T ≤ T') (hw : W ≤ W') :
    sizeBound n P T W ≤ sizeBound n' P' T' W' := by
  have hM := Nat.add_le_add_right (Nat.mul_le_mul hn
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hn))) 1
  have hadder := IntegerAdder.gateCount_le hw (Nat.succ_le_succ hn) hM
  have hlook := Nat.mul_le_mul hn (Nat.add_le_add (Nat.add_le_add hp ht) hw)
  have htrunc := Nat.mul_le_mul hp hw
  simp only [sizeBound]
  simp only [Nat.succ_eq_add_one] at hadder
  omega

/-- A fixed polynomial in the problem length `N` for each fixed precision
coefficient `c`. The number of summands may be any `n ≤ N`. -/
def polynomialBound (c N : Nat) : Nat :=
  let P := c*N
  let T := (N+1)^c
  sizeBound N P T (P + 2*T + N + 2)

theorem parameter_bounds {c N n s : Nat} (hn : n ≤ N) (hp : width s ≤ c * N.log2) :
    width s ≤ c*N ∧ 2^width s ≤ (N+1)^c ∧
    magnitudeWidth n s+1 ≤ c*N + 2*(N+1)^c + N + 2 := by
  have p := Nat.le_trans hp (Nat.mul_le_mul_left c (Nat.log2_le_self N))
  have base : 2 ^ N.log2 ≤ N+1 := by
    by_cases zero : N = 0
    · simp [zero]
    · exact Nat.le_succ_of_le (Nat.log2_self_le zero)
  have rows : 2 ^ width s ≤ (N+1)^c := calc
    _ ≤ 2 ^ (c * N.log2) := Nat.pow_le_pow_right (by decide) hp
    _ = (2 ^ N.log2) ^ c := Nat.pow_mul' ..
    _ ≤ _ := Nat.pow_le_pow_left base c
  have hl : limit s ≤ (N+1)^c := Nat.le_trans (Nat.sub_le ..)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold width; omega : s ≤ width s)) rows)
  have log := Nat.le_trans (Nat.log2_le_self n) hn
  refine ⟨p, rows, ?_⟩
  unfold magnitudeWidth width at *
  omega

theorem poly_size {c N n s : Nat} (hn : n ≤ N) (hp : width s ≤ c * N.log2) :
    (circuit n s).size ≤ polynomialBound c N := by
  obtain ⟨p,t,w⟩ := parameter_bounds hn hp
  exact Nat.le_trans (cost n s).2 (bound_mono hn p t w)

#print axioms correct
#print axioms cost
#print axioms poly_size
end FloatSumCircuit
