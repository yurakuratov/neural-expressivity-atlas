import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedIntegerAdder
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformLookup
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatSumCircuit

/-! A gate-indexed writer for the Appendix A sum. It shares the simulation
circuit and numerical semantics with FloatSumCircuit. -/
namespace FloatTruncation
open Threshold Threshold.Layout
open SharedDNF.Embedding (address block offset)

private def leadingIndex (w : Nat) (hw : w ≤ A) (two : 2 ≤ A) : Indexed (leading w) A := by
  let clear : Indexed (.bank fun i : Fin w => (⟨.atMost,0,above i⟩ : Gate w)) A := {
    read := fun _ wire i => ⟨.atMost,0,w-i.val-1,wire ∘ higherBit i⟩
    correct := fun _ _ _ => by simp only [row, above, ofFn_row]
    bounded := fun _ _ i => by change w-i.val-1 ≤ A; omega }
  refine (Indexed.fork (.wires id) clear).seq (.bank _ (fun i => ?_))
  by_cases h : i.val = 0 <;> simp [h, Gate.andGate] <;> omega

def truncateIndex (w s : Nat) (neg : Bool) (hw : w ≤ A) (two : 2 ≤ A) :
    Indexed (circuit w s neg) A := by
  let terms : Indexed (.bank fun u : Fin (FloatAccumulator.width s*w) =>
    selectedGate (offset u) (source s neg (offset u) (block u))) A := by
    apply Indexed.bank
    intro u
    cases e : source s neg (offset u) (block u) with
    | inl b => cases b <;> simp [selectedGate, Gate.orGate, Gate.andGate] <;> omega
    | inr i => exact two
  let outs : Indexed (.bank fun j : Fin (FloatAccumulator.width s) =>
    Gate.orGate (List.ofFn (address j : Fin w → _))) A := {
    read := fun _ wire j => ⟨.atLeast,1,w,wire ∘ address j⟩
    correct := fun _ _ _ => by simp only [row, Gate.orGate, ofFn_row]
    bounded := fun _ _ _ => hw }
  exact (Indexed.fork (.wires id) (leadingIndex w hw two)).seq (terms.seq outs)

end FloatTruncation

namespace FloatSumCircuit
open Threshold Threshold.Layout
open FloatAccumulator (width magnitudeWidth contributionBit sumCircuit)
open SharedDNF (Word wordAt)

/-- The same bound covers truth-table rows, weighted columns, neighboring
column pairs, carry intervals and leading-bit choices. -/
def sumArity (n s : Nat) :=
  let w := magnitudeWidth n s+1
  max (max 1 (max (width s) (2^width s))) (max w (IntegerAdder.adderArity n w (n.log2+1)))

private def signedSumIndex (n s w : Nat) (neg : Bool) (ha : max 1 (max (width s) (2^width s)) ≤ A)
    (hi : IntegerAdder.adderArity n w (n.log2+1) ≤ A) : Indexed (sumCircuit n s w neg) A := by
  let p := width s
  let φ := fun (x : Word p) (_ : Nat) (j : Fin w) => contributionBit neg x j.val
  let query := fun r (_ : Nat) j => contributionBit neg (wordAt p r) j
  let lookup : Indexed (.ofDNF (SharedDNF.Embedding.circuit n φ)) A := {
    read := fun base wire => lookupRow n p w base wire query
    correct := fun base wire j => lookupRow_correct φ base wire query (fun _ _ _ => rfl) j
    bounded := fun base wire j => Nat.le_trans (lookupRow_arity n p w base wire query j) ha }
  exact lookup.seq ((IntegerAdder.sumIndex n w w).enlarge hi)

/-- Random access to all gates, including both signs, the modular integer
sums, the two truncations and the final sign selection. -/
def sumLayout (n s : Nat) : Indexed (circuit n s) (sumArity n s) := by
  let w := magnitudeWidth n s+1
  have ha : max 1 (max (width s) (2^width s)) ≤ sumArity n s := Nat.le_max_left ..
  have hw : w ≤ sumArity n s := by unfold sumArity; dsimp [w]; omega
  have hi : IntegerAdder.adderArity n w (n.log2+1) ≤ sumArity n s := by unfold sumArity; dsimp [w]; omega
  have two : 2 ≤ sumArity n s := Nat.le_trans (Nat.le_max_left ..) hi
  unfold circuit
  split
  · exact .bank _ (fun _ => Nat.zero_le _)
  · let sums (neg : Bool) := signedSumIndex n s w neg ha hi
    let pos := (sums false).seq (Indexed.fork (.wires (fun _ : Fin 1 => Fin.last (magnitudeWidth n s)))
      (FloatTruncation.truncateIndex w s false hw two))
    let neg := (sums true).seq (FloatTruncation.truncateIndex w s true hw two)
    let select : Indexed (choose (width s)) (sumArity n s) :=
      (Indexed.fork (.wires id) (.bank _ (fun _ => by change 1 ≤ sumArity n s; omega))).seq
        ((Indexed.fork (.bank _ (fun _ => two)) (.bank _ (fun _ => two))).seq (.bank _ (fun _ => two)))
    exact (pos.fork neg).seq select

theorem sumLayout_tokens (n s : Nat) :
    (sumLayout n s).tokens.trace = Prefix.encode (compile (circuit n s)) := Indexed.tokens_correct _

/-- The raw tokens for any selected output bit decode to the corresponding
bit of the packed, rounded sum of the input floats. -/
theorem sumLayout_bit (n s : Nat) (i : Fin (width s)) (x : Word (n*width s)) :
    Prefix.readCVP (((sumLayout n s).bitTokens i).trace ++ Prefix.assignment x) =
      some (FloatAccumulator.pack s (sumSpec x) i) := by
  rw [Indexed.bitTokens_correct]
  let C := circuit n s
  exact (Prefix.readCVP_last _ x).trans (congrArg some (((Prefix.focus_spec (compile C) x (port C i)).1.trans
    (compile_eval C x i)).trans (congrFun (correct x) i)))

/-- A common polynomial bound on row arities, lengths of predicate scans,
and gate addresses, at logarithmic precision. -/
def writerBound (c N : Nat) :=
  let P := c*N
  let T := (N+1)^c
  let W := P + 2*T + N + 2
  let M := N*(2*(N+1))+1
  max (N*P+1+polynomialBound c N) (max 2 (max P (max T (max W (M*M)))))

theorem layout_bounds {c N n s : Nat} (hn : n ≤ N) (hp : width s ≤ c*N.log2) :
    n*width s+1+(circuit n s).size ≤ writerBound c N ∧
    max 1 (sumArity n s) ≤ writerBound c N := by
  obtain ⟨p,t,w⟩ := parameter_bounds hn hp
  have inputs := Nat.mul_le_mul hn p
  have gates := poly_size hn hp
  have pow : 2^n.log2 ≤ N+1 := by
    by_cases h : n = 0
    · simp [h]
    · exact Nat.le_trans (Nat.log2_self_le h) (Nat.le_succ_of_le hn)
  have base : 2^(n.log2+1) ≤ 2*(N+1) := by rw [Nat.pow_succ]; omega
  have u := Nat.mul_le_mul hn base
  have square := Nat.mul_le_mul (Nat.succ_le_succ u) (Nat.succ_le_succ u)
  have col := Nat.mul_le_mul_left n (Nat.sub_le (2^(n.log2+1)) 1)
  have lower := Nat.le_mul_of_pos_right (N*(2*(N+1))+1) (Nat.zero_lt_succ (N*(2*(N+1))))
  dsimp only [writerBound, sumArity, IntegerAdder.adderArity, Nat.succ_eq_add_one] at *
  omega

/-- Clock length is a parameter of the actual schedule, including silent ticks. -/
private def ticks {t : Nat} (_ : SharedDNF.UniformDNF.Schedule t α) := t

theorem sumLayout_clock {c N n s : Nat} (hn : n ≤ N) (hp : width s ≤ c*N.log2)
    (i : Fin (width s)) :
    ticks ((sumLayout n s).bitTokens i) < 2^(3*((writerBound c N+1).log2+1)+3) := by
  obtain ⟨h,a⟩ := layout_bounds hn hp
  exact output_clock_fits (by omega) (by omega) a h

/-- The shared true node used by the prefix grammar costs at most one gate.
The initial lookup keeps it from adding a level to the signed accumulator. -/
theorem sumLayout_cost {c N n s : Nat} (hn : n ≤ N) (hp : width s ≤ c*N.log2)
    (i : Fin (width s)) :
    let C := circuit n s
    let out := Prefix.focus (compile C) (port C i)
    out.1+1-n*width s ≤ polynomialBound c N+1 ∧ Prefix.levels out.2 (Fin.last out.1) ≤ 20 := by
  let C := circuit n s
  let out := Prefix.focus (compile C) (port C i)
  have spec := Prefix.focus_spec (compile C) (fun _ => false) (port C i)
  have count : out.1+1 ≤ max (n*width s+1) (n*width s+1+C.size) := spec.2.2
  have size : C.size ≤ polynomialBound c N := poly_size hn hp
  refine ⟨by change out.1+1-n*width s ≤ _; omega, Nat.le_trans spec.2.1 (Nat.max_le.mpr ⟨by decide, ?_⟩)⟩
  by_cases zero : s = 0
  · have lev := compile_depth C i
    have shallow : C.depth = 1 := by simp [C, circuit, zero, Net.depth]
    omega
  · let w := magnitudeWidth n s + 1
    have acc (neg : Bool) : Covered (sumCircuit n s w neg) 0 1 :=
      ⟨covered_dnf _, covered_of_le _ (by rw [Net.ofDNF_depth]; decide)⟩
    have start (neg : Bool) : 1 ≤ 0+(sumCircuit n s w neg).depth := by
      simp only [sumCircuit, Net.depth, Net.ofDNF_depth]; omega
    have cov : Covered C 0 1 := by
      simp only [C, circuit, ite_eq_right zero, signedCircuit, Covered]
      exact ⟨⟨⟨acc false, trivial, covered_of_le _ (start false)⟩,
        ⟨acc true, covered_of_le _ (start true)⟩⟩, covered_of_le _ (by
          simp only [Net.depth]; have := start true; dsimp [w] at this; omega)⟩
    exact Nat.le_trans (compile_depth_of_covered C cov i) (cost n s).1

#print axioms sumLayout_cost
#print axioms sumLayout_clock
#print axioms sumLayout_tokens
#print axioms sumLayout_bit
end FloatSumCircuit
