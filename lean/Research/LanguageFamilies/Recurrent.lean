module

public import Research.LanguageFamilies.DFA

@[expose] public section

/-!
# Smooth GRUs and finite-orbit recurrent language classes

The GRU uses reset before the candidate's recurrent matrix, sigmoid
gates and tanh. Each input is a one-hot column and takes one step.
The initialization is specified and arithmetic is exact over the reals.

The construction stores the current DFA state redundantly, at amplitude
1/4. The reset gates produce 2/3 on the current letter's column and 1/2
elsewhere, including the reference column. Subtracting that reference
isolates a single (state, letter) coordinate. A fixed candidate matrix
then compensates the residual from the update gate exactly.
-/

namespace NNExpressivity.Families
noncomputable section

variable {A J Q : Type}

structure Layer (A J : Type) where
  W : J → J → ℝ
  U : J → A → ℝ
  b : J → ℝ

def Layer.eval [Fintype J] (P : Layer A J) (h : Vec J) (a : A) (j : J) : ℝ :=
  (∑ i, P.W j i * h i) + P.U j a + P.b j

structure GRU (A J : Type) where
  reset : Layer A J
  update : Layer A J
  candidate : Layer A J
  init : Vec J
  read : Vec J
  threshold : ℝ

def GRU.mask [Fintype J] (P : GRU A J) (h : Vec J) (a : A) (i : J) : ℝ :=
  sigmoid (P.reset.eval h a i) * h i

def GRU.machine [Fintype J] (P : GRU A J) : Recurrent A (Vec J) where
  init := P.init
  update h a j :=
    let z := sigmoid (P.update.eval h a j)
    (1-z) * h j + z * Real.tanh (P.candidate.eval (P.mask h a) a j)
  read h := decide (P.threshold ≤ ∑ j, P.read j * h j)

theorem gates_strict (u : ℝ) : 0 < sigmoid u ∧ sigmoid u < 1 := by
  unfold sigmoid
  have hp := Real.exp_pos u
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

def pre (x : ℝ) : ℝ := Real.log ((1+x)/(1-x)) / 2

theorem tanh_pre (x : ℝ) (lo : -1 < x) (hi : x < 1) : Real.tanh (pre x) = x := by
  have hd : 0 < 1-x := by linarith
  have h : Real.exp (pre x) * Real.exp (pre x) = (1+x)/(1-x) := by
    rw [← Real.exp_add, show pre x + pre x = Real.log ((1+x)/(1-x)) by unfold pre; ring]
    exact Real.exp_log (div_pos (by linarith) hd)
  have hm := (eq_div_iff hd.ne').mp h
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (div_eq_iff (Real.cosh_pos _).ne').mpr
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hp := Real.exp_pos (pre x)
  field_simp
  nlinarith

abbrev Channel (A Q : Type) := Q × Option A

theorem gru_width [Fintype A] [Fintype Q] :
    Fintype.card (Channel A Q) = Fintype.card Q * (Fintype.card A + 1) := by
  simp [Channel, Fintype.card_prod]

/-- Every row of the candidate matrix subtracts the same state's reference
channel, using one ordinary dense matrix multiplication after the reset. -/
def taps [Fintype A] (T : Q → A → ℝ) (i : Channel A Q) : ℝ :=
  match i.2 with
  | none => -(∑ a, 24 * T i.1 a)
  | some a => 24 * T i.1 a

theorem taps_dot [Fintype A] [Fintype Q] (T : Q → A → ℝ) (m : Vec (Channel A Q)) :
    (∑ i, taps T i * m i) =
      ∑ q, ∑ a, 24 * T q a * (m (q,some a) - m (q,none)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_option]
  simp only [taps, neg_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  ring

section Compilation
variable [DecidableEq Q]

def code (s : Q) (j : Channel A Q) : ℝ := if j.1 = s then 1/4 else 0

def desired (D : DFA A Q) (j : Channel A Q) (s : Q) (a : A) : ℝ :=
  2 * code (D.step s a) j - code s j

theorem pre_desired (D : DFA A Q) (j : Channel A Q) (s : Q) (a : A) :
    Real.tanh (pre (desired D j s a)) = desired D j s a := by
  apply tanh_pre <;> unfold desired code <;> split_ifs <;> norm_num

variable [DecidableEq A] [Fintype A] [Fintype Q]

def ofDFA (D : DFA A Q) : GRU A (Channel A Q) := by
  classical
  exact {
    reset := ⟨fun _ _ => 0, fun j a => if j.2 = some a then Real.log 2 else 0, fun _ => 0⟩
    update := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
    candidate := ⟨fun j => taps (fun s a => pre (desired D j s a)), fun _ _ => 0, fun _ => 0⟩
    init := code D.start
    read := fun j => if j.2 = none ∧ j.1 ∈ D.accept then 4 else 0
    threshold := 1/2
  }

theorem isolated (D : DFA A Q) (s q : Q) (a b : A) :
    (ofDFA D).mask (code s) a (q,some b) - (ofDFA D).mask (code s) a (q,none) =
      if q = s then (if b = a then 1/24 else 0) else 0 := by
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hn : (none : Option A) ≠ some a := by simp
  by_cases h : q = s <;> by_cases k : b = a <;>
    norm_num [GRU.mask, Layer.eval, ofDFA, code, sigmoid, h, k, he, hn]

theorem candidate_eq (D : DFA A Q) (s : Q) (a : A) (j : Channel A Q) :
    (ofDFA D).candidate.eval ((ofDFA D).mask (code s) a) a j =
      pre (desired D j s a) := by
  change (∑ i, taps (fun q b => pre (desired D j q b)) i *
    (ofDFA D).mask (code s) a i) + 0 + 0 = _
  rw [taps_dot]
  simp_rw [isolated]
  rw [Finset.sum_eq_single s]
  · simp [mul_ite]
    ring
  · intro q _ h
    simp [h]
  · simp

theorem gru_step (D : DFA A Q) (s : Q) (a : A) :
    (ofDFA D).machine.update (code s) a = code (D.step s a) := by
  funext j
  have hz : sigmoid ((ofDFA D).update.eval (code s) a j) = 1/2 := by
    norm_num [ofDFA, Layer.eval, sigmoid]
  simp only [GRU.machine, hz, candidate_eq, pre_desired]
  unfold desired
  ring

theorem gru_score (D : DFA A Q) (s : Q) :
    ((∑ j, (ofDFA D).read j * code s j) = 1 ∧ s ∈ D.accept) ∨
    ((∑ j, (ofDFA D).read j * code s j) = 0 ∧ s ∉ D.accept) := by
  classical
  have hn (a : A) (q : Q) : ¬ (some a = none ∧ q ∈ D.accept) := by simp
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  by_cases h : s ∈ D.accept <;>
    norm_num [ofDFA, code, mul_ite, h, hn]

theorem gru_run (D : DFA A Q) (w : List A) :
    (ofDFA D).machine.run w = code (D.eval w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [show (ofDFA D).machine.run (w ++ [a]) =
      (ofDFA D).machine.update ((ofDFA D).machine.run w) a by simp [Recurrent.run], ih, gru_step]
    simp [DFA.eval, DFA.evalFrom]

theorem gru_dfa (D : DFA A Q) :
    (ofDFA D).machine.accepts = D.accepts ∧ FiniteOrbit (ofDFA D).machine := by
  constructor
  · ext w
    change (ofDFA D).machine.read ((ofDFA D).machine.run w) = true ↔ D.eval w ∈ D.accept
    rw [gru_run]
    change decide ((1:ℝ)/2 ≤ ∑ j, (ofDFA D).read j * code (D.eval w) j) = true ↔ _
    rcases gru_score D (D.eval w) with ⟨e,h⟩ | ⟨e,h⟩ <;> rw [e] <;> norm_num [h]
  · apply (Set.finite_range (code (A := A) (Q := Q))).subset
    rintro _ ⟨w,rfl⟩
    exact ⟨D.eval w, (gru_run D w).symm⟩

end Compilation

def GRUFinite (L : Language A) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : GRU A J), P.machine.accepts = L ∧ FiniteOrbit P.machine

theorem gru_iff_regular [Fintype A] (L : Language A) : GRUFinite L ↔ L.IsRegular := by
  classical
  constructor
  · rintro ⟨J,hJ,P,rfl,h⟩
    exact regular_of_finite_orbit _ h
  · rintro ⟨Q,hQ,D,rfl⟩
    exact ⟨Channel A Q, inferInstance, ofDFA D, gru_dfa D⟩

/-! ## Unrestricted dense layers

The paired affine decoders used in the DFA constructions can be absorbed
into ordinary dense recurrent matrices and a single affine threshold head.
The language classes below allow all matrices of the displayed shapes.
-/

structure Head (J : Type) where
  w : Vec J
  b : ℝ

def Head.eval [Fintype J] (R : Head J) (h : Vec J) : ℝ :=
  (∑ j, R.w j * h j) + R.b

structure RNN (A J : Type) where
  hidden : Layer A J
  init : Vec J
  read : Head J

def RNN.machine [Fintype J] (P : RNN A J) (φ : ℝ → ℝ) : Recurrent A (Vec J) where
  init := P.init
  update h a j := φ (P.hidden.eval h a j)
  read h := decide (1/2 ≤ P.read.eval h)

structure LSTM (A J : Type) where
  forget : Layer A J
  input : Layer A J
  candidate : Layer A J
  output : Layer A J
  init : Vec J × Vec J
  read : Head J

def LSTM.machine [Fintype J] (P : LSTM A J) : Recurrent A (Vec J × Vec J) where
  init := P.init
  update m a :=
    let c : Vec J := fun i =>
      sigmoid (P.forget.eval m.2 a i) * m.1 i +
      sigmoid (P.input.eval m.2 a i) * Real.tanh (P.candidate.eval m.2 a i)
    (c, fun i => sigmoid (P.output.eval m.2 a i) * Real.tanh (c i))
  read m := decide (1/2 ≤ P.read.eval m.2)

def RNNFinite (φ : ℝ → ℝ) (L : Language A) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : RNN A J),
    (P.machine φ).accepts = L ∧ FiniteOrbit (P.machine φ)

def DenseLSTMFinite (L : Language A) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : LSTM A J),
    P.machine.accepts = L ∧ FiniteOrbit P.machine

def relu (u : ℝ) := max 0 u

theorem relu_iff_regular [Fintype A] (L : Language A) :
    RNNFinite relu L ↔ L.IsRegular := by
  constructor
  · rintro ⟨J,f,P,rfl,h⟩
    exact regular_of_finite_orbit _ h
  · intro h
    obtain ⟨J,f,P,x,he,hf⟩ := (elman_iff_regular L).mpr h
    let R : RNN A J := ⟨⟨P.W, P.U, fun _ => -1⟩, x, ⟨P.V,0⟩⟩
    have eq : R.machine relu = P.elman x := by
      simp [RNN.machine, R, relu, Layer.eval, Head.eval, Weights.elman, Weights.affine,
        Weights.score, sub_eq_add_neg]
    exact ⟨J,f,R,eq.symm ▸ he,eq.symm ▸ hf⟩

def pairDecode (c k : ℝ) (h : Vec (J × Bool)) (j : J) : ℝ :=
  c - k * (h (j,true) + h (j,false))

def pairHead [Fintype J] (c k : ℝ) (w : Vec J) : Head (J × Bool) :=
  ⟨fun i => -(w i.1 * k), ∑ j, w j * c⟩

theorem pairHead_eval [Fintype J] (c k : ℝ) (w : Vec J) (h : Vec (J × Bool)) :
    (pairHead c k w).eval h = ∑ j, w j * pairDecode c k h j := by
  simp only [Head.eval, pairHead, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold pairDecode
  ring

def pairLayer [Fintype J] (P : Weights A J) (c k t : ℝ) : Layer A (J × Bool) where
  W j i := (pairHead c k (P.W j.1)).w i * (if j.2 then t else -t)
  U j a := P.U j.1 a * (if j.2 then t else -t)
  b j := (pairHead c k (P.W j.1)).b * (if j.2 then t else -t) + (if j.2 then 0 else t)

theorem pairLayer_eval [Fintype J] (P : Weights A J) (c k t : ℝ)
    (h : Vec (J × Bool)) (a : A) (j : J × Bool) :
    (pairLayer P c k t).eval h a j =
      (if j.2 then P.affine (pairDecode c k h) a j.1
       else 1 - P.affine (pairDecode c k h) a j.1) * t := by
  have e := pairHead_eval c k (P.W j.1) h
  unfold Head.eval at e
  simp only [Layer.eval, pairLayer, mul_right_comm _ (if j.2 then t else -t) (h _),
    ← Finset.sum_mul, Weights.affine, ← e]
  split <;> ring

def constLayer (A J : Type) (x : ℝ) : Layer A J :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ => x⟩

theorem constLayer_eval [Fintype J] (x : ℝ) (h : Vec J) (a : A) (j : J) :
    (constLayer A J x).eval h a j = x := by simp [Layer.eval, constLayer]

def denseLSTM [Fintype J] (P : Weights A J) (m : Memory J) : LSTM A (J × Bool) where
  forget := constLayer A _ 0
  input := constLayer A _ 0
  candidate := constLayer A _ 1
  output := pairLayer P 35 (30 / gain) (Real.log 2)
  init := m
  read := pairHead 35 (30 / gain) P.V

theorem denseLSTM_eq [Fintype J] (P : Weights A J) (m : Memory J) :
    (denseLSTM P m).machine = P.lstm m := by
  have h (x : Vec (J × Bool)) : pairDecode 35 (30/gain) x = decode x := by
    funext j
    unfold pairDecode decode
    ring
  simp only [LSTM.machine, denseLSTM, constLayer_eval, pairLayer_eval, pairHead_eval, h,
    Weights.lstm, outputGate, Weights.score]

theorem denseLSTM_iff_regular [Fintype A] (L : Language A) :
    DenseLSTMFinite L ↔ L.IsRegular := by
  constructor
  · rintro ⟨J,f,P,rfl,h⟩
    exact regular_of_finite_orbit _ h
  · intro h
    obtain ⟨J,f,P,m,he,hf⟩ := (lstm_iff_regular L).mpr h
    refine ⟨J × Bool, inferInstance, denseLSTM P m, ?_⟩
    rw [denseLSTM_eq]
    exact ⟨he,hf⟩

/-! ## A sufficient condition on an arbitrary scalar activation

Any nonzero second finite difference suffices. Two neurons per logical
coordinate implement the Boolean conjunction on the three possible sums
of two tests. No approximation or iteration over a prefix is needed.
-/

def Curved (φ : ℝ → ℝ) : Prop :=
  ∃ x d : ℝ, φ x + φ (x + 2*d) ≠ 2 * φ (x+d)

def gap (φ : ℝ → ℝ) (u t : ℝ) : ℝ :=
  φ u + φ (u+t) - (φ (u+2*t) + φ (u-t))

theorem gap_exists {φ : ℝ → ℝ} (h : Curved φ) : ∃ u t, gap φ u t ≠ 0 := by
  obtain ⟨x,d,hd⟩ := h
  by_contra! hz
  have h₁ := hz (x+d/2) (d/2)
  have h₂ := hz (x+d) (d/2)
  unfold gap at h₁ h₂
  apply hd
  ring_nf at h₁ h₂ ⊢
  linarith

def Layer.shift (P : Layer A J) (u : ℝ) : Layer A J :=
  { P with b := fun i => P.b i + u }

theorem shift_eval [Fintype J] (P : Layer A J) (u : ℝ) (x : Vec J) (a : A) (i : J) :
    (P.shift u).eval x a i = P.eval x a i + u := by
  simp [Layer.eval, Layer.shift, add_assoc]

def pairState (φ : ℝ → ℝ) (u t : ℝ) (v : Vec J) (j : J × Bool) : ℝ :=
  φ ((if j.2 then v j.1 else 1 - v j.1) * t + u)

def intercept (φ : ℝ → ℝ) (u t : ℝ) : ℝ := (φ u + φ (u+t)) / gap φ u t

theorem decode_three {φ : ℝ → ℝ} {u t : ℝ} (hg : gap φ u t ≠ 0)
    (v : Vec J) (j : J) (hv : v j = 0 ∨ v j = 1 ∨ v j = 2) :
    pairDecode (intercept φ u t) (1 / gap φ u t) (pairState φ u t v) j =
      max 0 (v j - 1) := by
  simp only [pairDecode, pairState, intercept, ite_true, Bool.false_eq_true, ite_false]
  rcases hv with h | h | h
  · rw [h]
    norm_num [add_comm t u]
    ring
  · rw [h]
    norm_num [add_comm t u]
    ring
  · rw [h, show 2*t+u = u+2*t by ring, show (1-2)*t+u = u-t by ring]
    norm_num
    field_simp
    unfold gap
    ring

theorem activation_iff_regular [Fintype A] {φ : ℝ → ℝ} (h : Curved φ) (L : Language A) :
    RNNFinite φ L ↔ L.IsRegular := by
  classical
  constructor
  · rintro ⟨J,f,P,rfl,hf⟩
    exact regular_of_finite_orbit _ hf
  · rintro ⟨Q,hQ,D,rfl⟩
    obtain ⟨u,t,hg⟩ := gap_exists h
    let c := intercept φ u t
    let k := 1 / gap φ u t
    let e : Tag A Q → Vec (Tag A Q × Bool) := fun z => pairState φ u t (tests z)
    have dec (z : Tag A Q) : pairDecode c k (e z) = oneHot z := by
      funext j
      exact (decode_three hg _ _ (tests_range z j)).trans (tests_relu z j)
    let R : RNN A (Tag A Q × Bool) :=
      ⟨(pairLayer (compile D) c k t).shift u, e none, pairHead c k (compile D).V⟩
    refine ⟨Tag A Q × Bool, inferInstance, R, simulation D _ e rfl ?_ ?_⟩
    · intro z a
      funext j
      simp only [RNN.machine, R, shift_eval, pairLayer_eval, dec, affine_oneHot]
      rfl
    · intro z
      simp only [RNN.machine, R, pairHead_eval, dec, decide_eq_true_eq]
      exact read_oneHot D z

theorem sigmoid_curved : Curved sigmoid := by
  refine ⟨0, Real.log 2, ?_⟩
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  rw [two_mul (Real.log 2)]
  norm_num [sigmoid, Real.exp_add, he]

theorem tanh_curved : Curved Real.tanh := by
  refine ⟨0, Real.log 2, ?_⟩
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  rw [two_mul (Real.log 2)]
  norm_num [Real.tanh_eq, Real.exp_neg, Real.exp_add, he]

theorem recurrent_classes [Fintype A] :
    {L : Language A | RNNFinite relu L} = {L | L.IsRegular} ∧
    {L : Language A | RNNFinite sigmoid L} = {L | L.IsRegular} ∧
    {L : Language A | RNNFinite Real.tanh L} = {L | L.IsRegular} ∧
    {L : Language A | GRUFinite L} = {L | L.IsRegular} ∧
    {L : Language A | DenseLSTMFinite L} = {L | L.IsRegular} :=
  ⟨Set.ext (fun L => relu_iff_regular L),
    Set.ext (fun L => activation_iff_regular sigmoid_curved L),
    Set.ext (fun L => activation_iff_regular tanh_curved L),
    Set.ext (fun L => gru_iff_regular L), Set.ext (fun L => denseLSTM_iff_regular L)⟩

end
end NNExpressivity.Families
