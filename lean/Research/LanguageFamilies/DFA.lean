module

public import Research.LanguageFamilies.Finite

@[expose] public section

/-!
# Exact recurrent networks with finite reachable sets

An Elman ReLU layer and a tied family of ordinary sigmoid/tanh LSTMs
implement every DFA, with one update per input letter and no end marker.
Only fixed affine maps, coordinatewise activations and the standard LSTM
products are used. Arithmetic is exact, initial vectors are specified,
and the sizes below are constructive upper bounds. The converse assumes
finitely many reachable *full* configurations, not just finite width.
-/

namespace NNExpressivity.Families
noncomputable section

abbrev Vec (Q : Type*) := Q → ℝ
def oneHot {Q : Type*} [DecidableEq Q] (a : Q) : Vec Q :=
  fun c => if c = a then 1 else 0

variable {A Q J S : Type}

def FiniteOrbit (M : Recurrent A S) : Prop := (Set.range M.run).Finite

theorem regular_of_finite_orbit (M : Recurrent A S) (h : FiniteOrbit M) :
    M.accepts.IsRegular := by
  let K := Set.range M.run
  let : Fintype K := Set.Finite.fintype h
  have closed (s : K) (a : A) : M.update s.val a ∈ K := by
    obtain ⟨s,w,rfl⟩ := s
    exact ⟨w ++ [a], by simp [Recurrent.run]⟩
  let R : Recurrent A K :=
    ⟨⟨M.init, [], rfl⟩, fun s a => ⟨M.update s.val a, closed s a⟩, fun s => M.read s.val⟩
  have proj (w : List A) (s : K) :
      (w.foldl R.update s).val = w.foldl M.update s.val := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => exact ih (R.update s a)
  have eq : M.accepts = R.accepts := by
    ext w
    change M.read (w.foldl M.update R.init.val) = true ↔
      M.read (w.foldl R.update R.init).val = true
    rw [proj]
  rw [eq]
  exact R.regular

/-- U is applied to a one-hot input, so the active column is U · a. -/
structure Weights (A J : Type) where
  W : J → J → ℝ
  U : J → A → ℝ
  V : J → ℝ

def Weights.affine [Fintype J] (P : Weights A J) (h : Vec J) (a : A) (j : J) : ℝ :=
  (∑ i, P.W j i * h i) + P.U j a

def Weights.score [Fintype J] (P : Weights A J) (h : Vec J) : ℝ :=
  ∑ i, P.V i * h i

def Weights.elman [Fintype J] (P : Weights A J) (h₀ : Vec J) :
    Recurrent A (Vec J) where
  init := h₀
  update h a j := max 0 (P.affine h a j - 1)
  read h := decide (1/2 ≤ P.score h)

def sigmoid (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

def gain : ℝ := Real.tanh (Real.tanh 1)

theorem gain_ne : gain ≠ 0 := by
  have pos (x : ℝ) (hx : 0 < x) : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos _)
  exact (pos _ (pos 1 zero_lt_one)).ne'

/-- Two hidden coordinates per logical bit. This fixed affine map folds
into the recurrent and readout weights. It never uses the cell state. -/
def decode (h : Vec (J × Bool)) (j : J) : ℝ :=
  35 - 30 * ((h (j,true) + h (j,false)) / gain)

def outputGate (u : ℝ) (b : Bool) : ℝ :=
  sigmoid ((if b then u else 1 - u) * Real.log 2)

abbrev Memory (J : Type) := Vec (J × Bool) × Vec (J × Bool)

/-- A standard LSTM with tied weights. Both input and forget gates have
zero logits. The candidate has unit preactivation. Only the output gate
depends on the input and previous hidden vector. -/
def Weights.lstm [Fintype J] (P : Weights A J) (m₀ : Memory J) :
    Recurrent A (Memory J) where
  init := m₀
  update m a :=
    let c : Vec (J × Bool) := fun i =>
      sigmoid 0 * m.1 i + sigmoid 0 * Real.tanh 1
    let h : Vec (J × Bool) := fun i =>
      outputGate (P.affine (decode m.2) a i.1) i.2 * Real.tanh (c i)
    (c,h)
  read m := decide (1/2 ≤ P.score (decode m.2))

def pack (u : Vec J) : Memory J :=
  (fun _ => Real.tanh 1, fun i => outputGate (u i.1) i.2 * gain)

theorem lstm_step [Fintype J] (P : Weights A J) (m₀ : Memory J) (u : Vec J) (a : A) :
    (P.lstm m₀).update (pack u) a = pack (P.affine (decode (pack u).2) a) := by
  have hc : sigmoid 0 * Real.tanh 1 + sigmoid 0 * Real.tanh 1 = Real.tanh 1 := by
    simp only [sigmoid, Real.exp_zero]
    ring
  simp only [Weights.lstm, pack, hc, gain]

/-- For u = 0,1,2 the sums of the two output gates are 7/6, 7/6, 17/15.
The decoder therefore returns the conjunction exactly. -/
theorem decode_pack (u : Vec J) (j : J) (hu : u j = 0 ∨ u j = 1 ∨ u j = 2) :
    decode (pack u).2 j = max 0 (u j - 1) := by
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have he2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, he]
    norm_num
  have hn : Real.exp (-Real.log 2) = 1/2 := by rw [Real.exp_neg, he, one_div]
  simp only [decode, pack, ← add_mul, mul_div_cancel_right₀ _ gain_ne]
  rcases hu with h | h | h <;> rw [h] <;> norm_num [outputGate, sigmoid, he, he2, hn]

/-- The sentinel represents the empty prefix. A live coordinate stores
the state immediately before the last letter, and that letter. -/
abbrev Tag (A Q : Type) := Option (Q × A)

def target (D : DFA A Q) : Tag A Q → Q
  | none => D.start
  | some (q,a) => D.step q a

theorem widths [Fintype A] [Fintype Q] :
    Fintype.card (Tag A Q) = Fintype.card Q * Fintype.card A + 1 ∧
    Fintype.card (Tag A Q × Bool) = (Fintype.card Q * Fintype.card A + 1) * 2 := by
  simp [Tag, Fintype.card_prod]

section Compiler
variable [DecidableEq A] [DecidableEq Q]

def tests (z j : Tag A Q) : ℝ :=
  oneHot (z.map Prod.fst) (j.map Prod.fst) + oneHot (z.map Prod.snd) (j.map Prod.snd)

theorem tests_range (z j : Tag A Q) :
    tests z j = 0 ∨ tests z j = 1 ∨ tests z j = 2 := by
  unfold tests oneHot
  split_ifs <;> norm_num

theorem tests_relu (z j : Tag A Q) : max 0 (tests z j - 1) = oneHot z j := by
  have eq : j = z ↔ j.map Prod.fst = z.map Prod.fst ∧ j.map Prod.snd = z.map Prod.snd := by
    cases j <;> cases z <;> simp [Prod.ext_iff]
  simp only [tests, oneHot, eq]
  split_ifs <;> norm_num <;> tauto

theorem decoded_tests (z : Tag A Q) : decode (pack (tests z)).2 = oneHot z := by
  funext j
  rw [decode_pack _ _ (tests_range z j), tests_relu]

def compile (D : DFA A Q) : Weights A (Tag A Q) := by
  classical
  exact {
    W := fun j i => oneHot (some (target D i)) (j.map Prod.fst)
    U := fun j a => oneHot (some a) (j.map Prod.snd)
    V := fun i => if target D i ∈ D.accept then 1 else 0
  }

variable [Fintype A] [Fintype Q]

theorem affine_oneHot (D : DFA A Q) (z : Tag A Q) (a : A) :
    (compile D).affine (oneHot z) a = tests (some (target D z, a)) := by
  funext j
  simp [Weights.affine, compile, tests, oneHot]

theorem score_oneHot (D : DFA A Q) (z : Tag A Q) :
    (compile D).score (oneHot z) = 1 ∧ target D z ∈ D.accept ∨
    (compile D).score (oneHot z) = 0 ∧ target D z ∉ D.accept := by
  classical
  by_cases h : target D z ∈ D.accept <;> simp [Weights.score, compile, oneHot, h]

theorem read_oneHot (D : DFA A Q) (z : Tag A Q) :
    1/2 ≤ (compile D).score (oneHot z) ↔ target D z ∈ D.accept := by
  rcases score_oneHot D z with ⟨e,h⟩ | ⟨e,h⟩ <;> rw [e] <;> norm_num [h]

theorem elman_step (D : DFA A Q) (h₀ : Vec (Tag A Q)) (z : Tag A Q) (a : A) :
    ((compile D).elman h₀).update (oneHot z) a = oneHot (some (target D z,a)) := by
  funext j
  simp only [Weights.elman, affine_oneHot, tests_relu]

theorem lstm_transition (D : DFA A Q) (m₀ : Memory (Tag A Q)) (z : Tag A Q) (a : A) :
    ((compile D).lstm m₀).update (pack (tests z)) a =
      pack (tests (some (target D z,a))) := by
  rw [lstm_step, decoded_tests, affine_oneHot]

end Compiler

section Languages
variable [Fintype A] [Fintype Q]

theorem simulation (D : DFA A Q) (M : Recurrent A S) (e : Tag A Q → S)
    (h₀ : M.init = e none)
    (hs : ∀ z a, M.update (e z) a = e (some (target D z,a)))
    (hr : ∀ z, M.read (e z) = true ↔ target D z ∈ D.accept) :
    M.accepts = D.accepts ∧ FiniteOrbit M := by
  have inv (w : List A) : ∃ z, M.run w = e z ∧ target D z = D.eval w := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨none,h₀,rfl⟩
    | append_singleton w a ih =>
      obtain ⟨z,hz,hq⟩ := ih
      refine ⟨some (target D z,a),?_,?_⟩
      · rw [show M.run (w ++ [a]) = M.update (M.run w) a by simp [Recurrent.run], hz, hs]
      · rw [target, hq]
        simp [DFA.eval, DFA.evalFrom]
  constructor
  · ext w
    obtain ⟨z,hz,hq⟩ := inv w
    change M.read (M.run w) = true ↔ D.eval w ∈ D.accept
    rw [hz,hr,hq]
  · apply (Set.finite_range e).subset
    rintro _ ⟨w,rfl⟩
    obtain ⟨z,hz,_⟩ := inv w
    exact ⟨z,hz.symm⟩

theorem elman_dfa [DecidableEq A] [DecidableEq Q] (D : DFA A Q) :
    let M := (compile D).elman (oneHot none)
    M.accepts = D.accepts ∧ FiniteOrbit M := by
  apply simulation D _ oneHot rfl (elman_step D _)
  intro z
  simp only [Weights.elman, decide_eq_true_eq, read_oneHot]

theorem lstm_dfa [DecidableEq A] [DecidableEq Q] (D : DFA A Q) :
    let M := (compile D).lstm (pack (tests none))
    M.accepts = D.accepts ∧ FiniteOrbit M := by
  apply simulation D _ (fun z => pack (tests z)) rfl (lstm_transition D _)
  intro z
  simp only [Weights.lstm, decoded_tests, decide_eq_true_eq, read_oneHot]

end Languages

def ElmanFinite (L : Language A) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : Weights A J) (x : Vec J),
    (P.elman x).accepts = L ∧ FiniteOrbit (P.elman x)

def LSTMFinite (L : Language A) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : Weights A J) (m : Memory J),
    (P.lstm m).accepts = L ∧ FiniteOrbit (P.lstm m)

theorem elman_iff_regular [Fintype A] (L : Language A) : ElmanFinite L ↔ L.IsRegular := by
  classical
  constructor
  · rintro ⟨J,hJ,P,x,rfl,h⟩
    exact regular_of_finite_orbit _ h
  · rintro ⟨Q,hQ,D,rfl⟩
    exact ⟨Tag A Q, inferInstance, compile D, oneHot none, elman_dfa D⟩

theorem lstm_iff_regular [Fintype A] (L : Language A) : LSTMFinite L ↔ L.IsRegular := by
  classical
  constructor
  · rintro ⟨J,hJ,P,m,rfl,h⟩
    exact regular_of_finite_orbit _ h
  · rintro ⟨Q,hQ,D,rfl⟩
    exact ⟨Tag A Q, inferInstance, compile D, pack (tests none), lstm_dfa D⟩

end
end NNExpressivity.Families
