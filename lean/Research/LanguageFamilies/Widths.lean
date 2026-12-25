module

public import Research.LanguageFamilies.Recurrent

@[expose] public section

namespace NNExpressivity.Families

/-- Every DFA compiles exactly, with a finite orbit, at the displayed widths. -/
theorem dfa_widths {A Q : Type} [Fintype A] [Fintype Q] (D : DFA A Q) :
    let q := Fintype.card Q
    let s := Fintype.card A
    (∃ (J : Type) (_ : Fintype J) (R : RNN A J), Fintype.card J = q*s+1 ∧
        (R.machine relu).accepts = D.accepts ∧ FiniteOrbit (R.machine relu)) ∧
    (∀ φ ∈ ({sigmoid, Real.tanh} : Set (ℝ → ℝ)),
        ∃ (J : Type) (_ : Fintype J) (R : RNN A J), Fintype.card J = 2*(q*s+1) ∧
          (R.machine φ).accepts = D.accepts ∧ FiniteOrbit (R.machine φ)) ∧
    (∃ (J : Type) (_ : Fintype J) (G : GRU A J), Fintype.card J = q*(s+1) ∧
        G.machine.accepts = D.accepts ∧ FiniteOrbit G.machine) ∧
    (∃ (J : Type) (_ : Fintype J) (M : LSTM A J), Fintype.card J = 2*(q*s+1) ∧
        M.machine.accepts = D.accepts ∧ FiniteOrbit M.machine) := by
  -- The Elman update is a ReLU layer with bias -1.
  have relu_eq {J : Type} [Fintype J] (P : Weights A J) (x : Vec J) :
      (⟨⟨P.W, P.U, fun _ => -1⟩, x, ⟨P.V, 0⟩⟩ : RNN A J).machine relu = P.elman x := by
    simp [RNN.machine, relu, Layer.eval, Head.eval, Weights.elman, Weights.affine,
      Weights.score, sub_eq_add_neg]
  classical
  intro q s
  -- Widths of the exact index types.
  have tag : Fintype.card (Tag A Q) = q*s+1 := (widths (A := A) (Q := Q)).1
  have pair : Fintype.card (Tag A Q × Bool) = 2*(q*s+1) :=
    (widths (A := A) (Q := Q)).2.trans (Nat.mul_comm _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ReLU: one neuron per tag.
    refine ⟨Tag A Q, inferInstance,
      ⟨⟨(compile D).W, (compile D).U, fun _ => -1⟩, oneHot none, ⟨(compile D).V, 0⟩⟩,
      tag, ?_⟩
    rw [relu_eq (compile D) (oneHot none)]
    exact elman_dfa D
  · -- Sigmoid and tanh: two neurons per tag.
    intro φ hφ
    have hc : Curved φ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with h | h
      · rw [h]
        exact sigmoid_curved
      · rw [h]
        exact tanh_curved
    obtain ⟨u,t,hg⟩ := gap_exists hc
    let c := intercept φ u t
    let k := 1 / gap φ u t
    let e : Tag A Q → Vec (Tag A Q × Bool) := fun z => pairState φ u t (tests z)
    have dec (z : Tag A Q) : pairDecode c k (e z) = oneHot z := by
      funext j
      exact (decode_three hg _ _ (tests_range z j)).trans (tests_relu z j)
    let R : RNN A (Tag A Q × Bool) :=
      ⟨(pairLayer (compile D) c k t).shift u, e none, pairHead c k (compile D).V⟩
    refine ⟨Tag A Q × Bool, inferInstance, R, pair, simulation D _ e rfl ?_ ?_⟩
    · intro z a
      funext j
      simp only [RNN.machine, R, shift_eval, pairLayer_eval, dec, affine_oneHot]
      rfl
    · intro z
      simp only [RNN.machine, R, pairHead_eval, dec, decide_eq_true_eq]
      exact read_oneHot D z
  · -- GRU: one reference channel and one channel per letter for each state.
    exact ⟨Channel A Q, inferInstance, ofDFA D, gru_width, gru_dfa D⟩
  · -- LSTM: two hidden coordinates per tag.
    refine ⟨Tag A Q × Bool, inferInstance,
      denseLSTM (compile D) (pack (tests none)), pair, ?_⟩
    rw [denseLSTM_eq]
    exact lstm_dfa D

end NNExpressivity.Families
