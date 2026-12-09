import Papers.«13-2106.16213v3-SaturatedTransformers».lean.TransformerSimulation

namespace Saturated
open SharedDNF Threshold
open SharedDNF.Embedding (token address)

private theorem as_family {arity out : Nat → Nat} (F : ∀ n, Word (arity n) → Word (out n))
    (h : Batch (fun n (i : Fin (out n)) x => F n x i))
    (poly : Polynomial Q) (ho : ∀ n, out n ≤ Q n) : NonuniformTC0 F := by
  classical
  obtain ⟨P,hP,D,cs⟩ := h
  let C := fun n (i : Fin (out n)) => Classical.choose (cs n i)
  have good := fun n i => Classical.choose_spec (cs n i)
  let net := fun n => Net.seq (Net.bundle (C n)) (Net.wires (fun i => address i (0 : Fin 1)))
  have cost n := Net.bundle_cost (C n) (fun i => (good n i).2.1) (fun i => (good n i).2.2)
  refine ⟨net,fun n x => ?_,⟨_,.times poly hP,fun n => ?_⟩,D,fun n => ?_⟩
  · funext i; exact (congrFun (Net.bundle_eval (C n) x i) 0).trans ((good n i).1 x)
  · exact Nat.le_trans (cost n).1 (Nat.mul_le_mul_right _ (ho n))
  · exact (cost n).2

/-- The initial token is read as a word of fixed width k; its position is
hardwired only in the circuit. Token decoding and positional embedding are local. -/
private theorem read_token (k : Nat) : Readable (fun n (i : Fin n) (x : Word (n*k)) => token x i) := by
  have h := batch_table (w := fun _ => k)
    (fun n (q : Fin n × (Word k → Bool)) j (x : Word (n*k)) => x (address q.1 j))
    (batch_reindex batch_inputs (fun n (q : (Fin n × (Word k → Bool)) × Fin k) => address q.1.1 q.2))
    (K := k) (fun n => Nat.le_mul_of_pos_right k (by unfold scale; omega)) (fun _ q => q.2)
  exact h

structure Model (k d H : Nat) where
  embed : Word k → Nat → Fin d → Dyadic
  embedBound : ∃ C, ∀ x i j, (embed x i j).size ≤ C*(bits i+1)
  layers : List (Block d H)
  accept : (Fin d → Dyadic) → Bool
  empty : Bool

def initial (M : Model k d H) (x : Word (n*k)) : State d n :=
  fun i j => M.embed (token x i) (i.val+1) j

def decision (M : Model k d H) (n : Nat) (x : Word (n*k)) : Bool :=
  if h : 0 < n then M.accept (run M.layers saturated (initial M x) ⟨0,h⟩) else M.empty

private theorem initial_data (M : Model k d H) :
    Data (fun n (p : Fin n × Fin d) (x : Word (n*k)) => initial M x p.1 p.2) := by
  refine ⟨read_map (read_token k) (fun n (p : Fin n × Fin d) => p.1)
    (fun _ p w => M.embed w (p.1.val+1) p.2),?_⟩
  obtain ⟨C,h⟩ := M.embedBound
  exact ⟨C,fun _ p x => Nat.le_trans (h ..) (Nat.mul_le_mul_left C
    (Nat.add_le_add_right (Nat.succ_le_succ (log_mono p.1.isLt)) 1))⟩

theorem layer_representation_size (M : Model k d H) (prefixLayers : List (Block d H)) :
    ∃ C, ∀ n (x : Word (n*k)) i j,
      (run prefixLayers saturated (initial M x) i j).size ≤ C*scale n := by
  obtain ⟨K,h⟩ := (initial_data M).small
  obtain ⟨P,hp⟩ := saturated_layers prefixLayers K
  exact ⟨P,fun n x i j => hp n _ (fun i j => h n (i,j) x) i j⟩

private theorem stack_data {a : Nat → Nat} (layers : List (Block d H)) (s : ∀ n, Word (a n) → State d n)
    (h : Data (fun n (p : Fin n × Fin d) x => s n x p.1 p.2)) :
    Data (fun n (p : Fin n × Fin d) x => run layers saturated (s n x) p.1 p.2) := by
  induction layers generalizing s with
  | nil => exact h
  | cons B tail ih => exact ih _ (block_data B s h)

/-- Theorem 5. The fixed local readout may even be any predicate of the final
first vector; this includes the paper's affine threshold. Every length has a
correct circuit with one global polynomial size bound and constant depth. -/
theorem saturated_nonuniform_tc0 (M : Model k d H) :
    NonuniformTC0 (fun n (x : Word (n*k)) (_ : Fin 1) => decision M n x) := by
  have states := stack_data M.layers (fun _ x => initial M x) (initial_data M)
  have output := read_local states d (fun n (i : Fin n) j => (i,j)) (fun _ _ v => M.accept v)
  obtain ⟨P,hP,D,cs⟩ := output
  apply as_family _ _ (.constant 1) (fun _ => Nat.le_refl _)
  refine ⟨_,.plus hP (.constant 1),D+1,fun n _ => ?_⟩
  by_cases hn : 0 < n
  · obtain ⟨C,h,s,dep⟩ := cs n (⟨0,hn⟩,id)
    exact ⟨C,fun x => by simpa [decision,hn] using h x,Nat.le_succ_of_le s,by omega⟩
  · let C : Net (n*k) 1 := .bank (fun _ => if M.empty then Gate.andGate [] else Gate.orGate [])
    exact ⟨C,fun x => by cases h : M.empty <;> simp [decision,hn,C,Net.eval,h],by change 1 ≤ _; omega,
      by change 1 ≤ _; omega⟩

/-- Lemma 3. The input decoder may be any local decoding of a padded field of
logarithmic width, subject to the encoded size bound. The output uses enough
space for both fields of the reduced exact sum. -/
theorem dyadic_sum_nonuniform_tc0 (w : Nat → Nat) (hw : ∀ n, w n ≤ W*scale n)
    (parse : ∀ n, Word (w n) → Dyadic) (hp : ∀ n u, (parse n u).size ≤ K*scale n) :
    let z := fun n => (4*K+5)*scale n
    NonuniformTC0 (fun n (x : Word (n*w n)) =>
      encode (z n) (reduce (dyadicSum (List.ofFn fun j => parse n (token x j))))) := by
  let z := fun n => (4*K+5)*scale n
  let values := fun n (_ : Unit) (i : Fin n) (x : Word (n*w n)) => parse n (token x i)
  have wires := batch_reindex (batch_inputs (arity := fun n => n*w n))
    (fun n (q : ((Unit × Fin n) × (Dyadic → Bool)) × Fin (w n)) => address q.1.1.2 q.2)
  have parsed := batch_table (fun n (q : (Unit × Fin n) × (Dyadic → Bool)) j (x : Word (n*w n)) => x (address q.1.2 j)) wires hw (fun n (q : (Unit × Fin n) × (Dyadic → Bool)) u => q.2 (parse n u))
  have sum := read_dyadic_sum values parsed (fun n _ j x => hp n (token x j))
  apply as_family _ (batch_reindex sum (fun n (b : Fin ((z n+1)+(z n+1))) =>
    ((),fun s => encode (z n) s b)))
    (.plus (.plus (log_width_poly (4*K+5)) (.constant 1))
      (.plus (log_width_poly (4*K+5)) (.constant 1)))
  intro n
  have h := Nat.mul_le_mul_left (4*K+5) (Nat.add_le_add_right (Nat.log2_le_self n) 2)
  dsimp [z,scale]; omega

theorem sum_output_decodes (xs : Fin n → Dyadic) (h : ∀ j, (xs j).size ≤ K*scale n) :
    let s := reduce (dyadicSum (List.ofFn xs))
    let z := (4*K+5)*scale n
    decode z (encode z s) = s := by
  apply decode_encode
  apply Nat.le_trans (reduced_size _)
  have b := dyadic_sum_size (List.ofFn xs) (z := K*scale n)
    (by intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact h j)
  simp only [List.length_ofFn] at b
  rw [Nat.add_mul,Nat.mul_assoc]; unfold scale at *; omega

#print axioms layer_representation_size
#print axioms saturated_nonuniform_tc0
#print axioms dyadic_sum_nonuniform_tc0
#print axioms sum_output_decodes
end Saturated
