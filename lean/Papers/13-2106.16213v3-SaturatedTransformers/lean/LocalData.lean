import Papers.«13-2106.16213v3-SaturatedTransformers».lean.CircuitFamilies

namespace Saturated
variable {arity : Nat → Nat}
variable {α β : Type}
open Threshold SharedDNF
open SharedDNF.Embedding (address token block offset)

/-- One circuit for any Boolean observation of a small datum. The polynomial
and depth are chosen before the observation, the length, or the position. -/
def Readable {I : Nat → Type} (f : ∀ n, I n → Word (arity n) → α) :=
  Batch (fun n (p : I n × (α → Bool)) x => p.2 (f n p.1 x))

theorem read_map {I J : Nat → Type} {f : ∀ n, I n → Word (arity n) → α}
    (hf : Readable f) (ix : ∀ n, J n → I n) (op : ∀ n, J n → α → β) :
    Readable (fun n i x => op n i (f n (ix n i) x)) :=
  batch_reindex hf (fun n (q : J n × (β → Bool)) => (ix n q.1,q.2 ∘ op n q.1))

theorem batch_select {I : Nat → Type} {f g : ∀ n, I n → Word (arity n) → Bool}
    (hf : Batch f) (hg : Batch g) (sel : ∀ n, I n → Bool) :
    Batch (fun n i => if sel n i then f n i else g n i) := by
  obtain ⟨P,hP,D,cs⟩ := hf
  obtain ⟨Q,hQ,E,ds⟩ := hg
  refine ⟨_,.plus hP hQ,D+E,fun n i => ?_⟩
  dsimp only
  split
  · obtain ⟨C,h,s,d⟩ := cs n i
    exact ⟨C,h,Nat.le_trans s (Nat.le_add_right ..),by omega⟩
  · obtain ⟨C,h,s,d⟩ := ds n i
    exact ⟨C,h,Nat.le_trans s (Nat.le_add_left ..),by omega⟩

theorem batch_binary {I : Nat → Type} {f g : ∀ n, I n → Word (arity n) → Bool}
    (hf : Batch f) (hg : Batch g) (op : ∀ n, I n → Bool → Bool → Bool) :
    Batch (fun n i x => op n i (f n i x) (g n i x)) := by
  let ix := fun (n : Nat) (p : I n × Fin 2) => p.1
  have h := batch_select (batch_reindex hf ix) (batch_reindex hg ix) (fun _ p => p.2 == 0)
  have ht := batch_table (w := fun _ => 2)
    (fun n i j => if j == 0 then f n i else g n i) h
    (K := 1) (fun n => by dsimp [scale]; omega) (fun n i w => op n i (w 0) (w 1))
  simpa [ix] using ht

/-- Encode two explicit signed-magnitude fields, using the actual power-of-two
denominator. Their layout is a padded fixed-width transport for the local lookup. -/
def encode (z : Nat) (x : Dyadic) : Word ((z+1)+(z+1)) :=
  Fin.addCases (FloatAccumulator.packField z x.numerator)
    (FloatAccumulator.packField z x.denominator)

def decode (z : Nat) (w : Word ((z+1)+(z+1))) : Dyadic :=
  ⟨FloatAccumulator.field (fun i => w (Fin.castAdd (z+1) i)),
   (FloatAccumulator.field (fun i => w (Fin.natAdd (z+1) i))).natAbs.log2⟩

theorem decode_encode (x : Dyadic) (h : x.size ≤ z) : decode z (encode z x) = x := by
  have cap (a : Nat) (b : bits a ≤ z) : a ≤ FloatAccumulator.limit z := by
    unfold bits at b; unfold FloatAccumulator.limit
    have := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := a)) (Nat.pow_le_pow_right (by decide : 0<2) b)
    omega
  unfold Dyadic.size pairSize at h
  have num := cap x.numerator.natAbs (by omega)
  have den := cap x.denominator (by omega)
  simp only [decode,encode,Fin.addCases_left,Fin.addCases_right,FloatAccumulator.field_pack _ num,
    FloatAccumulator.field_pack _ (show (x.denominator : Int).natAbs ≤ _ from den),
    Int.natAbs_natCast]
  simp only [Dyadic.denominator,Nat.log2_two_pow]

theorem gather {I : Nat → Type} (m : Nat) (f : ∀ n, I n → Fin m → Word (arity n) → Dyadic)
    (hf : Readable (fun n (p : I n × Fin m) => f n p.1 p.2))
    (bound : ∀ n i j x, (f n i j x).size ≤ K*scale n) :
    Readable (fun n i x j => f n i j x) := by
  let z := fun n => K*scale n
  let width := fun n => (z n+1)+(z n+1)
  let make := fun (n : Nat) (p : I n × ((Fin m → Dyadic) → Bool)) (b : Fin (m*width n)) x =>
    encode (z n) (f n p.1 (block b) x) (offset b)
  have wires : Batch (fun n (q : (I n × ((Fin m → Dyadic) → Bool)) × Fin (m*width n)) =>
      make n q.1 q.2) := batch_reindex hf (fun n (q : (I n × ((Fin m → Dyadic) → Bool)) × Fin (m*width n)) =>
        ((q.1.1,block q.2),fun v => encode (z n) v (offset q.2)))
  have hw n : m*width n ≤ (m*(2*K+2))*scale n := by
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    dsimp [width,z]; rw [Nat.add_mul,Nat.mul_assoc]
    have : 1 ≤ scale n := by dsimp [scale]; omega
    omega
  have ht := batch_table make wires hw (fun n p w => p.2 fun j => decode (z n) (token w j))
  have recover (n) (q : I n × ((Fin m → Dyadic) → Bool)) (x : Word (arity n)) (j : Fin m) :
      decode (z n) (token (fun b => make n q b x) j) = f n q.1 j x := by
    unfold token make
    simp only [Embedding.block_address,Embedding.offset_address]
    exact decode_encode _ (bound ..)
  apply Eq.mp (congrArg Batch _) ht
  funext n q x
  exact congrArg q.2 (funext (recover n q x))

theorem read_bool_input : Readable (fun n (i : Fin (arity n)) (x : Word (arity n)) => x i) := by
  have h := batch_table (w := fun _ => 1)
    (fun n (p : Fin (arity n) × (Bool → Bool)) _ (x : Word (arity n)) => x p.1)
    (batch_reindex batch_inputs (fun _ (p : (_ × (Bool → Bool)) × Fin 1) => p.1.1))
    (K := 1) (fun n => by dsimp [scale]; omega) (fun _ p w => p.2 (w 0))
  exact h

#print axioms decode_encode
#print axioms gather
end Saturated
