import Research.TrackingNetwork

/-! A single indexed layer with arbitrary Boolean scores and Boolean payloads.
The proof fixes its final query, encodes INDEX in the group product, and
counts the possible vectors of partial normalization and value counts. -/
namespace Research.OneLayerGroupBound
open TetrahedralGroup
open Threshold.Prefix
open FloatAddition (GridFloat iteratedSum)
abbrev Token := Symbol × Nat

structure HeadOn (α : Type) where
  score : α × Nat → α × Nat → Bool
  value : α × Nat → α × Nat → Bool

structure LayerOn (α : Type) where
  bits : Nat
  heads : List (HeadOn α)
  activate : α × Nat → List GridFloat → α

def LayerOn.eval (l : LayerOn α) (xs : List α) (q : α × Nat) : α :=
  l.activate q (l.heads.map fun h =>
    AdviceGrid.normalizedHead l.bits xs.zipIdx (h.score q) (h.value q))

abbrev Head := HeadOn Symbol
abbrev Layer := LayerOn Symbol
abbrev Layer.eval (l : Layer) := LayerOn.eval l

/-- The generic one-layer model uses the same two rounded reductions as
the network in the upper bound. Token coordinates are (symbol, index). -/
def Head.asNetworkHead (h : Head) (b : Nat) : PositionlessAttention.Head Token :=
  ⟨fun q t => AdviceGrid.scoreFloat b (h.score q t),
   fun q t z => roundedBit b (AdviceGrid.whole b z) (h.score q t && h.value q t)⟩

theorem network_head_agrees (h : Head) (b : Nat) (xs : List Token) (q : Token) :
    (h.asNetworkHead b).eval (b+2) (PositionAttention.limit b) xs q =
      AdviceGrid.normalizedHead b xs (h.score q) (h.value q) := rfl

/-- The particular prefix selectors used in both upper-bound layers are
instances of the general score and payload interface (up to pair order). -/
theorem prefix_head_instance (inc : Bool) (p : Symbol → Bool) (b : Nat)
    (xs : List Token) (q : Token) :
    let h : Head := ⟨fun query key => decide (key.2 < TrackingNetwork.cutoff inc query.2),
      fun _ key => p key.1⟩
    AdviceGrid.normalizedHead b xs (h.score q) (h.value q) =
      (TrackingNetwork.binary b inc p).eval (b+2) (PositionAttention.limit b)
        (xs.map Prod.swap) q.swap := by
  simp [TrackingNetwork.binary,PositionlessAttention.Head.eval,AdviceGrid.normalizedHead,
    AdviceGrid.normalizer,List.map_map,Function.comp_def,PositionAttention.limit]

def FinalAt (l : Layer) (n : Nat) : Prop :=
  ∀ (xs : List Symbol) (last : Symbol), xs.length+1=n →
    l.eval (xs++[last]) (last,xs.length)=product (xs++[last])

def PrefixAt (l : Layer) (n : Nat) : Prop :=
  ∀ (xs : List Symbol), xs.length=n → ∀ i : Fin xs.length,
    l.eval xs (xs[i],i.val)=product (xs.take (i.val+1))

private theorem prefix_final (h : PrefixAt l n) : FinalAt l n := by
  intro xs last len
  have lt : xs.length < (xs++[last]).length := by simp
  have eq := h (xs++[last]) (by simpa using len) ⟨xs.length,lt⟩
  simpa [List.take_of_length_le (l:=xs++[last]) (i:=xs.length+1) (by simp)] using eq

private theorem sum_bit (xs : List α) (p : α → Bool) (f : Bool → GridFloat)
    (zero : FloatAddition.encode (f false)=0) :
    ((xs.map (fun x => f (p x))).map FloatAddition.encode).sum =
      (xs.countP p : Int) * FloatAddition.encode (f true) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_map] at ih
    cases hp : p x <;> simp [hp,ih,zero,Int.add_mul,Int.add_comm]

/-- Equality of the two counts gives equality of the *stored float*, even
if a reduction saturates or the denominator is zero. -/
theorem head_counts_determine (xs ys : List α) (s v : α → Bool)
    (total : xs.countP s=ys.countP s)
    (active : xs.countP (fun t => s t && v t)=ys.countP (fun t => s t && v t)) :
    AdviceGrid.normalizedHead b xs s v = AdviceGrid.normalizedHead b ys s v := by
  have z : AdviceGrid.normalizer b xs s = AdviceGrid.normalizer b ys s := by
    simp only [AdviceGrid.normalizer,iteratedSum]
    rw [sum_bit xs s _ (by simp [AdviceGrid.scoreFloat,FloatAddition.encode]),
        sum_bit ys s _ (by simp [AdviceGrid.scoreFloat,FloatAddition.encode]),total]
  unfold AdviceGrid.normalizedHead
  rw [z]
  simp only [iteratedSum]
  rw [sum_bit xs (fun t => s t && v t) _ (by simp [roundedBit,FloatAddition.encode]),
      sum_bit ys (fun t => s t && v t) _ (by simp [roundedBit,FloatAddition.encode]),active]

private def toggle (bit : Bool) := if bit then translate else unit
private def marker (bit : Bool) := if bit then cycle else unit

/-- Two data tokens surround one probe token. Only the probed block has
a nonidentity middle token. A final, ordinary identity fixes the query. -/
private def blocks (x t : Nat) : Nat → List Symbol
  | 0 => []
  | k+1 => blocks x t k ++ [toggle (x.testBit k),marker (decide (k=t)),toggle (x.testBit k)]

private theorem size_blocks (x t k : Nat) : (blocks x t k).length=3*k := by
  induction k <;> simp_all [blocks,Nat.mul_succ]

def reply (bit : Bool) := mul (mul (mul unit (toggle bit)) cycle) (toggle bit)

private theorem inactive (a : Symbol) (v : Bool) :
    mul (mul (mul a (toggle v)) unit) (toggle v)=a := by
  cases a with | mk p r z =>
    cases p
    decide +revert

private theorem right_unit (a : Symbol) : mul a unit=a := by
  cases a with | mk p r z =>
    cases p
    decide +revert

private theorem prod_blocks (k x t : Nat) :
    product (blocks x t k)=if t<k then reply (x.testBit t) else unit := by
  induction k with
  | zero => simp [blocks,product]
  | succ k ih =>
    simp only [blocks,product,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change mul (mul (mul (product (blocks x t k)) _) _) _=_
    rw [ih]
    by_cases eq : k=t
    · subst t; simp [marker,reply]
    · simp only [eq,decide_false,marker]
      by_cases lt : t<k <;> simp [lt,inactive,show (t<k+1) ↔ t<k by omega]

private def alice (x : Nat) : Nat → List Token
  | 0 => []
  | k+1 => alice x k ++ [(toggle (x.testBit k),3*k),(toggle (x.testBit k),3*k+2)]

private def bob (t : Nat) : Nat → List Token
  | 0 => []
  | k+1 => bob t k ++ [(marker (decide (k=t)),3*k+1)]

private theorem size_alice (x k : Nat) : (alice x k).length=2*k := by
  induction k <;> simp_all [alice,Nat.mul_succ]

private theorem partition_counts (p : Token → Bool) (x t k : Nat) :
    (blocks x t k).zipIdx.countP p=(alice x k).countP p+(bob t k).countP p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blocks,alice,bob,List.zipIdx_append,List.countP_append,size_blocks,
      Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.countP_cons,List.countP_nil,ih]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

/-- Pack bounded counts as digits, retaining the identity of every head. -/
private def pack (base : Nat) (xs : List Token) : List (Token → Bool) → Nat
  | [] => 0
  | p::ps => base * pack base xs ps + xs.countP p

private theorem pack_lt (xs : List Token) (ps : List (Token → Bool)) (h : xs.length<B) :
    pack B xs ps < B^ps.length := by
  induction ps with
  | nil => simp [pack]
  | cons p ps ih =>
    have hd := Nat.lt_of_le_of_lt (List.countP_le_length (p:=p) (l:=xs)) h
    calc
      _ < B * (pack B xs ps + 1) := by rw [Nat.mul_succ]; simp [pack,hd]
      _ ≤ B * B^ps.length := Nat.mul_le_mul_left _ ih
      _ = _ := by simp [Nat.pow_succ,Nat.mul_comm]

private theorem unpack {xs ys : List Token} (hx : xs.length<B) (hy : ys.length<B)
    (ps : List (Token → Bool)) (eq : pack B xs ps=pack B ys ps) :
    ∀ p ∈ ps, xs.countP p=ys.countP p := by
  induction ps with
  | nil => simp
  | cons f fs ih =>
    have bx := Nat.lt_of_le_of_lt (List.countP_le_length (p:=f) (l:=xs)) hx
    have by' := Nat.lt_of_le_of_lt (List.countP_le_length (p:=f) (l:=ys)) hy
    have digit := congrArg (· % B) eq
    simp [pack,Nat.add_mod,Nat.mod_eq_of_lt bx,Nat.mod_eq_of_lt by'] at digit
    have tail : pack B xs fs=pack B ys fs := by
      have pos : 0<B := by omega
      simp only [pack,digit] at eq
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eq)
    intro p mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact digit
    · exact ih tail p m

private def tests (q : Token) (hs : List Head) : List (Token → Bool) :=
  hs.flatMap fun h => [h.score q,fun t => h.score q t && h.value q t]

private theorem tests_length (q : Token) (hs : List Head) : (tests q hs).length=2*hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simpa [tests,Nat.mul_succ] using ih

private def message (l : Layer) (k x : Nat) :=
  pack (2*k+1) (alice x k) (tests (unit,3*k) l.heads)

private theorem same_answer (eq : message l k x=message l k y) (t : Nat) :
    let run (w : Nat) := l.eval (blocks w t k++[unit]) (unit,3*k)
    run x = run y := by
  have data := unpack (xs:=alice x k) (ys:=alice y k) (B:=2*k+1)
    (by simp [size_alice]) (by simp [size_alice]) _ eq
  let q : Token := (unit,3*k)
  have same (p) (hp : p ∈ tests q l.heads) :
      ((blocks x t k++[unit]).zipIdx).countP p=((blocks y t k++[unit]).zipIdx).countP p := by
    simp only [List.zipIdx_append,List.countP_append,partition_counts,size_blocks,data p hp]
  apply congrArg (l.activate q)
  apply List.map_congr_left
  intro h mem
  apply head_counts_determine <;> apply same <;>
    apply List.mem_flatMap.mpr <;> exact ⟨h,mem,by simp [q]⟩

/-- Only the selected bit must be recoverable from the last output. -/
private def ReadsProbe (l : Layer) (k : Nat) : Prop :=
  ∃ read : Symbol → Bool, ∀ w t, t<k →
    read (l.eval (blocks w t k++[unit]) (unit,3*k)) = w.testBit t

private theorem message_injective (correct : ReadsProbe l k) {x y : Nat}
    (hx : x<2^k) (hy : y<2^k) (eq : message l k x=message l k y) : x=y := by
  obtain ⟨read,hr⟩ := correct
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t<k
  · rw [←hr x t ht,←hr y t ht]
    exact congrArg read (same_answer eq t)
  · have le := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt ht)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

/-- An injection from a list of distinct inputs consumes one output slot
per input. Delete the occupied slot at each step. -/
private theorem slots (xs ys : List Nat) (f : Nat → Nat) (nd : xs.Nodup)
    (mem : ∀ x ∈ xs, f x ∈ ys)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x=f y → x=y) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ha := mem a (by simp)
    have le := ih (ys.erase (f a)) tail (by
      intro x hx
      have ne : f x ≠ f a := by
        intro e
        have xa := inj x (by simp [hx]) a (by simp) e
        exact fresh (xa ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (mem x (by simp [hx]))) (by
      intro x hx y hy; exact inj x (by simp [hx]) y (by simp [hy]))
    have len := List.length_erase_of_mem ha
    have pos : ys.length>0 := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem probe_bound (l : Layer) (k : Nat) (correct : ReadsProbe l k) :
    2^k ≤ (2*k+1)^(2*l.heads.length) := by
  let f := message l k
  have bound (x : Nat) : f x < (2*k+1)^(2*l.heads.length) := by
    rw [←tests_length (unit,3*k) l.heads]
    exact pack_lt _ _ (by simp [size_alice])
  simpa using slots (List.range (2^k)) (List.range ((2*k+1)^(2*l.heads.length))) f
    List.nodup_range (fun x _ => List.mem_range.mpr (bound x))
    (fun _ hx _ hy eq => message_injective correct (List.mem_range.mp hx) (List.mem_range.mp hy) eq)

/-- Any observation of the product distinguishing the two probe replies
requires the full head budget. This permits length-preserving alphabet reductions. -/
theorem observed_head_bound (l : Layer) (k : Nat) (read : Symbol → Bool)
    (separates : ∀ b, read (reply b)=b)
    (correct : ∀ xs last, xs.length+1=3*k+1 →
      read (l.eval (xs++[last]) (last,xs.length))=read (product (xs++[last]))) :
    2^k ≤ (2*k+1)^(2*l.heads.length) := by
  apply probe_bound
  refine ⟨read,?_⟩
  intro w t ht
  have h := correct (blocks w t k) unit (by rw [size_blocks])
  rw [size_blocks] at h
  rw [h,product,List.foldl_append]
  change read (mul (product (blocks w t k)) unit)=_
  rw [right_unit,prod_blocks,ite_eq_left ht,separates]

theorem head_lower_bound (l : Layer) (k : Nat) (correct : FinalAt l (3*k+1)) :
    2^k ≤ (2*k+1)^(2*l.heads.length) := by
  let read := fun s => s == reply true
  apply observed_head_bound l k read (by intro b; cases b <;> decide)
  intro xs last len
  rw [correct xs last len]

theorem exponential_witness (H : Nat) :
    ∃ k : Nat, (2*k+1)^(2*H) < 2^k := by
  let a := 2*H+4
  let k := 2^(a+a)
  have linear (t : Nat) : 2*(t+4)+2 < 2^(t+4) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t+1+4=t+4+1 by omega,Nat.pow_succ]
      omega
  have h₁ : a+a+2 < 2^a := by have := linear (2*H); dsimp [a]; omega
  have h₂ : 2*H < 2^a := by dsimp [a] at *; omega
  have exp : (a+a+2)*(2*H)<k := by
    dsimp [k]
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le h₁ (Nat.le_of_lt h₂) (Nat.two_pow_pos _)
  have base : 2*k+1 ≤ 2^(a+a+2) := by
    have pos : 0<k := Nat.two_pow_pos _
    rw [Nat.pow_add 2 (a+a) 2]
    change 2*k+1 ≤ k*4
    omega
  exact ⟨k, Nat.lt_of_le_of_lt (Nat.pow_le_pow_left base _) (by
    rw [←Nat.pow_mul]
    exact Nat.pow_lt_pow_of_lt (by decide) exp)⟩

/-- One hard length for each head budget. The layer, every local map, and
the precision can be chosen separately at that length. -/
theorem one_layer_final_impossible (H : Nat) :
    ∃ n, ∀ l : Layer, l.heads.length ≤ H → ¬ FinalAt l n := by
  obtain ⟨k,hk⟩ := exponential_witness H
  refine ⟨3*k+1,?_⟩
  intro l hs correct
  have le := head_lower_bound l k correct
  have cap := Nat.pow_le_pow_right (by omega : 0<2*k+1) (Nat.mul_le_mul_left 2 hs)
  exact Nat.not_lt_of_ge (Nat.le_trans le cap) hk

theorem one_layer_prefix_impossible (H : Nat) :
    ∃ n, ∀ l : Layer, l.heads.length ≤ H → ¬ PrefixAt l n := by
  obtain ⟨n,fail⟩ := one_layer_final_impossible H
  exact ⟨n,fun l hs correct => fail l hs (prefix_final correct)⟩

#print axioms head_lower_bound
#print axioms one_layer_final_impossible
#print axioms one_layer_prefix_impossible
end Research.OneLayerGroupBound
