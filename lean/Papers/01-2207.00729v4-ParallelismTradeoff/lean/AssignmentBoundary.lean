import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.BoundaryAttention

/-! Read the assignment suffix at a source-relative offset using only raw
tokens and positions. Two parities separate control keys from data keys.
The activation chooses one of three parallel comparisons per parity. -/
namespace Threshold.Prefix.BoundaryAttention
open Routing (raw)
open PositionAttention (precision limit)
open AdviceGrid (bits)

def InputLayout (w : List Token) (n : Nat) :=
  2*n≤w.length ∧ ∀ j<w.length, raw w j=.input ↔ j<n

theorem cvp_layout (c : Circuit n g) (x : SharedDNF.Word n) : InputLayout (cvp c x) n := by
  let tail := gates c++assignment x
  have join : cvp c x=List.replicate n .input++tail := by simp [cvp,encode,tail,List.append_assoc]
  have ac : (assignment x).count .input=0 := by
    apply List.count_eq_zero.mpr
    intro h; obtain ⟨i,hi⟩ := List.mem_ofFn.mp h; cases e : x i <;> simp [e] at hi
  have total := (Routing.code_props c).2.1
  have missing : Token.input ∉ tail := by
    apply List.count_eq_zero.mp
    simp [encode] at total
    simp [tail,ac,total]
  have len : (cvp c x).length=n+(gates c).length+n := by simp [cvp,encode,assignment,Nat.add_assoc]
  refine ⟨by omega,?_⟩
  intro j hj
  by_cases h : j<n
  · have before : j<(List.replicate n Token.input).length := by simpa using h
    simp [raw,join,List.getElem?_append_left before,h]
  · have after : (List.replicate n Token.input).length≤j := by simp; omega
    have inTail : j-n<tail.length := by simp [tail,assignment]; omega
    simp only [raw,join,List.getElem?_append_right after,List.length_replicate,
      List.getElem?_eq_getElem inTail,Option.getD_some,iff_false_intro h]
    exact ⟨fun eq => missing (eq ▸ List.getElem_mem inTail),False.elim⟩

def parityCount (N c : Nat) := (N+1-c)/2
def controlMass (N n c : Nat) := 4+2*(parityCount N c-parityCount n c)

/-- For a query requesting the threshold at offset u, control scores
depend only on the parity, token and first position of that parity.
The data value packs a single bit in its residue class modulo W. -/
def makeKey (W u bias c j : Nat) (t : Token) : Key :=
  if j%2=c then .control ((if j=c then 4 else 0)+(if t=.input then 0 else 2))
  else .data (j+bias-u) (if t=.one then 2^(j%W) else 0)

def keys (w : List Token) (u bias c : Nat) :=
  (List.range w.length).map fun j => makeKey (bits w.length) u bias c j (raw w j)

theorem nat_sum_append (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

private theorem mass_eq (w : List Token) (n W u bias c : Nat) (layout : InputLayout w n)
    (parity : c<2) (long : 2≤w.length) :
    ((List.range w.length).map (fun j => (makeKey W u bias c j (raw w j)).big)).sum=controlMass w.length n c := by
  let f := fun j => (makeKey W u bias c j (raw w j)).big
  have sums (m : Nat) (bound : m≤w.length) :
      ((List.range m).map f).sum=(if c<m then 4 else 0)+2*(parityCount m c-parityCount (min m n) c) := by
    induction m with
    | zero => simp [parityCount]
    | succ m ih =>
      rw [List.range_succ,List.map_append,nat_sum_append,ih (by omega)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      have spec := layout.2 m (by omega)
      have key : f m=(if m=c then 4 else 0)+(if n≤m ∧ m%2=c then 2 else 0) := by
        dsimp only [f,makeKey]
        by_cases p : m%2=c
        · rw [ite_eq_left p]; simp only [Key.big,p,and_true]
          by_cases lt : m<n
          · rw [ite_eq_left (spec.2 lt),ite_eq_right (by omega : ¬n≤m)]
          · rw [ite_eq_right (fun h => lt (spec.1 h)),ite_eq_left (by omega : n≤m)]
        · have neq : m≠c := by intro e; apply p; rw [e,Nat.mod_eq_of_lt parity]
          simp [p,Key.big,neq]
      rw [key]; unfold parityCount
      split <;> split <;> split <;> split <;> omega
  have nm : n≤w.length := by have := layout.1; omega
  simpa [controlMass,Nat.min_eq_right nm,show c<w.length by omega] using sums w.length (Nat.le_refl _)

theorem mass_close (hn : n≤N) (parity : c<2) :
    (N-n)+3≤controlMass N n c ∧ controlMass N n c≤(N-n)+5 := by
  unfold controlMass parityCount; omega

/-- Index of the correct head is computed locally from N and n after the
parallel heads finish. Its score uses bias 3, 4 or 5. -/
def biasFor (N n c : Nat) := controlMass N n c-(N-n)

theorem bias_range (hn : n≤N) (hc : c<2) : 3≤biasFor N n c ∧ biasFor N n c≤5 := by
  have := mass_close hn hc
  unfold biasFor; omega

private theorem sum_cap (xs : List α) (fn : α → Nat) (cap : Nat) (h : ∀ i∈xs,fn i≤cap) :
    (xs.map fn).sum≤xs.length*cap := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have a := h i (by simp)
    have b := ih (fun j m => h j (by simp [m]))
    simp [List.length_cons,Nat.succ_mul]; omega

theorem size_bounds (N : Nat) :
    N*(N+5)<2^(precision N+1) ∧ N*2^(bits N)<2^(precision N+1) ∧
    N+5<2^(precision N+1) ∧ precision N+1≤limit (precision N)-precision N := by
  let U := 2^(bits N)
  have n : N<U := Nat.lt_log2_self
  have p : 0<U := Nat.two_pow_pos _
  have b : 2^(precision N+1)=8*(U*U) := by
    rw [show precision N+1=bits N+bits N+3 by unfold precision; omega,Nat.pow_add,Nat.pow_add]
    simp only [U,show 2^3=8 by decide,Nat.mul_comm 8]
  have sq := Nat.mul_le_mul (Nat.le_of_lt n) (show N+5≤6*U by omega)
  have sq' := Nat.mul_le_mul_right U (Nat.le_of_lt n)
  have up := Nat.mul_le_mul_left U p
  rw [Nat.mul_left_comm U 6 U] at sq
  have fmt : 2*precision N+2≤2^(precision N+1) := by
    rw [Nat.pow_succ]; have := Nat.lt_two_pow_self (n:=precision N); omega
  rw [b]; unfold limit FloatAddition.signedLimit
  rw [show precision N+2-1=precision N+1 by omega]
  change N*(N+5)<_ ∧ N*U<_ ∧ _ ∧ _
  omega

def dataValue (w : List Token) (j : Nat) :=
  if raw w j=.one then 2^(j%bits w.length) else 0

def suffixSum (w : List Token) (cut c : Nat) :=
  ((List.range w.length).map fun j => if j%2≠c ∧ cut≤j then dataValue w j else 0).sum

/-- An ordinary normalized head on the raw tape. N and n only enter the
correctness statement and the choice among the parallel bias heads. -/
def tailHead (w : List Token) (u bias c : Nat) := head (precision w.length) (keys w u bias c)

theorem tail_value (w : List Token) (layout : InputLayout w n) (long : 2≤w.length) (u c : Nat) (hc : c<2) :
    FloatAddition.encode (tailHead w u (biasFor w.length n c) c)=suffixSum w (w.length-n+u) c := by
  let N := w.length
  let b := precision N
  let bias := biasFor N n c
  let D := controlMass N n c
  let make := fun j => makeKey (bits N) u bias c j (raw w j)
  let xs := (List.range N).map make
  have hn := layout.1
  have near := mass_close (N:=N) (n:=n) (by dsimp [N]; omega) hc
  change N-n+3≤D ∧ D≤N-n+5 at near
  have biasEq : bias+(N-n)=D := Nat.sub_add_cancel (by omega)
  have off := bias_range (N:=N) (n:=n) (by dsimp [N]; omega) hc
  change 3≤bias ∧ bias≤5 at off
  have ⟨smallFit,valueFit,countFit,grid⟩ := size_bounds N
  have dataFit (j : Nat) (hj : j<N) :
      (make j).small≤N+5 ∧ (make j).small<2*D ∧ (make j).value≤2^(bits N) := by
    have mod := Nat.mod_lt j (show 0<bits N by simp [AdviceGrid.bits])
    have weight := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt mod)
    change 2*n≤N at hn
    by_cases p : j%2=c <;> by_cases bit : raw w j=.one <;> simp [make,makeKey,p,bit,Key.small,Key.value] <;> omega
  have choose (j : Nat) : (make j).selected D =
      if j%2≠c ∧ N-n+u≤j then dataValue w j else 0 := by
    dsimp only [make,makeKey]; split <;> simp_all only [Key.selected,ne_eq,not_true_eq_false,false_and,ite_false,
      not_false_eq_true,true_and]
    next hp => by_cases take : D≤j+bias-u <;> simp [take,dataValue,show (N-n+u≤j) ↔ D≤j+bias-u by omega,N]
  have mass : (xs.map Key.big).sum=D := by
    simp only [xs,List.map_map,Function.comp_def]; exact mass_eq w n _ _ _ c layout hc long
  have small : (xs.map Key.small).sum≤N*(N+5) := by
    have cap := sum_cap xs Key.small (N+5) (fun k m => by obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m; exact (dataFit j (List.mem_range.mp hj)).1)
    simpa [xs] using cap
  have cap : ∀ k∈xs,k.small<2*D ∧ k.value≤2^(bits N) := by
    intro k m; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m; exact (dataFit j (List.mem_range.mp hj)).2
  have bitFit : 2^(bits N)<2^(b+1) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 (by dsimp [b,precision]; omega)
  have output : (xs.map (Key.selected D)).sum≤N*2^(bits N) := by
    have h := sum_cap xs (Key.selected D) (2^(bits N)) (fun k hk => by
      have val := (cap k hk).2; cases k <;> simp_all [Key.selected,Key.value] <;> split <;> omega)
    simpa [xs] using h
  have dfit : D<2^(b+1) := Nat.lt_of_le_of_lt (by omega : D≤N+5) countFit
  have correct := head_value b D xs mass (by omega) dfit
    (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt small smallFit) (Nat.pow_le_pow_right (by decide) grid))
    (fun k hk => ⟨(cap k hk).1,Nat.lt_of_le_of_lt (cap k hk).2 bitFit⟩) (Nat.lt_of_le_of_lt output valueFit)
  change FloatAddition.encode (head b xs)=_
  rw [correct]; unfold suffixSum
  simp only [xs,List.map_map,Function.comp_def,choose,N]

#print axioms cvp_layout
#print axioms tail_value
end Threshold.Prefix.BoundaryAttention
