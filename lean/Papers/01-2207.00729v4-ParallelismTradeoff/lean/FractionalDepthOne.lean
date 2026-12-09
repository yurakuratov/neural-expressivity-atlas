import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalBlocks

/-! Two-layer obstruction for exact saturated attention with a fixed number
of binary threshold fields in the first pooling layer. Readout is from the
last token or the designated gate token. -/
namespace Threshold.FractionalAttention.Profile
open Prefix Blocks

/-- Apply a position-aware map to a contiguous piece of a tape. -/
def scan (f : Token → Nat → α) : Nat → List Token → List α
  | _, [] => []
  | i, t::ts => f t i::scan f (i+1) ts

theorem scan_append (f : Token → Nat → α) (start : Nat) (a b : List Token) :
    scan f start (a++b)=scan f start a++scan f (start+a.length) b := by
  induction a generalizing start with
  | nil => simp [scan]
  | cons t ts ih => simp only [List.cons_append,scan,ih,List.length_cons]; rw [show start+1+ts.length=start+(ts.length+1) by omega]

theorem scan_constant (f : Token → Nat → α) (start : Nat) (ts : List Token) (val : Token → α)
    (h : ∀ s i, start≤i → i<start+ts.length → val s=f s i) : scan f start ts=ts.map val := by
  induction ts generalizing start with
  | nil => rfl
  | cons t tail ih =>
    simp only [List.length_cons] at h
    rw [scan,List.map_cons,←h t start (by omega) (by omega),ih _ (fun s i hi lt => h s i (by omega) (by omega))]

private theorem block_perm : base.Perm Blocks.flip := by
  apply List.perm_iff_count.mpr
  intro s; cases s with
  | dir d => cases d <;> decide
  | _ => decide

/-- An arbitrary second layer at a fixed query can only see the multiset
of its keys and values. The query state itself is also available. -/
structure Readout (α : Type) where
  classify : α → List α → Bool
  invariant : ∀ q xs ys, xs.Perm ys → classify q xs=classify q ys

def Readout.last (r : Readout α) (xs : List α) := xs.getLast?.map (fun q => r.classify q xs)

noncomputable def ThresholdLayer.runTwo (l : ThresholdLayer h k v f)
    (r : Readout (Fin f → Bool)) (w : List Token) := r.last (scan (l.state w) 1 w)

private theorem tape_context (g : Token → Nat → α) (pre post : List Token)
    (calm : ∀ s i, 1+pre.length≤i → i≤1+pre.length+7 → g s (1+pre.length)=g s i) :
    let xs := scan g 1 (pre++base++post)
    let ys := scan g 1 (pre++Blocks.flip++post)
    xs.Perm ys ∧ xs.getLast?=ys.getLast? := by
  dsimp only
  let start := 1+pre.length
  let label := fun s => g s start
  have b : scan g start base=base.map label :=
    scan_constant _ _ _ _ (fun s i lo hi => calm s i lo (by change i<1+pre.length+8 at hi; omega))
  have a : scan g start Blocks.flip=Blocks.flip.map label :=
    scan_constant _ _ _ _ (fun s i lo hi => calm s i lo (by change i<1+pre.length+8 at hi; omega))
  let front := scan g 1 pre
  let tail := scan g (1+(pre.length+8)) post
  have tape (block : List Token) (width : block.length=8) :
      scan g 1 (pre++block++post)=front++scan g start block++tail := by
    simp only [scan_append,List.length_append,width]; rfl
  rw [tape base rfl,tape Blocks.flip rfl,b,a]
  have perm := ((block_perm.map label).append_left front).append_right tail
  have last : (front++base.map label++tail).getLast?=(front++Blocks.flip.map label++tail).getLast? := by
    simp only [List.getLast?_append,List.getLast?_map]; rfl
  exact ⟨perm,last⟩

def rawBase (n : Nat) (pos : 0<n) := cvp (circuit n pos) (bits (repeats n) (8*n))
def rawVariant (n j : Nat) (pos : 0<n) := cvp (circuit n pos) (bits (variant n j) (8*n))

/-- For every fixed finite layer, choose one OR circuit and two assignments.
Every head and pooling threshold is constant per symbol inside some eight-bit
window. Rearranging its bits permutes the first-layer states and leaves the
last state unchanged, although the designated OR port changes. -/
theorem indistinguishable (l : ThresholdLayer h k v f) :
    let n := ThresholdLayer.windowCount h f
    ∃ (pos : 0<n) (j : Nat), j<n ∧
      let u := rawBase n pos
      let w := rawVariant n j pos
      let xs := scan (l.state u) 1 u
      let ys := scan (l.state w) 1 w
      xs.Perm ys ∧ xs.getLast?=ys.getLast? ∧ l.state u=l.state w := by
  intro n
  have pos : 0<n := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  let c := circuit n pos
  let prefixTokens := encode c
  let w := prefixTokens++repeats n
  let lo := fun i => 1+prefixTokens.length+8*i
  let hi := fun i => lo i+7
  have span (i : Nat) (_ : i<n) : lo i≤hi i := Nat.le_add_right ..
  have sep (i j : Nat) (ij : i<j) (_ : j<n) : hi i≤lo j := by dsimp [hi,lo]; omega
  obtain ⟨j,lt,quiet⟩ := l.constant_window w lo hi span sep
  change j<n at lt
  let pre := prefixTokens++repeats j
  let post := repeats (n-j-1)
  let w' := prefixTokens++variant n j
  have baseEq : w=pre++base++post := by
    change prefixTokens++repeats n=_
    rw [split_repeats lt]; simp [pre,post,List.append_assoc]
  have flipEq : w'=pre++Blocks.flip++post := by simp [w',variant,pre,post,List.append_assoc]
  have same : Same w w' := by rw [baseEq,flipEq]; exact same_in_context _ _
  have states : l.state w'=l.state w := funext fun s => funext fun i => (l.state_same same s i).symm
  have index : 1+pre.length=lo j := by simp [pre,lo,repeats_length,Nat.add_assoc]
  refine ⟨pos,j,lt,?_⟩
  dsimp only
  rw [rawBase,rawVariant,serialized_base,serialized_variant lt]
  change (scan (l.state w) 1 w).Perm (scan (l.state w') 1 w') ∧
    (scan (l.state w) 1 w).getLast?=(scan (l.state w') 1 w').getLast? ∧ l.state w=l.state w'
  rw [states]
  have perm := tape_context (l.state w) pre post (by rw [index]; exact quiet)
  rw [←baseEq,←flipEq] at perm
  exact ⟨perm.1,perm.2,rfl⟩

theorem no_two_threshold_layers (l : ThresholdLayer h k v f) (r : Readout (Fin f → Bool)) :
    ¬ SolvesCVP 1 (l.runTwo r) := by
  intro all
  let n := ThresholdLayer.windowCount h f
  obtain ⟨pos,j,lt,perm,last,_⟩ := indistinguishable l
  let c := circuit n pos
  let w := rawBase n pos
  let w' := rawVariant n j pos
  have collision : l.runTwo r w=l.runTwo r w' := by
    unfold ThresholdLayer.runTwo Readout.last
    change (scan (l.state w) 1 w).getLast? = (scan (l.state w') 1 w').getLast? at last
    apply Eq.trans (congrArg (fun z => z.map (fun q => r.classify q (scan (l.state w) 1 w))) last)
    exact congrArg (fun fn => (scan (l.state w') 1 w').getLast?.map fn) (funext (fun q => r.invariant q _ _ perm))
  obtain ⟨depth,bad,good⟩ := answers pos lt
  have left : l.runTwo r w=some false := (all c _ (Nat.le_of_eq depth)).trans (congrArg some bad)
  have right : l.runTwo r w'=some true := (all c _ (Nat.le_of_eq depth)).trans (congrArg some good)
  exact Bool.false_ne_true (Option.some.inj (left.symm.trans (collision.trans right)))

/-- The same obstruction holds for a query specified by the circuit itself,
including its output gate. It may use the whole instruction to choose the
query symbol and its one-based position, before the assignment is supplied. -/
theorem no_instruction_site (l : ThresholdLayer h k v f) (r : Readout (Fin f → Bool))
    (site : ∀ {n g}, Circuit n (g+1) → Token × Nat) :
    ¬ (∀ {n g} (c : Circuit n (g+1)) (x : SharedDNF.Word n), levels c (Fin.last g)≤1 →
      let w := cvp c x
      r.classify (l.state w (site c).1 (site c).2) (scan (l.state w) 1 w)=eval c x (Fin.last g)) := by
  intro all
  obtain ⟨pos,j,lt,perm,_,eq⟩ := indistinguishable l
  let c := circuit _ pos
  let u := rawBase _ pos
  let w := rawVariant _ j pos
  let q := site c
  have qeq : l.state u q.1 q.2=l.state w q.1 q.2 := congrFun (congrFun eq q.1) q.2
  obtain ⟨depth,bad,good⟩ := answers pos lt
  have left : r.classify (l.state u q.1 q.2) (scan (l.state u) 1 u)=false :=
    (all c _ (Nat.le_of_eq depth)).trans bad
  have right : r.classify (l.state w q.1 q.2) (scan (l.state w) 1 w)=true :=
    (all c _ (Nat.le_of_eq depth)).trans good
  have equal := r.invariant (l.state u q.1 q.2) _ _ perm
  exact Bool.false_ne_true (left.symm.trans (equal.trans
    ((congrArg (fun q => r.classify q (scan (l.state w) 1 w)) qeq).trans right)))

/-- Exact saturated heads for the second layer. The score and value maps
are arbitrary. Each scalar is returned as the sum of its selected numerators
and their count, so pooling can recover the normalized value. -/
structure Saturated (α : Type) (h v : Nat) where
  score : Fin h → α → α → Int
  value : Fin h → Fin v → α → Int
  pool : α → Coordinates h v → Bool

private def selected (s : α → Int) (xs : List α) :=
  xs.filter fun x => xs.all (fun y => decide (s y≤s x))

private theorem selected_perm (s : α → Int) (perm : xs.Perm ys) :
    (selected s xs).Perm (selected s ys) := by
  have flags (x : α) : xs.all (fun y => decide (s y≤s x))=ys.all (fun y => decide (s y≤s x)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,decide_eq_true_eq]
    exact ⟨fun h a m => h _ (perm.mem_iff.mpr m),fun h a m => h _ (perm.mem_iff.mp m)⟩
  unfold selected
  simp only [flags]
  exact perm.filter _

private theorem sum_perm {xs ys : List Int} (perm : xs.Perm ys) : xs.sum=ys.sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

def Saturated.reader (s : Saturated α h v) : Readout α where
  classify q xs := s.pool q fun a c =>
    let keys := selected (s.score a q) xs
    ((keys.map (s.value a c)).sum,keys.length)
  invariant q xs ys perm := by
    apply congrArg (s.pool q)
    funext a c
    have keep := selected_perm (s.score a q) perm
    exact Prod.ext (sum_perm (keep.map _)) keep.length_eq

theorem no_saturated_evaluator (first : ThresholdLayer h k v f) (second : Saturated (Fin f → Bool) h' v') :
    ¬ SolvesCVP 1 (first.runTwo second.reader) := no_two_threshold_layers first second.reader

/-- Even the first and second layers' coefficients may vary with the common
word length. In particular, clearing the denominator N in the fractional
coordinate i/N may produce different integer coefficients at each length. -/
theorem no_length_family
    (layers : Nat → ThresholdLayer h k v f) (readers : Nat → Readout (Fin f → Bool)) :
    ¬ SolvesCVP 1 (fun w => (layers w.length).runTwo (readers w.length) w) := by
  intro all
  let n := ThresholdLayer.windowCount h f
  have pos : 0<n := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  let c := circuit n pos
  let u := rawBase n pos
  let l := layers u.length
  let r := readers u.length
  obtain ⟨_,j,lt,perm,last,_⟩ := indistinguishable l
  change j<n at lt
  let w := rawVariant n j pos
  have len : w.length=u.length := by
    simp only [w,u,rawVariant,rawBase,serialized_base,serialized_variant lt,List.length_append,
      variant_length lt,repeats_length]
  have equal : l.runTwo r u=l.runTwo r w := by
    unfold ThresholdLayer.runTwo Readout.last
    change (scan (l.state u) 1 u).getLast?=(scan (l.state w) 1 w).getLast? at last
    apply Eq.trans (congrArg (fun z => z.map (fun q => r.classify q (scan (l.state u) 1 u))) last)
    exact congrArg (fun fn => (scan (l.state w) 1 w).getLast?.map fn) (funext fun q => r.invariant q _ _ perm)
  obtain ⟨depth,bad,good⟩ := answers pos lt
  have left : l.runTwo r u=some false := (all c _ (Nat.le_of_eq depth)).trans (congrArg some bad)
  have right : (layers w.length).runTwo (readers w.length) w=some true :=
    (all c _ (Nat.le_of_eq depth)).trans (congrArg some good)
  rw [len] at right
  exact Bool.false_ne_true (Option.some.inj (left.symm.trans (equal.trans right)))

#print axioms indistinguishable
#print axioms no_two_threshold_layers
#print axioms no_instruction_site
#print axioms no_saturated_evaluator
#print axioms no_length_family
end Threshold.FractionalAttention.Profile
