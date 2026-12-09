import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceFloatComparison

/-! A positional embedding followed by a fixed stack of two-head attention
layers. Score, value and activation see only their local arguments.
Position and the input symbol are copied through the residual connection. -/
namespace Threshold.Prefix.AdviceGrid
open SharedDNF (Word)
open FloatAddition (GridFloat)

structure TokenState where
  position : Nat
  symbol : Bool
  signal : Bool
  deriving Repr, DecidableEq

structure BitHead where
  score : TokenState → TokenState → Bool
  value : TokenState → Bool

def BitHead.eval (H : BitHead) (b : Nat) (xs : List TokenState) (query : TokenState) :=
  normalizedHead b xs (H.score query) H.value

structure TwoHeadLayer where
  first : BitHead
  second : BitHead
  activate : TokenState → GridFloat → GridFloat → Bool

def TwoHeadLayer.eval (L : TwoHeadLayer) (b : Nat) (xs : List TokenState) :=
  xs.map fun t => {t with signal := L.activate t (L.first.eval b xs t) (L.second.eval b xs t)}

def windowHead (window : Nat → Nat × Nat) (value : TokenState → Bool) : BitHead where
  score := fun q k =>
    let (lo,len) := window q.position
    decide (lo≤k.position ∧ k.position<lo+len)
  value := value

def nodeWindow (p : Nat) :=
  let z := locate p
  (z.base+(z.side*z.side)*(4*(z.index%z.side)+3),1)
def inputWindow (p : Nat) :=
  let z := locate p
  (z.index%z.side,1)
def rowWindow (second : Bool) (p : Nat) :=
  let z := locate p
  let A := z.side*z.side
  let lo := z.base+A*(4*z.row)
  (if second then lo+2*A else lo,2*A)

def gatherLayer : TwoHeadLayer where
  first := windowHead nodeWindow TokenState.signal
  second := windowHead inputWindow TokenState.symbol
  activate := fun t s x =>
    let l := (locate t.position).lane
    if l=0 then t.symbol && decide (0<s.mantissa)
    else if l=1 then t.symbol && decide (0<x.mantissa)
    else if l=2 then t.symbol else false

def compareLayer : TwoHeadLayer where
  first := windowHead (rowWindow false) TokenState.signal
  second := windowHead (rowWindow true) TokenState.signal
  activate := fun t a b =>
    if t.symbol then floatLE a b
    else floatLE b a

def layers : Nat → List TwoHeadLayer
  | 0 => []
  | d+1 => layers d ++ [gatherLayer,compareLayer]

theorem layer_count (d : Nat) : (layers d).length=2*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [layers,ih,Nat.mul_succ]

private def sequence (N : Nat) (raw v : Nat → Bool) :=
  (List.range N).map fun j => TokenState.mk j (raw j) (v j)

def embed (w : List Bool) := sequence w.length (fun j => w[j]?.getD false) (fun _ => false)

def transform (d : Nat) (w : List Bool) :=
  (layers d).foldl (fun xs L => L.eval (bits w.length) xs) (embed w)

private theorem head_map (b : Nat) (xs : List α) (f : α → β) (s v : β → Bool) :
    normalizedHead b (xs.map f) s v=normalizedHead b xs (s ∘ f) (v ∘ f) := by
  simp [normalizedHead,normalizer,List.map_map,Function.comp_def]

private theorem window_mean (N : Nat) (raw v : Nat → Bool) (W : Nat → Nat × Nat)
    (coord : TokenState → Bool) (t : TokenState) :
    FloatAddition.encode ((windowHead W coord).eval (bits N) (sequence N raw v) t) =
      mean N (W t.position).1 (W t.position).2 (fun j => coord ⟨j,raw j,v j⟩) := by
  rw [BitHead.eval,sequence,head_map]
  exact normalizedHead_mean ..

private theorem gather_eval (N : Nat) (raw v : Nat → Bool) :
    gatherLayer.eval (bits N) (sequence N raw v)=sequence N raw (gather N raw v) := by
  unfold TwoHeadLayer.eval
  conv => lhs; arg 2; rw [sequence]
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp [gatherLayer,positive_iff,window_mean,gather,readBit,nodeWindow,inputWindow]

private theorem compare_eval (N : Nat) (raw v : Nat → Bool) :
    compareLayer.eval (bits N) (sequence N raw v)=sequence N raw (compareRow N raw v) := by
  unfold TwoHeadLayer.eval
  conv => lhs; arg 2; rw [sequence]
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp [compareLayer,floatLE_spec,window_mean,compareRow,rowWindow]

theorem transform_states (d : Nat) (w : List Bool) :
    transform d w=sequence w.length (fun j => w[j]?.getD false) (states w d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((layers d) ++ [gatherLayer,compareLayer]).foldl _ _=_
    rw [List.foldl_append]
    change compareLayer.eval _ (gatherLayer.eval _ (transform d w))=_
    rw [ih,gather_eval,compare_eval]
    rfl

/-- Classification takes the signal at the last token. -/
def classify (d : Nat) (w : List Bool) := ((transform d w).getLast?.map TokenState.signal).getD false

theorem classify_correct (c : Circuit n (g+1)) (x : Word n) (depth : levels c (Fin.last g)≤d) :
    classify (d+1) (tape c x)=eval c x (Fin.last g) := by
  let w := tape c x
  have len : 0<w.length := by rw [tape_length]; have := Nat.two_pow_pos (3*budget c+2); unfold start; omega
  rw [←run_correct c x depth]
  change classify (d+1) w=_
  rw [classify,transform_states,sequence,List.getLast?_map,List.getLast?_range]
  simp [Nat.ne_of_gt len,run,w]

theorem transformer_advice {g P : Nat → Nat} (family : ∀ n, Circuit n (g n+1))
    (depth : ∀ n, levels (family n) (Fin.last (g n))≤d)
    (simple : ∀ n, Simple (family n)) (poly : Polynomial P) (size : ∀ n, g n+1-n≤P n) :
    ∃ a : Nat → List Bool, (∃ Q, Polynomial Q ∧ ∀ n, (a n).length≤Q n) ∧
      ∀ n (x : Word n), classify (d+1) (List.ofFn x ++ a n)=eval (family n) x (Fin.last (g n)) :=
  ⟨fun n => advice (family n),polynomial_length family simple poly size,
    fun n x => classify_correct (family n) x (depth n)⟩

#print axioms layer_count
#print axioms transformer_advice
end Threshold.Prefix.AdviceGrid
