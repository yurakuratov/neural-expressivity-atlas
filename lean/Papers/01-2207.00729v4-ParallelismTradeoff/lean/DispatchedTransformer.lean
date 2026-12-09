import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.DispatchedSum

namespace Threshold.Layout
open FloatAccumulator (width)
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine (Block)
open ScoreWires (WidthRule headSpan layerSize prefixSize)
open Dimensions (ScoreMachine)
open Adder.Projection (reserve)
open Adder (completeDescription)

namespace LocalBanks

/-- The local functions supplied to a fixed architecture are computed by
the corresponding transducers in space linear in their encoded input widths. -/
structure Computes (n k s : Nat) (embedding : ScoreMachine) (δ : Stage → ScoreMachine) (scale : Nat)
    (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s)) (layers : List (Layer s)) : Prop where
  embed : EmbeddingReader.Computes embedding.step embedding.entry (scale*(EmbeddingReader.inputWidth n k+1)) n φ
  score : ∀ (before : List (Layer s)) (L : Layer s) (after : List (Layer s)), layers=before++L::after →
    ∀ (i : Fin L.heads) x, let fn := δ (.score before.length i.val)
    Answers fn.step (scale*((width s+width s)+1)) fn.entry x
      (List.ofFn (SharedDNF.AttentionScores.lookup (L.score i) x))
  weight : ∀ (before : List (Layer s)) (L : Layer s) (after : List (Layer s)), layers=before++L::after →
    ∀ (i : Fin L.heads) x, let fn := δ (.weight before.length i.val)
    Answers fn.step (scale*((width s+(width s+width s))+1)) fn.entry x
      (List.ofFn (SharedDNF.AttentionHead.weight op x))
  activation : ∀ (before : List (Layer s)) (L : Layer s) (after : List (Layer s)), layers=before++L::after →
    ∀ x, let fn := δ (.activation before.length L.heads)
    Answers fn.step (scale*((L.heads+1)*width s+1)) fn.entry x (List.ofFn (L.activation x))

private theorem list_interval (cost : α → Nat) (ls : List α) (j : Nat) (bound : j<(ls.map cost).sum) :
    ∃ pre l post, ls=pre++l::post ∧ (pre.map cost).sum≤j ∧ j<(pre.map cost).sum+cost l := by
  induction ls generalizing j with
  | nil => simp at bound
  | cons x tl ih =>
    by_cases h : j<cost x
    · exact ⟨[],x,tl,rfl,Nat.zero_le _,by simpa using h⟩
    simp only [List.map_cons,List.sum_cons] at bound
    obtain ⟨pre,l,post,eq,lo,hi⟩ := ih (j-cost x) (by omega)
    exact ⟨x::pre,l,post,congrArg (x::·) eq,by simp only [List.map_cons,List.sum_cons]; omega,
      by simp only [List.map_cons,List.sum_cons]; omega⟩

private theorem indexed_arity {C : Net a b} (idx : Indexed C cap) (base : Nat) (wire : Fin a → Nat) (g : Fin C.size) :
    (row C base wire g).arity≤cap := idx.correct base wire g ▸ idx.bounded base wire g

/-- Single program for every actual gate and incoming wire. Input ports and
the serialization anchor are handled by the circuit writer. -/
theorem dispatched_transformer (r : WidthRule) (k : Nat) (hs : List Nat)
    (embedding : ScoreMachine) (δ : Stage → ScoreMachine) (scale : Nat) :
    let d := completeDescription r k hs
    ∃ A, ∀ (other : Regions.Region → Block (Adder.Projection.registers r k hs d)) (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (layers : List (Layer (r.bits xs.length))), layers.map Layer.heads=hs →
      Computes xs.length k (r.bits xs.length) embedding δ scale φ op layers →
      let full := SharedDNF.Transformer.circuit xs.length φ op layers
      ∀ (u : Fin full.size) (wanted : Nat), wanted≤(netRow full u).arity →
        Reads (reserve := reserve r d) r k hs (Adder.Projection.machine r k hs d embedding δ other)
          xs (xs.length*k+1+u.val) wanted A (netRow full u) := by
  intro d
  obtain ⟨E,_,_,early⟩ := earlier_regions r k hs embedding δ scale (reserve r d)
  obtain ⟨S,score⟩ := dispatched_scores r k hs δ scale (reserve r d)
  obtain ⟨W,weight⟩ := dispatched_weights r k hs δ scale (reserve r d)
  obtain ⟨D,activate⟩ := dispatched_activations r k hs δ scale (reserve r d)
  obtain ⟨B,sums⟩ := SumBank.dispatched_sum r k hs embedding δ
  let A := E+S+W+D+B
  refine ⟨A,?_⟩
  intro other xs φ op layers arch computes full u wanted slot
  let n := xs.length
  let s := r.bits n
  let p := width s
  let next := Adder.Projection.handler r k hs d other
  let prog := Adder.Projection.machine r k hs d embedding δ other
  let embedSize := n*(k+2^k+p)
  have esize : (EmbeddingReader.NetAt n φ).size=embedSize := by rw [Net.ofDNF_size,SharedDNF.Embedding.circuit_size]
  by_cases first : u.val<embedSize
  · let g : Fin (EmbeddingReader.NetAt n φ).size := ⟨u.val,esize ▸ first⟩
    let v := g.castAdd (SharedDNF.Transformer.stack n op layers).size
    have same : u=v := Fin.ext rfl
    have actual : netRow full u=row (EmbeddingReader.NetAt n φ) (n*k+1) Fin.val g := by
      rw [same]; exact Fin.addCases_left (motive := fun _ => Row) g
    have bound := indexed_arity (embeddingIndex n φ) (n*k+1) Fin.val g
    have run := (early next).1 xs φ op layers g wanted arch (Nat.le_trans slot (actual ▸ bound)) computes.embed
    have ok : Reads (reserve := reserve r d) r k hs prog xs (n*k+1+u.val) wanted E (netRow full u) := same ▸ run
    exact ok.mono (by omega)
  let cost := fun L : Layer s => layerSize n s L.heads
  have sz (ls : List (Layer s)) : (SharedDNF.Transformer.circuit n φ op ls).size=embedSize+(ls.map cost).sum := by
    rw [ScoreWires.prefix_size]; simp only [prefixSize,List.map_map]; rfl
  have endAt := Nat.lt_of_lt_of_eq u.isLt (sz layers)
  obtain ⟨pre,L,post,split,lo,hi⟩ := list_interval cost layers (u.val-embedSize) (by omega)
  subst layers
  let prior := n*k+1+(SharedDNF.Transformer.circuit n φ op pre).size
  let a := n*k+1+u.val
  have low : prior≤a := by dsimp only [prior,a]; rw [sz pre]; omega
  have high : a<prior+layerSize n s L.heads := by
    change _< _ + layerSize n s L.heads at hi
    dsimp only [prior,a]; rw [sz pre]; omega
  have same (v : Fin full.size) {x : Nat} (loc : n*k+1+v.val=x) (eq : x=a) : v=u :=
    Fin.ext (Nat.add_left_cancel (loc.trans eq))
  have accept (C x : Nat) (v : Fin full.size) (eq : x=a) (loc : n*k+1+v.val=x) (bound : C≤A)
      (ok : Reads (reserve := reserve r d) r k hs prog xs x wanted C (netRow full v)) :
      Reads (reserve := reserve r d) r k hs prog xs a wanted A (netRow full u) :=
    eq ▸ same v loc eq ▸ ok.mono bound
  let span := headSpan n s
  let activationBase := prior+L.heads*span
  by_cases heads : a<activationBase
  case neg =>
    have size : (Activation.Bank n L).size=n*((L.heads+1)*p+2^((L.heads+1)*p)+p) := by
      rw [Net.ofDNF_size,SharedDNF.Embedding.circuit_size]
    have last : a<activationBase+(Activation.Bank n L).size := by
      rw [size]; dsimp only [activationBase]; rw [Nat.add_assoc]; exact high
    let g : Fin (Activation.Bank n L).size := ⟨a-activationBase,by omega⟩
    have eq : activationBase+g.val=a := by dsimp only [g]; omega
    obtain ⟨v,loc,rv⟩ := Activation.full_row φ op pre L post g
    have actual := same v loc eq ▸ rv
    have ord := Nat.le_trans (actual ▸ slot) (indexed_arity (embeddingIndex n (fun x _ => L.activation x)) _ _ g)
    obtain ⟨v,loc,ok⟩ := activate embedding next xs φ op pre L post g wanted arch ord (computes.activation pre L post rfl)
    exact accept D _ v eq loc (by omega) ok
  let delta := a-prior
  have hlt : delta<L.heads*span := by change a<prior+L.heads*span at heads; omega
  let flat : Fin (L.heads*span) := ⟨delta,hlt⟩
  let i := SharedDNF.Embedding.block flat
  let start := prior+i.val*span
  have part := (SharedDNF.Embedding.offset flat).isLt
  have decomp := Nat.div_add_mod delta span
  change delta%span<span at part
  have beginHead : start≤a := by change prior+(delta/span)*span≤a; rw [Nat.mul_comm]; dsimp only [delta] at *; omega
  have endHead : a<start+span := by change a<prior+(delta/span)*span+span; rw [Nat.mul_comm]; dsimp only [delta] at *; omega
  let sumCount := n*(FloatSumCircuit.circuit n s).size
  let wCount := n*n*((p+(p+p))+2^(p+(p+p))+p)
  let norm := SumBank.start .normalizer n s start
  let weighted := SumBank.start .weighted n s start
  let weightBase := norm+sumCount
  have normEq : norm=start+Weight.scoreSize n p := rfl
  have weightedEq : weighted=weightBase+wCount := rfl
  have lastEq : start+span=weighted+sumCount := by
    change start+(Weight.scoreSize n p+wCount+2*sumCount)=(start+Weight.scoreSize n p+sumCount+wCount)+sumCount
    omega
  have sumEq : (SumBank.Bank n s).size=sumCount := (Net.parallel_cost ..).1
  by_cases sc : a<norm
  · have size : (ScoreWires.ScoreNet n (L.score i)).size=Weight.scoreSize n p := by
      rw [Net.ofDNF_size,SharedDNF.AttentionScores.circuit_size]; rfl
    let g : Fin (ScoreWires.ScoreNet n (L.score i)).size := ⟨a-start,by rw [size]; omega⟩
    have eq : start+g.val=a := by dsimp only [g]; omega
    obtain ⟨j,off,headRow⟩ := ScoreWires.head_score_row op (L.score i) g
    obtain ⟨v,loc,rv⟩ := ScoreWires.whole_head_row φ op pre L post i j
    have place : n*k+1+v.val=start+g.val := loc.trans (congrArg (start+·) off)
    have actual := same v place eq ▸ rv.trans (headRow _ _)
    let idx := (embeddingIndex (n*n) (fun x _ => SharedDNF.AttentionScores.lookup (L.score i) x)).rewireDNF
      (SharedDNF.AttentionScores.stateWire (n := n) (p := p))
    have ord := Nat.le_trans (actual ▸ slot) (indexed_arity idx _ _ g)
    obtain ⟨v,loc,ok⟩ := score embedding next xs φ op pre L post i g wanted arch ord (computes.score pre L post rfl i)
    exact accept S _ v eq loc (by omega) ok
  have sum (stage : SumBank.Stage) (left : SumBank.start stage n s start≤a)
      (right : a<SumBank.start stage n s start+sumCount) :=
    (sums other xs stage φ op pre L post i arch u left (sumEq ▸ right) wanted slot).mono (show B≤A by omega)
  by_cases normalizer : a<weightBase
  · exact sum .normalizer (Nat.le_of_not_gt sc) normalizer
  by_cases wt : a<weighted
  · have size : (Weight.Bank n op).size=wCount := by rw [Net.ofDNF_size,SharedDNF.Embedding.circuit_size]
    let g : Fin (Weight.Bank n op).size := ⟨a-weightBase,by rw [size]; omega⟩
    have eq : weightBase+g.val=a := by dsimp only [g]; omega
    obtain ⟨v,loc,rv⟩ := Weight.full_row φ op pre L post i g
    have actual := same v loc eq ▸ rv
    have ord := Nat.le_trans (actual ▸ slot) (indexed_arity (embeddingIndex (n*n) (fun x _ => SharedDNF.AttentionHead.weight op x)) _ _ g)
    obtain ⟨v,loc,ok⟩ := weight embedding next xs φ op pre L post i g wanted arch ord (computes.weight pre L post rfl i)
    exact accept W _ v eq loc (by omega) ok
  exact sum .weighted (Nat.le_of_not_gt wt) (lastEq ▸ endHead)

#print axioms dispatched_transformer
end LocalBanks
end Threshold.Layout
