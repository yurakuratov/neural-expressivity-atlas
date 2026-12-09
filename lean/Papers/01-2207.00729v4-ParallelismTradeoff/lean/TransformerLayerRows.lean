import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LayerScoreRouting

/-! Absolute row numbers and wires of a layer embedded in a complete transformer. -/
namespace Threshold.Layout.ScoreWires
open SharedDNF (Word)
open SharedDNF.Transformer (Layer stack)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)

private theorem stack_layer_row (op : Arithmetic (width s)) (before : List (Layer s)) (L : Layer s)
    (after : List (Layer s)) (g : Fin (L.circuit n op).size) :
    ∃ t : Fin (stack n op (before++L::after)).size,
      t.val=(stack n op before).size+g.val ∧ ∀ base wire,
        row (stack n op (before++L::after)) base wire t =
          row (L.circuit n op) (base+(stack n op before).size) (output (stack n op before) base wire) g := by
  induction before with
  | nil =>
    refine ⟨g.castAdd (stack n op after).size,by simp [stack,Net.size],?_⟩
    intro base wire
    exact Fin.addCases_left .. 
  | cons first before ih =>
    obtain ⟨t,ht,rows⟩ := ih
    refine ⟨Fin.natAdd (first.circuit n op).size t,?_,?_⟩
    · change _+t.val=(_+_)+_
      rw [ht,Nat.add_assoc]
    · intro base wire
      rw [show row (stack n op ((first::before)++L::after)) base wire (Fin.natAdd _ t) =
          row (stack n op (before++L::after)) (base+(first.circuit n op).size)
            (output (first.circuit n op) base wire) t from Fin.addCases_right ..,rows]
      simp only [stack,Net.size,output,Nat.add_assoc]

/-- Appending a suffix of layers preserves the selected layer gate's absolute
address and its complete row, including every incoming wire. -/
theorem whole_layer_row (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s))
    (t : Fin ((SharedDNF.Transformer.circuit n φ op before).seq (L.circuit n op)).size)
    (inside : (SharedDNF.Transformer.circuit n φ op before).size ≤ t.val) :
    ∃ u : Fin (SharedDNF.Transformer.circuit n φ op (before++L::after)).size,
      u.val=t.val ∧ netRow (SharedDNF.Transformer.circuit n φ op (before++L::after)) u =
        netRow ((SharedDNF.Transformer.circuit n φ op before).seq (L.circuit n op)) t := by
  let C := SharedDNF.Transformer.circuit n φ op before
  let E := Net.ofDNF (SharedDNF.Embedding.circuit n φ)
  have ht : t.val < C.size+(L.circuit n op).size := t.isLt
  change C.size ≤ t.val at inside
  let g : Fin (L.circuit n op).size := ⟨t.val-C.size,by omega⟩
  have eq : t=Fin.natAdd C.size g := Fin.ext (by change t.val=C.size+(t.val-C.size); omega)
  obtain ⟨v,hv,rows⟩ := stack_layer_row op before L after g
  refine ⟨Fin.natAdd E.size v,?_,?_⟩
  · change E.size+v.val=t.val
    have size : C.size=E.size+(stack n op before).size := rfl
    rw [hv]; dsimp only [g]; omega
  · rw [eq]
    change row (E.seq (stack n op (before++L::after))) (n*k+1) Fin.val (Fin.natAdd E.size v) = row (C.seq (L.circuit n op)) _ Fin.val (Fin.natAdd C.size g)
    rw [show row (E.seq (stack n op (before++L::after))) _ _ (Fin.natAdd E.size v) =
          row (stack n op (before++L::after)) ((n*k+1)+E.size) (output E (n*k+1) Fin.val) v from Fin.addCases_right ..,
        show row (C.seq (L.circuit n op)) _ _ (Fin.natAdd C.size g) =
          row (L.circuit n op) ((n*k+1)+C.size) (output C (n*k+1) Fin.val) g from Fin.addCases_right ..,rows]
    simp only [C,SharedDNF.Transformer.circuit,Net.size,output,E,Nat.add_assoc]

/-- Every gate of a selected head keeps its absolute index and source wires
inside the complete transformer, for arbitrary preceding and following layers. -/
theorem whole_head_row (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (before : List (Layer s)) (L : Layer s) (after : List (Layer s)) (i : Fin L.heads)
    (g : Fin (SharedDNF.AttentionHead.circuit n s op (L.score i)).size) :
    let C := SharedDNF.Transformer.circuit n φ op before
    let start := n*k+1+C.size+i.val*headSpan n s
    let full := SharedDNF.Transformer.circuit n φ op (before++L::after)
    ∃ u : Fin full.size, n*k+1+u.val=start+g.val ∧ netRow full u =
      row (SharedDNF.AttentionHead.circuit n s op (L.score i)) start (output C (n*k+1) Fin.val) g := by
  let C := SharedDNF.Transformer.circuit n φ op before
  obtain ⟨b,num,member⟩ := bundle_row (fun j => SharedDNF.AttentionHead.circuit n s op (L.score j))
    (fun j => head_size op (L.score j)) i g
  let t : Fin (L.circuit n op).size := (Fin.natAdd 0 b).castAdd _
  let v : Fin (C.seq (L.circuit n op)).size := Fin.natAdd C.size t
  obtain ⟨u,eq,atRow⟩ := whole_layer_row (n := n) φ op before L after v (Nat.le_add_right ..)
  refine ⟨u,?_,atRow.trans ?_⟩
  · rw [eq]; change n*k+1+(C.size+(0+b.val))=n*k+1+C.size+i.val*headSpan n s+g.val
    omega
  · change row (C.seq (L.circuit n op)) _ _ (Fin.natAdd C.size t)=_
    rw [show row (C.seq (L.circuit n op)) _ _ (Fin.natAdd C.size t)=row (L.circuit n op) (n*k+1+C.size) (output C (n*k+1) Fin.val) t from Fin.addCases_right ..]
    simp only [t,Layer.circuit,row,Fin.addCases_left,Fin.addCases_right,Net.size,Nat.add_zero,member]
    rfl

#print axioms whole_layer_row
end Threshold.Layout.ScoreWires
