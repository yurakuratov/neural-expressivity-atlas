import Research.GroupTracking

/-! A layer description with exactly three sources of information: the
query's residual state, parallel normalized prefix heads, and pointwise
activation. Its syntax and number of heads are independent of input length. -/
namespace Research.IndexedTracker
open PrefixCounting (countAt)
open GroupTracking
open TetrahedralGroup

inductive Layer (α : Type) : Type → Type 1
  | localMap (f : α → β) : Layer α β
  | count (inclusive : Bool) (value : α → Bool) : Layer α Nat
  | combine (f : β → γ → δ) (l : Layer α β) (r : Layer α γ) : Layer α δ

def Layer.eval (n : Nat) (x : Nat → α) (i : Nat) : Layer α β → β
  | .localMap f => f (x i)
  | .count incl p => countAt n (if incl then i+1 else i) (p ∘ x)
  | .combine f l r => f (l.eval n x i) (r.eval n x i)

def Layer.heads : Layer α β → Nat
  | .localMap _ => 0
  | .count .. => 1
  | .combine _ l r => l.heads+r.heads

def Layer.map (f : β → γ) (l : Layer α β) : Layer α γ :=
  .combine (fun y _ => f y) l (.localMap (fun _ => ()))

def weight (inc : Bool) : Nat → (α → Nat) → Layer α Nat
  | 0,_ => .localMap (fun _ => 0)
  | b+1,v => .combine (· + ·) (.count inc (fun a => decide (0<v a)))
      (weight inc b (fun a => v a-1))

theorem weight_eval (inc : Bool) (b : Nat) (v : α → Nat) :
    (weight inc b v).eval n x i = mass n (if inc then i+1 else i) b (v ∘ x) := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih => simp only [weight,Layer.eval,mass,ih]; rfl

def residue (inc : Bool) (v : α → Fin (m+1)) : Layer α (Fin (m+1)) :=
  (weight inc m (fun a => (v a).val)).map (fun z => ⟨z%(m+1),Nat.mod_lt _ (by omega)⟩)

theorem residue_eval (inc : Bool) (v : α → Fin (m+1)) :
    (residue inc v).eval n x i = cyclic n (if inc then i+1 else i) (v ∘ x) := by
  simp [residue,Layer.map,Layer.eval,weight_eval,cyclic,Function.comp_def]

def z60Layer : Layer (Fin 60) (Fin 60) := residue true id
def firstLayer : Layer Symbol First :=
  .combine (fun (a : Fin 3 × Symbol) z => ⟨rotate a.1 a.2.shift,a.1+a.2.rot,z⟩)
    (.combine Prod.mk (residue false Symbol.rot) (.localMap id)) (residue true Symbol.residue)

def secondLayer : Layer First Symbol :=
  let bit (f : First → Bool) := (Layer.count true f).map (fun c => decide (c%2=1))
  .combine (fun p s => ⟨p,s.rot,s.residue⟩)
    (.combine Prod.mk (bit (fun s => s.moved.1)) (bit (fun s => s.moved.2))) (.localMap id)

theorem head_counts : z60Layer.heads=59 ∧ firstLayer.heads=6 ∧ secondLayer.heads=2 := by decide

private theorem first_eq (x : Nat → Symbol) :
    (fun i => firstLayer.eval n x i)=first n x := by
  funext i
  simp [firstLayer,Layer.eval,residue_eval,first,Function.comp_def]

def twoLayers (n : Nat) (x : Nat → Symbol) :=
  let s := fun i => firstLayer.eval n x i
  fun i => secondLayer.eval n s i

theorem indexed_A4Z5 (x : Nat → Symbol) (n : Nat) :
    (List.range n).map (twoLayers n x) =
      (List.range n).map (fun i => product ((List.range (i+1)).map x)) := by
  rw [←A4Z5_prefix x n]
  unfold twoLayers
  rw [first_eq]
  rfl

theorem indexed_z60 (x : Nat → Fin 60) (n : Nat) :
    (List.range n).map (fun i => z60Layer.eval n x i) =
      (List.range n).map (fun i => ((List.range (i+1)).map x).foldl (· + ·) 0) := by
  simpa [z60Layer,residue_eval] using z60_prefix x n

#print axioms head_counts
#print axioms indexed_z60
#print axioms indexed_A4Z5
end Research.IndexedTracker
