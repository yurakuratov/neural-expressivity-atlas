import Research.TetrahedralGroup
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FloatAddition

/-! Full visibility, shared local maps, token-only inputs and Appendix A's
one final truncation per sum. Scores and contributions may use arbitrary
state functions, including a normalization by the first reduction. -/
namespace Research.PositionlessAttention
open FloatAddition (GridFloat iteratedSum)
open TetrahedralGroup (Symbol translate cycle unit product)

structure Head (σ : Type) where
  score : σ → σ → GridFloat
  term : σ → σ → GridFloat → GridFloat

def Head.eval (h : Head σ) (q E : Nat) (xs : List σ) (query : σ) :=
  let total := iteratedSum q E (xs.map (h.score query))
  iteratedSum q E (xs.map (fun key => h.term query key total))

private theorem swap_sum (f : σ → GridFloat) (a b : σ) (xs : List σ) :
    iteratedSum q E ((a::b::xs).map f) = iteratedSum q E ((b::a::xs).map f) := by
  simp only [iteratedSum,List.map_cons,List.sum_cons,Int.add_left_comm]

theorem Head.swap (h : Head σ) (a b query : σ) (xs : List σ) :
    h.eval q E (a::b::xs) query = h.eval q E (b::a::xs) query := by
  unfold eval
  rw [swap_sum (h.score query) a b xs]
  apply swap_sum

structure Layer (σ τ : Type) where
  q : Nat
  E : Nat
  heads : List (Head σ)
  activate : σ → List GridFloat → τ

def Layer.atQuery (l : Layer σ τ) (xs : List σ) (query : σ) :=
  l.activate query (l.heads.map fun h => h.eval l.q l.E xs query)

/-- Each layer can change state type, head count and format. -/
inductive Network : Type → Type → Type 1
  | embed (f : α → β) : Network α β
  | layer (prior : Network α β) (next : Layer β γ) : Network α γ

def Network.eval : Network α β → List α → List β
  | .embed f,xs => xs.map f
  | .layer prior l,xs =>
    let states := prior.eval xs
    states.map (l.atQuery states)

theorem Network.swap (net : Network α β) (a b : α) (xs : List α) :
    ∃ u v tail, net.eval (a::b::xs)=u::v::tail ∧ net.eval (b::a::xs)=v::u::tail := by
  induction net with
  | embed f => exact ⟨_,_,_,rfl,rfl⟩
  | layer prior l ih =>
    obtain ⟨u,v,tail,h₁,h₂⟩ := ih
    have same : l.atQuery (u::v::tail) = l.atQuery (v::u::tail) := by
      funext z
      unfold Layer.atQuery
      congr 1
      apply List.map_congr_left
      exact fun h _ => h.swap u v z tail
    simp only [Network.eval,h₁,h₂,same,List.map_cons]
    exact ⟨_,_,_,rfl,rfl⟩

/-- At length three even length-specific parameters cannot distinguish
two orders of a noncommuting pair followed by the same identity token. -/
theorem no_final_product (net : Network Symbol σ) (read : Option σ → Symbol) :
    ¬ ∀ xs : List Symbol, xs.length=3 → read ((net.eval xs)[2]?) = product xs := by
  intro correct
  obtain ⟨u,v,tail,h₁,h₂⟩ := net.swap translate cycle [unit]
  have a := correct [translate,cycle,unit] rfl
  have b := correct [cycle,translate,unit] rfl
  rw [h₁] at a
  rw [h₂] at b
  exact TetrahedralGroup.noncommuting_words (a.symm.trans b)

/-- An all-prefix decoder must also return the final prefix at index two. -/
theorem no_prefix_product (net : Network Symbol σ) (read : Option σ → Symbol) :
    ¬ ∀ (xs : List Symbol) (i : Fin xs.length),
      read ((net.eval xs)[i.val]?) = product (xs.take (i.val+1)) := by
  intro correct
  apply no_final_product net read
  intro xs len
  have h := correct xs ⟨2,by omega⟩
  change read ((net.eval xs)[2]?) = product (xs.take 3) at h
  rwa [←len,List.take_length] at h

#print axioms no_final_product
#print axioms no_prefix_product
end Research.PositionlessAttention
