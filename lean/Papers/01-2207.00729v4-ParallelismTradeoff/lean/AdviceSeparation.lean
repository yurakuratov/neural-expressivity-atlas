import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceLanguage
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TapeDecider

/-! The strictness observation after Corollary 3.2. A language depending
only on length diagonalizes against every finite deterministic binary-input
tape decider. One non-uniform constant gate suffices at each length. -/
namespace Threshold.Prefix.AdviceSeparation
open SharedDNF (Word)
open SharedDNF.TapeDecider
open AdviceGrid (GraphEdges)

private def pair (a b : Nat) := 2^a*(2*b+1)

private theorem pair_inj (eq : pair a b=pair c d) : a=c ∧ b=d := by
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => simp [pair] at eq; exact ⟨rfl,by omega⟩
    | succ c =>
      simp only [pair,Nat.pow_zero,Nat.one_mul,Nat.pow_succ] at eq
      rw [Nat.mul_comm (2^c) 2,Nat.mul_assoc] at eq; omega
  | succ a ih =>
    cases c with
    | zero =>
      simp only [pair,Nat.pow_zero,Nat.one_mul,Nat.pow_succ] at eq
      rw [Nat.mul_comm (2^a) 2,Nat.mul_assoc] at eq; omega
    | succ c =>
      simp only [pair,Nat.pow_succ,Nat.mul_comm (2^a) 2,Nat.mul_comm (2^c) 2,Nat.mul_assoc] at eq
      obtain ⟨rfl,rfl⟩ := ih (c:=c) (by unfold pair; omega)
      exact ⟨rfl,rfl⟩

private def pack : List Nat → Nat
  | [] => 0
  | a::xs => pair a (pack xs)

private theorem pack_inj (xs ys : List Nat) (same : pack xs=pack ys) : xs=ys := by
  have pos (a b : Nat) : 0<pair a b := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons a ys => have := pos a (pack ys); change 0=pair a (pack ys) at same; omega
  | cons a xs ih => cases ys with
    | nil => have := pos a (pack xs); change pair a (pack xs)=0 at same; omega
    | cons b ys =>
      obtain ⟨rfl,eq⟩ := pair_inj same
      rw [ih _ eq]

private def motion : Motion → Nat | .left => 0 | .stay => 1 | .right => 2
private def action : Action Q → Nat
  | .halt bit => bit.toNat
  | .step q w m => 2+pair q.val (pair w.val (motion m))

private theorem action_inj (x y : Action Q) (h : action x=action y) : x=y := by
  cases x with
  | halt b => cases y with
    | halt d => cases b <;> cases d <;> simp_all [action]
    | step q w m => have := b.toNat_le; simp only [action] at h; omega
  | step q w m => cases y with
    | halt b => have := b.toNat_le; simp only [action] at h; omega
    | step q' w' m' =>
      have z := pair_inj (Nat.add_left_cancel h)
      have u := pair_inj z.2
      obtain rfl := Fin.ext z.1
      obtain rfl := Fin.ext u.1
      have := u.2
      cases m <;> cases m' <;> simp_all [motion]

private def vectorCode (v : Fin k → Nat) := pack (List.ofFn v)
private theorem vector_inj (v u : Fin k → Nat) (h : vectorCode v=vectorCode u) (i : Fin k) : v i=u i := by
  have eq := pack_inj (List.ofFn v) (List.ofFn u) h
  have atI := congrArg (fun xs => xs[i.val]?) eq
  simpa [List.getElem?_ofFn,i.isLt] using atI

def machineCode (δ : Table Q) (q : Fin Q) :=
  pair Q (pair q.val (vectorCode (fun k => vectorCode (fun d => action (δ k d)))))

private def acceptsZero (δ : Table Q) (q : Fin Q) (n : Nat) :=
  ∃ space, Runs δ space q (wordTape (fun _ : Fin n => false)) true

private def acceptsOwnLength (n : Nat) :=
  ∃ (Q : Nat) (δ : Table Q) (q : Fin Q), machineCode δ q=n ∧ acceptsZero δ q n

private theorem own (δ : Table Q) (q : Fin Q) :
    acceptsOwnLength (machineCode δ q) ↔ acceptsZero δ q (machineCode δ q) := by
  constructor
  · rintro ⟨R,other,start,e,yes⟩
    obtain ⟨rfl,rest⟩ := pair_inj e
    obtain ⟨i,tbl⟩ := pair_inj rest
    obtain rfl := Fin.ext i
    have same : other=δ := by
      funext k d
      exact action_inj _ _ (vector_inj _ _ (vector_inj _ _ tbl k) d)
    exact same ▸ yes
  · exact fun yes => ⟨_,δ,q,rfl,yes⟩

noncomputable def language (n : Nat) (_ : Word n) : Bool := by
  classical
  exact decide (¬acceptsOwnLength n)

theorem no_tape_recognizer : ¬∃ (Q : Nat) (δ : Table Q) (q : Fin Q),
    ∀ n (x : Word n), language n x=true ↔ ∃ space, Runs δ space q (wordTape x) true := by
  rintro ⟨Q,δ,q,spec⟩
  have diagonal := spec (machineCode δ q) (fun _ => false)
  change _ ↔ acceptsZero δ q (machineCode δ q) at diagonal
  simp only [language,decide_eq_true_eq,own] at diagonal
  have no : ¬acceptsZero δ q (machineCode δ q) := fun yes => (diagonal.mpr yes) yes
  exact no (diagonal.mp no)

private noncomputable def constantFamily (n : Nat) : Net n 1 :=
  .bank fun _ => ⟨.atLeast,if language n (fun _ => false) then 0 else 1,[]⟩

theorem advice_for_undecidable :
    ∃ rounds, ∃ advice : Nat → List Bool,
      (∃ P, Polynomial P ∧ ∀ n, (advice n).length≤P n) ∧
      ∀ n (x : Word n), AdviceGrid.classify rounds (List.ofFn x++advice n)=language n x := by
  have exactAt (n : Nat) (x : Word n) : (constantFamily n).eval x 0=language n x := by
    change _=language n (fun _ => false)
    cases h : language n (fun _ => false) <;> simp [constantFamily,Net.eval,Gate.eval,h]
  have graph (n : Nat) : GraphEdges (constantFamily n) := by
    intro j; exact List.Pairwise.nil
  obtain ⟨_,r,_,a,p,yes⟩ := AdviceGrid.language_inclusion language constantFamily exactAt graph
    (D:=1) (fun _ => Nat.le_refl _) (P:=fun _ => 1) (.constant 1) (fun _ => Nat.le_refl _)
  exact ⟨r,a,p,yes⟩

#print axioms no_tape_recognizer
#print axioms advice_for_undecidable
end Threshold.Prefix.AdviceSeparation
