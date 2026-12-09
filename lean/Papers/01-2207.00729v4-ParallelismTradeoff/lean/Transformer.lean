import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AttentionHead

/-! Theorem 1 (§5), non-uniform simulation. Every layer may have its own heads
and activation. The precision is two signed-magnitude float fields. The local
arithmetic functions are parameters as in the head simulation. -/
namespace SharedDNF.Transformer
open Threshold (Net)
open Embedding (address block offset token)
open FloatAccumulator (width)
open AttentionHead (Arithmetic Score headValue)

structure Layer (s : Nat) where
  heads : Nat
  score : Fin heads → Score (width s)
  activate : (Fin heads → Word (width s)) → Word (width s) → Word (width s)

namespace Layer

def eval (L : Layer s) (op : Arithmetic (width s)) (h : Word (n*width s)) : Word (n*width s) :=
  fun u => L.activate (fun j => headValue op (L.score j) h (block u)) (token h (block u)) (offset u)

def ports (n p K : Nat) (i : Fin n) (arg : Fin ((K+1)*p)) : Fin ((n*p)+K*(n*p)) :=
  Fin.cases (motive := fun _ => Fin ((n*p)+K*(n*p)))
    (Fin.castAdd (K*(n*p)) (address i (offset arg)))
    (fun j => Fin.natAdd (n*p) (address j (address i (offset arg)))) (block arg)

def activation (L : Layer s) (args : Word ((L.heads+1)*width s)) :=
  L.activate (fun j => token args j.succ) (token args 0)

def circuit (L : Layer s) (n : Nat) (op : Arithmetic (width s)) : Net (n*width s) (n*width s) :=
  let heads := Net.bundle (fun j => AttentionHead.circuit n s op (L.score j))
  .seq (.fork (.wires id) heads) (.lookup (ports n (width s) L.heads) L.activation)

theorem correct (L : Layer s) (op : Arithmetic (width s)) (h : Word (n*width s)) :
    (L.circuit n op).eval h = L.eval op h := by
  let heads := fun j => AttentionHead.circuit n s op (L.score j)
  let ctx := (Net.fork (.wires id) (Net.bundle heads)).eval h
  have hv (j : Fin L.heads) (i : Fin n) :
      token (token ((Net.bundle heads).eval h) j) i = headValue op (L.score j) h i := by
    rw [Net.bundle_eval]; exact AttentionHead.correct ..
  funext u
  let i := block u
  let b := offset u
  have addr : address i b = u := Fin.ext (Nat.div_add_mod ..)
  have out := congrFun (Net.lookup_eval (ports n (width s) L.heads) L.activation ctx i) b
  change ((Net.lookup _ _).eval ctx) u = _
  change ((Net.lookup _ _).eval ctx) (address i b) = _ at out
  rw [addr] at out
  rw [out]
  unfold activation
  have first : token (ctx ∘ ports n (width s) L.heads i) 0 = token h i := by
    funext j
    simp only [token, Function.comp_apply, ports, Embedding.block_address, Embedding.offset_address,
      Fin.cases_zero, ctx, Net.eval, Fin.addCases_left, id_eq]
  have later (j : Fin L.heads) :
      token (ctx ∘ ports n (width s) L.heads i) j.succ = headValue op (L.score j) h i := by
    rw [← hv j i]
    funext a
    simp only [token, Function.comp_apply, ports, Embedding.block_address, Embedding.offset_address,
      Fin.cases_succ, ctx, Net.eval, Fin.addCases_right]
  simp only [first, later]
  rfl

end Layer

/-- A truth table on at most `A` words of width `p ≤ c log₂ n`. -/
def tableBound (A c n : Nat) := A*(c*n) + (n+1)^(A*c) + c*n

theorem table_le (ha : a ≤ A) (hp : p ≤ c*n.log2) :
    a*p + 2^(a*p) + p ≤ tableBound A c n := by
  have small := Nat.le_trans hp (Nat.mul_le_mul_left c (Nat.log2_le_self n))
  have bits := Nat.mul_le_mul ha hp
  rw [← Nat.mul_assoc] at bits
  have two : 2 ^ n.log2 ≤ n+1 := by
    by_cases h : n = 0
    · simp [h]
    · exact Nat.le_succ_of_le (Nat.log2_self_le h)
  have terms : 2 ^ (a*p) ≤ (n+1)^(A*c) := calc
    _ ≤ 2 ^ ((A*c)*n.log2) := Nat.pow_le_pow_right (by decide) bits
    _ = (2^n.log2)^(A*c) := Nat.pow_mul' ..
    _ ≤ _ := Nat.pow_le_pow_left two _
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha small) terms) small

def headBound (c n : Nat) :=
  n*n*(3*(c*n) + n^(c+c)) + n*n*tableBound 3 c n + 2*(n*FloatSumCircuit.polynomialBound c n)

def layerBound (K c n : Nat) := K * headBound c n + n * tableBound (K+1) c n

private theorem layer_cost (L : Layer s) (op : Arithmetic (width s))
    (hp : width s ≤ c*n.log2) (hK : L.heads ≤ K) :
    (L.circuit n op).size ≤ layerBound K c n ∧
    (L.circuit n op).depth ≤ 9 + 2*(FloatSumCircuit.circuit n s).depth := by
  let p := width s
  let sum := FloatSumCircuit.circuit n s
  let heads := fun i => AttentionHead.circuit n s op (L.score i)
  have headSize (i : Fin L.heads) : (heads i).size ≤ headBound c n := by
    rw [(AttentionHead.cost op (L.score i) n).2]
    have terms := table_le (Nat.le_refl 3) hp
    rw [show 3 * width s = width s + (width s + width s) by omega] at terms
    exact Nat.add_le_add (Nat.add_le_add (AttentionScores.poly_size _ hp hp)
      (Nat.mul_le_mul_left _ terms)) (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left n (FloatSumCircuit.poly_size (Nat.le_refl n) hp)))
  have headDepth (i : Fin L.heads) : (heads i).depth ≤ 6 + 2*sum.depth :=
    Nat.le_of_eq (AttentionHead.cost op (L.score i) n).1
  have bundle := Net.bundle_cost heads headSize headDepth
  have pool := table_le (Nat.succ_le_succ hK) hp
  have tot := Nat.le_trans bundle.1 (Nat.mul_le_mul_right _ hK)
  simp only [Layer.circuit, Net.size, Net.depth, (Net.lookup_cost ..).1,
    (Net.lookup_cost ..).2, Nat.zero_add, Nat.zero_max]
  exact ⟨Nat.add_le_add tot (Nat.mul_le_mul_left n pool), by
    change (Net.bundle heads).depth + 3 ≤ 9 + 2 * sum.depth
    omega⟩

/-- Definition 12, starting from the broadcast positional embedding. -/
def embedded (φ : Word k → Nat → Word p) (x : Word (n*k)) : Word (n*p) := fun u =>
  φ (token x (block u)) ((block u).val + 1) (offset u)

def run (op : Arithmetic (width s)) (layers : List (Layer s)) (h : Word (n*width s)) :=
  layers.foldl (fun x L => L.eval op x) h

def stack (n : Nat) (op : Arithmetic (width s)) : List (Layer s) → Net (n*width s) (n*width s)
  | [] => .wires id
  | L :: tail => .seq (L.circuit n op) (stack n op tail)

theorem stack_correct (op : Arithmetic (width s)) (layers : List (Layer s)) (h : Word (n*width s)) :
    (stack n op layers).eval h = run op layers h := by
  induction layers generalizing h with
  | nil => rfl
  | cons L tail ih =>
    change (stack n op tail).eval ((L.circuit n op).eval h) = run op tail (L.eval op h)
    rw [L.correct, ih]

private theorem stack_cost (op : Arithmetic (width s)) (layers : List (Layer s))
    (hp : width s ≤ c*n.log2) (hK : ∀ L ∈ layers, L.heads ≤ K) :
    (stack n op layers).size ≤ layers.length * layerBound K c n ∧
    (stack n op layers).depth ≤ layers.length * (9 + 2*(FloatSumCircuit.circuit n s).depth) := by
  induction layers with
  | nil => simp [stack, Net.size, Net.depth]
  | cons L tail ih =>
    have hc := layer_cost L op hp (hK L (by simp))
    have ht := ih (fun l hl => hK l (by simp [hl]))
    simp only [stack, Net.depth, Net.size, List.length_cons, Nat.succ_mul tail.length]
    constructor <;> omega

def circuit (n : Nat) (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) :=
  Net.seq (.ofDNF (Embedding.circuit n φ)) (stack n op layers)

def sizeBound (k K d c n : Nat) := n * (k + 2^k + c*n) + d * layerBound K c n

theorem correct (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) (x : Word (n*k)) :
    (circuit n φ op layers).eval x = run op layers (embedded φ x) := by
  simp only [circuit, Net.eval, stack_correct, Net.ofDNF_correct]
  apply congrArg (run op layers)
  funext u
  have eq := Embedding.eval_position φ x (block u) (offset u)
  have addr : address (block u) (offset u) = u := Fin.ext (Nat.div_add_mod ..)
  rwa [addr] at eq

/-- Theorem 1 in the signed-magnitude model. The explicit size bound is a
polynomial in `n` for fixed token width, head bound, layer count, and `c`. -/
theorem theorem_one (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) (hp : width s ≤ c*n.log2) (hK : ∀ L ∈ layers, L.heads ≤ K) :
    let C := circuit n φ op layers
    (∀ x, C.eval x = run op layers (embedded φ x)) ∧
    C.size ≤ sizeBound k K layers.length c n ∧
    C.depth ≤ 3 + (9 + 2*(FloatSumCircuit.circuit n s).depth) * layers.length := by
  have rest := stack_cost op layers hp hK
  constructor
  · exact correct φ op layers
  · simp only [circuit, Net.size, Net.depth, Net.ofDNF_size, Net.ofDNF_depth, sizeBound]
    constructor
    · exact Nat.add_le_add (Embedding.embedding_poly_size φ hp) rest.1
    · rw [Nat.mul_comm _ layers.length]
      exact Nat.add_le_add_left rest.2 3

#print axioms theorem_one
end SharedDNF.Transformer
