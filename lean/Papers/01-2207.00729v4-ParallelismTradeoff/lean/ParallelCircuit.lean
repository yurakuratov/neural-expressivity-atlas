import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.Embedding
import Core.ThresholdCircuit

/-! Independent copies of a threshold circuit, with row-major input and output ports. -/
namespace Threshold.Net
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset token)

def inBlock (i : Fin r) (g : Gate n) : Gate (r*n) :=
  ⟨g.direction, g.cutoff, g.inputs.map (address i)⟩

private theorem inBlock_eval (i : Fin r) (g : Gate n) (x : Word (r*n)) :
    (inBlock i g).eval x = g.eval (token x i) := by
  simp only [inBlock, Gate.eval, List.countP_map]
  rfl

def parallel (r : Nat) : Net n m → Net (r*n) (r*m)
  | .wires f => .wires fun u => address (block u) (f (offset u))
  | .bank gs => .bank fun u => inBlock (block u) (gs (offset u))
  | .seq a b => .seq (parallel r a) (parallel r b)
  | @Net.fork _ k l a b =>
    .seq (.fork (parallel r a) (parallel r b)) (.wires fun u =>
      Fin.addCases (motive := fun _ => Fin (r*k + r*l))
        (fun j => Fin.castAdd (r*l) (address (block u) j))
        (fun j => Fin.natAdd (r*k) (address (block u) j)) (offset u))

theorem parallel_eval (C : Net n m) (x : Word (r*n)) (i : Fin r) :
    token ((C.parallel r).eval x) i = C.eval (token x i) := by
  induction C with
  | wires f =>
    funext j
    simp [parallel, eval, token]
  | bank gs =>
    funext j
    simp only [parallel, eval, token, SharedDNF.Embedding.block_address,
      SharedDNF.Embedding.offset_address, inBlock_eval]
  | seq a b ha hb =>
    simp only [parallel, eval, hb, ha]
  | @fork n k l a b ha hb =>
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro v
      simpa only [parallel, eval, token, Function.comp_apply, SharedDNF.Embedding.block_address,
        SharedDNF.Embedding.offset_address, Fin.addCases_left] using congrFun (ha x) v
    · intro v
      simpa only [parallel, eval, token, Function.comp_apply, SharedDNF.Embedding.block_address,
        SharedDNF.Embedding.offset_address, Fin.addCases_right] using congrFun (hb x) v

theorem parallel_cost (r : Nat) (C : Net n m) :
    (C.parallel r).size = r*C.size ∧ (C.parallel r).depth = C.depth := by
  induction C with
  | wires | bank => simp [parallel, size, depth]
  | seq a b ha hb | fork a b ha hb => simp [parallel, size, depth, ha, hb, Nat.mul_add]

/-- Apply a single local function to each tuple of source wires. -/
def lookup (ports : Fin r → Fin k → Fin n) (f : Word k → Word m) : Net n (r*m) :=
  .seq (.wires fun u => ports (block u) (offset u))
    (.ofDNF (SharedDNF.Embedding.circuit r (fun v _ => f v)))

theorem lookup_eval (ports : Fin r → Fin k → Fin n) (f : Word k → Word m) (x : Word n)
    (i : Fin r) : token ((lookup ports f).eval x) i = f (x ∘ ports i) := by
  funext b
  simp only [lookup, eval, token, ofDNF_correct, SharedDNF.Embedding.eval_position]
  apply congrFun (congrArg f ?_) b
  funext j
  simp [token]

theorem lookup_cost (ports : Fin r → Fin k → Fin n) (f : Word k → Word m) :
    (lookup ports f).depth = 3 ∧ (lookup ports f).size = r*(k+2^k+m) := by
  simp [lookup, depth, size, ofDNF_depth, ofDNF_size, SharedDNF.Embedding.circuit_size]

/-- A family of different circuits evaluated on the same input, one result block per member. -/
def bundle : {r : Nat} → (Fin r → Net n m) → Net n (r*m)
  | 0, _ => .wires fun u => False.elim (by have := u.isLt; simp at this)
  | k+1, f => .seq (.fork (f 0) (bundle (fun i => f i.succ))) (.wires fun u =>
    Fin.cases (motive := fun _ => Fin (m+k*m)) (Fin.castAdd (k*m) (offset u))
      (fun j => Fin.natAdd m (address j (offset u))) (block u))

theorem bundle_eval (f : Fin r → Net n m) (x : Word n) (i : Fin r) :
    token ((bundle f).eval x) i = (f i).eval x := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    funext b
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [bundle, eval, token, Function.comp_apply, SharedDNF.Embedding.block_address,
        SharedDNF.Embedding.offset_address, Fin.cases_zero, Fin.addCases_left]
    · simpa only [bundle, eval, token, Function.comp_apply, SharedDNF.Embedding.block_address,
        SharedDNF.Embedding.offset_address, Fin.cases_succ, Fin.addCases_right]
        using congrFun (ih (fun j => f j.succ) j) b

theorem bundle_cost (f : Fin r → Net n m) (hs : ∀ i, (f i).size ≤ S) (hd : ∀ i, (f i).depth ≤ D) :
    (bundle f).size ≤ r*S ∧ (bundle f).depth ≤ D := by
  induction r with
  | zero => simp [bundle, size, depth]
  | succ r ih =>
    have tail := ih (fun i => f i.succ) (fun i => hs i.succ) (fun i => hd i.succ)
    have headSize := hs 0
    have headDepth := hd 0
    simp only [bundle, size, depth, Nat.add_zero, Nat.succ_mul]
    constructor <;> omega

end Threshold.Net
