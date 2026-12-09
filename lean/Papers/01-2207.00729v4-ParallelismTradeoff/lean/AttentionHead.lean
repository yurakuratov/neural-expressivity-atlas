import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AttentionNormalization

/-! Definition 8. The paper bounds division and multiplication by their
operand and result widths. Their total finite-precision implementations are
parameters, including the convention for division by zero. -/
namespace SharedDNF.AttentionHead
open Threshold (Net)
open Embedding (address block offset token)
open AttentionNormalization (rowSums scoreRow)
open FloatAccumulator (width pack)

structure Arithmetic (p : Nat) where
  divide : Word p → Word p → Word p
  multiply : Word p → Word p → Word p

abbrev Score (p : Nat) := Word p → Word p → Word p

def normalizer (score : Score (width s)) (h : Word (n*width s)) (i : Fin n) :=
  pack s (FloatSumCircuit.sumSpec (scoreRow score h i))

def weightedRow (op : Arithmetic (width s)) (score : Score (width s))
    (h : Word (n*width s)) (i : Fin n) : Word (n*width s) := fun u =>
  let v := token h (block u)
  op.multiply (op.divide (score (token h i) v) (normalizer score h i)) v (offset u)

def headValue (op : Arithmetic (width s)) (score : Score (width s))
    (h : Word (n*width s)) (i : Fin n) := pack s (FloatSumCircuit.sumSpec (weightedRow op score h i))

private def join (x : Word a) (y : Word b) : Word (a+b) := fun i => Fin.addCases x y i

/-- Keep the input states and score matrix available while computing normalizers. -/
def context (n s : Nat) (score : Score (width s)) :=
  let p := width s
  let scores := Net.ofDNF (AttentionScores.circuit n score)
  let sum := Net.seq (.wires (Fin.natAdd (n*p))) (rowSums n s)
  Net.seq (.fork (.wires id) scores) (.fork (.wires id) sum)

def weightPorts (n p : Nat) (pair : Fin (n*n)) (arg : Fin (p+(p+p))) :
    Fin (((n*p)+(n*n)*p)+(n*p)) :=
  let states := n*p
  let scores := (n*n)*p
  Fin.addCases (motive := fun _ => Fin ((states+scores)+states))
    (fun b => Fin.castAdd states (Fin.natAdd states (address pair b)))
    (fun rest => Fin.addCases
      (fun b => Fin.natAdd (states+scores) (address (block pair) b))
      (fun b => Fin.castAdd states (Fin.castAdd scores (address (offset pair) b))) rest) arg

def weight (op : Arithmetic p) (args : Word (p+(p+p))) : Word p :=
  let a := fun b => args (Fin.castAdd (p+p) b)
  let z := fun b => args (Fin.natAdd p (Fin.castAdd p b))
  let v := fun b => args (Fin.natAdd p (Fin.natAdd p b))
  op.multiply (op.divide a z) v

def circuit (n s : Nat) (op : Arithmetic (width s)) (score : Score (width s)) :=
  Net.seq (context n s score) (.seq (.lookup (weightPorts n (width s)) (weight op)) (rowSums n s))

theorem correct (op : Arithmetic (width s)) (score : Score (width s)) (h : Word (n*width s))
    (i : Fin n) : token ((circuit n s op score).eval h) i = headValue op score h i := by
  let matrix := (AttentionScores.circuit n score).eval h
  let zs := (rowSums n s).eval matrix
  let ctx := join (join h matrix) zs
  have hc : (context n s score).eval h = ctx := by
    simp only [context, Net.eval, Net.ofDNF_correct]
    change join (join h matrix) ((rowSums n s).eval (join h matrix ∘ Fin.natAdd _)) = ctx
    have pick : join h matrix ∘ Fin.natAdd (n*width s) = matrix := by funext b; simp [join]
    rw [pick]
  have hn (t : Fin n) : token zs t = normalizer score h t := by
    simpa only [AttentionNormalization.circuit, Net.eval, Net.ofDNF_correct, normalizer, zs,
      matrix] using AttentionNormalization.correct score h t
  have hm (i j : Fin n) : token matrix (address i j) = score (token h i) (token h j) :=
    funext fun b => AttentionScores.eval_score score h i j b
  simp only [circuit, Net.eval, hc, AttentionNormalization.rowSums_eval, headValue]
  apply congrArg (fun r => pack s (FloatSumCircuit.sumSpec r))
  funext u
  let j := block u
  change token ((Net.lookup (weightPorts n (width s)) (weight op)).eval ctx) (address i j) (offset u) = _
  rw [Net.lookup_eval]
  simp only [weight, Function.comp_apply, weightPorts, Fin.addCases_left, Fin.addCases_right,
    Embedding.block_address, Embedding.offset_address, ctx, join]
  change op.multiply (op.divide (token matrix (address i j)) (token zs i)) (token h j) (offset u) = _
  rw [hm, hn]
  rfl

theorem cost (op : Arithmetic (width s)) (score : Score (width s)) (n : Nat) :
    let p := width s
    let sum := FloatSumCircuit.circuit n s
    (circuit n s op score).depth = 6 + 2*sum.depth ∧
    (circuit n s op score).size =
      (AttentionScores.circuit n score).size + (n*n) * ((p+(p+p)) + 2^(p+(p+p)) + p) + 2*(n*sum.size) := by
  simp only [circuit, context, Net.depth, Net.size, Net.ofDNF_depth, Net.ofDNF_size,
    (Net.lookup_cost ..).1, (Net.lookup_cost ..).2, (AttentionNormalization.rowSums_cost ..).1,
    (AttentionNormalization.rowSums_cost ..).2, Nat.zero_add, Nat.zero_max]
  constructor <;> omega

#print axioms correct
#print axioms cost
end SharedDNF.AttentionHead
