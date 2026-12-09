import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FullTransformerFamily

/-! Standalone summation, indexed by a length bound n. The input has k
summands. Each row of a parallel bank receives those k words followed
by zeros. The first result is exposed. Its gate addresses agree with
the normalizer in a fixed one-head layout, so the arithmetic reader
can be reused directly. -/
namespace Threshold.Layout.StandaloneSum
open SharedDNF (Word)
open SharedDNF.Embedding (offset address token)
open FloatAccumulator (width)
open Dimensions (Formula fields)
open ScoreWires (WidthRule)

def origin (n p : Nat) := 1+n*(1+p)+Weight.scoreSize n p
def filler (n k p : Nat) := origin n p-(k*p+1+n*(n*p))

theorem aligned (h : k≤n) : k*p+1+filler n k p+n*(n*p)=origin n p := by
  have inputs := Nat.mul_le_mul_right p h
  have room := Nat.mul_le_mul_left (n*n) (Nat.le_add_left ((p+p)+2^(p+p)) p)
  simp only [filler,origin,Weight.scoreSize,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at *
  omega

def padded (x : Word (k*p)) (i : Fin (n*p)) := if h : i.val<k*p then x ⟨i.val,h⟩ else false

def copyGate (k p : Nat) (i : Fin (n*(n*p))) : Gate (k*p) :=
  if h : (offset i).val<k*p then Gate.andGate [⟨(offset i).val,h⟩] else Gate.orGate []

def inputBank (n k p : Nat) : Net (k*p) (n*(n*p)) :=
  let padding : Net (k*p) (filler n k p) := .bank fun _ => Gate.andGate []
  let copies : Net (k*p) (n*(n*p)) := .bank (copyGate k p)
  .seq (.fork padding copies) (.wires (Fin.natAdd (filler n k p)))

private theorem inputBank_eval (x : Word (k*p)) (i : Fin (n*(n*p))) :
    (inputBank n k p).eval x i=padded x (offset i) := by
  simp only [inputBank,Net.eval,Function.comp_apply,Fin.addCases_right]
  unfold copyGate padded
  split <;> simp [Gate.eval_andGate,Gate.eval_orGate]

def positive (n k s : Nat) (h : 0<n) : Net (k*width s) (width s) :=
  let first : Fin n := ⟨0,h⟩
  .seq ((inputBank n k (width s)).seq (SumBank.Bank n s)) (.wires (address first))

/-- The empty list is truncated and packed by the same rules as every
other sum. Its exponent field need not consist of zero bits. -/
def emptyBit (s : Nat) := FloatAccumulator.pack s (FloatAddition.iteratedSum (s+1) (FloatAccumulator.limit s) [])
def circuit (n k s : Nat) : Net (k*width s) (width s) :=
  if h : 0<n then positive n k s h else .bank fun b => if emptyBit s b then Gate.andGate [] else Gate.orGate []

private theorem zero_encoded (s : Nat) : FloatAccumulator.encoded (s := s) (fun _ => false)=0 := by
  have zero : BinaryWord.value (fun _ : Fin s => false)=0 := by
    have eq : (fun _ : Fin s => false)=BinaryWord.bits s 0 := by funext i; simp [BinaryWord.bits]
    rw [eq,BinaryWord.value_bits]; simp
  simp [FloatAccumulator.encoded,FloatAccumulator.unpack,FloatAccumulator.field,FloatAddition.encode,zero]

private theorem sum_take_zeros (v : Fin k → Int) (h : k≤n) :
    (List.ofFn (fun i : Fin n => if h : i.val<k then v ⟨i.val,h⟩ else 0)).sum=(List.ofFn v).sum := by
  have rows : (List.ofFn (fun i : Fin n => if h : i.val<k then v ⟨i.val,h⟩ else 0)) =
      List.ofFn v ++ List.replicate (n-k) 0 := by
    apply List.ext_getElem (by simp; omega)
    intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_append,List.length_ofFn]
    split <;> simp_all
  rw [rows]
  have zeros (l : Nat) : (List.replicate l (0 : Int)).sum=0 := by
    induction l <;> simp_all [List.replicate_succ]
  generalize List.ofFn v = ls
  induction ls with
  | nil => simp
  | cons hd tl ih => simp only [List.cons_append,List.sum_cons,ih]

theorem padded_sum (x : Word (k*width s)) (h : k≤n) :
    FloatSumCircuit.sumSpec (padded (n := n) x)=FloatSumCircuit.sumSpec x := by
  rw [FloatSumCircuit.spec_eq, FloatSumCircuit.spec_eq]
  apply congrArg (FloatAddition.truncate (s+1) (FloatAccumulator.limit s))
  unfold FloatAccumulator.total
  let v := fun i : Fin k => FloatAccumulator.encoded (token x i)
  apply Eq.trans (b := (List.ofFn (fun i : Fin n => if hi : i.val<k then v ⟨i.val,hi⟩ else 0)).sum)
  · apply congrArg List.sum; apply congrArg List.ofFn; funext i
    change FloatAccumulator.encoded (token (padded x) i)=_
    by_cases hi : i.val<k
    · rw [dite_eq_left hi]
      apply congrArg FloatAccumulator.encoded
      funext b
      have lt := (address (⟨i.val,hi⟩ : Fin k) b).isLt
      exact dite_eq_left lt
    · rw [dite_eq_right hi,←zero_encoded s]
      apply congrArg FloatAccumulator.encoded
      funext b
      have le := Nat.mul_le_mul_left (width s) (Nat.le_of_not_lt hi)
      change (if _ : _ then _ else _)=_
      apply dite_eq_right
      change ¬width s*i.val+b.val<k*width s
      rw [Nat.mul_comm k]; omega
  · exact sum_take_zeros v h

theorem correct (x : Word (k*width s)) (h : k≤n) :
    (circuit n k s).eval x=FloatAccumulator.pack s (FloatSumCircuit.sumSpec x) := by
  unfold circuit
  split
  · rename_i pos
    let i : Fin n := ⟨0,pos⟩
    let front := (inputBank n k (width s)).eval x
    change token ((SumBank.Bank n s).eval front) i=_
    rw [Net.parallel_eval]
    have inputs : token front i=padded x := by
      funext b; exact (inputBank_eval x (address i b)).trans (congrArg (padded x) (SharedDNF.Embedding.offset_address ..))
    rw [inputs,FloatSumCircuit.correct,padded_sum x h]
  · have z : k=0 := by omega
    subst k
    funext b
    change (if emptyBit s b then _ else _ : Gate _).eval x=_
    have empty : (List.ofFn (fun i : Fin 0 => FloatAccumulator.unpack (token x i)))=[] := List.ofFn_zero
    simp only [FloatSumCircuit.sumSpec,empty]
    change _=emptyBit s b
    cases hb : emptyBit s b <;> simp []

theorem positive_size (pos : 0<n) :
    (positive n k s pos).size=filler n k (width s)+n*(n*width s)+n*(FloatSumCircuit.circuit n s).size := by
  simp [positive,inputBank,Net.size,(Net.parallel_cost ..).1,SumBank.Bank]

theorem depth (n k s : Nat) : (circuit n k s).depth≤21 := by
  unfold circuit
  split
  · simp only [positive,inputBank,Net.depth,SumBank.Bank,(Net.parallel_cost ..).2,Nat.max_self,Nat.add_zero]
    have := (FloatSumCircuit.cost n s).1
    omega
  · exact (by decide : 1≤21)

def originFormula (r : WidthRule) : Formula :=
  1+.var .length*(1+Dimensions.stateWidth r)+Regions.size r 0 (.head 0 0 .score)

theorem origin_value (r : WidthRule) : (originFormula r).value (fields n)=origin n (width (r.bits n)) := by
  simp only [originFormula,Shape.value_add,Shape.value_mul,Shape.value_var,Dimensions.stateWidth_value,
    Regions.stage_width]; rfl

#print axioms correct
#print axioms depth
end Threshold.Layout.StandaloneSum
