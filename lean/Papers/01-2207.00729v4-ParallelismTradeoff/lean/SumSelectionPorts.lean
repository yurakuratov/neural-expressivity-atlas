import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ContributionAddress

/-! Absolute addresses supplied to the final sign selector. Truncation
ends in consecutive output gates. The exact adder crops a wider output,
so successive copies of its sign bit have a larger stride. -/
namespace Threshold.Layout.SumSelection
open SharedDNF.Embedding (address block offset)
open FloatAccumulator (width magnitudeWidth)
open ContributionRows (positive signSpan)

private def Tail (C : Net k p) (copies : Nat) := ∀ base wire (u : Fin (copies*p)),
  output (C.parallel copies) base wire u=base+(C.parallel copies).size-copies*p+u.val

private theorem tail_bank (gs : Fin p → Gate k) (copies : Nat) : Tail (.bank gs) copies := by
  intro base wire u
  change base+u.val=base+copies*p-copies*p+u.val
  rw [Nat.add_sub_cancel]

private theorem tail_seq (a : Net k l) (b : Net l p) (tail : Tail b copies) : Tail (a.seq b) copies := by
  intro base wire u
  change output (b.parallel copies) _ _ u=base+((a.parallel copies).size+(b.parallel copies).size)-copies*p+u.val
  rw [tail,Nat.add_assoc]

private theorem adder_tail (n d k copies : Nat) : Tail (IntegerAdder.circuit n d k) copies :=
  tail_seq _ _ (tail_seq _ _ (tail_seq _ _ (tail_seq _ _ (tail_bank _ copies))))

private theorem trunc_tail (w s copies : Nat) (neg : Bool) : Tail (FloatTruncation.circuit w s neg) copies :=
  tail_seq _ _ (tail_seq _ _ (tail_bank _ copies))

/-- The untrimmed adder has w*(floor(log₂ n)+1) output gates per copy. -/
theorem exact_bit (n s w copies : Nat) (neg : Bool) (base : Nat) (wire : Fin (copies*(n*width s)) → Nat)
    (c : Fin copies) (b : Fin w) :
    let C := (FloatAccumulator.sumCircuit n s w neg).parallel copies
    let stride := w*(n.log2+1)
    output C base wire (address c b)=base+C.size-copies*stride+(stride*c.val+b.val) := by
  let k := n.log2+1
  let A := IntegerAdder.circuit n w k
  let trim (b : Fin w) : Fin (w*k) := ⟨b.val,Nat.lt_of_lt_of_le b.isLt (Nat.le_mul_of_pos_right w (Nat.zero_lt_succ _))⟩
  let L := ContributionRows.lookup n s w neg
  let zero : Net (n*w) 1 := .bank fun _ => Gate.orGate []
  let pad : Fin (n*(w*k)) → Fin (n*w+1) := fun u =>
    if h : (offset u).val<w then Fin.castAdd 1 (address (block u) ⟨(offset u).val,h⟩) else Fin.natAdd (n*w) 0
  let front := ((Net.wires id).fork zero).parallel copies
  let padding := (Net.wires pad).parallel copies
  let l := L.parallel copies
  let wide := A.parallel copies
  let start := base+l.size+front.size+padding.size
  let source := output padding (base+l.size+front.size) (output front (base+l.size) (output l base wire))
  change output wide start source (address (block (address c b)) (trim (offset (address c b)))) =
    base+(l.size+(front.size+(padding.size+(wide.size+0))))-copies*(w*k)+((w*k)*c.val+b.val)
  rw [SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address,adder_tail n w k copies]
  simp only [start,Nat.add_zero,Nat.add_assoc,address,trim]; rfl

def negative (n s : Nat) :=
  let w := magnitudeWidth n s+1
  (FloatAccumulator.sumCircuit n s w true).seq (FloatTruncation.circuit w s true)

def branches (n s : Nat) := (positive n s).fork (negative n s)

theorem branch_sizes (n s : Nat) : (negative n s).size=(positive n s).size := by
  simp only [negative,positive,Net.size,FloatAccumulator.sumCircuit,Net.ofDNF_size,
    SharedDNF.Embedding.circuit_size,(FloatTruncation.circuit_cost ..).2,Nat.zero_add]

def truncSize (w p : Nat) := w+w+p*w+p

def signAddress (n s base copy : Nat) :=
  let w := magnitudeWidth n s+1
  let stride := w*(n.log2+1)
  base+signSpan n s - n*truncSize w (width s) - n*stride + (stride*copy+(w-1))

def magnitudeAddress (neg : Bool) (n s base copy bit : Nat) :=
  let mid := base+signSpan n s
  (if neg then mid+signSpan n s else mid)-n*width s+(width s*copy+bit)

theorem branches_size (n s : Nat) : ((branches n s).parallel n).size=signSpan n s+signSpan n s := by
  rw [(Net.parallel_cost ..).1]
  simp only [branches,Net.size,branch_sizes,Nat.mul_add,signSpan]

def signPort (p : Nat) : Fin ((1+p)+p) := Fin.castAdd p (Fin.castAdd p (0 : Fin 1))
def magnitudePort (neg : Bool) (b : Fin p) : Fin ((1+p)+p) :=
  if neg then Fin.natAdd (1+p) b else Fin.castAdd p (Fin.natAdd 1 b)

theorem sign_port (n s base : Nat) (wire : Fin (n*(n*width s)) → Nat) (c : Fin n) :
    output ((branches n s).parallel n) base wire (address c (signPort (width s)))=signAddress n s base c.val := by
  let w := magnitudeWidth n s+1
  let S := FloatAccumulator.sumCircuit n s w false
  let T := FloatTruncation.circuit w s false
  let sign : Net w 1 := .wires fun _ => Fin.last (magnitudeWidth n s)
  unfold branches signPort
  rw [parallel_fork_left]
  change output ((sign.fork T).parallel n) (base+(S.parallel n).size) (output (S.parallel n) base wire) _=_
  rw [parallel_fork_left]
  change output (S.parallel n) base wire (address (block (address c (0 : Fin 1))) (Fin.last (magnitudeWidth n s)))=_
  rw [SharedDNF.Embedding.block_address,exact_bit,(Net.parallel_cost ..).1]
  have endPos : signSpan n s=n*S.size+n*truncSize w (width s) := by
    simp only [signSpan,positive,Net.size,(FloatTruncation.circuit_cost ..).2,Nat.zero_add,Nat.mul_add,truncSize,w,S]
  simp only [signAddress,endPos,←Nat.add_assoc,Nat.add_sub_cancel,Fin.val_last,w,Nat.add_sub_cancel]; rfl

theorem magnitude_port (neg : Bool) (n s base : Nat) (wire : Fin (n*(n*width s)) → Nat) (c : Fin n) (b : Fin (width s)) :
    output ((branches n s).parallel n) base wire (address c (magnitudePort neg b))=magnitudeAddress neg n s base c.val b.val := by
  let w := magnitudeWidth n s+1
  let pos := positive n s
  let T := fun neg => FloatTruncation.circuit w s neg
  let S := fun neg => FloatAccumulator.sumCircuit n s w neg
  let sign : Net w 1 := .wires fun _ => Fin.last (magnitudeWidth n s)
  have endLoc (ng : Bool) : (S ng).size+(T ng).size=pos.size := by
    cases ng
    · simp only [S,T,pos,positive,w,Net.size,Nat.zero_add]
    · exact branch_sizes n s
  cases neg with
  | false =>
    unfold branches magnitudePort
    simp only [Bool.false_eq_true,ite_false]
    rw [parallel_fork_left]
    change output ((sign.fork (T false)).parallel n) _ _ (address c (Fin.natAdd 1 b))=_
    rw [parallel_fork_right,trunc_tail w s n false]
    simp only [(Net.parallel_cost ..).1,sign,Net.size,Nat.mul_zero,Nat.add_zero,magnitudeAddress,Bool.false_eq_true,ite_false,
      signSpan,address,←Nat.mul_add,Nat.add_assoc]
    rw [show (positive n s).size=(S false).size+(T false).size from (endLoc false).symm]
  | true =>
    unfold branches magnitudePort
    simp only [ite_true]
    rw [parallel_fork_right]
    let start := base+(pos.parallel n).size
    change output ((T true).parallel n) (start+((S true).parallel n).size) (output ((S true).parallel n) start wire) (address c b)=_
    rw [trunc_tail w s n true]
    simp only [start,(Net.parallel_cost ..).1,magnitudeAddress,ite_true,signSpan,address,←Nat.mul_add,Nat.add_assoc]
    rw [show (S true).size+(FloatTruncation.circuit w s true).size=pos.size from endLoc true]
end Threshold.Layout.SumSelection
