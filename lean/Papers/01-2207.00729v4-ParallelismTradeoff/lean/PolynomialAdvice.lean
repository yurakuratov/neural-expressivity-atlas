import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdviceLocalProgram

/-! Section 7.2. Binary advice for simple threshold DAGs. The transformer
is shared by all families at a fixed depth. This construction uses general
binary similarity (§4); it does not require parsing the §7 prefix language. -/
namespace Threshold.Prefix.AdviceGrid
open SharedDNF (Word)
open FloatAddition (GridFloat signedLimit)
open SharedDNF.UniformDNF.Controller.CounterMachine

def FitsFormat (b : Nat) (f : GridFloat) : Prop :=
  f.mantissa.natAbs≤signedLimit (b+2) ∧ f.exponentOffset≤2*signedLimit (b+2)

theorem normalizer_fits (b : Nat) (xs : List α) (s : α → Bool) :
    FitsFormat b (normalizer b xs s) :=
  FloatAddition.truncate_fits (by omega) _

theorem head_fits (b : Nat) (xs : List α) (s v : α → Bool) :
    FitsFormat b (normalizedHead b xs s v) :=
  FloatAddition.truncate_fits (by omega) _

theorem weight_fits (b m : Nat) (v : Bool) : FitsFormat b (roundedBit b m v) := by
  obtain ⟨hm,he⟩ := roundedBit_fits b m v
  exact ⟨hm,by omega⟩

theorem denominator_fits (N : Nat) (xs : List α) (s : α → Bool) (len : xs.length=N) :
    whole (bits N) (normalizer (bits N) xs s)≤signedLimit (bits N+2) := by
  have fit : xs.length<2^(bits N) := len ▸ Nat.lt_log2_self
  rw [normalizer_correct xs s fit]
  have lim := (roundedBit_fits (bits N) 1 true).1
  simp only [roundedBit,ite_true,Nat.div_one,Int.natAbs_natCast] at lim
  exact Nat.le_trans List.countP_le_length (Nat.le_trans (Nat.le_of_lt fit) lim)

/-- Precision metadata grows linearly as a natural value and therefore
takes logarithmically many binary digits. -/
theorem field_limit (N : Nat) : signedLimit (bits N+2)≤4*(N+1) := by
  have b : 2^N.log2≤N+1 := by
    by_cases eq : N=0
    · simp [eq]
    · exact Nat.le_succ_of_le (Nat.log2_self_le eq)
  simp only [signedLimit,bits,show N.log2+1+2-1=N.log2+1+1 by omega,Nat.pow_succ]; omega

theorem positions_fit (w : List Bool) (d : Nat) :
    ∀ t ∈ transform d w, t.position<w.length := by
  intro t member
  rw [transform_states] at member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
  exact List.mem_range.mp hj

namespace Local
/-- Applicability of a local invocation at a length. For the rounding
operation the first float is the normalizer, whose integer value is bounded. -/
structure ValidFields (N : Nat) (op : FieldOp) (a : Fields) : Prop where
  precision : a.precision=bits N
  query : a.query.position≤N
  key : a.key.position≤N
  first : FitsFormat a.precision a.first
  second : FitsFormat a.precision a.second
  denominator : op=.weightMagnitude → whole a.precision a.first≤signedLimit (a.precision+2)

/-- Every local score and activation at a query and key can use the two
actual head results as its float arguments, including on malformed advice. -/
theorem activation_fields (L : TwoHeadLayer) (xs : List TokenState) (q k : TokenState)
    (qpos : q.position≤xs.length) (kpos : k.position≤xs.length) (ordinary : op≠.weightMagnitude) :
    ValidFields xs.length op ⟨q,k,L.first.eval (bits xs.length) xs q,
      L.second.eval (bits xs.length) xs q,bits xs.length⟩ :=
  ⟨rfl,qpos,kpos,head_fits ..,head_fits ..,fun h => (ordinary h).elim⟩

/-- A contribution uses the head's actual score, projected bit and summed
normalizer. Its magnitude program therefore always satisfies its domain bound. -/
theorem contribution_fields (H : BitHead) (xs : List TokenState) (q k : TokenState)
    (qpos : q.position≤xs.length) (kpos : k.position≤xs.length) :
    ValidFields xs.length .weightMagnitude ⟨{q with signal := H.score q k},
      {k with signal := H.value k},normalizer (bits xs.length) xs (H.score q),
      H.eval (bits xs.length) xs q,bits xs.length⟩ :=
  ⟨rfl,qpos,kpos,normalizer_fits ..,head_fits ..,fun _ => denominator_fits _ _ _ rfl⟩

theorem fields_bounded (ok : ValidFields N op a) (j : Fin 14) :
    a.read j≤16*(N+1) := by
  have lim : signedLimit (a.precision+2)≤4*(N+1) := ok.precision ▸ field_limit N
  have p : a.precision≤N+1 := ok.precision ▸ Nat.succ_le_succ (Nat.log2_le_self N)
  have ⟨m₁,e₁⟩ := ok.first
  have ⟨m₂,e₂⟩ := ok.second
  have q := ok.query
  have k := ok.key
  have small (b : Bool) := b.toNat_le
  let fields := [a.query.position,a.key.position,a.query.symbol.toNat,(decide (a.first.mantissa<0)).toNat,
    a.first.mantissa.natAbs,a.first.exponentOffset,(decide (a.second.mantissa<0)).toNat,
    a.second.mantissa.natAbs,a.second.exponentOffset,a.key.symbol.toNat,a.key.signal.toNat,
    a.query.signal.toNat,a.precision,signedLimit (a.precision+2)]
  have idx : j.val<fields.length := j.isLt
  change fields[j.val]!≤_
  rw [getElem!_pos fields j.val idx]
  have member := List.getElem_mem idx
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    first | (apply Nat.le_trans (small _); omega) | omega

/-- One fixed binary work-tape machine for this operation. Inputs and the
result are binary numeric fields; every tape head stays within the bound. -/
def ComputesField (op : FieldOp) (K : Nat) :=
  let e := formula op
  let p := (code e).block
  let entry := (p.asm Fin.succ (0 : Fin (p.size+1))).entry
  ∀ N a, ValidFields N op a →
    ∃ out : Data (registers e), out.regs (result e)=meaning a op ∧
      Steps (physicalStep p.program) (Within (K*(N.log2+2)))
        (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store (initial e a.read)).atPC entry)) []
        (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store out).atPC 0)) ∧
      physicalStep p.program (SharedDNF.UniformDNF.Controller.CounterMachine.encode ((Assign.store out).atPC 0))=none

theorem field_machine (op : FieldOp) : ∃ K, ComputesField op K := by
  obtain ⟨A,machine⟩ := binary_program (formula op)
  have poly : Polynomial (fun N => 16*(N+1)) := .times (.constant 16) (.plus .variable (.constant 1))
  obtain ⟨B,bound⟩ := poly.log_bound
  refine ⟨A*(B+1),?_⟩
  intro N a ok
  obtain ⟨out,value,trace,halt⟩ := machine (16*(N+1)) a.read (fields_bounded ok)
  refine ⟨out,value.trans (formula_correct op a ok.denominator),trace.mono ?_,halt⟩
  intro s hs j
  have fit : (16*(N+1)).log2+2≤(B+1)*(N.log2+2) := by
    have := bound N
    rw [Nat.add_mul,Nat.one_mul]; omega
  exact Nat.le_trans (hs j) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left A fit)

/-- All operations use the same space constant. There are four similarity
windows and a fixed finite list of remaining field operations. -/
theorem uniform_machines : ∃ K, ∀ op, ComputesField op K := by
  let cost := fun op => Classical.choose (field_machine op)
  let ops : List FieldOp := [.position,.symbol,.zero,.stateValue,.inputValue,.score .node,
    .score .input,.score .hits,.score .cutoff,.gather,.compare,.weightMagnitude,.weightOffset,.integerOffset]
  let K := (ops.map cost).foldr max 0
  refine ⟨K,?_⟩
  intro op
  have mem : op ∈ ops := by
    cases op with
    | score w => cases w <;> simp [ops]
    | _ => simp [ops]
  have top : cost op≤K := level_ge _ (List.mem_map_of_mem (f:=cost) mem)
  intro N a ok
  obtain ⟨out,value,trace,halt⟩ := Classical.choose_spec (field_machine op) N a ok
  exact ⟨out,value,trace.mono (fun _ hs j => Nat.le_trans (hs j) (Nat.mul_le_mul_right _ top)),halt⟩

end Local

/-- Corollary 3.2 in the signed-magnitude model with binary similarity and
Boolean value coordinates. The depth bound, local machines, advice length
and computed answer all refer to the fixed evaluator above. -/
theorem corollary_three_two {g P : Nat → Nat} (family : ∀ n, Circuit n (g n+1))
    (depth : ∀ n, levels (family n) (Fin.last (g n))≤d)
    (simple : ∀ n, Simple (family n)) (poly : Polynomial P) (size : ∀ n, g n+1-n≤P n) :
    (layers (d+1)).length=2*(d+1) ∧
    (∃ K, ∀ op, Local.ComputesField op K) ∧
    ∃ a : Nat → List Bool, (∃ Q, Polynomial Q ∧ ∀ n, (a n).length≤Q n) ∧
      ∀ n (x : Word n), classify (d+1) (List.ofFn x ++ a n)=eval (family n) x (Fin.last (g n)) :=
  ⟨layer_count _,Local.uniform_machines,transformer_advice family depth simple poly size⟩

#print axioms denominator_fits
#print axioms Local.field_machine
#print axioms corollary_three_two
end Threshold.Prefix.AdviceGrid
