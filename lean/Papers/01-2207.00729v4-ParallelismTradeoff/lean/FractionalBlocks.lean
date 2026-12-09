import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FractionalPooling

/-! A single OR gate reads offset two of each eight-bit block. A local
replacement changes its answer while preserving each symbol's count,
position sum and two extreme positions in the entire serialization. -/
namespace Threshold.FractionalAttention.Profile.Blocks
open Prefix

def base : List Token := [.zero,.one,.zero,.one,.one,.zero,.zero,.one]
def flip : List Token := [.zero,.one,.one,.zero,.zero,.one,.zero,.one]

private theorem cons_stats (x : Nat) (xs ys : List Nat) (h : stats xs=stats ys) :
    stats (x::xs)=stats (x::ys) := by
  have a := congrArg Stats.first h
  have b := congrArg Stats.last h
  have c := congrArg Stats.count h
  have d := congrArg Stats.total h
  simp only [stats] at a b c d
  simp [stats,List.min?_cons,List.max?_cons,a,b,c,d]

private theorem block_stats (s : Token) (i : Nat) (post : List Token) :
    stats (sitesFrom s i (base++post))=stats (sitesFrom s i (flip++post)) := by
  let tail := sitesFrom s (i+8) post
  have zero : sitesFrom .zero i (base++post) = i::(i+2)::(i+5)::(i+6)::sitesFrom .zero (i+8) post := rfl
  have zero' : sitesFrom .zero i (flip++post) = i::(i+3)::(i+4)::(i+6)::sitesFrom .zero (i+8) post := rfl
  have one : sitesFrom .one i (base++post) = (i+1)::(i+3)::(i+4)::(i+7)::sitesFrom .one (i+8) post := rfl
  have one' : sitesFrom .one i (flip++post) = (i+1)::(i+2)::(i+5)::(i+7)::sitesFrom .one (i+8) post := rfl
  have mixed (a b c d e z : Nat) (xs : List Nat)
      (ha : a≤b ∧ a≤c ∧ a≤d ∧ a≤e) (hz : b≤z ∧ c≤z ∧ d≤z ∧ e≤z)
      (total : b+c=d+e) : stats (a::b::c::z::xs)=stats (a::d::e::z::xs) := by
    cases h : xs.min? <;> cases g : xs.max? <;>
      simp [stats,List.min?_cons,List.max?_cons,h,g,Option.elim] <;> omega
  cases s with
  | zero => rw [zero,zero']; apply mixed <;> omega
  | one => rw [one,one']; apply mixed <;> omega
  | dir d => cases d <;> rfl
  | _ => rfl

theorem same_in_context (pre post : List Token) : Same (pre++base++post) (pre++flip++post) := by
  intro s
  suffices h : ∀ i, stats (sitesFrom s i (pre++base++post))=stats (sitesFrom s i (pre++flip++post)) from h 1
  induction pre with
  | nil => exact fun i => block_stats s i post
  | cons t pre ih =>
    intro i
    by_cases eq : t=s <;> simp only [List.cons_append,sitesFrom,eq,ite_true,ite_false]
    · exact cons_stats _ _ _ (ih _)
    · exact ih _

def repeats : Nat → List Token
  | 0 => []
  | n+1 => base++repeats n

theorem repeats_length (n : Nat) : (repeats n).length=8*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeats,List.length_append,ih,Nat.mul_succ]; change 8+_= _; omega

theorem repeats_add (n m : Nat) : repeats (n+m)=repeats n++repeats m := by
  induction n with
  | zero => simp [repeats]
  | succ n ih => simp only [Nat.succ_add,repeats,ih,List.append_assoc]

theorem split_repeats (lt : j<n) : repeats n=repeats j++base++repeats (n-j-1) := by
  conv => lhs; rw [show n=j+((n-j-1)+1) by omega,repeats_add]
  simp [repeats,List.append_assoc]

def port (j : Fin n) : Fin (8*n) :=
  ⟨8*j.val+2,by have h := Nat.mul_le_mul_left 8 (show j.val+1≤n from j.isLt); omega⟩

def circuit (n : Nat) (pos : 0<n) : Circuit (8*n) (8*n+1) :=
  Circuit.inputs.snoc ⟨.atLeast,1,(List.finRange n).map port⟩ (by simp; omega)

theorem distinct_ports (n : Nat) : ((List.finRange n).map port).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ ij eq
  have same := congrArg Fin.val eq
  simp only [List.getElem_map,List.getElem_finRange,port] at same
  change 8*i+2=8*j+2 at same
  omega

def bits (ts : List Token) (width : Nat) : SharedDNF.Word width :=
  fun i => ts[i.val]? == some .one

private def Binary (ts : List Token) := ∀ t∈ts,t=Token.one ∨ t=.zero

private theorem repeats_binary (n : Nat) : Binary (repeats n) := by
  induction n with
  | zero => simp [repeats,Binary]
  | succ n ih =>
    intro t mem
    rcases List.mem_append.mp mem with h|h
    · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h <;> simp [h]
    · exact ih t h

private theorem assignment_bits (ts : List Token) (len : ts.length=m) (binary : Binary ts) :
    assignment (bits ts m)=ts := by
  apply List.ext_getElem
  · simp [assignment,len]
  · intro i hi hj
    have b := binary _ (List.getElem_mem hj)
    simp only [assignment,List.getElem_ofFn,bits,List.getElem?_eq_getElem hj]
    rcases b with e|e <;> simp [e]

def variant (n j : Nat) := repeats j++flip++repeats (n-j-1)

theorem variant_length (lt : j<n) : (variant n j).length=8*n := by
  simp only [variant,List.length_append,repeats_length,show flip.length=8 by rfl]; omega

private theorem variant_binary (n j : Nat) : Binary (variant n j) := by
  intro t mem
  rcases List.mem_append.mp mem with h|h
  · rcases List.mem_append.mp h with h|h
    · exact repeats_binary _ t h
    · simp only [flip,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h <;> simp [h]
  · exact repeats_binary _ t h

theorem serialized_base (pos : 0<n) :
    cvp (circuit n pos) (bits (repeats n) (8*n))=encode (circuit n pos)++repeats n := by
  rw [cvp,assignment_bits _ (repeats_length _) (repeats_binary _)]

theorem serialized_variant (lt : j<n) (pos : 0<n) :
    cvp (circuit n pos) (bits (variant n j) (8*n))=encode (circuit n pos)++variant n j := by
  rw [cvp,assignment_bits _ (variant_length lt) (variant_binary n j)]

private theorem at_port (ts post : List Token) (k : Nat) :
    (repeats k++ts++post)[8*k+2]?=(ts++post)[2]? := by
  rw [List.append_assoc,List.getElem?_append_right (by rw [repeats_length]; omega),repeats_length]
  rw [show 8*k+2-8*k=2 by omega]

theorem answers (pos : 0<n) (lt : j<n) :
    levels (circuit n pos) (Fin.last (8*n))=1 ∧
    eval (circuit n pos) (bits (repeats n) (8*n)) (Fin.last (8*n))=false ∧
    eval (circuit n pos) (bits (variant n j) (8*n)) (Fin.last (8*n))=true := by
  simp only [circuit,levels,eval,appendValue,Fin.lastCases_last]
  constructor
  · unfold GateLevel
    simp only [List.map_map,Function.comp_def,List.map_const',List.length_finRange]
    clear pos lt
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ] at *; exact ih
  have eval_or (xs : List (Fin (8*n))) (x : SharedDNF.Word (8*n)) :
      (Gate.mk .atLeast 1 xs).eval x=xs.any x := Gate.eval_orGate xs x
  rw [eval_or,eval_or]
  constructor
  · apply List.any_eq_false.mpr
    intro a mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    change ¬((repeats n)[8*k.val+2]? == some .one)=true
    rw [split_repeats k.isLt,at_port]; exact Bool.false_ne_true
  · apply List.any_eq_true.mpr
    let k : Fin n := ⟨j,lt⟩
    refine ⟨port k,List.mem_map.mpr ⟨k,List.mem_ofFn.mpr ⟨k,rfl⟩,rfl⟩,?_⟩
    change ((repeats j++flip++repeats (n-j-1))[8*j+2]? == some .one)=true
    rw [at_port]; rfl

#print axioms same_in_context
#print axioms distinct_ports
#print axioms answers
end Threshold.FractionalAttention.Profile.Blocks
