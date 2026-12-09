import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixAttentionRouting

/-! The token-local information for one node consists of a unique descriptor
and one source per incoming wire. The assignment suffix supplies input values. -/
namespace Threshold.Prefix.Routing
open SharedDNF (Word)

def gateCode (d : Direction) (k : Nat) := 4*k + match d with | .atLeast => 2 | .atMost => 3
inductive Event where
  | rule (value : Nat)
  | source (index : Nat)
  deriving DecidableEq, Repr

def atNode (j : Nat) : Role → Option Event
  | .gate i dir k => if i=j then some (.rule (gateCode dir k)) else none
  | .wire i s => if i=j then some (.source s) else none
  | .assignment i b => if i=j then some (.rule b.toNat) else none
  | _ => none

def descriptor (x : Word n) : Node n g → Nat
  | .input j => (x j).toNat
  | .gate a => gateCode a.direction a.cutoff

def addresses : Node n g → List Nat
  | .input _ => []
  | .gate a => a.inputs.map Fin.val

private theorem gate_events (a : Gate g) (i j : Nat) :
    (gateRoles i a).filterMap (atNode j) =
      if i=j then .rule (gateCode a.direction a.cutoff)::a.inputs.map (fun s => .source s.val) else [] := by
  have wires (xs : List (Fin g)) :
      (xs.flatMap (fun z => Role.wire i z.val :: List.replicate z.val .skip)).filterMap (atNode j)=
        if i=j then xs.map (fun s => Event.source s.val) else [] := by
    induction xs with
    | nil => simp
    | cons z xs ih =>
      by_cases eq : i=j <;> simp only [List.flatMap_cons,List.filterMap_append,ih,List.filterMap_cons,
        List.filterMap_replicate,atNode,eq,ite_true,ite_false] <;> simp <;> simpa [eq] using ih
  simp only [gateRoles,List.cons_append,List.filterMap_cons,List.filterMap_append,wires]
  by_cases eq : i=j <;> simp [atNode,eq]

private def inputValue (x : Word n) (j : Nat) := if h : j<n then x ⟨j,h⟩ else false

private theorem assigned_events (x : Word n) (j : Nat) :
    (assigned x).filterMap (atNode j)=if h : j<n then [.rule (x ⟨j,h⟩).toNat] else [] := by
  let f := fun i => Role.assignment i (inputValue x i)
  have eq : assigned x=(List.range n).map f := by
    apply List.ext_getElem
    · simp [assigned]
    · intro i hl hr; have hi : i<n := by simpa [assigned] using hl
      simp [assigned,f,inputValue,hi]
  have take (k : Nat) : ((List.range k).map f).filterMap (atNode j) =
      if j<k then [Event.rule (inputValue x j).toNat] else [] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.filterMap_append,ih]
      by_cases eq : k=j
      · subst k; simp [f,atNode]
      · have less : j<k+1 ↔ j<k := by omega
        simp [f,atNode,eq,less]
  rw [eq,take]; split <;> simp_all [inputValue]

private theorem beyond (c : Circuit n g) (h : g≤j) :
    (roles c).filterMap (atNode j)=[] := by
  induction c with
  | inputs => simp [roles,List.filterMap_map,Function.comp_def,atNode]
  | snoc c a legal ih =>
    rw [roles,List.filterMap_append,ih (by omega),gate_events,ite_eq_right (by omega)]; rfl

theorem node_events (c : Circuit n g) (x : Word n) (j : Fin g) :
    ((roles c++assigned x).filterMap (atNode j.val)) =
      Event.rule (descriptor x (node c j)) :: (addresses (node c j)).map Event.source := by
  induction c with
  | inputs =>
    simp [List.filterMap_append,roles,List.filterMap_map,Function.comp_def,atNode,assigned_events,
      j.isLt,node,descriptor,addresses]
  | @snoc k c gate legal ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have ng := inputs_le_nodes c
      simp [roles,List.filterMap_append,beyond c (j:=k) (Nat.le_refl k),assigned_events,
        gate_events,node,appendValue,descriptor,addresses,widen,Function.comp_def,Nat.not_lt.mpr ng]
    · have prev := ih i
      simp only [List.filterMap_append] at prev
      rw [roles,List.filterMap_append,List.filterMap_append,gate_events,ite_eq_right
        (show k≠i.castSucc.val by have := i.isLt; change k≠i.val; omega),List.append_nil]
      rw [show i.castSucc.val=i.val from rfl,prev]
      simp only [node,appendValue,Fin.lastCases_castSucc]
      cases node c i <;> simp [descriptor,addresses,liftNode,widen,Function.comp_def]

theorem node_count (c : Circuit n g) (x : Word n) :
    (cvp c x).countP isNode=g := by
  have lhs := (code_props c).1
  rw [cvp,List.countP_append,lhs]
  have eq : (assignment x).countP isNode=0 := by
    apply List.countP_eq_zero.mpr
    intro a mem; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    cases x i <;> decide
  omega

end Threshold.Prefix.Routing
