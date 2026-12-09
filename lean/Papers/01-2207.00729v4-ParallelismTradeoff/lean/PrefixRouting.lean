import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdRounds

/-! Recover gate addresses and unary pointers from the raw CVP string.
The assignment can start with ones, so an end-of-circuit boundary must
also terminate the final unary pointer. Positions are zero-based. -/
namespace Threshold.Prefix.Routing
open SharedDNF (Word)

inductive Role where
  | input (index : Nat)
  | gate (index : Nat) (dir : Direction) (cutoff : Nat)
  | wire (owner source : Nat)
  | assignment (index : Nat) (bit : Bool)
  | skip
  deriving DecidableEq, Repr

def isNode : Token → Bool
  | .input | .dir _ => true
  | _ => false

def ones (xs : List Token) := (xs.takeWhile (· == .one)).length

def tag (rank : Nat) (t : Token) (rest : List Token) : Role :=
  match t with
  | .input => .input rank
  | .dir dir => .gate rank dir (ones rest)
  | .arg => .wire (rank-1) (ones rest)
  | _ => .skip

/-- Independent queries to the raw tape. A prefix count supplies the node
rank. The closest following non-one (or the circuit boundary) ends the
unary field. The final suffix is indexed from the first assignment bit. -/
def route (w : List Token) (p : Nat) : Role :=
  let stop := w.length-w.count .input
  let t := w[p]?.getD .zero
  if p<stop then tag ((w.take p).countP isNode) t ((w.drop (p+1)).take (stop-(p+1)))
  else .assignment (p-stop) (t==.one)

def gateRoles (owner : Nat) (a : Gate g) : List Role :=
  .gate owner a.direction a.cutoff :: List.replicate a.inputs.length .skip ++
    a.inputs.flatMap fun j => .wire owner j.val :: List.replicate j.val .skip

def roles : Circuit n g → List Role
  | .inputs => (List.range n).map Role.input
  | @Circuit.snoc _ k c a _ => roles c ++ gateRoles k a

def assigned (x : Word n) := List.ofFn fun j => Role.assignment j.val (x j)

private def scan (rank : Nat) : List Token → List Role
  | [] => []
  | t::ts => tag rank t ts :: scan (rank+(isNode t).toNat) ts

private theorem scan_get (p rank : Nat) (xs : List Token) (h : p<xs.length) :
    (scan rank xs)[p]?=some (tag (rank+(xs.take p).countP isNode) xs[p] (xs.drop (p+1))) := by
  induction p generalizing rank xs with
  | zero =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons t ts => simp [scan]
  | succ p ih =>
    cases xs with
    | nil => simp at h
    | cons t ts =>
      have fit : p<ts.length := by simpa using h
      simp only [scan,List.getElem?_cons_succ,List.take_succ_cons,List.countP_cons,List.getElem_cons_succ,
        List.drop_succ_cons,ih _ _ fit]
      cases e : isNode t <;> simp [Nat.add_assoc,Nat.add_comm 1]

private theorem ones_append (xs ys : List Token) (h : ones ys=0) :
    ones (xs++ys)=ones xs := by
  induction xs with
  | nil => simpa [ones] using h
  | cons t ts ih => cases t <;> simp_all [ones]

private theorem scan_append (rank : Nat) (xs ys : List Token) (stop : ones ys=0) :
    scan rank (xs++ys)=scan rank xs ++ scan (rank+xs.countP isNode) ys := by
  induction xs generalizing rank with
  | nil => simp [scan]
  | cons t ts ih =>
    simp only [List.cons_append,scan,ih,List.countP_cons,List.cons.injEq]
    constructor
    · cases t <;> simp [tag,ones_append _ _ stop]
    · cases h : isNode t <;> simp [Nat.add_assoc,Nat.add_comm 1]

private theorem scan_digits (rank k : Nat) (t : Token) (digit : t=.one ∨ t=.zero) :
    scan rank (List.replicate k t)=List.replicate k .skip := by
  rcases digit with rfl|rfl <;> induction k <;> simp_all [scan,List.replicate_succ,isNode,tag]

private theorem pointer_props (rank : Nat) (js : List (Fin g)) :
    let ts := js.flatMap (fun j => pointer j.val)
    ones ts=0 ∧ ts.countP isNode=0 ∧ ts.count .input=0 ∧
    scan (rank+1) ts=js.flatMap fun j => .wire rank j.val :: List.replicate j.val .skip := by
  induction js with
  | nil => simp [ones,scan]
  | cons j js ih =>
    dsimp only at ih ⊢
    obtain ⟨stop,nodes,inputs,rest⟩ := ih
    simp only [List.flatMap_cons]
    have sn := scan_append (rank+1) (pointer j.val) _ stop
    have p : (pointer j.val).countP isNode=0 := by simp [pointer,isNode]
    refine ⟨by simp [pointer,ones],by simp only [List.countP_append,p,nodes,Nat.zero_add],?_,?_⟩
    · rw [List.count_append,inputs]; simp [pointer,List.count_replicate]
    · rw [sn,p,Nat.add_zero,rest]
      simp [pointer,scan,tag,isNode,ones,scan_digits _ _ _ (Or.inl rfl)]

private theorem gate_props (a : Gate g) (legal : a.cutoff≤a.inputs.length) :
    ones (encodeGate a)=0 ∧ (encodeGate a).countP isNode=1 ∧ (encodeGate a).count .input=0 ∧
      scan g (encodeGate a)=gateRoles g a := by
  obtain ⟨stop,nodes,inputs,args⟩ := pointer_props g a.inputs
  let zeros := List.replicate (a.inputs.length-a.cutoff) Token.zero
  have zstop : ones zeros=0 := by
    cases h : a.inputs.length-a.cutoff <;> simp [zeros,h,ones,List.replicate_succ]
  have ztail : ones (zeros++a.inputs.flatMap (fun j => pointer j.val))=0 :=
    (ones_append _ _ stop).trans zstop
  have zcount : zeros.countP isNode=0 := by simp [zeros,isNode]
  have header : ones (List.replicate a.cutoff .one ++ (zeros++a.inputs.flatMap (fun j => pointer j.val)))=a.cutoff := by
    rw [ones_append _ _ ztail]; simp [ones]
  refine ⟨by simp [encodeGate,ones],?_,?_,?_⟩
  · simp only [encodeGate,List.countP_append,List.countP_cons,List.countP_replicate,nodes]
    simp [isNode]
  · simp only [encodeGate,List.count_append,List.count_cons,List.count_replicate,inputs]
    rfl
  · change scan g (.dir a.direction :: (List.replicate a.cutoff .one ++ zeros ++ _))=_
    rw [List.append_assoc]
    simp only [scan,tag,header,isNode,Bool.toNat_true,scan_append _ _ _ ztail,
      scan_append _ _ _ stop,zcount,List.countP_replicate,Nat.add_zero]
    simp [scan_digits _ _ _ (Or.inl rfl),zeros,scan_digits _ _ _ (Or.inr rfl),args,
      gateRoles,←List.append_assoc,List.replicate_append_replicate,Nat.add_sub_of_le legal]

theorem code_props (c : Circuit n g) :
    (encode c).countP isNode=g ∧ (encode c).count .input=n ∧ scan 0 (encode c)=roles c := by
  induction c with
  | inputs =>
    have go (r k : Nat) : scan r (List.replicate k .input)=(List.range' r k).map Role.input := by
      induction k generalizing r with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,scan,tag,isNode,List.range'_succ,ih]
    simp [encode,gates,isNode,roles,go,List.countP_replicate,List.range_eq_range']
  | snoc c a legal ih =>
    have add : encode (c.snoc a legal)=encode c++encodeGate a := by simp [encode,gates,List.append_assoc]
    obtain ⟨stop,nodes,inputs,scanGate⟩ := gate_props a legal
    simp [add,scan_append _ _ _ stop,ih,nodes,inputs,roles,scanGate]

/-- Full positional description, including every filler token. -/
theorem route_spec (c : Circuit n g) (x : Word n) :
    (List.range (cvp c x).length).map (route (cvp c x))=roles c++assigned x := by
  obtain ⟨_,inputs,code⟩ := code_props c
  have ai : (assignment x).count .input=0 := by
    apply List.count_eq_zero.mpr
    intro h; obtain ⟨j,hj⟩ := List.mem_ofFn.mp h; cases b : x j <;> simp [b] at hj
  have stop : (cvp c x).length-(cvp c x).count .input=(encode c).length := by simp only [cvp,List.length_append,List.count_append,inputs,ai,Nat.add_zero]; simp [assignment]
  have ln (r : Nat) (ts : List Token) : (scan r ts).length=ts.length := by
    induction ts generalizing r <;> simp_all [scan]
  apply List.ext_getElem
  · simp [←code,ln,cvp,assigned,assignment]
  · intro p hl hr
    have bound : p<(cvp c x).length := by simpa using hl
    simp only [List.getElem_map,List.getElem_range,route,stop]
    by_cases inside : p<(encode c).length
    · have tail : ((cvp c x).drop (p+1)).take ((encode c).length-(p+1))=(encode c).drop (p+1) := by
        rw [←List.drop_take]; simp [cvp]
      have pre : (cvp c x).take p=(encode c).take p := List.take_append_of_le_length (Nat.le_of_lt inside)
      have read : (cvp c x)[p]?=some (encode c)[p] := by simp [cvp,List.getElem?_append_left inside,inside]
      have hit := scan_get p 0 (encode c) inside
      rw [code] at hit
      simp only [Nat.zero_add] at hit
      rw [ite_eq_left inside,pre,read,tail]
      have len : p<(roles c).length := by simpa [←code,ln] using inside
      rw [List.getElem_append_left len]
      rw [List.getElem?_eq_getElem len] at hit; exact (Option.some.inj hit).symm
    · have j : p-(encode c).length<n := by simp [cvp,assignment] at bound; omega
      have len : (roles c).length=(encode c).length := by simp [←code,ln]
      rw [ite_eq_right inside,List.getElem_append_right (by omega)]
      simp only [assigned,List.getElem_ofFn,len]
      have v : (cvp c x)[p]?=some (if x ⟨p-(encode c).length,j⟩ then Token.one else .zero) := by
        simp [cvp,List.getElem?_append_right (Nat.le_of_not_gt inside),assignment,j]
      rw [v]; cases x ⟨p-(encode c).length,j⟩ <;> rfl

#print axioms route_spec
end Threshold.Prefix.Routing
