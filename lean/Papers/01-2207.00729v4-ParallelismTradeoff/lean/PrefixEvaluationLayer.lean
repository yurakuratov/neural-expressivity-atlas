import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixGather
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PrefixNodeLayout

/-! Every argument occurrence maintains the value of the node it references.
Occurrences with the same source update in parallel. A query for node j
can therefore count j's already evaluated arguments in a single layer. -/
namespace Threshold.Prefix.Routing
open SharedDNF (Word)
open PositionAttention (precision countOthers numberHead)

structure Cell where
  role : Role
  finalNode : Nat
  signal : Bool
  answer : Bool
  deriving Repr, DecidableEq

def target (last : Nat) : Role → Nat
  | .wire _ src => src
  | _ => last

def image (rs : List Role) (last : Nat) (v : Nat → Bool) := rs.map fun r =>
  Cell.mk r last (v (target last r)) (v last)

def hasRule (j : Nat) (c : Cell) := match c.role with
  | .gate k .. | .assignment k _ => decide (k=j)
  | _ => false

def ruleValue (c : Cell) := match c.role with
  | .gate _ dir k => gateCode dir k
  | .assignment _ bit => bit.toNat
  | _ => 0

def hit (j : Nat) (c : Cell) := match c.role with
  | .wire owner _ => decide (owner=j) && c.signal
  | _ => false

def decideNode (code count : Nat) :=
  match code%4 with
  | 0 => false | 1 => true | 2 => decide (code/4≤count) | _ => decide (count≤code/4)

def query (cells : List Cell) (j : Nat) :=
  let b := precision cells.length
  let code := AdviceGrid.whole b (numberHead b cells (hasRule j) ruleValue)
  decideNode code (countOthers cells (hit j))

/-- Four heads, two at each of the argument and final-output targets. -/
def advance (cells : List Cell) := cells.map fun c =>
  {c with signal := query cells (target c.finalNode c.role), answer := query cells c.finalNode}

private def parameter : Event → Option Nat
  | .rule k => some k | .source _ => none
private def satisfied (v : Nat → Bool) : Event → Bool
  | .rule _ => false | .source j => v j

private theorem occurrences (rs : List Role) (last j : Nat) (v : Nat → Bool) :
    ((image rs last v).filter (hasRule j)).map ruleValue=((rs.filterMap (atNode j)).filterMap parameter) ∧
    (image rs last v).countP (hit j)=(rs.filterMap (atNode j)).countP (satisfied v) := by
  induction rs with
  | nil => simp [image]
  | cons r rs ih =>
    simp only [image,List.map_cons] at ih ⊢
    cases r with
    | input k | skip => simp [hasRule,hit,atNode,ih]
    | gate k dir cutoff | assignment k bit | wire k src =>
      by_cases eq : k=j <;> simp [hasRule,ruleValue,hit,atNode,List.countP_cons,target,eq,
        parameter,satisfied] at * <;> exact ih

private def firstSafe (rs : List Role) : Prop :=
  ∀ k s, rs.head?≠some (.wire k s)

private theorem safe_append (a b : List Role) (ha : firstSafe a) (hb : firstSafe b) : firstSafe (a++b) := by
  cases a with
  | nil => exact hb
  | cons t ts => exact ha

private theorem first_safe (c : Circuit n g) (x : Word n) : firstSafe (roles c++assigned x) := by
  apply safe_append
  · induction c with
    | inputs => intro k s; simp [roles,List.head?_map]
    | snoc c a h ih => exact safe_append _ _ ih (by intro k s; simp [gateRoles])
  · intro k s
    cases n with
    | zero => simp [assigned]
    | succ n => simp [assigned,List.ofFn_succ]

private theorem full_count (rs : List Role) (safe : firstSafe rs) (last j : Nat) (v : Nat → Bool) :
    (image rs last v).tail.countP (hit j)=(image rs last v).countP (hit j) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have h (k s) := safe k s
    cases r <;> simp_all [image,firstSafe,hit]

theorem code_fits (c : Circuit n g) (x : Word n) (j : Fin g) :
    descriptor x (node c j)<2^(precision (cvp c x).length+1) := by
  let N := (cvp c x).length
  let u := 2^(AdviceGrid.bits N)
  have positive := Nat.two_pow_pos (AdviceGrid.bits N)
  have fit : N<u := Nat.lt_log2_self
  have mag : 2^(precision N+1)=8*(u*u) := by
    simp only [precision,Nat.two_mul,Nat.pow_succ,Nat.pow_add,u]; omega
  have big := Nat.mul_le_mul_left u (show 1≤u from positive)
  have ar := node_arity c j
  change _<2^(precision N+1)
  rw [mag]
  cases e : node c j with
  | input t => exact Nat.lt_of_le_of_lt (x t).toNat_le (by omega)
  | gate a =>
    simp only [e] at ar
    have bound : (encode c).length≤N := by simp [N,cvp]
    cases hd : a.direction <;> simp [descriptor,gateCode,hd] <;> omega

def nodeValue (x : Word n) (v : Nat → Bool) : Node n g → Bool
  | .input j => x j
  | .gate a => a.eval (fun i => v i.val)

theorem rule_head_value (c : Circuit n g) (x : Word n) (j : Fin g) (last : Nat) (v : Nat → Bool) :
    let cs := image (roles c++assigned x) last v
    let b := precision cs.length
    AdviceGrid.whole b (numberHead b cs (hasRule j.val) ruleValue)=descriptor x (node c j) := by
  intro cs b
  have len : cs.length=(cvp c x).length := by simp only [cs,image,List.length_map,←route_spec c x,List.length_range]
  have params := (occurrences (roles c++assigned x) last j.val v).1
  rw [node_events c x j] at params
  have none (xs : List Nat) : xs.filterMap (fun _ => (none : Option Nat))=[] := by induction xs <;> simp_all
  apply PositionAttention.read_number _ _ _ (PositionAttention.precision_bounds cs.length).2.1
  · simpa [parameter,List.filterMap_map,Function.comp_def,none] using params
  · rw [len]; exact code_fits .. 

/-- One layer applies the gate rule at the requested address, for every
choice of previous node values. All matches are on actual routed tokens. -/
theorem query_correct (c : Circuit n g) (x : Word n) (j : Fin g) (last : Nat) (v : Nat → Bool) :
    query (image (roles c++assigned x) last v) j.val=nodeValue x v (node c j) := by
  let rs := roles c++assigned x
  let cs := image rs last v
  let b := precision cs.length
  have count := (occurrences rs last j.val v).2
  rw [show rs.filterMap (atNode j.val)=_ from node_events c x j] at count
  simp only [query]; rw [rule_head_value,PositionAttention.countOthers_correct,full_count _ (first_safe c x)]
  simp only [List.countP_cons,satisfied,List.countP_map,Function.comp_def] at count
  rw [count]
  cases e : node c j with
  | input t => cases h : x t <;> simp [descriptor,nodeValue,h,decideNode]
  | gate a =>
    cases hd : a.direction <;>
      simp [descriptor,addresses,nodeValue,Gate.eval,hd,decideNode,gateCode,List.countP_map,Function.comp_def] <;> omega

theorem decide_count (c : Circuit n g) (x : Word n) (j : Fin g) (last : Nat) (v : Nat → Bool) :
    decideNode (descriptor x (node c j)) ((image (roles c++assigned x) last v).countP (hit j.val))=
      nodeValue x v (node c j) := by
  rw [←query_correct c x j last v]; simp only [query]; rw [rule_head_value,PositionAttention.countOthers_correct,
    full_count _ (first_safe c x)]

end Threshold.Prefix.Routing
