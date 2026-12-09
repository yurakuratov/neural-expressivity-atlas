import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CircuitAdvice

/-! Binary advice for §7.2. Each row describes one node. A wire bit is
indexed by both its argument ordinal and its source, so repeated wires
retain their multiplicities. Coordinates are computed from token position. -/
namespace Threshold.Prefix.AdviceGrid
open SharedDNF (Word)

structure Place where
  side : Nat
  base : Nat
  row : Nat
  lane : Nat
  index : Nat
  deriving Repr, DecidableEq

def width (q : Nat) := 2^q
def start (q : Nat) := 2^(3*q+2)
def atCell (q row lane i : Nat) := start q+(width q*width q)*(4*row+lane)+i

def locate (pos : Nat) : Place :=
  let e := pos.log2
  let w := 2^((e-2)/3)
  let base := 2^e
  let offset := pos-base
  let group := offset/(w*w)
  ⟨w,base,group/4,group%4,offset%(w*w)⟩

theorem start_eq (q : Nat) : start q=(width q*width q)*(4*width q) := by
  simp only [start,width,show 3*q+2=q+q+(2+q) by omega,Nat.pow_add]

theorem cell_range (r : row<width q) (l : lane<4) (h : i<width q*width q) :
    start q≤atCell q row lane i ∧ atCell q row lane i<start q+start q := by
  have wpos := Nat.two_pow_pos q
  have grp : 4*row+lane+1≤4*width q := by omega
  have bound := Nat.mul_le_mul_left (width q*width q) grp
  rw [Nat.mul_succ] at bound
  unfold atCell; constructor
  · omega
  · conv => rhs; arg 2; rw [start_eq]
    omega

theorem locate_cell (r : row<width q) (l : lane<4) (h : i<width q*width q) :
    locate (atCell q row lane i)=⟨width q,start q,row,lane,i⟩ := by
  let a := atCell q row lane i
  have ⟨lo,hi⟩ := cell_range r l h
  have nz : a≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
  have log : a.log2=3*q+2 := by
    have low := (Nat.le_log2 nz).mpr lo
    have ht : a<2^(3*q+2+1) := by rw [Nat.pow_succ]; change a<start q*2; omega
    have high := (Nat.log2_lt nz).mpr ht
    change 3*q+2≤a.log2 at low
    omega
  have val : a-start q=(width q*width q)*(4*row+lane)+i := by dsimp [a,atCell]; omega
  have round : (3*q+2-2)/3=q := by omega
  have wp : 0<width q*width q := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  change locate a=_
  simp only [locate,log,round,show 2^(3*q+2)=start q from rfl,show 2^q=width q from rfl,val,Nat.mul_add_div wp,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mul_add_div (by decide : 0<4),Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]

def budget (c : Circuit n g) := (encode c).length.log2+1

theorem nodes_fit (c : Circuit n g) : n≤g ∧ g≤(encode c).length := by
  induction c with
  | inputs => simp [encode,gates]
  | snoc c a h ih =>
    have grow : (encode (c.snoc a h)).length=(encode c).length+(encodeGate a).length := by
      simp [encode,gates,Nat.add_assoc]
    have pos : 0<(encodeGate a).length := by simp [encodeGate]
    rw [grow]; omega

theorem width_bounds (c : Circuit n g) :
    (encode c).length<width (budget c) ∧ width (budget c)≤2*((encode c).length+1) := by
  refine ⟨Nat.lt_log2_self,?_⟩
  have bound : 2^(encode c).length.log2≤(encode c).length+1 := by
    by_cases z : (encode c).length=0
    · simp [z]
    · exact Nat.le_succ_of_le (Nat.log2_self_le z)
  simp only [width,budget,Nat.pow_succ]; omega

def rowIndex (g row : Nat) : Fin (g+1) := ⟨min g row,by omega⟩

def dataBit (c : Circuit n (g+1)) (z : Place) : Bool :=
  match node c (rowIndex g z.row) with
  | .input j =>
    if z.lane=1 then decide (z.index=j.val)
    else if z.lane=2 then decide (z.index=0) else false
  | .gate a =>
    if z.lane=0 then ((a.inputs[z.index/z.side]?).map Fin.val)==some (z.index%z.side)
    else if z.lane=2 then decide (z.index<a.cutoff)
    else if z.lane=3 then a.direction==.atMost else false

def advice (c : Circuit n (g+1)) : List Bool :=
  let base := start (budget c)
  List.replicate (base-n) false ++ List.ofFn fun i : Fin base => dataBit c (locate (base+i.val))

def tape (c : Circuit n (g+1)) (x : Word n) := List.ofFn x ++ advice c

theorem side_le_start (q : Nat) : width q≤start q := Nat.pow_le_pow_right (by decide) (by omega)

theorem capacity (c : Circuit n (g+1)) : n≤g+1 ∧ g+1≤width (budget c) :=
  ⟨(nodes_fit c).1,Nat.le_trans (nodes_fit c).2 (Nat.le_of_lt (width_bounds c).1)⟩

theorem tape_length (c : Circuit n (g+1)) (x : Word n) :
    (tape c x).length=start (budget c)+start (budget c) := by
  have fit := Nat.le_trans (capacity c).1 (Nat.le_trans (capacity c).2 (side_le_start _))
  simp only [tape,advice,List.length_append,List.length_ofFn,List.length_replicate]
  omega

theorem input_bit (c : Circuit n (g+1)) (x : Word n) (j : Fin n) :
    (tape c x)[j.val]?=some (x j) := by
  simp [tape,List.getElem?_append_left (by simp : j.val<(List.ofFn x).length),j.isLt]

theorem advice_bit (c : Circuit n (g+1)) (x : Word n)
    (r : row<width (budget c)) (l : lane<4) (h : i<width (budget c)*width (budget c)) :
    let q := budget c
    (tape c x)[atCell q row lane i]?=some (dataBit c ⟨width q,start q,row,lane,i⟩) := by
  intro q
  let a := atCell q row lane i
  have bounds := cell_range r l h
  have fit := Nat.le_trans (capacity c).1 (Nat.le_trans (capacity c).2 (side_le_start _))
  change n≤start q at fit
  change start q≤a ∧ a<start q+start q at bounds
  change (List.ofFn x ++ (List.replicate (start q-n) false ++ List.ofFn (fun j : Fin (start q) => dataBit c (locate (start q+j.val)))))[a]?=_
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega),List.length_ofFn,
    List.getElem?_append_right (by simp only [List.length_replicate]; omega),List.length_replicate]
  have ix : atCell q row lane i-n-(start q-n)=a-start q := by change a-n-(_-n)=_; omega
  change (List.ofFn (fun t : Fin (start q) => dataBit c (locate (start q+t.val))))[atCell q row lane i-n-(start q-n)]?=_
  rw [ix,List.getElem?_ofFn,dite_eq_left (by omega)]
  change some (dataBit c (locate (start q+(a-start q))))=_
  rw [show start q+(a-start q)=a by omega,locate_cell r l h]

theorem polynomial_length {g P : Nat → Nat} (family : ∀ n, Circuit n (g n+1))
    (simple : ∀ n, Simple (family n)) (poly : Polynomial P) (size : ∀ n, g n+1-n≤P n) :
    ∃ Q, Polynomial Q ∧ ∀ n, (advice (family n)).length≤Q n := by
  let T := fun n => n+P n
  let pt : Polynomial T := .plus .variable poly
  let L := fun n => T n*(1+T n*(1+T n))
  let pl : Polynomial L := .times pt (.plus (.constant 1) (.times pt (.plus (.constant 1) pt)))
  let B := fun n => 2*(L n+1)
  let pb : Polynomial B := .times (.constant 2) (.plus pl (.constant 1))
  refine ⟨fun n => 2*((B n*B n)*(4*B n)),.times (.constant 2) (.times (.times pb pb) (.times (.constant 4) pb)),?_⟩
  intro n
  let c := family n
  have num : g n+1≤T n := by have := size n; dsimp [T]; omega
  have enc := Nat.le_trans (encoding_length c (simple n) num) (Nat.mul_le_mul_right _ num)
  have w : width (budget c)≤B n := Nat.le_trans (width_bounds c).2 (Nat.mul_le_mul_left 2 (Nat.succ_le_succ enc))
  have bound := Nat.mul_le_mul (Nat.mul_le_mul w w) (Nat.mul_le_mul_left 4 w)
  change (width (budget c)*width (budget c))*(4*width (budget c))≤_ at bound
  simp only [advice,List.length_append,List.length_replicate,List.length_ofFn]
  rw [start_eq]; dsimp only [c] at bound; omega

#print axioms locate_cell
#print axioms polynomial_length
end Threshold.Prefix.AdviceGrid
