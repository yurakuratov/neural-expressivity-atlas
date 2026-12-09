import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderProjectionReader
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AdderColumnReader

/-! Decode the permanent adder gate addresses into the parameters of the
two projection scans. The interval test skips the carry-chain gates between
the flag and digit banks. -/
namespace Threshold.Layout.Adder.Projection
open SharedDNF.Embedding (address block offset)
open FloatAccumulator (width magnitudeWidth)
open ContributionRows (Argument Expr env branchBase signSpan)
open ScoreWires (WidthRule)

structure Coordinates (α : Type) where
  tag : α
  total : α
  radix : α
  column : α
  bit : α
  bias : α
  origin : α

private def liftF (f : Dimensions.Formula) : Expr := f.map .field
private def ltE (a b x y : Expr) := Shape.ifZero (Shape.bin .minus b a) y x
private abbrev quot (x y : Expr) := Shape.bin .quotient x y
private abbrev remE (x y : Expr) := Shape.bin .remainder x y
private abbrev sub (x y : Expr) := Shape.bin .minus x y

def coordinates (r : WidthRule) : Coordinates Expr :=
  let n : Expr := .var (.field .length)
  let a : Expr := .var .address
  let bank : Expr := .var .bank
  let w := liftF (Dimensions.accumulatorWidth r)
  let k : Expr := .var (.field .logarithm)+1
  let B : Expr := .var (.field .power)*2
  let M := n*B+1
  let mid := bank+n*liftF (Dimensions.signedBranchSize r)
  let branch := ltE a mid bank mid
  let base := branch+n*(n*liftF (Dimensions.stateWidth r))+n*(n*liftF (Dimensions.rows r))+n*(n*w)
  let pairs := base+(n+3*(n*(w*M)))
  let first := pairs+n*(w*(M*M))
  let f := n*w
  let d := n*(w*k)
  let digits := first+(f+f+n*(w*w)+f+f)
  let tag := ltE a first 0 (ltE a (first+f+f) 1 (ltE a digits 0 (ltE a (digits+d+d) 2 0)))
  let pick (flag digit : Expr) := ltE a digits flag digit
  let bias := pick (ltE a (first+f) 0 1) (ltE a (digits+d) 0 1)
  let i := sub a (pick (ltE a (first+f) first (first+f)) (ltE a (digits+d) digits (digits+d)))
  let copy := pick (quot i w) (quot i (w*k))
  let port := pick (remE i w) (remE i (w*k))
  let col := pick port (quot port k)
  ⟨tag,M,B,col,pick 0 (remE port k),bias,pairs+(w*(M*M))*copy+(M*M)*col⟩

def values (v : Argument → Nat) (c : Coordinates Expr) : Coordinates Nat :=
  ⟨c.tag.value v,c.total.value v,c.radix.value v,c.column.value v,c.bit.value v,c.bias.value v,c.origin.value v⟩

private def decode (n w a base : Nat) : Coordinates Nat :=
  let M := totals n
  let k := radixBits n
  let pairs := base+pairsOffset n w
  let first := base+tailOffset n w
  let f := n*w
  let d := n*(w*k)
  let digits := first+carrySpan n w
  let tag := if a<first then 0 else if a<first+f+f then 1 else if a<digits then 0 else if a<digits+d+d then 2 else 0
  let flag := decide (a<digits)
  let bias := if flag then (if a<first+f then 0 else 1) else (if a<digits+d then 0 else 1)
  let i := a-(if flag then (if a<first+f then first else first+f) else (if a<digits+d then digits else digits+d))
  let copy := if flag then i/w else i/(w*k)
  let port := if flag then i%w else i%(w*k)
  let col := if flag then port else port/k
  ⟨tag,M,2^k,col,if flag then 0 else port%k,bias,pairs+(w*(M*M))*copy+(M*M)*col⟩

private theorem lt_value (a b x y : Expr) (v : Argument → Nat) :
    (ltE a b x y).value v=if a.value v<b.value v then x.value v else y.value v := by
  change (if b.value v-a.value v=0 then _ else _)=_
  simp only [Nat.sub_eq_zero_iff_le,←Nat.not_lt,ite_not]
private theorem qm (x y : Expr) (v) : (quot x y).value v=x.value v/y.value v := rfl
private theorem rm (x y : Expr) (v) : (remE x y).value v=x.value v%y.value v := rfl
private theorem sm (x y : Expr) (v) : (sub x y).value v=x.value v-y.value v := rfl

private theorem eval_coords (r : WidthRule) (n a bank : Nat) :
    let s := r.bits n
    let neg := decide (bank+signSpan n s≤a)
    values (env n a bank) (coordinates r) = decode n (magnitudeWidth n s+1) a (start neg n s bank) := by
  let v := env n a bank
  let s := r.bits n
  let neg := decide (bank+signSpan n s≤a)
  have liftVal (x : Dimensions.Formula) : (liftF x).value v=x.value (Dimensions.fields n) := x.value_map ..
  have numeral (i : Nat) : Shape.value v (OfNat.ofNat i : Expr)=i := rfl
  have bval : (Dimensions.fields n .power)*2=2^radixBits n := (Nat.pow_succ ..).symm
  have branch : (if a<bank+signSpan n s then bank else bank+signSpan n s)=branchBase neg n s bank := by
    dsimp [neg,branchBase]; by_cases h : a<bank+signSpan n s <;> simp [h,Nat.le_of_not_gt,Nat.not_le_of_gt] <;> rfl
  have getVar (arg : Argument) : Shape.value v (.var arg)=v arg := rfl
  have w := Dimensions.accumulatorWidth_value (n := n) r
  change values v (coordinates r)=decode n (magnitudeWidth n s+1) a (start neg n s bank)
  simp only [values,coordinates,lt_value,qm,rm,sm,Shape.value_add,Shape.value_mul,getVar,liftVal,numeral,
    show v (.field .length)=n from rfl,show v .address=a from rfl,show v .bank=bank from rfl,
    show v (.field .logarithm)=n.log2 from rfl,show v (.field .power)=Dimensions.fields n .power from rfl,
    bval,ContributionRows.span_value,w,Dimensions.stateWidth_value,Dimensions.rows_value,
    show n*(ContributionRows.positive n (r.bits n)).size=signSpan n s from rfl,branch]
  dsimp only [decode]
  simp only [decide_eq_true_eq]
  simp only [start,ContributionRows.orStart,tailOffset,pairsOffset,bankWidth,totals,carrySpan,radixBits,Nat.add_assoc]
  rfl

def tag : Kind → Nat | .flag => 1 | .digit => 2

private theorem decode_gate (g : Gate n w) (base : Nat) :
    decode n w (base+tailOffset n w+g.index) base =
      ⟨tag g.kind,totals n,2^radixBits n,g.col,g.bit,g.bias,g.origin base⟩ := by
  let f := n*w
  let d := n*(w*radixBits n)
  let first := base+tailOffset n w
  let digits := first+carrySpan n w
  have gap : first+f+f≤digits := by dsimp [digits,f,carrySpan]; omega
  have flat {l m : Nat} (c : Fin l) (t : Fin m) : (address c t).val/m=c.val ∧ (address c t).val%m=t.val :=
    ⟨congrArg Fin.val (SharedDNF.Embedding.block_address c t),congrArg Fin.val (SharedDNF.Embedding.offset_address c t)⟩
  cases g with
  | flag inc c t =>
    let x := (address c t).val
    have lim : x<f := (address c t).isLt
    have ⟨cx,tx⟩ := flat c t
    have evalAt (z bias : Nat) (h0 : first≤z) (h1 : z<first+f+f)
        (hb : (if z<first+f then 0 else 1)=bias)
        (hi : z-(if z<first+f then first else first+f)=x) :
        decode n w z base=⟨1,totals n,2^radixBits n,t.val,0,bias,base+pairsOffset n w+(w*(totals n*totals n))*c.val+(totals n*totals n)*t.val⟩ := by
      dsimp only [first,f,digits,d,x] at *
      dsimp only [decode]
      simp only [ite_eq_right (Nat.not_lt_of_ge h0),ite_eq_left h1,decide_eq_true (Nat.lt_of_lt_of_le h1 gap),ite_true,hb,hi,cx,tx]
    cases inc <;> apply evalAt <;> simp only [Gate.index,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,Gate.bias,Bool.toNat_false,Bool.toNat_true]
    all_goals dsimp only [digits,first,f,x] at *; first | omega | (split <;> omega)
  | digit inc c t b =>
    let x := (address c (address t b)).val
    have lim : x<d := (address c (address t b)).isLt
    have ⟨cx,px⟩ := flat c (address t b)
    have ⟨tx,bx⟩ := flat t b
    have evalAt (z bias : Nat) (h0 : digits≤z) (h1 : z<digits+d+d)
        (hb : (if z<digits+d then 0 else 1)=bias)
        (hi : z-(if z<digits+d then digits else digits+d)=x) :
        decode n w z base=⟨2,totals n,2^radixBits n,t.val,b.val,bias,base+pairsOffset n w+(w*(totals n*totals n))*c.val+(totals n*totals n)*t.val⟩ := by
      dsimp only [first,f,digits,d,x] at *
      dsimp only [decode]
      simp only [ite_eq_right (show ¬z<base+tailOffset n w by omega),ite_eq_right (show ¬z<base+tailOffset n w+n*w+n*w by omega),ite_eq_right (Nat.not_lt_of_ge h0),
        ite_eq_left h1,decide_eq_false (Nat.not_lt_of_ge h0),Bool.false_eq_true,ite_false,hb,hi,cx,px,tx,bx]
    cases inc <;> apply evalAt <;> simp only [Gate.index,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Gate.bias,Bool.toNat_false,Bool.toNat_true]
    all_goals dsimp only [first,digits,d,x] at *; first | omega | (split <;> omega)

theorem coordinates_correct (r : WidthRule) (n bank : Nat) (neg : Bool) (g : Gate n (magnitudeWidth n (r.bits n)+1)) :
    let s := r.bits n
    let w := magnitudeWidth n s+1
    let base := start neg n s bank
    let a := base+tailOffset n w+g.index
    values (env n a bank) (coordinates r)=⟨tag g.kind,totals n,2^radixBits n,g.col,g.bit,g.bias,g.origin base⟩ := by
  intro s w base a
  obtain ⟨j,ij,_⟩ := tail_projection n w base g
  obtain ⟨u,iu,_⟩ := tail_row n w base (fun _ => 0) j
  have inside := Nat.add_lt_add_left u.isLt base
  rw [iu,ij,←Nat.add_assoc] at inside
  have ending : base+((IntegerAdder.sumNet n w w).parallel n).size=Truncation.start neg n s bank := end_eq ..
  rw [ending] at inside
  have last := Nat.lt_of_lt_of_le inside (show Truncation.start neg n s bank≤branchBase neg n s bank+signSpan n s from Nat.sub_le ..)
  have sign : decide (bank+signSpan n s≤a)=neg := by
    cases neg with
    | false => exact decide_eq_false (Nat.not_le_of_gt last)
    | true =>
      apply decide_eq_true
      change bank+signSpan n s≤bank+signSpan n s+_+_+_+_+_; omega
  rw [eval_coords]; rw [sign]
  exact decode_gate g base

/-- Every nonzero tag names an actual projection. In particular, the
decoder returns zero on all intermediate carry gates and on an empty bank. -/
theorem coordinates_miss (r : WidthRule) (n a bank : Nat)
    (miss : ¬∃ (neg : Bool) (g : Gate n (magnitudeWidth n (r.bits n)+1)),
      a=start neg n (r.bits n) bank+tailOffset n (magnitudeWidth n (r.bits n)+1)+g.index) :
    (coordinates r).tag.value (env n a bank)=0 := by
  let s := r.bits n
  let w := magnitudeWidth n s+1
  let neg := decide (bank+signSpan n s≤a)
  let base := start neg n s bank
  let first := base+tailOffset n w
  let digits := first+carrySpan n w
  let f := n*w
  let d := n*(w*radixBits n)
  have flat {l m : Nat} (u : Fin (l*m)) : address (block u) (offset u)=u := Fin.ext (Nat.div_add_mod ..)
  have flag (b : Bool) (lo : first+(if b then f else 0)≤a) (hi : a<first+(if b then f else 0)+f) : False := by
    let x : Fin f := ⟨a-(first+(if b then f else 0)),by omega⟩
    apply miss
    refine ⟨neg,.flag b (block x) (offset x),?_⟩
    change a=first+((if b then f else 0)+(address (block x) (offset x)).val)
    rw [flat]; dsimp only [x]; omega
  have digit (b : Bool) (lo : digits+(if b then d else 0)≤a) (hi : a<digits+(if b then d else 0)+d) : False := by
    let x : Fin d := ⟨a-(digits+(if b then d else 0)),by omega⟩
    apply miss
    refine ⟨neg,.digit b (block x) (block (offset x)) (offset (offset x)),?_⟩
    change a=first+(carrySpan n w+(if b then d else 0)+(address (block x) (address (block (offset x)) (offset (offset x)))).val)
    rw [flat,flat]; dsimp only [digits,x] at *; omega
  have ev := congrArg Coordinates.tag (eval_coords r n a bank)
  apply ev.trans
  change (if a<first then 0 else if a<first+f+f then 1 else if a<digits then 0 else if a<digits+d+d then 2 else 0)=0
  split <;> first | rfl | skip
  split
  · by_cases h : a<first+f
    · exact (flag false (by simp; omega) (by simpa using h)).elim
    · exact (flag true (by simp; omega) (by simp; omega)).elim
  · split <;> first | rfl | skip
    split <;> first | rfl | skip
    by_cases h : a<digits+d
    · exact (digit false (by simp; omega) (by simpa using h)).elim
    · exact (digit true (by simp; omega) (by simp; omega)).elim

#print axioms coordinates_miss
#print axioms coordinates_correct
end Threshold.Layout.Adder.Projection
