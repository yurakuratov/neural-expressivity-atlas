import Research.ParityBitModel
import Research.LookupWordProgram

/-! Fixed arithmetic formulas for querying the PARITY layer's local truth
tables. The inputs to a formula are the lookup width, the two numerical
readings of the input word, the output column and a power-of-two bound. -/
namespace Research.ParityLocalWords
open Threshold.Layout (Shape)
open Threshold.Prefix
open AdviceGrid.Local (sub div rem power boolIf leBit wholeExpr)
open SharedDNF (Word)
open ParityBitModel
open FloatAccumulator (pack unpack width)
abbrev E := Shape (Fin 5)
def wid : E := .var 0
def little : E := .var 1
def big : E := .var 2
def col : E := .var 3
def cap : E := .var 4
def pow2 (x : E) := power cap x
def slice (a lo len : E) := rem (div a (pow2 lo)) (pow2 len)
def wordBit (a j : E) := Shape.bit a j
def inWidth (w a : E) := boolIf (leBit (col+1) w) (wordBit a col) 0
def tagWord (d pos val : E) := sub (pow2 d) 1 * val + pow2 d * pos
def fieldSize (parts : Nat) : E := div wid (.lit (2*parts))
def posPart (d a : E) := slice a d d
def embedExpr : E :=
  let d := 2*wid+2
  inWidth (2*d) (tagWord d (div big 2) (rem big 2))
def scoreExpr : E :=
  let d := fieldSize 2
  let q := posPart d little
  let k := slice little (3*d) d
  inWidth (2*d) (2*leBit k q)

/-- For a nonnegative mantissa, the packed sign/magnitude word has the
mantissa magnitude starting at bit one. The exponent field follows it. -/
def exponentOffset (d e : E) : E :=
  let lim := sub (pow2 (sub d 1)) 1
  let a := div e 2
  boolIf (rem e 2) (sub lim a) (lim+a)
def positiveMant (m : E) : E := boolIf (rem m 2) 0 (div m 2)

def weightExpr : E :=
  let d := fieldSize 3
  let b := sub d 2
  let lim := sub (pow2 (sub d 1)) 1
  let sel := div (slice little 0 d) 2
  let m := positiveMant (slice little (2*d) d)
  let e := exponentOffset d (slice little (3*d) d)
  let norm := wholeExpr lim lim e m
  let v := wordBit little (4*d)
  let unit := div (pow2 b) norm
  let mag := boolIf sel (boolIf v unit 0) 0
  let signedExp := 2*b+1
  inWidth (2*d) (2*mag + pow2 d*signedExp)

def activationExpr : E :=
  let d := fieldSize 2
  let b := sub d 2
  let lim := sub (pow2 (sub d 1)) 1
  let pos := posPart d little
  let mag := positiveMant (slice little (2*d) d)
  let off := exponentOffset d (slice little (3*d) d)
  let count := div (wholeExpr lim (sub lim b) off mag) (div (pow2 b) pos)
  inWidth (2*d) (tagWord d pos (rem count 2))

open LookupFormula (args ceiling)
open SharedDNF.UniformDNF.Controller.CounterMachine.Arithmetic (cappedPower)
open BinaryWord (value bits)

private theorem one_v (v : Fin 5 → Nat) : (1 : E).value v=1 := rfl
private theorem two_v (v : Fin 5 → Nat) : (2 : E).value v=2 := rfl
private theorem three_v (v : Fin 5 → Nat) : (3 : E).value v=3 := rfl
private theorem four_v (v : Fin 5 → Nat) : (4 : E).value v=4 := rfl
private theorem zero_v (v : Fin 5 → Nat) : (0 : E).value v=0 := rfl
private theorem wid_v : wid.value (args k r j)=k := rfl
private theorem big_v : big.value (args k r j)=r%2^k := rfl
private theorem lit_v : little.value (args k r j)=value (SharedDNF.wordAt k r) := rfl
private theorem col_v : col.value (args k r j)=min j (ceiling k) := rfl
private theorem sub_v (a b : E) : (sub a b).value v=a.value v-b.value v := rfl
private theorem div_v (a b : E) : (div a b).value v=a.value v/b.value v := rfl
private theorem rem_v (a b : E) : (rem a b).value v=a.value v%b.value v := rfl
private theorem bit_v (a b : E) : (wordBit a b).value v=((a.value v).testBit (b.value v)).toNat := rfl
private theorem le_v (a b : E) : (leBit a b).value v=(decide (a.value v≤b.value v)).toNat := AdviceGrid.Local.le_val ..
private theorem if_v (t a b : E) : (boolIf t a b).value v=if t.value v=0 then b.value v else a.value v := rfl

private theorem ceiling_eq (k : Nat) : ceiling k=2^(4*k+4) := by
  rw [ceiling,Nat.pow_add,Nat.mul_comm 4 k,Nat.pow_mul]
  change 16*((2^k)*(2^k))*((2^k)*(2^k))=(2^k)^4*16
  generalize 2^k=t
  simp only [Nat.pow_succ,Nat.pow_zero]; ac_rfl

private theorem pow_v (a : E) (h : a.value (args k r j) ≤ 4*k+4) :
    (pow2 a).value (args k r j)=2^(a.value (args k r j)) := by
  change cappedPower (ceiling k) _=_
  simp only [cappedPower,ceiling_eq,ite_eq_left (Nat.pow_le_pow_right (by decide : 0<2) h)]

private theorem readSlice (w : Word k) (idx : Fin d → Fin k) (start : Nat)
    (hi : ∀ i, (idx i).val=i.val+start) :
    value (fun i => w (idx i)) = (value w / 2^start)%2^d := by
  rw [←BinaryWord.value_bits]
  congr 1; funext i
  rw [← congrFun (BinaryWord.bits_value w) (idx i)]
  simp only [bits,Nat.testBit_div_two_pow,hi]

private theorem combine (low : Word d) (high : Word t) :
    value (Fin.addCases low high)=2^d*value high+value low := by
  have eq : Fin.addCases low high=bits (d+t) (2^d*value high+value low) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [bits,Nat.testBit_two_pow_mul_add _ (BinaryWord.value_lt low),j.isLt,
        show (value low).testBit j=low j from congrFun (BinaryWord.bits_value _) j]
    · simp [bits,Nat.testBit_two_pow_mul_add _ (BinaryWord.value_lt low),
        show ¬d+j.val<d by omega, Nat.add_sub_cancel_left,show (value high).testBit j=high j from congrFun (BinaryWord.bits_value _) j]
  rw [eq,BinaryWord.value_bits,Nat.mod_eq_of_lt]
  rw [Nat.pow_add]
  have hh := Nat.mul_le_mul_left (2^d) (BinaryWord.value_lt high)
  have hl := BinaryWord.value_lt low
  rw [Nat.mul_succ] at hh; omega

private theorem repeated (d : Nat) (v : Bool) :
    value (fun _ : Fin d => v)=(2^d-1)*v.toNat := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    have h := Nat.two_pow_pos d
    change 2*value (fun _ : Fin d => v)+v.toNat=_
    rw [ih,Nat.pow_succ]; cases v <;> simp <;> omega

private theorem fieldPack (z : Int) (s : Nat) :
    value (FloatAccumulator.packField s z)=2*(z.natAbs%2^s)+(decide (z<0)).toNat := by
  change 2*value (fun j : Fin s => FloatAccumulator.packField s z j.succ)+_=_
  simp [FloatAccumulator.packField,BinaryWord.value_bits]

private theorem tag_value (b pos : Nat) (v : Bool) (h : pos<2^(b+2)) :
    value (tag b pos v)=(2^(b+2)-1)*v.toNat+2^(b+2)*pos := by
  unfold ParityBitModel.tag
  rw [combine,repeated,BinaryWord.value_bits,Nat.mod_eq_of_lt h,Nat.add_comm]

private theorem score_value (b : Nat) (v : Bool) :
    value (pack (b+1) (AdviceGrid.scoreFloat b v))=2*v.toNat := by
  change value (Fin.addCases _ _)=_
  rw [combine,fieldPack,fieldPack]
  have h : v.toNat<2^(b+1) := by have := v.toNat_le; have := Nat.two_pow_pos b; rw [Nat.pow_succ]; omega
  simp [AdviceGrid.scoreFloat,FloatAddition.signedLimit,FloatAccumulator.limit,Nat.mod_eq_of_lt h]

private theorem rounded_value (b m : Nat) (v : Bool) (hb : 0<b) :
    value (pack (b+1) (roundedBit b m v)) =
      2*(if v then 2^b/m else 0)+2^(b+2)*(2*b+1) := by
  let g := roundedBit b m v
  have ⟨mag,off⟩ := roundedBit_fits b m v
  have off' : (g.exponentOffset : Int)-FloatAccumulator.limit (b+1)= -(b : Int) := by
    change g.exponentOffset+b=FloatAccumulator.limit (b+1) at off; omega
  have bm := Nat.lt_two_pow_self (n:=b)
  have sm : b<2^(b+1) := by rw [Nat.pow_succ]; omega
  have mm : g.mantissa.natAbs<2^(b+1) := by
    change g.mantissa.natAbs≤2^(b+1)-1 at mag; have := Nat.two_pow_pos (b+1); omega
  change value (Fin.addCases (FloatAccumulator.packField _ g.mantissa) (FloatAccumulator.packField _ _))=_
  rw [combine,fieldPack,fieldPack,off']
  simp only [Int.natAbs_neg,Int.natAbs_natCast,Nat.mod_eq_of_lt mm,Nat.mod_eq_of_lt sm]
  have hn : -(b:Int)<0 := by omega
  cases v <;> simp [g,roundedBit,show b+1+1=b+2 by omega,-Int.natCast_ediv,-Int.natCast_pow,hb,show ¬ ((2^b/m : Nat) : Int)<0 from Int.not_lt.mpr (Int.natCast_nonneg _)] <;> omega

private theorem field_read (w : Word (s+1)) :
    FloatAccumulator.field w = if value w % 2 = 0 then ((value w / 2 : Nat) : Int) else -((value w/2 : Nat) : Int) := by
  unfold FloatAccumulator.field
  change (if w 0 then _ else _) = if (2*value _+(w 0).toNat)%2=0 then _ else _
  cases h : w 0 <;> simp [value,h] <;> omega

private theorem widthAnswer (w a : E) (out : Word p) (hw : w.value (args k r j)=p)
    (hp : p<ceiling k) (hv : a.value (args k r j)=value out) :
    (inWidth w a).value (args k r j)=((List.ofFn out)[j]?.getD false).toNat := by
  rw [inWidth,AdviceGrid.Local.boolIf_spec _ _ _ _ (le_v _ _)]
  simp only [Shape.value_add,one_v,zero_v,col_v,bit_v,hw,hv,List.getElem?_ofFn]
  by_cases h : j<p
  · have m := Nat.min_eq_left (show j≤ceiling k by omega)
    simp [h,m,show j+1≤p by omega,show (value out).testBit j=out ⟨j,h⟩ from congrFun (BinaryWord.bits_value out) ⟨j,h⟩]
  · have no : ¬ min j (ceiling k)+1≤p := by omega
    simp [h,no]

private def extract (a start d : Nat) := a/2^start%2^d

private theorem ceil_large (k : Nat) : 4*k+4 < ceiling k := by
  rw [ceiling_eq]; exact Nat.lt_two_pow_self

private theorem slice_v (lo len : E) (h₁ : lo.value (args k r j)≤4*k+4)
    (h₂ : len.value (args k r j)≤4*k+4) :
    (slice little lo len).value (args k r j)=
      extract (value (SharedDNF.wordAt k r)) (lo.value (args k r j)) (len.value (args k r j)) := by
  simp only [slice,rem_v,div_v,pow_v _ h₁,pow_v _ h₂,lit_v,extract]

private theorem exponent_v (d e : E) (hd : d.value (args k r j)=b+2) (room : b+1≤4*k+4) :
    (exponentOffset d e).value (args k r j)=
      if e.value (args k r j)%2=0 then PositionAttention.limit b+e.value (args k r j)/2
      else PositionAttention.limit b-e.value (args k r j)/2 := by
  simp only [exponentOffset,if_v,rem_v,div_v,sub_v,one_v,two_v,Shape.value_add]
  rw [pow_v _ (by simp only [sub_v,hd,one_v]; omega)]
  simp [hd,PositionAttention.limit,FloatAddition.signedLimit]

private theorem pos_read (w : Word k) (idx : Fin (width (b+1)) → Fin k)
    (start : Nat) (h : ∀ i, (idx i).val=start+i.val) :
    position (fun i => w (idx i))=extract (value w) (start+(b+2)) (b+2) := by
  apply readSlice; intro i; rw [h]; simp [Fin.natAdd]; omega

private def mantNat (a : Nat) := if a%2=0 then a/2 else 0
private def offsetNat (b a : Nat) := if a%2=0 then PositionAttention.limit b+a/2 else PositionAttention.limit b-a/2

private theorem fields_read (w : Word k) (idx : Fin (width (b+1)) → Fin k)
    (start : Nat) (h : ∀ i, (idx i).val=start+i.val) :
    let f := unpack (fun i => w (idx i))
    let m := extract (value w) start (b+2)
    let e := extract (value w) (start+(b+2)) (b+2)
    f.mantissa.toNat=mantNat m ∧ (f.mantissa≠0 ↔ m/2≠0) ∧ f.exponentOffset=offsetNat b e := by
  let m := fun i : Fin (b+2) => w (idx (i.castAdd (b+2)))
  let e := fun i : Fin (b+2) => w (idx (Fin.natAdd (b+2) i))
  have hm : value m=extract (value w) start (b+2) := by
    apply readSlice; intro i; rw [h]; simp [Fin.castAdd,Nat.add_comm]
  have he : value e=extract (value w) (start+(b+2)) (b+2) := by
    apply readSlice; intro i; rw [h]; simp [Fin.natAdd]; omega
  change (FloatAccumulator.field m).toNat=_ ∧ (FloatAccumulator.field m≠0 ↔ _) ∧
    ((FloatAccumulator.field e : Int)+FloatAccumulator.limit (b+1)).toNat=_
  rw [field_read,field_read,hm,he]
  simp only [mantNat,offsetNat,PositionAttention.limit,FloatAddition.signedLimit,FloatAccumulator.limit]
  split <;> split <;> simp <;> omega

private theorem wordAt_mod {a t : Nat} (eq : SharedDNF.wordAt k a=SharedDNF.wordAt k t) :
    a%2^k=t%2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<k
  · have e := congrFun eq ⟨k-1-i,by omega⟩
    simpa [Nat.testBit_mod_two_pow,hi,SharedDNF.wordAt,show k-1-(k-1-i)=i by omega] using e
  · simp [Nat.testBit_mod_two_pow,hi]

theorem embed_word (i : Fin n) (t : Fin (2^1)) (r j : Nat)
    (eq : SharedDNF.wordAt (Threshold.Layout.EmbeddingReader.inputWidth n 1) r =
      Threshold.Layout.EmbeddingReader.inputWord n 1 (i.val+1) t.val) :
    let k := Threshold.Layout.EmbeddingReader.inputWidth n 1
    embedExpr.value (args k r j)=
      ((List.ofFn (embedding (PositionAttention.precision n) (SharedDNF.wordAt 1 t.val) (i.val+1)))[j]?.getD false).toNat := by
  intro k
  let b := PositionAttention.precision n
  have d : 2*k+2=b+2 := by rfl
  have ⟨fits,hi,ht⟩ := Threshold.Layout.EmbeddingReader.input_fields i t
  have row := wordAt_mod eq
  rw [Nat.mod_eq_of_lt fits] at row
  have pos : i.val+1<2^(b+2) := by
    have := PositionAttention.precision_bounds n
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt i.isLt this.2.1) (Nat.pow_le_pow_right (by decide) (by omega))
  change r%2^k=_ at row
  change _/2=_ at hi
  change _%2=_ at ht
  let v := SharedDNF.wordAt 1 t.val 0
  have token : t.val=v.toNat := by
    have := t.isLt; change t.val<2 at this
    change t.val=(t.val.testBit 0).toNat
    rcases (show t.val=0 ∨ t.val=1 by omega) with h|h <;> rw [h] <;> rfl
  apply widthAnswer
  · simp only [Shape.value_mul,Shape.value_add,two_v,wid_v,d,width]; omega
  · have := ceil_large k; change b+2+(b+2)<_; omega
  · rw [show embedding b (SharedDNF.wordAt 1 t.val) (i.val+1)=tag b (i.val+1) v from rfl,tag_value _ _ _ pos]
    simp only [tagWord,Shape.value_mul,Shape.value_add,sub_v,rem_v,div_v,big_v,one_v,two_v]
    rw [pow_v _ (by simp only [Shape.value_mul,Shape.value_add,two_v,wid_v]; omega)]
    simp only [Shape.value_mul,Shape.value_add,two_v,wid_v,d,row]
    rw [hi,ht,token]

private theorem fs (k r j t : Nat) : (fieldSize t).value (args k r j)=k/(2*t) := rfl
private theorem data_read (w : Word k) (idx : Fin (width (b+1)) → Fin k) (start : Nat)
    (h : ∀ i, (idx i).val=start+i.val) :
    dataBit (fun i => w (idx i))=(value w).testBit start := by
  change w (idx (Fin.castAdd (b+2) 0))=_
  rw [←congrFun (BinaryWord.bits_value w) (idx (Fin.castAdd (b+2) 0))]
  change (value w).testBit _=_
  rw [h]; simp [Fin.castAdd]

private def wholeNat (lim base e m : Nat) :=
  if (if e-base=0 then 1 else 0 : Nat)=0 then m*cappedPower lim (e-base)
  else m/cappedPower m (base-e)

private theorem whole_v (l t e m : E) : (wholeExpr l t e m).value v =
    wholeNat (l.value v) (t.value v) (e.value v) (m.value v) := rfl

private theorem norm_v (b : Nat) (f : FloatAddition.GridFloat) :
    normalizerWord b f=wholeNat (PositionAttention.limit b) (PositionAttention.limit b) f.exponentOffset f.mantissa.toNat := rfl

private theorem decode_v (b pos : Nat) (f : FloatAddition.GridFloat) :
    PrefixCounting.decoder.value (PrefixCounting.inputs pos b f)=
    wholeNat (PositionAttention.limit b) (PositionAttention.limit b-b) f.exponentOffset f.mantissa.toNat /
      (2^b/pos) := by
  change _/(cappedPower (PositionAttention.limit b) b/pos)=_
  have h := (roundedBit_fits b 1 true).1
  change 2^b/1≤PositionAttention.limit b at h
  rw [cappedPower,ite_eq_left (by simpa using h)]; rfl

theorem score_word (b r j : Nat) :
    let k := width (b+1)+width (b+1)
    let w := SharedDNF.wordAt k r
    scoreExpr.value (args k r j) =
      ((List.ofFn (SharedDNF.AttentionScores.lookup (@score b) w))[j]?.getD false).toNat := by
  intro k w
  let d := b+2
  let q := fun i : Fin (width (b+1)) => w (Fin.castAdd (width (b+1)) i)
  let s := fun i : Fin (width (b+1)) => w (Fin.natAdd (width (b+1)) i)
  have kk : k=4*d := by dsimp [k,width,d]; omega
  have fd : (fieldSize 2).value (args k r j)=d := by rw [fs,kk]; omega
  have pq : position q=extract (value w) d d := by
    simpa only [Nat.zero_add] using pos_read (b:=b) w (Fin.castAdd (width (b+1))) 0 (fun i => by simp [Fin.castAdd])
  have ps : position s=extract (value w) (3*d) d := by
    rw [show 3*d=width (b+1)+(b+2) by dsimp [d,width]; omega]
    exact pos_read w _ _ (fun _ => rfl)
  have room := ceil_large k
  apply widthAnswer
  · change 2*(fieldSize 2).value _=d+d; rw [fd]; omega
  · change d+d<_; omega
  · change (2*leBit (slice little (3*fieldSize 2) (fieldSize 2)) (posPart (fieldSize 2) little)).value _=
      value (pack (b+1) (AdviceGrid.scoreFloat b (decide (position s≤position q))))
    unfold posPart
    rw [score_value,Shape.value_mul,two_v,le_v]
    rw [ps,pq]
    rw [slice_v _ _ (by rw [Shape.value_mul,three_v,fd]; omega) (by rw [fd]; omega),
      slice_v _ _ (by rw [fd]; omega) (by rw [fd]; omega)]
    simp only [Shape.value_mul,three_v,fd]
    rfl

private theorem slice_fixed (l t : E) (hl : l.value (args k r j)=a) (ht : t.value (args k r j)=d)
    (al : a≤4*k+4) (dl : d≤4*k+4) :
    (slice little l t).value (args k r j)=extract (value (SharedDNF.wordAt k r)) a d := by
  rw [slice_v _ _ (hl ▸ al) (ht ▸ dl),hl,ht]

private theorem lim_eq (b : Nat) : 2^(b+1)-1=PositionAttention.limit b := rfl

theorem weight_word (b r j : Nat) (hb : 0<b) :
    let p := width (b+1)
    let k := p+(p+p)
    let w := SharedDNF.wordAt k r
    weightExpr.value (args k r j)=
      ((List.ofFn (SharedDNF.AttentionHead.weight (arithmetic b) w))[j]?.getD false).toNat := by
  intro p k w
  let d := b+2
  let f := fieldSize 3
  let a := fun i : Fin p => w (Fin.castAdd (p+p) i)
  let z := fun i : Fin p => w (Fin.natAdd p (Fin.castAdd p i))
  let v := fun i : Fin p => w (Fin.natAdd p (Fin.natAdd p i))
  have pp : p=2*d := by dsimp [p,d,width]; omega
  have kk : k=6*d := by dsimp [k]; omega
  have fd : f.value (args k r j)=d := by unfold f; rw [fs,kk]; omega
  have fb : (sub f 2).value (args k r j)=b := by rw [sub_v,fd,two_v]; omega
  have f1 : (sub f 1).value (args k r j)=b+1 := by rw [sub_v,fd,one_v]; omega
  have f2 : (2*f).value (args k r j)=2*d := by rw [Shape.value_mul,two_v,fd]
  have f3 : (3*f).value (args k r j)=3*d := by rw [Shape.value_mul,three_v,fd]
  have f4 : (4*f).value (args k r j)=4*d := by rw [Shape.value_mul,four_v,fd]
  have aRead := fields_read (b:=b) w (Fin.castAdd (p+p)) 0 (fun i => by simp [Fin.castAdd])
  have zRead := fields_read (b:=b) w (fun i : Fin p => Fin.natAdd p (i.castAdd p)) p (fun _ => rfl)
  have vRead := data_read (b:=b) w (fun i : Fin p => Fin.natAdd p (Fin.natAdd p i)) (4*d)
    (fun i => by change p+(p+i.val)=_; omega)
  change _ ∧ ((unpack a).mantissa≠0 ↔ _) ∧ _ at aRead
  change (unpack z).mantissa.toNat=_ ∧ _ ∧ (unpack z).exponentOffset=_ at zRead
  change dataBit v=_ at vRead
  have zr := zRead.1
  have ze := zRead.2.2
  have zz : p+(b+2)=3*d := by omega
  rw [zz] at ze
  rw [pp] at zr
  let arg := args k r j
  have sa := slice_fixed (k:=k) (r:=r) (j:=j) 0 f (zero_v _) fd (by omega) (by omega)
  have sm := slice_fixed (2*f) f f2 fd (by omega) (by omega)
  have se := slice_fixed (3*f) f f3 fd (by omega) (by omega)
  have vv : (wordBit little (4*f)).value arg=(dataBit v).toNat := by rw [bit_v,lit_v,f4,vRead]
  have lm : (sub (pow2 (sub f 1)) 1).value arg=PositionAttention.limit b := by
    rw [sub_v,one_v,pow_v _ (by rw [f1]; omega),f1,lim_eq]
  have pm : (positiveMant (slice little (2*f) f)).value arg=(unpack z).mantissa.toNat := by
    rw [zr,positiveMant,if_v,rem_v,div_v,zero_v,two_v,sm]; rfl
  have eo : (exponentOffset f (slice little (3*f) f)).value arg=(unpack z).exponentOffset := by
    rw [exponent_v _ _ fd (by omega),se,ze]; rfl
  have normal : (wholeExpr (sub (pow2 (sub f 1)) 1) (sub (pow2 (sub f 1)) 1)
      (exponentOffset f (slice little (3*f) f)) (positiveMant (slice little (2*f) f))).value arg=
      normalizerWord b (unpack z) := by rw [whole_v,lm,eo,pm,norm_v]
  have room := ceil_large k
  apply widthAnswer
  · change 2*f.value arg=p; rw [fd,pp]
  · omega
  · change (_+_ : E).value arg = value ((arithmetic b).multiply ((arithmetic b).divide a z) v)
    dsimp only [f,arg] at vv normal fb sa fd
    dsimp only [arg]
    have pd := pow_v _ (show (fieldSize 3).value (args k r j)≤4*k+4 by rw [fd]; omega)
    have pb := pow_v _ (show (sub (fieldSize 3) 2).value (args k r j)≤4*k+4 by rw [fb]; omega)
    simp only [Shape.value_add,Shape.value_mul,two_v,one_v,if_v,zero_v,div_v,sa,normal,vv,pb,pd,fb,fd,arithmetic]
    have iff := aRead.2.1
    change (unpack a).mantissa≠0 ↔ extract (value w) 0 d/2≠0 at iff
    change 2*(if extract (value w) 0 d/2=0 then _ else _) + _ = _
    by_cases hs : (unpack a).mantissa=0 <;> cases hv : dataBit v <;>
      simp [hs,rounded_value _ _ _ hb, show d=b+2 from rfl] <;>
      first | rfl | (split <;> simp_all)
  
theorem activation_word (b r j : Nat) :
    let p := width (b+1)
    let k := (1+1)*p
    let w := SharedDNF.wordAt k r
    activationExpr.value (args k r j)=
      ((List.ofFn ((layer b).activation w))[j]?.getD false).toNat := by
  intro p k w
  let d := b+2
  let f := fieldSize 2
  let q := SharedDNF.Embedding.token w (0 : Fin 2)
  let z := SharedDNF.Embedding.token w (1 : Fin 2)
  let pos := position q
  let out := PrefixCounting.decoder.value (PrefixCounting.inputs pos b (unpack z))
  have fit : pos<2^d := BinaryWord.value_lt _
  have pp : p=2*d := by dsimp [p,d,width]; omega
  have kk : k=4*d := by dsimp [k]; omega
  have fd : f.value (args k r j)=d := by unfold f; rw [fs,kk]; omega
  have fb : (sub f 2).value (args k r j)=b := by rw [sub_v,fd,two_v]; omega
  have f1 : (sub f 1).value (args k r j)=b+1 := by rw [sub_v,fd,one_v]; omega
  have f2 : (2*f).value (args k r j)=2*d := by rw [Shape.value_mul,two_v,fd]
  have f3 : (3*f).value (args k r j)=3*d := by rw [Shape.value_mul,three_v,fd]
  have pq : pos=extract (value w) d d := by
    simpa only [Nat.zero_add] using! pos_read (b:=b) w (SharedDNF.Embedding.address (0 : Fin 2)) 0
      (fun i => by simp [SharedDNF.Embedding.address])
  have zRead := fields_read (b:=b) w (SharedDNF.Embedding.address (1 : Fin 2)) p
    (fun i => by change p*1+i.val=_; simp)
  change (unpack z).mantissa.toNat=_ ∧ _ ∧ (unpack z).exponentOffset=_ at zRead
  have zr := zRead.1
  have ze := zRead.2.2
  have zz : p+(b+2)=3*d := by omega
  rw [zz] at ze
  rw [pp] at zr
  let arg := args k r j
  have ps : (posPart f little).value arg=pos :=
    (slice_fixed f f fd fd (by omega) (by omega)).trans pq.symm
  have sm := slice_fixed (2*f) f f2 fd (by omega) (by omega)
  have se := slice_fixed (3*f) f f3 fd (by omega) (by omega)
  have lm : (sub (pow2 (sub f 1)) 1).value arg=PositionAttention.limit b := by
    rw [sub_v,one_v,pow_v _ (by rw [f1]; omega),f1,lim_eq]
  have pm : (positiveMant (slice little (2*f) f)).value arg=(unpack z).mantissa.toNat := by
    rw [zr,positiveMant,if_v,rem_v,div_v,zero_v,two_v,sm]; rfl
  have eo : (exponentOffset f (slice little (3*f) f)).value arg=(unpack z).exponentOffset := by
    rw [exponent_v _ _ fd (by omega),se,ze]; rfl
  have pd := pow_v _ (show f.value (args k r j)≤4*k+4 by rw [fd]; omega)
  have pb := pow_v _ (show (sub f 2).value (args k r j)≤4*k+4 by rw [fb]; omega)
  have cnt : (div (wholeExpr (sub (pow2 (sub f 1)) 1) (sub (sub (pow2 (sub f 1)) 1) (sub f 2))
      (exponentOffset f (slice little (3*f) f)) (positiveMant (slice little (2*f) f)))
      (div (pow2 (sub f 2)) (posPart f little))).value arg=out := by
    rw [div_v,whole_v,lm,sub_v,lm,fb,eo,pm,div_v,pb,fb,ps]; exact (decode_v ..).symm
  have room := ceil_large k
  apply widthAnswer
  · change 2*f.value arg=p; rw [fd,pp]
  · omega
  · change (tagWord (fieldSize 2) _ _).value arg=value (tag b pos (decide (out%2=1)))
    rw [tag_value _ _ _ fit,tagWord,Shape.value_add,Shape.value_mul,Shape.value_mul,sub_v,pd,fd,one_v,rem_v,cnt,two_v,ps]
    rcases Nat.mod_two_eq_zero_or_one out with h|h <;> simp [h,d]

end Research.ParityLocalWords
