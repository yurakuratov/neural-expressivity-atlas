import Research.TrackingNetwork
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.FullTransformerFamily

/-! The indexed PARITY tracker in the bit-word interface of paper 01.
The embedding receives one input bit and a one-based position. The state
stores both, while the rounded attention output uses the same two signed
fields as the research model. -/
namespace Research.ParityBitModel
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset token)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.Transformer (Layer embedded run)
open Threshold.Prefix
open FloatAccumulator (width pack unpack)
open PositionAttention (precision)
open FloatAddition (GridFloat)

def rule : Threshold.Layout.ScoreWires.WidthRule := ⟨2,5⟩

theorem field_width (n : Nat) : rule.bits n = precision n + 1 := by
  unfold Threshold.Layout.ScoreWires.WidthRule.bits rule PositionAttention.precision AdviceGrid.bits
  dsimp
  omega

abbrev state (b : Nat) := Word (width (b+1))
def tag (b : Nat) (pos : Nat) (v : Bool) : state b :=
  Fin.addCases (fun _ => v) (BinaryWord.bits (b+2) pos)
def dataBit (w : state b) := w (Fin.castAdd (b+2) 0)
def position (w : state b) := BinaryWord.value (fun i : Fin (b+2) => w (Fin.natAdd (b+2) i))
@[simp] theorem data_tag : dataBit (tag b pos v) = v := by simp [dataBit,tag]
@[simp] theorem position_tag (h : pos < 2^(b+2)) : position (tag b pos v) = pos := by
  simp only [position,tag,Fin.addCases_right,BinaryWord.value_bits,Nat.mod_eq_of_lt h]

def embedding (b : Nat) (x : Word 1) (pos : Nat) := tag b pos (x 0)

private theorem pos_fits (i : Fin n) : i.val+1 < 2^(precision n+2) := by
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt i.isLt (PositionAttention.precision_bounds n).2.1)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem unpack_fits (h : AdviceGrid.FitsFormat b f) : unpack (pack (b+1) f) = f :=
  FloatAccumulator.unpack_pack _ h.1 h.2

private theorem score_fits (b : Nat) (v : Bool) : AdviceGrid.FitsFormat b (AdviceGrid.scoreFloat b v) := by
  have big := (Threshold.Prefix.roundedBit_fits b 1 true).1
  change 2^b / 1 ≤ PositionAttention.limit b at big
  have pos := Nat.two_pow_pos b
  change (Int.ofNat v.toNat).natAbs ≤ PositionAttention.limit b ∧ _ ≤ 2*PositionAttention.limit b
  simp only [AdviceGrid.scoreFloat]
  exact ⟨by exact Nat.le_trans v.toNat_le (Nat.le_trans pos (by simpa using big)), by change PositionAttention.limit b ≤ 2*_; omega⟩

def score (q k : state b) :=
  pack (b+1) (AdviceGrid.scoreFloat b (decide (position k ≤ position q)))

/-- The bounded power instruction also gives a total operation on bit
patterns which never occur as a rounded attention normalizer. -/
def normalizerWord (b : Nat) (f : GridFloat) : Nat :=
  (AdviceGrid.Local.wholeExpr (.var 2) (.var 2) (.var 4) (.var 3)).value
    (PrefixCounting.inputs 0 b f)

private theorem normalizerWord_correct (xs : List α) (p : α → Bool) (h : xs.length<2^b) :
    normalizerWord b (AdviceGrid.normalizer b xs p)=AdviceGrid.whole b (AdviceGrid.normalizer b xs p) := by
  apply AdviceGrid.Local.unscaleExpr_spec _ _ _ _ _ _ _ rfl rfl rfl
  change AdviceGrid.whole b _ ≤ PositionAttention.limit b
  rw [AdviceGrid.normalizer_correct _ _ h]
  have big := (roundedBit_fits b 1 true).1
  change 2^b/1≤PositionAttention.limit b at big
  exact Nat.le_trans (List.countP_le_length ..) (Nat.le_trans (Nat.le_of_lt h) (by simpa using big))

/-- Division returns the rounded weight for the score bit. Multiplication
projects the value bit from the key; a masked value has the same exponent
as the other rounded contributions, even when its mantissa is zero. -/
def arithmetic (b : Nat) : Arithmetic (width (b+1)) where
  divide a z := pack (b+1) (roundedBit b (normalizerWord b (unpack z)) (decide ((unpack a).mantissa ≠ 0)))
  multiply w k := if dataBit k then w else pack (b+1) (roundedBit b 0 false)

def layer (b : Nat) : Layer (b+1) where
  heads := 1
  score := fun _ => score
  activate := fun hs q => tag b (position q) (decide
    (PrefixCounting.decoder.value (PrefixCounting.inputs (position q) b (unpack (hs 0))) % 2 = 1))

def raw (x : Nat → Bool) : Word (n*1) := fun u => x (block u).val

private theorem embed_at (i : Fin n) (x : Nat → Bool) :
    token (embedded (embedding b) (raw x)) i = tag b (i.val+1) (x i.val) := by
  funext j
  simp [embedded,embedding,raw,token]

private theorem sum_words (words : Word (n*width (b+1))) (f : Nat → GridFloat)
    (fits : ∀ j : Fin n, AdviceGrid.FitsFormat b (f j.val))
    (eq : ∀ j : Fin n, token words j = pack (b+1) (f j.val)) :
    FloatSumCircuit.sumSpec words =
      FloatAddition.iteratedSum (b+2) (PositionAttention.limit b) ((List.range n).map f) := by
  unfold FloatSumCircuit.sumSpec
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_ofFn] at hj
  simp [eq,unpack_fits (fits ⟨j,hj⟩)]

def outputBit (i : Fin n) (b : Nat) := address i (Fin.castAdd (b+2) (0 : Fin (b+2)))

private theorem head_at (i : Fin n) (x : Nat → Bool) :
    let b := precision n
    let h := embedded (embedding b) (raw x)
    SharedDNF.AttentionHead.headValue (arithmetic b) score h i =
      pack (b+1) (PrefixCounting.head n (i.val+1) x) := by
  intro b h
  let keep := fun j => decide (j < i.val+1)
  let zs := AdviceGrid.normalizer b (List.range n) keep
  have scores (j : Fin n) : score (token h i) (token h j) =
      pack (b+1) (AdviceGrid.scoreFloat b (keep j.val)) := by
    simp only [h,embed_at,score]
    rw [position_tag (b:=b) (v:=x j.val) (pos_fits j),position_tag (b:=b) (v:=x i.val) (pos_fits i)]
    simp [keep,Nat.lt_succ_iff]
  have norm : SharedDNF.AttentionHead.normalizer score h i = pack (b+1) zs := by
    apply congrArg (pack (b+1))
    apply sum_words _ (fun j => AdviceGrid.scoreFloat b (keep j)) (fun _ => score_fits ..)
    intro j; funext t
    simpa only [token,SharedDNF.AttentionNormalization.scoreRow,SharedDNF.Embedding.block_address,
      SharedDNF.Embedding.offset_address] using congrFun (scores j) t
  apply congrArg (pack (b+1))
  let m := AdviceGrid.whole b zs
  let values := fun j => roundedBit b m (keep j && x j)
  have fit (j : Fin n) : AdviceGrid.FitsFormat b (values j.val) := by
    obtain ⟨hm,he⟩ := Threshold.Prefix.roundedBit_fits b m (keep j.val && x j.val)
    exact ⟨hm,by change (PositionAttention.limit b-b) ≤ 2*PositionAttention.limit b; omega⟩
  apply sum_words _ values fit
  intro j; funext t
  simp only [token,SharedDNF.AttentionHead.weightedRow,SharedDNF.Embedding.block_address,
    SharedDNF.Embedding.offset_address]
  rw [scores,norm]
  simp only [arithmetic,unpack_fits (score_fits b (keep j.val)),unpack_fits (f:=zs) (AdviceGrid.normalizer_fits ..)]
  simp only [h,embed_at,data_tag]
  rw [show normalizerWord b zs=AdviceGrid.whole b zs from normalizerWord_correct _ _ (by simpa using (PositionAttention.precision_bounds n).2.1)]
  cases hk : keep j.val <;> cases hx : x j.val <;>
    simp [values,hk,hx,AdviceGrid.scoreFloat,roundedBit,m]

theorem run_bit (i : Fin n) (x : Nat → Bool) :
    let b := precision n
    run (arithmetic b) [layer b] (embedded (embedding b) (raw x)) (outputBit i b) =
      ((List.range (i.val+1)).map x).foldr Bool.xor false := by
  intro b
  unfold run outputBit
  simp only [List.foldl_cons,List.foldl_nil,Layer.eval,SharedDNF.Embedding.block_address,SharedDNF.Embedding.offset_address]
  change dataBit ((layer b).activate _ _) = _
  simp only [layer,data_tag,embed_at]
  rw [position_tag (b:=b) (v:=x i.val) (pos_fits i), head_at i x,
    unpack_fits (f:=PrefixCounting.head n (i.val+1) x) (AdviceGrid.head_fits ..)]
  change decide (PrefixCounting.countAt n (i.val+1) x % 2 = 1) = _
  rw [PrefixCounting.countAt_correct i.isLt,←PrefixCounting.xor_of_count]
  simp [List.countP_map,Function.comp_def]

end Research.ParityBitModel
