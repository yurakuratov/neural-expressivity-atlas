import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LayerScoreRouting
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.NonuniformTC0
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterTable

/-! Logspace access to a score gate after an arbitrary fixed-depth prefix.
The dimension registers are initialized with the head size and prefix size;
the reader itself resolves the head number and the query/key input wires. -/
namespace Threshold.Layout.ScoreWires
open SharedDNF (Word)
open SharedDNF.Transformer (Layer sizeBound)
open SharedDNF.AttentionHead (Arithmetic)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAccumulator (width)

private def envelope (k K d c n : Nat) :=
  n*k+1+sizeBound k K (d+1) c n+n*n+K

private theorem envelope_poly (k K d c : Nat) : Polynomial (envelope k K d c) :=
  .plus (.plus (.plus (.plus (.times .variable (.constant k)) (.constant 1))
    (SharedDNF.Transformer.sizeBound_polynomial ..)) (.times .variable .variable)) (.constant K)

private theorem limits (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (ls : List (Layer s)) (L : Layer s) (i : Fin L.heads) (g : Fin (ScoreNet n (L.score i)).size)
    (hp : width s ≤ c*n.log2) (heads : ∀ l ∈ L::ls, l.heads ≤ K) (hw : wanted ≤ lookupArity (width s+width s)) :
    let B := envelope k K ls.length c n
    let start := n*k+1+prefixSize k n s (ls.map Layer.heads)+i.val*headSpan n s
    start ≤ B ∧ headSpan n s ≤ B ∧ i.val ≤ B ∧ n*n ≤ B ∧ width s ≤ B ∧ wanted ≤ B := by
  have snoc (a : List Nat) (v : Nat) : (a++[v]).sum = a.sum+v := by
    induction a with
    | nil => simp
    | cons x a ih => simp [ih,Nat.add_assoc]
  have sizes := (SharedDNF.Transformer.theorem_one φ op (ls++[L]) hp (by
    intro l h; apply heads; simpa [List.mem_append,or_comm] using h)).2.1
  rw [prefix_size] at sizes
  simp only [List.length_append,List.length_singleton,prefixSize,List.map_append,List.map_cons,List.map_nil,
    snoc] at sizes
  have hi := i.isLt
  have hk := heads L (by simp)
  have used := Nat.mul_le_mul_right (headSpan n s) (Nat.le_of_lt hi)
  have span := Nat.le_mul_of_pos_left (headSpan n s) (by omega : 0<L.heads)
  have nonempty : 0<n := by
    cases n with
    | zero =>
      have bad := g.isLt
      change g.val < (0+0*(width s+width s))+(0*2^(width s+width s)+0*width s) at bad
      simp at bad
    | succ n => exact Nat.succ_pos _
  have copies : 0<n*n := Nat.mul_pos nonempty nonempty
  have terms : 2^(width s+width s) ≤ n*n*((width s+width s)+2^(width s+width s)+width s) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ copies)
  have bits : width s+width s ≤ 2^(width s+width s) := Nat.le_of_lt Nat.lt_two_pow_self
  have positive := Nat.two_pow_pos (width s+width s)
  have cap : lookupArity (width s+width s) ≤ headSpan n s := by simp only [lookupArity, Nat.max_eq_right bits, Nat.max_eq_right positive, headSpan]; omega
  have pcap : width s ≤ headSpan n s := by dsimp only [headSpan]; omega
  dsimp only [layerSize] at sizes
  dsimp only [envelope,prefixSize]
  omega

/-- Starting with binary dimension and request registers, all 32 physical
work tapes stay logarithmic in the unary problem length. The constant is
uniform over all layers and local functions of the specified shape bounds. -/
theorem head_logspace (k K d c L Q : Nat) :
    ∃ A, ∀ {n s} (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
      (ls : List (Layer s)) (layer : Layer s) (i : Fin layer.heads) (δ : LocalLookup.Program Q) (entry : Fin Q)
      (g : Fin (ScoreNet n (layer.score i)).size) (wanted : Nat) (xs : List Unit),
      ls.length = d → (∀ l ∈ layer::ls, l.heads ≤ K) → width s ≤ c*n.log2 →
      wanted ≤ lookupArity (width s+width s) →
      (∀ w, Answers δ (L*((width s+width s)+1)) entry w
        (List.ofFn (SharedDNF.AttentionScores.lookup (layer.score i) w))) →
      let C := SharedDNF.Transformer.circuit n φ op ls
      let base := n*k+1
      let next := base+prefixSize k n s (ls.map Layer.heads)
      let b := headReader δ entry
      let pc := (b.table Fin.succ 0).entry
      let initial := Assign.store (headInput xs n (width s) next i.val (headSpan n s) g.val wanted)
      ∃ t : Fin (C.seq (layer.circuit n op)).size, base+t.val=next+i.val*headSpan n s+g.val ∧
        ∃ out, Steps (physicalStep b.tableProgram) (Within (A*(n.log2+2)+6))
          (encode (initial.atPC pc)) [] (encode (out.atPC 0)) ∧
          physicalStep b.tableProgram (encode (out.atPC 0)) = none ∧
          Result out (netRow (C.seq (layer.circuit n op)) t) wanted := by
  obtain ⟨D,bound⟩ := (envelope_poly k K d c).power_bound
  let coeff := D+(L+1)*(c+c+1)+(Q+2)*3
  refine ⟨2*coeff,?_⟩
  intro n s φ op ls layer i δ entry g wanted xs length heads hp slot computes
  let b := coeff*(n.log2+2)
  have lim := limits φ op ls layer i g hp heads slot
  rw [length] at lim
  obtain ⟨poly,small,tape,finite⟩ := LookupWires.log_budget n D L Q (c+c) (width s+width s) (by
    rw [Nat.add_mul (c) c]; exact Nat.add_le_add (Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.le_succ _))) (Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  have B : envelope k K d c n ≤ 2^b := Nat.le_trans (bound n) poly
  obtain ⟨addr,span,idx,pairs,pwidth,ord⟩ := lim
  have wide : 2^b ≤ 2^(2*b+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have stacks : 3^(L*(width s+width s+1)) ≤ 2^(2*b+4) := calc
    _ ≤ (2^2)^_ := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(L*(width s+width s+1))) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change L*(width s+width s+1) ≤ b at tape; omega)
  obtain ⟨t,num,out,run,fields⟩ := select_head_exec φ op ls layer i δ entry computes g wanted xs (n*k+1) Fin.val
    (LookupWires.bound_bits _ small (Nat.le_trans pairs B) (Nat.le_trans pwidth B) (Nat.le_trans addr B) (Nat.le_trans ord B))
    (Nat.le_trans idx (Nat.le_trans B wide)) (Nat.le_trans span (Nat.le_trans B wide)) stacks (Nat.le_trans finite wide)
  obtain ⟨path,halt⟩ := compiled_run run
  refine ⟨t,num,out,?_,?_,fields⟩
  ·
    rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    simpa only [Nat.log2_two_pow,b,coeff,Nat.mul_assoc,Nat.add_assoc] using! path
  · rw [tableProgram_eq]; exact halt

#print axioms head_logspace
end Threshold.Layout.ScoreWires
