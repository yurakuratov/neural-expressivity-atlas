import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ScoreWireTape

/-! Absolute addresses of state bits in the simulation from Theorem 1.
The outputs of the embedding and of every activation are the final
contiguous bank of gates. A score reader can recover these addresses
from the end of any preceding stack of layers. -/
namespace Threshold.Layout.ScoreWires
open SharedDNF (Word)
open SharedDNF.Transformer (Layer stack)
open SharedDNF.AttentionHead (Arithmetic Score)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAccumulator (width)

/-- Each output of a lookup is an OR gate in its final bank. -/
theorem dnf_tail (C : SharedDNF.Circuit k m) (base : Nat) (wire : Fin k → Nat) :
    m ≤ (Net.ofDNF C).size ∧
    ∀ i, output (Net.ofDNF C) base wire i = base+(Net.ofDNF C).size-m+i.val := by
  simp only [Net.ofDNF, Net.size, output]
  constructor
  · omega
  · intro i; omega

private theorem layer_tail (L : Layer s) (op : Arithmetic (width s)) (base : Nat) (wire : Fin (n*width s) → Nat) :
    n*width s ≤ (L.circuit n op).size ∧ ∀ i,
      output (L.circuit n op) base wire i = base+(L.circuit n op).size-n*width s+i.val := by
  unfold SharedDNF.Transformer.Layer.circuit Net.lookup
  simp only [Net.size, output, Net.ofDNF]
  constructor
  · omega
  · intro i; omega

private theorem stack_tail (op : Arithmetic (width s)) (ls : List (Layer s)) (base : Nat)
    (wire : Fin (n*width s) → Nat) (fits : n*width s ≤ base)
    (input : ∀ i, wire i = base-n*width s+i.val) :
    ∀ i, output (stack n op ls) base wire i = base+(stack n op ls).size-n*width s+i.val := by
  induction ls generalizing base wire with
  | nil => simpa [stack, output, Net.size] using input
  | cons L ls ih =>
    obtain ⟨enough,addr⟩ := layer_tail L op base wire
    simpa only [stack, output, Net.size, Nat.add_assoc] using
      ih (base+(L.circuit n op).size) (output (L.circuit n op) base wire) (by omega) addr

/-- State addresses after any number of layers, including the embedding alone. -/
theorem transformer_tail (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (ls : List (Layer s)) (base : Nat) (wire : Fin (n*k) → Nat) :
    let C := SharedDNF.Transformer.circuit n φ op ls
    n*width s ≤ C.size ∧ ∀ i, output C base wire i = base+C.size-n*width s+i.val := by
  let E := Net.ofDNF (SharedDNF.Embedding.circuit n φ)
  obtain ⟨enough,addr⟩ := dnf_tail (SharedDNF.Embedding.circuit n φ) base wire
  change n*width s ≤ E.size at enough
  refine ⟨Nat.le_trans enough (Nat.le_add_right ..),?_⟩
  simpa only [SharedDNF.Transformer.circuit, output, Net.size, Nat.add_assoc] using
    stack_tail op ls (base+E.size) (output E base wire) (by omega) addr

/-- Register 2 initially holds the first address after the preceding network.
Convert it to the first state address before resolving a raw score gate. -/
private def locate : Assign.Code 27 :=
  (Assign.Code.assign (.arith .times) 12 (.reg 0) (.reg 1)).seq
    ((Assign.Code.assign (.arith .minus) 2 (.reg 2) (.reg 12)).seq (Assign.set 12 (.const 0)))

def afterLayers (δ : LocalLookup.Program Q) (entry : Fin Q) := locate.block.seq (reader δ entry)

private theorem locate_run (xs : List Unit) (n p q endAddr gateBase g wanted : Nat)
    (fit : (inputRegs xs n p q endAddr gateBase g wanted).Fits M) (cap : n*p ≤ M) :
    Exec M locate.block (inputData xs n p q endAddr gateBase g wanted) []
      (inputData xs n p q (endAddr-n*p) gateBase g wanted) := by
  let d := inputRegs xs n p q endAddr gateBase g wanted
  have f (i : Fin 27) := fit i
  have nn : d.regs 0=n := rfl
  have pp : d.regs 1=p := rfl
  have ee : d.regs 2=endAddr := rfl
  have nn' : n ≤ M := f 0
  have pp' : p ≤ M := f 1
  have ee' : endAddr ≤ M := f 2
  have run := (locate.run d fit (by
    simp +decide [locate,Assign.Code.Safe,Assign.Code.eval,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Assign.set,Assign.Operand.val,LookupWires.reg_write,nn,pp,ee]
    omega)).1
  have after : locate.eval d = inputRegs xs n p q (endAddr-n*p) gateBase g wanted := by
    refine Data.eq_regs rfl ?_
    iterate 27
      refine Fin.cases (by rfl) ?_
    exact fun i => i.elim0
  rw [after] at run
  exact run

private theorem routed_reader (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (next start : Nat) (g : Fin (ScoreNet n score).size) (wanted : Nat) (xs : List Unit)
    (bankCap : (LookupWires.Arguments.mk (n*n) (p+p) q start g.val wanted).bound ≤ M)
    (enough : n*p ≤ next) (before : next ≤ start) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∃ out, Exec M (afterLayers δ entry) (inputData xs n p q next start g.val wanted) [] out ∧
      Result out (row (ScoreNet n score) start (fun j => next-n*p+j.val) g) wanted := by
  have endFits : next ≤ M := by
    unfold LookupWires.Arguments.bound at bankCap; dsimp only at bankCap; omega
  obtain ⟨out,run,fields⟩ := score_reader_exec δ entry score computes (next-n*p) start g wanted xs
    bankCap (by omega) spaceCap labels
  have original : (inputRegs xs n p q (next-n*p) start g.val wanted).Fits M :=
    fun i => (Assign.store_reg ..) ▸ run.start (Assign.reg i)
  have reset : (inputRegs xs n p q (next-n*p) start g.val wanted).write 2 next =
      inputRegs xs n p q next start g.val wanted := by
    refine Data.eq_regs rfl ?_
    iterate 3
      refine Fin.cases (by rfl) ?_
    exact fun _ => rfl
  have smaller := reset ▸ write_fits (i := 2) original endFits
  have prep := locate_run xs n p q next start g.val wanted smaller (by omega)
  exact ⟨_,.seq prep run,fields⟩

/-- The physical score reader agrees with the gate in the composite network
after the embedding and any supplied layer prefix. All addresses are global.
The caller supplies the address after the prefix and the relative gate index. -/
theorem after_layers_exec (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (ls : List (Layer s)) (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word (width s) → Word (width s) → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (g : Fin (ScoreNet n score).size) (wanted : Nat) (xs : List Unit)
    (base : Nat) (wire : Fin (n*k) → Nat)
    (bankCap : (LookupWires.Arguments.mk (n*n) (width s+width s) q
      (base+(SharedDNF.Transformer.circuit n φ op ls).size) g.val wanted).bound ≤ M)
    (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let C := SharedDNF.Transformer.circuit n φ op ls
    let next := base+C.size
    ∃ out, Exec M (afterLayers δ entry) (inputData xs n (width s) q next next g.val wanted) [] out ∧
      Result out (row (C.seq (ScoreNet n score)) base wire (Fin.natAdd C.size g)) wanted := by
  let C := SharedDNF.Transformer.circuit n φ op ls
  let next := base+C.size
  change (LookupWires.Arguments.mk _ _ _ next _ _).bound ≤ M at bankCap
  obtain ⟨enough,addr⟩ := transformer_tail φ op ls base wire
  change n*width s ≤ C.size at enough
  obtain ⟨out,run,fields⟩ := routed_reader δ entry score computes next next g wanted xs bankCap
    (by dsimp [next]; omega) (Nat.le_refl _) spaceCap labels
  refine ⟨_,run,?_⟩
  simp only [row,Fin.addCases_right]
  rw [funext addr]
  exact fields

/-- All heads at fixed length and precision occupy the same number of gates. -/
def headSpan (n s : Nat) :=
  let p := width s
  n*n*((p+p)+2^(p+p)+p) + n*n*((p+(p+p))+2^(p+(p+p))+p) +
    2*(n*(FloatSumCircuit.circuit n s).size)

theorem head_size (op : Arithmetic (width s)) (score : Score (width s)) :
    (SharedDNF.AttentionHead.circuit n s op score).size = headSpan n s := by
  rw [(SharedDNF.AttentionHead.cost ..).2, SharedDNF.AttentionScores.circuit_size]
  rfl

theorem bundle_size (f : Fin h → Net k m) (uniform : ∀ i, (f i).size=span) :
    (Net.bundle f).size = h*span := by
  induction h with
  | zero => simp [Net.bundle,Net.size]
  | succ h ih =>
    simp only [Net.bundle,Net.size,Nat.add_zero,uniform,ih (fun i => f i.succ) (fun i => uniform i.succ),
      Nat.succ_mul,Nat.add_comm]

/-- Gate count of a layer in terms of its head count and dimensions. -/
def layerSize (n s heads : Nat) :=
  let p := width s
  let k := (heads+1)*p
  heads*headSpan n s + n*(k+2^k+p)

theorem layer_size (op : Arithmetic (width s)) (L : Layer s) :
    (L.circuit n op).size = layerSize n s L.heads := by
  simp only [SharedDNF.Transformer.Layer.circuit,Net.size,Nat.zero_add,(Net.lookup_cost ..).2,
    bundle_size _ (fun _ => head_size ..),layerSize]

/-- Size of a transformer prefix from its shape. This address calculation
depends only on the number of heads per preceding layer. -/
def prefixSize (k n s : Nat) (heads : List Nat) :=
  n*(k+2^k+width s) + (heads.map (layerSize n s)).sum

theorem prefix_size (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s)) (ls : List (Layer s)) :
    (SharedDNF.Transformer.circuit n φ op ls).size = prefixSize k n s (ls.map Layer.heads) := by
  have counts : (stack n op ls).size = ((ls.map Layer.heads).map (layerSize n s)).sum := by
    induction ls with
    | nil => rfl
    | cons L ls ih => simp only [stack,Net.size,layer_size,ih,List.map_cons,List.sum_cons]
  simp only [SharedDNF.Transformer.circuit,Net.size,Net.ofDNF_size,SharedDNF.Embedding.circuit_size,counts,prefixSize]

private theorem seq_left (a : Net k m) (b : Net m o) (g : Fin a.size) :
    row (a.seq b) base wire (g.castAdd b.size) = row a base wire g := Fin.addCases_left ..
private theorem seq_right (a : Net k m) (b : Net m o) (g : Fin b.size) :
    row (a.seq b) base wire (Fin.natAdd a.size g) = row b (base+a.size) (output a base wire) g := Fin.addCases_right ..
private theorem fork_left (a : Net k m) (b : Net k o) (g : Fin a.size) :
    row (a.fork b) base wire (g.castAdd b.size) = row a base wire g := Fin.addCases_left ..
private theorem fork_right (a : Net k m) (b : Net k o) (g : Fin b.size) :
    row (a.fork b) base wire (Fin.natAdd a.size g) = row b (base+a.size) wire g := Fin.addCases_right ..

/-- Lift a gate in an equal-sized bundle member to its actual global row. -/
theorem bundle_row (f : Fin h → Net k m) (uniform : ∀ i, (f i).size=span)
    (i : Fin h) (g : Fin (f i).size) :
    ∃ j : Fin (Net.bundle f).size, j.val=i.val*span+g.val ∧
      ∀ base wire, row (Net.bundle f) base wire j = row (f i) (base+i.val*span) wire g := by
  induction h with
  | zero => exact i.elim0
  | succ h ih =>
    let rest := Net.bundle (fun t => f t.succ)
    revert g
    refine Fin.cases (fun g => ?_) (fun i g => ?_) i
    · refine ⟨(g.castAdd rest.size).castAdd 0, by simp, ?_⟩
      intro base wire
      calc
        _ = row ((f 0).fork rest) base wire (g.castAdd rest.size) := seq_left _ _ _
        _ = row (f 0) base wire g := fork_left _ _ _
        _ = _ := by simp
    · obtain ⟨j,num,atGate⟩ := ih (fun t => f t.succ) (fun t => uniform t.succ) i g
      refine ⟨(Fin.natAdd (f 0).size j).castAdd 0, ?_, ?_⟩
      · change (f 0).size+j.val=(i.val+1)*span+g.val
        rw [num,uniform,Nat.succ_mul]; omega
      · intro base wire
        calc
          _ = row ((f 0).fork rest) base wire (Fin.natAdd (f 0).size j) := seq_left _ _ _
          _ = row rest (base+(f 0).size) wire j := fork_right _ _ _
          _ = row (f i.succ) (base+(f 0).size+i.val*span) wire g := atGate ..
          _ = _ := by simp [uniform,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem head_score_row (op : Arithmetic (width s)) (score : Score (width s)) (g : Fin (ScoreNet n score).size) :
    ∃ j : Fin (SharedDNF.AttentionHead.circuit n s op score).size, j.val=g.val ∧
      ∀ base wire, row (SharedDNF.AttentionHead.circuit n s op score) base wire j = row (ScoreNet n score) base wire g := by
  refine ⟨((Fin.natAdd 0 g).castAdd _).castAdd _,by simp,?_⟩
  intro base wire
  calc
    _ = row (SharedDNF.AttentionHead.context n s score) base wire ((Fin.natAdd 0 g).castAdd _) := seq_left _ _ _
    _ = row ((Net.wires id).fork (ScoreNet n score)) base wire (Fin.natAdd 0 g) := seq_left _ _ _
    _ = row (ScoreNet n score) (base+0) wire g := fork_right _ _ _
    _ = _ := by rw [Nat.add_zero]

/-- Gate index of a score lookup inside a particular head of the next layer. -/
theorem in_layer (L : Layer s) (op : Arithmetic (width s)) (i : Fin L.heads)
    (g : Fin (ScoreNet n (L.score i)).size) :
    ∃ t : Fin (L.circuit n op).size, t.val=i.val*headSpan n s+g.val ∧
      ∀ base wire, row (L.circuit n op) base wire t =
        row (ScoreNet n (L.score i)) (base+i.val*headSpan n s) wire g := by
  obtain ⟨j,offset,head⟩ := head_score_row op (L.score i) g
  obtain ⟨u,num,member⟩ := bundle_row (fun i => SharedDNF.AttentionHead.circuit n s op (L.score i))
    (fun _ => head_size ..) i j
  refine ⟨(Fin.natAdd 0 u).castAdd _,by change 0+u.val=_; rw [Nat.zero_add,num,offset],?_⟩
  intro base wire
  simp only [SharedDNF.Transformer.Layer.circuit,row,Fin.addCases_left,Fin.addCases_right,
    Net.size,Nat.add_zero,member,head]

/-- For any head of the next layer, the reader returns the gate fields and
absolute source in the actual composed circuit. The two starting addresses
are the preceding layer's end and the selected head's start. -/
theorem layer_head_exec (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s)) (ls : List (Layer s))
    (L : Layer s) (i : Fin L.heads) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup (L.score i) w)))
    (g : Fin (ScoreNet n (L.score i)).size) (wanted : Nat) (xs : List Unit) (base : Nat) (wire : Fin (n*k) → Nat)
    (bankCap : (LookupWires.Arguments.mk (n*n) (width s+width s) (width s)
      (base+(SharedDNF.Transformer.circuit n φ op ls).size+i.val*headSpan n s) g.val wanted).bound ≤ M)
    (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let C := SharedDNF.Transformer.circuit n φ op ls
    let next := base+C.size
    let start := next+i.val*headSpan n s
    ∃ t : Fin (C.seq (L.circuit n op)).size, base+t.val=start+g.val ∧
      ∃ out, Exec M (afterLayers δ entry) (inputData xs n (width s) (width s) next start g.val wanted) [] out ∧
        Result out (row (C.seq (L.circuit n op)) base wire t) wanted := by
  let C := SharedDNF.Transformer.circuit n φ op ls
  let next := base+C.size
  let start := next+i.val*headSpan n s
  obtain ⟨t,num,actual⟩ := in_layer L op i g
  refine ⟨Fin.natAdd C.size t,by change base+(C.size+t.val)=start+g.val; dsimp [start,next]; omega,?_⟩
  obtain ⟨enough,addr⟩ := transformer_tail φ op ls base wire
  change n*width s ≤ C.size at enough
  obtain ⟨out,run,fields⟩ := routed_reader δ entry (L.score i) computes next start g wanted xs bankCap
    (by dsimp [next]; omega) (Nat.le_add_right ..) spaceCap labels
  refine ⟨out,run,?_⟩
  change Result out (row (C.seq (L.circuit n op)) base wire (Fin.natAdd C.size t)) wanted
  rw [seq_right,actual,funext addr]
  exact fields

/-- Registers 12 and 14 supply the head number and gate count per head.
Register 2 supplies the end of the preceding transformer. -/
def headInput (xs : List Unit) (n p next index span gate wanted : Nat) :=
  ((inputRegs xs n p p next 0 gate wanted).write 12 index).write 14 span

private def selectHead : Assign.Code 27 := [
  Assign.Code.assign (.arith .times) 11 (.reg 12) (.reg 14),
  Assign.Code.assign (.arith .plus) 11 (.reg 2) (.reg 11),
  Assign.set 12 (.const 0), Assign.set 14 (.const 0)].foldr .seq .skip

def headReader (δ : LocalLookup.Program Q) (entry : Fin Q) := selectHead.block.seq (afterLayers δ entry)

/-- Select the head on the work tapes, then read its gate in the complete
layer. The register inputs use numerical dimensions and the layer profile. -/
theorem select_head_exec (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s)) (ls : List (Layer s))
    (L : Layer s) (i : Fin L.heads) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup (L.score i) w)))
    (g : Fin (ScoreNet n (L.score i)).size) (wanted : Nat) (xs : List Unit) (base : Nat) (wire : Fin (n*k) → Nat)
    (bankCap : (LookupWires.Arguments.mk (n*n) (width s+width s) (width s)
      (base+prefixSize k n s (ls.map Layer.heads)+i.val*headSpan n s) g.val wanted).bound ≤ M)
    (headCap : i.val ≤ M) (spanCap : headSpan n s ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let C := SharedDNF.Transformer.circuit n φ op ls
    let next := base+prefixSize k n s (ls.map Layer.heads)
    ∃ t : Fin (C.seq (L.circuit n op)).size, base+t.val=next+i.val*headSpan n s+g.val ∧
      ∃ out, Exec M (headReader δ entry)
        (Assign.store (headInput xs n (width s) next i.val (headSpan n s) g.val wanted)) [] out ∧
        Result out (row (C.seq (L.circuit n op)) base wire t) wanted := by
  rw [← prefix_size φ op ls] at bankCap ⊢
  let next := base+(SharedDNF.Transformer.circuit n φ op ls).size
  let span := headSpan n s
  let start := next+i.val*span
  let target := inputRegs xs n (width s) (width s) next start g.val wanted
  let d := headInput xs n (width s) next i.val span g.val wanted
  obtain ⟨t,num,out,run,fields⟩ := layer_head_exec φ op ls L i δ entry computes g wanted xs base wire bankCap spaceCap labels
  have lim : start ≤ M := by unfold LookupWires.Arguments.bound at bankCap; dsimp only at bankCap; dsimp [start,next,span]; omega
  have fit : target.Fits M := fun r => (Assign.store_reg ..) ▸ run.start (Assign.reg r)
  have reset : ((target.write 11 0).write 12 i.val).write 14 span = d := by
    refine Data.eq_regs rfl ?_
    iterate 27
      refine Fin.cases (by rfl) ?_
    exact fun t => t.elim0
  have df : d.Fits M := reset ▸ write_fits (write_fits (write_fits fit (Nat.zero_le _)) headCap) spanCap
  have a : d.regs 2=next := rfl
  have b : d.regs 12=i.val := rfl
  have c : d.regs 14=span := rfl
  have setup := (selectHead.run d df (by
    simp +decide [selectHead,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,
      Assign.Operation.value,SharedDNF.UniformDNF.Controller.Op.apply,Assign.set,LookupWires.reg_write,a,b,c]
    dsimp [start] at lim; omega)).1
  have correct : selectHead.eval d=target := by
    refine Data.eq_regs rfl ?_
    iterate 27
      refine Fin.cases (by rfl) ?_
    exact fun t => t.elim0
  rw [correct] at setup
  exact ⟨t,num,out,.seq setup run,fields⟩

#print axioms prefix_size
#print axioms select_head_exec
#print axioms layer_head_exec
#print axioms transformer_tail
#print axioms after_layers_exec
end Threshold.Layout.ScoreWires
