import Research.ParityUniform

/-! A conventional single-output decision family. For positive lengths the
writer stops at the final token's parity port. The empty word has no token,
so the same program writes a two-gate circuit for false. -/
namespace Research.ParityDecision
open Threshold Threshold.Layout Threshold.Layout.TapeWriter
open SharedDNF.UniformDNF.Controller.CounterMachine
open ParityBitModel ParityUniform
open FloatAccumulator (width)
open Threshold.Prefix.PositionAttention (precision)
open TransformerSetup (budget setup_frame)

private def emptyAnswer (n : Nat) : Prefix.Circuit (n*1) (n*1+1+1) :=
  (baseCircuit (n*1)).snoc ⟨.atMost,0,[Fin.last (n*1)]⟩ (Nat.zero_le _)

def decision (n : Nat) : (g : Nat) × Prefix.Circuit (n*1) (g+1) :=
  if hn : 0<n then Prefix.focus (compile (net n)) (prefixPort ⟨n-1,by omega⟩)
  else ⟨n*1+1,emptyAnswer n⟩

private def literal (s : List Symbol) : Block R := s.foldr (fun t tail => (Block.emit t).seq tail) .skip
private theorem literal_run (s : List Symbol) (h : d.Fits M) : Exec M (literal (R:=R) s) d s d := by
  induction s with
  | nil => exact .skip h
  | cons a s ih => exact (Exec.emit h).seq ih

private def chooseRows (body : Block (R+1)) : Block (R+1) :=
  .branch (.dec 0) ((Block.inc 0).seq body) (literal ((Prefix.encode (emptyAnswer 0)).map symbol))

private theorem choose_positive (d : Data R) (hn : n>0)
    (go : Exec M body (d.push n) ts e) : Exec M (chooseRows body) (d.push n) ts e := by
  cases n with
  | zero => contradiction
  | succ n =>
    have fit : d.Fits M := fun j => go.start j.succ
    exact .yes go.start (front_take d n) ((front_inc d (go.start 0) fit).seq go)

private def selected : Dimensions.Formula := Dimensions.stateWidth rule * (Shape.bin .minus (.var .length) 1)
private def jobs := TransformerSetup.jobs rule 1 [1] selected
private def scratch := LocalBanks.readerScratch rule 1 [1]
private def reader : Block (SavedGateCall.rank scratch+1) := LocalBanks.savedReader rule 1 [1] embeddingBank banks
private def assembleRows (js : List Dimensions.Binding) (a : Nat) (code : Block (SavedGateCall.rank a+1)) :=
  emitCircuit (R:=TransformerSetup.registers js (Callback.work a+5)) (Callback.metadata js a code) (Callback.source js a code)
private def rows := assembleRows jobs scratch reader

/-- A finite binary-tape program independent of the input length. -/
def writer : Block (TransformerSetup.registers jobs (Callback.work scratch+5)+9) :=
  (TransformerSetup.program jobs (Callback.work scratch+5)).seq
    (chooseRows (R:=TransformerSetup.registers jobs (Callback.work scratch+5)+8) rows)

private theorem target_eq (hn : 0<n) :
    (TransformerSetup.target rule 1 [1] selected).value (Dimensions.fields n)=
      (prefixPort (n:=n) ⟨n-1,by omega⟩).val := by
  let b := precision n
  have ends : (Dimensions.prefixEnd rule 1 [1]).value (Dimensions.fields n)=n*1+1+(net n).size := by
    rw [Dimensions.prefix_value,field_width]
    exact congrArg (n*1+1+·) (ScoreWires.prefix_size (n:=n) (embedding b) (arithmetic b) [layer b]).symm
  change (Dimensions.prefixEnd rule 1 [1]).value _-n*(Dimensions.stateWidth rule).value _+
    (Dimensions.stateWidth rule).value _*(n-1)=_
  rw [ends,Dimensions.stateWidth_value,field_width,prefix_address]

private theorem start_bounds (d : Data R) (ok : (start d n l).Fits M) : n≤M ∧ l≤M :=
  ⟨ok 0,ok (0 : Fin (_+1)).succ⟩

private theorem physical_family :
    ∃ A, ∀ xs : List Unit, let n := xs.length
      ∃ stop, Steps (physicalStep writer.program) (Within (A*(n.log2+2)+2))
        (encode ((cold xs).atPC (writer.asm Fin.succ 0).entry))
        ((Prefix.encode (decision n).2).map symbol) stop ∧ physicalStep writer.program stop=none := by
  obtain ⟨L,locals⟩ := local_programs
  obtain ⟨P,poly,raw⟩ := LocalBanks.saved_transformer rule 1 [1] embeddingBank banks L
  obtain ⟨A,space⟩ := ((TransformerSetup.budget_poly jobs).plus (poly.plus (.constant 1))).log_bound
  refine ⟨A,fun xs => ?_⟩
  let n := xs.length
  let M := budget jobs n+(P n+1)
  let target := (TransformerSetup.target rule 1 [1] selected).value (Dimensions.fields n)
  let count := target-n*1+1
  have header : Dimensions.applyBindings n jobs (Assign.zeros 32)=TransformerSetup.headerValues n (n*1) count target := rfl
  obtain ⟨d,setup,empty,len,num,tgt,clean⟩ := setup_frame jobs (Callback.work scratch+5) xs _ _ _ header
  have init := setup.mono (show budget jobs n≤M from Nat.le_add_right ..)
  have fit (j) : d.regs j≤M := init.finish j.succ.succ.succ.succ.succ.succ.succ.succ.succ
  suffices trace : ∃ e, Exec M writer (cold xs) ((Prefix.encode (decision n).2).map symbol) e by
    obtain ⟨_,go⟩ := trace
    obtain ⟨path,halt⟩ := compiled_run go
    exact ⟨_,path.mono (fun _ h i => Nat.le_trans (h i) (Nat.add_le_add_right (space n) 2)),halt⟩
  by_cases hn : 0<n
  · let i : Fin n := ⟨n-1,by omega⟩
    have addr : target=(prefixPort i).val := target_eq hn
    have extent := (prefixPort i).isLt
    have upper : target<n*1+1+(net n).size := addr ▸ extent
    have countEq : count=min (net n).size (target-n*1)+1 := by unfold count; rw [Nat.min_eq_right (by omega)]
    have tail := (ScoreWires.transformer_tail (n:=n) (embedding (precision n)) (arithmetic (precision n))
      [layer (precision n)] (n*1+1) Fin.val).1
    change n*width (precision n+1)≤(net n).size at tail
    have lower : n*1≤target := by rw [addr,prefix_address]; omega
    have supply := Callback.supplies_net jobs scratch reader (net n) target n M d fit empty len num tgt clean
      (by dsimp [M]; omega) lower (by
        intro u slot valid
        have readerOK := raw n
        dsimp only at readerOK
        rw [field_width] at readerOK
        obtain ⟨out,go,inp,res⟩ := readerOK _ _ _ rfl (locals n) u slot valid []
        unfold reader scratch
        exact ⟨out,go.mono (by dsimp [M]; omega),inp,res⟩)
    rw [countEq] at init
    have ⟨hi,hg⟩ := start_bounds d init.finish
    have run := emitCircuit_run supply fit (n:=n*1) hi hg
      (fun j => outputRow_valid _ _ _ _ j)
    rw [addr] at run
    unfold prefixPort at run
    rw [outputRow_trace (net n) (outputBit i (precision n)) _ (fun _ => rfl)] at run
    have pos := choose_positive _ (show 0<n*1 by omega) run
    rw [addr] at init
    refine ⟨start d 0 0,?_⟩
    rw [decision,dite_eq_left hn]
    exact init.seq pos
  · have zero : n=0 := by omega
    have start0 : n*1=0 := by omega
    rw [start0] at init
    have branch : Exec M (chooseRows (R:=TransformerSetup.registers jobs (Callback.work scratch+5)+8) rows) (start d 0 count) ((Prefix.encode (emptyAnswer 0)).map symbol) (start d 0 count) :=
      .no (front_empty _) (literal_run _ init.finish)
    refine ⟨start d 0 count,?_⟩
    rw [zero]
    exact init.seq branch

/-- Logspace-uniform TC⁰ for the decision bit. The same finite generator
halts at every unary length; its emitted circuit decides odd Hamming weight
at its last gate, including length zero. -/
theorem uniform_decision_parity :
    ∃ A P, Polynomial P ∧ ∀ xs : List Unit, let n := xs.length
      let c := decision n
      (∃ stop, Steps (physicalStep writer.program) (Within (A*(n.log2+2)+2))
        (encode ((cold xs).atPC (writer.asm Fin.succ 0).entry))
        ((Prefix.encode c.2).map symbol) stop ∧ physicalStep writer.program stop=none) ∧
      c.1+1≤P n ∧ Prefix.levels c.2 (Fin.last c.1)≤52 ∧
      ∀ x : Nat → Bool, Prefix.readCVP (Prefix.cvp c.2 (raw x)) =
        some (((List.range n).map x).foldr Bool.xor false) := by
  obtain ⟨A,emit⟩ := physical_family
  obtain ⟨_,P,poly,bound⟩ := uniform_prefix_parity
  refine ⟨A,fun n => P n+2,poly.plus (.constant 2),fun xs => ⟨emit xs,?_⟩⟩
  let n := xs.length
  obtain ⟨_,size,ports⟩ := bound xs
  by_cases hn : 0<n
  · let i : Fin n := ⟨n-1,by omega⟩
    have spec (x : Nat → Bool) := Prefix.focus_spec (compile (net n)) (raw x) (prefixPort i)
    change _≤P n+2 ∧ _ ∧ _
    change (decision n).1+1≤P n+2 ∧ Prefix.levels (decision n).2 (Fin.last _)≤52 ∧ ∀ x : Nat → Bool, Prefix.readCVP (Prefix.cvp (decision n).2 (raw x))=some (((List.range n).map x).foldr Bool.xor false)
    rw [decision,dite_eq_left hn]
    have h := (spec (fun _ => false)).2
    have depth := (ports i).1
    change n*1+1+(net n).size≤P n at size
    change _≤52 at depth
    have lim : max (n*1+1) (n*1+1+(net n).size)≤P n+2 := by omega
    refine ⟨Nat.le_trans h.2 lim,Nat.le_trans h.1 (Nat.max_le.mpr ⟨by decide,depth⟩),fun x => ?_⟩
    rw [Prefix.readCVP_last]
    have hi : i.val+1=n := by dsimp [i]; omega
    exact congrArg some (((spec x).1.trans ((ports i).2 x)).trans (by rw [hi]))
  · have zero : xs.length=0 := by change n=0; omega
    rw [zero]
    change 2 ≤ P 0+2 ∧ Prefix.levels (emptyAnswer 0) (Fin.last 1)≤52 ∧ _
    refine ⟨by omega,?_,fun x => ?_⟩
    · simp only [emptyAnswer,baseCircuit,Prefix.levels,Prefix.appendValue,Fin.lastCases_last,Prefix.GateLevel,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil]; decide
    · rw [Prefix.readCVP_last]
      change some (Prefix.eval (emptyAnswer 0) (raw x) (Fin.last 1))=some false
      simp only [emptyAnswer,baseCircuit,Prefix.eval,Prefix.appendValue,Fin.lastCases_last,Gate.eval,List.countP_cons,List.countP_nil]
      simp

/-- Feed the actual finite input word to the generated circuit's parser. -/
theorem decides_word (xs : List Bool) :
    let bit := fun i : Nat => xs[i]?.getD false
    Prefix.readCVP (Prefix.cvp (decision xs.length).2 (raw bit))=some (xs.foldr Bool.xor false) := by
  intro bit
  let unary := List.replicate xs.length ()
  obtain ⟨_,_,_,cert⟩ := uniform_decision_parity
  have h := (cert unary).2.2.2 bit
  let read := fun n : Nat => Prefix.readCVP (Prefix.cvp (decision n).2 (raw bit))
  change read unary.length=some (((List.range unary.length).map bit).foldr Bool.xor false) at h
  change read xs.length=_
  rw [show unary.length=xs.length from List.length_replicate] at h
  have input : (List.range xs.length).map bit=xs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [bit,List.getElem?_eq_getElem hi]
  rw [input] at h
  exact h

#print axioms decides_word
#print axioms uniform_decision_parity
end Research.ParityDecision
