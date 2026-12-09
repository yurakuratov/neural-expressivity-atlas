import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryScoreReader

/-! Metadata and source queries in the prefix serialization of a selected
attention score bit. The first gate is the shared true constant. A false
OR with no matches is encoded by negating that constant. -/
namespace Threshold.Layout.ScoreWires
open SharedDNF (Word)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine
open LookupWires (reg_write)

private def trueGate : Assign.Code 27 := [
  Assign.set 8 (.const 0), Assign.set 9 (.const 0), Assign.set 6 (.const 0)
  ].foldr .seq .skip

private def falseGate : Assign.Code 27 := [
  Assign.set 8 (.const 1), Assign.set 9 (.const 0), Assign.set 6 (.const 1),
  .assign (.arith .times) 7 (.reg 0) (.reg 1)
  ].foldr .seq .skip

private def normalize : Assign.Code 27 := (Assign.Code.assign (.arith .minus) 13 (.reg 9) (.reg 6)).seq
  (.ifZero 13 .skip (.ifZero 8 falseGate trueGate))

def prefixReader (δ : LocalLookup.Program Q) (entry : Fin Q) : Block 32 :=
  .branch (.dec (Assign.reg (13 : Fin 27))) ((reader δ entry).seq normalize.block) trueGate.block

private theorem normalize_run (d : Data 27) (g : Row) (fit : d.Fits M)
    (one : 1 ≤ M) (base : d.regs 0*d.regs 1 ≤ M) (fields : Result (Assign.store d) g wanted) :
    ∃ out, Exec M normalize.block (Assign.store d) [] (Assign.store out) ∧
      Result (Assign.store out) (g.normalized (d.regs 0*d.regs 1)) wanted := by
  rcases fields with ⟨dir,cut,count,source⟩
  simp only [Assign.store_reg] at dir cut count source
  have f (i : Fin 27) := fit i
  by_cases ok : g.cutoff ≤ g.arity
  · have zero : d.regs 9-d.regs 6=0 := by rw [cut,count]; omega
    have run := (normalize.run d fit (by
      simp +decide [normalize,Assign.Code.Safe,Assign.Code.eval,Assign.Operation.value,Op.apply,Assign.Operand.val,reg_write,zero]
      exact ⟨f 9,f 6⟩)).1
    refine ⟨_,run,?_⟩
    rw [show g.normalized (d.regs 0*d.regs 1)=g by simp [Row.normalized,ok]]
    simpa +decide [Result,normalize,Assign.Code.eval,Assign.Operation.value,Op.apply,
      Assign.Operand.val,reg_write,zero] using (show Result (Assign.store d) g wanted from ⟨dir,cut,count,source⟩)
  · have pos : d.regs 9-d.regs 6≠0 := by rw [cut,count]; omega
    have diff := Nat.le_trans (Nat.sub_le (d.regs 9) (d.regs 6)) (f 9)
    cases flag : g.direction with
    | atLeast =>
      have isZero : d.regs 8=0 := by simpa [flag] using dir
      have run := (normalize.run d fit (by
        simp +decide [normalize,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,Assign.Operation.value,
          Op.apply,reg_write,pos,isZero,falseGate,List.foldr,Assign.set,one,base,f,diff])).1
      refine ⟨_,run,?_⟩
      rw [show g.normalized (d.regs 0*d.regs 1) = ⟨.atMost,0,1,fun _ => d.regs 0*d.regs 1⟩ by simp [Row.normalized,ok,flag]]
      simp +decide [Result,normalize,Assign.Code.eval,Assign.Operation.value,Op.apply,
        Assign.Operand.val,reg_write,pos,isZero,falseGate,List.foldr,Assign.set]
    | atMost =>
      have nonzero : d.regs 8=1 := by simpa [flag] using dir
      have run := (normalize.run d fit (by
        simp +decide [normalize,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,Assign.Operation.value,
          Op.apply,reg_write,pos,nonzero,trueGate,List.foldr,Assign.set,f,diff])).1
      refine ⟨_,run,?_⟩
      rw [show g.normalized (d.regs 0*d.regs 1) = ⟨.atLeast,0,0,Fin.elim0⟩ by simp [Row.normalized,ok,flag]]
      simp +decide [Result,normalize,Assign.Code.eval,Assign.Operation.value,Op.apply,
        Assign.Operand.val,reg_write,pos,nonzero,trueGate,List.foldr,Assign.set]


/-- Rows up to an absolute gate address, including the shared constant. -/
def cutCount (n : Nat) (score : Word p → Word p → Word q) (target : Nat) :=
  min (ScoreNet n score).size (target-n*p)+1

def cutRow (score : Word p → Word p → Word q) (target : Nat) : Fin (cutCount n score target) → Row :=
  outputRow (n*p) (ScoreNet n score).size target (netRow (ScoreNet n score))

def prefixCount (n : Nat) (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) :=
  cutCount n score (port (ScoreNet n score) bit).val

def prefixRow (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) : Fin (prefixCount n score bit) → Row :=
  cutRow score (port (ScoreNet n score) bit).val

theorem score_port (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) :
    (port (ScoreNet n score) bit).val = n*p+1+(n*n)*(p+p)+(n*n)*2^(p+p)+bit.val := by
  simp [port,ScoreNet,Net.ofDNF,SharedDNF.AttentionScores.circuit,output,Net.size,SharedDNF.Circuit.rewireInputs,
    SharedDNF.Embedding.circuit,Nat.add_assoc]

private theorem retarget (xs : List Unit) (n p q base g wanted newGate : Nat) :
    (inputRegs xs n p q 0 base g wanted).write 13 newGate = inputRegs xs n p q 0 base newGate wanted := by
  refine Data.eq_regs rfl ?_
  iterate 27
    refine Fin.cases (by rfl) ?_
  exact fun e => e.elim0

theorem fits_input (xs : List Unit) (n p q base g wanted : Nat)
    (hn : n ≤ M) (hp : p ≤ M) (hq : q ≤ M) (hb : base ≤ M) (hg : g ≤ M) (hw : wanted ≤ M) :
    (inputRegs xs n p q 0 base g wanted).Fits M := by
  have named : (LookupWires.named ⟨0,0,q,base,g,wanted⟩ xs).Fits M := by
    intro a; simp only [LookupWires.named]; split <;> omega
  exact push_fits hn (push_fits hp (push_fits (Nat.zero_le _) (Assign.store_fits named)))

/-- Read a normalized row of the score bank up to any gate address.
Taking the last physical address covers banks with zero output columns. -/
theorem cut_exec (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (target : Nat) (past : n*p ≤ target) (j : Fin (cutCount n score target)) (wanted : Nat) (xs : List Unit)
    (cap : (LookupWires.Arguments.mk (n*n) (p+p) q (n*p+1) j.val wanted).bound ≤ M)
    (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∃ out : Data 27, Exec M (prefixReader δ entry) (inputData xs n p q 0 (n*p+1) j.val wanted) [] (Assign.store out) ∧
      Result (Assign.store out) (cutRow score target j) wanted := by
  have bound := cap
  unfold LookupWires.Arguments.bound at bound
  dsimp only at bound
  have nsq : n ≤ n*n := by cases n <;> first | decide | exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hn : n ≤ M := by omega
  have full : (ScoreNet n score).size = (n*n)*(p+p)+(n*n)*2^(p+p)+(n*n)*q := by
    change (0+(n*n)*(p+p))+((n*n)*2^(p+p)+(n*n)*q) = _; omega
  refine Fin.cases (motive := fun j : Fin (cutCount n score target) =>
    ∃ out : Data 27, Exec M (prefixReader δ entry) (inputData xs n p q 0 (n*p+1) j.val wanted) [] (Assign.store out) ∧
      Result (Assign.store out) (cutRow score target j) wanted) ?_ (fun v => ?_) j
  · let d := inputRegs xs n p q 0 (n*p+1) 0 wanted
    have fit := fits_input xs n p q (n*p+1) 0 wanted hn (by omega) (by omega) (by omega) (by omega) (by omega)
    have run := (trueGate.run d fit (by simp [trueGate,List.foldr,Assign.Code.Safe,Assign.set,Assign.Operation.value,Assign.Operand.val,Op.apply])).1
    refine ⟨_,.no (by rfl) run,?_⟩
    rw [show cutRow score target (0 : Fin (min (ScoreNet n score).size (target-n*p)+1)) = ⟨.atLeast,0,0,Fin.elim0⟩ by simp [cutRow,outputRow,Nat.not_lt.mpr past]]
    simp +decide [Result,trueGate,List.foldr,Assign.set,Assign.Code.eval,
      Assign.Operation.value,Op.apply,Assign.Operand.val,reg_write]

  · have h := v.isLt
    let g : Fin (ScoreNet n score).size := ⟨v.val,Nat.lt_of_lt_of_le h (Nat.min_le_left ..)⟩
    have boundG := g.isLt
    have vg : v.val=g.val := rfl
    have fit := fits_input xs n p q (n*p+1) v.succ.val wanted hn (by omega) (by omega) (by omega)
      (by change v.val+1 ≤ M; have hsize := Nat.lt_of_lt_of_eq boundG full; omega) (by omega)
    have take : (Probe.dec (Assign.reg (13 : Fin 27))).take (inputData xs n p q 0 (n*p+1) v.succ.val wanted) =
        some (inputData xs n p q 0 (n*p+1) v.val wanted) := by
      unfold inputData
      rw [← retarget xs n p q (n*p+1) v.succ.val wanted v.val,Assign.store_write]
      rfl
    obtain ⟨s,read,len,width,res⟩ := score_reader_named δ entry score computes 0 (n*p+1) g wanted xs cap
      (by omega) spaceCap labels
    have same : (row (ScoreNet n score) (n*p+1) (fun i => 0+i.val) g) = netRow (ScoreNet n score) g := by
      simp [netRow]
    rw [same] at res
    have sf : s.Fits M := fun i => (Assign.store_reg s i) ▸ read.finish (Assign.reg i)
    obtain ⟨out,adjusted,fields⟩ := normalize_run s _ sf (by omega) (by rw [len,width]; omega) res
    rw [len,width] at fields
    exact ⟨out,.yes (Assign.store_fits fit) take (.seq read adjusted),fields⟩

theorem prefix_exec (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (bit : Fin ((n*n)*q)) (j : Fin (prefixCount n score bit)) (wanted : Nat) (xs : List Unit)
    (cap : (LookupWires.Arguments.mk (n*n) (p+p) q (n*p+1) j.val wanted).bound ≤ M)
    (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∃ out : Data 27, Exec M (prefixReader δ entry) (inputData xs n p q 0 (n*p+1) j.val wanted) [] (Assign.store out) ∧
      Result (Assign.store out) (prefixRow score bit j) wanted := by
  apply cut_exec δ entry score computes _ _ j wanted xs cap spaceCap labels
  rw [score_port]; omega

theorem prefix_count (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) :
    prefixCount n score bit = (n*n)*(p+p)+(n*n)*2^(p+p)+bit.val+2 := by
  have h := bit.isLt
  unfold prefixCount cutCount
  rw [score_port]
  change min ((0+(n*n)*(p+p))+((n*n)*2^(p+p)+(n*n)*q)) _ + 1 = _
  omega

/-- Concatenating these rows after the state input tokens gives the exact
prefix encoding whose last gate is the selected score bit. -/
theorem prefix_tokens (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) :
    List.replicate (n*p) Prefix.Token.input ++ (List.finRange (prefixCount n score bit)).flatMap
      (fun j => (prefixRow score bit j).tokens) =
      Prefix.encode (Prefix.focus (compile (ScoreNet n score)) (port (ScoreNet n score) bit)).2 :=
  outputRow_trace _ bit _ (fun _ => rfl)

theorem cut_arity (score : Word p → Word p → Word q) (target : Nat) (j : Fin (cutCount n score target)) :
    (cutRow score target j).arity ≤ lookupArity (p+p) := by
  have one : 1 ≤ lookupArity (p+p) := Nat.le_max_left ..
  refine Fin.cases (motive := fun j : Fin (cutCount n score target) => (cutRow score target j).arity ≤ lookupArity (p+p))
    ?_ (fun i => ?_) j
  · simp only [cutRow,outputRow,Fin.cases_zero]; split <;> first | exact one | exact Nat.zero_le _
  · simp only [cutRow,outputRow,Fin.cases_succ,Row.normalized]
    split
    · exact score_arity ..
    · split <;> first | exact one | exact Nat.zero_le _

theorem prefix_arity (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) (j : Fin (prefixCount n score bit)) :
    (prefixRow score bit j).arity ≤ lookupArity (p+p) := cut_arity score _ j

/-- From a unary length and a row/slot index, compute the exact fields that
the prefix writer needs for any chosen score bit. The same code serves every
bit. Selecting a bit determines how many rows the writer must visit. -/
theorem unary_prefix_reader (state output : WidthRule) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (xs : List Unit) (score : Word (state.bits xs.length) → Word (state.bits xs.length) → Word (output.bits xs.length))
    (computes : ∀ w, Answers δ (L*((state.bits xs.length+state.bits xs.length)+1)) entry w
      (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (bit : Fin ((xs.length*xs.length)*output.bits xs.length)) (j : Fin (prefixCount xs.length score bit))
    (wanted : Nat) (slot : wanted ≤ (prefixRow score bit j).arity) :
    let b := (setup state output).seq (prefixReader δ entry)
    let pc := (b.asm Fin.succ (0 : Fin (b.size+1))).entry
    ∃ out, Steps (physicalStep b.program) (Within (cells state output L Q xs.length))
        (encode ((start xs j.val wanted).atPC pc)) [] (encode (out.atPC 0)) ∧
      physicalStep b.program (encode (out.atPC 0)) = none ∧ Result out (prefixRow score bit j) wanted := by
  apply initialized_query state output L Q xs j.val wanted (Nat.le_trans slot (prefix_arity score bit j)) (prefixReader δ entry)
  intro M; dsimp only
  intro cap space labels
  obtain ⟨out,go,ok⟩ := prefix_exec δ entry score computes bit j wanted [] cap space labels
  exact ⟨Assign.store out,go,ok⟩

#print axioms prefix_exec
#print axioms prefix_tokens
#print axioms unary_prefix_reader
end Threshold.Layout.ScoreWires
