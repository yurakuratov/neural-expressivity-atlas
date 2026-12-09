import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ScorePrefixRows
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdGenerator

/-! Enumerate and serialize the score circuit in a single run. A fixed
workspace for the row reader is reused for every gate and every pointer. -/
namespace Threshold.Layout.ScoreGenerator
open SharedDNF (Word)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (prefixCount prefixRow prefixReader)
open LookupWires (reg_write)

open Assign (zeros wipe wipe_run)

private theorem store_push (d : Data R) (v : Nat) :
    Assign.store (d.push v) = (Assign.store d).push v := by
  refine Data.eq_regs rfl ?_
  intro j
  refine Fin.addCases (m := R+1) (n := 5) (fun i => ?_) (fun i => ?_) j
  · refine Fin.cases (motive := fun i => (Assign.store (d.push v)).regs (i.castAdd 5) =
        ((Assign.store d).push v).regs (i.castAdd 5)) (by simp [Assign.store,Data.push]; rfl) (fun k => ?_) i
    change (Assign.store (d.push v)).regs (Assign.reg k.succ) = ((Assign.store d).push v).regs (k.castAdd 5).succ
    simp [Data.push,Assign.store,Assign.reg]
  · have eq : Fin.natAdd (R+1) i = (Fin.natAdd R i).succ := Fin.ext (by change R+1+i.val=R+i.val+1; omega)
    simp only [Assign.store,Fin.addCases_right]
    rw [eq]; simp [Data.push,-Fin.natAdd_eq_addNat]

/-- Preserve the caller's front registers while executing a subprogram. -/
private def protect (b : Block R) : (k : Nat) → Block (R+k)
  | 0 => b
  | k+1 => (protect b k).lift

private def front (d : Data R) : (vs : List Nat) → Data (R+vs.length)
  | [] => d
  | v::vs => (front d vs).push v

private theorem front_run (run : Exec M b d ts e) (vs : List Nat) (ok : ∀ v ∈ vs, v ≤ M) :
    Exec M (protect b vs.length) (front d vs) ts (front e vs) := by
  induction vs with
  | nil => exact run
  | cons x xs ih => exact (ih (fun v h => ok v (by simp [h]))).push (ok x (by simp))

private def saved (d : Data R) (n p q base : Nat) := (((d.push base).push q).push p).push n
private def state (n p q : Nat) := saved (Assign.store (zeros 27)) n p q (n*p+1)

-- In each callback the final 27 named registers and 5 arithmetic registers
-- form the row reader. Four protected registers retain n, p, q and gate base.
private def load {R : Nat} (dst src : Fin R) := Assign.set dst (.reg src)

private def metaInit : Assign.Code 38 := [
  load 11 7, load 12 8, load 21 9, load 22 10, load 24 6
  ].foldr .seq .skip

private def sourceInit : Assign.Code 34 := [
  load 7 3, load 8 4, load 17 5, load 18 6, load 20 2, load 15 1
  ].foldr .seq .skip

private def metaReturn : Assign.Code 38 := [
  load 0 19, load 1 20, load 3 17, .assign (.arith .minus) 2 (.reg 17) (.reg 20)
  ].foldr .seq .skip

private def sourceReturn : Assign.Code 34 := load 0 14

private def «meta» (δ : LocalLookup.Program Q) (entry : Fin Q) :=
  metaInit.block.seq ((protect (prefixReader δ entry) 11).seq
    (metaReturn.block.seq (protect ((wipe 27).rename Assign.reg) 11)))

private def source (δ : LocalLookup.Program Q) (entry : Fin Q) :=
  sourceInit.block.seq ((protect (prefixReader δ entry) 7).seq
    (sourceReturn.block.seq (protect ((wipe 27).rename Assign.reg) 7)))

private theorem front_fit (d : Data R) (fit : d.Fits M) (vs : List Nat) (ok : ∀ v ∈ vs, v ≤ M) :
    (front d vs).Fits M := (front_run (Exec.skip fit) vs ok).start

private theorem wipe_after {out : Data 27} {d : Data 32} (go : Exec M b d [] (Assign.store out))
    (empty : d.input = []) : Exec M ((wipe 27).rename Assign.reg) (Assign.store out) [] (Assign.store (zeros 27)) := by
  have h := go.input_le
  rw [empty] at h
  change out.input.length ≤ 0 at h
  have e : out.input=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have ok : out.Fits M := fun i => (Assign.store_reg ..) ▸ go.finish (Assign.reg i)
  simpa only [e] using Assign.store_run (wipe_run out ok)

/-- Run either query against freshly prepared scratch registers and wipe the
reader's work after the result has been copied into the writer's fields. -/
private theorem meta_run (δ : LocalLookup.Program Q) (entry : Fin Q) (j n p q : Nat) (r : Row)
    (out : Data 27) (read : Exec M (prefixReader δ entry) (ScoreWires.inputData [] n p q 0 (n*p+1) j 0) [] (Assign.store out))
    (fields : ScoreWires.Result (Assign.store out) r 0) :
    Exec M («meta» δ entry) (TapeWriter.blank ((state n p q).push j)) [] (TapeWriter.prepared ((state n p q).push j) r) := by
  let base := n*p+1
  let hdr := [0,0,0,0,0,0,j,n,p,q,base]
  let arg := ScoreWires.inputRegs [] n p q 0 base j 0
  have hn : n ≤ M := read.start (Assign.reg 0)
  have hp : p ≤ M := read.start (Assign.reg 1)
  have hq : q ≤ M := read.start (Assign.reg 10)
  have hb : base ≤ M := read.start (Assign.reg 11)
  have hj : j ≤ M := read.start (Assign.reg 13)
  have valid : ∀ v ∈ hdr, v ≤ M := by simp [hdr, *]
  let d := front (zeros 27) hdr
  have df := front_fit (zeros 27) (fun _ => Nat.zero_le M) hdr valid
  have init := (metaInit.run d df (by
    simp +decide [metaInit,load,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,
      Op.apply,Assign.Operand.val,reg_write,d,front,hdr,Data.push]
    exact ⟨hn,hp,hq,hb,hj⟩)).1
  have ready : metaInit.eval d = front arg hdr := by
    change ((((d.write 11 n).write 12 p).write 21 q).write 22 base).write 24 j = _
    refine Data.eq_regs rfl ?_
    iterate 38
      refine Fin.cases (by rfl) ?_
    exact fun i => i.elim0
  rw [ready] at init
  have mid := front_run read hdr valid
  rcases fields with ⟨hd,hc,ha,_⟩
  change out.regs 8=TapeWriter.directionFlag r.direction at hd
  change out.regs 9=r.cutoff at hc
  change out.regs 6=r.arity at ha
  let returned := front out hdr
  have rout : out.Fits M := fun i => (Assign.store_reg ..) ▸ read.finish (Assign.reg i)
  have ff := front_fit out rout hdr valid
  have diff := Nat.le_trans (Nat.sub_le (out.regs 6) (out.regs 9)) (rout 6)
  have ret := (metaReturn.run returned ff (by
    simp +decide [metaReturn,load,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,
      Op.apply,Assign.Operand.val,reg_write,returned,front,hdr,Data.push]
    repeat' apply And.intro
    all_goals first | exact rout 8 | exact rout 9 | exact rout 6 | exact diff | exact Nat.le_trans (rout 6) (Nat.le_add_right ..))).1
  let result := [TapeWriter.directionFlag r.direction,r.cutoff,r.arity-r.cutoff,r.arity,0,0,j,n,p,q,base]
  have post : metaReturn.eval returned = front out result := by
    change (((returned.write 0 (out.regs 8)).write 1 (out.regs 9)).write 3 (out.regs 6)).write 2 (out.regs 6-out.regs 9) = _
    rw [hd,hc,ha]
    refine Data.eq_regs rfl ?_
    iterate 38
      refine Fin.cases (by rfl) ?_
    exact fun i => i.elim0
  rw [post] at ret
  have fits : ∀ v ∈ result, v ≤ M := by simp [result,← hd,← hc,← ha,rout 6,rout 8,rout 9,diff,hn,hp,hq,hb,hj]
  have clean := front_run (wipe_after read rfl) result fits
  simp only [d,hdr,front,store_push] at init
  simp only [hdr,front,returned,result,store_push] at ret
  exact .seq init (.seq mid (.seq ret clean))

private theorem source_run (δ : LocalLookup.Program Q) (entry : Fin Q) (j n p q : Nat) (r : Row) (i : Fin r.arity)
    (out : Data 27) (read : Exec M (prefixReader δ entry) (ScoreWires.inputData [] n p q 0 (n*p+1) j i.val) [] (Assign.store out))
    (fields : ScoreWires.Result (Assign.store out) r i.val) :
    Exec M (source δ entry) ((((state n p q).push j).push i.val).push 0) []
      ((((state n p q).push j).push i.val).push (r.source i)) := by
  let base := n*p+1
  let hdr := [0,i.val,j,n,p,q,base]
  let arg := ScoreWires.inputRegs [] n p q 0 base j i.val
  have hn : n ≤ M := read.start (Assign.reg 0)
  have hp : p ≤ M := read.start (Assign.reg 1)
  have hq : q ≤ M := read.start (Assign.reg 10)
  have hb : base ≤ M := read.start (Assign.reg 11)
  have hj : j ≤ M := read.start (Assign.reg 13)
  have hi : i.val ≤ M := read.start (Assign.reg 8)
  have valid : ∀ v ∈ hdr, v ≤ M := by simp [hdr, *]
  let d := front (zeros 27) hdr
  have df := front_fit (zeros 27) (fun _ => Nat.zero_le M) hdr valid
  have init := (sourceInit.run d df (by
    simp +decide [sourceInit,load,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,
      Op.apply,Assign.Operand.val,reg_write,d,front,hdr,Data.push]
    exact ⟨hn,hp,hq,hb,hj,hi⟩)).1
  have ready : sourceInit.eval d=front arg hdr := by
    change (((((d.write 7 n).write 8 p).write 17 q).write 18 base).write 20 j).write 15 i.val = _
    refine Data.eq_regs rfl ?_
    iterate 34
      refine Fin.cases (by rfl) ?_
    exact fun i => i.elim0
  rw [ready] at init
  have mid := front_run read hdr valid
  have sourceEq : out.regs 7=r.source i := fields.2.2.2 i rfl
  let returned := front out hdr
  have rout : out.Fits M := fun i => (Assign.store_reg ..) ▸ read.finish (Assign.reg i)
  have ff := front_fit out rout hdr valid
  have ret := (sourceReturn.run returned ff (by exact ⟨rout 7,Nat.zero_le _,rout 7⟩)).1
  let result := [r.source i,i.val,j,n,p,q,base]
  have post : sourceReturn.eval returned = front out result := by
    refine Data.eq_regs rfl ?_
    refine Fin.cases sourceEq (fun t => ?_)
    simp [sourceReturn,load,Assign.set,Assign.Code.eval,reg_write,Fin.succ_ne_zero,front,result,Data.push]
    rfl
  rw [post] at ret
  have fits : ∀ v ∈ result, v ≤ M := by simp [result,← sourceEq,rout 7,hj,hn,hp,hq,hb,hi]
  have clean := front_run (wipe_after read rfl) result fits
  simp only [d,hdr,front,store_push] at init
  simp only [returned,hdr,result,front,store_push] at ret
  exact .seq init (.seq mid (.seq ret clean))

def writerBody (δ : LocalLookup.Program Q) (entry : Fin Q) := TapeWriter.emitCircuit («meta» δ entry) (source δ entry)

/-- A bound shared by every gate and every incoming-wire request in the
same generator run. The lookup address bound is independent of gate index. -/
def bound (n p q : Nat) :=
  (LookupWires.Arguments.mk (n*n) (p+p) q (n*p+1) 0 (lookupArity (p+p))).bound

private theorem emit_rows (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (target : Nat) (past : n*p ≤ target) (cap : bound n p q ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    Exec M (writerBody δ entry) (TapeWriter.start (state n p q) (n*p) (ScoreWires.cutCount n score target))
      ((List.replicate (n*p) Prefix.Token.input ++ (List.finRange _).flatMap (fun j => (ScoreWires.cutRow (n := n) score target j).tokens)).map TapeWriter.symbol)
      (TapeWriter.start (state n p q) 0 0) := by
  let rows := ScoreWires.cutRow (n := n) score target
  have query (j : Fin (ScoreWires.cutCount n score target)) (wanted : Nat) (ok : wanted ≤ (rows j).arity) :=
    ScoreWires.cut_exec δ entry score computes target past j wanted [] (M := M) (by
      have h := Nat.le_trans ok (ScoreWires.cut_arity score target j)
      unfold bound LookupWires.Arguments.bound at cap; unfold LookupWires.Arguments.bound; dsimp only at *; omega) spaceCap labels
  have sup : TapeWriter.Supplies («meta» δ entry) (source δ entry) rows (state n p q) M := by
    constructor
    · intro j
      obtain ⟨out,run,res⟩ := query j 0 (Nat.zero_le _)
      exact meta_run δ entry j.val n p q (rows j) out run res
    · intro j i
      obtain ⟨out,run,res⟩ := query j i.val (Nat.le_of_lt i.isLt)
      exact source_run δ entry j.val n p q (rows j) i out run res
  unfold bound LookupWires.Arguments.bound at cap; dsimp only at cap
  have nsq : n ≤ n*n := by cases n <;> first | decide | exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have fit : (state n p q).Fits M := push_fits (by omega) (push_fits (by omega) (push_fits (by omega)
    (push_fits (by omega) (Assign.store_fits (fun _ => Nat.zero_le _)))))
  have lim : ScoreWires.cutCount n score target ≤ M := by
    unfold ScoreWires.cutCount
    have h := Nat.min_le_left (ScoreWires.ScoreNet n score).size (target-n*p)
    change min _ _ ≤ (0+(n*n)*(p+p))+((n*n)*2^(p+p)+(n*n)*q) at h
    omega
  exact TapeWriter.emitCircuit_run sup fit (show n*p ≤ M by omega) lim (fun j => outputRow_valid _ _ _ _ j)

theorem body_run (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (bit : Fin ((n*n)*q)) (cap : bound n p q ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    Exec M (writerBody δ entry) (TapeWriter.start (state n p q) (n*p) (prefixCount n score bit))
      ((Prefix.encode (Prefix.focus (compile (ScoreWires.ScoreNet n score)) (port (ScoreWires.ScoreNet n score) bit)).2).map TapeWriter.symbol)
      (TapeWriter.start (state n p q) 0 0) := by
  rw [← ScoreWires.prefix_tokens score bit]
  apply emit_rows δ entry score computes _ _ cap spaceCap labels
  rw [ScoreWires.score_port]; omega

/-- Fixed output bits allow focused prefixes. Selecting the final output
includes the whole bank, including when it has no output ports. -/
inductive Selection where
  | fixed (index : Nat)
  | last

def Selection.index : Selection → Nat → Nat
  | .fixed i, _ => i
  | .last, outputs => outputs-1

private def Selection.columns : Selection → Nat → Nat
  | .fixed i, _ => i+1
  | .last, outputs => outputs

private def op (o : Op) (dst x y : Fin 40) : Assign.Code 40 := .assign (.arith o) dst (.reg x) (.reg y)

private def extentInit : Assign.Code 40 := [
  load 9 13, load 10 14, load 11 23, load 12 24,
  op .times 0 9 10, op .times 2 9 9, op .plus 3 10 10, Assign.set 4 (.const 1), load 5 3
  ].foldr .seq .skip

private def choose : Selection → Assign.Code 40
  | .fixed i => Assign.set 26 (.const (i+1))
  | .last => op .times 26 2 11

private def extentFinish (sel : Selection) : Assign.Code 40 := [
  choose sel, op .times 1 2 3, op .times 4 2 4, op .plus 1 1 4,
  op .plus 1 1 26, .assign (.arith .plus) 1 (.reg 1) (.const 1),
  Assign.set 2 (.const 0), Assign.set 3 (.const 0), Assign.set 4 (.const 0)
  ].foldr .seq .skip

private def extent (sel : Selection) : Block 45 :=
  extentInit.block.seq ((LookupWires.doubles (4 : Fin 40) 5).seq
    ((extentFinish sel).block.seq (protect ((wipe 27).rename Assign.reg) 13)))

private def headers (s : Data R) := front s [0,0,0,0,0,0,0,0,0,0,0,0,0]

private def bankRows (n p columns : Nat) := (n*n)*(p+p)+(n*n)*2^(p+p)+columns

private theorem extent_run (n p q : Nat) (sel : Selection) (columns : Nat)
    (choice : sel.columns ((n*n)*q)=columns) (valid : columns ≤ (n*n)*q) (cap : bound n p q ≤ M) :
    Exec M (extent sel) (headers (ScoreWires.inputData [] n p q 0 (n*p+1) 0 0)) []
      (TapeWriter.start (state n p q) (n*p) (bankRows n p columns+1)) := by
  let base := n*p+1
  let arg := ScoreWires.inputRegs [] n p q 0 base 0 0
  let d := headers arg
  have nsq : n ≤ n*n := by cases n <;> first | decide | exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have rowCap : 2^(p+p) ≤ lookupArity (p+p) := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  unfold bound LookupWires.Arguments.bound at cap; dsimp only at cap
  have total : bankRows n p columns+1 ≤ M := by unfold bankRows; omega
  have af : arg.Fits M := ScoreWires.fits_input [] n p q base 0 0 (by omega) (by omega) (by omega)
    (by dsimp [base]; omega) (Nat.zero_le _) (Nat.zero_le _)
  have ff : d.Fits M := front_fit _ af _ (by simp)
  have dn : d.regs 13=n := rfl
  have dp : d.regs 14=p := rfl
  have dq : d.regs 23=q := rfl
  have db : d.regs 24=base := rfl
  have init := extentInit.run d ff (by
    simp +decide [extentInit,load,op,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,
      Op.apply,Assign.Operand.val,reg_write,dn,dp,dq,db]
    dsimp [base]; omega)
  let e := extentInit.eval d
  have e4 : e.regs 4=1 := rfl
  have e5 : e.regs 5=p+p := rfl
  have doubles := LookupWires.doubles_run e 4 5 (by decide) init.2 (by rw [e4,e5,Nat.one_mul]; omega)
  rw [e4,e5,Nat.one_mul] at doubles
  let s := (e.write 5 0).write 4 (2^(p+p))
  have sf : s.Fits M := fun i => (Assign.store_reg ..) ▸ doubles.finish (Assign.reg i)
  have copies : s.regs 2=n*n := rfl
  have bits : s.regs 3=p+p := rfl
  have rows : s.regs 4=2^(p+p) := rfl
  have outputs : s.regs 11=q := rfl
  have picked : (choose sel).eval s = s.write 26 columns := by
    cases sel with
    | fixed i => exact congrArg (s.write 26) choice
    | last => exact congrArg (s.write 26) choice
  have safeChoose : (choose sel).Safe s M := by
    cases sel with
    | fixed i =>
      change i+1=columns at choice
      exact ⟨show i+1 ≤ M by omega,Nat.zero_le _,show i+1 ≤ M by omega⟩
    | last => exact ⟨by change n*n ≤ M; omega,by change q ≤ M; omega,by change n*n*q ≤ M; omega⟩
  have ok : (extentFinish sel).Safe s M := by
    simp +decide [extentFinish,List.foldr,Assign.Code.Safe,Assign.Code.eval,op,Assign.set,Assign.Operation.value,
      Op.apply,Assign.Operand.val,reg_write,safeChoose,picked,copies,bits,rows]
    omega
  have finish := ((extentFinish sel).run s sf ok).1
  let vals := [n*p,bankRows n p columns+1,0,0,0,0,0,0,0,n,p,q,base]
  let tail := arg.write 13 columns
  have post : (extentFinish sel).eval s=front tail vals := by
    simp only [extentFinish,List.foldr,Assign.Code.eval,picked]
    dsimp only [vals]
    refine Data.eq_regs rfl ?_
    iterate 40
      refine Fin.cases (by rfl) ?_
    exact fun i => i.elim0
  rw [post] at finish
  have vf : ∀ v ∈ vals, v ≤ M := by simp [vals,total]; dsimp [base]; omega
  have tf : tail.Fits M := write_fits af (by omega)
  have clean := front_run (Assign.store_run (wipe_run tail tf)) vals vf
  simp only [headers,front,store_push,d] at init
  simp only [vals,front,store_push] at finish
  exact .seq init.1 (.seq doubles (.seq finish clean))

/-- One fixed program, starting on blank work tapes. The selection is part
of the finite control. Its final-bit mode needs no preset binary index. -/
def writer (stateRule outputRule : ScoreWires.WidthRule) (δ : LocalLookup.Program Q) (entry : Fin Q) (sel : Selection) :
    Block 45 := (protect (ScoreWires.setup stateRule outputRule) 13).seq
      ((extent sel).seq (writerBody δ entry))

abbrev focused (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) :=
  Prefix.focus (compile (ScoreWires.ScoreNet n score)) (port (ScoreWires.ScoreNet n score) bit)

private theorem generate_rows (stateRule outputRule : ScoreWires.WidthRule) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (sel : Selection) (xs : List Unit)
    (score : Word (stateRule.bits xs.length) → Word (stateRule.bits xs.length) → Word (outputRule.bits xs.length))
    (computes : ∀ w, Answers δ (L*((stateRule.bits xs.length+stateRule.bits xs.length)+1)) entry w
      (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (columns : Nat)
    (choice : sel.columns ((xs.length*xs.length)*outputRule.bits xs.length) = columns)
    (valid : columns ≤ (xs.length*xs.length)*outputRule.bits xs.length) :
    let target := xs.length*stateRule.bits xs.length + bankRows xs.length (stateRule.bits xs.length) columns
    let b := writer stateRule outputRule δ entry sel
    let pc := (b.table Fin.succ 0).entry
    ∃ stop, Steps (physicalStep b.tableProgram) (Within (ScoreWires.cells stateRule outputRule L Q xs.length))
        (encode ((TapeWriter.cold (R := 45) xs).atPC pc)) ((List.replicate (xs.length*stateRule.bits xs.length) Prefix.Token.input ++ (List.finRange _).flatMap
          (fun j => (ScoreWires.cutRow (n := xs.length) score target j).tokens)).map TapeWriter.symbol) stop ∧
      physicalStep b.tableProgram stop = none := by
  let n := xs.length
  let p := stateRule.bits n
  let q := outputRule.bits n
  obtain ⟨M,lim⟩ := ScoreWires.numerical_budget stateRule outputRule L Q n 0 (lookupArity (p+p)) (Nat.le_refl _)
  have cap : bound n p q ≤ M := lim.bank
  have unary := ScoreWires.setup_run stateRule outputRule xs 0 0 (Nat.zero_le M) (Nat.zero_le M) lim.width
    lim.stateCoefficient lim.outputCoefficient lim.stateOffset lim.outputOffset lim.stateWidth lim.outputWidth lim.gateBase
  have start := front_run unary [0,0,0,0,0,0,0,0,0,0,0,0,0] (by simp)
  have ready : headers (ScoreWires.start xs 0 0) = zeros 45 xs := by
    refine Data.eq_regs rfl ?_
    iterate 45
      refine Fin.cases (by rfl) ?_
    exact fun i => i.elim0
  change Exec M _ (headers (ScoreWires.start xs 0 0)) [] (headers (ScoreWires.inputData [] n p q 0 (n*p+1) 0 0)) at start
  rw [ready] at start
  let target := n*p+bankRows n p columns
  change columns ≤ (n*n)*q at valid
  have count : ScoreWires.cutCount n score target=bankRows n p columns+1 := by
    unfold ScoreWires.cutCount
    rw [show target-n*p=bankRows n p columns by dsimp [target]; omega, Nat.min_eq_right]
    change bankRows n p columns ≤ (0+(n*n)*(p+p))+((n*n)*2^(p+p)+(n*n)*q)
    unfold bankRows; omega
  have body := emit_rows (n := n) δ entry score computes target (Nat.le_add_right ..) cap lim.stacks lim.labels
  have ext := extent_run n p q sel columns choice valid cap
  rw [← count] at ext
  have run := Exec.seq start (Exec.seq ext body)
  change Exec M (writer stateRule outputRule δ entry sel) _ _ _ at run
  obtain ⟨path,halt⟩ := compiled_run run
  dsimp only
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨_,lim.tape ▸ path,halt⟩

theorem score_generator (stateRule outputRule : ScoreWires.WidthRule) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (sel : Selection) (xs : List Unit)
    (score : Word (stateRule.bits xs.length) → Word (stateRule.bits xs.length) → Word (outputRule.bits xs.length))
    (computes : ∀ w, Answers δ (L*((stateRule.bits xs.length+stateRule.bits xs.length)+1)) entry w
      (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (bit : Fin ((xs.length*xs.length)*outputRule.bits xs.length))
    (choice : sel.index ((xs.length*xs.length)*outputRule.bits xs.length) = bit.val) :
    let b := writer stateRule outputRule δ entry sel
    let pc := (b.table Fin.succ 0).entry
    ∃ stop, Steps (physicalStep b.tableProgram) (Within (ScoreWires.cells stateRule outputRule L Q xs.length))
        (encode ((TapeWriter.cold (R := 45) xs).atPC pc)) ((Prefix.encode (focused score bit).2).map TapeWriter.symbol) stop ∧
      physicalStep b.tableProgram stop = none := by
  have valid := bit.isLt
  have col : sel.columns ((xs.length*xs.length)*outputRule.bits xs.length) = bit.val+1 := by
    cases sel with
    | fixed i => exact congrArg (·+1) choice
    | last => simp only [Selection.columns]; change _-1=bit.val at choice; omega
  have run := generate_rows stateRule outputRule δ entry sel xs score computes (bit.val+1) col (by omega)
  have addr : xs.length*stateRule.bits xs.length + bankRows xs.length (stateRule.bits xs.length) (bit.val+1) =
      (port (ScoreWires.ScoreNet xs.length score) bit).val := by
    rw [ScoreWires.score_port]; unfold bankRows; omega
  dsimp only at run ⊢
  rw [addr] at run
  rw [← ScoreWires.prefix_tokens score bit]
  exact run

/-- The serialized circuit has depth at most three and adds at most the
one shared true gate to the original DNF bank. Input ports are excluded. -/
theorem focused_cost (score : Word p → Word p → Word q) (bit : Fin ((n*n)*q)) :
    let C := focused score bit
    Prefix.levels C.2 (Fin.last C.1) ≤ 3 ∧ C.1+1-n*p ≤ 1+(n*n)*((p+p)+2^(p+p)+q) := by
  have spec := Prefix.focus_spec (compile (ScoreWires.ScoreNet n score)) (fun _ => false) (port (ScoreWires.ScoreNet n score) bit)
  have level := compile_depth_of_covered _ (covered_dnf (SharedDNF.AttentionScores.circuit n score)) bit
  rw [Net.ofDNF_depth] at level
  have size := spec.2.2
  have gates : (ScoreWires.ScoreNet n score).size=(n*n)*((p+p)+2^(p+p)+q) :=
    (Net.ofDNF_size _).trans (SharedDNF.AttentionScores.circuit_size ..)
  dsimp only
  exact ⟨Nat.le_trans spec.2.1 (Nat.max_le.mpr ⟨by decide,level⟩),by
    change (focused score bit).1+1 ≤ max (n*p+1) (n*p+1+(ScoreWires.ScoreNet n score).size) at size
    omega⟩

/-- The executable table emits the exact circuit and its parsed value for
every state assignment is the requested score of the ordered pair. -/
theorem score_executable (stateRule outputRule : ScoreWires.WidthRule) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (sel : Selection) (xs : List Unit)
    (score : Word (stateRule.bits xs.length) → Word (stateRule.bits xs.length) → Word (outputRule.bits xs.length))
    (computes : ∀ w, Answers δ (L*((stateRule.bits xs.length+stateRule.bits xs.length)+1)) entry w
      (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (i j : Fin xs.length) (k : Fin (outputRule.bits xs.length))
    (choice : sel.index ((xs.length*xs.length)*outputRule.bits xs.length) = (SharedDNF.AttentionScores.scoreBit i j k).val) :
    let bit := SharedDNF.AttentionScores.scoreBit i j k
    let b := writer stateRule outputRule δ entry sel
    ∃ fuel syms, Generator.execute b xs fuel = some syms ∧
      syms.map TapeWriter.token = Prefix.encode (focused score bit).2 ∧
      ∀ x, Prefix.readCVP (syms.map TapeWriter.token ++ Prefix.assignment x) =
        some (score (SharedDNF.Embedding.token x i) (SharedDNF.Embedding.token x j) k) := by
  let bit := SharedDNF.AttentionScores.scoreBit i j k
  let b := writer stateRule outputRule δ entry sel
  let pc := (b.table Fin.succ 0).entry
  obtain ⟨stop,path,halt⟩ := score_generator stateRule outputRule δ entry sel xs score computes bit choice
  obtain ⟨fuel,last,ran,_⟩ := Image.run_complete path halt (Image.boot pc xs) (Image.boot_correct ..) []
  let ts := Prefix.encode (focused score bit).2
  have decode : (ts.map TapeWriter.symbol).map TapeWriter.token=ts := by simp [List.map_map,Function.comp_def]
  refine ⟨fuel,ts.map TapeWriter.symbol,?_,decode,?_⟩
  · change Option.map Prod.fst ((Image.boot pc xs).run b.tableProgram fuel []) = _
    rw [ran]; rfl
  · intro x; rw [decode]
    change Prefix.readCVP (Prefix.cvp (focused score bit).2 x) = _
    rw [Prefix.readCVP_last]
    have selected := (Prefix.focus_spec (compile (ScoreWires.ScoreNet xs.length score)) x
      (port (ScoreWires.ScoreNet xs.length score) bit)).1.trans (compile_eval _ x bit)
    rw [Net.ofDNF_correct] at selected
    exact congrArg some (selected.trans (SharedDNF.AttentionScores.eval_score score x i j k))

/-- Final-output mode emits the entire matrix from unary length. The bound
holds throughout one halting run and includes empty sequences and zero-bit scores. -/
theorem whole_generator (stateRule outputRule : ScoreWires.WidthRule) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (xs : List Unit)
    (score : Word (stateRule.bits xs.length) → Word (stateRule.bits xs.length) → Word (outputRule.bits xs.length))
    (computes : ∀ w, Answers δ (L*((stateRule.bits xs.length+stateRule.bits xs.length)+1)) entry w
      (List.ofFn (SharedDNF.AttentionScores.lookup score w))) :
    let b := writer stateRule outputRule δ entry .last
    let pc := (b.table Fin.succ 0).entry
    let C := compile (ScoreWires.ScoreNet xs.length score)
    ∃ stop, Steps (physicalStep b.tableProgram) (Within (ScoreWires.cells stateRule outputRule L Q xs.length))
        (encode ((TapeWriter.cold (R := 45) xs).atPC pc)) ((Prefix.encode C).map TapeWriter.symbol) stop ∧
      physicalStep b.tableProgram stop = none := by
  let n := xs.length
  let p := stateRule.bits n
  let q := outputRule.bits n
  have run := generate_rows stateRule outputRule δ entry .last xs score computes ((n*n)*q) rfl (Nat.le_refl _)
  have size : bankRows n p ((n*n)*q) = (ScoreWires.ScoreNet n score).size := by
    change (n*n)*(p+p)+(n*n)*2^(p+p)+(n*n)*q = (0+(n*n)*(p+p))+((n*n)*2^(p+p)+(n*n)*q)
    omega
  dsimp only at run ⊢
  rw [← outputRow_full (ScoreWires.ScoreNet n score)]
  rw [size] at run
  exact run

/-- All ordered pairs refer to gates in the same serialization, with one
shared constant in addition to the exact DNF gate count. -/
theorem whole_matrix (score : Word p → Word p → Word q) :
    let C := ScoreWires.ScoreNet n score
    (n*p+1+C.size) - n*p = 1+(n*n)*((p+p)+2^(p+p)+q) ∧
    ∀ (x : Word (n*p)) (i j : Fin n) (k : Fin q),
      let g := port C (SharedDNF.AttentionScores.scoreBit i j k)
      Prefix.eval (compile C) x g = score (SharedDNF.Embedding.token x i) (SharedDNF.Embedding.token x j) k ∧
      Prefix.levels (compile C) g ≤ 3 := by
  have size := (Net.ofDNF_size _).trans (SharedDNF.AttentionScores.circuit_size n score)
  change (ScoreWires.ScoreNet n score).size = _ at size
  refine ⟨by rw [size]; omega,?_⟩
  intro x i j k
  let bit := SharedDNF.AttentionScores.scoreBit i j k
  have value := compile_eval (ScoreWires.ScoreNet n score) x bit
  rw [Net.ofDNF_correct] at value
  exact ⟨value.trans (SharedDNF.AttentionScores.eval_score ..),
    compile_depth_of_covered _ (covered_dnf (SharedDNF.AttentionScores.circuit n score)) bit⟩

#print axioms whole_generator
#print axioms whole_matrix
#print axioms score_generator
#print axioms score_executable
#print axioms focused_cost
end Threshold.Layout.ScoreGenerator
