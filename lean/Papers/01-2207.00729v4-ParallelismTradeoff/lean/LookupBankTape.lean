import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LookupGateAddress
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedTransformer

/-! A single fixed register program for the gates of parallel DNF lookups.
A tag distinguishes a reference to an input port from an absolute gate
address, allowing arbitrary input wiring when the bank is composed. -/
namespace Threshold.Layout.LookupWires
open SharedDNF (Word wordAt)
open SharedDNF.Embedding (address block offset)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine

/-- An upper bound on the intermediate address arithmetic, including
queries with an out-of-range requested wire ordinal. -/
def Arguments.bound (a : Arguments) :=
  a.base + a.copies*a.width + a.copies*2^a.width + a.copies*a.outputs +
    a.copies + a.width + a.outputs + a.wanted + 2

private def classify : Assign.Code 19 := [
  binaryOp .times 2 9 6, binaryOp .times 3 9 0, binaryOp .plus 3 2 3,
  binaryOp .minus 2 2 10, binaryOp .minus 3 3 10
  ].foldr .seq .skip

private def tagged (d : Data 19) (x y : Nat) := (d.write 2 x).write 3 y

private def selectBank (neg term out : Block 24) :=
  let s := Assign.reg (2 : Fin 19)
  let t := Assign.reg (3 : Fin 19)
  Block.branch (.dec s) ((Assign.clear s).seq ((Assign.clear t).seq neg))
    (.branch (.dec t) ((Assign.clear t).seq term) out)

private theorem select_run (neg term out : Block 24) (d : Data 19)
    (z : d.regs 2=0) (w : d.regs 3=0) (fit : d.Fits M) (hx : x ≤ M) (hy : y ≤ M)
    (run : Exec M (if 0<x then neg else if 0<y then term else out) (Assign.store d) [] v) :
    Exec M (selectBank neg term out) (Assign.store (tagged d x y)) [] v := by
  let state := fun x y => Assign.store (tagged d x y)
  have fits (a b : Nat) (ha : a ≤ M) (hb : b ≤ M) : (state a b).Fits M :=
    Assign.store_fits (write_fits (write_fits fit ha) hb)
  have wx (a b n : Nat) : (state a b).write (Assign.reg 2) n = state n b := by
    unfold state tagged
    rw [← Assign.store_write]
    congr 1
    refine Data.eq_regs rfl ?_
    intro i; by_cases e : i=2 <;> by_cases f : i=3 <;> simp_all [reg_write]
  have wy (a b n : Nat) : (state a b).write (Assign.reg 3) n = state a n := by
    unfold state tagged
    rw [← Assign.store_write]
    simp [Data.write]
  have zero : state 0 0 = Assign.store d := by
    have e : d.write 2 0=d := z ▸ write_current d 2
    have f : d.write 3 0=d := w ▸ write_current d 3
    simp only [state,tagged,e,f]
  have rx (a b : Nat) : (state a b).regs (Assign.reg 2)=a := by simp +decide [state,tagged,reg_write]
  have ry (a b : Nat) : (state a b).regs (Assign.reg 3)=b := by simp [state,tagged,reg_write]
  change Exec M _ (state x y) [] v
  cases x with
  | succ a =>
    simp only [Nat.zero_lt_succ,ite_true] at run
    apply Exec.yes (fits _ _ hx hy) (show (Probe.dec (Assign.reg 2)).take (state (a+1) y) = some (state a y) by
      simp [Probe.take,rx,← wx (a+1) y a,Data.write])
    have l := Assign.clear_run (state a y) (Assign.reg 2) (fits _ _ (by omega) hy)
    have r := Assign.clear_run (state 0 y) (Assign.reg 3) (fits _ _ (Nat.zero_le _) hy)
    rw [wx] at l; rw [wy,zero] at r
    exact .seq l (.seq r run)
  | zero =>
    apply Exec.no (show (Probe.dec (Assign.reg 2)).take (state 0 y) = none by simp [Probe.take,rx])
    cases y with
    | zero =>
      apply Exec.no (show (Probe.dec (Assign.reg 3)).take (state 0 0) = none by simp [Probe.take,ry])
      simpa [zero] using run
    | succ b =>
      apply Exec.yes (fits _ _ hx hy) (show (Probe.dec (Assign.reg 3)).take (state 0 (b+1)) = some (state 0 b) by
        simp [Probe.take,ry,← wy 0 (b+1) b,Data.write])
      have r := Assign.clear_run (state 0 b) (Assign.reg 3) (fits _ _ hx (by omega))
      rw [wy,zero] at r
      exact .seq r (by simpa using run)

/-- Negations always refer to an input port. The stored row number
also indexes its input bit. -/
private def negCode : Assign.Code 19 := [
  Assign.set 4 (.reg 10), Assign.set 1 (.const 1), Assign.set 3 (.const 1),
  Assign.set 5 (.const 1), Assign.set 6 (.const 0)
  ].foldr .seq .skip

/-- Compute the literal's port and bit polarity. Registers six and five
then hold the conjunction threshold and the threshold direction code. -/
private def literalCode : Assign.Code 19 := [
  binaryOp .times 2 9 6, binaryOp .minus 10 10 2,
  binaryOp .quotient 4 10 0, binaryOp .times 4 6 4, binaryOp .plus 4 4 5,
  binaryOp .remainder 10 10 0,
  .assign (.arith .minus) 2 (.reg 6) (.const 1), binaryOp .minus 2 2 5,
  .assign .bit 1 (.reg 10) (.reg 2),
  Assign.set 3 (.reg 6), Assign.set 5 (.const 0)
  ].foldr .seq .skip

private def addBase := (binaryOp .plus 4 8 4).block

private def termReader : Block 24 := literalCode.block.seq
  (.branch (.dec (Assign.reg (1 : Fin 19))) (.inc (Assign.reg (1 : Fin 19))) addBase)

def externalReg := Assign.reg (1 : Fin 19)
def directionReg := Assign.reg (5 : Fin 19)
def cutoffReg := Assign.reg (6 : Fin 19)

private def orFields : Block 24 := (Assign.clear externalReg).seq
  ((Assign.clear directionReg).seq ((Assign.clear cutoffReg).seq (.inc cutoffReg)))

/-- Fixed before choosing the bank dimensions, gate number or wire ordinal. -/
def bankReader (δ : LocalLookup.Program Q) (entry : Fin Q) : Block 24 :=
  (initPower.block.seq (doubles 0 1)).seq (classify.block.seq
    (selectBank negCode.block termReader ((decode.block.seq (routine δ entry)).seq orFields)))

private theorem choose_run (a : Arguments) (xs : List Unit) (cap : a.bound ≤ M)
    (rows : 2^a.width ≤ M) (hg : a.gateNumber < a.copies*a.width+a.copies*2^a.width+a.copies*a.outputs)
    (neg term out : Block 24)
    (run : Exec M (if a.gateNumber<a.copies*a.width then neg else
        if a.gateNumber<a.copies*a.width+a.copies*2^a.width then term else out)
      (Assign.store (prepared a xs)) [] v) :
    Exec M ((initPower.block.seq (doubles 0 1)).seq (classify.block.seq (selectBank neg term out)))
      (queryInput a xs) [] v := by
  unfold Arguments.bound at cap
  have hd : (named a xs).Fits M := by intro i; simp only [named]; split <;> omega
  have power := power_stage a xs hd rows
  let d := prepared a xs
  have fit : d.Fits M := fun i => by simpa using power.finish (Assign.reg i)
  let x := a.copies*a.width-a.gateNumber
  let y := a.copies*a.width+a.copies*2^a.width-a.gateNumber
  have classifier := (classify.run d fit (by
    simp +decide [classify,List.foldr,binaryOp,Assign.Code.Safe,Assign.Code.eval,Assign.Operation.value,
      Assign.Operand.val,Op.apply,reg_write,d,prepared,named_regs]
    omega)).1
  have frame : classify.eval d = tagged d x y := by
    refine Data.eq_regs rfl ?_
    intro i; by_cases ex : i=2 <;> by_cases ey : i=3 <;>
      simp_all +decide [classify,List.foldr,binaryOp,Assign.Code.eval,Assign.Operation.value,
        Assign.Operand.val,Op.apply,tagged,x,y,reg_write,d,prepared,named_regs]
  rw [frame] at classifier
  have choose := select_run neg term out d rfl rfl fit (show x ≤ M by dsimp [x]; omega)
    (show y ≤ M by dsimp [y]; omega) (by simpa only [x,y,Nat.sub_pos_iff_lt] using run)
  exact .seq power (.seq classifier choose)

def resolve (out : Data 24) (wire : Fin n → Nat) :=
  if out.regs externalReg=0 then out.regs sourceReg
  else if h : out.regs sourceReg<n then wire ⟨out.regs sourceReg,h⟩ else 0

/-- The result registers are those consumed by the grammar writer.
For an external source, its local port is interpreted using the caller's
wiring map. This also permits multiple ports connected to the same source. -/
def Answers (out : Data 24) (wire : Fin n → Nat) (r : Row) (wanted : Nat) : Prop :=
  out.regs directionReg = (match r.direction with | .atLeast => 0 | .atMost => 1) ∧
  out.regs cutoffReg = r.cutoff ∧ out.regs countReg = r.arity ∧
  ∀ slot : Fin r.arity, slot.val=wanted → resolve out wire = r.source slot

private theorem neg_run (a : Arguments) (input : List Unit) (idx : Fin n) (wire : Fin n → Nat)
    (same : a.gateNumber=idx.val) (fit : (prepared a input).Fits M) (one : 1 ≤ M) :
    ∃ out, Exec M negCode.block (Assign.store (prepared a input)) [] out ∧
      Answers out wire ⟨.atMost,0,1,fun _ => wire idx⟩ a.wanted := by
  let d := prepared a input
  have run := (negCode.run d fit (by
    simp +decide [negCode,List.foldr,Assign.set,Assign.Code.Safe,Assign.Operation.value,
      Op.apply,Assign.Operand.val,reg_write,d,prepared,named_regs,one]
    exact fit 10)).1
  refine ⟨_,run,rfl,rfl,rfl,?_⟩
  intro slot eq
  change (if 1=0 then a.gateNumber else if h : a.gateNumber<n then wire ⟨a.gateNumber,h⟩ else 0) = _
  simp [same,idx.isLt]

private theorem term_run (k p base wanted : Nat) (t : Fin (r*2^k)) (input : List Unit)
    (wire : Fin (r*k) → Nat) (cap : (Arguments.mk r k p base (r*k+t.val) wanted).bound ≤ M) :
    let a := Arguments.mk r k p base (r*k+t.val) wanted
    ∃ out, Exec M termReader (Assign.store (prepared a input)) [] out ∧
      Answers out wire (literalRow base wire t) wanted := by
  let a := Arguments.mk r k p base (r*k+t.val) wanted
  let d := prepared a input
  let copy := (block t).val
  let rowNum := (offset t).val
  let port := k*copy+wanted
  let bit := rowNum.testBit (k-1-wanted)
  change base+r*k+r*2^k+r*p+r+k+p+wanted+2 ≤ M at cap
  have ht := t.isLt
  have cp := (block t).isLt
  change copy < r at cp
  have localBound : k*copy ≤ r*k := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt cp)
  have rowBound : 2^k ≤ r*2^k := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt cp)
  have width : 0 < 2^k := Nat.pow_pos (by decide)
  have fit : d.Fits M := by
    apply write_fits _ (by change 2^k ≤ M; omega)
    intro i; simp only [named,a]; split <;> omega
  have safe : literalCode.Safe d M := by
    simp +decide [-Nat.testBit_mod_two_pow,literalCode,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,
      Assign.Operation.value,Op.apply,binaryOp,Assign.set,reg_write,d,prepared,named_regs,a]
    have q : t.val/2^k = copy := rfl
    have u : t.val%2^k = rowNum := rfl
    have hrow := (offset t).isLt
    change rowNum < 2^k at hrow
    have hb : bit.toNat ≤ 1 := by cases bit <;> decide
    change (rowNum.testBit (k-1-wanted)).toNat ≤ 1 at hb
    rw [q,u]
    omega
  let e := literalCode.eval d
  obtain ⟨run,fit'⟩ := literalCode.run d fit safe
  have data : e.regs 1=bit.toNat ∧ e.regs 4=port ∧ e.regs 3=k ∧ e.regs 5=0 ∧ e.regs 6=k ∧ e.regs 8=base := by
    simp +decide [e,literalCode,List.foldr,Assign.Code.eval,Assign.Operand.val,Assign.Operation.value,
      Op.apply,binaryOp,Assign.set,reg_write,d,prepared,named_regs,a,port,copy,rowNum,bit,block,offset]
  obtain ⟨hb,hp,hn,hd,hc,hbase⟩ := data
  have ans (z : Data 19) (dir : z.regs 5=0) (cut : z.regs 6=k) (count : z.regs 3=k)
      (flag : z.regs 1=bit.toNat) (src : z.regs 4=if bit then port else base+port) :
      Answers (Assign.store z) wire (literalRow base wire t) wanted := by
    refine ⟨dir,cut,count,?_⟩
    intro b eq
    have portEq : port = (address (block t) b).val := by change k*copy+wanted = k*copy+b.val; rw [eq]
    have bitEq : wordAt k (offset t).val b = bit := by simp [wordAt,bit,rowNum,eq]
    change (if z.regs 1=0 then z.regs 4 else if h : z.regs 4 < r*k then wire ⟨z.regs 4,h⟩ else 0) = _
    simp only [literalRow,bitEq,flag,src]
    by_cases bval : bit=true
    · simp [bval,portEq]
      intro bad; exact False.elim (Nat.not_le_of_lt (address (block t) b).isLt bad)
    · simp [Bool.eq_false_iff.mpr bval,portEq]
  change ∃ out, Exec M termReader (Assign.store d) [] out ∧ _
  cases bval : bit with
  | false =>
    have no : (Probe.dec (Assign.reg (1 : Fin 19))).take (Assign.store e) = none := by simp [Probe.take,hb,bval]
    have plus := (binaryOp .plus 4 8 4).run e fit' (by
      change e.regs 8 ≤ M ∧ e.regs 4 ≤ M ∧ e.regs 8+e.regs 4 ≤ M
      rw [hbase,hp]; dsimp [port]; omega)
    refine ⟨_,.seq run (.no no plus.1),?_⟩
    apply ans <;> simp +decide [binaryOp,Assign.Code.eval,Assign.Operation.value,Op.apply,Assign.Operand.val,
      reg_write,hc,hn,hd,hp,hb,hbase,bval]
  | true =>
    let atFlag := Assign.reg (1 : Fin 19)
    let s := Assign.store e
    have one : s.regs atFlag=1 := by simp [s,atFlag,hb,bval]
    have take : (Probe.dec atFlag).take s = some (s.write atFlag 0) := by simp [Probe.take,one,Data.write]
    have undo : (s.write atFlag 0).inc atFlag=s := by
      simp only [Data.inc,Data.write,put_get,put_twice]
      rw [show 0+1=s.regs atFlag from one.symm,put_self]
    have sfit := Assign.store_fits fit'
    have restored := Exec.inc (r := atFlag) (write_fits sfit (i := atFlag) (Nat.zero_le M))
      (show ((s.write atFlag 0).inc atFlag).Fits M by rw [undo]; exact sfit)
    rw [undo] at restored
    exact ⟨s,.seq run (.yes sfit take restored),ans e hd hc hn hb (by simpa [bval] using hp)⟩

private theorem or_fields_run (s : Data 24) (fit : s.Fits M) (one : 1 ≤ M) :
    ∃ out, Exec M orFields s [] out ∧ out.regs externalReg=0 ∧ out.regs directionReg=0 ∧
      out.regs cutoffReg=1 ∧ out.regs countReg=s.regs countReg ∧ out.regs sourceReg=s.regs sourceReg := by
  have a := Assign.clear_run s externalReg fit
  have b := Assign.clear_run _ directionReg a.finish
  have c := Assign.clear_run _ cutoffReg b.finish
  let t := ((s.write externalReg 0).write directionReg 0).write cutoffReg 0
  have inc : (t.inc cutoffReg).Fits M := write_fits c.finish (show t.regs cutoffReg+1 ≤ M by
    simpa [t,reg_write] using one)
  refine ⟨_,.seq a (.seq b (.seq c (.inc c.finish inc))),?_⟩
  simp +decide [Data.inc,put,reg_write,externalReg,directionReg,cutoffReg,countReg,sourceReg]

abbrev Bank {k p : Nat} (r : Nat) (f : Word k → Word p) :=
  Net.ofDNF (SharedDNF.Embedding.circuit r (fun w _ => f w))

/-- The register-level contract can be composed with a larger writer.
All three gate types start at the same entry point. -/
theorem bank_exec (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (computes : ∀ w, LocalLookup.Answers δ space entry w (List.ofFn (f w)))
    (base : Nat) (wire : Fin (r*k) → Nat) (g : Fin (Bank r f).size) (wanted : Nat) (xs : List Unit)
    (cap : (Arguments.mk r k p base g.val wanted).bound ≤ M)
    (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∃ out, Exec M (bankReader δ entry) (queryInput ⟨r,k,p,base,g.val,wanted⟩ xs) [] out ∧
      Answers out wire (row (Bank r f) base wire g) wanted := by
  let a := Arguments.mk r k p base g.val wanted
  have hg := g.isLt
  change g.val < (0+r*k)+(r*2^k+r*p) at hg
  have size : g.val < r*k+r*2^k+r*p := by omega
  have positive : 0<r := by cases r <;> simp_all
  have rows : 2^k ≤ r*2^k := Nat.le_mul_of_pos_left _ positive
  have bound : base+r*k+r*2^k+r*p+r+k+p+wanted+2 ≤ M := cap
  have rowCap : 2^k ≤ M := by omega
  have one : 1 ≤ M := by omega
  let output := (decode.block.seq (routine δ entry)).seq orFields
  let pick := fun (idx : Nat) => if idx<r*k then negCode.block else if idx<r*k+r*2^k then termReader else output
  suffices part : ∃ out, Exec M (pick g.val) (Assign.store (prepared a xs)) [] out ∧
      Answers out wire (row (Bank r f) base wire g) wanted by
    obtain ⟨out,run,answers⟩ := part
    exact ⟨out,choose_run a xs cap rowCap size _ _ _ run,answers⟩
  let query := fun t (_ : Nat) (col : Nat) => (List.ofFn (f (wordAt k t)))[col]?.getD false
  have valid (t : Fin (2^k)) (i : Fin r) (b : Fin p) :
      query t.val (i.val+1) b.val = f (wordAt k t.val) b := by simp [query]
  dsimp only [a]
  refine Fin.addCases (m := 0+r*k) (n := r*2^k+r*p) (fun left => ?_) (fun right => ?_) g
  · refine Fin.addCases (m := 0) (n := r*k) (fun z => z.elim0) (fun b => ?_) left
    let a := Arguments.mk r k p base b.val wanted
    have fit : (prepared a xs).Fits M := by
      apply write_fits _ rowCap
      intro i; simp only [named,a]; split <;> have := b.isLt <;> omega
    have run := neg_run a xs b wire rfl fit one
    rw [← lookupRow_correct (fun w _ => f w) base wire query valid]
    simpa only [lookupRow,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd,Nat.zero_add,
      pick,ite_eq_left b.isLt] using run
  · refine Fin.addCases (m := r*2^k) (n := r*p) (fun t => ?_) (fun u => ?_) right
    · have ht := t.isLt
      have left : ¬ r*k+t.val < r*k := by omega
      have below : r*k+t.val < r*k+r*2^k := by omega
      have run := term_run k p base wanted t xs wire bound
      rw [← lookupRow_correct (fun w _ => f w) base wire query valid]
      simpa only [lookupRow,Fin.addCases_right,Fin.addCases_left,Fin.val_natAdd,Fin.val_castAdd,
        Nat.zero_add,pick,ite_eq_right left,ite_eq_left below] using run
    · have recover : address (block u) (offset u) = u := Fin.ext (Nat.div_add_mod ..)
      generalize eq : block u = i at recover
      generalize col : offset u = j at recover
      subst u
      let g := gate f i j
      have gl : ¬ g.val < r*k := by change ¬ 0+r*k+(r*2^k+(p*i.val+j.val)) < r*k; omega
      have gr : ¬ g.val < r*k+r*2^k := by change ¬ 0+r*k+(r*2^k+(p*i.val+j.val)) < r*k+r*2^k; omega
      have run := output_gate_exec δ entry f computes base wire i j wanted xs (M := M) (by omega)
        (by omega) spaceCap labels
      obtain ⟨s,ran,count,src⟩ := run
      obtain ⟨out,tagged,flag,dir,cut,n,h⟩ := or_fields_run s ran.finish one
      change ∃ out, Exec M (pick g.val) _ [] out ∧ Answers out wire (row (Bank r f) base wire g) wanted
      rw [show pick g.val=output by simp [pick,gl,gr]]
      refine ⟨out,.seq ran tagged,?_,?_,n.trans count,?_⟩
      · rw [gate_row]; exact dir
      · rw [gate_row]; exact cut
      · intro slot ord
        simpa [resolve,flag,h] using src slot ord

/-- A complete halting run of the binary-work-tape reader, including a
workspace bound at every intermediate tape transition. -/
def ReadsRow (δ : LocalLookup.Program Q) (entry : Fin Q) (a : Arguments) (xs : List Unit)
    (wire : Fin n → Nat) (g : Row) (cells : Nat) : Prop :=
  let b := bankReader δ entry
  let start := (b.asm Fin.succ (0 : Fin (b.size+1))).entry
  let d := queryInput a xs
  ∃ out, Steps (physicalStep b.program) (Within cells) (encode (d.atPC start)) [] (encode (out.atPC 0)) ∧
    physicalStep b.program (encode (out.atPC 0)) = none ∧ Answers out wire g a.wanted

abbrev BankRead (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p) (base : Nat)
    (wire : Fin (r*k) → Nat) (g : Fin (Bank r f).size) (wanted : Nat) (xs : List Unit) (cells : Nat) :=
  ReadsRow δ entry ⟨r,k,p,base,g.val,wanted⟩ xs wire (row (Bank r f) base wire g) cells

theorem bound_bits (a : Arguments) (hk : a.width ≤ b) (hr : a.copies ≤ 2^b)
    (hp : a.outputs ≤ 2^b) (hb : a.base ≤ 2^b) (hw : a.wanted ≤ 2^b) : a.bound ≤ 2^(2*b+4) := by
  let B := 2^b
  have pow : 2^a.width ≤ B := Nat.pow_le_pow_right (by decide) hk
  have width : a.width ≤ B := Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)
  have pos : 0 < B := Nat.pow_pos (by decide)
  have sq : B ≤ B*B := Nat.le_mul_of_pos_right _ pos
  have neg := Nat.mul_le_mul hr width
  have terms := Nat.mul_le_mul hr pow
  have outs := Nat.mul_le_mul hr hp
  change _ ≤ B*B at neg terms outs
  have total : a.bound ≤ 16*(B*B) := by
    change a.base ≤ B at hb; change a.wanted ≤ B at hw; change a.outputs ≤ B at hp; change a.copies ≤ B at hr
    unfold Arguments.bound
    omega
  calc
    _ ≤ _ := total
    _ = 2^(2*b+4) := by rw [Nat.pow_add,Nat.two_mul,Nat.pow_add,Nat.mul_comm]

theorem bank_tapes (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (computes : ∀ w, LocalLookup.Answers δ space entry w (List.ofFn (f w)))
    (base : Nat) (wire : Fin (r*k) → Nat) (g : Fin (Bank r f).size) (wanted : Nat) (xs : List Unit)
    (hk : k ≤ b) (hr : r ≤ 2^b) (hp : p ≤ 2^b) (hb : base ≤ 2^b) (hw : wanted ≤ 2^b)
    (hs : space ≤ b) (labels : (Q+2)*3 ≤ 2^b) :
    BankRead δ entry f base wire g wanted xs (2*b+6) := by
  have stacks : 3^space ≤ 2^(2*b+4) := calc
    _ ≤ (2^2)^space := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*space) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨out,run,spec⟩ := bank_exec δ entry f computes base wire g wanted xs
    (bound_bits _ hk hr hp hb hw) stacks (Nat.le_trans labels (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨path,halt⟩ := compiled_run run
  exact ⟨out,by simpa only [Nat.log2_two_pow,Nat.add_assoc] using path,halt,spec⟩

/-- One counter bit budget covers the polynomial layout parameters,
logarithmic local input, linear-space simulation, and finite control. -/
theorem log_budget (N D L Q c k : Nat) (hk : k ≤ c*(N.log2+1)) :
    let b := (D+(L+1)*(c+1)+(Q+2)*3)*(N.log2+2)
    (N+2)^D ≤ 2^b ∧ k ≤ b ∧ L*(k+1) ≤ b ∧ (Q+2)*3 ≤ 2^b := by
  let ell := N.log2+2
  let A := D+(L+1)*(c+1)+(Q+2)*3
  let b := A*ell
  have pow : N+2 ≤ 2^ell := by
    have lt := Nat.lt_log2_self (n := N)
    dsimp [ell]
    rw [show N.log2+2=(N.log2+1)+1 from rfl,Nat.pow_succ]
    omega
  have mult (x : Nat) (h : x ≤ A) : x*ell ≤ b := Nat.mul_le_mul_right _ h
  have poly : (N+2)^D ≤ 2^b := calc
    _ ≤ (2^ell)^D := Nat.pow_le_pow_left pow _
    _ = 2^(D*ell) := by rw [← Nat.pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (mult _ (by dsimp [A]; omega))
  have positive : 0 < ell := by dsimp [ell]; omega
  have k1 : k+1 ≤ (c+1)*ell := by
    have step : c*(N.log2+1) ≤ c*ell := Nat.mul_le_mul_left _ (by dsimp [ell]; omega)
    rw [Nat.add_mul,Nat.one_mul]; omega
  have large : c+1 ≤ (L+1)*(c+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ks := Nat.le_trans k1 (mult _ (by dsimp [A]; omega))
  have source : L*(k+1) ≤ b := calc
    _ ≤ (L+1)*((c+1)*ell) := Nat.mul_le_mul (Nat.le_succ _) k1
    _ = ((L+1)*(c+1))*ell := (Nat.mul_assoc ..).symm
    _ ≤ _ := mult _ (by dsimp [A]; omega)
  have lab : (Q+2)*3 ≤ A := by dsimp [A]; omega
  have labels : (Q+2)*3 ≤ 2^b := Nat.le_trans lab (Nat.le_trans (Nat.le_mul_of_pos_right A positive)
    (Nat.le_of_lt Nat.lt_two_pow_self))
  exact ⟨poly,Nat.le_trans (Nat.le_succ _) ks,source,labels⟩

/-- At logarithmic local precision and polynomially bounded bank dimensions
and addresses, all query work tapes use logarithmic space in problem length.
The coefficient depends only on the dimension and precision bounds and
the finite transition table; the code is independent of problem length. -/
theorem bank_logspace (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (computes : ∀ w, LocalLookup.Answers δ (L*(k+1)) entry w (List.ofFn (f w)))
    (base : Nat) (wire : Fin (r*k) → Nat) (g : Fin (Bank r f).size) (wanted : Nat) (xs : List Unit)
    (hk : k ≤ c*(N.log2+1)) (hr : r ≤ (N+2)^D) (hp : p ≤ (N+2)^D) (hb : base ≤ (N+2)^D)
    (hw : wanted ≤ (N+2)^D) :
    BankRead δ entry f base wire g wanted xs (2*((D+(L+1)*(c+1)+(Q+2)*3)*(N.log2+2))+6) := by
  obtain ⟨poly,ks,source,labels⟩ := log_budget N D L Q c k hk
  exact bank_tapes δ entry f computes base wire g wanted xs ks
    (Nat.le_trans hr poly) (Nat.le_trans hp poly) (Nat.le_trans hb poly) (Nat.le_trans hw poly) source labels

/-- Specialization to the actual all-pairs attention score circuit. A direct
input reference uses the score circuit's query/key wiring, including both
occurrences of a state on the diagonal. -/
theorem score_gates_logspace (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, LocalLookup.Answers δ (L*((p+p)+1)) entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (base : Nat) (wire : Fin (n*p) → Nat) (g : Fin (Net.ofDNF (SharedDNF.AttentionScores.circuit n score)).size)
    (wanted : Nat) (xs : List Unit) (precision : p ≤ c*(n.log2+1))
    (outputs : q ≤ (n+2)^D) (origin : base ≤ (n+2)^D) (slot : wanted ≤ (n+2)^D) :
    ReadsRow δ entry ⟨n*n,p+p,q,base,g.val,wanted⟩ xs (wire ∘ SharedDNF.AttentionScores.stateWire)
      (row (Net.ofDNF (SharedDNF.AttentionScores.circuit n score)) base wire g)
      (2*((D+2+(L+1)*(c+c+1)+(Q+2)*3)*(n.log2+2))+6) := by
  have mono : (n+2)^D ≤ (n+2)^(D+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have copies : n*n ≤ (n+2)^(D+2) := by
    have sq : n*n ≤ (n+2)*(n+2) := Nat.mul_le_mul (by omega) (by omega)
    have h : (n+2)^2 ≤ (n+2)^(D+2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_two] at h
    exact Nat.le_trans sq h
  unfold SharedDNF.AttentionScores.circuit
  rw [← rewire_row (SharedDNF.Embedding.circuit (n*n) (fun v _ => SharedDNF.AttentionScores.lookup score v))]
  exact bank_logspace (r := n*n) (N := n) (D := D+2) (c := c+c) δ entry _ computes base _ g wanted xs (by rw [Nat.add_mul]; exact Nat.add_le_add precision precision)
    copies (Nat.le_trans outputs mono) (Nat.le_trans origin mono) (Nat.le_trans slot mono)

#print axioms score_gates_logspace
#print axioms bank_exec
#print axioms bank_logspace
end Threshold.Layout.LookupWires
