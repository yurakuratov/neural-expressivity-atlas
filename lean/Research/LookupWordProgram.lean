import Research.LookupFrame
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LookupGateAddress

namespace Research.LookupFormula
open Threshold.Layout (Shape)
open SharedDNF (Word wordAt)
open SharedDNF.UniformDNF.Controller.CounterMachine
open Threshold.Layout.LookupWires (reg_write)
open SharedDNF.UniformDNF.Controller (Op)
abbrev Expr := Shape (Fin 5)

/-- Both readings of the input word are useful: the embedding packs a
one-based position big endian; local field arithmetic reads little endian. -/
def ceiling (k : Nat) := 16*((2^k)*(2^k))*((2^k)*(2^k))
def args (k row col : Nat) : Fin 5 → Nat :=
  fun i => [k,BinaryWord.value (wordAt k row),row % 2^k,min col (ceiling k),ceiling k][i.val]!

private def scan (w x j k acc p : Nat) (input : List Unit) : Data 10 :=
  ⟨input,fun i => match i.val with | 0 => w | 1 => x | 2 => j | 3 => k | 4 => acc | 5 => p | _ => 0⟩
private theorem scan_regs (w x j k a p : Nat) (xs : List Unit) (i : Fin 10) :
    (scan w x j k a p xs).regs i = if i=0 then w else if i=1 then x else
      if i=2 then j else if i=3 then k else if i=4 then a else if i=5 then p else 0 := by
  revert i
  iterate 10 (refine Fin.cases (by rfl) ?_)
  exact fun i => i.elim0

private def op (o : Op) (d : Fin 10) (x y : Assign.Operand 10) : Assign.Code 10 :=
  .assign (.arith o) d x y
private def step : Assign.Code 10 := [
  .assign .bit 6 (.reg 1) (.reg 3),
  op .times 6 (.reg 6) (.reg 5), op .plus 4 (.reg 4) (.reg 6),
  op .plus 5 (.reg 5) (.reg 5), Assign.set 6 (.const 0)].foldr .seq .skip
private def loop := Block.loop (.dec (Assign.reg (3 : Fin 10))) step.block

private theorem scan_fits (hw : w≤M) (hx : x≤M) (hj : j≤M) (hk : k≤M) (ha : a≤M) (hp : p≤M) :
    (scan w x j k a p input).Fits M := by
  intro i; have h := i.isLt
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => assumption
  | ⟨_+6,_⟩ => simp [scan]

private theorem reverse_succ (k x : Nat) :
    BinaryWord.value (wordAt (k+1) x) = 2*BinaryWord.value (wordAt k x)+(x.testBit k).toNat := by
  change 2*BinaryWord.value (fun i : Fin k => x.testBit (k+1-1-i.succ.val)) + _ = _
  have eq : (fun i : Fin k => x.testBit (k+1-1-i.succ.val))=wordAt k x := by
    funext i; congr 1; simp [Fin.val_succ,Nat.sub_sub,Nat.add_comm]
  rw [eq]; rfl

private theorem scan_run (k : Nat) (hw : w≤M) (hx : x≤M) (hj : j≤M) (hk : k≤M)
    (a p : Nat) (lo : a<p) (bound : p*2^k≤M) :
    Exec M loop (Assign.store (scan w x j k a p input)) []
      (Assign.store (scan w x j 0 (a+p*BinaryWord.value (wordAt k x)) (p*2^k) input)) := by
  induction k generalizing a p with
  | zero =>
    simp only [BinaryWord.value,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.mul_one] at *
    exact .stop (Assign.store_fits (scan_fits hw hx hj hk (by omega) (by omega))) (by rfl)
  | succ k ih =>
    let bit := (x.testBit k).toNat
    have small := (x.testBit k).toNat_le
    have pb := Nat.mul_le_mul_right p small
    change bit*p≤1*p at pb
    have enough : (p+p)*2^k≤M := by simpa [Nat.pow_succ,Nat.add_mul,Nat.mul_assoc,Nat.mul_two,Nat.mul_add] using bound
    have pp : p+p≤M := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) enough
    have next := ih (by omega) (a+bit*p) (p+p) (by simpa using (show a+bit*p<p+p by omega)) enough
    let d := scan w x j k a p input
    have fit := scan_fits (input:=input) hw hx hj (by omega : k≤M) (by omega : a≤M) (by omega : p≤M)
    have after : (step.eval d)=scan w x j k (a+bit*p) (p+p) input := by
      refine Data.eq_regs rfl ?_
      intro i
      simp +decide [step,op,Assign.Code.eval,Assign.set,Assign.Operation.value,Assign.Operand.val,Op.apply,reg_write,d,scan,bit]
      match i with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨_+7,_⟩ => rfl
    have safe : step.Safe d M := by
      simp +decide [step,op,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,Assign.Operand.val,Op.apply,reg_write,d,scan_regs,←show bit=(x.testBit k).toNat from rfl]
      omega
    have body := (step.run d fit safe).1
    rw [after] at body
    have t : (Probe.dec (Assign.reg (3 : Fin 10))).take (Assign.store (scan w x j (k+1) a p input)) = some (Assign.store d) := by
      change some ((Assign.store _).write _ k)=_
      rw [←Assign.store_write]; congr 2
      refine Data.eq_regs rfl (fun i => ?_)
      by_cases eq : i=3
      · subst i; rfl
      · simp [reg_write,eq,d,scan]; match i with
        | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
        | ⟨3,_⟩ => contradiction
        | ⟨4,_⟩ | ⟨5,_⟩ | ⟨_+6,_⟩ => rfl
    have eq : a+p*BinaryWord.value (wordAt (k+1) x) =
        a+bit*p+(p+p)*BinaryWord.value (wordAt k x) := by
      rw [reverse_succ,Nat.mul_add,Nat.add_mul,←Nat.mul_assoc,Nat.mul_two,Nat.add_mul,Nat.mul_comm p (x.testBit k).toNat]
      dsimp [bit]; omega
    rw [eq,show p*2^(k+1)=(p+p)*2^k by simp [Nat.pow_succ,Nat.mul_two,Nat.add_mul,Nat.mul_add]]
    exact .again (Assign.store_fits (scan_fits hw hx hj hk (by omega) (by omega))) t body next


private def init : Assign.Code 10 :=
  (Assign.set 3 (.reg 0)).seq (Assign.set 5 (.const 1))

private def prepare : Assign.Code 10 := [
  Assign.set 3 (.reg 2),
  op .remainder 2 (.reg 1) (.reg 5), Assign.set 1 (.reg 4),
  op .times 4 (.reg 5) (.reg 5), op .times 5 (.const 16) (.reg 4),
  op .times 4 (.reg 5) (.reg 4), op .minus 6 (.reg 3) (.reg 4),
  .ifZero 6 .skip (Assign.set 3 (.reg 4))].foldr .seq .skip

private def evalCode (e : Expr) (small : extra e<5) :=
  (compile (R:=10) e (fun i => i.castAdd 5) 5 (by omega)).code

private def finish : Block (15+1) :=
  (Block.branch (.dec (Assign.reg (5 : Fin 10)).succ) (.inc 0) .skip).seq
    (((Assign.wipe 10).rename Assign.reg).lift)

def kernel (e : Expr) (small : extra e<5) : Block (15+1) :=
  (((init.block.seq loop).seq (prepare.block.seq (evalCode e small).block)).lift).seq finish

private theorem capFacts (k : Nat) :
    16≤ceiling k ∧ k<ceiling k ∧ 2^k<ceiling k := by
  have p := Nat.two_pow_pos k
  have h := Nat.lt_two_pow_self (n:=k)
  let P := 2^k
  have q : 1≤P*P := Nat.mul_pos p p
  have ll : P ≤ P*P := Nat.le_mul_of_pos_right _ p
  have big : 16*(P*P)≤16*(P*P)*(P*P) := Nat.le_mul_of_pos_right _ q
  change 16≤16*(P*P)*(P*P) ∧ k<16*(P*P)*(P*P) ∧ P<16*(P*P)*(P*P)
  omega

private theorem args_le (k x j : Nat) (i : Fin 5) : args k x j i≤ceiling k := by
  have ⟨_,hk,hp⟩ := capFacts k
  have rv := BinaryWord.value_lt (wordAt k x)
  have lo := Nat.mod_lt x (Nat.two_pow_pos k)
  match i with
  | ⟨0,_⟩ => exact Nat.le_of_lt hk
  | ⟨1,_⟩ | ⟨2,_⟩ => change _ ≤ ceiling k; first | exact Nat.le_trans (Nat.le_of_lt rv) (Nat.le_of_lt hp) | exact Nat.le_trans (Nat.le_of_lt lo) (Nat.le_of_lt hp)
  | ⟨3,_⟩ => exact Nat.min_le_right .. 
  | ⟨4,_⟩ => exact Nat.le_refl _

theorem kernel_run (e : Expr) (small : extra e<5) (w x j : Nat) (input : List Unit)
    (hw : w≤M) (hx : x≤M) (hj : j≤M) (hc : ceiling w≤M) (bound : e.bound (ceiling w)≤M)
    (bit : Bool) (ok : e.value (args w x j)=bit.toNat) :
    Exec M (kernel e small) ((Assign.store (seed input w x j)).push 0) [] ((Assign.store (blank input)).push bit.toNat) := by
  let s := seed input w x j
  have f : s.Fits M := by
    intro i
    change (if i=0 then w else if i=1 then x else if i=2 then j else 0)≤M
    split
    · exact hw
    split
    · exact hx
    split <;> omega
  have ⟨c,hk,hp⟩ := capFacts w
  have pow : 2^w≤M := by omega
  have a := init.run s f (by simp +decide [s,seed,init,Assign.Code.Safe,Assign.set,
    Assign.Operand.val,Assign.Operation.value,Op.apply]; omega)
  have ready : init.eval s=scan w x j w 0 1 input := by
    refine Data.eq_regs rfl ?_; intro i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨_+6,_⟩ => rfl
  rw [ready] at a
  have loopRun := scan_run w hw hx hj hw 0 1 (by decide) (by simpa using pow)
    (input:=input)
  simp only [Nat.zero_add,Nat.one_mul] at loopRun
  let mid := scan w x j 0 (BinaryWord.value (wordAt w x)) (2^w) input
  have p := Nat.two_pow_pos w
  have sq := Nat.mul_pos p p
  have l1 : 16*(2^w*2^w)≤ceiling w := Nat.le_mul_of_pos_right _ sq
  have safe : prepare.Safe mid M := by
    have rv := BinaryWord.value_lt (wordAt w x)
    have lo := Nat.mod_lt x p
    simp +decide [prepare,mid,scan_regs,op,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operand.val,
      Assign.Operation.value,Op.apply,reg_write]
    unfold ceiling at hc l1
    omega
  obtain ⟨prep,pfit⟩ := prepare.run mid (scan_fits hw hx hj (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt (BinaryWord.value_lt _)) pow) pow) safe
  let d := prepare.eval mid
  have rd (i : Fin 5) : d.regs (i.castAdd 5)=args w x j i := by
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ =>
      simp +decide [d,prepare,mid,scan_regs,op,Assign.Code.eval,Assign.set,Assign.Operand.val,
        Assign.Operation.value,Op.apply,reg_write,args,ceiling]
      split <;> rename_i hh <;> simp +decide [Nat.min_def,Nat.sub_eq_zero_iff_le, reg_write, scan_regs] at hh ⊢ <;> (first | rfl | omega | split <;> omega)
  let ec := compile (R:=10) e (fun i : Fin 5 => i.castAdd 5) 5 (by omega)
  obtain ⟨valid,val,_⟩ := ec.correct d (fun i => i.isLt) rd (args_le w x j) bound
  obtain ⟨exec,fit⟩ := ec.code.run d pfit valid
  let z := ec.code.eval d
  have atBit : z.regs 5=bit.toNat := val.trans ok
  have inEq : z.input=input := by
    have same (cc : Assign.Code 10) (u : Data 10) : (cc.eval u).input=u.input := by
      induction cc generalizing u with
      | skip | assign => rfl
      | seq _ _ ih jh => exact (jh _).trans (ih _)
      | ifZero _ _ _ ih jh => simp only [Assign.Code.eval]; split <;> first | apply ih | apply jh
    exact (same _ _).trans ((same prepare mid).trans rfl)
  have pre := ((a.1.seq loopRun).seq (prep.seq exec)).push (Nat.zero_le M)
  suffices last : Exec M finish ((Assign.store z).push 0) [] ((Assign.store (blank input)).push bit.toNat) from pre.seq last
  have wipe (u : Data 10) (fit : u.Fits M) (_ : u.input=input) (flag : Nat) (hf : flag≤M) :=
    (Assign.store_run (Assign.wipe_run u fit)).push hf
  cases bit with
  | false =>
    have miss : (Probe.dec (Assign.reg (5 : Fin 10)).succ).take ((Assign.store z).push 0)=none := by
      change (Probe.dec (Assign.reg (5 : Fin 10))).lift.take _=_
      rw [probe_push]; simp [Probe.take,atBit]
    exact .seq (.no miss (.skip (push_fits (Nat.zero_le M) (Assign.store_fits fit))))
      (by simpa only [blank,inEq] using! wipe z fit inEq 0 (Nat.zero_le _))
  | true =>
    let u := z.write 5 0
    have pos : 1≤M := by omega
    have hit : (Probe.dec (Assign.reg (5 : Fin 10)).succ).take ((Assign.store z).push 0)=some ((Assign.store u).push 0) := by
      change (Probe.dec (Assign.reg (5 : Fin 10))).lift.take _=_
      rw [probe_push]; simp only [Probe.take, Assign.store, Fin.addCases_left, Assign.reg, atBit, Bool.toNat_true, Option.map_some]; change some (((Assign.store z).write (Assign.reg 5) 0).push 0)=_; rw [← Assign.store_write]; rfl
    exact .seq (.yes (push_fits (Nat.zero_le _) (Assign.store_fits fit)) hit
      (front_inc _ pos (Assign.store_fits (write_fits fit (Nat.zero_le _)))))
      (by simpa only [blank,show u.input=input from inEq] using! wipe u (write_fits fit (Nat.zero_le _)) inEq 1 pos)
def machine (e : Expr) (small : extra e<5) : Threshold.Layout.LocalLookup.Program 1 :=
  .registers (fun _ => isolated (kernel e small))

/-- One space multiplier works for every row, width, column and calling frame. -/
theorem answers (e : Expr) (small : extra e<5) :
    ∃ A, ∀ L, A≤L → ∀ k (w : Word k) (bs : List Bool),
      (∀ row col, wordAt k row=w → e.value (args k row col)=(bs[col]?.getD false).toNat) →
      Threshold.Layout.LocalLookup.Answers (machine e small) (L*(k+1)) 0 w bs := by
  let f := fun u : Nat => 16*(u*u)*(u*u)
  have pol : Threshold.Polynomial f :=
    ((Threshold.Polynomial.constant 16).times (.times .variable .variable)).times (.times .variable .variable)
  obtain ⟨a,la⟩ := (pol.plus (e.bound_poly pol)).log_bound
  refine ⟨2*a+1,?_⟩
  intro L hL k w bs correct N M row wid col base room s hr hw fit fresh cap _ eq same
  subst k
  let k := s.regs wid
  have lb := la (2^k)
  simp only [Nat.log2_two_pow] at lb
  change (ceiling k+e.bound (ceiling k)).log2≤a*(k+2) at lb
  have ex : a*(k+2)+1≤L*(k+1) := by
    have := Nat.mul_le_mul_right (k+1) hL
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at *; omega
  have top := Nat.lt_log2_self (n:=ceiling k+e.bound (ceiling k))
  have mid := Nat.pow_le_pow_right (by decide : 0<2) (show (ceiling k+e.bound (ceiling k)).log2+1≤L*(k+1) by omega)
  have total := Nat.le_trans (Nat.pow_le_pow_left (show 2≤3 by decide) (L*(k+1))) cap
  exact isolated_run _ s fit row wid col room hr hw fresh
    (kernel_run e small _ _ _ _ (fit _) (fit _) (fit _) (by change ceiling k≤M; omega) (by change e.bound (ceiling k)≤M; omega) _ (correct _ _ same))

end Research.LookupFormula
