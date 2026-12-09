import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.GlobalGateRouting
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LocalLookupProgram
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterUnaryInput

/-! Position-dependent gates of the transformer embedding. One query word
contains the one-based position in the high bits and the token in the low bits. -/
namespace Threshold.Layout.EmbeddingReader
open SharedDNF (Word wordAt)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine
open CounterSelection

/-- Fixed width for all positions of a length-n sequence, including position n. -/
def inputWidth (n k : Nat) := n.log2+1+k
def inputWord (n k pos t : Nat) := wordAt (inputWidth n k) (pos*2^k+t)

/-- The high field is the one-based position and the low field is the token.
The packed integer fits the declared width even at the last position. -/
theorem input_fields (i : Fin n) (t : Fin (2^k)) :
    let packed := (i.val+1)*2^k+t.val
    packed < 2^(inputWidth n k) ∧ packed / 2^k=i.val+1 ∧ packed % 2^k=t.val := by
  have pos : 0 < 2^k := Nat.two_pow_pos _
  have hi : i.val+1 < 2^(n.log2+1) := Nat.lt_of_le_of_lt i.isLt Nat.lt_log2_self
  have lim := Nat.mul_le_mul_right (2^k) hi
  rw [Nat.succ_mul] at lim
  dsimp only
  constructor
  · rw [inputWidth,Nat.pow_add]
    have := t.isLt
    omega
  · rw [Nat.mul_comm (i.val+1),Nat.mul_add_div pos,Nat.div_eq_of_lt t.isLt,Nat.add_zero,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt t.isLt]
    exact ⟨rfl,rfl⟩

def Computes (δ : LocalLookup.Program Q) (entry : Fin Q) (space n : Nat) (φ : Word k → Nat → Word p) :=
  ∀ (i : Fin n) (t : Fin (2^k)), Answers δ space entry (inputWord n k (i.val+1) t.val)
    (List.ofFn (φ (wordAt k t.val) (i.val+1)))

private def pack : Assign.Code 25 := .assign (.arith .plus) 9 (.reg 7) (.reg 0)
private def clearPacked : Assign.Code 25 := Assign.set 9 (.const 0)
private def positionTest (δ : LocalLookup.Program Q) (entry : Fin Q) : Block 31 :=
  pack.block.lift.seq ((LocalLookup.predicate δ entry 9 4 5 15 (by decide)).seq clearPacked.block.lift)

private theorem position_test (δ : LocalLookup.Program Q) (entry : Fin Q) (s : Data 25)
    (fit : s.Fits M) (zero : s.regs 9=0) (free : ∀ i, s.regs (place 15 (by decide) i)=0)
    (added : s.regs 7+s.regs 0 ≤ M) (bits : List Bool)
    (run : Answers δ space entry (wordAt (s.regs 4) (s.regs 7+s.regs 0)) bits)
    (cap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    Exec M (positionTest δ entry) ((Assign.store s).push 0) []
      ((Assign.store s).push (bits[s.regs 5]?.getD false).toNat) := by
  let v := s.write 9 (s.regs 7+s.regs 0)
  have go := pack.run s fit (by exact ⟨fit 7,fit 0,added⟩)
  change Exec M _ _ [] (Assign.store v) ∧ v.Fits M at go
  have recover := LocalLookup.predicate_at δ entry (9 : Fin 25) 4 5 (base := 15) (by decide) (by decide) (by decide)
    v go.2 (fun i => by
      have ne : place 15 (N := 25) (by decide) i ≠ 9 := by
        intro eq; have e := congrArg Fin.val eq; change 15+i.val=9 at e; omega
      simpa [v,LookupWires.reg_write,ne] using free i)
    bits (by simpa +decide [v,LookupWires.reg_write] using run) cap labels
  let bit := bits[s.regs 5]?.getD false
  change Exec M _ _ [] ((Assign.store v).push bit.toNat) at recover
  have last := clearPacked.run v go.2 (by exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have frame : clearPacked.eval v = s := by
    change (s.write 9 _).write 9 0=s
    simp only [Data.write,put_twice]; rw [←zero,put_self]
  rw [frame] at last
  have small : bit.toNat ≤ M := recover.finish 0
  exact .seq (go.1.push (Nat.zero_le _)) (.seq recover (last.1.push small))

/-- Match the result ports used by the transformer grammar writer. -/
private def finish : Assign.Code 25 := [
    Assign.set 4 (.reg 1), .assign (.arith .plus) 5 (.reg 8) (.reg 2),
    Assign.set 6 (.const 0), Assign.set 7 (.const 1)].foldr .seq .skip

private def scanOR (δ : LocalLookup.Program Q) (entry : Fin Q) : Block 32 :=
  (CounterSelection.program (positionTest δ entry)).seq finish.block.lift.lift

/-- Besides the scan registers, retain the absolute request and wire ordinal.
Ten private registers at the far end of this frame implement the transducer. -/
def parameters (bits col wanted posOffset origin address : Nat) (aux : Fin 4 → Nat) : Data 21 :=
  ⟨[],fun j => match j.val with
    | 0 => bits | 1 => col | 2 => wanted | 3 => posOffset | 4 => origin | 6 => aux 0 | 7 => address | 8 => aux 1 | 9 => aux 2 | 10 => aux 3 | _ => 0⟩

def scanInput (d : Data 21) (limit pending : Nat) : Data 32 :=
  ((Assign.store (registers d 0 0 0 pending)).push 0).push limit

private theorem scan_or_run (δ : LocalLookup.Program Q) (entry : Fin Q) (φ : Word k → Nat → Word p) (proof : Computes δ entry space n φ)
    (i : Fin n) (j : Fin p) (wanted origin address : Nat)
    (aux : Fin 4 → Nat)
    (d : Data 21) (same : d=parameters (inputWidth n k) j.val wanted ((i.val+1)*2^k) origin address aux)
    (fit : d.Fits M) (wantCap : wanted+1 ≤ M) (originCap : origin+2^k ≤ M)
    (wordCap : (i.val+1)*2^k+2^k ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∃ out, Exec M (scanOR δ entry) (scanInput d (2^k) (wanted+1)) [] out ∧
      ScoreWires.Result out (Row.selected (2^k) (fun t => φ (wordAt k t) (i.val+1) j) (fun t => origin+t)) wanted := by
  subst d
  let d := parameters (inputWidth n k) j.val wanted ((i.val+1)*2^k) origin address aux
  let keep := fun t => φ (wordAt k t) (i.val+1) j
  have fits (t : Nat) (ht : t ≤ 2^k) : (state d keep wanted t).Fits M := by
    have ⟨hits,sel⟩ := scan_registers keep wanted t
    exact CounterSelection.fit fit (by omega) (by omega) (by omega) (Nat.le_trans (Nat.sub_le ..) wantCap)
  have tests : Tests (positionTest δ entry) d keep wanted (2^k) M := by
    intro t ht
    let st := state d keep wanted t
    have free (a : Fin 10) : st.regs (place 15 (by decide) a)=0 := by
      have e : place 15 (N := 25) (by decide) a = Fin.natAdd 15 a := Fin.ext rfl
      rw [e]
      have big : (Fin.natAdd 15 a : Fin 25) = (Fin.natAdd 11 a : Fin 21).succ.succ.succ.succ := Fin.ext (by change 15+a.val=11+a.val+4; omega)
      rw [big]
      change (match 11+a.val with | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | 6 => _ | 7 => _ | 8 => _ | 9 => _ | 10 => _ | _ => 0) = 0
      split <;> omega
    have test := position_test δ entry st (fits t (Nat.le_of_lt ht)) rfl free
      (by change (i.val+1)*2^k+t ≤ M; omega) _ (proof i ⟨t,ht⟩) spaceCap labels
    change Exec M _ _ [] ((Assign.store st).push ((List.ofFn (φ (wordAt k t) (i.val+1)))[j.val]?.getD false).toNat) at test
    simpa only [List.getElem?_ofFn,dite_eq_left j.isLt,Option.getD_some] using test
  have run := program_run d fit wanted (2^k) wantCap (by omega) tests
  let st := state d keep wanted (2^k)
  let matched := scan keep wanted (2^k)
  have selected : st.regs 2 ≤ 2^k := (scan_registers ..).2
  have originAt : st.regs 8 = origin := rfl
  have small : st.Fits M := fits _ (Nat.le_refl _)
  have ok : finish.Safe st M := by
    simp +decide [finish,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write]
    have := small 1; omega
  have done := ((finish.run st small ok).1.push (Nat.zero_le M)).push (Nat.zero_le M)
  refine ⟨_,.seq run done,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · change matched.hits+0=(scan keep 0 (2^k)).hits
    simp [matched,scan_hits]
  · intro b eq
    change origin+matched.selected=origin+(scan keep b.val (2^k)).selected
    rw [eq]


open Dimensions (Field)

/-- Numeric quantities that depend on the request. The ordinal counts only
the gates of the embedding. The first such gate follows the shared constant. -/
structure Header (α : Type) where
  rows : α
  bits : α
  column : α
  wordBase : α
  termBase : α
  bank : α
  termRow : α
  portBase : α
  base : α

private def makeHeader (n log p address rows : α)
    [Add α] [Mul α] [OfNat α 0] [OfNat α 1] [OfNat α 2] (tokenWidth : α) (sub div mod : α → α → α) (ifZero : α → α → α → α) : Header α :=
  let neg := n*tokenWidth
  let base := neg+1
  let g := sub address base
  let terms := n*rows
  let t := sub g neg
  let u := sub t terms
  let i := div u p
  { rows, bits := log+1+tokenWidth, column := mod u p, wordBase := (i+1)*rows,
    termBase := base+neg+rows*i, bank := ifZero (sub neg g) (ifZero (sub (neg+terms) g) 2 1) 0,
    termRow := mod t rows, portBase := tokenWidth*(div t rows), base }

private def symbolic (r : ScoreWires.WidthRule) (k : Nat) : Header Dimensions.Routing.Term :=
  makeHeader (.var (some .length)) (.var (some .logarithm)) (Dimensions.Routing.lift (Dimensions.stateWidth r))
    (.var none) (.lit (2^k)) (.lit k) (.bin .minus) (.bin .quotient) (.bin .remainder) .ifZero

def header (n k p address : Nat) : Header Nat :=
  makeHeader n n.log2 p address (2^k) k (·-·) (·/·) (·%·) (fun t z p => if t=0 then z else p)

private def Header.map (f : α → β) (h : Header α) : Header β :=
  ⟨f h.rows,f h.bits,f h.column,f h.wordBase,f h.termBase,f h.bank,f h.termRow,f h.portBase,f h.base⟩

private theorem fields_eval (r : ScoreWires.WidthRule) (n k address : Nat) :
    (symbolic r k).map (Shape.value (Dimensions.Routing.env n address)) =
      header n k (FloatAccumulator.width (r.bits n)) address := by
  simp only [symbolic,header,makeHeader,Header.map,Shape.value,Dimensions.Routing.lift_value,Dimensions.stateWidth_value]
  rfl

def jobs (r : ScoreWires.WidthRule) (k : Nat) : List (Dimensions.Job (Option Field)) :=
  let h := symbolic r k
  [(0,h.rows),(6,h.bits),(7,h.column),(9,h.wordBase),(10,h.termBase),
   (12,h.bank),(14,h.termRow),(15,h.portBase),(16,h.base)]

private def aux (h : Header Nat) (tag : Nat) : Fin 4 → Nat :=
  fun i => match i.val with | 0 => tag | 1 => h.termRow | 2 => h.portBase | _ => h.base

private def params (h : Header Nat) (address wanted : Nat) :=
  parameters h.bits h.column wanted h.wordBase h.termBase address (aux h 0)

private def initial (h : Header Nat) (address wanted : Nat) := scanInput (params h address wanted) h.rows 0

theorem setup_run (r : ScoreWires.WidthRule) (k : Nat) (xs : List Unit) (address wanted : Nat)
    (fit : (Dimensions.request xs 0 address wanted).Fits M) (nf : xs.length+1 ≤ N) (af : address ≤ N)
    (cap : xs.length+1+Dimensions.totalBound (jobs r k) N ≤ M) :
    let js := jobs r k
    let h := header xs.length k (FloatAccumulator.width (r.bits xs.length)) address
    ∃ out, Exec M (Dimensions.Routing.program js)
      (Assign.store (Dimensions.seed (Dimensions.extra js) (Dimensions.request xs 0 address wanted))) [] (Assign.store out) ∧
      Dimensions.lowView out=(initial h address wanted).write 12 h.bank := by
  have dests : ∀ j ∈ jobs r k, j.1 ≠ 13 := by
    intro j hj
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with h|h|h|h|h|h|h|h|h <;> subst j <;> simp only [] <;> decide
  obtain ⟨out,run,ready⟩ := Dimensions.Routing.program_run _ dests (Dimensions.request xs 0 address wanted) fit nf af cap
  refine ⟨out,run,?_⟩
  rw [ready,←fields_eval]
  change Dimensions.writeJobs (Dimensions.Routing.env xs.length address) _ _=_
  simp only [jobs,Dimensions.writeJobs,List.foldl_cons,List.foldl_nil]
  refine Data.eq_regs rfl ?_
  iterate 32
    refine Fin.cases (by rfl) ?_
  exact fun i => i.elim0

private def pending : Assign.Code 25 := .assign (.arith .plus) 3 (.reg 6) (.const 1)

private theorem pending_run (d : Data 21) (hd : d.Fits M) (w : d.regs 2=wanted) (cap : wanted+1 ≤ M) (hc : rows ≤ M) :
    Exec M pending.block.lift.lift (scanInput d rows 0) [] (scanInput d rows (wanted+1)) := by
  let st := registers d 0 0 0 0
  have fits : st.Fits M := CounterSelection.fit hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have atWant : st.regs 6=wanted := w
  have go := (pending.run st fits (by change st.regs 6 ≤ M ∧ 1 ≤ M ∧ st.regs 6+1 ≤ M; omega)).1
  have ready : pending.eval st = registers d 0 0 0 (wanted+1) := by
    change st.write 3 (st.regs 6+1) = _
    rw [atWant]
    refine Data.eq_regs rfl ?_
    iterate 4
      refine Fin.cases (by rfl) ?_
    intro j
    simp [LookupWires.reg_write,Fin.ext_iff,Fin.val_succ,st]
    rfl
  rw [ready] at go
  exact (go.push (Nat.zero_le _)).push hc

private def neg : Assign.Code 25 := [
  .assign (.arith .minus) 5 (.reg 11) (.reg 14), Assign.set 4 (.const 1),
  Assign.set 6 (.const 1), Assign.set 7 (.const 0)].foldr .seq .skip

private def literal (k : Nat) : Assign.Code 25 := [
  .assign (.arith .plus) 5 (.reg 13) (.reg 6),
  .assign (.arith .minus) 9 (.const (k-1)) (.reg 6),
  .assign .bit 9 (.reg 12) (.reg 9),
  .ifZero 9 (.assign (.arith .plus) 5 (.reg 14) (.reg 5)) .skip,
  Assign.set 4 (.const k), Assign.set 7 (.const k), Assign.set 6 (.const 0)].foldr .seq .skip

def branch (δ : LocalLookup.Program Q) (entry : Fin Q) (k : Nat) (tag : Fin 3) : Block 32 :=
  match tag.val with
  | 0 => neg.block.lift.lift
  | 1 => (literal k).block.lift.lift
  | _ => pending.block.lift.lift.seq (scanOR δ entry)

def machine (r : ScoreWires.WidthRule) (k : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q) :=
  let js := jobs r k
  (Dimensions.Routing.program js).seq ((Dimensions.dispatch 12 (branch δ entry k)).rename (Dimensions.port32 (Dimensions.extra js)))


private theorem plain_fits (h : Header Nat) (address wanted : Nat) (fit : (initial h address wanted).Fits M) :
    (registers (params h address wanted) 0 0 0 0).Fits M :=
  fun i => (Assign.store_reg ..) ▸ fit (Assign.reg i).succ.succ

private theorem neg_run (h : Header Nat) (address wanted : Nat) (fit : (initial h address wanted).Fits M) (one : 1 ≤ M) :
    ∃ out, Exec M neg.block.lift.lift (initial h address wanted) [] out ∧
      ScoreWires.Result out ⟨.atMost,0,1,fun _ => address-h.base⟩ wanted := by
  let st := registers (params h address wanted) 0 0 0 0
  have small : st.Fits M := plain_fits h address wanted fit
  have run := (neg.run st small (by
    simp +decide [neg,List.foldr,Assign.Code.Safe,Assign.set,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,one]
    have := small 11; have := small 14; omega)).1
  exact ⟨_,(run.push (Nat.zero_le _)).push (fit 0),rfl,rfl,rfl,fun _ _ => rfl⟩

private theorem literal_run (h : Header Nat) (k address wanted : Nat) (fit : (initial h address wanted).Fits M)
    (cap : h.base+h.portBase+wanted+k+1 ≤ M) :
    ∃ out, Exec M (literal k).block.lift.lift (initial h address wanted) [] out ∧
      ScoreWires.Result out ⟨.atLeast,k,k,fun b =>
        if h.termRow.testBit (k-1-b.val) then h.portBase+b.val else h.base+(h.portBase+b.val)⟩ wanted := by
  let st := registers (params h address wanted) 0 0 0 0
  have small : st.Fits M := plain_fits h address wanted fit
  have a : st.regs 6=wanted := rfl
  have b : st.regs 12=h.termRow := rfl
  have c : st.regs 13=h.portBase := rfl
  have d : st.regs 14=h.base := rfl
  have hk := small 12
  rw [b] at hk
  cases bit : h.termRow.testBit (k-1-wanted) <;> (
    have safe : (literal k).Safe st M := by
      simp +decide [literal,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.set,Assign.Operation.value,
        SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write,a,b,c,d,bit]
      omega
    let out := ((Assign.store ((literal k).eval st)).push 0).push h.rows
    refine ⟨out,(((literal k).run st small safe).1.push (Nat.zero_le _)).push (fit 0),?_,?_,?_,?_⟩
    · change ((literal k).eval st).regs 6=0
      rfl
    · change ((literal k).eval st).regs 7=k
      simp [literal,List.foldr,Assign.Code.eval,Assign.set,LookupWires.reg_write,Assign.Operand.val,Assign.Operation.value,SharedDNF.UniformDNF.Controller.Op.apply]
    · change ((literal k).eval st).regs 4=k
      simp +decide [literal,List.foldr,Assign.Code.eval,Assign.set,LookupWires.reg_write,Assign.Operand.val,Assign.Operation.value,SharedDNF.UniformDNF.Controller.Op.apply]
    · intro slot eq
      change ((literal k).eval st).regs 5=if h.termRow.testBit (k-1-slot.val) then _ else _
      simp +decide [literal,List.foldr,Assign.Code.eval,Assign.set,Assign.Operation.value,
        SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write,a,b,c,d,eq,bit])

private theorem select_case {h : Header Nat} {tag : Fin 3} (kind : h.bank=tag.val) (cap : tag.val ≤ M)
    (run : Exec M (branch δ entry k tag) (initial h address wanted) [] out) :
    Exec M (Dimensions.dispatch 12 (branch δ entry k)) ((initial h address wanted).write 12 h.bank) [] out := by
  rw [kind]
  exact Dimensions.dispatch_run _ _ tag _ rfl cap run

def gateCost (n k p wanted : Nat) :=
  n*k+1+n*k+n*2^k+n*p+(n+1)*2^k+k+wanted+4

abbrev NetAt (n : Nat) (φ : Word k → Nat → Word p) := Net.ofDNF (SharedDNF.Embedding.circuit n φ)

/-- The embedding subprogram, starting at the register frame computed by
the unary initializer. The direction, threshold, arity and source refer to
the original embedding circuit, including its actual input wires. -/
theorem bank_run (δ : LocalLookup.Program Q) (entry : Fin Q) (φ : Word k → Nat → Word p) (proof : Computes δ entry space n φ)
    (wanted : Nat) (cost : gateCost n k p wanted ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∀ g : Fin (NetAt n φ).size, let address := n*k+1+g.val
      let h := header n k p address
      (initial h address wanted).Fits M →
      ∃ out, Exec M (Dimensions.dispatch 12 (branch δ entry k)) ((initial h address wanted).write 12 h.bank) [] out ∧
        ScoreWires.Result out (netRow (NetAt n φ) g) wanted := by
  let query := fun (t pos col : Nat) => (List.ofFn (φ (wordAt k t) pos))[col]?.getD false
  have valid (t : Fin (2^k)) (i : Fin n) (j : Fin p) : query t.val (i.val+1) j.val=φ (wordAt k t.val) (i.val+1) j := by simp [query]
  unfold gateCost at cost
  intro g
  rw [show netRow (NetAt n φ) g = lookupRow n k p (n*k+1) Fin.val query g from (lookupRow_correct φ _ _ query valid g).symm]
  refine Fin.addCases (m := 0+n*k) (n := n*2^k+n*p) (fun a => ?_) (fun b => ?_) g
  · refine Fin.addCases (m := 0) (n := n*k) (fun a => a.elim0) (fun v => ?_) a
    simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.zero_add,lookupRow,Fin.addCases_left,Fin.addCases_right]
    let base := n*k+1
    let h := header n k p (base+v.val)
    have kind : h.bank=(0 : Fin 3).val := by
      change (if n*k-(base+v.val-base)=0 then _ else 0)=0
      rw [ite_eq_right (by have := v.isLt; omega)]
    have addr : n*k+1+v.val-h.base=v.val := Nat.add_sub_cancel_left ..
    intro fit
    obtain ⟨out,go,ok⟩ := neg_run h _ _ fit (by omega)
    exact ⟨out,select_case (tag := 0) kind (Nat.zero_le _) go,by simpa only [addr] using ok⟩
  · refine Fin.addCases (m := n*2^k) (n := n*p) (fun t => ?_) (fun u => ?_) b
    · simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.zero_add,lookupRow,Fin.addCases_left,Fin.addCases_right]
      let base := n*k+1
      let address := base+(n*k+t.val)
      let h := header n k p address
      have kind : h.bank=(1 : Fin 3).val := by
        change (if n*k-(address-base)=0 then (if n*k+n*2^k-(address-base)=0 then 2 else 1) else 0)=1
        have ht := t.isLt; dsimp [address]; rw [ite_eq_left (by omega),ite_eq_right (by omega)]
      have term : h.termRow=(SharedDNF.Embedding.offset t).val := by
        change (address-base-n*k)%(2^k)=t.val%(2^k); rw [show address-base-n*k=t.val by dsimp [address]; omega]
      have port : h.portBase=k*(SharedDNF.Embedding.block t).val := by
        change k*((address-base-n*k)/2^k)=k*(t.val/2^k); rw [show address-base-n*k=t.val by dsimp [address]; omega]
      have pBound : k*(SharedDNF.Embedding.block t).val ≤ n*k := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt (SharedDNF.Embedding.block t).isLt)
      intro fit
      obtain ⟨out,go,ok⟩ := literal_run h k address wanted fit (by rw [port]; change base+_+_+_+1 ≤ M; dsimp [base]; omega)
      refine ⟨out,select_case (tag := 1) kind (by exact (by omega : 1 ≤ M)) go,ok.1,ok.2.1,ok.2.2.1,?_⟩
      intro v ord
      have src := ok.2.2.2 v ord
      simpa only [literalRow,wordAt,SharedDNF.Embedding.address,term,port] using! src
    · simp only [Fin.val_natAdd,Nat.zero_add,lookupRow,Fin.addCases_right]
      let base := n*k+1
      let address := base+(n*k+(n*2^k+u.val))
      let h := header n k p address
      let i := SharedDNF.Embedding.block u
      let j := SharedDNF.Embedding.offset u
      have delta : address-base-n*k-n*2^k=u.val := by dsimp [address]; omega
      have kind : h.bank=(2 : Fin 3).val := by
        change (if n*k-(address-base)=0 then (if n*k+n*2^k-(address-base)=0 then 2 else 1) else 0)=2
        dsimp [address]; rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      have col : h.column=j.val := by change (address-base-n*k-n*2^k)%p=u.val%p; rw [delta]
      have word : h.wordBase=(i.val+1)*2^k := by change ((address-base-n*k-n*2^k)/p+1)*2^k=_; rw [delta]; rfl
      let origin := base+n*k+2^k*i.val
      have originAt : h.termBase=origin := by change base+n*k+2^k*((address-base-n*k-n*2^k)/p)=_; rw [delta]; rfl
      let d := params h address wanted
      intro fit
      have full : (registers d 0 0 0 0).Fits M := plain_fits _ _ _ fit
      have hd : d.Fits M := fun j => full j.succ.succ.succ.succ
      have termCap : 2^k*i.val+2^k ≤ n*2^k := by rw [Nat.mul_comm (2^k),←Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
      have argCap : (i.val+1)*2^k ≤ n*2^k := Nat.mul_le_mul_right (2^k) i.isLt
      have same : d=parameters (inputWidth n k) j.val wanted ((i.val+1)*2^k) origin address (aux h 0) := by
        unfold d params; rw [col,word,originAt]; rfl
      have prep := pending_run d hd (show d.regs 2=wanted from rfl) (by omega) (show 2^k ≤ M by omega)
      obtain ⟨out,scan,ok⟩ := scan_or_run δ entry φ proof i j wanted origin address _ d same hd (by omega)
        (by dsimp [origin,base]; omega) (by rw [Nat.add_mul,Nat.one_mul] at cost; omega) spaceCap labels
      refine ⟨out,select_case (tag := 2) kind (by exact (by omega : 2 ≤ M)) (.seq prep scan),?_⟩
      have keep : (fun t => query t (i.val+1) j.val) = (fun t => φ (wordAt k t) (i.val+1) j) := by funext t; simp [query]
      change ScoreWires.Result out (Row.selected (2^k) (fun t => query t (i.val+1) j.val) _) wanted
      rw [keep]; simpa only [origin,base,i,Nat.add_assoc] using ok


/-- Polynomial bound for the numerical queries, embedding gates and the
binary-counter simulation of a linear-space embedding transducer. -/
private def resources (r : ScoreWires.WidthRule) (k L Q : Nat) : Dimensions.Formula :=
  let n : Dimensions.Formula := .var .length
  let neg := n * .lit k
  let rows : Dimensions.Formula := .lit (2^k)
  let cost := neg+1+neg+n*rows+n*Dimensions.stateWidth r+(n+1)*rows+.lit k+.lit (lookupArity k)+4
  cost + ((Shape.var Field.power) * (.lit (2^(k+2)))).pow (2*L) + .lit ((Q+2)*3) + n+1

private theorem resource_bound (r : ScoreWires.WidthRule) (n k L Q : Nat) :
    let B := (resources r k L Q).bound (n+1)
    gateCost n k (FloatAccumulator.width (r.bits n)) (lookupArity k) ≤ B ∧
      3^(L*(inputWidth n k+1)) ≤ B ∧ (Q+2)*3 ≤ B ∧ n+1 ≤ B := by
  have bound := (resources r k L Q).value_le (Dimensions.fields_bound (n := n))
  simp only [resources,Shape.value_add,Shape.value_mul,Shape.value_var,Shape.value_lit,Shape.value_pow,
    Dimensions.fields,Dimensions.stateWidth_value] at bound
  have exponent : 3^(L*(inputWidth n k+1)) ≤ (2^n.log2*2^(k+2))^(2*L) := calc
    _ ≤ (2^2)^(L*(inputWidth n k+1)) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by
      rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul,show inputWidth n k+1=n.log2+(k+2) by unfold inputWidth; omega]
      congr 1
      rw [←Nat.mul_assoc,Nat.mul_comm (2*L)]
  have cost : gateCost n k (FloatAccumulator.width (r.bits n)) (lookupArity k) + (2^n.log2*2^(k+2))^(2*L) +
      (Q+2)*3 + n + 1 ≤ (resources r k L Q).bound (n+1) := bound
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩


def counterBudget (r : ScoreWires.WidthRule) (k L Q n : Nat) :=
  let B := (resources r k L Q).bound (n+1)
  B+Dimensions.totalBound (jobs r k) B

theorem counterBudget_poly (r : ScoreWires.WidthRule) (k L Q : Nat) : Polynomial (counterBudget r k L Q) :=
  let P := (resources r k L Q).bound_poly (.plus .variable (.constant 1))
  .plus P (Dimensions.jobs_bound_poly _ P)

private theorem projected_empty {z : Data (Dimensions.dimensionRegisters a+5)} {v : Data 32}
    (projection : Dimensions.results z=v) (empty : v.input.length ≤ 0) : z.input=[] :=
  (congrArg (fun u : Data 32 => u.input) projection).trans (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero empty))

theorem embedding_run (r : ScoreWires.WidthRule) (k L : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (xs : List Unit) (φ : Word k → Nat → Word (FloatAccumulator.width (r.bits xs.length)))
    (op : SharedDNF.AttentionHead.Arithmetic (FloatAccumulator.width (r.bits xs.length)))
    (ls : List (SharedDNF.Transformer.Layer (r.bits xs.length))) (g : Fin (NetAt xs.length φ).size) (wanted : Nat)
    (ordinal : wanted ≤ lookupArity k) (computes : Computes δ entry (L*(inputWidth xs.length k+1)) xs.length φ) :
    let n := xs.length
    let u : Fin (SharedDNF.Transformer.circuit n φ op ls).size := g.castAdd (SharedDNF.Transformer.stack n op ls).size
    let address := n*k+1+g.val
    let d := Assign.store (Dimensions.seed (Dimensions.extra (jobs r k)) (Dimensions.request xs 0 address wanted))
    ∃ z : Data (Dimensions.dimensionRegisters (Dimensions.extra (jobs r k))+5), Exec (counterBudget r k L Q n) (machine r k δ entry) d [] z ∧ z.input=[] ∧
      ScoreWires.Result (Dimensions.results z) (netRow (SharedDNF.Transformer.circuit n φ op ls) u) wanted := by
  let n := xs.length
  let p := FloatAccumulator.width (r.bits n)
  let address := n*k+1+g.val
  let h := header n k p address
  let B := fun v => (resources r k L Q).bound (v+1)
  let M := B n+Dimensions.totalBound (jobs r k) (B n)
  have room : B n ≤ M := Nat.le_add_right ..
  obtain ⟨cost,spaceCap,labels,lengthCap⟩ := resource_bound r n k L Q
  change gateCost n k p (lookupArity k) ≤ B n at cost
  have gLim : g.val < (0+n*k)+(n*2^k+n*p) := g.isLt
  have addrCap : address ≤ B n := by dsimp [address]; unfold gateCost at cost; omega
  have slotCap : wanted ≤ B n := by unfold gateCost at cost; omega
  have cap : gateCost n k p wanted ≤ M := by unfold gateCost at cost ⊢; omega
  obtain ⟨d,setup,ready⟩ := setup_run r k xs address wanted
    (Dimensions.req_fits _ (Nat.zero_le _) (Nat.le_trans addrCap room) (Nat.le_trans slotCap room))
    lengthCap addrCap (M := M) (Nat.add_le_add_right lengthCap _)
  change Dimensions.lowView d=(initial h address wanted).write 12 h.bank at ready
  have fits : (Dimensions.lowView d).Fits M := by
    intro i
    exact (Assign.store_reg d (Dimensions.low _ i)) ▸ setup.finish (Assign.reg (Dimensions.low _ i))
  rw [ready] at fits
  have restored : ((initial h address wanted).write 12 h.bank).write 12 0=initial h address wanted := by
    let st := initial h address wanted
    have zero : st.regs 12=0 := rfl
    change (st.write 12 _).write 12 0=st
    simp only [Data.write,put_twice]; rw [←zero,put_self]
  have argFit : (initial h address wanted).Fits M := restored ▸ write_fits fits (i := 12) (Nat.zero_le M)
  obtain ⟨out,body,result⟩ := bank_run δ entry φ computes wanted cap (Nat.le_trans spaceCap room)
    (Nat.le_trans labels room) g argFit
  obtain ⟨z,run,projection⟩ := Dimensions.enter_reader setup ready body
  have emptied := body.input_le
  change out.input.length ≤ 0 at emptied
  have empty := projected_empty (a := Dimensions.extra (jobs r k)) projection emptied
  refine ⟨z,run,empty,?_⟩
  rw [projection]
  have same : netRow (SharedDNF.Transformer.circuit n φ op ls) (g.castAdd (SharedDNF.Transformer.stack n op ls).size) =
      netRow (NetAt n φ) g := by
    change row ((NetAt n φ).seq (SharedDNF.Transformer.stack n op ls)) (n*k+1) Fin.val _ = row (NetAt n φ) _ Fin.val _
    exact Fin.addCases_left (motive := fun _ => Row) g
  rw [same]; exact result


/-- From unary length and an absolute gate address and wire slot, one finite
machine reads every embedding gate. The row is taken in the full circuit
with an arbitrary suffix of transformer layers. -/
theorem embedding_reader (r : ScoreWires.WidthRule) (k L : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q) :
    ∃ A, ∀ (xs : List Unit) (φ : Word k → Nat → Word (FloatAccumulator.width (r.bits xs.length)))
      (op : SharedDNF.AttentionHead.Arithmetic (FloatAccumulator.width (r.bits xs.length)))
      (ls : List (SharedDNF.Transformer.Layer (r.bits xs.length))) (g : Fin (NetAt xs.length φ).size) (wanted : Nat),
      wanted ≤ lookupArity k → Computes δ entry (L*(inputWidth xs.length k+1)) xs.length φ →
      let n := xs.length
      let full := SharedDNF.Transformer.circuit n φ op ls
      let u : Fin full.size := g.castAdd (SharedDNF.Transformer.stack n op ls).size
      let address := n*k+1+g.val
      let initialState := Assign.store (Dimensions.seed (Dimensions.extra (jobs r k)) (Dimensions.request xs 0 address wanted))
      let b := machine r k δ entry
      ∃ out, Steps (physicalStep b.tableProgram) (Within (A*(n.log2+2)+2))
          (encode (initialState.atPC (b.table Fin.succ 0).entry)) [] (encode (out.atPC 0)) ∧
        physicalStep b.tableProgram (encode (out.atPC 0)) = none ∧
        ScoreWires.Result (Dimensions.results out) (netRow full u) wanted := by
  obtain ⟨A,cells⟩ := (counterBudget_poly r k L Q).log_bound
  refine ⟨A,?_⟩
  intro xs φ op ls g wanted ordinal computes
  let n := xs.length
  obtain ⟨z,run,_,result⟩ := embedding_run r k L δ entry xs φ op ls g wanted ordinal computes
  obtain ⟨path,halt⟩ := compiled_run run
  dsimp only
  refine ⟨z,?_,?_,result⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ v i => Nat.le_trans (v i) (Nat.add_le_add_right (cells n) 2))
  · rw [tableProgram_eq]; exact halt

private theorem request_from_length (a address wanted : Nat) (xs input : List Unit) :
    (Assign.store (Dimensions.seed a (Dimensions.request xs 0 address wanted))).withLength input =
      (Assign.store (Dimensions.seed a (Dimensions.request input 0 address wanted))).push xs.length := rfl

private theorem result_on_input {z : Data (Dimensions.dimensionRegisters a+5)} {gate : Row}
    (ok : ScoreWires.Result (Dimensions.results z) gate wanted) (input : List Unit) :
    ScoreWires.Result (Dimensions.results ({z with input := input} : Data _)) gate wanted :=
  ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩

/-- The same gate reader can be called by a serializer after the unary input
has been consumed. It receives n in binary and returns with that counter zero.
The caller's remaining physical input can be arbitrary. -/
theorem embedding_from_length (r : ScoreWires.WidthRule) (k L : Nat) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (n : Nat) (φ : Word k → Nat → Word (FloatAccumulator.width (r.bits n)))
    (op : SharedDNF.AttentionHead.Arithmetic (FloatAccumulator.width (r.bits n)))
    (ls : List (SharedDNF.Transformer.Layer (r.bits n))) (g : Fin (NetAt n φ).size) (wanted : Nat)
    (ordinal : wanted ≤ lookupArity k) (computes : Computes δ entry (L*(inputWidth n k+1)) n φ) (input : List Unit) :
    let address := n*k+1+g.val
    let d := Assign.store (Dimensions.seed (Dimensions.extra (jobs r k)) (Dimensions.request input 0 address wanted))
    ∃ out : Data (Dimensions.dimensionRegisters (Dimensions.extra (jobs r k))+5), Exec (counterBudget r k L Q n) (machine r k δ entry).fromLength (d.push n) [] (out.push 0) ∧
      out.input=input ∧ ScoreWires.Result (Dimensions.results out)
        (netRow (SharedDNF.Transformer.circuit n φ op ls) (g.castAdd (SharedDNF.Transformer.stack n op ls).size)) wanted := by
  obtain ⟨xs,len⟩ : ∃ xs : List Unit, xs.length=n := ⟨List.replicate n (),List.length_replicate ..⟩
  subst n
  obtain ⟨z,run,empty,fields⟩ := embedding_run r k L δ entry xs φ op ls g wanted ordinal computes
  have room : xs.length ≤ counterBudget r k L Q xs.length := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (resource_bound r xs.length k L Q).2.2.2 (Nat.le_add_right ..))
  have replay := run.fromLength room input
  rw [request_from_length,Data.withLength,empty,List.length_nil] at replay
  exact ⟨{z with input := input},replay,rfl,result_on_input fields input⟩

#print axioms input_fields
#print axioms bank_run
#print axioms embedding_reader
#print axioms embedding_from_length
end Threshold.Layout.EmbeddingReader
