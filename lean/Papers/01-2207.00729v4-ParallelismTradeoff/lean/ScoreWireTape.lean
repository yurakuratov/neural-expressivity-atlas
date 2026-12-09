import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LookupBankTape

/-! Absolute source addresses for the all-pairs score circuit.
The input state words occupy consecutive locations starting at stateBase.
Both halves of a score lookup are resolved on the binary work tapes. -/
namespace Threshold.Layout.ScoreWires
open SharedDNF (Word)
open SharedDNF.Embedding (address block offset)
open SharedDNF.AttentionScores (stateWire)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine
open LookupWires (reg_write)

/-- Raw numeric counterpart of the circuit's query/key port permutation. -/
def stateIndex (n p x : Nat) :=
  let pair := x/(p+p)
  let lane := x%(p+p)
  p*(if lane<p then pair/n else pair%n) + lane%p

theorem stateIndex_correct (a : Fin ((n*n)*(p+p))) :
    stateIndex n p a.val = (stateWire a).val := by
  let pair := block a
  let lane := offset a
  change p*(if lane.val<p then pair.val/n else pair.val%n)+lane.val%p =
    (Fin.addCases (motive := fun _ => Fin (n*p)) (address (block pair)) (address (offset pair)) lane).val
  refine Fin.addCases (motive := fun lane : Fin (p+p) =>
    p*(if lane.val<p then pair.val/n else pair.val%n)+lane.val%p =
      (Fin.addCases (motive := fun _ => Fin (n*p)) (address (block pair)) (address (offset pair)) lane).val) (fun j => ?_) (fun j => ?_) lane
  · simp [j.isLt,Nat.mod_eq_of_lt j.isLt,address,block]
  · have outside : ¬p+j.val<p := by omega
    simp [Fin.val_natAdd,outside,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt,address,offset,-Fin.natAdd_eq_addNat]

private def wrapped (s : Data 24) (n p base : Nat) : Data 27 := ((s.push base).push p).push n

-- Three protected registers precede the bank reader's result registers.
private abbrev raw : Fin 27 := 7
private abbrev external : Fin 27 := 4
private abbrev width : Fin 27 := 10
private abbrev pair : Fin 27 := 11
private abbrev lane : Fin 27 := 12
private abbrev scratch : Fin 27 := 13
private abbrev regOp (op : Op) (dst x y : Fin 27) : Assign.Code 27 :=
  .assign (.arith op) dst (.reg x) (.reg y)

private def inRange : Assign.Code 27 := [
  regOp .quotient pair raw width, regOp .remainder lane raw width,
  regOp .minus scratch 1 lane,
  .ifZero scratch (regOp .remainder pair pair 0) (regOp .quotient pair pair 0),
  regOp .remainder lane lane 1, regOp .times raw 1 pair,
  regOp .plus raw raw lane, regOp .plus raw 2 raw
  ].foldr .seq .skip

private def testRange : Assign.Code 27 := [
  regOp .plus width 1 1, regOp .times scratch 0 0,
  regOp .times scratch scratch width, regOp .minus scratch scratch raw
  ].foldr .seq .skip

/-- Internal addresses pass through. The range check implements the same
zero default as the indexed writer for a missing external port. -/
private def translate : Assign.Code 27 := .ifZero external .skip
  (testRange.seq (.ifZero scratch (Assign.set raw (.const 0)) inRange))

private def lifted (b : Block 24) : Block 32 := b.lift.lift.lift.rename Assign.reg

private def sizes : Assign.Code 27 := (regOp .times 12 0 0).seq (regOp .plus 9 1 1)

/-- The bank reader and its port translation form a single finite program. -/
def reader (δ : LocalLookup.Program Q) (entry : Fin Q) : Block 32 :=
  sizes.block.seq ((lifted (LookupWires.bankReader δ entry)).seq translate.block)

private def pointed (n p base x : Nat) :=
  if x < (n*n)*(p+p) then base+stateIndex n p x else 0

private theorem pointed_spec (s : Data 24) (n p base : Nat) :
    (if s.regs LookupWires.externalReg=0 then s.regs LookupWires.sourceReg
      else pointed n p base (s.regs LookupWires.sourceReg)) =
    LookupWires.resolve s (fun a : Fin ((n*n)*(p+p)) => base+(stateWire a).val) := by
  unfold LookupWires.resolve pointed
  split
  · rfl
  split
  · rename_i h
    exact congrArg (base+·) (stateIndex_correct ⟨_,h⟩)
  · rfl

private theorem inRange_spec (d : Data 27) (xs : d.regs raw < (d.regs 0*d.regs 0)*(d.regs 1+d.regs 1))
    (w : d.regs width = d.regs 1+d.regs 1) (fit : d.Fits M) (cap : d.regs 2+d.regs 0*d.regs 1 ≤ M) :
    inRange.Safe d M ∧ (inRange.eval d).regs raw = d.regs 2 + stateIndex (d.regs 0) (d.regs 1) (d.regs raw) ∧
    ∀ i : Fin 27, i≠raw → i≠lane → i≠pair → i≠scratch → (inRange.eval d).regs i=d.regs i := by
  let n := d.regs 0
  let p := d.regs 1
  let x := d.regs raw
  let a : Fin ((n*n)*(p+p)) := ⟨x,xs⟩
  let u := block a
  let t := offset a
  have rout := (stateWire a).isLt
  rw [← stateIndex_correct] at rout
  change stateIndex n p x < n*p at rout
  have q := (block u).isLt
  have k := (offset u).isLt
  change x/(p+p)/n < n at q
  change x/(p+p)%n < n at k
  have fx : x ≤ M := fit raw
  have fw : p+p ≤ M := w ▸ fit width
  have fp : p ≤ M := fit 1
  have fn' : n ≤ M := fit 0
  have fb : d.regs 2 ≤ M := fit 2
  have small := Nat.div_le_self x (p+p)
  have off := t.isLt
  change x%(p+p)<p+p at off
  have nz : p>0 := by omega
  have rem := Nat.mod_lt (x%(p+p)) nz
  change d.regs 2+n*p ≤ M at cap
  have unwrapped : d.regs raw=x ∧ d.regs 0=n ∧ d.regs 1=p := ⟨rfl,rfl,rfl⟩
  obtain ⟨vx,vn,vp⟩ := unwrapped
  by_cases side : x%(p+p)<p
  · have g : p-x%(p+p) ≠ 0 := by omega
    simp only [stateIndex,ite_eq_left side] at rout
    simp +decide [inRange,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,
      Assign.Operation.value,Op.apply,regOp,reg_write,w,vx,vp,vn,g,side,stateIndex
]
    constructor
    · omega
    · intro i hr hl hp hs; simp [hr,hl,hp,hs]
  · have g : p-x%(p+p)=0 := by omega
    simp only [stateIndex,ite_eq_right side] at rout
    simp +decide [inRange,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,
      Assign.Operation.value,Op.apply,regOp,reg_write,w,vx,vp,vn,g,side,stateIndex]
    constructor
    · omega
    · intro i hr hl hp hs; simp [hr,hl,hp,hs]

private theorem translate_run (s : Data 24) (n p base : Nat) (fit : s.Fits M)
    (hn : n ≤ M) (hp : p+p ≤ M) (pairs : n*n ≤ M) (ports : (n*n)*(p+p) ≤ M)
    (addresses : base+n*p ≤ M) :
    ∃ out : Data 27, Exec M translate.block (Assign.store (wrapped s n p base)) [] (Assign.store out) ∧
      out.regs raw = LookupWires.resolve s (fun a : Fin ((n*n)*(p+p)) => base+(stateWire a).val) ∧
      ∀ i : Fin 27, i≠raw → i≠lane → i≠pair → i≠width → i≠scratch → out.regs i=(wrapped s n p base).regs i := by
  let d := wrapped s n p base
  have hd : d.Fits M := push_fits hn (push_fits (by omega) (push_fits (by omega) fit))
  have flag : d.regs external=s.regs LookupWires.externalReg := rfl
  have src : d.regs raw=s.regs LookupWires.sourceReg := rfl
  rw [← pointed_spec]
  by_cases internal : d.regs external=0
  · have go := (translate.run d hd (by simp [translate,Assign.Code.Safe,internal])).1
    simp only [translate,Assign.Code.eval,ite_eq_left internal] at go
    rw [← flag,ite_eq_left internal,← src]
    exact ⟨d,go,rfl,fun _ _ _ _ _ _ => rfl⟩
  · have pval : d.regs 1=p := rfl
    have nval : d.regs 0=n := rfl
    have bval : d.regs 2=base := rfl
    have hsrc := hd raw
    have testRange_safe : testRange.Safe d M := by
      simp +decide [testRange,List.foldr,regOp,Assign.Code.Safe,Assign.Code.eval,Assign.Operation.value,
        Op.apply,Assign.Operand.val,reg_write,pval,nval]
      omega
    have test := testRange.run d hd testRange_safe
    let e := testRange.eval d
    have regs : (e.regs 0=n ∧ e.regs 1=p ∧ e.regs 2=base ∧ e.regs width=p+p ∧ e.regs raw=d.regs raw ∧
      e.regs scratch=(n*n)*(p+p)-d.regs raw) ∧
      ∀ i : Fin 27, i≠width → i≠scratch → e.regs i=d.regs i := by
      simp +decide [e,testRange,List.foldr,regOp,Assign.Code.eval,Assign.Operation.value,Op.apply,
        Assign.Operand.val,reg_write,pval,nval,bval]
      intro i w t; simp [w,t]
    obtain ⟨⟨en,ep,eb,ew,er,es⟩,untouched⟩ := regs
    rw [← flag,ite_eq_right internal,← src]
    by_cases valid : d.regs raw < (n*n)*(p+p)
    · have pos : e.regs scratch≠0 := by rw [es]; omega
      obtain ⟨ok,value,preserve⟩ := inRange_spec e (by rwa [er,en,ep]) (by rw [ew,ep]) test.2 (by rwa [eb,en,ep])
      have safe : translate.Safe d M := by
        simp only [translate,Assign.Code.Safe,ite_eq_right internal]
        exact ⟨testRange_safe,by change (if e.regs scratch=0 then _ else _) ; rw [ite_eq_right pos]; exact ok⟩
      have go := (translate.run d hd safe).1
      have dest : translate.eval d = inRange.eval e := by simp only [translate,Assign.Code.eval,ite_eq_right internal]; exact ite_eq_right pos
      rw [dest] at go
      refine ⟨_,go,?_,fun i hr hl hpair hw hs => (preserve i hr hl hpair hs).trans (untouched i hw hs)⟩
      simpa only [pointed,ite_eq_left valid,eb,en,ep,er] using value
    · have zero : e.regs scratch=0 := by rw [es]; omega
      have safe : translate.Safe d M := by
        simp only [translate,Assign.Code.Safe,ite_eq_right internal]
        exact ⟨testRange_safe,by change (if e.regs scratch=0 then _ else _); rw [ite_eq_left zero]; exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩⟩
      have go := (translate.run d hd safe).1
      have dest : translate.eval d=e.write raw 0 := by
        simp only [translate,Assign.Code.eval,ite_eq_right internal]
        exact ite_eq_left zero
      rw [dest] at go
      refine ⟨_,go,by simp [reg_write,pointed,valid],?_⟩
      intro i hr _ _ hw hs; simpa [reg_write,hr] using untouched i hw hs

/-- The caller supplies only the two base addresses, sequence length, bit
widths, bank-relative gate number, and desired incoming wire ordinal. -/
def inputRegs (xs : List Unit) (n p q stateBase gateBase g wanted : Nat) : Data 27 :=
  wrapped (LookupWires.queryInput ⟨0,0,q,gateBase,g,wanted⟩ xs) n p stateBase

abbrev inputData (xs : List Unit) (n p q stateBase gateBase g wanted : Nat) :=
  Assign.store (inputRegs xs n p q stateBase gateBase g wanted)

private theorem size_setup (xs : List Unit) (n p q stateBase gateBase g wanted : Nat)
    (hn : n ≤ M) (pairs : n*n ≤ M) (both : p+p ≤ M) (sb : stateBase ≤ M) (gb : gateBase ≤ M)
    (outCap : q ≤ M) (gateCap : g ≤ M) (wantCap : wanted ≤ M) :
    Exec M sizes.block (inputData xs n p q stateBase gateBase g wanted) []
      (Assign.store (wrapped (LookupWires.queryInput ⟨n*n,p+p,q,gateBase,g,wanted⟩ xs) n p stateBase)) := by
  let d := wrapped (LookupWires.queryInput ⟨0,0,q,gateBase,g,wanted⟩ xs) n p stateBase
  have small : (LookupWires.named ⟨0,0,q,gateBase,g,wanted⟩ xs).Fits M := by
    intro i; simp only [LookupWires.named]; split <;> omega
  have fit : d.Fits M := push_fits hn (push_fits (by omega) (push_fits sb (Assign.store_fits small)))
  have run := (sizes.run d fit (by exact ⟨⟨hn,hn,pairs⟩,show p ≤ M by omega,show p ≤ M by omega,both⟩)).1
  have ready : sizes.eval d = wrapped (LookupWires.queryInput ⟨n*n,p+p,q,gateBase,g,wanted⟩ xs) n p stateBase := by
    refine Data.eq_regs rfl ?_
    iterate 27
      refine Fin.cases (by rfl) ?_
    exact fun z => z.elim0
  rw [ready] at run
  exact run

abbrev ScoreNet (n : Nat) (score : Word p → Word p → Word q) := Net.ofDNF (SharedDNF.AttentionScores.circuit n score)

/-- Each result field is available as a natural number on its own tape. -/
def Result (out : Data 32) (gate : Row) (wanted : Nat) : Prop :=
  out.regs (Assign.reg 8) = (match gate.direction with | .atLeast => 0 | .atMost => 1) ∧
  out.regs (Assign.reg 9) = gate.cutoff ∧ out.regs (Assign.reg 6) = gate.arity ∧
  ∀ slot : Fin gate.arity, slot.val=wanted → out.regs (Assign.reg raw) = gate.source slot

/-- All gates of the actual score circuit, with contiguous state input wires.
The last register in the contract is already an absolute source address. -/
theorem score_reader_named (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (stateBase gateBase : Nat) (g : Fin (ScoreNet n score).size) (wanted : Nat) (xs : List Unit)
    (bankCap : (LookupWires.Arguments.mk (n*n) (p+p) q gateBase g.val wanted).bound ≤ M)
    (states : stateBase+n*p ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∃ out, Exec M (reader δ entry) (inputData xs n p q stateBase gateBase g.val wanted) [] (Assign.store out) ∧
      out.regs 0=n ∧ out.regs 1=p ∧
      Result (Assign.store out) (row (ScoreNet n score) gateBase (fun i => stateBase+i.val) g) wanted := by
  let C := SharedDNF.Embedding.circuit (n*n) (fun w _ => SharedDNF.AttentionScores.lookup score w)
  let wire := fun i : Fin (n*p) => stateBase+i.val
  let a := LookupWires.Arguments.mk (n*n) (p+p) q gateBase g.val wanted
  have prep := LookupWires.bank_exec (r := n*n) δ entry _ computes gateBase (wire ∘ stateWire) g wanted xs bankCap spaceCap labels
  obtain ⟨s,bank,dir,cut,count,src⟩ := prep
  change LookupWires.Arguments.bound a ≤ M at bankCap
  simp only [LookupWires.Arguments.bound,a] at bankCap
  have gateCap := g.isLt
  change g.val < (0+(n*n)*(p+p))+((n*n)*2^(p+p)+(n*n)*q) at gateCap
  have hn : n ≤ n*n := by cases n <;> first | decide | exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have unwrapped := ((bank.push (show stateBase ≤ M by omega)).push (show p ≤ M by omega)).push (show n ≤ M by omega)
  have liftedRun := Assign.store_run unwrapped
  obtain ⟨out,move,value,preserve⟩ := translate_run s n p stateBase bank.finish (by omega) (by omega)
    (by omega) (by omega) states
  have setup := size_setup xs n p q stateBase gateBase g.val wanted (M := M) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,Exec.seq setup (.seq liftedRun move),
    preserve 0 (by decide) (by decide) (by decide) (by decide) (by decide),
    preserve 1 (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  change Result (Assign.store out) (row (Net.ofDNF (C.rewireInputs stateWire)) gateBase wire g) wanted
  rw [← rewire_row]
  refine ⟨(Assign.store_reg ..).trans ((preserve 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dir),
    (Assign.store_reg ..).trans ((preserve 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cut),
    (Assign.store_reg ..).trans ((preserve 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans count),?_⟩
  intro slot ord
  exact (Assign.store_reg ..).trans (value.trans (src slot ord))

/-- All gates of the actual score circuit, with contiguous state input wires.
The last register in the contract is already an absolute source address. -/
theorem score_reader_exec (δ : LocalLookup.Program Q) (entry : Fin Q) (score : Word p → Word p → Word q)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (stateBase gateBase : Nat) (g : Fin (ScoreNet n score).size) (wanted : Nat) (xs : List Unit)
    (bankCap : (LookupWires.Arguments.mk (n*n) (p+p) q gateBase g.val wanted).bound ≤ M)
    (states : stateBase+n*p ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ∃ out, Exec M (reader δ entry) (inputData xs n p q stateBase gateBase g.val wanted) [] out ∧
      Result out (row (ScoreNet n score) gateBase (fun i => stateBase+i.val) g) wanted := by
  obtain ⟨out,run,_,_,fields⟩ := score_reader_named δ entry score computes stateBase gateBase g wanted xs
    bankCap states spaceCap labels
  exact ⟨Assign.store out,run,fields⟩

#print axioms score_reader_exec
end Threshold.Layout.ScoreWires
