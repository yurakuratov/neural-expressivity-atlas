import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ScoreWireTape
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryWidth

/-! Unary setup for gate queries of the all-pairs attention score circuit.
The two widths may have different fixed coefficients and offsets. -/
namespace Threshold.Layout.ScoreWires
open SharedDNF (Word)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine
open LookupWires (reg_write)

structure WidthRule where
  coefficient : Nat
  offset : Nat

def WidthRule.bits (rule : WidthRule) (n : Nat) := rule.coefficient*n.log2+rule.offset

private def firstSeven (i : Fin 7) : Fin 27 := i.castAdd 20

private def boot (xs : List Unit) (g slot : Nat) : Data 27 :=
  (((LookupWires.queryInput ⟨0,0,0,0,g,slot⟩ xs).push 0).push 0).push 0

private def join (s : Data 27) (d : Data 7) : Data 27 :=
  ⟨d.input,Fin.addCases (m := 7) (n := 20) (motive := fun _ => Nat) d.regs (fun j => s.regs (Fin.natAdd 7 j))⟩

private theorem length_run (xs : List Unit) (g slot : Nat) (hg : g ≤ M) (hs : slot ≤ M) (h : Width.bound xs.length 1 ≤ M) :
    ∃ wait, Exec M ((Width.init 1).rename firstSeven) (boot xs g slot) []
      (join (boot xs g slot) (Width.frame (counters [] xs.length 0 1) xs.length.log2 (2^xs.length.log2) wait 0)) := by
  let s := boot xs g slot
  have initFit : (LookupWires.named ⟨0,0,0,0,g,slot⟩ xs).Fits M := by
    intro a; simp only [LookupWires.named]; split <;> omega
  have fit : s.Fits M := push_fits (Nat.zero_le _) (push_fits (Nat.zero_le _) (push_fits (Nat.zero_le _) (Assign.store_fits initFit)))
  have inj (i j : Fin 7) (e : firstSeven i=firstSeven j) : i=j := Fin.ext (congrArg (fun x : Fin 27 => x.val) e)
  have overlay (v : Data 7) : s.overlay firstSeven v = join s v := by
    apply overlay_eq inj _ _ _ rfl
    · intro i; simp [join,firstSeven]
    · intro idx; refine Fin.addCases (m := 7) (n := 20) (fun i off => False.elim (off i rfl)) (fun j _ => ?_) idx
      simp [join,-Fin.natAdd_eq_addNat]
  have blank : join s ⟨xs,fun _ => 0⟩ = s := by
    refine Data.eq_regs rfl ?_
    intro idx; refine Fin.addCases (m := 7) (n := 20) (fun i => ?_) (fun j => by simp [join,-Fin.natAdd_eq_addNat]) idx
    iterate 7
      first | revert i; refine Fin.cases (by rfl) ?_; intro i
    exact i.elim0
  obtain ⟨wait,go⟩ := Width.length_log_run xs
  exact ⟨wait,by simpa only [overlay,blank] using (go.mono h).rename firstSeven inj s fit⟩

private def setWidth (dst : Fin 27) (rule : WidthRule) : Assign.Code 27 :=
  (Assign.Code.assign (.arith .times) dst (.const rule.coefficient) (.reg 0)).seq
    (.assign (.arith .plus) dst (.reg dst) (.const rule.offset))

private def dimensions (state score : WidthRule) : Assign.Code 27 := [
  setWidth 1 state, setWidth 10 score, Assign.set 0 (.reg 4),
  .assign (.arith .times) 11 (.reg 0) (.reg 1), .assign (.arith .plus) 11 (.reg 11) (.const 1),
  Assign.set 2 (.const 0), Assign.set 3 (.const 0), Assign.set 4 (.const 0),
  Assign.set 5 (.const 0), Assign.set 6 (.const 0)
  ].foldr .seq .skip

/-- The generator reserves location n*p for the constant used by prefix
serialization, so the first physical score gate begins at n*p+1. -/
def setup (state score : WidthRule) : Block 32 :=
  (((Width.init 1).rename firstSeven).rename Assign.reg).seq (dimensions state score).block

def query (δ : LocalLookup.Program Q) (entry : Fin Q) (state score : WidthRule) : Block 32 :=
  (setup state score).seq (reader δ entry)

/-- Only the requested gate number and wire ordinal occupy the work tapes
at entry. All circuit dimensions are computed from the unary input. -/
def start (xs : List Unit) (g slot : Nat) := Assign.store (boot xs g slot)

theorem setup_run (state score : WidthRule) (xs : List Unit) (g slot : Nat)
    (hg : g ≤ M) (hs : slot ≤ M) (h : Width.bound xs.length 1 ≤ M)
    (cs : state.coefficient ≤ M) (cq : score.coefficient ≤ M) (os : state.offset ≤ M) (oq : score.offset ≤ M)
    (pFit : state.bits xs.length ≤ M) (qFit : score.bits xs.length ≤ M)
    (addr : xs.length*state.bits xs.length+1 ≤ M) :
    Exec M (setup state score) (start xs g slot) []
      (inputData [] xs.length (state.bits xs.length) (score.bits xs.length) 0 (xs.length*state.bits xs.length+1) g slot) := by
  let n := xs.length
  obtain ⟨wait,scan⟩ := length_run xs g slot hg hs h
  let d := join (boot xs g slot) (Width.frame (counters [] n 0 1) n.log2 (2^n.log2) wait 0)
  have len : d.regs 4=n := rfl
  have logn : d.regs 0=n.log2 := rfl
  have fit : d.Fits M := scan.finish
  have safe : (dimensions state score).Safe d M := by
    simp +decide [dimensions,List.foldr,setWidth,Assign.set,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,
      Assign.Operation.value,Op.apply,reg_write,logn,len]
    have hn := fit 4; rw [len] at hn
    have hl := fit 0; rw [logn] at hl
    change state.coefficient*n.log2+state.offset ≤ M at pFit
    change score.coefficient*n.log2+score.offset ≤ M at qFit
    change n*(state.coefficient*n.log2+state.offset)+1 ≤ M at addr
    omega
  have run := ((dimensions state score).run d fit safe).1
  have frame : Assign.store ((dimensions state score).eval d) =
      inputData [] n (state.bits n) (score.bits n) 0 (n*state.bits n+1) g slot := by
    congr 1
    refine Data.eq_regs rfl ?_
    iterate 27
      refine Fin.cases ?_ ?_
      · simp +decide [dimensions,List.foldr,setWidth,Assign.set,Assign.Code.eval,Assign.Operand.val,
          Assign.Operation.value,Op.apply,reg_write,logn,len,WidthRule.bits] <;> rfl
    exact fun i => i.elim0
  rw [frame] at run
  exact .seq (Assign.store_run scan) run

/-- Number of cells allowed per work tape. For fixed width rules, space
factor L and finite control Q, the only varying factor is log₂(n)+2. -/
def cells (state score : WidthRule) (L Q n : Nat) :=
  let c := 2*(state.coefficient+state.offset)+score.coefficient+score.offset+1
  let b := (2+(L+1)*(c+1)+(Q+2)*3)*(n.log2+2)
  2*(2*b+1)+6

/-- A common bound for setup and querying any row in a score bank. -/
structure Budget (state output : WidthRule) (L Q n g wanted M : Nat) : Prop where
  tape : M.log2+2 = cells state output L Q n
  bank : let p := state.bits n
    (LookupWires.Arguments.mk (n*n) (p+p) (output.bits n) (n*p+1) g wanted).bound ≤ M
  stacks : 3^(L*((state.bits n+state.bits n)+1)) ≤ M
  labels : (Q+2)*3 ≤ M
  width : Width.bound n 1 ≤ M
  stateCoefficient : state.coefficient ≤ M
  outputCoefficient : output.coefficient ≤ M
  stateOffset : state.offset ≤ M
  outputOffset : output.offset ≤ M
  stateWidth : state.bits n ≤ M
  outputWidth : output.bits n ≤ M
  gateBase : n*state.bits n+1 ≤ M
  ordinal : wanted ≤ M

theorem numerical_budget (state output : WidthRule) (L Q n g wanted : Nat)
    (slot : wanted ≤ lookupArity (state.bits n+state.bits n)) :
    ∃ M, Budget state output L Q n g wanted M := by
  let p := state.bits n
  let q := output.bits n
  let c := 2*(state.coefficient+state.offset)+output.coefficient+output.offset+1
  let b := (2+(L+1)*(c+1)+(Q+2)*3)*(n.log2+2)
  let B := 2^b
  let B' := 2^(2*b+1)
  let M := 2^(2*(2*b+1)+4)
  obtain ⟨poly,bits,space,labels⟩ := LookupWires.log_budget n 2 L Q c (c*(n.log2+1)) (Nat.le_refl _)
  change (n+2)^2 ≤ B at poly
  change c*(n.log2+1) ≤ b at bits
  change L*(c*(n.log2+1)+1) ≤ b at space
  change (Q+2)*3 ≤ B at labels
  have rules : p+p ≤ c*(n.log2+1) ∧ q ≤ c*(n.log2+1) ∧
      state.coefficient ≤ c*(n.log2+1) ∧ output.coefficient ≤ c*(n.log2+1) ∧
      state.offset ≤ c*(n.log2+1) ∧ output.offset ≤ c*(n.log2+1) := by
    simp only [p,q,c,WidthRule.bits,Nat.mul_add,Nat.add_mul,Nat.two_mul,Nat.one_mul,Nat.mul_one]
    omega
  obtain ⟨kp,kq,hs,ho,bs,bo⟩ := rules
  have lo : b ≤ B := Nat.le_of_lt Nat.lt_two_pow_self
  have mid : B ≤ B' := Nat.pow_le_pow_right (by decide) (by omega)
  have top : B' ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have nc : n+2 ≤ B := Nat.le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)) poly
  have copies : n*n ≤ B := Nat.le_trans (by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)) poly
  have span : n*p+1 ≤ B' := by
    have mul := Nat.mul_le_mul (by omega : n ≤ B) (by omega : p ≤ B)
    have pos : 0 < B*B := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    change n*p+1 ≤ 2^(2*b+1)
    rw [Nat.pow_succ,Nat.two_mul,Nat.pow_add]; change n*p+1 ≤ B*B*2
    omega
  have powRows : 2^(p+p) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have valid : wanted ≤ B' := Nat.le_trans slot (show max 1 (max (p+p) (2^(p+p))) ≤ B' by omega)
  have bound := LookupWires.bound_bits (LookupWires.Arguments.mk (n*n) (p+p) q (n*p+1) g wanted)
    (b := 2*b+1) (show p+p ≤ 2*b+1 by omega) (Nat.le_trans copies mid)
    (show q ≤ B' by omega) span valid
  change _ ≤ M at bound
  have stacks : 3^(L*((p+p)+1)) ≤ M := calc
    _ ≤ (2^2)^(L*((p+p)+1)) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(L*((p+p)+1))) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have h : L*((p+p)+1) ≤ b := Nat.le_trans (Nat.mul_le_mul_left L (Nat.add_le_add_right kp 1)) space
      change 2*(L*((p+p)+1)) ≤ 2*(2*b+1)+4
      omega)
  refine ⟨M,?_,bound,stacks,Nat.le_trans labels (Nat.le_trans mid top),?_,by omega,by omega,by omega,by omega,
    (show p ≤ M by omega),(show q ≤ M by omega),Nat.le_trans span top,Nat.le_trans valid top⟩
  · simp only [cells,M,Nat.log2_two_pow,Nat.add_assoc,b,c]
  · simp [Width.bound]; omega

/-- Attach unary initialization to a gate reader. The same tape bound covers
the score circuit's raw rows and the normalized rows of the prefix grammar. -/
theorem initialized_query (state output : WidthRule) (L Q : Nat) (xs : List Unit) (g wanted : Nat)
    (slot : wanted ≤ lookupArity (state.bits xs.length+state.bits xs.length))
    (read : Block 32) (spec : Data 32 → Prop)
    (go : ∀ M, let n := xs.length; let p := state.bits n; let q := output.bits n
      (LookupWires.Arguments.mk (n*n) (p+p) q (n*p+1) g wanted).bound ≤ M →
      3^(L*((p+p)+1)) ≤ M → (Q+2)*3 ≤ M →
      ∃ out, Exec M read (inputData [] n p q 0 (n*p+1) g wanted) [] out ∧ spec out) :
    let machine := (setup state output).seq read
    let pc := (machine.asm Fin.succ (0 : Fin (machine.size+1))).entry
    ∃ out, Steps (physicalStep machine.program) (Within (cells state output L Q xs.length))
        (encode ((start xs g wanted).atPC pc)) [] (encode (out.atPC 0)) ∧
      physicalStep machine.program (encode (out.atPC 0)) = none ∧ spec out := by
  obtain ⟨M,h⟩ := numerical_budget state output L Q xs.length g wanted slot
  obtain ⟨out,run,res⟩ := go M h.bank h.stacks h.labels
  have init := setup_run state output xs g wanted (run.start (Assign.reg 13)) h.ordinal h.width
    h.stateCoefficient h.outputCoefficient h.stateOffset h.outputOffset h.stateWidth h.outputWidth h.gateBase
  obtain ⟨path,halt⟩ := compiled_run (Exec.seq init run)
  exact ⟨out,h.tape ▸ path,halt,res⟩

theorem score_arity (score : Word p → Word p → Word q) (g : Fin (ScoreNet n score).size) :
    (netRow (ScoreNet n score) g).arity ≤ lookupArity (p+p) := by
  let idx := (embeddingIndex (n*n) (fun w _ => SharedDNF.AttentionScores.lookup score w)).rewireDNF
    (SharedDNF.AttentionScores.stateWire (n := n) (p := p))
  have h := idx.bounded (n*p+1) Fin.val g
  rw [idx.correct] at h
  exact h

/-- On unary length and a gate/slot request, one fixed program computes the
gate fields and its absolute incoming address. Slot zero is always permitted
for a metadata query, including when the gate has no arguments. -/
theorem unary_score_reader (state output : WidthRule) (δ : LocalLookup.Program Q) (entry : Fin Q)
    (xs : List Unit) (score : Word (state.bits xs.length) → Word (state.bits xs.length) → Word (output.bits xs.length))
    (computes : ∀ w, Answers δ (L*((state.bits xs.length+state.bits xs.length)+1)) entry w
      (List.ofFn (SharedDNF.AttentionScores.lookup score w)))
    (g : Fin (ScoreNet xs.length score).size) (wanted : Nat)
    (slot : wanted ≤ (row (ScoreNet xs.length score) (xs.length*state.bits xs.length+1) Fin.val g).arity) :
    let b := query δ entry state output
    let pc := (b.asm Fin.succ (0 : Fin (b.size+1))).entry
    ∃ out, Steps (physicalStep b.program) (Within (cells state output L Q xs.length))
        (encode ((start xs g.val wanted).atPC pc)) [] (encode (out.atPC 0)) ∧
      physicalStep b.program (encode (out.atPC 0)) = none ∧
      Result out (row (ScoreNet xs.length score) (xs.length*state.bits xs.length+1) Fin.val g) wanted := by
  apply initialized_query state output L Q xs g.val wanted (Nat.le_trans slot (score_arity score g)) (reader δ entry)
  intro M; dsimp only
  intro bound space labels
  obtain ⟨out,run,res⟩ := score_reader_exec δ entry score computes 0 (xs.length*state.bits xs.length+1)
    g wanted [] bound (by unfold LookupWires.Arguments.bound at bound; dsimp only at bound; omega) space labels
  exact ⟨out,run,by simpa using res⟩

#print axioms setup_run
#print axioms unary_score_reader
end Threshold.Layout.ScoreWires
