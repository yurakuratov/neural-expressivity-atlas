import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LocalLookupProgram
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformLookup

/-! Binary-work-tape implementation of the incoming-wire count and source
selection for an OR gate in a parallel bank of local Boolean functions. -/
namespace Threshold.Layout.LookupWires
open SharedDNF (Word wordAt)
open SharedDNF.Embedding (address)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller.CounterMachine
open CounterSelection

private def params (input : List Unit) (k column origin : Nat) : Data 13 :=
  let blank : Data 10 := ⟨input,fun _ => 0⟩
  ((blank.push origin).push column).push k

private def addOrigin : Assign.Code 17 := .assign (.arith .plus) 2 (.reg 6) (.reg 2)

/-- Fixed code for all widths, all parallel copies and all output bits. -/
def routine (δ : LocalLookup.Program Q) (entry : Fin Q) : Block 24 :=
  (program (LocalLookup.predicate δ entry (0 : Fin 17) 4 5 7 (by decide))).seq addOrigin.block.lift.lift

/-- The caller supplies the input width, bit index, first conjunction address,
requested wire ordinal (encoded one-based in the pending register), and row count. -/
def initial (input : List Unit) (k column origin wanted : Nat) : Data 24 :=
  ((Assign.store (registers (params input k column origin) 0 0 0 (wanted+1))).push 0).push (2^k)

def countReg : Fin 24 := (Assign.reg (1 : Fin 17)).succ.succ
def sourceReg : Fin 24 := (Assign.reg (2 : Fin 17)).succ.succ

def gate (f : Word k → Word p) (i : Fin r) (j : Fin p) :
    Fin (Net.ofDNF (SharedDNF.Embedding.circuit r (fun w _ => f w))).size :=
  Fin.natAdd (0+r*k) (Fin.natAdd (r*2^k) (address i j))

theorem gate_row (f : Word k → Word p) (i : Fin r) (j : Fin p) (base : Nat)
    (wire : Fin (r*k) → Nat) :
    row (Net.ofDNF (SharedDNF.Embedding.circuit r (fun w _ => f w))) base wire (gate f i j) =
      Row.selected (2^k) (fun t => f (wordAt k t) j) (fun t => base+r*k+2^k*i.val+t) := by
  let query := fun t (_ : Nat) (col : Nat) => (List.ofFn (f (wordAt k t)))[col]?.getD false
  have valid (t : Fin (2^k)) (a : Fin r) (b : Fin p) :
      query t.val (a.val+1) b.val = f (wordAt k t.val) b := by simp [query]
  rw [← lookupRow_correct (fun w _ => f w) base wire query valid]
  simp [gate,lookupRow,query,Nat.add_assoc,-Fin.natAdd_eq_addNat]

/-- Observable specification from a prepared register frame. The two output
registers hold the gate's fan-in and the address of the requested argument. -/
def ReadsGate (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (base : Nat) (wire : Fin (r*k) → Nat) (i : Fin r) (j : Fin p) (wanted : Nat)
    (input : List Unit) (cells : Nat) : Prop :=
    let g := row (Net.ofDNF (SharedDNF.Embedding.circuit r (fun w _ => f w))) base wire (gate f i j)
    let b := routine δ entry
    let d := initial input k j.val (base+r*k+2^k*i.val) wanted
    let start := (b.asm Fin.succ (0 : Fin (b.size+1))).entry
    ∃ out : Data 24, Steps (physicalStep b.program) (Within (cells))
        (encode (d.atPC start)) [] (encode (out.atPC 0)) ∧
      physicalStep b.program (encode (out.atPC 0)) = none ∧ out.regs countReg = g.arity ∧
      ∀ slot : Fin g.arity, slot.val = wanted → out.regs sourceReg = g.source slot

/-- A halting run on binary tapes returns the arity of the actual circuit
gate and, for any valid requested argument, its absolute source address. -/
theorem lookup_exec (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (f w)))
    (base : Nat) (wire : Fin (r*k) → Nat) (i : Fin r) (j : Fin p) (wanted : Nat) (input : List Unit)
    (addrCap : base+r*k+2^k*i.val+2^k ≤ M) (widthCap : k ≤ M) (colCap : j.val ≤ M)
    (wantCap : wanted+1 ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let g := row (Net.ofDNF (SharedDNF.Embedding.circuit r (fun w _ => f w))) base wire (gate f i j)
    ∃ out, Exec M (routine δ entry) (initial input k j.val (base+r*k+2^k*i.val) wanted) [] out ∧
      out.regs countReg = g.arity ∧ ∀ slot : Fin g.arity, slot.val = wanted → out.regs sourceReg = g.source slot := by
  dsimp only
  rw [gate_row]
  let origin := base+r*k+2^k*i.val
  let d := params input k j.val origin
  let keep := fun t => f (wordAt k t) j
  have rowCap : 2^k ≤ M := by omega
  have hd : d.Fits M := push_fits widthCap (push_fits colCap (push_fits (show origin ≤ M from Nat.le_trans (Nat.le_add_right origin _) addrCap)
    (fun _ => Nat.zero_le _)))
  have fits (t : Nat) (ht : t ≤ 2^k) : (state d keep wanted t).Fits M := by
    have h := scan_registers keep wanted t
    exact fit hd (by omega) (by omega) (by omega) (Nat.le_trans (Nat.sub_le ..) wantCap)
  have test : Tests (LocalLookup.predicate δ entry (0 : Fin 17) 4 5 7 (by decide)) d keep wanted (2^k) M := by
    intro t ht
    let st := state d keep wanted t
    have free (a : Fin 10) : st.regs (place 7 (by decide) a) = 0 := by
      have e : place 7 (N := 17) (by decide) a = a.succ.succ.succ.succ.succ.succ.succ :=
        Fin.ext (by change 7+a.val=a.val+7; omega)
      rw [e]
      rfl
    have run := LocalLookup.predicate_run δ entry (0 : Fin 17) 4 5 (base := 7) (by decide) (by decide) (by decide)
      st (fits _ (Nat.le_of_lt ht)) free (fun w => List.ofFn (f w)) computes spaceCap labels
    change Exec M _ _ [] ((Assign.store st).push ((List.ofFn (f (wordAt k t)))[j.val]?.getD false).toNat) at run
    simpa only [List.getElem?_ofFn, dite_eq_left j.isLt,Option.getD_some] using run
  have loop := program_run d hd wanted (2^k) wantCap rowCap test
  let endState := state d keep wanted (2^k)
  let matched := scan keep wanted (2^k)
  have selCap : matched.selected ≤ 2^k := (scan_registers ..).2
  have ok : addOrigin.Safe endState M := by
    change origin ≤ M ∧ matched.selected ≤ M ∧ origin+matched.selected ≤ M
    change origin+2^k ≤ M at addrCap
    omega
  have add := ((addOrigin.run endState (fits _ (Nat.le_refl _)) ok).1.push (Nat.zero_le M)).push (Nat.zero_le M)
  refine ⟨_,Exec.seq loop add,?_,?_⟩
  · change matched.hits = (scan keep 0 (2^k)).hits
    simp [matched,scan_hits]
  · intro slot eq
    change origin+matched.selected = origin+(scan keep slot.val (2^k)).selected
    rw [eq]

/-- A halting run on binary tapes returns the arity of the actual circuit
gate and, for any valid requested argument, its absolute source address. -/
theorem lookup_wires (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (f w)))
    (base : Nat) (wire : Fin (r*k) → Nat) (i : Fin r) (j : Fin p) (wanted : Nat) (input : List Unit)
    (addrCap : base+r*k+2^k*i.val+2^k ≤ M) (widthCap : k ≤ M) (colCap : j.val ≤ M)
    (wantCap : wanted+1 ≤ M) (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    ReadsGate δ entry f base wire i j wanted input (M.log2+2) := by
  obtain ⟨out,run,count,source⟩ := lookup_exec δ entry f computes base wire i j wanted input
    addrCap widthCap colCap wantCap spaceCap labels
  exact ⟨out,(compiled_run run).1,(compiled_run run).2,count,source⟩

/-- If the numeric parameters fit a budget of b bits and the local
transducer uses at most b cells, each of the 24 tapes visits at most 2b+2
cells. In particular a logarithmic budget suffices at logarithmic precision
and polynomially bounded gate addresses. -/
theorem lookup_wires_space (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (f w)))
    (base : Nat) (wire : Fin (r*k) → Nat) (i : Fin r) (j : Fin p) (wanted : Nat) (input : List Unit)
    (addrCap : base+r*k+2^k*i.val+2^k ≤ 2^b) (widthCap : k ≤ 2^b) (colCap : j.val ≤ 2^b)
    (wantCap : wanted+1 ≤ 2^b) (spaceCap : space ≤ b) (labels : (Q+2)*3 ≤ 2^b) :
    ReadsGate δ entry f base wire i j wanted input (2*b+2) := by
  have liftBound : 2^b ≤ 2^(2*b) := Nat.pow_le_pow_right (by decide) (by omega)
  have stacks : 3^space ≤ 2^(2*b) := calc
    _ ≤ (2^2)^space := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*space) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.log2_two_pow] using lookup_wires δ entry f computes base wire i j wanted input
    (Nat.le_trans addrCap liftBound) (Nat.le_trans widthCap liftBound) (Nat.le_trans colCap liftBound)
    (Nat.le_trans wantCap liftBound) stacks (Nat.le_trans labels liftBound)

section
open SharedDNF.TapeDecider

/- With the conjunction bank starting at 20, the high bit selects rows
4, 5, 6, 7. The second incoming wire therefore points to address 25. -/
private def firstBit : Transducer 3 := fun q a =>
  match q.val with
  | 0 => .step 1 a .right none
  | 1 => .step 2 a .stay (some (decide (a=1)))
  | _ => .halt
private def high (w : SharedDNF.Word 3) : SharedDNF.Word 1 := fun _ => w 0
private theorem firstBit_computes (w : SharedDNF.Word 3) : Emits firstBit 5 0 (wordTape w) (List.ofFn (high w)) := by
  change Emits firstBit 5 0 _ [(w 0)]
  apply Emits.step (bit := none) (q' := 1) (dir := .right) (w := 2) (by simp [wordTape,Tape.cells]) rfl
  let t := (wordTape w).move 2 .right
  change Emits firstBit 5 1 t [w 0]
  have head : t.head = (if w 0 then 1 else 0) := by cases h : w 0 <;> simp [t,wordTape,Tape.move,List.ofFn_succ,h]
  have fit : t.cells ≤ 5 := by simp [t,wordTape,Tape.move,Tape.cells,List.ofFn_succ]
  apply Emits.step (out := []) (bit := some (w 0)) (q' := 2) (dir := .stay) (w := t.head) fit
  · cases h : w 0 <;> simp [firstBit,head,h]
  · exact .halt fit rfl
theorem high_bit_example : ∃ out : Data 24,
    let b := routine (.tape firstBit) 0
    let pc := (b.asm Fin.succ (0 : Fin (b.size+1))).entry
    let d := initial [] 3 0 20 1
    Steps (physicalStep b.program) (Within 18) (encode (d.atPC pc)) [] (encode (out.atPC 0)) ∧
      physicalStep b.program (encode (out.atPC 0)) = none ∧ out.regs countReg = 4 ∧ out.regs sourceReg = 25 := by
  obtain ⟨out,path,halt,count,source⟩ := lookup_wires_space (b := 8) (.tape firstBit) 0 high firstBit_computes 17 Fin.val (0 : Fin 1)
    0 1 [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨out,path,halt,count,source ⟨1,by decide⟩ rfl⟩

end

#print axioms high_bit_example
#print axioms lookup_wires_space
#print axioms lookup_wires
end Threshold.Layout.LookupWires
