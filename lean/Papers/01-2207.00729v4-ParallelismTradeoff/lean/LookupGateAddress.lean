import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LookupWiresTape

/-! Decode local gate numbers of a parallel lookup bank on binary work tapes. -/
namespace Threshold.Layout.LookupWires
open SharedDNF (Word)
open LocalLookup (Answers)
open SharedDNF.UniformDNF.Controller (Op)
open SharedDNF.UniformDNF.Controller.CounterMachine

private def double (dst : Fin R) : Assign.Code R :=
  .assign (.arith .plus) dst (.reg dst) (.reg dst)

def doubles (dst clock : Fin R) : Block (R+5) :=
  .loop (.dec (Assign.reg clock)) (double dst).block

theorem doubles_run (d : Data R) (dst clock : Fin R) (ne : dst ≠ clock)
    (hd : d.Fits M) (cap : d.regs dst * 2^(d.regs clock) ≤ M) :
    Exec M (doubles dst clock) (Assign.store d) []
      (Assign.store ((d.write clock 0).write dst (d.regs dst * 2^(d.regs clock)))) := by
  generalize count : d.regs clock = n at cap ⊢
  induction n generalizing d with
  | zero =>
    have z : d.write clock 0 = d := by rw [← count,write_current]
    simp only [Nat.pow_zero,Nat.mul_one,z,write_current]
    exact .stop (Assign.store_fits hd) (by simp [Probe.take,count])
  | succ n ih =>
    let dec := d.write clock n
    let next := dec.write dst (d.regs dst+d.regs dst)
    have same : dec.regs dst = d.regs dst := by simp [dec,Data.write,put,ne]
    have clock' : next.regs clock = n := by simp [next,dec,Data.write,put,Ne.symm ne]
    have fin : (d.regs dst + d.regs dst)*2^n = d.regs dst*2^(n+1) := by
      rw [Nat.pow_succ,Nat.add_mul,← Nat.mul_assoc,Nat.mul_two]
    have cap' : next.regs dst*2^n ≤ M := by simpa [next,Data.write,fin] using cap
    have bound : d.regs dst+d.regs dst ≤ M := Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (fin ▸ cap)
    have fit : dec.Fits M := write_fits hd (by have := hd clock; omega)
    have run := ((double dst).run dec fit (by exact ⟨fit dst,fit dst,show dec.regs dst+dec.regs dst ≤ M by simpa only [same] using bound⟩)).1
    change Exec M _ _ [] (Assign.store (dec.write dst (dec.regs dst + dec.regs dst))) at run
    rw [same] at run
    have rest := ih next (write_fits fit bound) clock' cap'
    have last : (next.write clock 0).write dst (next.regs dst*2^n) =
        (d.write clock 0).write dst (d.regs dst*2^(n+1)) := by
      refine Data.eq_regs rfl ?_
      intro a
      by_cases c : a=clock <;> by_cases x : a=dst <;> simp_all [next,dec,Data.write,put]
    rw [last] at rest
    apply Exec.again (u := []) (Assign.store_fits hd) _ run rest
    change (Probe.dec (Assign.reg clock)).take (Assign.store d) = some (Assign.store (d.write clock n))
    rw [Assign.store_write]
    simp [Probe.take,count,Data.write]

/-- Public arguments for one query. Gate numbers are relative to the start of
the whole bank. Source addresses returned by the machine are absolute. -/
structure Arguments where
  copies : Nat
  width : Nat
  outputs : Nat
  base : Nat
  gateNumber : Nat
  wanted : Nat

def named (args : Arguments) (input : List Unit) : Data 19 :=
  ⟨input, fun a => match a.val with
    | 5 => args.wanted
    | 6 => args.width
    | 7 => args.outputs
    | 8 => args.base
    | 9 => args.copies
    | 10 => args.gateNumber
    | _ => 0⟩

theorem named_regs (a : Arguments) (xs : List Unit) (j : Fin 19) :
    (named a xs).regs j = if j=5 then a.wanted else if j=6 then a.width else
      if j=7 then a.outputs else if j=8 then a.base else if j=9 then a.copies else
      if j=10 then a.gateNumber else 0 := by
  revert j
  iterate 19 (refine Fin.cases (by rfl) ?_)
  exact fun j => j.elim0

def queryInput (args : Arguments) (input : List Unit) : Data 24 := Assign.store (named args input)

def initPower : Assign.Code 19 :=
  (Assign.set 0 (.const 1)).seq (Assign.set 1 (.reg 6))

def binaryOp (op : Op) (dst x y : Fin 19) : Assign.Code 19 :=
  .assign (.arith op) dst (.reg x) (.reg y)

def decode : Assign.Code 19 := [
  binaryOp .times 2 9 6,             -- number of negations
  binaryOp .times 3 9 0,             -- number of conjunctions
  binaryOp .minus 10 10 2, binaryOp .minus 10 10 3,
  binaryOp .quotient 3 10 7,         -- copy index within the OR bank
  binaryOp .remainder 7 10 7,        -- output column
  binaryOp .times 3 0 3,             -- first conjunction within the copy
  binaryOp .plus 8 8 2, binaryOp .plus 8 8 3,
  .assign (.arith .plus) 5 (.reg 5) (.const 1),
  Assign.set 2 (.const 0), Assign.set 3 (.const 0),
  Assign.set 9 (.const 0), Assign.set 10 (.const 0)
  ].foldr .seq .skip

def prepared (args : Arguments) (input : List Unit) :=
  ((named args input).write 0 (2^args.width))

theorem power_stage (args : Arguments) (input : List Unit) (hd : (named args input).Fits M)
    (cap : 2^args.width ≤ M) :
    Exec M (initPower.block.seq (doubles 0 1)) (queryInput args input) [] (Assign.store (prepared args input)) := by
  have one : 1 ≤ M := Nat.le_trans (Nat.pow_pos (by decide)) cap
  have w := hd (6 : Fin 19)
  have init := initPower.run (named args input) hd (by exact ⟨⟨one,Nat.zero_le _,one⟩,w,Nat.zero_le _,w⟩)
  let d := initPower.eval (named args input)
  have rows : d.regs 0 = 1 := rfl
  have width : d.regs 1 = args.width := by rfl
  have run := doubles_run d 0 1 (by decide) init.2 (by rw [rows,width,Nat.one_mul]; exact cap)
  rw [rows,width,Nat.one_mul] at run
  have frame : (d.write 1 0).write 0 (2^args.width) = prepared args input := by
    refine Data.eq_regs rfl ?_
    intro a
    by_cases z : a=0 <;> by_cases u : a=1 <;>
      simp_all [d,initPower,Assign.Code.eval,Assign.set,Assign.Operation.value,Op.apply,Assign.Operand.val,
        prepared,Data.write,put,named]
  rw [frame] at run
  exact .seq init.1 run

private theorem decode_gate (f : Word k → Word p) (i : Fin r) (j : Fin p) :
    (gate f i j).val - r*k - r*2^k = p*i.val+j.val := by
  change 0+r*k+(r*2^k+(p*i.val+j.val))-r*k-r*2^k = _
  omega

theorem reg_write (s : Data R) (i j : Fin R) (v : Nat) :
    (s.write i v).regs j = if j=i then v else s.regs j := rfl

private theorem decode_run (f : Word k → Word p) (i : Fin r) (j : Fin p) (base wanted : Nat) (xs : List Unit)
    (endCap : base+r*k+r*2^k+r*p ≤ M) (wantCap : wanted+1 ≤ M) :
    let a : Arguments := ⟨r,k,p,base,(gate f i j).val,wanted⟩
    Exec M decode.block (Assign.store (prepared a xs)) []
      (initial xs k j.val (base+r*k+2^k*i.val) wanted) := by
  let a : Arguments := ⟨r,k,p,base,(gate f i j).val,wanted⟩
  let d := prepared a xs
  have pos := Nat.zero_lt_of_lt i.isLt
  have nonzero := Nat.zero_lt_of_lt j.isLt
  have rc : r ≤ r*p := Nat.le_mul_of_pos_right _ nonzero
  have kc : k ≤ r*k := Nat.le_mul_of_pos_left _ pos
  have pc : p ≤ r*p := Nat.le_mul_of_pos_left _ pos
  have rows : 2^k ≤ r*2^k := Nat.le_mul_of_pos_left _ pos
  have endcopy : 2^k*i.val+2^k ≤ r*2^k := by
    rw [Nat.mul_comm (2^k),← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  have nonneg : 0 ≤ r*k := Nat.zero_le _
  have termCap : base+r*k+r*2^k ≤ M := Nat.le_trans (Nat.le_add_right _ _) endCap
  have andCap : r*2^k ≤ M := Nat.le_trans (Nat.le_add_left _ _) termCap
  have originCap : base+r*k+2^k*i.val ≤ M := Nat.le_trans (Nat.add_le_add_left
    (Nat.le_trans (Nat.le_add_right _ _) endcopy) _) termCap
  have gv := (gate f i j).isLt
  change (gate f i j).val < (0+r*k)+(r*2^k+r*p) at gv
  have col := j.isLt
  have ix := i.isLt
  have rawFit : (named a xs).Fits M := by
    intro u
    simp only [named,a]
    split <;> omega
  have power := power_stage a xs rawFit (by change 2^k ≤ M; omega)
  have cap := power.finish
  have fit : d.Fits M := fun t => by simpa using cap (Assign.reg t)
  have decoded := decode_gate f i j
  have quot : (p*i.val+j.val)/p = i.val := by simp [Nat.mul_add_div nonzero,Nat.div_eq_of_lt col]
  have rem : (p*i.val+j.val)%p = j.val := by simp [Nat.mod_eq_of_lt col]
  have port := (SharedDNF.Embedding.address i j).isLt
  change p*i.val+j.val < r*p at port
  have ok : decode.Safe d M := by
    simp +decide [decode,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,
      Assign.Operation.value,Op.apply,binaryOp,Assign.set,reg_write,d,prepared,named_regs,a,
      decoded,quot,rem]
    repeat' apply And.intro
    all_goals first | assumption | omega
  have step := (decode.run d fit ok).1
  have ready : Assign.store (decode.eval d) = initial xs k j.val (base+r*k+2^k*i.val) wanted := by
    let target := prepared ⟨0,k,j.val,base+r*k+2^k*i.val,0,wanted+1⟩ xs
    have normalized : decode.eval d = target := by
      refine Data.eq_regs rfl ?_
      iterate 19
        refine Fin.cases ?_ ?_
        · simp +decide [decode,List.foldr,Assign.Code.eval,Assign.Operand.val,
            Assign.Operation.value,Op.apply,binaryOp,Assign.set,reg_write,d,target,prepared,named_regs,a,
      decoded,quot,rem]
      exact fun e => e.elim0
    rw [normalized]
    refine Data.eq_regs rfl ?_
    iterate 24
      refine Fin.cases (by rfl) ?_
    exact fun e => e.elim0
  rw [ready] at step
  exact step

/-- For an OR gate the raw gate ordinal suffices to set up the truth-table
scan. The register program also returns the correct fan-in when it is zero. -/
theorem output_gate_exec (δ : LocalLookup.Program Q) (entry : Fin Q) (f : Word k → Word p)
    (computes : ∀ w, Answers δ space entry w (List.ofFn (f w)))
    (base : Nat) (wire : Fin (r*k) → Nat) (i : Fin r) (j : Fin p) (wanted : Nat) (input : List Unit)
    (endCap : base+r*k+r*2^k+r*p ≤ M) (wantCap : wanted+1 ≤ M)
    (spaceCap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let a : Arguments := ⟨r,k,p,base,(gate f i j).val,wanted⟩
    let g := row (Net.ofDNF (SharedDNF.Embedding.circuit r (fun w _ => f w))) base wire (gate f i j)
    ∃ out, Exec M (decode.block.seq (routine δ entry)) (Assign.store (prepared a input)) [] out ∧
      out.regs countReg = g.arity ∧ ∀ slot : Fin g.arity, slot.val = wanted → out.regs sourceReg = g.source slot := by
  have terms : base+r*k+r*2^k ≤ M := Nat.le_trans (Nat.le_add_right _ _) endCap
  have copies : 2^k*i.val+2^k ≤ r*2^k := by
    rw [Nat.mul_comm (2^k),← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
  have addr : base+r*k+2^k*i.val+2^k ≤ M := by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left copies _) terms
  have width : k ≤ r*k := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
  have col : p ≤ r*p := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨out,run,h,s⟩ := lookup_exec δ entry f computes base wire i j wanted input addr
    (Nat.le_trans width (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) terms)))
    (Nat.le_trans (Nat.le_of_lt j.isLt) (Nat.le_trans col (Nat.le_trans (Nat.le_add_left _ _) endCap)))
    wantCap spaceCap labels
  exact ⟨out,.seq (decode_run f i j base wanted input endCap wantCap) run,h,s⟩

#print axioms output_gate_exec
end Threshold.Layout.LookupWires
