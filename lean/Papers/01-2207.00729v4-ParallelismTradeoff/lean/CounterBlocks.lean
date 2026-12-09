import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterMachine

/-! Structured descriptions of finite counter programs and their assembly
to the cell-level machine used for §6 uniformity. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine
open Serialization

inductive Probe (R : Nat) where
  | dec (r : Fin R)
  | read

def Probe.instr (t : Probe R) (yes no : Fin Q) : Instruction Q R :=
  match t with
  | .dec r => .dec r yes no
  | .read => .read yes no

structure Data (R : Nat) where
  input : List Unit
  regs : Fin R → Nat

def Data.atPC (d : Data R) (q : Fin Q) : State Q R := ⟨q,d.input,d.regs⟩

def Data.inc (d : Data R) (r : Fin R) := {d with regs := put d.regs r (d.regs r+1)}

def Data.Fits (d : Data R) (M : Nat) := ∀ i, d.regs i ≤ M

/-- A successful probe consumes one unary input symbol or decrements one
positive register. A failed probe leaves the data intact. -/
def Probe.take (t : Probe R) (d : Data R) : Option (Data R) :=
  match t with
  | .dec r => match d.regs r with
    | 0 => none
    | n+1 => some {d with regs := put d.regs r n}
  | .read => match d.input with
    | [] => none
    | _ :: xs => some {d with input := xs}

private theorem probe_step {t : Probe R} {p : Program Q R} (h : p pc = t.instr yes no) (d : Data R) :
    step p (d.atPC pc) = some (none, match t.take d with
      | some e => e.atPC yes | none => d.atPC no) := by
  cases t with
  | read => cases e : d.input <;> simp [step, Data.atPC, h, Probe.take, Probe.instr, e]
  | dec r => cases e : d.regs r <;> simp [step, Data.atPC, h, Probe.take, Probe.instr, e]

inductive Block (R : Nat) where
  | skip
  | inc (r : Fin R)
  | emit (tok : Token)
  | seq (a b : Block R)
  | branch (t : Probe R) (yes no : Block R)
  | loop (t : Probe R) (body : Block R)

@[reducible] def Block.size : Block R → Nat
  | .skip => 0
  | .inc _ | .emit _ => 1
  | .seq a b => a.size + b.size
  | .branch _ a b => (a.size + b.size) + 1
  | .loop _ a => a.size + 1

structure Assembly (n Q R : Nat) where
  entry : Fin Q
  code : Fin n → Instruction Q R

/-- Every instruction gets a label from loc. Branches exit directly to the
continuation, and the loop body's continuation is its test instruction. -/
def Block.asm (b : Block R) (loc : Fin b.size → Fin Q) (ret : Fin Q) : Assembly b.size Q R :=
  match b with
  | .skip => ⟨ret, Fin.elim0⟩
  | .inc r => ⟨loc 0, fun _ => .inc r ret⟩
  | .emit tok => ⟨loc 0, fun _ => .emit tok ret⟩
  | .seq a b =>
    let y := b.asm (fun j => loc (Fin.natAdd a.size j)) ret
    let x := a.asm (fun i => loc (i.castAdd b.size)) y.entry
    ⟨x.entry, Fin.addCases x.code y.code⟩
  | .branch t a b =>
    let x := a.asm (fun i => loc (i.castAdd b.size).succ) ret
    let y := b.asm (fun j => loc (Fin.natAdd a.size j).succ) ret
    ⟨loc 0, Fin.cases (t.instr x.entry y.entry) (Fin.addCases x.code y.code)⟩
  | .loop t b =>
    let x := b.asm (fun i => loc i.succ) (loc 0)
    ⟨loc 0, Fin.cases (t.instr x.entry ret) x.code⟩

inductive Exec {R : Nat} (M : Nat) : Block R → Data R → List Token → Data R → Prop where
  | skip (h : d.Fits M) : Exec M .skip d [] d
  | inc (h : d.Fits M) (h' : (d.inc r).Fits M) : Exec M (.inc r) d [] (d.inc r)
  | emit (h : d.Fits M) : Exec M (.emit tok) d [tok] d
  | seq (x : Exec M a d u e) (y : Exec M b e v f) : Exec M (.seq a b) d (u++v) f
  | yes (h : d.Fits M) (test : t.take d = some e) (body : Exec M a e v f) :
      Exec M (.branch t a b) d v f
  | no (test : t.take d = none) (body : Exec M b d v f) : Exec M (.branch t a b) d v f
  | again (h : d.Fits M) (test : t.take d = some e) (body : Exec M a e u f)
      (rest : Exec M (.loop t a) f v g) : Exec M (.loop t a) d (u++v) g
  | stop (h : d.Fits M) (test : t.take d = none) : Exec M (.loop t a) d [] d

theorem Exec.start (run : Exec M b d out e) : d.Fits M := by induction run <;> assumption

theorem Exec.finish (run : Exec M b d out e) : e.Fits M := by induction run <;> assumption

theorem Probe.input_le {d e : Data R} {t : Probe R} (hit : t.take d = some e) : e.input.length ≤ d.input.length := by
  cases t with
  | read => cases h : d.input <;> simp [Probe.take,h] at hit; cases hit; simp
  | dec i => cases h : d.regs i <;> simp [Probe.take,h] at hit; cases hit; exact Nat.le_refl _

/-- A counter program can only consume the remaining unary input. -/
theorem Exec.input_le {d e : Data R} (run : Exec M b d out e) : e.input.length ≤ d.input.length := by
  induction run with
  | skip | emit | inc | stop => exact Nat.le_refl _
  | seq _ _ a b => exact Nat.le_trans b a
  | yes _ t _ ih => exact Nat.le_trans ih (Probe.input_le t)
  | no _ _ ih => exact ih
  | again _ t _ _ a b => exact Nat.le_trans b (Nat.le_trans a (Probe.input_le t))

theorem Exec.mono (run : Exec M b d out e) (le : M ≤ N) : Exec N b d out e := by
  have fit {r} {d : Data r} (h : d.Fits M) : d.Fits N := fun i => Nat.le_trans (h i) le
  induction run with
  | skip h => exact .skip (fit h)
  | inc h h' => exact .inc (fit h) (fit h')
  | emit h => exact .emit (fit h)
  | seq _ _ a b => exact .seq a b
  | yes h t _ ih => exact .yes (fit h) t ih
  | no t _ ih => exact .no t ih
  | again h t _ _ a b => exact .again (fit h) t a b
  | stop h t => exact .stop (fit h) t

private theorem Steps.append (a : Steps δ ok s x t) (b : Steps δ ok t y u) : Steps δ ok s (x++y) u := by
  induction a with
  | refl => exact b
  | next h tr _ ih => rw [List.append_assoc]; exact .next h tr (ih b)

private def Installed (p : Program Q R) (b : Block R) (loc : Fin b.size → Fin Q) (ret : Fin Q) :=
  ∀ i, p (loc i) = (b.asm loc ret).code i

theorem assembled {b : Block R} (run : Exec M b d out e) (p : Program Q R)
    (loc : Fin b.size → Fin Q) (ret : Fin Q) (installed : Installed p b loc ret) :
    Steps (step p) (Bounded M) (d.atPC (b.asm loc ret).entry) out (e.atPC ret) := by
  induction run generalizing ret with
  | skip h => exact .refl h
  | inc h h' =>
    exact Steps.next (tok := none) h (by simp [step, Data.atPC, installed 0, Block.asm, Data.inc]) (.refl h')
  | emit h =>
    exact Steps.next (tok := some _) h (by simp [step, Data.atPC, installed 0, Block.asm]) (.refl h)
  | @seq a d u e b v f _ _ ia ib =>
    let l (i : Fin a.size) := loc (i.castAdd b.size)
    let r (j : Fin b.size) := loc (Fin.natAdd a.size j)
    exact (ia l (b.asm r ret).entry (fun i => by simpa [Block.asm, l, r] using installed (i.castAdd b.size))).append
      (ib r ret (fun j => by simpa [Block.asm, l, r] using installed (Fin.natAdd a.size j)))
  | @yes e a v f t b d hd test _ ih =>
    have tr := probe_step (installed 0) d
    simp only [test] at tr
    refine Steps.next (tok := none) hd tr (ih _ ret (fun i => ?_))
    simpa [Block.asm] using installed (i.castAdd b.size).succ
  | @no t d b v f a test body ih =>
    have tr := probe_step (installed 0) d
    simp only [test] at tr
    refine Steps.next (tok := none) body.start tr (ih _ ret (fun i => ?_))
    simpa [Block.asm] using installed (Fin.natAdd a.size i).succ
  | @again e a u f t v g d hd test _ _ ia ir =>
    have tr := probe_step (installed 0) d
    simp only [test] at tr
    have body := ia (fun i => loc i.succ) (loc 0) (fun i => by simpa [Block.asm] using installed i.succ)
    exact Steps.next (tok := none) hd tr (body.append (ir loc ret installed))
  | @stop t a d hd test =>
    have tr := probe_step (installed 0) d
    simp only [test] at tr
    exact Steps.next (tok := none) hd tr (.refl hd)

def Block.program (b : Block R) : Program (b.size+1) R :=
  Fin.cases .halt (b.asm Fin.succ 0).code

/-- A single table, independent of the input and the execution bound,
realizes every bounded execution and halts at its continuation. -/
theorem compiled_run {b : Block R} (run : Exec M b d out e) :
    let entry := (b.asm Fin.succ (0 : Fin (b.size+1))).entry
    Steps (physicalStep b.program) (Within (M.log2+2)) (encode (d.atPC entry)) out (encode (e.atPC 0)) ∧
      physicalStep b.program (encode (e.atPC 0)) = none := by
  exact ⟨simulate b.program (assembled run _ _ _ (fun i => by simp [Block.program])), rfl⟩

#print axioms compiled_run
end SharedDNF.UniformDNF.Controller.CounterMachine
