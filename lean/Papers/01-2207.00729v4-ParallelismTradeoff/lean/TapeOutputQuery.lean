import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TapeDecider

/-! Observe one output bit of a linear-space transducer. The finite program
does not depend on the output length or on the requested bit position. -/
namespace SharedDNF.TapeDecider
open UniformDNF.Controller.CounterMachine

inductive OutputAction (Q : Nat) where
  | halt
  | step (next : Fin Q) (write : Digit) (motion : Motion) (emit : Option Bool)

abbrev Transducer (Q : Nat) := Fin Q → Digit → OutputAction Q

/-- A transition writes at most one bit on a separate write-only output.
The space bound covers the two-way input/work tape. -/
inductive Emits (δ : Transducer Q) (space : Nat) : Fin Q → Tape → List Bool → Prop where
  | halt (fit : t.cells ≤ space) (stop : δ q t.head = .halt) : Emits δ space q t []
  | step (fit : t.cells ≤ space) (go : δ q t.head = .step q' w dir bit)
      (rest : Emits δ space q' (t.move w dir) out) : Emits δ space q t (bit.toList++out)

private def handle : OutputAction Q → Block 10
  | .halt => (action (.halt false : Action Q)).block.lift
  | .step q w dir none => (action (.step q w dir)).block.lift
  | .step q w dir (some b) =>
    .branch (.dec 0) (action (.step q w dir)).block.lift (action (.halt b : Action Q)).block.lift

private def iteration (δ : Transducer Q) : Block 10 :=
  Assign.dispatch (Assign.reg 0).succ (fun i => handle (atLabel δ i)) .skip

private def outputLoop (δ : Transducer Q) : Block 10 :=
  .loop (.dec (Assign.reg 3).succ) (iteration δ)

private theorem write_succ (d : Data R) (j v : Nat) (i : Fin R) :
    (d.push j).write i.succ v = (d.write i v).push j := by
  apply Data.eq_regs
  · rfl
  refine Fin.cases ?_ (fun k => ?_)
  · simp [Data.write,Data.push,put,Ne.symm (Fin.succ_ne_zero _)]
  · by_cases h : k=i <;> simp [Data.write,Data.push,put,h]

private theorem dispatch_step (δ : Transducer Q) (q : Fin Q) (fit : t.cells ≤ space)
    (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (h : j ≤ M)
    (body : Exec M (handle (δ q t.head)) ((Assign.store (frame xs 0 (packed t.left) (packed t.right) 0)).push j) [] d) :
    Exec M (iteration δ) ((Assign.store (config xs q t 0)).push j) [] d := by
  apply Assign.dispatch_run (i := label q t.head) _ _ _ _ rfl (push_fits h (Assign.store_fits (config_fits fit (Nat.zero_le _) cap labels q)))
  rw [write_succ,← Assign.store_write,config,w0,at_label]
  exact body

private theorem next_iteration (δ : Transducer Q) (q : Fin Q) (fit : t.cells ≤ space)
    (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) (h : j ≤ M)
    (body : Exec M (handle (δ q t.head)) ((Assign.store (frame xs 0 (packed t.left) (packed t.right) 0)).push j) [] e)
    (tail : Exec M (outputLoop δ) e [] d) :
    Exec M (outputLoop δ) ((Assign.store (config xs q t 1)).push j) [] d := by
  apply Exec.again (u := []) (push_fits h (Assign.store_fits (config_fits fit (by omega) cap labels q)))
    (t := (Probe.dec (Assign.reg 3)).lift)
  · rw [probe_push,take_flag]; rfl
  · exact dispatch_step δ q fit cap labels h body
  · exact tail

private theorem finished {b : Bool} (δ : Transducer Q) (fit : ((Assign.store (frame xs b.toNat 0 0 0)).push j).Fits M) :
    Exec M (outputLoop δ) ((Assign.store (frame xs b.toNat 0 0 0)).push j) [] ((Assign.store (frame xs b.toNat 0 0 0)).push j) :=
  .stop fit (by change (Probe.dec (Assign.reg 3)).lift.take _ = none; rw [probe_push,flag_zero]; rfl)

private theorem loop_run (δ : Transducer Q) (run : Emits δ space q t out) (xs : List Unit)
    (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) (j : Nat) (hj : j ≤ M) :
    ∃ z, Exec M (outputLoop δ) ((Assign.store (config xs q t 1)).push j) []
      ((Assign.store (frame xs (out[j]?.getD false).toNat 0 0 0)).push z) := by
  induction run generalizing j with
  | @halt q t fit stop =>
    have body := (action_run (Action.halt (Q := Q) false) fit cap labels three (xs := xs)).push hj
    exact ⟨j,next_iteration δ q fit cap labels three hj (by rw [stop]; exact body) (finished δ body.finish)⟩
  | @step q q' w dir bit out t fit go rest ih =>
    have step := action_run (Action.step q' w dir) fit cap labels three (xs := xs)
    cases bit with
    | none =>
      obtain ⟨z,tail⟩ := ih j hj
      exact ⟨z,next_iteration δ q fit cap labels three hj (by rw [go]; exact step.push hj) tail⟩
    | some b =>
      cases j with
      | zero =>
        have stop := (action_run (Action.halt (Q := Q) b) fit cap labels three (xs := xs)).push hj
        have branch : Exec M (handle (.step q' w dir (some b))) _ [] _ := .no (front_empty _) stop
        exact ⟨0,next_iteration δ q fit cap labels three hj (by rw [go]; exact branch) (finished δ stop.finish)⟩
      | succ j =>
        have h : j ≤ M := by omega
        obtain ⟨z,tail⟩ := ih j h
        have branch : Exec M (handle (.step q' w dir (some b))) _ [] _ :=
          .yes (push_fits hj step.start) (front_take _ j) (step.push h)
        exact ⟨z,next_iteration δ q fit cap labels three hj (by rw [go]; exact branch) tail⟩

def outputQuery (δ : Transducer Q) (entry : Fin Q) : Block 10 :=
  (initializeTape entry).lift.seq ((outputLoop δ).seq (Assign.clear 0))

/-- On numeric operands x, k, j, the program evaluates the transducer on
the k-bit row x and returns output j, or false beyond the last output.
The output tape is never stored. The count j is bounded only by M. -/
theorem outputQuery_run (δ : Transducer Q) (run : Emits δ space q (wordTape (BinaryWord.bits k x)) out)
    (xs : List Unit) (hx : x ≤ M) (hk : k ≤ M) (hj : j ≤ M)
    (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) :
    Exec M (outputQuery δ q) ((Assign.store (frame xs x k 0 0)).push j) []
      ((Assign.store (frame xs (out[j]?.getD false).toNat 0 0 0)).push 0) := by
  rw [← inputTape_bits] at run
  have fit : (inputTape x k).cells ≤ space := by cases run <;> assumption
  have small : k+1 ≤ space := by
    rw [inputTape_bits] at fit; simp [wordTape,Tape.cells] at fit; omega
  obtain ⟨z,body⟩ := loop_run δ run xs cap labels three j hj
  have init := (initialize_run q xs hx hk (Nat.le_trans (Nat.pow_le_pow_right (by decide) small) cap) labels three).push hj
  have clear := Assign.clear_run _ 0 body.finish
  have zero_front (d : Data 9) : (d.push z).write 0 0 = d.push 0 := by
    apply Data.eq_regs
    · rfl
    exact Fin.cases rfl (fun i => by simp [Data.write,Data.push,put,Fin.succ_ne_zero])
  rw [zero_front] at clear
  exact .seq init (.seq body clear)

#print axioms outputQuery_run
end SharedDNF.TapeDecider
