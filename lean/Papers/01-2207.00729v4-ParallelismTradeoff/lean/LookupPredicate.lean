import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ReversedTapeInput
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterSelection

/-! Link an ordinary finite transducer computing the local lookup function
to a scan over the big-endian row numbers of Embedding.circuit. -/
namespace Threshold.Layout.CounterSelection
open SharedDNF (Word wordAt)
open SharedDNF.TapeDecider (Transducer Emits wordTape reversedInput)
open SharedDNF.UniformDNF.Controller.CounterMachine

def place (base : Nat) (room : base+10 ≤ N) (i : Fin 10) : Fin N := ⟨base+i.val,by have := i.isLt; omega⟩

private theorem unique (room : base+10 ≤ N) (a b : Fin 10)
    (h : place base room a = place base room b) : a=b := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private def putArgs (s : Data N) (base : Nat) (room : base+10 ≤ N) (j x k : Nat) :=
  ((s.write (place base room 0) j).write (place base room 1) x).write (place base room 2) k

private def prepare (row width column : Fin N) (base : Nat) (room : base+10 ≤ N) : Assign.Code N :=
  (Assign.set (place base room 0) (.reg column)).seq
    ((Assign.set (place base room 1) (.reg row)).seq (Assign.set (place base room 2) (.reg width)))

private theorem prepare_run (row width column : Fin N) (room : base+10 ≤ N)
    (xr : row.val < base) (kw : width.val < base) (s : Data N) (hs : s.Fits M) :
    Exec M (prepare row width column base room).block (Assign.store s) []
      (Assign.store (putArgs s base room (s.regs column) (s.regs row) (s.regs width))) := by
  have ne (i : Fin N) (lt : i.val < base) (j : Fin 10) : i ≠ place base room j := by
    intro e; have := congrArg Fin.val e; change i.val = base+j.val at this; omega
  have hi := hs row
  have hw := hs width
  have hc := hs column
  have ok : (prepare row width column base room).Safe s M := by
    simp [prepare,Assign.set,Assign.Code.Safe,Assign.Code.eval,Assign.Operand.val,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Data.write,put,ne row xr,ne width kw,hi,hw,hc]
  simpa [prepare,putArgs,Assign.set,Assign.Code.eval,Assign.Operation.value,SharedDNF.UniformDNF.Controller.Op.apply,
    Assign.Operand.val,Data.write,put,ne row xr,ne width kw] using ((prepare row width column base room).run s hs ok).1

private theorem call_frame (s : Data N) (room : base+10 ≤ N) (fresh : ∀ i, s.regs (place base room i)=0)
    (x k j : Nat) :
    (Assign.store s).overlay (fun i => Assign.reg (place base room i))
      ((Assign.store (SharedDNF.TapeDecider.frame s.input x k 0 0)).push j) =
    Assign.store (putArgs s base room j x k) := by
  have inj (a b : Fin 10) (h : Assign.reg (place base room a) = Assign.reg (place base room b)) : a=b :=
    unique room _ _ (Fin.ext (congrArg (fun z : Fin (N+5) => z.val) h))
  have ne {a b : Fin 10} (h : a ≠ b) : place base room a ≠ place base room b := fun e => h (unique room _ _ e)
  apply overlay_eq inj _ _ _ rfl
  · refine Fin.cases ?_ (fun i => ?_)
    · simp [putArgs,Data.push,Data.write,put,ne (show (0:Fin 10)≠1 by decide),ne (show (0:Fin 10)≠2 by decide)]
    · simp only [Data.push,Fin.cases_succ,SharedDNF.TapeDecider.input_registers,Assign.store_reg]
      by_cases zero : i = 0
      · subst i; simp [putArgs,Data.write,put,ne (show (1:Fin 10)≠2 by decide)]
      by_cases one : i = 1
      · subst i; simp [putArgs,Data.write]
      have n1 : i.succ ≠ 1 := fun h => zero (Fin.ext (by have := congrArg Fin.val h; change i.val+1=1 at this; omega))
      have n2 : i.succ ≠ 2 := fun h => one (Fin.ext (by have := congrArg Fin.val h; change i.val+1=2 at this; omega))
      simp [putArgs,Data.write,put,ne n1,ne n2,ne (Fin.succ_ne_zero i),fresh,
        show i.val≠0 from fun e => zero (Fin.ext e),show i.val≠1 from fun e => one (Fin.ext e)]
  · intro t off
    simp only [putArgs,Assign.store_write]
    simp [Data.write,put,Ne.symm (off 0),Ne.symm (off 1),Ne.symm (off 2)]

/-- All ten callee registers are cleared after returning the decision in
the caller's front flag. Calls read row, width and output index by value. -/
def predicate (δ : Transducer Q) (entry : Fin Q) (row width column : Fin N) (base : Nat)
    (room : base+10 ≤ N) : Block (N+5+1) :=
  let code := SharedDNF.TapeDecider.outputQuery (reversedInput δ entry) 0
  let call := code.rename (fun i => Assign.reg (place base room i))
  ((prepare row width column base room).block.seq call).lift.seq
    (.branch (.dec (Assign.reg (place base room 1)).succ) (.inc 0) .skip)

theorem predicate_at (δ : Transducer Q) (entry : Fin Q) (row width column : Fin N)
    (room : base+10 ≤ N) (xr : row.val < base) (kw : width.val < base)
    (s : Data N) (hs : s.Fits M) (fresh : ∀ i, s.regs (place base room i)=0)
    (bits : List Bool)
    (computes : Emits δ space entry (wordTape (wordAt (s.regs width) (s.regs row))) bits)
    (cap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let bit := bits[s.regs column]?.getD false
    Exec M (predicate δ entry row width column base room) ((Assign.store s).push 0) [] ((Assign.store s).push bit.toNat) := by
  let bit := bits[s.regs column]?.getD false
  let loc := place base room
  let f := fun i => Assign.reg (loc i)
  have inj (i j : Fin 10) (e : f i=f j) : i=j :=
    unique room _ _ (Fin.ext (congrArg (fun z : Fin (N+5) => z.val) e))
  have dec := SharedDNF.TapeDecider.reversedInput_run δ entry computes
  have sim := SharedDNF.TapeDecider.outputQuery_run _ dec s.input (hs row) (hs width) (hs column) cap labels (by omega)
  have raw := sim.rename f inj (Assign.store s) (Assign.store_fits hs)
  change Exec M _ ((Assign.store s).overlay (fun i => Assign.reg (loc i)) _) []
    ((Assign.store s).overlay (fun i => Assign.reg (loc i)) _) at raw
  dsimp only [loc] at raw
  rw [call_frame s room fresh,call_frame s room fresh] at raw
  have reset (v : Nat) : putArgs s base room 0 v 0 = s.write (loc 1) v := by
    have z (i : Fin 10) : s.write (loc i) 0 = s := by
      rw [← fresh i]; exact write_current ..
    unfold putArgs
    rw [z 0]
    have zero2 : (s.write (loc 1) v).regs (loc 2) = 0 := by
      have ne : loc 2 ≠ loc 1 := fun h => (by decide : (2:Fin 10)≠1) (unique room _ _ h)
      simpa [Data.write,put,ne] using fresh 2
    exact (congrArg ((s.write (loc 1) v).write (loc 2)) zero2.symm).trans (write_current ..)
  rw [reset] at raw
  have start := (Exec.seq (prepare_run row width column room xr kw s hs) raw).push (Nat.zero_le M)
  refine Exec.seq start ?_
  change Exec M (.branch (.dec (f 1).succ) (.inc 0) .skip) ((Assign.store (s.write (loc 1) bit.toNat)).push 0) [] ((Assign.store s).push bit.toNat)
  have zero := fresh 1
  have reset0 : s.write (loc 1) 0 = s := (congrArg (s.write (loc 1)) zero.symm).trans (write_current ..)
  cases bit with
  | false =>
    simp only [Bool.toNat_false,reset0]
    apply Exec.no _ (.skip (push_fits (Nat.zero_le _) (Assign.store_fits hs)))
    change (Probe.dec (f 1)).lift.take _ = none
    rw [probe_push]; simp [Probe.take,f,zero,loc]
  | true =>
    have take : (Probe.dec (f 1)).take (Assign.store (s.write (loc 1) 1)) = some (Assign.store s) := by
      rw [Assign.store_write]
      have clean : (Assign.store s).regs (f 1)=0 := by simpa [f] using zero
      change (Probe.dec (f 1)).take ((Assign.store s).write (f 1) 1) = _
      simp only [Probe.take,Data.write,put_get,put_twice]
      rw [← clean,put_self]
    change Exec M _ ((Assign.store (s.write (loc 1) 1)).push 0) [] ((Assign.store s).push 1)
    exact .yes (push_fits (Nat.zero_le _) (Assign.store_fits (write_fits hs (show 1 ≤ M by omega))))
      (show (Probe.dec (f 1)).lift.take _ = _ by rw [probe_push,take]; rfl)
      (front_inc _ (by omega) (Assign.store_fits hs))

theorem predicate_run (δ : Transducer Q) (entry : Fin Q) (row width column : Fin N)
    (room : base+10 ≤ N) (xr : row.val < base) (kw : width.val < base)
    (s : Data N) (hs : s.Fits M) (fresh : ∀ i, s.regs (place base room i)=0)
    (F : Word (s.regs width) → List Bool)
    (computes : ∀ w, Emits δ space entry (wordTape w) (F w))
    (cap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let bit := (F (wordAt (s.regs width) (s.regs row)))[s.regs column]?.getD false
    Exec M (predicate δ entry row width column base room) ((Assign.store s).push 0) [] ((Assign.store s).push bit.toNat) :=
  predicate_at δ entry row width column room xr kw s hs fresh _ (computes _) cap labels

#print axioms predicate_run
end Threshold.Layout.CounterSelection
