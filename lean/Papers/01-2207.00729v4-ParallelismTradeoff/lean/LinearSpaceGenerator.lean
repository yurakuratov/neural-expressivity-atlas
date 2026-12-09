import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TapeOutputQuery
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformGeneratorTape

/-! Compile the single linear-space transducer computing f into the query
routine of the fixed-exponent §6 generator. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine.Generator
open TapeDecider (Transducer Emits wordTape frame)
private abbrev S (c : Nat) := registers c 6

private theorem room10 (c : Nat) : base c+10 ≤ S c := by unfold S registers; omega

private def slot (c : Nat) (i : Fin 10) : Fin (S c) := ⟨base c+i.val,by have := i.isLt; have := room10 c; omega⟩
private theorem inj (c : Nat) (i j : Fin 10) (h : slot c i = slot c j) : i=j :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The caller supplies row then output index; the simulator puts its
output countdown before its nine decider registers. -/
private def swap (i : Fin 10) := if i=0 then 1 else if i=1 then 0 else i
private def place (c : Nat) (i : Fin 10) := slot c (swap i)

private theorem place_inj (c : Nat) (i j : Fin 10) (eq : place c i=place c j) : i=j := by
  have inv (a : Fin 10) : swap (swap a)=a := by
    by_cases h : a=0 <;> by_cases k : a=1 <;> simp [swap,h,k]
  exact (inv i).symm.trans ((congrArg swap (inj c _ _ eq)).trans (inv j))

private def pair (s : Data (S c)) (x y : Nat) := (s.write (slot c 0) x).write (slot c 1) y
private def triple (s : Data (S c)) (x y k : Nat) := (pair s x y).write (slot c 2) k

private theorem slot_ne (c : Nat) {i j : Fin 10} (h : i≠j) : slot c i ≠ slot c j := fun e => h (inj c _ _ e)

private theorem triple_regs (s : Data (S c)) (free : s.Free (base c)) (x y k : Nat) (i : Fin 10) :
    (triple s x y k).regs (slot c i) = if i=2 then k else if i=1 then y else if i=0 then x else 0 := by
  by_cases a : i=2
  · simp [a,triple,Data.write]
  by_cases b : i=1
  · simp [b,triple,pair,Data.write,put,slot_ne c (show (1 : Fin 10) ≠ 2 by decide)]
  by_cases e : i=0
  · simp [e,triple,pair,Data.write,put,slot_ne c (show (0 : Fin 10) ≠ 2 by decide),slot_ne c (show (0 : Fin 10) ≠ 1 by decide)]
  simp [triple,pair,Data.write,put,a,b,e,slot_ne c a,slot_ne c b,slot_ne c e,free (slot c i) (Nat.le_add_right ..)]

private theorem triple_overlay (s : Data (S c)) (free : s.Free (base c)) (x y k : Nat) :
    s.overlay (place c) ((Assign.store (frame s.input x k 0 0)).push y) = triple s x y k := by
  apply overlay_eq (place_inj c) _ _ _ rfl
  · refine Fin.cases ?_ (fun i => ?_)
    · change y = (triple s x y k).regs (slot c 1)
      rw [triple_regs s free]; rfl
    · change (Assign.store (frame s.input x k 0 0)).regs i = (triple s x y k).regs (slot c (swap i.succ))
      rw [TapeDecider.input_registers,triple_regs s free]
      by_cases a : i=0
      · subst i; rfl
      by_cases b : i=1
      · subst i; rfl
      have ne1 : i.succ ≠ 1 := fun h => a (Fin.ext (by have := congrArg Fin.val h; change i.val+1=1 at this; omega))
      have ne2 : i.succ ≠ 2 := fun h => b (Fin.ext (by have := congrArg Fin.val h; change i.val+1=2 at this; omega))
      simp [swap,Fin.succ_ne_zero,ne1,ne2,show i.val≠0 from fun e => a (Fin.ext e),show i.val≠1 from fun e => b (Fin.ext e)]
  · intro j outside
    have a : j ≠ slot c 0 := Ne.symm (outside 1)
    have b : j ≠ slot c 1 := Ne.symm (outside 0)
    have e : j ≠ slot c 2 := Ne.symm (outside 2)
    simp [triple,pair,Data.write,put,a,b,e]

private theorem result_store (s : Data (S c)) (free : s.Free (base c)) (v : Nat) :
    triple s v 0 0 = s.write (slot c 0) v := by
  apply Data.eq_regs
  · rfl
  intro i
  by_cases b : i=slot c 1
  · subst i
    simp [triple,pair,Data.write,put,slot_ne c (show (1 : Fin 10) ≠ 2 by decide),slot_ne c (show (1 : Fin 10) ≠ 0 by decide),
      free (slot c 1) (Nat.le_add_right ..)]
  by_cases e : i=slot c 2
  · subst i
    simp [triple,Data.write,put,slot_ne c (show (2 : Fin 10) ≠ 0 by decide),free (slot c 2) (Nat.le_add_right ..)]
  simp [triple,pair,Data.write,put,b,e]

private def copyWidth (c : Nat) : Block (S c) :=
  expression (.input .width) (fun _ => addr c 6 .width) (base c+2) (by change base c+2+4 ≤ S c; have := room10 c; omega)

def tapeQuery (c : Nat) (δ : Transducer Q) (entry : Fin Q) : Block (S c) :=
  (copyWidth c).seq ((TapeDecider.outputQuery δ entry).rename (place c))

/-- Executable query for an arbitrary output string. The width of that string
does not enter the code or the simulator's workspace bound. -/
theorem tapeQuery_run (δ : Transducer Q) (entry : Fin Q) (F : Word k → List Bool)
    (computes : ∀ w, Emits δ space entry (wordTape w) (F w))
    (cap : 3^space ≤ M) (labels : Q*3 ≤ M) (three : 3 ≤ M) :
    AnswersAt (tapeQuery c δ entry) (fun x j => (F (BinaryWord.bits k x))[j]?.getD false)
      (base c) M (room c 6) (BitContext c 6 k m) := by
  intro s x y ctx ok free hx hy
  change Exec M _ (pair s x y) [] (s.write (slot c 0) _)
  have wlow : (addr c 6 .width).val < base c := by
    have bound := (Width.widthReg (R := slots c)).isLt
    change _ < core c at bound
    change Width.widthReg.val < core c+4; omega
  have notSlot (i) : addr c 6 .width ≠ slot c i := by
    intro e; have eq := congrArg Fin.val e; change _ = base c+i.val at eq; omega
  have read : (pair s x y).regs (addr c 6 .width)=k := by simp [pair,Data.write,put,notSlot,ctx.1]
  have avail : (pair s x y).Free (base c+2) := by
    intro i hi
    have ne0 : i≠slot c 0 := by intro e; subst i; change base c+2 ≤ base c+0 at hi; omega
    have ne1 : i≠slot c 1 := by intro e; subst i; change base c+2 ≤ base c+1 at hi; omega
    simp [pair,Data.write,put,ne0,ne1,free i (by omega)]
  have hk : k ≤ M := ctx.1 ▸ ok (addr c 6 .width)
  have prep : Exec M (copyWidth c) (pair s x y) [] (triple s x y k) :=
    expression_run (.input .width) (fun _ => addr c 6 .width) (base c+2) _ _
      (write_fits (write_fits ok hx) hy) (fun _ => Nat.lt_trans wlow (by omega)) (fun _ => read) avail hk
  have sim := TapeDecider.outputQuery_run δ (computes (BinaryWord.bits k x)) s.input hx hk hy cap labels three
  have linked := sim.rename (place c) (place_inj c) s ok
  rw [triple_overlay s free,triple_overlay s free,result_store s free] at linked
  exact .seq prep linked

private theorem resource_bounds (c n m L Q : Nat) :
    let k := (n^c).log2
    let M := ceiling c n m (2*L+3*Q+3)
    3^(L*(k+1)) ≤ M ∧ Q*3 ≤ M ∧ 3 ≤ M := by
  let k := (n^c).log2
  let slack := 2*L+3*Q+3
  have clk : k+1 ≤ clockBits k m := by unfold clockBits; omega
  have fac : slack ≤ factor slack := by unfold factor; omega
  have exp : (k+1)*(2*L) ≤ clockBits k m * factor slack :=
    Nat.mul_le_mul clk (by dsimp [slack] at *; omega)
  have large : 3^(L*(k+1)) ≤ 2^(clockBits k m * factor slack) := calc
    _ ≤ (2^2)^(L*(k+1)) := Nat.pow_le_pow_left (by decide) _
    _ = 2^((k+1)*(2*L)) := by rw [← Nat.pow_mul]; congr 1; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp
  have pad := Nat.le_trans fac (Nat.le_mul_of_pos_left (factor slack) (by omega : 0 < clockBits k m))
  have upper := Nat.le_of_lt (Nat.lt_two_pow_self (n := clockBits k m*factor slack))
  change _ ≤ max _ (2^(clockBits k m * factor slack)) ∧ _ ≤ max _ (2^(clockBits k m * factor slack)) ∧ _ ≤ max _ (2^(clockBits k m * factor slack))
  change 2*L+3*Q+3 ≤ clockBits k m*factor slack at pad
  exact ⟨Nat.le_trans large (Nat.le_max_right ..), Nat.le_trans (by omega : Q*3 ≤ 2^(clockBits k m*factor slack)) (Nat.le_max_right ..),
    Nat.le_trans (by omega : 3 ≤ 2^(clockBits k m*factor slack)) (Nat.le_max_right ..)⟩

/-- A single finite machine, chosen before the unary input length, produces
the circuit. The function hypothesis is a finite transducer computing F
on one two-way tape within L*(k+1) cells. -/
theorem linear_space_generator (c m L : Nat) (δ : Transducer Q) (entry : Fin Q)
    (F : (k : Nat) → Word k → Word m)
    (computes : ∀ k (w : Word k), Emits δ (L*(k+1)) entry (wordTape w) (List.ofFn (F k w))) :
    ∃ A : Nat, ∀ xs : List Unit, Generates (writer c 6 m (tapeQuery c δ entry)) xs
      (A*(xs.length.log2+(m+1).log2+1)) (F ((xs.length^c).log2)) := by
  let bit := fun (k x j : Nat) => (List.ofFn (F k (BinaryWord.bits k x)))[j]?.getD false
  apply fixed_exponent_generator c m 6 (2*L+3*Q+3) _ F bit
  · intro n
    obtain ⟨a,b,d⟩ := resource_bounds c n m L Q
    exact tapeQuery_run δ entry _ (computes _) a b d
  · intro k r j
    simp [bit,row,j.isLt]

/-- Read the paper's positive-length gate bound off the actual serialized
circuit produced by the executable machine. At zero length the exact
integer-width formula above still applies. -/
theorem linear_space_size (c m L : Nat) (δ : Transducer Q) (entry : Fin Q)
    (F : (k : Nat) → Word k → Word m)
    (computes : ∀ k (w : Word k), Emits δ (L*(k+1)) entry (wordTape w) (List.ofFn (F k w)))
    (xs : List Unit) (positive : 0 < xs.length) :
    let k := (xs.length^c).log2
    ∃ (C : Circuit k m) (fuel : Nat), execute (writer c 6 m (tapeQuery c δ entry)) xs fuel =
      some (Serialization.serialize C) ∧ (∀ w, C.eval w = F k w) ∧
      C.size ≤ k+xs.length^c+m ∧ C.DepthAtMost 3 := by
  obtain ⟨_,allRuns⟩ := linear_space_generator c m L δ entry F computes
  obtain ⟨C,fuel,run,sem,size,depth⟩ := (allRuns xs).executable
  have rows := Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos positive (n := c)))
  exact ⟨C,fuel,run,sem,by omega,depth⟩

#print axioms linear_space_size
#print axioms tapeQuery_run
#print axioms linear_space_generator
end SharedDNF.UniformDNF.Controller.CounterMachine.Generator
