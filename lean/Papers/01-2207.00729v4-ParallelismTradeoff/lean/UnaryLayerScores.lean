import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryDimensions

/-! A score gate in any head following a fixed architecture prefix, with
dimension initialization and global address resolution in one tape run. -/
namespace Threshold.Layout.Dimensions
open SharedDNF (Word)
open SharedDNF.Transformer (Layer)
open LocalLookup (Answers)
open SharedDNF.AttentionHead (Arithmetic)
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (WidthRule ScoreNet)
open FloatAccumulator (width)

def port32 (a : Nat) (i : Fin 32) := Assign.reg (low a i)

/-- Remove the preceding prefix, then divide the remaining gate offset
by the number of gates per head. Quotient and remainder are the two
registers consumed by the existing head reader. -/
def locate : Assign.Code 27 := [
  Assign.Code.assign (.arith .minus) 13 (.reg 13) (.reg 2),
  Assign.Code.assign (.arith .quotient) 12 (.reg 13) (.reg 14),
  Assign.Code.assign (.arith .remainder) 13 (.reg 13) (.reg 14)].foldr .seq .skip

private theorem locate_run (n p next i span g wanted : Nat) (inside : g<span)
    (address : next+i*span+g ≤ M) (spanFit : span ≤ M)
    (small : (ScoreWires.headInput [] n p next i span g wanted).Fits M) :
    Exec M locate.block (Assign.store (ScoreWires.headInput [] n p next 0 span (next+i*span+g) wanted)) []
      (Assign.store (ScoreWires.headInput [] n p next i span g wanted)) := by
  let target := ScoreWires.headInput [] n p next i span g wanted
  let d := ScoreWires.headInput [] n p next 0 span (next+i*span+g) wanted
  have zero : (target.write 12 0).write 13 (next+i*span+g) = d := by
    refine Data.eq_regs rfl ?_
    iterate 27
      refine Fin.cases (by rfl) ?_
    exact fun j => j.elim0
  have fit := zero ▸ write_fits (i := 13) (write_fits (i := 12) small (Nat.zero_le _)) address
  have first : d.regs 13=next+i*span+g := rfl
  have base : d.regs 2=next := rfl
  have step : d.regs 14=span := rfl
  have delta : next+i*span+g-next=i*span+g := by omega
  have pos : 0<span := by omega
  have quot : (i*span+g)/span=i := by rw [Nat.mul_comm i,Nat.mul_add_div pos,Nat.div_eq_of_lt inside,Nat.add_zero]
  have rem : (i*span+g)%span=g := by rw [Nat.mul_comm i,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt inside]
  have indexFit : i ≤ M := small 12
  have exec := (locate.run d fit (by
    simp +decide [locate,List.foldr,Assign.Code.Safe,Assign.Code.eval,Assign.Operation.value,
      SharedDNF.UniformDNF.Controller.Op.apply,Assign.Operand.val,LookupWires.reg_write,first,base,step,delta,quot,rem]
    omega)).1
  have post : locate.eval d = target := by
    simp only [locate,List.foldr,Assign.Code.eval]
    change ((d.write 13 _).write 12 _).write 13 _ = target
    simp +decide only [Assign.Operation.value,Assign.Operand.val,SharedDNF.UniformDNF.Controller.Op.apply,
      LookupWires.reg_write,first,base,step,ite_eq_left,ite_false]
    change ((d.write 13 (next+i*span+g-next)).write 12 ((next+i*span+g-next)/span)).write 13
      ((next+i*span+g-next)%span) = target
    rw [delta,quot,rem]
    refine Data.eq_regs rfl ?_
    iterate 27
      refine Fin.cases (by rfl) ?_
    exact fun j => j.elim0
  rw [post] at exec
  exact exec

/-- Each head has its own finite score transducer and entry state. -/
structure ScoreMachine where
  states : Nat
  step : LocalLookup.Program states
  entry : Fin states

def dispatch (slot : Fin R) : {h : Nat} → (Fin h → Block R) → Block R
  | 0, _ => .skip
  | _+1, f => .branch (.dec slot) (dispatch slot (fun i => f i.succ)) (f 0)

theorem dispatch_run (slot : Fin R) (f : Fin h → Block R) (i : Fin h) (d : Data R)
    (empty : d.regs slot=0) (idx : i.val ≤ M) (run : Exec M (f i) d ts out) :
    Exec M (dispatch slot f) (d.write slot i.val) ts out := by
  induction h with
  | zero => exact i.elim0
  | succ h ih =>
    revert idx run
    refine Fin.cases (fun _ run => ?_) (fun j idx run => ?_) i
    · change Exec M (.branch _ _ _) (d.write slot 0) ts out
      rw [← empty,write_current]
      exact .no (by simp [Probe.take,empty]) run
    · have rest := ih (fun j => f j.succ) j (Nat.le_trans (Nat.le_succ _) idx) run
      have take : (Probe.dec slot).take (d.write slot j.succ.val)=some (d.write slot j.val) := by
        simp [Probe.take,Data.write,Fin.val_succ]
      exact .yes (write_fits run.start idx) take rest

def selectMachine (bank : Fin K → ScoreMachine) : Block 32 :=
  (Assign.set (15 : Fin 27) (.reg 12)).block.seq
    (dispatch (Assign.reg (15 : Fin 27)) (fun j => ScoreWires.headReader (bank j).step (bank j).entry))

private theorem select_run (bank : Fin K → ScoreMachine) (i : Fin K) (d : Data 27)
    (index : d.regs 12=i.val) (empty : d.regs 15=0)
    (scan : Exec M (ScoreWires.headReader (bank i).step (bank i).entry) (Assign.store d) [] out) :
    Exec M (selectMachine bank) (Assign.store d) [] out := by
  have fit : d.Fits M := fun j => (Assign.store_reg ..) ▸ scan.start (Assign.reg j)
  have cap : i.val ≤ M := index ▸ fit 12
  have copy := ((Assign.set (15 : Fin 27) (.reg 12)).run d fit (by exact ⟨fit 12,Nat.zero_le _,fit 12⟩)).1
  change Exec M _ _ [] (Assign.store (d.write 15 (d.regs 12+0))) at copy
  rw [index,Nat.add_zero i.val,Assign.store_write] at copy
  exact .seq copy (dispatch_run _ _ i _ ((Assign.store_reg ..).trans empty) cap scan)

def readHead (r : WidthRule) (k : Nat) (hs : List Nat) (bank : Fin K → ScoreMachine) :=
  (setup r k hs).seq ((locate.block.seq (selectMachine bank)).rename (port32 (scratch r k hs)))

def results (out : Data (dimensionRegisters a+5)) : Data 32 := ⟨out.input,fun i => out.regs (port32 a i)⟩

theorem req_fits (xs : List Unit) (hi : i ≤ M) (hg : g ≤ M) (hw : wanted ≤ M) :
    (request xs i g wanted).Fits M := by
  iterate 32
    refine Fin.cases (by first | exact Nat.zero_le _ | exact hi | exact hg | exact hw) ?_
  exact fun t => t.elim0

theorem enter_reader {d : Data (dimensionRegisters a)}
    (init : Exec M b initial [] (Assign.store d)) (ready : lowView d=arg) (scan : Exec M sub arg [] out) :
    ∃ z, Exec M (b.seq (sub.rename (port32 a))) initial [] z ∧ results z = out := by
  let big := Assign.store d
  let f := port32 a
  have inj (i j : Fin 32) (eq : f i=f j) : i=j := Fin.ext (congrArg (fun z : Fin (dimensionRegisters a+5) => z.val) eq)
  have install : big.overlay f arg=big := by
    apply overlay_eq inj _ _ _ (congrArg Data.input ready).symm
    · intro j
      exact (congrArg (fun w : Data 32 => w.regs j) ready.symm).trans (Assign.store_reg d (low a j)).symm
    · intro _ _; rfl
  have moved := scan.rename f inj big init.finish
  rw [install] at moved
  exact ⟨_,.seq init moved,Data.eq_regs rfl (fun j => overlay_at inj big out j)⟩

theorem score_body_run (r : WidthRule) (k : Nat) (hs : List Nat) (xs : List Unit)
    (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
    (ls : List (Layer (r.bits xs.length))) (profile : ls.map Layer.heads=hs)
    (layer : Layer (r.bits xs.length)) (i : Fin layer.heads) (machines : Fin K → ScoreMachine) (heads : layer.heads ≤ K)
    (computes : ∀ w, Answers (machines (i.castLE heads)).step space (machines (i.castLE heads)).entry w
      (List.ofFn (SharedDNF.AttentionScores.lookup (layer.score i) w)))
    (g : Fin (ScoreNet xs.length (layer.score i)).size) (wanted : Nat)
    (bank : let n := xs.length; let p := width (r.bits n)
      (LookupWires.Arguments.mk (n*n) (p+p) p ((prefixEnd r k hs).value (fields n)+i.val*(headSize r).value (fields n))
        g.val wanted).bound ≤ M)
    (hi : i.val ≤ M) (span : (headSize r).value (fields xs.length) ≤ M)
    (address : (prefixEnd r k hs).value (fields xs.length)+i.val*(headSize r).value (fields xs.length)+g.val ≤ M)
    (stackFit : 3^space ≤ M) (labels : ((machines (i.castLE heads)).states+2)*3 ≤ M) :
    let n := xs.length
    let C := SharedDNF.Transformer.circuit n φ op ls
    let base := n*k+1
    let start := base+C.size+i.val*ScoreWires.headSpan n (r.bits n)
    ∃ t : Fin (C.seq (layer.circuit n op)).size, base+t.val=start+g.val ∧
      ∃ out, Exec M (locate.block.seq (selectMachine machines))
        (Assign.store (ScoreWires.headInput [] n (width (r.bits n)) (base+C.size) 0
          (ScoreWires.headSpan n (r.bits n)) (start+g.val) wanted)) [] out ∧
        ScoreWires.Result out (netRow (C.seq (layer.circuit n op)) t) wanted := by
  subst hs
  let n := xs.length
  let next := n*k+1+ScoreWires.prefixSize k n (r.bits n) (ls.map Layer.heads)
  let stride := ScoreWires.headSpan n (r.bits n)
  rw [prefix_value,head_value] at address
  dsimp only at bank
  rw [head_value,prefix_value] at bank
  rw [head_value] at span
  let h := i.castLE heads
  obtain ⟨t,num,out,scan,result⟩ := ScoreWires.select_head_exec φ op ls layer i (machines h).step (machines h).entry computes g wanted []
    (n*k+1) Fin.val bank hi span stackFit labels
  have gate := g.isLt
  have size := (Net.ofDNF_size _).trans (SharedDNF.AttentionScores.circuit_size n (layer.score i))
  change (ScoreNet n (layer.score i)).size=_ at size
  have inside : g.val<stride := by
    change g.val < (ScoreNet n (layer.score i)).size at gate
    have lim := Nat.lt_of_lt_of_eq gate size
    dsimp only [stride,ScoreWires.headSpan,n] at lim ⊢; omega
  have tfit : (ScoreWires.headInput [] n (width (r.bits n)) next i.val stride g.val wanted).Fits M :=
    fun j => (Assign.store_reg ..) ▸ scan.start (Assign.reg j)
  have decode := locate_run _ _ _ _ _ _ _ inside address span tfit
  have selected := select_run machines h _ rfl rfl scan
  dsimp only
  rw [ScoreWires.prefix_size]
  exact ⟨t,num,out,.seq decode selected,result⟩

/-- Polynomial counter budget for setup, addresses, and the simulated
linear-space score transducer. Powers here have fixed exponents. -/
private def readBound (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q : Nat) : Formula :=
  let n : Formula := .var .length
  let p := stateWidth r
  let bits := p+p
  let count := (rows r).pow 2
  let copies := n*n
  let origin := prefixEnd r k hs + .lit K * headSize r
  let slot := 1+bits+count
  let bank := origin + copies*bits + copies*count + copies*p + copies + bits + p + slot + 2
  bank + headSize r + .lit K + (2*count).pow (2*L) + .lit ((Q+2)*3)

def scoreBudget (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q n : Nat) :=
  dimensionsBound r k hs n + (readBound r k hs K L Q).bound (n+1)

theorem scoreBudget_poly (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q : Nat) :
    Polynomial (scoreBudget r k hs K L Q) :=
  .plus (dimensions_poly ..) ((readBound ..).bound_poly (.plus .variable (.constant 1)))

private theorem read_bound_value (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q n : Nat) :
    let p := width (r.bits n)
    let bits := p+p
    let count := 2^bits
    let origin := n*k+1+ScoreWires.prefixSize k n (r.bits n) hs+K*ScoreWires.headSpan n (r.bits n)
    let slot := 1+bits+count
    let bank := origin + n*n*bits + n*n*count + n*n*p + n*n + bits + p + slot + 2
    bank + ScoreWires.headSpan n (r.bits n) + K + (2*count)^(2*L) + (Q+2)*3 ≤ scoreBudget r k hs K L Q n := by
  have inputs (i : Field) : fields n i ≤ n+1 := by
    cases i with
    | length => exact Nat.le_succ _
    | logarithm => exact Nat.le_succ_of_le (Nat.log2_le_self _)
    | power => cases n with
      | zero => simp [fields]
      | succ _ => exact Nat.le_succ_of_le (Nat.log2_self_le (Nat.succ_ne_zero _))
  have bound := Nat.le_trans ((readBound r k hs K L Q).value_le inputs)
    (Nat.le_add_left _ (dimensionsBound r k hs n))
  simp only [readBound,Shape.value_add,Shape.value_mul,Shape.value_pow,Shape.value_lit,
    stateWidth_value,rows_value,head_value,prefix_value,Shape.value_var,fields] at bound
  have square : (2^width (r.bits n))^2=2^(width (r.bits n)+width (r.bits n)) := by
    rw [← Nat.pow_mul,Nat.mul_two]
  rw [square] at bound
  exact bound

/-- Counter execution of the selected head reader once the containing layer
and its base address have been computed. -/
theorem bounded_score_body (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q : Nat) :
    ∀ (machines : Fin K → ScoreMachine) (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (ls : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (i : Fin layer.heads)
      (g : Fin (ScoreNet xs.length (layer.score i)).size) (wanted : Nat),
      ls.map Layer.heads=hs → (heads : layer.heads ≤ K) → (∀ j, (machines j).states ≤ Q) →
      wanted ≤ lookupArity (width (r.bits xs.length)+width (r.bits xs.length)) →
      (∀ (j : Fin layer.heads) w, Answers (machines (j.castLE heads)).step (L*((width (r.bits xs.length)+width (r.bits xs.length))+1))
        (machines (j.castLE heads)).entry w (List.ofFn (SharedDNF.AttentionScores.lookup (layer.score j) w))) →
      let n := xs.length
      let C := SharedDNF.Transformer.circuit n φ op ls
      let base := n*k+1
      let address := base+C.size+i.val*ScoreWires.headSpan n (r.bits n)+g.val
      ∃ t : Fin (C.seq (layer.circuit n op)).size, base+t.val=address ∧
        ∃ out, Exec (scoreBudget r k hs K L Q n) (locate.block.seq (selectMachine machines))
          (Assign.store (ScoreWires.headInput [] n (width (r.bits n)) (base+C.size) 0
            (ScoreWires.headSpan n (r.bits n)) address wanted)) [] out ∧
          ScoreWires.Result out (netRow (C.seq (layer.circuit n op)) t) wanted := by
  intro machines xs φ op ls layer i g wanted profile heads states ord computes
  let n := xs.length
  let p := width (r.bits n)
  let M := scoreBudget r k hs K L Q n
  have bound := read_bound_value r k hs K L Q n
  dsimp only at bound
  change _ ≤ M at bound
  change wanted ≤ max 1 (max (p+p) (2^(p+p))) at ord
  have ig : i.val ≤ K := Nat.le_trans (Nat.le_of_lt i.isLt) heads
  have headBase := Nat.mul_le_mul_right (ScoreWires.headSpan n (r.bits n)) ig
  have gate := g.isLt
  change g.val < (0+n*n*(p+p))+(n*n*2^(p+p)+n*n*p) at gate
  have stacks : 3^(L*(p+p+1)) ≤ (2*2^(p+p))^(2*L) := calc
    _ ≤ (2^2)^(L*(p+p+1)) := Nat.pow_le_pow_left (by decide) _
    _ = (2*2^(p+p))^(2*L) := by
      rw [Nat.mul_comm 2 (2^(p+p)),← Nat.pow_succ,← Nat.pow_mul,← Nat.pow_mul]
      congr 1; rw [Nat.mul_comm (p+p+1),Nat.mul_assoc]
  change _ + _ + K + (2*2^(p+p))^(2*L) + (Q+2)*3 ≤ M at bound
  have pos := Nat.two_pow_pos (p+p)
  have sourcePos : 0<(2*2^(p+p))^(2*L) := Nat.pow_pos (by omega)
  have slot := Nat.le_of_lt (Nat.lt_two_pow_self (n := p+p))
  rw [Nat.max_eq_right slot,Nat.max_eq_right pos] at ord
  dsimp only [M,p,n] at pos sourcePos slot bound headBase gate ord stacks
  have finite := states (i.castLE heads)
  exact score_body_run r k hs xs φ op ls profile layer i machines heads (computes i) g wanted
    (by dsimp only [LookupWires.Arguments.bound]; rw [prefix_value,head_value]; omega)
    (by omega) (by rw [head_value]; omega) (by rw [head_value,prefix_value]; omega) (by exact Nat.le_trans stacks (by omega)) (by omega)

/-- From unary n and a binary absolute gate address and slot, read the score gate of
any head after the specified layer profile. There are no preset dimension
registers. One machine and workspace coefficient work for every length. -/
theorem unary_layer_scores (r : WidthRule) (k : Nat) (hs : List Nat) (K L Q : Nat) :
    ∃ A, ∀ (machines : Fin K → ScoreMachine) (xs : List Unit)
      (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (ls : List (Layer (r.bits xs.length))) (layer : Layer (r.bits xs.length)) (i : Fin layer.heads)
      (g : Fin (ScoreNet xs.length (layer.score i)).size) (wanted : Nat),
      ls.map Layer.heads=hs → (heads : layer.heads ≤ K) → (∀ j, (machines j).states ≤ Q) →
      wanted ≤ lookupArity (width (r.bits xs.length)+width (r.bits xs.length)) →
      (∀ (j : Fin layer.heads) w, Answers (machines (j.castLE heads)).step (L*((width (r.bits xs.length)+width (r.bits xs.length))+1))
        (machines (j.castLE heads)).entry w (List.ofFn (SharedDNF.AttentionScores.lookup (layer.score j) w))) →
      let n := xs.length
      let C := SharedDNF.Transformer.circuit n φ op ls
      let b := readHead r k hs machines
      let pc := (b.table Fin.succ 0).entry
      let address := n*k+1+C.size+i.val*ScoreWires.headSpan n (r.bits n)+g.val
      let initial := Assign.store (seed (scratch r k hs) (request xs 0 address wanted))
      ∃ t : Fin (C.seq (layer.circuit n op)).size,
        t.val=C.size+i.val*ScoreWires.headSpan n (r.bits n)+g.val ∧
        ∃ out, Steps (physicalStep b.tableProgram) (Within (A*(n.log2+2)+2))
            (encode (initial.atPC pc)) [] (encode (out.atPC 0)) ∧
          physicalStep b.tableProgram (encode (out.atPC 0)) = none ∧
          ScoreWires.Result (results out) (netRow (C.seq (layer.circuit n op)) t) wanted := by
  obtain ⟨A,poly⟩ := (scoreBudget_poly r k hs K L Q).log_bound
  refine ⟨A,?_⟩
  intro machines xs φ op ls layer i g wanted profile heads states ord computes
  let n := xs.length
  let C := SharedDNF.Transformer.circuit n φ op ls
  let address := n*k+1+C.size+i.val*ScoreWires.headSpan n (r.bits n)+g.val
  obtain ⟨t,num,z,body,fields⟩ := bounded_score_body r k hs K L Q machines xs φ op ls layer i g wanted profile heads states ord computes
  have req := req_fits xs (Nat.zero_le _) (show address ≤ _ from body.start (13 : Fin 32)) (show wanted ≤ _ from body.start (8 : Fin 32))
  obtain ⟨d,init,ready⟩ := setup_run r k hs xs 0 address wanted req (Nat.le_add_right _ _)
  have size : C.size = ScoreWires.prefixSize k n (r.bits n) hs := by rw [←profile,←ScoreWires.prefix_size φ op]
  rw [←size] at ready
  obtain ⟨out,run,projection⟩ := enter_reader init ready body
  obtain ⟨path,halt⟩ := compiled_run run
  have cells := poly n
  refine ⟨t,by omega,out,?_,?_,projection ▸ fields⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right cells 2))
  · rw [tableProgram_eq]; exact halt

#print axioms unary_layer_scores
end Threshold.Layout.Dimensions
