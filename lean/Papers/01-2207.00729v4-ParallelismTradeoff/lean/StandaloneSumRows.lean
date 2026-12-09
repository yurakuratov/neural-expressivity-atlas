import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.StandaloneSum

namespace Threshold.Layout.StandaloneSum
open SharedDNF (Word)
open SharedDNF.Embedding (offset)
open FloatAccumulator (width)
open Dimensions (fields Formula ScoreMachine)
open ScoreWires (WidthRule)
open SharedDNF.UniformDNF.Controller.CounterMachine

private def matrices (n p : Nat) := n*(n*p)
def copyStart (n p : Nat) := origin n p-matrices n p

def leadingRow (s n inputs addr : Nat) : Row :=
  if n=0 then
    let b := addr-(inputs+1)
    let val := (BinaryWord.value (emptyBit s)).testBit b
    ⟨.atLeast,if val then 0 else 1,0,Fin.elim0⟩
  else if addr<copyStart n (width s) then ⟨.atLeast,0,0,Fin.elim0⟩
  else
    let bit := (addr-copyStart n (width s))%(n*width s)
    if bit<inputs then ⟨.atLeast,1,1,fun _ => bit⟩ else ⟨.atLeast,1,0,Fin.elim0⟩

private theorem copy_row (k p : Nat) (i : Fin (n*(n*p))) :
    Row.ofGate (copyGate k p i) Fin.val =
      if (offset i).val<k*p then ⟨.atLeast,1,1,fun _ => (offset i).val⟩ else ⟨.atLeast,1,0,Fin.elim0⟩ := by
  unfold copyGate
  split
  · refine Row.eq_of_fields ?_ ?_ ?_ ?_ <;> try rfl
    intro u _ _; exact Fin.cases rfl (fun v => v.elim0) u
  · refine Row.eq_of_fields ?_ ?_ ?_ ?_ <;> try rfl
    intro u; exact u.elim0

private theorem empty_row (b : Bool) (wire : Fin k → Nat) :
    Row.ofGate (if b then Gate.andGate [] else Gate.orGate []) wire =
      ⟨.atLeast,if b then 0 else 1,0,Fin.elim0⟩ := by
  cases b <;> refine Row.eq_of_fields ?_ ?_ ?_ ?_ <;> first | rfl | intro j; exact j.elim0

/-- Each physical address is either a directly generated input/constant
gate or an unchanged arithmetic row at its original absolute address. -/
theorem classify (n k s : Nat) (hk : k≤n) (u : Fin (circuit n k s).size) :
    let p := width s
    let addr := k*p+1+u.val
    let net := circuit n k s
    ( (n=0 ∨ addr<origin n p) ∧ netRow net u=leadingRow s n (k*p) addr ) ∨
      (0<n ∧ ∃ g : Fin (SumBank.Bank n s).size, addr=origin n p+g.val ∧
        netRow net u=row (SumBank.Bank n s) (origin n p) (fun j => copyStart n p+j.val) g) := by
  dsimp only
  by_cases pos : 0<n
  · revert u; rw [circuit,dite_eq_left pos]; intro u
    let p := width s
    let pad := filler n k p
    let matrix := matrices n p
    let bank := SumBank.Bank n s
    let start := k*p+1
    have ends : start+(pad+matrix)=origin n p := by
      simpa only [start,pad,matrix,matrices,Nat.add_assoc] using aligned (p := p) hk
    have copies : copyStart n p=start+pad := by unfold copyStart; change _-matrix=_; omega
    let f : Fin matrix → Nat := fun j => copyStart n p+j.val
    have wire : output (inputBank n k p) start Fin.val=f := by
      funext i
      simp only [inputBank,output,Function.comp_apply,Net.size,Fin.addCases_right]
      exact congrArg (·+i.val) copies.symm
    have actual (j : Fin (pad+matrix+bank.size)) :
        netRow (positive n k s pos) (Fin.castAdd 0 j)=
          row ((inputBank n k p).seq bank) start Fin.val j := Fin.addCases_left (motive := fun _ => Row) (left := row ((inputBank n k p).seq bank) start Fin.val) (right := fun v : Fin 0 => v.elim0) j
    refine Fin.addCases (m := pad+matrix+bank.size) (n := 0) (fun j => ?_) (fun j => j.elim0) u
    rw [actual]
    refine Fin.addCases (m := pad+matrix) (n := bank.size) (fun i => ?_) (fun g => ?_) j
    · rw [show row ((inputBank n k p).seq bank) start Fin.val (Fin.castAdd bank.size i)=
           row (inputBank n k p) start Fin.val i from Fin.addCases_left ..]
      have early : start+i.val<origin n p := by rw [←ends]; exact Nat.add_lt_add_left i.isLt _
      left; refine ⟨.inr early,?_⟩
      change row (inputBank n k p) start Fin.val i=leadingRow s n (k*p) (start+i.val)
      let leftRow := fun _ : Fin pad => Row.ofGate (Gate.andGate []) (Fin.val : Fin (k*p) → Nat)
      let rightRow := fun j : Fin matrix => Row.ofGate (copyGate k p j) Fin.val
      have enter : row (inputBank n k p) start Fin.val i=Fin.addCases (motive := fun _ => Row) leftRow rightRow i :=
        Fin.addCases_left (motive := fun _ => Row) (i := i) (n := 0)
          (left := Fin.addCases (motive := fun _ => Row) leftRow rightRow) (right := fun z : Fin 0 => z.elim0)
      rw [enter]
      refine Fin.addCases (m := pad) (n := matrix) (fun b => ?_) (fun c => ?_) i
      · have lt : start+b.val<copyStart n (width s) := by rw [←show p=width s from rfl,copies]; exact Nat.add_lt_add_left b.isLt _
        rw [Fin.addCases_left]
        simp only [Fin.val_castAdd,leadingRow,ite_eq_right (Nat.ne_of_gt pos),ite_eq_left lt]
        exact empty_row true _
      · have addr : start+(pad+c.val)=copyStart n (width s)+c.val := by change _=copyStart n p+_; rw [copies]; omega
        rw [Fin.addCases_right]
        simp only [Fin.val_natAdd,leadingRow,ite_eq_right (Nat.ne_of_gt pos),addr,
          ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),Nat.add_sub_cancel_left]
        exact copy_row k p c
    · right; refine ⟨pos,g,?_,?_⟩
      · change start+(pad+matrix+g.val)=origin n p+g.val; omega
      · have atRow := Fin.addCases_right (motive := fun _ => Row) (i := g) (left := row (inputBank n k p) start Fin.val)
          (right := row bank (start+(pad+matrix)) (output (inputBank n k p) start Fin.val))
        exact atRow.trans (by rw [ends,wire]; rfl)
  · have z : n=0 := by omega
    subst n
    revert u; rw [circuit,dite_eq_right (Nat.lt_irrefl 0)]; intro u
    left; refine ⟨.inl rfl,?_⟩
    simp only [leadingRow,Nat.add_sub_cancel_left,netRow,row]
    have bit := congrFun (BinaryWord.bits_value (emptyBit s)) u
    change (BinaryWord.value (emptyBit s)).testBit u.val=emptyBit s u at bit
    rw [bit]; exact empty_row (emptyBit s u) Fin.val

def idle : ScoreMachine := ⟨1,.tape (fun _ _ => .halt),0⟩
abbrev arithmeticScratch (r : WidthRule) := LocalBanks.readerScratch r 0 [1]
def arithmeticReader (r : WidthRule) := LocalBanks.savedReader r 0 [1] idle (fun _ => idle)

/-- The original arithmetic machine runs on this segment without any
assumptions about local transformer functions. -/
theorem arithmetic_reads (r : WidthRule) :
    ∃ P, Polynomial P ∧ ∀ n (g : Fin (SumBank.Bank n (r.bits n)).size) wanted,
      let p := width (r.bits n)
      let addr := origin n p+g.val
      let gate := row (SumBank.Bank n (r.bits n)) (origin n p) (fun j => copyStart n p+j.val) g
      wanted≤gate.arity → ∃ out,
        Exec (P n) (arithmeticReader r) (SavedGateCall.seed (arithmeticScratch r) n addr wanted []) [] ((Assign.store out).push 0) ∧
        out.input=[] ∧ ScoreWires.Result (Dimensions.lowView out) gate wanted := by
  obtain ⟨B,read⟩ := SumBank.dispatched_sum r 0 [1] idle (fun _ => idle)
  obtain ⟨P,poly,replay⟩ := LocalBanks.replay_bounded B
  refine ⟨P,poly,?_⟩
  intro n
  obtain ⟨xs,rfl⟩ : ∃ xs : List Unit, xs.length=n := ⟨List.replicate n (),List.length_replicate⟩
  intro g wanted p addr gate slot
  let n := xs.length
  let s := r.bits n
  let L : SharedDNF.Transformer.Layer s := ⟨1,fun _ x _ => x,fun _ x => x⟩
  let op : SharedDNF.AttentionHead.Arithmetic p := ⟨fun x _ => x,fun x _ => x⟩
  let φ : Word 0 → Nat → Word p := fun _ _ _ => false
  let prior := SharedDNF.Transformer.circuit n φ op []
  let base := SumBank.start .normalizer n s (n*0+1+prior.size+(0 : Fin L.heads).val*ScoreWires.headSpan n s)
  have baseEq : base=origin n p := by
    simp [base,prior,SumBank.start,ScoreWires.prefix_size,ScoreWires.prefixSize,origin,p,L,s,n]
  obtain ⟨u,num,eq⟩ := SumBank.full_row .normalizer φ op [] L [] 0 g
  change n*0+1+u.val=base+g.val at num
  change netRow _ u=row _ base (fun j => base-(n*n)*p+j.val) g at eq
  rw [baseEq] at eq num
  have gateEq : netRow _ u=gate := by simpa only [gate,copyStart,matrices,Nat.mul_assoc] using eq
  have loc : n*0+1+u.val=addr := num
  have run := read (fun _ => .skip) xs .normalizer φ op [] L [] 0 rfl u
    (by change base≤n*0+1+u.val; rw [baseEq,num]; exact Nat.le_add_right ..)
    (by change n*0+1+u.val<base+_; rw [num,baseEq]; exact Nat.add_lt_add_left g.isLt _) wanted (gateEq ▸ slot)
  obtain ⟨out,_,_,exec,ok⟩ := run
  have go := replay _ _ xs [] _ _ _ exec
  rw [loc] at go
  exact ⟨{out with input:=[]},go,rfl,gateEq ▸ ok⟩

#print axioms classify
#print axioms arithmetic_reads
end Threshold.Layout.StandaloneSum
