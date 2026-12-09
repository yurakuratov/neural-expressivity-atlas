import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.StandaloneSumRows

namespace Threshold.Layout.StandaloneSum
open FloatAccumulator (width)
open ScoreWires (WidthRule)
open Dimensions (Formula fields)
open FormulaReader (Argument Expr Description)
open SharedDNF.UniformDNF.Controller.CounterMachine

private abbrev len : Formula := .var .length

def inputCount (r : WidthRule) (terms : Formula) := terms*Dimensions.stateWidth r
def endAddress (r : WidthRule) (terms : Formula) : Formula :=
  .ifZero len (inputCount r terms+1+Dimensions.stateWidth r)
    (originFormula r+len*Dimensions.sumSize r)

theorem end_value (r : WidthRule) (terms : Formula) (n : Nat) (hk : terms.value (fields n)≤n) :
    let k := terms.value (fields n)
    let s := r.bits n
    (endAddress r terms).value (fields n)=k*width s+1+(circuit n k s).size := by
  intro k s
  have inputs : (inputCount r terms).value (fields n)=k*width s := rfl
  by_cases z : n=0
  · subst n; simp only [endAddress,Shape.value,fields,len,ite_true,circuit,Nat.lt_irrefl]; rfl
  · have pos := Nat.pos_of_ne_zero z
    change (if n=0 then _ else _)=_
    rw [ite_eq_right z,Shape.value_add,Shape.value_mul,origin_value,Dimensions.sum_value,circuit,dite_eq_left pos,positive_size]
    have aligned := aligned (p := width s) hk
    change origin n (width s)+n*(FloatSumCircuit.circuit n s).size = _
    change k*width s+1+filler n k (width s)+n*(n*width s)=origin n (width s) at aligned
    omega

private def copyBegin (r : WidthRule) : Formula :=
  .bin .minus (originFormula r) (len*(len*Dimensions.stateWidth r))

private def lift (f : Formula) : Expr := f.map Argument.field
private def inputBit (r : WidthRule) : Expr :=
  .bin .remainder (.bin .minus (.var .address) (lift (copyBegin r))) (lift (len*Dimensions.stateWidth r))

def leadingDescription (r : WidthRule) (terms : Formula) : Description :=
  let a : Expr := .var .address
  let n := lift len
  let inputs := lift (inputCount r terms)
  let copies := Shape.bin .minus (lift (copyBegin r)) a
  let src := inputBit r
  let existsBit := Shape.bin .minus inputs src
  let zeroSum := Shape.bit (.lit (BinaryWord.value (emptyBit (r.bits 0)))) (.bin .minus a (inputs+1))
  ⟨0,.ifZero n (.ifZero zeroSum 1 0) (.ifZero copies 1 0),
    .ifZero n 0 (.ifZero copies (.ifZero existsBit 0 1) 0),src⟩

private theorem lift_value (f : Formula) :
    (lift f).value (FormulaReader.env n a slot)=f.value (fields n) := by
  rw [lift,Shape.value_map]; rfl

theorem leading_describes (r : WidthRule) (terms : Formula) (n addr wanted : Nat) :
    let k := terms.value (fields n)
    FormulaReader.Describes (leadingDescription r terms) n addr wanted
      (leadingRow (r.bits n) n (k*width (r.bits n)) addr) := by
  intro k
  let v := FormulaReader.env n addr wanted
  let s := r.bits n
  let p := width s
  let start := copyStart n p
  let src := (addr-start)%(n*p)
  have b : (lift (copyBegin r)).value v=start := by
    rw [lift_value]; change (originFormula r).value (fields n)-n*(n*p)=_
    rw [origin_value]; rfl
  have ix : (inputBit r).value v=src := by
    change (addr-(lift (copyBegin r)).value v)%(lift (len*Dimensions.stateWidth r)).value v=_
    rw [b,lift_value]; rfl
  let d := leadingDescription r terms
  have inputs : (lift (inputCount r terms)).value v=k*p := by rw [lift_value]; rfl
  have lenEq : (lift len).value v=n := by rw [lift_value]; rfl
  have cut : d.cutoff.value v=
      (if n=0 then (if (BinaryWord.value (emptyBit (r.bits 0))).testBit (addr-(k*p+1)) then 0 else 1)
       else if addr<start then 0 else 1) := by
    change (if (lift len).value v=0 then
      (if ((BinaryWord.value (emptyBit (r.bits 0))).testBit (addr-((lift (inputCount r terms)).value v+1))).toNat=0 then 1 else 0)
      else if (lift (copyBegin r)).value v-addr=0 then 1 else 0)=_
    rw [lenEq,inputs,b]
    split
    · cases (BinaryWord.value (emptyBit (r.bits 0))).testBit (addr-(k*p+1)) <;> rfl
    · split <;> split <;> omega
  have ar : d.arity.value v=(if n=0 ∨ addr<start then 0 else if src<k*p then 1 else 0) := by
    change (if (lift len).value v=0 then 0 else if (lift (copyBegin r)).value v-addr=0 then
      (if (lift (inputCount r terms)).value v-(inputBit r).value v=0 then 0 else 1) else 0)=_
    rw [lenEq,inputs,b,ix]
    split <;> repeat' split
    all_goals omega
  change FormulaReader.Describes d n addr wanted (leadingRow s n (k*p) addr)
  by_cases z : n=0
  · have eq : leadingRow s n (k*p) addr=⟨.atLeast,if (BinaryWord.value (emptyBit s)).testBit (addr-(k*p+1)) then 0 else 1,0,Fin.elim0⟩ :=
      ite_eq_left z
    rw [eq]
    have ss : s=r.bits 0 := congrArg r.bits z
    rw [ite_eq_left z,←ss] at cut
    rw [ite_eq_left (Or.inl z)] at ar
    exact ⟨rfl,cut,ar,fun j => j.elim0⟩
  · by_cases early : addr<start
    · have eq : leadingRow s n (k*p) addr=⟨.atLeast,0,0,Fin.elim0⟩ :=
        (ite_eq_right z).trans (ite_eq_left early)
      rw [eq]
      exact ⟨rfl,by simpa [z,early] using cut,by simpa [early] using ar,fun j => j.elim0⟩
    · by_cases valid : src<k*p
      · have eq : leadingRow s n (k*p) addr=⟨.atLeast,1,1,fun _ => src⟩ :=
          (ite_eq_right z).trans ((ite_eq_right early).trans (ite_eq_left valid))
        rw [eq]
        exact ⟨rfl,by simpa [z,early] using cut,by simpa [z,early,valid] using ar,fun _ _ => ix⟩
      · have eq : leadingRow s n (k*p) addr=⟨.atLeast,1,0,Fin.elim0⟩ :=
          (ite_eq_right z).trans ((ite_eq_right early).trans (ite_eq_right valid))
        rw [eq]
        exact ⟨rfl,by simpa [z,early] using cut,by simpa [z,early,valid] using ar,fun j => j.elim0⟩

#print axioms leading_describes
end Threshold.Layout.StandaloneSum
