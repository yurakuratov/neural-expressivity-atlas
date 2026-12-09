import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.StandaloneSumReader

/-! A unary logspace writer for the standalone signed-magnitude float sum.
The length bound, number of operands and precision have separate roles.
The operand count may be any fixed dimension formula bounded by the length. -/
namespace Threshold.Layout.StandaloneSum
open SharedDNF (Word)
open SharedDNF.Embedding (address)
open SharedDNF.UniformDNF.Controller.CounterMachine
open FloatAccumulator (width pack unpack)
open Dimensions (Formula fields)
open ScoreWires (WidthRule)
open TapeWriter

private def lastGate (r : WidthRule) (terms : Formula) : Formula := .bin .minus (endAddress r terms) 1
private def count (r : WidthRule) (terms : Formula) : Formula :=
  .bin .minus (endAddress r terms) (inputCount r terms)

private def bindings (r : WidthRule) (terms : Formula) : List Dimensions.Binding :=
  [(0,inputCount r terms),(1,count r terms),(9,.var .length),(10,inputCount r terms),(11,lastGate r terms)]

def generator (r : WidthRule) (terms : Formula) :=
  let js := bindings r terms
  let a := scratch r terms
  let read := reader r terms
  TransformerSetup.routines js (Callback.work a+5) (Callback.metadata js a read) (Callback.source js a read)

theorem emits_circuit (r : WidthRule) (terms : Formula) :
    ∃ A, ∀ xs : List Unit, let n := xs.length
      let k := terms.value (fields n)
      k≤n → (generator r terms).Emits xs (A*(n.log2+2)+2)
        (Prefix.encode (compile (circuit n k (r.bits n)))) := by
  let js := bindings r terms
  obtain ⟨P,poly,reads⟩ := reads_net r terms
  obtain ⟨A,cells⟩ := ((TransformerSetup.budget_poly js).plus (poly.plus (.constant 1))).log_bound
  refine ⟨A,?_⟩
  intro xs n k hk
  let C := circuit n k (r.bits n)
  let inputs := k*width (r.bits n)
  have endEq := end_value r terms n hk
  have lastEq : (lastGate r terms).value (fields n)=inputs+C.size := by
    change (endAddress r terms).value (fields n)-1=_
    rw [endEq]; dsimp only [inputs,C,k]; omega
  have countEq : (count r terms).value (fields n)=C.size+1 := by
    change (endAddress r terms).value (fields n)-inputs=_
    rw [endEq]; dsimp only [inputs,C,k]; omega
  apply TapeWriter.UniformTransformer.write_full_net js _ _ xs C (TransformerSetup.budget js n+(P n+1)) _
  · change _=TransformerSetup.headerValues n inputs (C.size+1) (inputs+C.size)
    rw [←lastEq,←countEq]; rfl
  · exact Nat.le_add_right ..
  · omega
  · exact cells n
  · intro u slot valid
    obtain ⟨out,go,inp,ok⟩ := reads n hk u slot valid
    exact ⟨out,go.mono (by omega),inp,ok⟩

/-- The output starts at a logspace-computable address. The packed
sum bits occupy consecutive ports in the same order as the output word. -/
def outputStart (r : WidthRule) (terms : Formula) : Formula :=
  .ifZero (.var .length) (inputCount r terms+1)
    (.bin .minus (endAddress r terms) (.var .length*Dimensions.stateWidth r))

theorem output_address (r : WidthRule) (terms : Formula) (n : Nat)
    (hk : terms.value (fields n)≤n) (b : Fin (width (r.bits n))) :
    let k := terms.value (fields n)
    (port (circuit n k (r.bits n)) b).val=(outputStart r terms).value (fields n)+b.val := by
  intro k
  let s := r.bits n
  let p := width s
  let inCount := k*p
  by_cases z : n=0
  · subst n; simp [port,circuit,outputStart,Shape.value,fields,output]; rfl
  · have pos := Nat.pos_of_ne_zero z
    have last := end_value r terms n hk
    change (endAddress r terms).value (fields n)=inCount+1+(circuit n k s).size at last
    change output (circuit n k s) (inCount+1) Fin.val b=_
    rw [circuit,dite_eq_left pos] at last ⊢
    let pre := inputBank n k p
    let bank := SumBank.Bank n s
    let base := inCount+1
    let first : Fin n := ⟨0,pos⟩
    have wire := (Activation.sum_outputs n s n (base+pre.size) (output pre base Fin.val)).2 (address first b)
    change output bank (base+pre.size) (output pre base Fin.val) (address first b)=_
    rw [wire]
    change _=(if n=0 then _ else (endAddress r terms).value (fields n)-n*p)+b.val
    rw [ite_eq_right z,last]
    change base+pre.size+bank.size-n*p+(p*0+b.val)=base+(pre.size+bank.size+0)-n*p+b.val
    simp [Nat.add_assoc]

/-- Appendix Lemma 5 for an effective logarithmic precision rule and a
fixed rule for the operand count. The machine receives only the length
bound; the emitted network has precisely k words as primary inputs. -/
theorem lemma_five (r : WidthRule) (terms : Formula) :
    ∃ A P, Polynomial P ∧ ∀ xs : List Unit,
      let n := xs.length
      let k := terms.value (fields n)
      let s := r.bits n
      let C := circuit n k s
      k≤n →
      (generator r terms).Emits xs (A*(n.log2+2)+2) (Prefix.encode (compile C)) ∧
      k*width s+1+C.size≤P n ∧
      (∀ x : Word (k*width s), unpack (fun b => Prefix.eval (compile C) x (port C b))=FloatSumCircuit.sumSpec x) ∧
      ∀ b, (port C b).val=(outputStart r terms).value (fields n)+b.val ∧ Prefix.levels (compile C) (port C b)≤22 := by
  obtain ⟨A,write⟩ := emits_circuit r terms
  let endAddr := endAddress r terms
  refine ⟨A,fun n => endAddr.bound (n+1),endAddr.bound_poly (.plus .variable (.constant 1)),?_⟩
  intro xs n k s C hk
  have extent := end_value r terms n hk
  refine ⟨write xs hk,extent ▸ endAddr.value_le Dimensions.fields_bound,?_,?_⟩
  · intro x
    have bits : (fun b => Prefix.eval (compile C) x (port C b))=(FloatSumCircuit.circuit k s).eval x := by
      funext b
      rw [compile_eval]
      exact congrFun ((correct x hk).trans (FloatSumCircuit.correct x).symm) b
    rw [bits,FloatSumCircuit.unpack_correct]
  · intro b
    exact ⟨output_address r terms n hk b,Nat.le_trans (compile_depth C b) (Nat.add_le_add_left (depth n k s) 1)⟩

#print axioms emits_circuit
#print axioms output_address
#print axioms lemma_five
end Threshold.Layout.StandaloneSum
