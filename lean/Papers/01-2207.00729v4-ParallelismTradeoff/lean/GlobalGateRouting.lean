import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryLayerScores

/-! Locate an absolute gate address in the serialized transformer layout.
Regions in order are the inputs, shared constant, embedding, and one per layer.
The index just past the last region denotes an out-of-range request. -/
namespace Threshold.Layout.Dimensions.Routing
open SharedDNF.UniformDNF.Controller.CounterMachine
open ScoreWires (WidthRule)
open SharedDNF.Transformer (Layer)
open FloatAccumulator (width)

abbrev Term := Shape (Option Field)
def env (n address : Nat) : Option Field → Nat
  | none => address
  | some i => fields n i

def lift (e : Formula) : Term := e.map some

@[simp] theorem lift_value (e : Formula) : (lift e).value (env n a) = e.value (fields n) := by
  rw [lift,Shape.value_map]; rfl

inductive Output where | index | start

private def answer (o : Output) (j start : Nat) := match o with
  | .index => j
  | .start => start

private def pick (o : Output) (j : Nat) (start : Term) : Term := match o with
  | .index => .lit j
  | .start => start

/-- A zero-width interval is skipped even if the request equals its start. -/
def seek (o : Output) (j : Nat) (start : Term) : List Formula → Term
  | [] => pick o j start
  | e::tail =>
    let stop := start+lift e
    .ifZero (.bin .minus stop (.var none)) (seek o (j+1) stop tail) (pick o j start)

def span (n : Nat) (xs : List Formula) := (xs.map (Shape.value (fields n))).sum

private theorem step_value (e : Formula) (tl : List Formula) (o : Output) (start : Term) :
    (seek o j start (e::tl)).value (env n a) =
      if start.value (env n a)+e.value (fields n) ≤ a then
        (seek o (j+1) (start+lift e) tl).value (env n a)
      else answer o j (start.value (env n a)) := by
  change (if _ - _ = 0 then _ else _) = _
  simp only [Nat.sub_eq_zero_iff_le, Shape.value_add, lift_value, Shape.value_var, env]
  cases o <;> rfl

theorem seek_hit (before : List Formula) (e : Formula) (after : List Formula) (o : Output) (j : Nat) (start : Term)
    (lo : start.value (env n a)+span n before ≤ a)
    (hi : a < start.value (env n a)+span n before+e.value (fields n)) :
    (seek o j start (before++e::after)).value (env n a) =
      answer o (j+before.length) (start.value (env n a)+span n before) := by
  induction before generalizing start j with
  | nil =>
    simp only [span,List.map_nil,List.sum_nil,Nat.add_zero] at lo hi
    simp [step_value, Nat.not_le_of_lt hi,span]
  | cons x xs ih =>
    have size : span n (x::xs)=x.value (fields n)+span n xs := rfl
    rw [size] at lo hi
    simp only [List.cons_append,step_value,ite_eq_left (by omega : start.value (env n a)+x.value (fields n) ≤ a)]
    rw [ih (j+1) (start+lift x) (by simp; omega) (by simp; omega)]
    simp only [Shape.value_add,lift_value,size,List.length_cons]
    congr 1 <;> omega

theorem seek_end (xs : List Formula) (o : Output) (j : Nat) (start : Term)
    (past : start.value (env n a)+span n xs ≤ a) :
    (seek o j start xs).value (env n a) =
      answer o (j+xs.length) (start.value (env n a)+span n xs) := by
  induction xs generalizing start j with
  | nil => cases o <;> simp [seek,pick,answer,span]
  | cons x xs ih =>
    have size : span n (x::xs)=x.value (fields n)+span n xs := rfl
    rw [size] at past
    rw [step_value,ite_eq_left (by omega), ih (j+1) (start+lift x) (by simp; omega)]
    simp only [Shape.value_add,lift_value,size,List.length_cons]
    congr 1 <;> omega

def front (r : WidthRule) (k : Nat) : List Formula :=
  [Shape.var .length * .lit k, 1, Shape.var .length * (.lit (k+2^k)+stateWidth r)]

def regions (r : WidthRule) (k : Nat) (hs : List Nat) := front r k ++ hs.map (layer r)

theorem region_span (r : WidthRule) (k : Nat) (hs : List Nat) :
    span n (regions r k hs) = n*k+1+ScoreWires.prefixSize k n (r.bits n) hs := by
  have sizes : ((hs.map (layer r)).map (Shape.value (fields n))) = hs.map (ScoreWires.layerSize n (r.bits n)) := by
    induction hs with
    | nil => rfl
    | cons h hs ih => simp only [List.map_cons,layer_value,ih]
  simp [span,regions,front,sizes,fields,ScoreWires.prefixSize,Nat.add_assoc]
  rfl

/-- The endpoints used by the selector agree with the size of the actual circuit
for any embedding, arithmetic operations, and layer implementations of this shape. -/
theorem region_circuit_size (r : WidthRule) (k n : Nat)
    (φ : SharedDNF.Word k → Nat → SharedDNF.Word (width (r.bits n)))
    (op : SharedDNF.AttentionHead.Arithmetic (width (r.bits n))) (ls : List (Layer (r.bits n))) :
    span n (regions r k (ls.map Layer.heads)) = n*k+1+(SharedDNF.Transformer.circuit n φ op ls).size := by
  rw [region_span, ScoreWires.prefix_size]

theorem seek_layer (r : WidthRule) (k : Nat) (before : List Nat) (h : Nat) (after : List Nat) (o : Output)
    (lo : n*k+1+ScoreWires.prefixSize k n (r.bits n) before ≤ a)
    (hi : a < n*k+1+ScoreWires.prefixSize k n (r.bits n) before+ScoreWires.layerSize n (r.bits n) h) :
    (seek o 0 0 (regions r k (before++h::after))).value (env n a) =
      answer o (3+before.length) (n*k+1+ScoreWires.prefixSize k n (r.bits n) before) := by
  have split : regions r k (before++h::after)=regions r k before++layer r h::after.map (layer r) := by
    simp [regions,List.append_assoc]
  have zero : Shape.value (env n a) (0 : Term) = 0 := rfl
  rw [split,seek_hit (regions r k before) _ _ o 0 0 (by simpa [region_span,zero] using lo) (by simpa [region_span,layer_value,zero] using hi)]
  rw [zero,Nat.zero_add,Nat.zero_add,region_span]
  congr 1
  simp [regions,front]; omega

private def ports (a : Nat) : Option Field → Fin (dimensionRegisters a)
  | none => low a 13
  | some i => fieldPort a i

/-- Registers 16 and 2 return the region number and its absolute first address.
The remaining assignments initialize the existing score-reader interface. -/
def jobs (r : WidthRule) (k : Nat) (hs : List Nat) : List (Job (Option Field)) :=
  let rs := regions r k hs
  [(0,lift (.var .length)),(1,lift (stateWidth r)),(2,seek .start 0 0 rs),
   (10,lift (stateWidth r)),(14,lift (headSize r)),(16,seek .index 0 0 rs)]

def programWith (a : Nat) (js : List (Job (Option Field))) (room : extra js ≤ a) :=
  (((Width.init 1).rename (lengthPort a)).rename Assign.reg).seq
    (assignments a (ports a) js room).block

def program (js : List (Job (Option Field))) := programWith (extra js) js (Nat.le_refl _)

def router (r : WidthRule) (k : Nat) (hs : List Nat) := program (jobs r k hs)

theorem programWith_run (a : Nat) (js : List (Job (Option Field))) (room : extra js ≤ a) (dests : ∀ j ∈ js, j.1 ≠ 13)
    (v : Data 32) (req : v.Fits M) (nFit : v.input.length+1 ≤ N) (addressFit : v.regs 13 ≤ N)
    (cap : v.input.length+1+totalBound js N ≤ M) :
    ∃ out, Exec M (programWith a js room) (Assign.store (seed a v)) [] (Assign.store out) ∧
      lowView out=writeJobs (env v.input.length (v.regs 13)) js ⟨[],v.regs⟩ := by
  obtain ⟨d,run,view,values⟩ := length_setup (a := a) v req (by simp [Width.bound]; omega)
  have read (i) : d.regs (ports a i)=env v.input.length (v.regs 13) i := by
    cases i with
    | none => exact congrArg (fun t : Data 32 => t.regs 13) view
    | some j => exact values j
  have apart : ∀ j ∈ js, ∀ i, ports a i ≠ low a j.1 := by
    intro j mem i eq
    have bad := congrArg Fin.val eq
    cases i with
    | none => exact dests j mem (Fin.ext bad.symm)
    | some i =>
      have small := j.1.isLt
      cases i <;> change 32+_=j.1.val at bad <;> omega
  obtain ⟨out,finish,ready⟩ := assignments_run (ports a) js room d run.finish read
    (fun i => by cases i with
                 | none => exact (by decide : 13<39)
                 | some i => exact field_early _ i)
    (N := N) (fun i => by cases i with
                           | none => exact addressFit
                           | some i => exact Nat.le_trans (fields_bound i) nFit)
    apart (by omega)
  exact ⟨out,.seq (Assign.store_run run) finish,by rw [ready,view]⟩

theorem program_run (js : List (Job (Option Field))) (dests : ∀ j ∈ js, j.1 ≠ 13)
    (v : Data 32) (req : v.Fits M) (nFit : v.input.length+1 ≤ N) (addressFit : v.regs 13 ≤ N)
    (cap : v.input.length+1+totalBound js N ≤ M) :
    ∃ out, Exec M (program js) (Assign.store (seed (extra js) v)) [] (Assign.store out) ∧
      lowView out=writeJobs (env v.input.length (v.regs 13)) js ⟨[],v.regs⟩ :=
  programWith_run (extra js) js (Nat.le_refl _) dests v req nFit addressFit cap

def prepared (r : WidthRule) (n a wanted region start : Nat) : Data 32 :=
  (Assign.store (ScoreWires.headInput [] n (width (r.bits n)) start 0 (ScoreWires.headSpan n (r.bits n)) a wanted)).write 16 region

theorem router_run (r : WidthRule) (k : Nat) (hs : List Nat) (xs : List Unit) (address wanted N M : Nat)
    (req : (request xs 0 address wanted).Fits M) (nFit : xs.length+1 ≤ N) (addressFit : address ≤ N)
    (cap : xs.length+1+totalBound (jobs r k hs) N ≤ M) :
    let d := request xs 0 address wanted
    let rs := regions r k hs
    let result := fun o => (seek o 0 0 rs).value (env xs.length address)
    ∃ out, Exec M (router r k hs) (Assign.store (seed (extra (jobs r k hs)) d)) [] (Assign.store out) ∧
      lowView out = prepared r xs.length address wanted (result .index) (result .start) := by
  have dests : ∀ j ∈ jobs r k hs, j.1 ≠ 13 := by
    intro j mem
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h <;> subst j <;> simp only [] <;> decide
  obtain ⟨out,run,ready⟩ := program_run _ dests (request xs 0 address wanted) req nFit addressFit cap
  refine ⟨out,run,?_⟩
  rw [ready]
  change writeJobs (env xs.length address) (jobs r k hs) _=_
  simp only [jobs,writeJobs,List.foldl_cons,List.foldl_nil,lift_value,Shape.value_var,stateWidth_value,head_value]
  refine Data.eq_regs rfl ?_
  iterate 32
    refine Fin.cases (by rfl) ?_
  exact fun t => t.elim0

/-- One physical machine for all lengths and all polynomially bounded requests.
The address and wire slot are its only preset work registers. -/
theorem router_logspace (r : WidthRule) (k : Nat) (hs : List Nat) (D : Nat) :
    let js := jobs r k hs
    let b := router r k hs
    let pc := (b.table Fin.succ 0).entry
    ∃ A, ∀ (xs : List Unit) (address wanted : Nat), address ≤ (xs.length+2)^D → wanted ≤ (xs.length+2)^D →
      let n := xs.length
      let result := fun o => (seek o 0 0 (regions r k hs)).value (env n address)
      let initial := Assign.store (seed (extra js) (request xs 0 address wanted))
      ∃ out, Steps (physicalStep b.tableProgram) (Within (A*(n.log2+2)+2))
          (encode (initial.atPC pc)) [] (encode ((Assign.store out).atPC 0)) ∧
        physicalStep b.tableProgram (encode ((Assign.store out).atPC 0)) = none ∧
        lowView out = prepared r n address wanted (result .index) (result .start) := by
  let js := jobs r k hs
  let bound := fun n => n+1+(n+2)^D
  have B : Polynomial bound := .plus (.plus .variable (.constant 1)) (.power (.plus .variable (.constant 2)) D)
  let budget := fun n => bound n+totalBound js (bound n)
  have P : Polynomial budget := .plus B (jobs_bound_poly js B)
  obtain ⟨A,cells⟩ := P.log_bound
  refine ⟨A,?_⟩
  intro xs address wanted ha hw
  let n := xs.length
  have cap : bound n ≤ budget n := Nat.le_add_right ..
  have arg : (xs.length+2)^D ≤ budget n := Nat.le_trans (Nat.le_add_left ..) cap
  obtain ⟨out,run,ready⟩ := router_run r k hs xs address wanted (bound n) (budget n)
    (req_fits _ (Nat.zero_le _) (Nat.le_trans ha arg) (Nat.le_trans hw arg))
    (Nat.le_add_right ..) (Nat.le_trans ha (Nat.le_add_left ..))
    (Nat.add_le_add_right (Nat.le_add_right ..) _)
  obtain ⟨path,halt⟩ := compiled_run run
  dsimp only
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨out,path.mono (fun _ h j => Nat.le_trans (h j) (Nat.add_le_add_right (cells n) 2)),halt,ready⟩

#print axioms seek_hit
#print axioms seek_end
#print axioms seek_layer
#print axioms region_circuit_size
#print axioms router_logspace
end Threshold.Layout.Dimensions.Routing
