import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UnaryDimensions
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdGenerator

/-! Load the writer's input and gate loops from unary length. Selecting a
bit of the final state cuts the serialized circuit immediately after that
gate. The empty-width/empty-length case has no such bit. -/
namespace Threshold.Layout.TapeWriter.TransformerSetup
open SharedDNF (Word)
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF.Transformer (Layer)
open SharedDNF.AttentionHead (Arithmetic)
open FloatAccumulator (width)
open Dimensions (Formula fields)
open ScoreWires (WidthRule)

def inputs (k : Nat) : Formula := .var .length * .lit k

def target (r : WidthRule) (k : Nat) (hs : List Nat) (selected : Formula) : Formula :=
  Shape.bin .minus (Dimensions.prefixEnd r k hs) (.var .length*Dimensions.stateWidth r)+selected

def count (r : WidthRule) (k : Nat) (hs : List Nat) (selected : Formula) : Formula :=
  Shape.bin .minus (target r k hs selected) (inputs k)+1

theorem extent (r : WidthRule) (k n K : Nat) (hs : List Nat) (selected : Formula)
    (φ : Word k → Nat → Word (width (r.bits n))) (op : Arithmetic (width (r.bits n)))
    (layers : List (Layer (r.bits n))) (heads : ∀ L ∈ layers, L.heads ≤ K)
    (profile : layers.map Layer.heads=hs) (bit : Fin (n*width (r.bits n)))
    (index : selected.value (fields n)=bit.val) :
    let v := transformer n K φ op layers heads bit
    (inputs k).value (fields n)=v.inputs ∧
      (target r k hs selected).value (fields n)=(port v.net v.selected).val ∧
      (count r k hs selected).value (fields n)=v.count := by
  let C := SharedDNF.Transformer.circuit n φ op layers
  let endAddr := n*k+1+C.size
  let out := n*width (r.bits n)
  have prefixEq : (Dimensions.prefixEnd r k hs).value (fields n)=endAddr := by
    rw [Dimensions.prefix_value,←profile,←ScoreWires.prefix_size (n := n) φ op layers]
  have ⟨fits,loc⟩ := ScoreWires.transformer_tail (n := n) φ op layers (n*k+1) Fin.val
  have pos : (port C bit).val=endAddr-out+bit.val := loc bit
  have calcAddr : (target r k hs selected).value (fields n)=(port C bit).val := by
    rw [pos]
    change (Dimensions.prefixEnd r k hs).value (fields n)-n*(Dimensions.stateWidth r).value (fields n)+selected.value (fields n)=_
    rw [prefixEq,Dimensions.stateWidth_value,index]
  have top := (port C bit).isLt
  refine ⟨rfl,calcAddr,?_⟩
  change (target r k hs selected).value (fields n)-n*k+1=min C.size ((port C bit).val-n*k)+1
  rw [calcAddr,Nat.min_eq_right (by omega)]

-- The first nine registers coincide with the live counters of emitCircuit.
-- Preserve n, the input count and the target for the gate and wire callbacks.
def jobs (r : WidthRule) (k : Nat) (hs : List Nat) (selected : Formula) : List Dimensions.Binding :=
  [(0,inputs k),(1,count r k hs selected),(9,.var .length),(10,inputs k),(11,target r k hs selected)]

private abbrev Core (js : List Dimensions.Binding) := Dimensions.dimensionRegisters (Dimensions.extra js)+5
abbrev registers (js : List Dimensions.Binding) (reserve : Nat) := Core js+reserve

private def place (js : List Dimensions.Binding) (reserve : Nat) (j : Fin (Core js)) :
    Fin (registers js reserve+9) := (j.castAdd reserve).castAdd 9

private theorem place_injective (js : List Dimensions.Binding) (reserve : Nat)
    (i j : Fin (Core js)) (eq : place js reserve i=place js reserve j) : i=j := by
  apply Fin.ext
  exact congrArg (fun x : Fin (registers js reserve+9) => x.val) eq

def program (js : List Dimensions.Binding) (reserve : Nat) : Block (registers js reserve+9) :=
  (Dimensions.loader js).rename (place js reserve)

private def dropHeader (d : Data (R+9)) : Data R :=
  ⟨d.input,fun i => d.regs i.succ.succ.succ.succ.succ.succ.succ.succ.succ⟩

def budget (js : List Dimensions.Binding) (n : Nat) := n+1+Dimensions.totalBound js (n+1)

theorem budget_poly (js : List Dimensions.Binding) : Polynomial (budget js) :=
  .plus (.plus .variable (.constant 1)) (Dimensions.jobs_bound_poly _ (.plus .variable (.constant 1)))

private def visible (js : List Dimensions.Binding) (reserve : Nat) (j : Fin 32) : Fin (registers js reserve+9) :=
  place js reserve (Assign.reg (Dimensions.low (Dimensions.extra js) j))

private theorem bindings_input (n : Nat) (js : List Dimensions.Binding) (d : Data 32) :
    (Dimensions.applyBindings n js d).input=d.input := by
  induction js generalizing d with
  | nil => rfl
  | cons h t ih => exact ih (d.write h.1 (h.2.value (fields n)))

private theorem header_eq (js : List Dimensions.Binding) (reserve : Nat) (d : Data (registers js reserve+9))
    (inputs count : Nat) (h₀ : d.regs (visible js reserve 0)=inputs) (h₁ : d.regs (visible js reserve 1)=count)
    (zero : ∀ j : Fin 32, 2≤j.val → j.val<9 → d.regs (visible js reserve j)=0) :
    d=start (dropHeader d) inputs count := by
  refine Data.eq_regs (d := d) (e := start (dropHeader d) inputs count) rfl ?_
  refine Fin.cases h₀ ?_
  refine Fin.cases h₁ ?_
  refine Fin.cases (zero 2 (by decide) (by decide)) ?_
  refine Fin.cases (zero 3 (by decide) (by decide)) ?_
  refine Fin.cases (zero 4 (by decide) (by decide)) ?_
  refine Fin.cases (zero 5 (by decide) (by decide)) ?_
  refine Fin.cases (zero 6 (by decide) (by decide)) ?_
  refine Fin.cases (zero 7 (by decide) (by decide)) ?_
  refine Fin.cases (zero 8 (by decide) (by decide)) ?_
  intro i
  rfl

def saved (js : List Dimensions.Binding) (reserve : Nat) (j : Fin 3) : Fin (registers js reserve) :=
  ⟨j.val,by have := j.isLt; unfold registers Core Dimensions.dimensionRegisters; omega⟩

/-- Private registers assigned to the writer callbacks. -/
def workspaceSlot (js : List Dimensions.Binding) (reserve : Nat) (j : Fin reserve) : Fin (registers js reserve) :=
  Fin.natAdd (Core js) j

def WorkspaceClear (js : List Dimensions.Binding) (reserve : Nat) (d : Data (registers js reserve)) : Prop :=
  ∀ j, d.regs (workspaceSlot js reserve j)=0

private theorem load_frame (js : List Dimensions.Binding) (reserve : Nat) (xs : List Unit) :
    ∃ final, Exec (budget js xs.length) (program js reserve) (cold xs) [] final ∧ final.input=[] ∧
      (∀ j : Fin 32, final.regs (visible js reserve j)=(Dimensions.applyBindings xs.length js ⟨[],fun _ => 0⟩).regs j) ∧
      ∀ j, Core js ≤ j.val → final.regs j=0 := by
  let a := Dimensions.extra js
  let blank : Data 32 := ⟨xs,fun _ => 0⟩
  let host : Data (registers js reserve+9) := cold xs
  let f := place js reserve
  have inject := place_injective js reserve
  obtain ⟨v,run,low⟩ := Dimensions.load_run (M := budget js xs.length) js blank (fun _ => Nat.zero_le _) (Nat.le_refl _)
  let final := host.overlay f (Assign.store v)
  have physical := run.rename f inject host (fun _ => Nat.zero_le _)
  have coldEq : host.overlay f (Assign.store (Dimensions.seed a blank))=host :=
    overlay_eq inject host _ host rfl (by rw [Dimensions.cold_seed]; intro; rfl) (fun _ _ => rfl)
  rw [coldEq] at physical
  refine ⟨final,physical,(congrArg Data.input low).trans (bindings_input ..),?_,?_⟩
  · intro j
    rw [show final.regs (visible js reserve j)=(Assign.store v).regs (Assign.reg (Dimensions.low a j)) from overlay_at inject host (Assign.store v) _,
      Assign.store_reg]
    exact congrArg (fun q : Data 32 => q.regs j) low
  · intro j outside
    apply overlay_off host (Assign.store v)
    intro i eq
    have h : i.val=j.val := congrArg Fin.val eq
    exact (Nat.not_lt_of_ge outside) (h ▸ i.isLt)

def headerValues (n inputs count target : Nat) :=
  let d := ((Assign.zeros 32).write 0 inputs).write 1 count
  ((d.write 9 n).write 10 inputs).write 11 target

theorem setup_frame (js : List Dimensions.Binding) (reserve : Nat) (xs : List Unit) (inputs count target : Nat)
    (layout : Dimensions.applyBindings xs.length js (Assign.zeros 32)=headerValues xs.length inputs count target) :
    ∃ d : Data (registers js reserve), Exec (budget js xs.length) (program js reserve) (cold xs) [] (start d inputs count) ∧
      d.input=[] ∧ d.regs (saved js reserve 0)=xs.length ∧ d.regs (saved js reserve 1)=inputs ∧ d.regs (saved js reserve 2)=target ∧ WorkspaceClear js reserve d := by
  obtain ⟨final,physical,empty,raw,unused⟩ := load_frame js reserve xs
  let d := dropHeader final
  have field (j : Fin 32) := (raw j).trans (congrArg (fun q : Data 32 => q.regs j) layout)
  simp only [headerValues,LookupWires.reg_write] at field
  have first : final.regs (visible js reserve 0)=inputs := by simpa +decide only using! field 0
  have second : final.regs (visible js reserve 1)=count := by simpa +decide only using! field 1
  have free (j : Fin 32) (lo : 2 ≤ j.val) (hi : j.val<9) : final.regs (visible js reserve j)=0 := by
    have ne (u : Fin 32) (h : u.val<2 ∨ 9≤u.val) : j≠u := by intro e; subst u; omega
    simpa only [ite_eq_right (ne 11 (by decide)),ite_eq_right (ne 10 (by decide)),ite_eq_right (ne 9 (by decide)),
      ite_eq_right (ne 1 (by decide)),ite_eq_right (ne 0 (by decide))] using! field j
  have outEq := header_eq js reserve final _ _ first second free
  refine ⟨d,outEq ▸ physical,empty,?_,?_,?_,?_⟩
  · simpa +decide only using! field 9
  · simpa +decide only using! field 10
  · simpa +decide only using! field 11
  · intro j
    apply unused
    simp only [workspaceSlot,Fin.val_succ,Fin.val_natAdd]
    omega

/-- The terminal state is exactly the state consumed by emitCircuit. The
additional reserve is available for the transformer's row reader. -/
theorem setup_reserved (r : WidthRule) (k : Nat) (hs : List Nat) (selected : Formula) (reserve : Nat)
    (xs : List Unit) :
    let js := jobs r k hs selected
    let n := xs.length
    let v := fields n
    ∃ d : Data (registers js reserve),
      Exec (budget js n) (program js reserve) (cold xs) []
        (start d ((inputs k).value v) ((count r k hs selected).value v)) ∧
      d.input=[] ∧ d.regs (saved js reserve 0)=n ∧ d.regs (saved js reserve 1)=(inputs k).value v ∧ d.regs (saved js reserve 2)=(target r k hs selected).value v ∧ WorkspaceClear js reserve d := by
  exact setup_frame (jobs r k hs selected) reserve xs _ _ _ rfl

theorem setup_run (r : WidthRule) (k : Nat) (hs : List Nat) (selected : Formula) (reserve : Nat)
    (xs : List Unit) :
    let js := jobs r k hs selected
    let n := xs.length
    let v := fields n
    ∃ d : Data (registers js reserve),
      Exec (budget js n) (program js reserve) (cold xs) []
        (start d ((inputs k).value v) ((count r k hs selected).value v)) ∧
      d.input=[] ∧ d.regs (saved js reserve 0)=n ∧ d.regs (saved js reserve 1)=(inputs k).value v ∧ d.regs (saved js reserve 2)=(target r k hs selected).value v := by
  obtain ⟨d,go,empty,len,num,tgt,_⟩ := setup_reserved r k hs selected reserve xs
  exact ⟨d,go,empty,len,num,tgt⟩

theorem setup_transformer (r : WidthRule) (k K : Nat) (hs : List Nat) (selected : Formula) (reserve : Nat) :
    let js := jobs r k hs selected
    ∃ A, ∀ (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (layers : List (Layer (r.bits xs.length))) (heads : ∀ L ∈ layers, L.heads ≤ K)
      (bit : Fin (xs.length*width (r.bits xs.length))),
      layers.map Layer.heads=hs → selected.value (fields xs.length)=bit.val →
      let b := program js reserve
      let v := transformer xs.length K φ op layers heads bit
      ∃ d, Steps (physicalStep b.tableProgram) (Within (A*(xs.length.log2+2)+2))
        (encode ((cold xs).atPC (b.table Fin.succ 0).entry)) [] (encode ((start d v.inputs v.count).atPC 0)) ∧
        physicalStep b.tableProgram (encode ((start d v.inputs v.count).atPC 0))=none ∧
        d.input=[] ∧ d.regs (saved js reserve 0)=xs.length ∧ d.regs (saved js reserve 1)=v.inputs ∧ d.regs (saved js reserve 2)=(port v.net v.selected).val := by
  let js := jobs r k hs selected
  obtain ⟨A,cells⟩ := (budget_poly js).log_bound
  refine ⟨A,?_⟩
  intro xs φ op layers heads bit profile index
  obtain ⟨d,go,empty,len,input,tgt⟩ := setup_run r k hs selected reserve xs
  obtain ⟨num,addr,cnt⟩ := extent r k xs.length K hs selected φ op layers heads profile bit index
  rw [num,cnt] at go
  obtain ⟨path,halt⟩ := compiled_run go
  refine ⟨d,?_,?_,empty,len,input.trans num,tgt.trans addr⟩
  · rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
    exact path.mono (fun _ h i => Nat.le_trans (h i) (Nat.add_le_add_right (cells xs.length) 2))
  · rw [tableProgram_eq]; exact halt

/-- Hook the concrete unary setup into the existing prefix writer. Only the
two callbacks for normalized gate rows and their source addresses remain
parameters of this generator. -/
def routines (js : List Dimensions.Binding) (reserve : Nat)
    (metadata : Block (registers js reserve+1+6)) (source : Block (registers js reserve+1+1+1)) : Routines (registers js reserve) :=
  ⟨program js reserve,metadata,source⟩

theorem writer_from_reserved_rows (r : WidthRule) (k K : Nat) (hs : List Nat) (selected : Formula) (reserve : Nat)
    (extraBound : Nat → Nat) (poly : Polynomial extraBound) :
    let js := jobs r k hs selected
    ∃ A, ∀ (metadata : Block (registers js reserve+1+6)) (source : Block (registers js reserve+1+1+1))
      (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (layers : List (Layer (r.bits xs.length))) (heads : ∀ L ∈ layers, L.heads ≤ K)
      (bit : Fin (xs.length*width (r.bits xs.length))),
      layers.map Layer.heads=hs → selected.value (fields xs.length)=bit.val →
      let n := xs.length
      let v := transformer n K φ op layers heads bit
      let M := budget js n+extraBound n
      (∀ d : Data (registers js reserve), d.Fits M → d.input=[] → d.regs (saved js reserve 0)=n →
        d.regs (saved js reserve 1)=v.inputs → d.regs (saved js reserve 2)=(port v.net v.selected).val →
        WorkspaceClear js reserve d → Supplies metadata source v.rows d M) →
      (routines js reserve metadata source).Emits xs (A*(n.log2+2)+2) (Prefix.encode v.focused.2) := by
  let js := jobs r k hs selected
  obtain ⟨A,cells⟩ := ((budget_poly js).plus poly).log_bound
  refine ⟨A,?_⟩
  intro metadata source xs φ op layers heads bit arch ix
  dsimp only
  intro callbacks
  let v := transformer xs.length K φ op layers heads bit
  let M := budget js xs.length+extraBound xs.length
  obtain ⟨d,init,empty,len,num,tgt,unused⟩ := setup_reserved r k hs selected reserve xs
  obtain ⟨inputsEq,addr,countEq⟩ := extent r k xs.length K hs selected φ op layers heads arch bit ix
  rw [inputsEq,countEq] at init
  have beginRun := init.mono (Nat.le_add_right .. : budget js xs.length ≤ M)
  have cap := beginRun.finish
  have inputCap : v.inputs ≤ M := cap 0
  have countCap : v.count ≤ M := cap (0 : Fin (_+1)).succ
  have dFit (j) : d.regs j ≤ M := cap j.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have rows := emitCircuit_run (callbacks d dFit empty len (num.trans inputsEq) (tgt.trans addr) unused) dFit inputCap countCap
      (fun j => outputRow_valid _ _ _ _ j)
  rw [v.serialized] at rows
  have go := compiled_run (beginRun.seq rows)
  unfold Routines.Emits
  dsimp only
  rw [tableProgram_eq,(table_correct _ Fin.succ 0).1]
  exact ⟨_,go.1.mono (fun _ h i => Nat.le_trans (h i) (Nat.add_le_add_right (cells xs.length) 2)),go.2⟩

theorem writer_from_rows (r : WidthRule) (k K : Nat) (hs : List Nat) (selected : Formula) (reserve : Nat)
    (extraBound : Nat → Nat) (poly : Polynomial extraBound) :
    let js := jobs r k hs selected
    ∃ A, ∀ (metadata : Block (registers js reserve+1+6)) (source : Block (registers js reserve+1+1+1))
      (xs : List Unit) (φ : Word k → Nat → Word (width (r.bits xs.length))) (op : Arithmetic (width (r.bits xs.length)))
      (layers : List (Layer (r.bits xs.length))) (heads : ∀ L ∈ layers, L.heads ≤ K)
      (bit : Fin (xs.length*width (r.bits xs.length))),
      layers.map Layer.heads=hs → selected.value (fields xs.length)=bit.val →
      let n := xs.length
      let v := transformer n K φ op layers heads bit
      let M := budget js n+extraBound n
      (∀ d : Data (registers js reserve), d.Fits M → d.input=[] → d.regs (saved js reserve 0)=n →
        d.regs (saved js reserve 1)=v.inputs → d.regs (saved js reserve 2)=(port v.net v.selected).val →
        Supplies metadata source v.rows d M) →
      (routines js reserve metadata source).Emits xs (A*(n.log2+2)+2) (Prefix.encode v.focused.2) := by
  obtain ⟨A,run⟩ := writer_from_reserved_rows r k K hs selected reserve extraBound poly
  refine ⟨A,?_⟩
  intro metadata source xs φ op layers heads bit profile index
  dsimp only
  intro supply
  exact run metadata source xs φ op layers heads bit profile index
    (fun d fit empty len num tgt _ => supply d fit empty len num tgt)

#print axioms writer_from_reserved_rows

#print axioms writer_from_rows
#print axioms setup_transformer
end Threshold.Layout.TapeWriter.TransformerSetup
