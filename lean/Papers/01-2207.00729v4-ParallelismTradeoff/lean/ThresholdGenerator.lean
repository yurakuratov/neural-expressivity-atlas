import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.ThresholdWriterTape
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedTransformer
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.UniformGeneratorTape

/-! A tape-level reduction of the generator in Theorem 2 to local metadata
and source-address routines. Their code is fixed before choosing the unary
input length; their executions are charged to the same workspace bound. -/
namespace Threshold.Layout.TapeWriter
open SharedDNF.UniformDNF.Controller.CounterMachine
open SharedDNF (Word)

structure Instance where
  inputs : Nat
  outputs : Nat
  net : Net inputs outputs
  arity : Nat
  layout : Indexed net arity
  selected : Fin outputs

namespace Instance
def count (v : Instance) := min v.net.size ((port v.net v.selected).val-v.inputs)+1
def rows (v : Instance) : Fin v.count → Row :=
  outputRow v.inputs v.net.size (port v.net v.selected).val (v.layout.read (v.inputs+1) Fin.val)
def focused (v : Instance) := Prefix.focus (compile v.net) (port v.net v.selected)

theorem serialized (v : Instance) :
    List.replicate v.inputs Prefix.Token.input ++ (List.finRange v.count).flatMap (fun j => (v.rows j).tokens) =
      Prefix.encode v.focused.2 := outputRow_trace v.net v.selected _ (v.layout.correct _ _)
end Instance

/-- Nine additional registers suffice for the writer's input, gate and
argument loops. The caller can allocate further scratch space in R. -/
structure Routines (R : Nat) where
  setup : Block (R+9)
  metadata : Block (R+1+6)
  source : Block (R+1+1+1)

def Routines.writer (b : Routines R) := b.setup.seq (emitCircuit b.metadata b.source)

def cold (xs : List Unit) : Data R := ⟨xs,fun _ => 0⟩

def Routines.SuppliesFamily (b : Routines R) (family : Nat → Instance) (bound : Nat → Nat) : Prop :=
  ∀ xs : List Unit, let v := family xs.length
    ∃ d : Data R, Exec (bound xs.length) b.setup (cold xs) [] (start d v.inputs v.count) ∧
      Supplies b.metadata b.source v.rows d (bound xs.length)

private theorem fits_tail {d : Data R} (fit : (d.push a).Fits M) : d.Fits M := fun j => fit j.succ

theorem family_run {b : Routines R} (sup : b.SuppliesFamily family bound) (xs : List Unit) :
    let v := family xs.length
    ∃ d : Data R, Exec (bound xs.length) b.writer (cold xs)
      ((Prefix.encode v.focused.2).map symbol) (start d 0 0) := by
  let v := family xs.length
  obtain ⟨d,init,get⟩ := sup xs
  have fin := init.finish
  have input : v.inputs ≤ bound xs.length := fin 0
  have gates : v.count ≤ bound xs.length := fin (0 : Fin (_+1)).succ
  have scratch : (blank (d.push 0)).Fits (bound xs.length) := fits_tail (fits_tail fin)
  have fit : d.Fits (bound xs.length) := fun j => scratch j.succ.succ.succ.succ.succ.succ.succ
  have rows := emitCircuit_run get fit input gates (fun j => outputRow_valid _ _ _ _ j)
  rw [v.serialized] at rows
  exact ⟨d,Exec.seq init rows⟩

def Routines.Emits (b : Routines R) (xs : List Unit) (cells : Nat) (ts : List Prefix.Token) : Prop :=
  let writer := b.writer
  let entry := (writer.table Fin.succ 0).entry
  ∃ stop, Steps (physicalStep writer.tableProgram) (Within cells)
    (encode ((cold xs).atPC entry)) (ts.map symbol) stop ∧ physicalStep writer.tableProgram stop = none

/-- A fixed transition table emits a single-output circuit on unary input
and halts. The bound counts every visited cell on each binary work tape. -/
theorem family_tapes {cells : Nat → Nat} {b : Routines R} (sup : b.SuppliesFamily family bound)
    (space : ∀ n, (bound n).log2+2 ≤ cells n) (xs : List Unit) :
    b.Emits xs (cells xs.length) (Prefix.encode (family xs.length).focused.2) := by
  obtain ⟨d,exec⟩ := family_run sup xs
  obtain ⟨path,halt⟩ := compiled_run exec
  unfold Routines.Emits
  dsimp only
  rw [tableProgram_eq, (table_correct _ Fin.succ 0).1]
  exact ⟨_,path.mono (fun _ h i => Nat.le_trans (h i) (space _)),halt⟩

/-- A polynomial bound on the counters used by the three routines gives a
logarithmic bound on all work heads of the assembled generator. -/
theorem family_logspace {b : Routines R} (sup : b.SuppliesFamily family bound)
    (poly : ∀ n, bound n ≤ (n+2)^D) (xs : List Unit) :
    b.Emits xs ((xs.length.log2+2)*D+2) (Prefix.encode (family xs.length).focused.2) := by
  apply family_tapes sup (cells := fun n => (n.log2+2)*D+2) _ xs
  intro n
  have base : n+2 ≤ 2^(n.log2+2) := by
    have low := Nat.lt_log2_self (n := n)
    rw [Nat.pow_succ]
    omega
  let w := (n.log2+2)*D
  have cap : bound n ≤ 2^w := by
    dsimp [w]; rw [Nat.pow_mul]; exact Nat.le_trans (poly n) (Nat.pow_le_pow_left base D)
  change (bound n).log2+2 ≤ w+2
  by_cases zero : bound n = 0
  · have := Nat.log2_le_self (bound n); omega
  · have pos := Nat.two_pow_pos w
    have lim := (Nat.log2_lt zero).2 (show bound n < 2^(w+1) by rw [Nat.pow_succ]; omega)
    change (bound n).log2+2 ≤ w+2
    omega

/-- The array-backed interpreter produces tokens accepted by the raw CVP
parser. The time to halt may depend on the unary input. -/
theorem family_executable {b : Routines R} (sup : b.SuppliesFamily family bound) (xs : List Unit) :
    let v := family xs.length
    ∃ fuel syms, Generator.execute b.writer xs fuel = some syms ∧ syms.map token = Prefix.encode v.focused.2 ∧
      ∀ x : Word v.inputs, Prefix.readCVP (syms.map token ++ Prefix.assignment x) = some (v.net.eval x v.selected) := by
  let v := family xs.length
  let code := b.writer
  let entry := (code.table Fin.succ 0).entry
  obtain ⟨stop,path,halt⟩ := family_tapes sup (cells := fun n => (bound n).log2+2) (fun _ => Nat.le_refl _) xs
  obtain ⟨fuel,last,ran,_⟩ := Image.run_complete path halt (Image.boot entry xs) (Image.boot_correct _ _) []
  have decode (ts : List Prefix.Token) : (ts.map symbol).map token = ts := by
    induction ts <;> simp_all
  refine ⟨fuel,(Prefix.encode v.focused.2).map symbol,?_,?_,?_⟩
  · change Option.map Prod.fst ((Image.boot entry xs).run code.tableProgram fuel []) = _
    rw [ran]; rfl
  · exact decode _
  · intro x
    rw [decode]
    change Prefix.readCVP (Prefix.cvp v.focused.2 x) = _
    rw [Prefix.readCVP_last]
    exact congrArg some ((Prefix.focus_spec (compile v.net) x (port v.net v.selected)).1.trans (compile_eval v.net x v.selected))

/-- Instantiate the local addressing obligation with the actual embedding,
attention heads and layer stack of Theorem 1. -/
def transformer (n K : Nat) (φ : Word k → Nat → Word (FloatAccumulator.width s))
    (op : SharedDNF.AttentionHead.Arithmetic (FloatAccumulator.width s))
    (layers : List (SharedDNF.Transformer.Layer s)) (h : ∀ L ∈ layers, L.heads ≤ K)
    (i : Fin (n*FloatAccumulator.width s)) : Instance :=
  ⟨_,_,_,_,SharedDNF.Transformer.simulationIndex K n φ op layers h,i⟩

theorem transformer_executable {b : Routines R} (sup : b.SuppliesFamily family bound)
    (xs : List Unit) (φ : Word k → Nat → Word (FloatAccumulator.width s))
    (op : SharedDNF.AttentionHead.Arithmetic (FloatAccumulator.width s))
    (layers : List (SharedDNF.Transformer.Layer s)) (h : ∀ L ∈ layers, L.heads ≤ K)
    (i : Fin (xs.length*FloatAccumulator.width s))
    (instanceAt : family xs.length = transformer xs.length K φ op layers h i) :
    ∃ fuel syms, Generator.execute b.writer xs fuel = some syms ∧
      ∀ x : Word (xs.length*k), Prefix.readCVP (syms.map token ++ Prefix.assignment x) =
        some (SharedDNF.Transformer.run op layers (SharedDNF.Transformer.embedded φ x) i) := by
  have checked := family_executable sup xs
  dsimp only at checked
  rw [instanceAt] at checked
  obtain ⟨fuel,syms,run,_,sem⟩ := checked
  exact ⟨fuel,syms,run,fun x => (sem x).trans
    (congrArg some (congrFun (SharedDNF.Transformer.correct φ op layers x) i))⟩

#print axioms family_logspace
#print axioms transformer_executable
end Threshold.Layout.TapeWriter
