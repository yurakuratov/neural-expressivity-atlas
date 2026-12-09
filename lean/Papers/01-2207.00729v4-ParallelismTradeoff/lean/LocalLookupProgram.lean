import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.LookupPredicate

/-! A local lookup can be supplied as a one-tape transducer or directly
as a fixed block of the generator's binary-counter instructions. Both
backends must execute in the same space envelope and restore the caller. -/
namespace Threshold.Layout.LocalLookup
open SharedDNF (Word wordAt)
open SharedDNF.UniformDNF.Controller.CounterMachine
open CounterSelection (place)

abbrev Callback := {N : Nat} → (row width column : Fin N) → (base : Nat) →
  base+10 ≤ N → Block (N+5+1)

inductive Program (Q : Nat) where
  | tape (machine : SharedDNF.TapeDecider.Transducer Q)
  | registers (code : Fin Q → Callback)

instance : Coe (SharedDNF.TapeDecider.Transducer Q) (Program Q) := ⟨.tape⟩

def predicate (p : Program Q) (entry : Fin Q) : Callback :=
  match p with
  | .tape δ => fun row width col base room => CounterSelection.predicate δ entry row width col base room
  | .registers code => code entry

def Answers (p : Program Q) (space : Nat) (entry : Fin Q) (w : Word k) (bs : List Bool) : Prop :=
  match p with
  | .tape δ => SharedDNF.TapeDecider.Emits δ space entry (SharedDNF.TapeDecider.wordTape w) bs
  | .registers code => ∀ {N M} (row wid col : Fin N) (base : Nat) (room : base+10≤N)
      (s : Data N), row.val<base → wid.val<base → s.Fits M →
      (∀ j, s.regs (place base room j)=0) → 3^space≤M → (Q+2)*3≤M →
      ∀ hk : s.regs wid=k, (hk ▸ wordAt (s.regs wid) (s.regs row))=w →
      Exec M (code entry row wid col base room) ((Assign.store s).push 0) []
        ((Assign.store s).push (bs[s.regs col]?.getD false).toNat)

theorem predicate_at (δ : Program Q) (entry : Fin Q) (row width column : Fin N)
    (room : base+10 ≤ N) (xr : row.val < base) (kw : width.val < base)
    (s : Data N) (hs : s.Fits M) (fresh : ∀ i, s.regs (place base room i)=0)
    (bits : List Bool)
    (computes : Answers δ space entry (wordAt (s.regs width) (s.regs row)) bits)
    (cap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let bit := bits[s.regs column]?.getD false
    Exec M (predicate δ entry row width column base room) ((Assign.store s).push 0) [] ((Assign.store s).push bit.toNat) := by
  cases δ with
  | tape δ => exact CounterSelection.predicate_at δ entry row width column room xr kw s hs fresh bits computes cap labels
  | registers code => exact computes row width column base room s xr kw hs fresh cap labels rfl rfl

theorem predicate_run (δ : Program Q) (entry : Fin Q) (row width column : Fin N)
    (room : base+10 ≤ N) (xr : row.val < base) (kw : width.val < base)
    (s : Data N) (hs : s.Fits M) (fresh : ∀ i, s.regs (place base room i)=0)
    (F : Word (s.regs width) → List Bool) (computes : ∀ w, Answers δ space entry w (F w))
    (cap : 3^space ≤ M) (labels : (Q+2)*3 ≤ M) :
    let bit := (F (wordAt (s.regs width) (s.regs row)))[s.regs column]?.getD false
    Exec M (predicate δ entry row width column base room) ((Assign.store s).push 0) [] ((Assign.store s).push bit.toNat) :=
  predicate_at δ entry row width column room xr kw s hs fresh _ (computes _) cap labels

end Threshold.Layout.LocalLookup
