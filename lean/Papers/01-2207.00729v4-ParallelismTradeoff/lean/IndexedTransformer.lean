import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedFloatSum
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.IndexedParallel
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SerializedTransformer

/-! Indexed gate and source addresses for the entire simulation in §6.
Local functions are evaluated on one truth-table row at a time. -/
namespace Threshold.Layout
open SharedDNF (Circuit Word wordAt)
open SharedDNF.Embedding (address block offset)

def lookupArity (k : Nat) := max 1 (max k (2^k))

def embeddingIndex (r : Nat) (φ : Word k → Nat → Word m) :
    Indexed (.ofDNF (SharedDNF.Embedding.circuit r φ)) (lookupArity k) := by
  let query := fun t i j => if bit : j < m then φ (wordAt k t) i ⟨j,bit⟩ else false
  exact {
    read := fun base wire => lookupRow r k m base wire query
    correct := fun base wire => lookupRow_correct φ base wire query (fun _ _ j => by simp [query, j.isLt])
    bounded := fun base wire => lookupRow_arity r k m base wire query }

def localIndex (ports : Fin r → Fin k → Fin n) (f : Word k → Word m) :
    Indexed (Net.lookup ports f) (lookupArity k) :=
  (Indexed.wires _).seq (embeddingIndex r (fun v _ => f v))

/-- Connecting primary inputs changes only their source addresses. The NOT
and minterm gates retain their local indices even for two aliased inputs. -/
theorem rewire_row (C : Circuit k m) (ports : Fin k → Fin n)
    (base : Nat) (wire : Fin n → Nat) (j : Fin (Net.ofDNF C).size) :
    row (Net.ofDNF C) base (wire ∘ ports) j =
      row (Net.ofDNF (C.rewireInputs ports)) base wire j := by
  refine Fin.addCases (m := 0+C.negations) (n := C.terms+m) (fun g => ?_) (fun g => ?_) j
  · refine Fin.addCases (m := 0) (n := C.negations) (fun e => e.elim0) (fun t => ?_) g
    simp only [Net.ofDNF, row, Net.size, Circuit.rewireInputs, Fin.addCases_left, Fin.addCases_right]
    refine Row.eq_of_fields rfl rfl rfl ?_
    intro a b eq
    have ha : a.val = 0 := by have := a.isLt; change _ < 1 at this; omega
    have hb : b.val = 0 := eq ▸ ha
    simp [Row.ofGate, Gate.notGate]
  · refine Fin.addCases (m := C.terms) (n := m) (fun t => ?_) (fun o => ?_) g
    · simp only [Net.ofDNF, row, output, Circuit.rewireInputs, Net.size, Nat.add_zero,
        Fin.addCases_left, Fin.addCases_right]
      refine Row.eq_of_fields rfl (by simp [Row.ofGate, Gate.andGate]) (by simp [Row.ofGate, Gate.andGate]) ?_
      intro a b eq
      simp only [Row.ofGate, Gate.andGate, List.get_eq_getElem, List.getElem_map, eq]
      cases (C.termInputs t)[b.val]'(by simpa [Row.ofGate, Gate.andGate] using b.isLt) <;>
        simp [Net.literalPort, Circuit.rewireLiteral]
    · simp only [Net.ofDNF, row, output, Net.size, Circuit.rewireInputs, Fin.addCases_right]

def Indexed.rewireDNF {C : Circuit k m} (x : Indexed (.ofDNF C) A) (ports : Fin k → Fin n) :
    Indexed (.ofDNF (C.rewireInputs ports)) A where
  read base wire := x.read base (wire ∘ ports)
  correct base wire j := (x.correct base (wire ∘ ports) j).trans (rewire_row C ports base wire j)
  bounded base wire := x.bounded base (wire ∘ ports)

end Threshold.Layout

namespace SharedDNF.Transformer
open Threshold Threshold.Layout
open FloatAccumulator (width)
open AttentionHead (Arithmetic Score)

private def scoresIndex (n : Nat) (score : Score p) :
    Indexed (.ofDNF (AttentionScores.circuit n score)) (lookupArity (p+p)) :=
  (embeddingIndex (n*n) (fun v _ => AttentionScores.lookup score v)).rewireDNF AttentionScores.stateWire

private def sumsIndex (n s : Nat) :
    Indexed (AttentionNormalization.rowSums n s) (FloatSumCircuit.sumArity n s) :=
  (Indexed.wires _).seq ((FloatSumCircuit.sumLayout n s).parallel n)

private theorem arity_mono (h : a ≤ b) : lookupArity a ≤ lookupArity b := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  unfold lookupArity
  omega

/-- One bound on gate fan-in for all copies and all layers with at most K heads. -/
def simulationArity (k K n s : Nat) :=
  max (FloatSumCircuit.sumArity n s) (max (lookupArity k) (lookupArity (max 3 (K+1)*width s)))

private theorem local_fits (h : a ≤ max 3 (K+1)*width s) :
    lookupArity a ≤ simulationArity k K n s :=
  Nat.le_trans (arity_mono h) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

private def headIndex (k K n s : Nat) (op : Arithmetic (width s)) (score : Score (width s)) :
    Indexed (AttentionHead.circuit n s op score) (simulationArity k K n s) := by
  have triple := Nat.mul_le_mul_right (width s) (Nat.le_max_left 3 (K+1))
  let scores := (scoresIndex n score).enlarge (local_fits (k := k) (n := n) (K := K) (s := s) (by omega))
  let sum := (sumsIndex n s).enlarge (Nat.le_max_left _ _ : _ ≤ simulationArity k K n s)
  let ctx := (Indexed.fork (.wires id) scores).seq ((Indexed.wires id).fork ((Indexed.wires (Fin.natAdd (n*width s))).seq sum))
  let weight := (localIndex (AttentionHead.weightPorts n (width s)) (AttentionHead.weight op)).enlarge
    (local_fits (k := k) (n := n) (K := K) (s := s) (by omega))
  exact ctx.seq (weight.seq sum)

private def layerIndex (k K n : Nat) (op : Arithmetic (width s)) (L : Layer s) (h : L.heads ≤ K) :
    Indexed (L.circuit n op) (simulationArity k K n s) := by
  let heads := Indexed.bundle (fun i => AttentionHead.circuit n s op (L.score i)) (fun i => headIndex k K n s op (L.score i))
  have args := Nat.mul_le_mul_right (width s) (Nat.le_trans (Nat.succ_le_succ h) (Nat.le_max_right 3 (K+1)))
  let activation := (localIndex (Layer.ports n (width s) L.heads) L.activation).enlarge (local_fits (k := k) (n := n) args)
  exact ((Indexed.wires id).fork heads).seq activation

private def stackIndex (k K n : Nat) (op : Arithmetic (width s)) :
    (layers : List (Layer s)) → (∀ L ∈ layers, L.heads ≤ K) →
      Indexed (stack n op layers) (simulationArity k K n s)
  | [], _ => .wires id
  | L::tail, h => (layerIndex k K n op L (h L (by simp))).seq
      (stackIndex k K n op tail (fun l hl => h l (by simp [hl])))

def simulationIndex (K n : Nat) (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) (h : ∀ L ∈ layers, L.heads ≤ K) :
    Indexed (circuit n φ op layers) (simulationArity k K n s) :=
  ((embeddingIndex n φ).enlarge (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))).seq
    (stackIndex k K n op layers h)

/-- The same output circuit appears in all three conclusions: its emitted tokens
encode the focused network, evaluate to the requested bit, and preserve the
simulation's polynomial size and constant-depth bounds. -/
theorem indexed_simulation (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) (hp : width s ≤ c*n.log2) (hK : ∀ L ∈ layers, L.heads ≤ K)
    (i : Fin (n*width s)) :
    let C := circuit n φ op layers
    let out := Prefix.focus (Threshold.Layout.compile C) (port C i)
    let tokens := ((simulationIndex K n φ op layers hK).bitTokens i).trace
    tokens = Prefix.encode out.2 ∧
    (∀ x, Prefix.readCVP (tokens ++ Prefix.assignment x) = some (run op layers (embedded φ x) i)) ∧
    out.1+1-n*k ≤ sizeBound k K layers.length c n+1 ∧
    Prefix.levels out.2 (Fin.last out.1) ≤ 3+(9+2*(FloatSumCircuit.circuit n s).depth)*layers.length := by
  have eq := (simulationIndex K n φ op layers hK).bitTokens_correct i
  have sem := serialized_theorem_one φ op layers hp hK i
  exact ⟨eq, fun x => eq ▸ sem.1 x, sem.2⟩

/-- Envelope for the clock: polynomial in length for fixed token width,
head bound, layer count and precision coefficient. -/
def writerBound (k K d c n : Nat) :=
  max (n*k+1+sizeBound k K d c n) (max (FloatSumCircuit.writerBound c n)
    (max (lookupArity k) (max 1 (tableBound (max 3 (K+1)) c n))))

theorem simulation_clock (φ : Word k → Nat → Word (width s)) (op : Arithmetic (width s))
    (layers : List (Layer s)) (hp : width s ≤ c*n.log2) (hK : ∀ L ∈ layers, L.heads ≤ K)
    (i : Fin (n*width s)) :
    let ticks {t : Nat} (_ : UniformDNF.Schedule t Prefix.Token) := t
    ticks ((simulationIndex K n φ op layers hK).bitTokens i) <
      2^(3*((writerBound k K layers.length c n+1).log2+1)+3) := by
  let B := writerBound k K layers.length c n
  have size := (theorem_one φ op layers hp hK).2.1
  have addr : n*k+1+(circuit n φ op layers).size ≤ B :=
    Nat.le_trans (Nat.add_le_add_left size _) (Nat.le_max_left ..)
  have sum := (FloatSumCircuit.layout_bounds (Nat.le_refl n) hp).2
  have tab := table_le (Nat.le_refl (max 3 (K+1))) hp
  have arity : max 1 (simulationArity k K n s) ≤ B := by
    let args := max 3 (K+1)*width s
    have total : args+2^args ≤ tableBound (max 3 (K+1)) c n :=
      Nat.le_trans (Nat.le_add_right _ _) tab
    have ta := Nat.le_trans (Nat.le_add_right args (2^args)) total
    have tb := Nat.le_trans (Nat.le_add_left (2^args) args) total
    change max 1 (max (FloatSumCircuit.sumArity n s) (max (lookupArity k) (max 1 (max args (2^args))))) ≤ _
    dsimp only [B, writerBound]
    omega
  exact output_clock_fits (by omega) (by omega) arity addr

#print axioms indexed_simulation
#print axioms simulation_clock
end SharedDNF.Transformer
