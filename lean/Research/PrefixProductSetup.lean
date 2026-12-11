import Research.TrackingNetwork

/-! Finite-word tracking tasks and transformer execution with explicit visibility. -/
namespace NNExpressivity

/-- One left-to-right product per occupied position, including the current symbol. -/
def prefixProducts (unit : α) (mul : α → α → α) (xs : List α) : List α :=
  (List.range xs.length).map fun i => (xs.take (i+1)).foldl mul unit

namespace Tracking
open Research
open TetrahedralGroup (Symbol unit mul product)
export PositionlessAttention (Head Layer Network)

def a4z5Prefixes := prefixProducts unit mul

inductive Positions where | token | indexed
inductive Mask where
  | full | causal | prefixStrict | suffixInclusive | suffixStrict | selfOnly
  | prefixExcept (excluded : Nat → Nat → Bool)

/-- Decode an atlas self-attention mask. Exclusions use zero-based query and key indices. -/
def Mask.ofAtlasId (id : String) (excluded : Option (Nat → Nat → Bool) := none) : Option Mask :=
  match id with
  | "mask.full" => some .full
  | "mask.causal" => some .causal
  | "mask.causal-excluding-self" => some .prefixStrict
  | "mask.future" => some .suffixInclusive
  | "mask.future-excluding-self" => some .suffixStrict
  | "mask.self" => some .selfOnly
  | "mask.causal-except" => excluded.map Mask.prefixExcept
  | _ => none

abbrev Input (α : Type) : Positions → Type
  | .token => α
  | .indexed => Nat × α

def encode (xs : List α) : (p : Positions) → List (Input α p)
  | .token => xs
  | .indexed => xs.mapIdx fun i x => (i, x)

def Mask.visible (mask : Mask) (states : List σ) (i : Nat) : List σ :=
  match mask with
  | .full => states
  | .causal => states.take (i+1)
  | .prefixStrict => states.take i
  | .suffixInclusive => states.drop i
  | .suffixStrict => states.drop (i+1)
  | .selfOnly => (states[i]?).toList
  | .prefixExcept excluded =>
    ((states.take (i+1)).zipIdx.filter fun entry => !(excluded i entry.2)).map Prod.fst

/-- The same visible list feeds the score normalizer and contribution sum in atQuery. -/
def evaluate (mask : Mask) : Network α β → List α → List β
  | .embed f, xs => xs.map f
  | .layer prior layer, xs =>
    let states := evaluate mask prior xs
    states.mapIdx fun i query => layer.atQuery (mask.visible states i) query

theorem evaluate_full (net : Network α β) (xs : List α) :
    evaluate .full net xs = net.eval xs := by
  induction net with
  | embed => rfl
  | layer prior layer ih =>
    simp only [evaluate, Research.PositionlessAttention.Network.eval, ih, Mask.visible]
    apply List.ext_getElem <;> simp

def depth : Network α β → Nat
  | .embed _ => 0
  | .layer prior _ => depth prior + 1

/-- A length-indexed family may choose its state type, network and pointwise readout at each length. -/
structure Model (p : Positions) where
  State : Type
  net : Network (Input Symbol p) State
  read : State → Symbol

def run (m : Model p) (mask : Mask) (xs : List Symbol) :=
  (evaluate mask m.net (encode xs p)).map m.read

def Solves (task : List Symbol → List Symbol) (p : Positions) (mask : Mask)
    (family : Nat → Model p) : Prop := ∀ xs, run (family xs.length) mask xs = task xs

def TwoLayerConstruction (task : List Symbol → List Symbol) (p : Positions) (mask : Mask) : Prop :=
  ∃ family : Nat → Model p, (∀ n, depth (family n).net = 2) ∧ Solves task p mask family

def Exclusion (task : List Symbol → List Symbol) (p : Positions) (mask : Mask) : Prop :=
  ∀ family : Nat → Model p, ¬ Solves task p mask family

def indexedTracker (n : Nat) : Model .indexed :=
  ⟨Nat × Symbol, TrackingNetwork.tracker n, Prod.snd⟩

theorem indexed_prefix_products : TwoLayerConstruction a4z5Prefixes .indexed .full := by
  refine ⟨indexedTracker, fun _ => rfl, ?_⟩
  intro xs
  let x := fun i : Nat => xs[i]?.getD unit
  have take_eq (k : Nat) (hk : k ≤ xs.length) :
      (List.range k).map x = xs.take k := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i hi hj
      have bound : i < xs.length := by simp at hi; omega
      simp [x, List.getElem?_eq_getElem bound]
  have input : encode xs .indexed = TrackingNetwork.indexed xs.length x := by
    unfold encode TrackingNetwork.indexed
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have bound : i < xs.length := by simpa using hi
      simp [x, List.getElem?_eq_getElem bound]
  unfold run
  rw [evaluate_full, input]
  change ((TrackingNetwork.tracker xs.length).eval _).map Prod.snd = _
  rw [TrackingNetwork.network_A4Z5]
  apply List.map_congr_left
  intro i hi
  rw [take_eq (i+1) (List.mem_range.mp hi)]
  rfl

theorem token_prefix_exclusion : Exclusion a4z5Prefixes .token .full := by
  intro family solves
  let model := family 3
  apply PositionlessAttention.no_final_product model.net (fun s => (s.map model.read).getD unit)
  intro xs len
  have h := solves xs
  change ((evaluate .full (family xs.length).net xs).map (family xs.length).read) = a4z5Prefixes xs at h
  rw [len, evaluate_full] at h
  have last := congrArg (fun ys : List Symbol => ys[2]?) h
  have take_three : xs.take 3 = xs := by rw [← len, List.take_length]
  simpa [model, a4z5Prefixes, prefixProducts, len, take_three, product] using
    congrArg (fun v => v.getD unit) last

end Tracking
end NNExpressivity
