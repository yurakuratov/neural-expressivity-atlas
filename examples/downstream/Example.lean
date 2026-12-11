import NNExpressivity

open NNExpressivity

example (xs : List Bool) :
    Threshold.Prefix.readCVP (Threshold.Prefix.cvp (decision xs.length).2
      (Research.ParityBitModel.raw (fun i => xs[i]?.getD false))) = some (finalParity xs) :=
  decidesFinalParity xs

example : finalParity [] = false := rfl
example : prefixParity (fun i => decide (i = 0)) 2 = true := by decide

open NNExpressivity.Tracking
open Research.TetrahedralGroup

example : TwoLayerConstruction a4z5Prefixes .indexed .full := indexed_prefix_products
example : Exclusion a4z5Prefixes .token .full := token_prefix_exclusion
example : a4z5Prefixes [] = [] := rfl
example : a4z5Prefixes [translate, cycle, unit] =
    [translate, mul translate cycle, mul translate cycle] := by decide
example : a4z5Prefixes [cycle, translate, unit] =
    [cycle, mul cycle translate, mul cycle translate] := by decide
example : mul translate cycle ≠ mul cycle translate := by decide
example : Mask.causal.visible [0, 1, 2] 0 = [0] ∧
    Mask.causal.visible [0, 1, 2] 2 = [0, 1, 2] := by decide

/-- A unit score counts visible keys. Returning that count for every visible key
makes the output sensitive to visibility in both reductions. -/
private def countVisibleTwice : Network Unit Int :=
  let head : Head Unit := ⟨fun _ _ => ⟨1, 0⟩, fun _ _ total => total⟩
  let layer : Layer Unit Int :=
    ⟨8, 127, [head], fun _ outputs => (outputs.head?.getD ⟨0, 0⟩).mantissa⟩
  .layer (.embed id) layer

example : evaluate .causal countVisibleTwice [(), (), ()] = [1, 4, 9] := by decide
example : evaluate .full countVisibleTwice [(), (), ()] = [9, 9, 9] := by decide
