import NNExpressivity

open NNExpressivity

example (xs : List Bool) :
    Threshold.Prefix.readCVP (Threshold.Prefix.cvp (decision xs.length).2
      (Research.ParityBitModel.raw (fun i => xs[i]?.getD false))) = some (finalParity xs) :=
  decidesFinalParity xs

example : finalParity [] = false := rfl
example : prefixParity (fun i => decide (i = 0)) 2 = true := by decide
