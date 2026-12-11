import Research.ParityDecision
import Research.PrefixProductSetup

/-! Public entry points for the PARITY walkthrough and tracking-transformer setups. -/
namespace NNExpressivity

def finalParity (input : List Bool) : Bool := input.foldr Bool.xor false

def prefixParity (input : Nat → Bool) (i : Nat) : Bool :=
  ((List.range (i + 1)).map input).foldr Bool.xor false

export Threshold.Layout.TapeWriter.UniformTransformer (corollary_two_one)
export Research.ParityBitModel (layer run_bit)
export Research.ParityUniform (local_programs uniform_prefix_parity prefixes)
export Research.ParityDecision (decision uniform_decision_parity)

theorem decidesFinalParity (xs : List Bool) :
    Threshold.Prefix.readCVP (Threshold.Prefix.cvp (decision xs.length).2
      (Research.ParityBitModel.raw (fun i => xs[i]?.getD false))) = some (finalParity xs) :=
  Research.ParityDecision.decides_word xs

end NNExpressivity
