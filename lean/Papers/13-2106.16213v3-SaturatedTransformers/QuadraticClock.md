# A quadratic local clock permits a language outside quadratic time

For paper 13’s Appendix C model over exact rationals, with deterministic multitape bit machines and time measured on each function’s encoded input, the proposed inclusion fails at **T(m) = m²**. In fact every binary language in DTIME(n³) has a two-layer, one-head recognizer in this model. The deterministic time hierarchy supplies one such language outside DTIME(n²).

Lean checks this separation end to end. The proof uses CSLib Frontier’s deterministic multitape machines for the embedding, scoring, writing and decoding, and for the separating time hierarchy. Its endpoint exhibits one transformer together with every local clock certificate and the lower bound on its recognized language. [Closed counterexample](lean/QuadraticLocalModel.lean#L246)

[Appendix C definition and claimed inclusion](../../../materials/13-2106.16213-merrill-sabharwal-smith-saturated-transformers/appendix.tex#L36) · [Rational bit encoding](../../../materials/13-2106.16213-merrill-sabharwal-smith-saturated-transformers/SatAttnTC0-v2.tex#L183) · [Two-layer construction in Lean](lean/QuadraticClock.lean)

## A recognizer for any cubic-time binary language

Fix a binary language A with a deterministic machine D running in at most c n³ + k steps. Use width three, one full saturated head per layer, exact rational arithmetic and a first-position affine readout. Positions i run from 1 through n. All model functions and the machine D are fixed across lengths. The audit uses a separate constant answer for the empty word. Changing that one answer also preserves the time separation.

1. **Embed each bit.** At position i emit the triple $(w_i 2^{i-1}, [i=1], 2^{i-1})$. Write W for the little-endian integer whose n bits are the input word. Zero bits at either end are allowed.
2. **Gather the input.** All first-layer scores are zero. Every query therefore averages all positions. The first two coordinates of its head output are exactly W/n and 1/n. The activation copies those two coordinates. From its own residual it reads the bit length i of the third numerator and emits $2^{i^2}$ as its new third coordinate.
3. **Select the last position.** Each second-layer query scores a key by its third coordinate. These scores increase strictly with position. The unique winner is position n, so the selected state is exactly $(W/n, 1/n, 2^{n^2})$ at every query. Reduction to lowest terms preserves the last integer’s n² + 1 numerator bits.
4. **Decode and decide.** Recover n from the denominator of the marker 1/n. For a reduced first coordinate p/q = W/n, compute W as (p n) div q. Read exactly n low-order bits, adding high zeros as needed, then run D on the recovered word. The activation emits 1 for acceptance and 0 for rejection. The first-position test asks whether that coordinate is positive.

The large third coordinate is an integer with denominator one. Its binary representation is a one followed by n² zeros. The local computation gets that input length even with canonical reduction and no redundant storage.

## Time on encoded inputs

Let m be the total bit length passed to the local score or activation being evaluated. Length n always counts original input tokens. Fixed arity and linear-time framing of the coordinates contribute only constant factors. The paper interleaves the equally padded numerator and denominator fields of each rational.

| Operation | Multitape bit-machine implementation and bound |
|---|---|
| Position-dependent embedding | Subtract one from the binary position i. Convert that exponent to unary by scanning its binary digits and doubling the running place value. The work across all places is O(i + 1). A finite transducer writes both fields of the positive integer in one pass, including the denominator bits. Each embedding therefore takes O(n + 1) on an n-token input. [Embedding certificate](lean/QuadraticLocalModel.lean#L140) |
| Scores | Emit zero in layer one. In layer two copy the key’s carrier field. Both take O(m + 1) time on the encoded coordinates. |
| First activation | Copy the pooled mass and marker. Extract the significant numerator width b from the residual’s carrier, square b by binary shift-and-add, then write the rational integer $2^{b^2}$ in time linear in its numeric exponent. Since b ≤ m, all three operations together take O((m + 1)²). [Field expansion](lean/RationalFieldMachines.lean#L215) |
| Second activation, preprocessing | Read both lanes of the selected rationals and normalize high zero bits. From the marker denominator r and carrier numerator width B compute a safe output length: r when r² ≤ B, zero otherwise. Compute the nonnegative part of floor(p r/q) using its sign, binary multiplication, and long division. Pad and take exactly the safe number of low bits. The guard bounds allocation even for off-run states. Multiplication has linear-sized output, so the subsequent quadratic division preserves the quadratic time bound. [Decoder certificate](lean/QuadraticLocalModel.lean#L124) |
| Second activation, decision | The recovered length r satisfies r² ≤ B ≤ m. Therefore c r³ + k ≤ c (m + 1)² + k. Use the fixed decider’s finite control and tapes directly on the copied word. Preprocessing and decision together take O((m + 1)²). |

On every nonempty network input the guard succeeds because B = n² + 1. The time certificates quantify over every encoded rational state, including negative coordinates and states on which the guard fails. Lean uses a one-bit sign followed by the interleaved, equally padded fields of a reduced fraction. The fixed-arity tuple uses self-delimiting framing. [Field encoding and width](lean/RationalFieldMachines.lean#L196)

## Why this disproves a language inclusion

The deterministic multitape hierarchy gives a binary language A in DTIME(n³) outside DTIME(n²). Apply the construction to its fixed cubic-time decider. Any quadratic-time decider for this transformer's language would decide A in quadratic time because the two answers agree on every word. This excludes **every** such decider, including one that never evaluates the transformer. For this rational quadratic setting the containment is strict: DTIME(n²) ⊊ AHAT(ℚ, m²), since every quadratic-time language is also decidable in cubic time. One datatype and one clock suffice to refute the universal upper inclusion. The reverse inclusion for all clocks and datatypes remains a separate question. Theorem 5 uses a different, size-preserving model. [Hennie and Stearns, time hierarchy](https://www.cs.toronto.edu/tss/files/papers/HennieStearns66.pdf) · [Pinned Lean hierarchy theorem](https://github.com/cslib-community/cslib-frontier/blob/15add5fb895eaf6d4ea9b52deb5c29f37a4d0e98/CslibFrontier/Computability/Complexity/Classes/Hierarchy/Polynomial.lean)

## Dyadic floats

Theorem 2 also quantifies over dyadic floats. At the same quadratic local clock a separate two-layer recognizer uses four dyadic coordinates, one full saturated head per layer, fixed functions across lengths, and the first-position threshold. For every positive tie count the truncated reciprocal in Appendix A reduces to a unit fraction with a power-of-two denominator. Write this fraction as 1/K, and let W be the little-endian integer formed by the input bits. [Reciprocal lemma](lean/DyadicQuadraticClock.lean#L22)

1. The first head assigns equal scores. Pooling the bits and a first-position marker gives W/K and 1/K. At one-based position i the activation also keeps the integer 2^(i−1) and writes the integer 2^(i²).
2. The second head selects the unique largest carrier, at position n. Its four coordinates now supply W/K, 1/K, 2^(n²) and 2^(n−1). The numerator width of the last field gives the true length n, even when two different lengths share a rounded weight. Multiplying W/K by the marker denominator recovers W. Reading exactly n bits preserves trailing zeros. [Checked input recovery](lean/DyadicQuadraticClock.lean#L105)
3. Before decoding an arbitrary state, the last activation checks that the square of the requested length fits in the carrier’s numerator width. This bounds preprocessing and the cubic-time decision by O(m²) on m local input bits. The empty word receives its own fixed answer. The closure and clock proofs cover the actual truncated weights, all four coordinates, the fixed scoring functions and the Boolean readout. [Cubic-language construction](lean/DyadicQuadraticClock.lean#L258)

Applying the deterministic time hierarchy gives a recognized language outside DTIME(n²) also for dyadics. Both calculations concern the Appendix C local clocks. Theorem 5 has a separate size-preservation hypothesis. [Dyadic counterexample](lean/DyadicQuadraticClock.lean#L276)

## Lean verification

The root project pins Lean 4.37.0-rc1 and CSLib Frontier. Run the following command from the repository root.

```sh
lake build
```

- `selected_state`, `selected_carrier_width` and `decode_selected` prove the two head computations, the canonical width and exact recovery at every nonzero length.
- `expand_width`, `decoder_budget` and `decider_clock` check the storage and budget calculations, including the guard on arbitrary local values.
- `recognized_outside_quadratic` exhibits a language outside Frontier’s native DTIME(n²), a native cubic-time machine computing its decider, and equality of its answers with this fixed architecture on all words.
- `padded_bit_machine` proves that every cubic-time binary language has a native quadratic-time decider on the padded bit tape of length n² + 1. Its time bound holds on every tape input.
- [Rational field machines](lean/RationalFieldMachines.lean) prove linear-time field reads and power writing in the numeric exponent, quadratic-time expansion in the local input length, and quadratic-time multiplication followed by division.
- [Guarded decoder](lean/QuadraticLocalModel.lean#L124) proves the time of the complete decoder on canonical states. The machine checks the binary length before converting to unary or allocating the recovered word.
- [Cubic recognition](lean/QuadraticLocalModel.lean#L236) supplies a recognizer with every clock for each cubic-time language. [Theorem 2 counterexample](lean/QuadraticLocalModel.lean#L246) applies the strict time hierarchy to that construction. The endpoint takes no hypotheses.
