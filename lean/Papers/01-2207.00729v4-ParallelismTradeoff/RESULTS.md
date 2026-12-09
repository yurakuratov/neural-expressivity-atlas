# Proof status for Merrill and Sabharwal, arXiv:2207.00729v4

Run `lake build` at the project root. The Lean version is pinned in
`lean-toolchain`. The default build checks the modules below with warnings
treated as errors. The axiom reports are emitted during the build. Paper module filenames below are relative to [lean/](lean/).

On 2026-12-05 a clean default build with Lean 4.19.0 compiled all 197 source
modules (193 paper modules and four shared core modules). Across all 351 axiom reports, the only dependencies listed were `propext`,
`Classical.choice` and `Quot.sound`.

## Status of the paper’s numbered results

All twelve numbered statements have a Lean proof or a checked counterexample under the interpretations in the table. Nine have positive proofs. Lemmas 2 and 4 have counterexamples with the printed quantifiers or numeric extrema. Lemma 3 fails with exact Appendix A coordinates and also under the exact-rational, fixed-width binary-threshold interpretation of §7. The positive proofs of Theorem 3 and Corollary 3.1 use the general §4 model and a separate construction at depth one.

Each row summarizes one statement in [the paper](../../../materials/01-2207.00729v4-sabharwal-parallelism-tradeoff.pdf). The paper-proof column assesses the argument as written. The Lean column gives the scope of the checked theorem or counterexample. The hypotheses in each row identify the circuit encoding, precision rule, and machine model used by its Lean declarations.

| Paper result | What the paper claims | Status of the paper’s proof | What we proved in Lean |
| --- | --- | --- | --- |
| Lemma 1 (§5) | Any function on logarithmically many bits has a depth-3 AND/OR circuit of the stated size, allowing input negations. | [Construction verified][lemma_one_compile] at integer input width. The outputs share one conjunction per possible word. | [Proved for every integer width][lemma_one]. The same circuit computes the function with exactly `k + 2^k + m` gates and depth at most 3. The [rounded logarithmic bound][lemma_one_log_width] covers natural `c` and positive `n`. |
| Theorem 1 (§5) | A log-precision, depth-`d` transformer has a polynomial-size non-uniform threshold circuit of depth at most `3 + (9 + 2·dSum)·d`. | [Layer induction verified][theorem_one] with signed-magnitude summation and specified local functions for scoring, division, multiplication, and activation. | [Proved in that model][theorem_one], including equality on every input and both resource bounds for the same circuit. |
| Corollary 1.1 (§5) | Every log-precision transformer has a non-uniform TC⁰ circuit family. | [Deduction verified][corollary_one_one] from the non-uniform simulation. | [Proved in the model of Theorem 1][corollary_one_one] for multiple outputs indexed by token length, including the finite prefix before the precision bound applies. |
| Lemma 2 (§6) | One machine given only unary length `n` generates depth-3 circuits for every width constant `c` and a linear-space computable function. | [Fails with the printed quantifiers][no_generator_for_all_widths]. At `n = 2` the output has a fixed number of input ports while the required width grows with `c`. | [Refuted for one generator covering all widths][no_generator_for_all_widths]. For fixed natural `c` and output width `m`, [generation in logarithmic space][linear_space_generator] and the [positive-length gate bound][linear_space_size] are proved at width `floor(log₂(n^c))`. |
| Theorem 2 (§6) | The simulation of Theorem 1 is logspace-uniform with the same depth bound. | [Verified in the effective signed-magnitude model][theorem_two_full]. The architecture is fixed, the field precision is affine in the integer logarithm of token length, and the specified local functions have fixed space-bounded transducers. | One machine on unary length [emits the whole circuit][theorem_two_full]. At each designated port it computes the corresponding transformer state bit with depth at most `3 + (9 + 2·dSum)·d`. The [single-output version][theorem_two] emits a prefix that the circuit-value parser evaluates to the selected bit. |
| Corollary 2.1 (§6) | Every log-precision transformer has a uniform TC⁰ circuit family. | [Deduction verified][corollary_two_one] for the fixed architecture, precision rule and local transducers of the uniform simulation. | [Proved in that model][corollary_two_one]. A single logspace machine generates a polynomial-size circuit at every token length, including zero. Every output bit has depth at most `3 + 49·d`, since the summation circuit has depth at most 20. |
| Lemma 3 (§7) | A depth-`2d` transformer with the specified embeddings, attention, and pooling evaluates any serialized depth-`d` threshold circuit. | [First-layer routing step refuted][no_nearest_argument_head] for one unmasked saturated head with exact dot products. With Appendix A floats and exact fractional coordinates, [no such embedding exists on all depth-one circuit inputs][no_exact_float_embedding]. | [Refuted under exact Appendix A scalar semantics][no_exact_float_embedding]. Also [refuted for exact rational matrices, saturated attention and coordinatewise binary linear thresholds][rational_depth_one]. At depth one, every fixed finite first layer admits a simple OR circuit and two assignments that force the same two-layer prediction. The result covers [length-dependent coefficients][rational_length] and [circuit-designated readout queries][rational_gate]. [Rounded positions can recover the index][packed_position]. |
| Theorem 3 (§7) | Depth-`2d` transformers solve the circuit value problem for depth-`d` TC⁰ circuits. | **Depends on Lemma 3.** The restricted evaluator fails under [exact dyadic embedding][no_exact_float_embedding] and [exact rational binary-threshold pooling][rational_depth_one]. Theorem 3 allows general similarity and pooling. | [Proved in the general signed-magnitude model][prefix_network]. One fixed stack for each `d` evaluates every valid prefix encoding whose final node has level at most `d`, at exactly `2d` layers. The [two-layer evaluator][depth_one] reads the raw tokens using general similarity, finite-precision normalized attention and bounded local activation. |
| Corollary 3.1 (§7) | One depth-`2d` transformer follows any depth-`d` TC⁰ circuit instruction. | [Reduction verified][instruction_following] assuming an evaluator at that depth. | [Proved for every depth][all_instructions]. The same depth-`2d` stack follows every family of prefix-form circuit instructions at that depth, including families that depend arbitrarily on input length. |
| Corollary 3.2 (§7) | Non-uniform TC⁰ is contained in the transformer class with polynomial advice, `T/poly`. | The paper’s [prefix reduction][polynomial_advice] assumes the evaluator of Lemma 3. | [Proved independently for simple threshold DAGs][advice_language] in the signed-magnitude model with general binary similarity. One transformer at each fixed depth bound evaluates every family given its polynomial binary advice. The construction has [fixed logarithmic-space local machines][advice_local] and uses at most `2(D+2)` layers for depth bound `D`. |
| Lemma 4 (Appendix A) | The float-to-integer conversion followed by truncation has the stated relative-error bound for every in-range input. | [Fails under the printed numeric extrema][printed_range_counterexample]. An admissible positive input reaches the overflow branch. | [Refuted under those extrema][printed_range_counterexample]. At field width 4 the relative error is 7/8 against a bound of 1/4. The [signed-magnitude version][lemma_four_signed_magnitude] is proved for field width at least 2. |
| Lemma 5 (Appendix A) | Log-precision iterated addition has polynomial-size, constant-depth uniform threshold circuits. | [Proved for the effective signed-magnitude family][lemma_five]. Fix the logarithmic field-width rule and a formula for the operand count `k ≤ n` before choosing the machine. The formal sum performs one truncation after exact signed integer addition. | A [standalone logspace machine][sum_emits] on unary `n` generates a circuit on exactly `k` input words. Lean proves equality with the specified sum on every assignment, polynomial size, consecutive output addresses, and depth at most 22 after serialization. The theorem includes zero operands and length zero. |

**Maintaining this table.** When a proof change establishes a stronger result, fixes a gap, or supplies a counterexample, update the affected row and its dependent rows in the same change. Record the hypotheses and the remaining obligation, and refresh the declaration links when source lines move. Promote a status to proved or refuted after checking the relevant Lean target and inspecting the declaration’s axiom report. Update the dated full-build record above when a new full build has been verified.

[rational_depth_one]: lean/FractionalMatrices.lean#L118
[rational_gate]: lean/FractionalDepthOne.lean#L135
[rational_length]: lean/FractionalDepthOne.lean#L200
[prefix_network]: lean/PrefixDepthBound.lean#L141
[depth_one]: lean/DepthOnePrefix.lean#L109
[all_instructions]: lean/PrefixDepthBound.lean#L133
[advice_language]: lean/AdviceLanguage.lean#L47
[advice_local]: lean/PolynomialAdvice.lean#L128
[lemma_five]: lean/UniformFloatSum.lean#L93
[sum_emits]: lean/UniformFloatSum.lean#L28
[sum_output_address]: lean/UniformFloatSum.lean#L63
[standalone_reads]: lean/StandaloneSumReader.lean#L115
[theorem_two]: lean/UniformTransformer.lean#L59
[theorem_two_full]: lean/FullTransformerFamily.lean#L107
[corollary_two_one]: lean/FullTransformerFamily.lean#L138
[supplies_net]: lean/PrefixWriterCallbacks.lean#L63
[lemma_one_compile]: lean/SharedDNF.lean#L134
[lemma_one]: lean/SharedDNF.lean#L141
[lemma_one_log_width]: lean/SharedDNF.lean#L148
[theorem_one]: lean/Transformer.lean#L163
[corollary_one_one]: lean/NonuniformTC0.lean#L109
[no_generator_for_all_widths]: lean/CircuitSerialization.lean#L93
[linear_space_generator]: lean/LinearSpaceGenerator.lean#L136
[linear_space_size]: lean/LinearSpaceGenerator.lean#L152
[family_logspace]: lean/ThresholdGenerator.lean#L84
[transformer_executable]: lean/ThresholdGenerator.lean#L135
[indexed_simulation]: lean/IndexedTransformer.lean#L116
[dispatched_scores]: lean/DispatchedLookup.lean#L333
[earlier_regions]: lean/DispatchedLookup.lean#L396
[no_nearest_argument_head]: lean/FractionalAttention.lean#L95
[no_exact_float_embedding]: lean/FractionalCoordinates.lean#L26
[packed_position]: lean/FractionalCoordinates.lean#L70
[fractional_position_off_grid]: lean/FractionalAttention.lean#L122
[finiteRounds_readCVP]: lean/ThresholdMean.lean#L129
[readCVP_correct]: lean/ThresholdSerialization.lean#L194
[instruction_following]: lean/CircuitAdvice.lean#L110
[polynomial_advice]: lean/CircuitAdvice.lean#L121
[printed_range_counterexample]: lean/FloatAddition.lean#L46
[lemma_four_signed_magnitude]: lean/FloatAddition.lean#L160
[unpack_correct]: lean/FloatSumCircuit.lean#L118
[cost]: lean/FloatSumCircuit.lean#L174
[poly_size]: lean/FloatSumCircuit.lean#L231
[sumLayout_clock]: lean/IndexedFloatSum.lean#L122
[setup_transformer]: lean/TransformerWriterSetup.lean#L191
[writer_from_rows]: lean/TransformerWriterSetup.lean#L263
[dispatched_literals]: lean/DispatchedArithmetic.lean#L118
[dispatched_selection]: lean/DispatchedSelection.lean#L162
[truncation_previous]: lean/DispatchedTruncation.lean#L168
[dispatched_truncation]: lean/DispatchedTruncation.lean#L223
[dispatched_columns]: lean/DispatchedAdder.lean#L100
[projection_coordinates]: lean/AdderProjectionAddress.lean#L148
[prepared_projections]: lean/AdderProjectionReader.lean#L48
[dispatched_integer_adder]: lean/DispatchedIntegerAdder.lean#L123
[dispatched_sum]: lean/DispatchedSum.lean#L32
[dispatched_transformer]: lean/DispatchedTransformer.lean#L51
[saved_transformer]: lean/SavedTransformerReader.lean#L79
[normalize_run]: lean/WriterNormalization.lean#L30
[writer_reserved]: lean/TransformerWriterSetup.lean#L223
[sum_all_gates]: lean/SumCoverage.lean#L104
[full_sum_cover]: lean/SumCoverage.lean#L122
[routed_contribution_reader]: lean/DispatchedContribution.lean#L97

## Consequences discussed outside the numbered statements

Section 2 uses the uniform simulation to compare transformers with complete problems. Lean checks the conditional inference. If every transformer language belongs to the upper-bound class, that class is closed under the chosen reductions, and a larger class has a language outside the upper bound, its hard problem cannot have a transformer recognizer. The separations and the problem-specific hardness results cited by the authors enter as hypotheses. [Reduction and exclusion](lean/ComplexityConsequences.lean#L19)

After Corollary 3.2, the paper observes that advice can encode undecidable languages. The formal witness assigns one bit to each length by diagonalizing against the finite deterministic tape machines in the project. A one-gate non-uniform family recognizes the witness, so Corollary 3.2 gives one fixed classifier with polynomial advice. [No tape recognizer](lean/AdviceSeparation.lean#L100) · [Advice classifier](lean/AdviceSeparation.lean#L112)

## The width parameter in Lemma 2

The statement quantifies over the machine before the width constant `c`.
Definition 5 supplies only the unary problem length to the machine. At
`n = 2`, one output has a fixed finite number of input ports, whereas
`c log₂ 2` ranges over every positive integer even using integer constants.
Lean checks that no such encoder can supply enough ports for all these
widths. The construction in the proof can instead be studied with the width
rule fixed when choosing the machine.

For a fixed natural exponent `c` and positive `n`, the checked width rule is
`k = floor(log₂(n^c))`. The generator counts through binary row numbers. A
selected row `r` contributes the unary pointer to gate `2k + r`. The trace
equals the serialization of a circuit computing every bit of `f` with
`k + 2^k + m` gates at depth at most three, including the empty-width cases.

The controller has fixed finite control and a fixed number of binary
registers. `dataBits_bound` accounts for the register file, five input words,
a clock and a stop word. Its bound is `O(k + log(m+1) + 1)`. The register
instructions include arithmetic, binary digit tests and a call returning
one bit of `f`. The tape-level construction below compiles the same
controller expressions and the same tick schedule.

### Unary input and work tapes

`Width.unary_width` in `UnaryWidth.lean` gives one fixed finite machine
for each natural exponent `c`. From blank work tapes and unary input of
length `n`, it halts with `k = floor(log₂(n^c))` and `2^k` on two
designated tapes, in ordinary little-endian binary. Lean checks every
intermediate work-head position. Each work tape visits at most
`(c+1)*(floor(log₂ n)+1)+2` cells, and the number of tapes is fixed
when choosing `c`. The proof includes the empty input and zero exponent.

`BinaryCounterTape.lean` gives the finite transition table for increment
and decrement. `CounterMachine.simulate` in `CounterMachine.lean` proves
that any unit-counter execution bounded by `M` has the same output trace
on binary work tapes, visiting at most `floor(log₂ M)+2` cells per tape.
`CounterBlocks.lean` assembles branches and loops into that machine.
`UnaryPower.lean` counts the unary input and computes `n^c`. The width
initializer then counts powers of two, doubling the row count and
incrementing the width each time it reaches the next power.

### Halting runs of the circuit generator

`fixed_exponent_generator` in `UniformGeneratorTape.lean` composes the unary
initializer, the stop-clock calculation, and every tick of the DNF writer.
For fixed natural exponent `c`, output arity `m`, and a supplied query
block, the machine's transition table is independent of unary input length
`n`. It has a fixed number of work tapes. Every tape visits at most
`A*(floor(log₂ n) + floor(log₂(m+1)) + 1)` cells for a constant `A`
independent of `n`. On halting, the output trace is the serialization of
one circuit computing the requested function on exactly `k=floor(log₂(n^c))`
input bits. The same circuit has exactly `k + 2^k + m` gates and depth
at most three.

`CounterArithmetic.lean` implements addition, multiplication, truncated
subtraction, quotient, remainder, strict comparison, and bit lookup by
unit counter instructions. The division routines cover a zero divisor.
`CounterExpressions.lean` and `CounterController.lean` compile the
expression trees and branches used in the generator, restoring scratch
registers before the next branch or tick.

### From a linear-space function to its query routine

`linear_space_generator` in `LinearSpaceGenerator.lean` discharges the
bit-query hypothesis of `fixed_exponent_generator`. Its source is one
deterministic finite transition table for the whole function. On a
`k`-bit input the source must halt, emit the specified output bits in
order, and use at most `L*(k+1)` cells. The formal model has one two-way
input/work tape and a write-only output. Its tape alphabet is 0, 1, and 2.
The input bits are bracketed by 2, blanks are 0, and the initial head
is on the left delimiter. The tape bound includes the input.

`TapeDecider.lean` represents the cells to the left and right of the head
as two base-three integers. A stack of length `s` fits below `3^s`.
Moving the head pushes a digit on one stack and pops one from the other.
`CounterAssignments.lean` checks the unit-counter instructions for these
operations, including all intermediate values and scratch registers.

`outputQuery_run` in `TapeOutputQuery.lean` simulates the transition
table using an extra counter holding the requested output index. Every
emitted bit reduces the count until the selected bit is reached. If the
source halts first, the query returns false. The query program is independent
of the output width and never stores the output string.

For fixed natural exponent `c` and fixed output width `m`, the resulting
generator runs on unary length `n` with no function-query oracle. It emits
a circuit on `k = floor(log₂(n^c))` inputs with exactly `k + 2^k + m` gates
and depth at most three. Each work tape uses at most
`A*(floor(log₂ n) + floor(log₂(m+1)) + 1)` cells for a constant
independent of `n`. The executable version proves the size bound
`k + n^c + m` for positive `n`. The empty unary input retains the
exact integer-width gate count.

The executable `Generator.execute` uses the materialized instruction
table and finite work tapes. `instructions_get` proves that each array
entry agrees with the symbolic assembler, and `Image.step_correct` proves
that each executable step agrees with the tape model. For `c=1`, direct
executions at `(n,m)=(0,0),(1,2),(2,1)` halted after 1,734, 19,014,
and 490,749 transitions. Their traces exactly matched the reference
serialization at lengths 1, 3, and 13 tokens.

## Section 6 serialization and uniform generation

For each output bit, `serialized_theorem_one` proves that the reference
interpreter applied to the serialized circuit and input returns that bit.
The serialization preserves the depth bound in Theorem 1 and adds at most
one gate to its size bound. This accounts for a shared true gate. For
example, an empty OR computes false, but its threshold of one exceeds the
arity allowed by the grammar. The writer can encode false by negating true.

`outputStream_correct` in `ThresholdStream.lean` verifies the emitted token sequence given an
indexed gate description. `streamTicks_le` bounds the writer's clock length
by a cubic polynomial in the size, address and arity bounds. This clock
counts calls to the gate description. The workspace needed to compute the
description is a separate obligation.

`lookupStream_correct` in `UniformLookup.lean` verifies the emitted
serialization of parallel Lemma 1 lookup circuits given a correct output-bit
query. A binary row index supplies the literal bits. An output gate finds
its incoming wires by scanning the row indices and counting matches.
`countsStream_correct` in `UniformColumns.lean` verifies the writer for
the weighted column counts of the integer adder, including repeated input
wires. `contributionBit_correct` in `FloatAccumulator.lean` proves a
bit query for each summand's shifted signed contribution. `IndexedIntegerAdder.lean` extends this construction to the complete integer
adder, including the projections from adjacent column totals, carry intervals,
and digit selection.

`sumLayout_tokens` and `sumLayout_bit` in `IndexedFloatSum.lean` verify the
full Appendix A writer through both signed accumulators, truncation, and
sign selection. For each output bit, the prefix parser returns the
corresponding bit of the packed sum. `sumLayout_cost` bounds this
single-output circuit by depth 20 and at most `polynomialBound c N + 1`
gates for `n ≤ N` and precision at most `c * floor(log₂ N)`.
`sumLayout_clock` bounds the bits needed for the emission clock by
`3*(floor(log₂(writerBound c N + 1))+1)+3`, where the envelope is
polynomial in `N` for fixed `c`. The output-gate tape reader below computes
absolute source addresses. The internal contribution lookup OR gates have a bounded tape routine
that derives their coordinates from the absolute gate address. The [sum reader][dispatched_sum] covers the other internal arithmetic stages in the transformer as well.

### Complete transformer layout and tape writer

`IndexedParallel.lean` proves a gate-by-gate address translation for copies
of a circuit. The gate's bank determines its copy number and local index.
The translation preserves the order of incoming wires, including repeated
sources and direct inputs. `indexed_simulation` in `IndexedTransformer.lean`
applies this to the embedding, attention heads, row sums, residual connections,
activations and layer stack. For each selected output, the writer emits exactly
the focused prefix encoding. The proof checks its Boolean result, adds at most
one gate to Theorem 1's bound, and preserves the depth bound.
`simulation_clock` bounds the clock of that indexed writer at logarithmic precision.

`ThresholdWriterTape.lean` implements the grammar writer as a finite program.
It counts out input symbols, threshold digits and unary pointers. A fixed
one-to-one relabeling translates its six output symbols into the paper's
threshold grammar. `ThresholdGenerator.lean` isolates three executable routines
needed for a family with a designated output bit at each length. The first
reads unary input and prepares the input and gate counts and any working data.
The second supplies the threshold direction, cutoff and fan-in fields for
one row. The third supplies one argument's source address. Each routine
must establish its result and bound its intermediate counter values.

`family_logspace` proves that if all counters stay below or equal to
`(n+2)^D`, the assembled writer halts and emits the exact selected
circuit using at most `D*(floor(log₂ n)+2)+2` cells per work tape.
`transformer_executable` connects that writer's array-backed execution
to the selected transformer output bit.

[The raw gate reader][dispatched_transformer] now covers the entire transformer. For a fixed architecture,
width rule, and space-bounded transducers for the local functions, Lean proves a common logarithmic
work-tape bound for every gate address and wire query. Slot zero also returns the direction,
cutoff and fan-in for a gate with no arguments. The [binary-length version][saved_transformer]
uses a polynomial counter bound, leaves the caller’s physical input intact and resets the
extra length counter. This allows repeated calls during serialization.

The [normalization program][normalize_run] preserves a raw threshold row when its cutoff is
within its fan-in. Otherwise it emits the fields of the constant gate specified by
`Row.normalized`, including the source of the shared true wire when required. An execution
check compared 36 physical queries with Lean’s row semantics across 24 rows. It covered both
threshold directions, fan-ins 0, 1 and 3, and cutoffs 0, 1, 3 and 4. The [writer setup][writer_reserved]
makes a zeroed private register region available to the callbacks. The [callback proof][supplies_net]
checks the initial anchor row, the translation from row and argument counters to reader requests,
the exported fields and the restoration of private registers between calls.

### Initializing the prefix writer from unary length

`TransformerSetup.setup_transformer` starts on blank work tapes and produces
the exact header consumed by `emitCircuit`. For a fixed architecture and a
formula selecting a valid final-state bit, it computes the input count, the
absolute address of the bit, and the number of gates through that address,
including the shared true gate. It initializes both countdowns, clears the
seven other header slots and saves the length, input count and target address
for the callbacks. The bound is logarithmic in the unary input length.

`TransformerSetup.writer_from_rows` composes that setup with the prefix
writer. Given bounded callbacks for the normalized row metadata and wire
sources, the machine halts after emitting exactly the serialization of the
circuit focused on the selected bit. The [selected-bit simulation][theorem_two]
supplies the callbacks. The [whole-network generator][theorem_two_full] sets the final
address to the last physical gate and emits the exact encoding of the compiled
network even when the output is empty. The designated ports follow the order
of the transformer state bits. The [uniform family theorem][corollary_two_one]
bounds every such port and the size of the emitted circuit at every length.

Three executions of the setup machine checked the twelve live and saved
registers against the actual output port and gate count. The fixtures covered
a zero-bit input token, the last bit of two four-bit states, and an interior
bit after a headless layer. The corresponding gate counts were 3, 15 and 25.

### Lookup gate fan-in and wire addresses on work tapes

`lookup_wires_space` in `LookupWiresTape.lean` implements two of the writer’s
queries for the OR gates of a repeated, position-independent local function.
One fixed program handles all copies and all output columns. For a supplied
gate and wire ordinal it returns the exact fan-in, including zero, and the
absolute source address for an in-range ordinal. The proof identifies both
registers with the corresponding fields of the actual circuit gate.

The program starts from registers containing the width, row count, output
column, first conjunction address and requested ordinal. `CounterSelection`
counts the matches while scanning candidates in increasing order.
`LookupPredicate` obtains each candidate bit by running the finite transducer
for the local function. `ReversedTapeInput` proves that the transducer sees
the word in the bit order used to number the circuit’s truth-table rows.
Given the numeric bounds in the theorem and a local transducer using at
most `b` cells, each of the 24 binary work tapes visits at most `2*b+2` cells.
`bank_logspace` in `LookupBankTape.lean` starts one step earlier. Given
the copy count, input and output widths, bank base, bank-relative gate
number and requested wire ordinal, one fixed program handles every NOT,
AND and OR gate. It computes the row count by repeated doubling, locates
the gate bank, and calculates the needed indices by quotient and remainder.
It returns the threshold direction, cutoff, and fan-in even for nullary
gates. For every valid wire ordinal it returns either an absolute address
or an input-port reference for the caller to resolve. The proof identifies
each field with the circuit's actual gate under any input wiring map.
For logarithmic input width and polynomially bounded dimension and address
parameters, Lean bounds every intermediate work-tape head by a constant
times `floor(log₂ N)+2`, plus six cells. The local function is supplied as
a finite linear-space transducer.

`score_gates_logspace` specializes the bound and gate semantics to the
actual all-pairs attention-score circuit, including its query and key
wiring. `score_reader_exec` in `ScoreWireTape.lean` also resolves the query/key port on the
machine for contiguous state inputs. Given a lookup input port `x`, dividing
by `2*p` identifies the ordered pair. The first half of the word uses the
query index and the second half uses the key index. Lean proves agreement
with the circuit's wiring, including both occurrences of a diagonal pair.

`unary_score_reader` in `UnaryScoreReader.lean` includes initialization.
For each of the state and score widths, choose fixed naturals `a,b` and
use `a*floor(log₂ n)+b` bits. One fixed program accepts unary length `n`
and a binary gate/slot request. It computes both widths, reserves the prefix
constant address after the state inputs, and returns the direction, cutoff,
fan-in and absolute address of any valid incoming wire. Slot zero can
retrieve metadata for a nullary gate. Under a linear-space transducer for
the local score function, each of its 32 work tapes uses `O(log(n+2))`
cells throughout the halting run. The input state words in this query
theorem begin at address zero. The register-level reader also accepts a
caller-supplied state base and gate base.

`unary_prefix_reader` in `ScorePrefixRows.lean` reads the rows of the prefix
representation for any selected score bit. It handles the leading true gate
and converts a false nullary OR into a one-wire negation of that gate, as
required by the threshold grammar. `prefix_count` gives the exact number
of rows for the selected bit, and `prefix_tokens` proves that their
concatenated encodings after the input tokens equal the focused circuit's
serialization.

`score_generator` in `ScoreGenerator.lean` connects the reader to the
prefix writer. From blank work tapes and unary length, one halting run
emits the exact prefix for a designated output bit. The program reuses the
reader's workspace for each gate and source query. With the width rules
and local score transducer above, each of its 45 work tapes visits
`O(log(n+2))` cells. A valid flattened bit index can be fixed in advance,
or the machine can compute the last index from the dimensions.
`score_executable` proves that parsing the result on any assignment returns
the specified bit of the ordered pair's score. `focused_cost` gives depth
at most three and at most `1 + n²*(2p + 2^(2p) + q)` gates, excluding
input ports, for state width `p` and score width `q`.

`whole_generator` proves that final-output mode emits exactly the compiled
matrix, including the full gate list when there are no output bits.
`whole_matrix` verifies the address, value and depth of every score output
in this circuit. Its exact non-input gate count is
`1 + n²*(2p + 2^(2p) + q)`. The extra gate is the serialization's shared true
constant. For an empty sequence this is the only gate. Six native machine
runs matched the reference encoder. Lengths zero and one exercised empty
outputs and nullary gates (1, 2, and 5 tokens). With two one-bit states
and one-bit scores, the two off-diagonal prefixes and the full matrix
emitted 295, 343, and 399 tokens. Each selected score was also checked on
all four state assignments.

### Score gates inside a transformer layer

`transformer_tail` in `LayerScoreRouting.lean` proves that the embedding and
every subsequent activation store the new states in the final `n*p` gates
of the prefix. If the first address after that prefix is `end`, its state
bit with index `u` is at `end - n*p + u`. All heads at a given length and
precision have the same gate count `headSpan`. The first gate of head
`i` is at `end + i*headSpan`, and the score stage begins at that gate.
`prefix_size` computes the preceding circuit's size from the token width,
sequence length, precision, and the number of heads in each preceding layer.

`head_logspace` in `LayerScoreSpace.lean` checks the binary-tape reader for
the actual gate inside the composed circuit. It returns direction, cutoff
and fan-in and resolves each valid wire slot to its absolute source.
The workspace constant depends on the fixed token width, head and layer
bounds, precision coefficient and local transducer bounds. For every
admissible request the reader halts using at most
`A*(floor(log₂ n)+2)+6` cells on each of its 32 tapes. Its starting
registers contain the prefix end, head span, dimensions and request.
The proof derives the bounds on these addresses from Theorem 1.

### Computing dimensions and selecting the head from a gate address

`FloatSumCircuit.exact_size` counts the gates in both signed accumulators,
the truncations, and the final sign selection. The count includes the
adder's zero-padding gate and its exact number of column thresholds. At
sign-only precision the circuit consists of one constant gate per output
bit. `TransformerDimensions.lean` uses that count to compute the gate
count per head and the end address of a prefix from its list of head counts.

`loader_logspace` in `UnaryDimensions.lean` proves that one finite machine
can load a fixed list of these quantities from blank work tapes and unary
length `n`. The signed-field magnitude width follows the rule
`s = a*floor(log₂ n)+b`, so each state has `p = 2*(s+1)` bits. The unary
initializer supplies `n`, `floor(log₂ n)`, and `2^floor(log₂ n)`. With
the architecture and width rule fixed, the required powers become fixed
powers of that last quantity. Lean checks the compiled arithmetic and
bounds each intermediate counter by a polynomial in `n`.

`unary_layer_scores` in `UnaryLayerScores.lean` connects the initializer
to the gate reader in one halting run. The inputs are unary length, an
absolute gate address, and a wire slot. For a score gate of the specified
layer, the reader subtracts the prefix end and divides by the gate count
per head. The quotient selects the head's finite transducer and the
remainder selects the gate within that head. The theorem identifies the
direction, cutoff, fan-in, and every valid source address with the actual
gate of the composed circuit. Each work tape uses at most
`A*(floor(log₂ n)+2)+2` cells, for a constant independent of length.
The head transducers may have different state counts and must compute
their score functions in space linear in their input width.

Native checks compared 20 length-and-precision settings with the actual
sum, head, and prefix sizes. At `s=floor(log₂ n)`, the physical loader
returned 2 gates for a one-token sum and 1,735 for a two-token sum.
Five global gate queries after one preceding layer matched the reference
circuit, including a nullary OR in one head and an OR with incoming
wires in the other.

`stack_score_reader` in `StackScoreReader.lean` proves the corresponding
result for a whole fixed architecture. On unary length and a binary gate
address and wire slot, the same finite machine selects a layer, then a
head, and runs that head's score transducer. For every score gate, Lean
proves halting in logarithmic workspace and equality of direction, cutoff,
arity, and each valid source with the gate in the complete circuit.
The assumptions on score transducers and precision are the same as above.

`GlobalGateRouting.lean` includes input, shared-constant, and embedding
regions when computing layer boundaries. Empty regions consume zero
addresses. Requests at or beyond the end return the region count and
the first unused address. `TransformerLayerRows.lean` proves that every
later layer preserves the absolute index and incoming wires of each gate
in the selected layer.

Native execution checked 72 boundary comparisons at lengths 0, 1, and 2.
With layer head counts [1, 2, 0], five requests through the compiled
machine matched the complete circuit, including two nullary gates and
a gate whose eight incoming wires depended on the selected layer.

### Position-dependent embedding gates

`embedding_reader` in `EmbeddingGateReader.lean` verifies a finite tape
machine for every NOT, AND, and OR gate in the embedding. The machine takes
unary sequence length, a binary absolute gate address, and a wire ordinal.
For a valid gate it returns the direction, cutoff and fan-in. For each valid
wire ordinal it returns the absolute source in the full transformer circuit,
including when later layers follow the embedding.

The embedding transducer takes a one-based position in `floor(log₂ n)+1`
bits followed by the token's `k` bits. Lean checks that both fields fit and
can be recovered. At an output OR gate the machine evaluates the embedding
at that position for each possible token, counts the accepted tokens, and
selects the AND gate corresponding to the requested match. If the supplied
transducer uses space linear in this input width, the entire reader halts
within logarithmic workspace per tape.

`embedding_from_length` provides the register interface for a writer that
has already consumed its unary input. `CounterUnaryInput.lean` replaces
each input read with a decrement of a saved length. Its simulation theorem
preserves the original program's output trace and register values. The
embedding call accepts its length in binary, preserves any remaining
physical input, and returns the length counter to zero.

Two native fixtures checked all 13 embedding gates and all 11 valid incoming
wires against the full circuit. The 24 queries included a request beyond
the last valid slot of each gate. All 24 queries also passed through the
saved-length reader with three physical input symbols left untouched and
the saved-length counter zero at exit. The fixtures used two positions with
different outputs and a zero-bit token with an empty AND.

### Activation and weighting gates

`Activation.activation_reader` reads a gate of a specified layer’s activation
circuit. The first input word for token `i` comes from its previous state.
The following words come from the final sum for token `i` in each head, in
head order. This includes a layer with zero heads.

`Weight.weight_reader` reads a gate of a specified head’s weighting circuit.
For the ordered pair `(i,j)`, the three input words come from the score at
`(i,j)`, the normalizing sum for row `i`, and token `j`’s previous state.
Both theorems identify the gate in the complete transformer circuit, including
any later layers, and prove its direction, cutoff, arity and the absolute
source address of every valid incoming wire.

Each machine is fixed for a given architecture prefix and selected layer or
head. It assumes a finite transducer for the local activation or weighting
function using space linear in the input word’s bit length. At logarithmic
precision, the reader uses at most `A*(floor(log₂ n)+2)+2` cells per tape
for a constant `A` independent of sequence length. The common lookup
reader also accepts a binary length from a caller via `reader_from_length`.

Five native fixtures compared 66 tape-machine queries with rows of the full
circuit, including all 63 requested valid source addresses. The cases included
a headless activation, a second head, and zero and positive precision
parameters. All 66 queries also passed using a saved binary length, with
three unread physical input symbols preserved and the length counter zero
at exit.

### Dispatch and floating-point sum gates

`SumBank.full_row` locates every gate of the normalizing sum and of the
final weighted sum in the full transformer circuit. If a bank starts at
absolute address `B` for `n` tokens of `p` bits, its external input bit
`x` comes from address `B − n²p + x`. In the first bank these are scores.
In the second they are weighted values. Row grouping preserves the flat
index, including when an input occurs on the diagonal.

`Regions.selector_logspace` starts from unary length, an absolute address
and a requested wire slot. It locates every in-range address in the table
for the fixed head-count profile. The table covers input wires, the shared
constant, embedding, each head stage and each activation layer. Each sum
has separate intervals for its internal gates and its final output bank.
`head_interval` and `activation_interval` identify the exact offsets.
The selector skips empty intervals. `dispatch_at` proves that the machine
executes the handler for the selected interval and passes it the sequence
length, precomputed logarithm and power of two, region start, address and
wire slot. `select_from_length` supplies the alternative binary length
interface while preserving the caller’s physical input.

`SumBank.routed_output_reader` installs the sum-output handlers in this
dispatcher. One finite program reads any rounded sum bit, in any head and
layer of the architecture, with a logarithmic bound on cells per work tape.
If the magnitude precision parameter is positive, the row is an OR gate
with two sources. For output address `a`, they are `a − 2np` and `a − np`.
At zero magnitude precision every sum gate is a nullary OR, so this covers
the entire sum bank. `is_output_iff` proves that the terminal interval
contains exactly the gates that feed the bank’s output ports. For positive precision the other intervals invoke
the caller’s handlers, including those for the internal arithmetic gates.

The standalone output reader passed 96 native tape-machine queries against
the full transformer rows. The fixtures exercised both types of sum, both
precision cases, the unary and saved-length interfaces, and slots past the
end of the fan-in. The assembled dispatcher passed 53 native queries at
region boundaries. Of these, 24 exercised the installed sum reader.
The remaining 29 checked which fallback handler ran. The fixtures included
empty input, a headless layer, and a positive-precision head with both
internal sum intervals.

### Contribution lookups inside floating-point sums

For either sign, `ContributionBits.query_correct` proves how to compute one
bit of a summand’s shifted integer from its truth-table row and the column.
`ContributionQuery.program_run` implements that calculation on counters.
`ContributionScan.scan_run` visits every possible input word, counts the
matching rows and selects the requested match in the circuit’s wire order.

`ContributionRows.contribution_reader_logspace` in `ContributionGateReader.lean`
connects that scan to the actual OR gate inside a normalizing or weighted sum
in any head and layer at positive precision. Given the precision, column,
requested wire ordinal, truth-table size and absolute address of the first
term, the finite machine halts with the gate direction, cutoff and arity, and
the absolute source address of any in-range wire. For a fixed architecture
and precision affine in `floor(log₂ n)`, each tape uses at most
`A*(floor(log₂ n)+2)+2` cells. `ContributionAddress.lean` derives the sign, column, truth-table size and
term address from the selected gate. `ContributionRows.routed_contribution_reader`
connects that calculation and scan to the unary-input dispatcher. The fallback
proof preserves the caller's registers for every address outside those ranges.

### A common reader for the transformer’s lookup gates

`LocalBanks.dispatched_scores`, `dispatched_weights` and `dispatched_activations`
prove that one fixed program returns the gate direction, cutoff, arity and
absolute source of each requested in-range wire in the actual transformer
circuit. The program starts with unary length, an absolute gate address and
a wire ordinal. The architecture and affine log-precision rule are fixed,
and the supplied local transducers must compute their specified functions in
linear space in the local word length. For the score bank, the proof routes
the two input halves to the query and key states in the preceding layer.
`LocalBanks.earlier_regions` proves that the same program also handles the
embedding, terminal sum gates and signed contribution OR gates.

Native executions of the contribution dispatcher checked 70 address/ordinal
queries against the circuit or the fallback register contract, including 38
in-range source addresses. The combined embedding dispatcher passed 24
queries, including an empty-width token. These finite checks complement the
universal Lean proofs.

### Signed-contribution input gates

`ArithmeticReader.dispatched_literals` proves that the common dispatcher
reads the NOT gates and truth-table AND gates in both sign branches of both
sum banks, for every head and layer at positive precision. The address selects
the matrix word and truth-table row. The requested wire ordinal selects a bit
of that row in the order used by Lemma 1. A positive literal reads the input
matrix. A negative literal reads the matching NOT gate in its own sign branch.
The compiled machine halts within `A*(floor(log₂ n)+2)+2` cells per work tape.

Three direct comparisons with the full Lean circuit evaluated the address
formulas for all 1,320 such gates and all 5,096 valid incoming wires. Each
gate’s metadata also matched at the first ordinal past its fan-in. The
examples used lengths 1 and 2, precision parameters 1 and 2, and head
profiles `[1]` and `[0,2,1]`.

### Choosing the sign of a rounded sum

At positive precision, each sum has one sign inverter per token and two AND
gates per token and output bit. These gates select the truncated word for the
appropriate sign. The inverter reads its sign bit directly from the exact
adder. The adder retains only part of each copy’s output word, so locating the
next copy’s sign bit requires the width of the original adder output.

[SumSelection.dispatched_selection][dispatched_selection] proves that the same logspace machine
can read these gates and the contribution literals in any layer and head, for
both the normalizing and weighted sums. For each valid incoming wire, Lean
identifies its absolute source in the full circuit. The gate indices cover
every address between the signed arithmetic branches and the final output ORs.

Four direct comparisons against full circuits at lengths 1, 2 and 3 checked
206 selector gates and all 390 incoming wires. Metadata also matched for the
first slot past each gate’s fan-in.

### Truncation inside each signed sum

`Truncation.dispatched_truncation` reads all four truncation banks in the
full transformer. The first bank tests whether every higher bit is zero.
The second identifies the leading position, with a special case for position
zero. The third emits a constant or selects a shifted adder bit for each
possible leading position. The fourth collects these terms into output bits.
The proof handles negative exponents, both mantissa signs and saturation.

For a fixed architecture and affine logarithmic precision, the machine
starts from unary length, gate address and wire ordinal. It halts within
`A*(floor(log₂ n)+2)+2` cells per work tape and returns the actual gate’s
direction, cutoff, fan-in and the source at every valid ordinal. Each
truncation bank is present at positive precision. Zero precision takes the
already verified nullary-OR path. `GateIndex.index_surjective` accounts
for every address in the four banks, and `reads_previous` verifies the
earlier literal and sign-selection queries on this same machine.

Four direct comparisons at sequence lengths 1, 2 and 3 checked all 1,920
truncation gates in the example circuits and all 3,336 incoming wires.
Metadata also matched at the first ordinal beyond each gate’s fan-in. The
checks computed the sum origin from the full region table at length 1 and
at each signed truncation interval’s endpoints at larger lengths. Interior
queries at the larger lengths used the corresponding sum origin directly.

### The integer adder’s padding and column totals

`Adder.dispatched_columns` reads five consecutive banks of each signed
integer adder. They contain the padding zeros, the lower and upper threshold
tests, the equality gates for proposed column totals, and the adjacent-column
pair gates. The theorem identifies each gate in the full transformer and
proves the tape machine halts in logarithmic workspace. The slot bound
includes the first ordinal past the fan-in. The same program retains the
previously verified truncation, sign-selection and contribution queries.

For radix `2^k`, a threshold gate reads each summand in a group of
`2^k−1` wire occurrences. Occurrence `u` within a group reads digit bit
`floor(log₂(u+1))`. The reader follows the appropriate contribution OR gate
when that bit lies within the word and the copy’s padding zero otherwise.
The logarithm routine repeatedly halves a counter. The proof bounds every
intermediate register and identifies the returned integer logarithm,
including at zero.

### From adjacent column totals to carry flags and candidate digits

For each column, two OR gates compute whether the column generates or
propagates a carry. Two more banks of OR gates give each output bit
for the two possible incoming carries. Each OR reads
only those pairs of adjacent totals that make its predicate true.
[The placement proof](lean/AdderProjectionRows.lean#L126) identifies all four
in each copy of both signed branches, for both sums of every head at
positive precision.

The [scan](lean/AdderProjectionScan.lean#L67) enumerates the pairs in circuit
order, counts accepted pairs, and returns the absolute gate address for
the requested wire ordinal. It also returns the fan-in for an empty OR
and for a query just beyond its final input.
[The tape theorem][prepared_projections] proves that two fixed programs
halt using logarithmic workspace in sequence length when initialized
with the gate parameters. [The address proof][projection_coordinates]
recovers those parameters from the length fields, sum-body start, and
requested address. [The converse](lean/AdderProjectionAddress.lean#L173)
proves that all other addresses receive the fallback tag. The [integrated projection theorem](lean/DispatchedProjection.lean#L226) runs
both scans under the unary transformer protocol. On a miss the handler
[restores the query](lean/ProjectionHandler.lean#L175) before continuing.

An execution check ran 35 requests on the compiled projection tables
at radix 2 with three possible totals per column. Against the actual
gate lists for two columns and both carry-in values, all 27 valid source
addresses and all eight first-past-the-end fan-in checks agreed. A separate
decoder check covered all 3,929 addresses tested across lengths 0, 1, and 2.
It matched all 184 projection addresses and returned the fallback tag on
every other address.

### Every gate of the integer adder

For fixed architecture and precision rule, one [finite tape program][dispatched_integer_adder]
accepts unary length, absolute gate address, and incoming-wire ordinal.
For every gate of each padded integer adder in the full transformer, Lean
proves that it halts within `A·(floor(log₂ n)+2)+2` cells per tape. It
returns direction, cutoff and exact fan-in, together with the absolute
source for each valid ordinal. At the first ordinal beyond the input list
the theorem still gives the three metadata fields. The bound applies to
both signs of every normalizer and weighted sum, at positive precision.

The [coverage proof](lean/AdderCoverage.lean#L81) accounts for every gate
ordinal. A [carry term](lean/AdderCarryRows.lean#L116) reads the generate flag
at its starting column and the propagate flags strictly between the start
and destination. The circuit uses a false gate when the start is at or
beyond the destination. The [final selector](lean/AdderDigitRows.lean#L114)
combines the two candidate digits with opposite polarities of the carry
and takes their OR. The reader follows these wires in their stored order.

An independent comparison against the full circuit rows at precision 1
checked all 644 adder gates and 1,208 valid wire occurrences at length 1.
At length 2 the check covered every gate after the adjacent-pair bank
and sampled the earlier banks, totaling 1,000 gates and 10,688 valid
wire occurrences. Both checks included the first unused wire ordinal
for every tested gate and exercised both sums and both signs.

A separate binary-tape execution ran 24 requests from the prepared sum-body
state through the projection handler. Sixteen projection queries matched
the actual circuit rows, and eight fallback queries restored all 32 visible
registers. The universal theorem starts earlier, at the unary input.

## Standalone uniform summation

The [generator][sum_emits] accepts the unary length bound `n`. The actual
operand count `k` comes from a fixed dimension formula. Taking the formula
to be the length itself requests exactly `n` operands. The number of magnitude
bits per field is `a·floor(log₂ n) + b` for fixed natural `a, b`.

For positive length the input bank broadcasts the `k` input words and supplies
zero for the remaining slots. Its size places the arithmetic gates at the
addresses expected by the existing normalizer reader. The network uses `n`
parallel copies of the adder and exposes the first result. This costs a
polynomial factor and permits reuse of the verified arithmetic reader. At
length zero the generator writes the packed empty sum, including its exponent
field. The [reader][standalone_reads] covers the constant, copy, padding and
arithmetic rows. The [output address formula][sum_output_address] identifies
each result bit in the generated circuit. The [family theorem][lemma_five]
bounds structural depth by 21 plus one level for the serialization constant.

Execution checks covered five `(n,k,s)` settings, including `(0,0,2)`,
`(2,0,0)`, and `(2,1,1)`. Across them, 24 binary-tape queries matched the
leading gate fields and valid incoming wires. Evaluating the normalized rows
on 17 assignments gave the same packed words as arithmetic summation. The
nonzero-precision cases included cancellation and negative inputs.

## Appendix A numeric conventions

Page 14 gives the signed extrema as `±(2^q − 1)`, with `q = p/2`, and counts
the sign in `sizeof`. At `q = 4`, interpreting those extrema literally gives
15 as the largest field value. The witness has mantissa 8 and exponent 15.
It satisfies the printed numeric bounds. Its value is `8 · 2^15` and the
largest value under that reading is `15 · 2^15`. Definition 14 overflows to
the latter, giving relative error `7/8` where Lemma 4 requires at most `1/4`.
The witness uses positive numbers throughout.

For the signed-magnitude interpretation, the largest magnitude in a
`q`-bit signed field is `2^(q−1) − 1`. The checked theorem uses this bound,
truncation of the magnitude toward zero, and `q ≥ 2`. The proof covers both
signs and zero. `truncate_fits` verifies both output fields fit, including
on overflow. `iteratedSum_error` gives the error guarantee for the exact
integer sum followed by one truncation whenever the sum is in range.


## Section 7 circuit evaluation and first-layer routing

`ThresholdSerialization.lean` defines the prefix grammar with zero-based unary
pointers. The evaluator counts the leading input nodes, separates the final
assignment, reads the threshold and argument fields, and returns the last
node's value. Lean proves this for both threshold directions, shared source
nodes, repeated arguments and empty fan-in.

`ThresholdRounds.lean` proves the gate induction starting from loaded input
values. One operation reads the source value into each argument occurrence.
The next compares the fraction of true arguments with the encoded threshold
fraction. A nullary gate compares count zero directly. These operations take
the decoded circuit's ownership and source maps as inputs.

`finiteRounds_readCVP` in `ThresholdMean.lean`
also verifies this comparison using the signed-magnitude Appendix A sum. For
a CVP input of length `N`, take `b = floor(log₂ N) + 1` and signed field
width `b + 2`. For positive arity `m`, both heads use the common weight
`floor(2^b/m) / 2^b`. The weight is positive, both sums are representable,
and their comparison gives the correct answer even for equality.

The first layer on page 10 asks each unary digit to attend to the first
argument symbol to its left. `FractionalAttention.no_nearest_argument_head`
checks a counterexample to that attention pattern under the exact dot-product
equations in §7. In the 16-token serialization of a two-input, three-gate
circuit plus assignment, tokens 5, 9 and 13 are argument symbols. Token 10 is
a digit immediately following token 9. At a fixed query, each linear key
coordinate for these three identical symbols changes by the same amount
between adjacent occurrences. Their dot-product scores form an arithmetic
progression. The score at token 9 cannot strictly exceed both others. The
theorem concerns a single first-layer head with unmasked saturated attention.
The two-layer result below handles arbitrary collections of these first-layer heads at fixed width.

There is also a precision choice in stating the fractional embedding.
`fractional_position_off_grid` checks a nine-token instance: its first
position is exactly 1/9 by the §7 formula, while every scalar in the
Appendix A float format is dyadic. The [nonexistence proof][no_exact_float_embedding]
quantifies over every possible embedding, even allowing the precision of each
position to depend on the entire input. The witness circuit has depth one.

For a rounded embedding take `b = floor(log₂ N) + 1` and give position `i`
the dyadic coordinate `floor(i·2^b/N)/2^b`. The [packing and recovery
theorem][packed_position] verifies both signed-magnitude fields and recovers
the original index from the stored mantissa. An execution check packed, unpacked and recovered all 8,256 positions
at lengths 1 through 128. The rounded-coordinate variant has a different score geometry and remains open.

`CircuitAdvice.lean` verifies the two reductions with the evaluator as an
explicit hypothesis. For a simple circuit graph with at most `B` nodes
including inputs, its serialization has at most `B * (1 + B * (1+B))`
tokens. A fixed reversible code represents each token by three bits. The
advice depends only on input length. The instruction-following reduction
also allows repeated sources.

### Exact rational scores and binary threshold pooling at depth one

Under the interpretation that each first-layer pooling coordinate is the Boolean sign test of an affine form, Lean proves a two-layer lower bound. The model uses the original fractional coordinate `i/N`, rational Q, K and V matrices, exact saturation including ties, and a fixed finite number of heads and pooling coordinates. The second layer can use any score on a query and a key, any scalar value projection and any pooling of the exact winning means. The proof also allows the coefficients to depend on word length. [Rational matrices][rational_depth_one] · [Length-dependent version][rational_length]

The witness is one OR gate on distinct inputs. Divide the assignment into eight-bit blocks, each initially `01011001`. The gate reads the third bit of every block, so it returns false. Replacing a single block by `01100101` makes that input true. For each token symbol, the replacement preserves the first and last occurrence, the number of occurrences and the sum of their positions. [Circuit and assignments](lean/FractionalBlocks.lean#L133)

For a fixed query, a symbol’s key score is affine in its position. It attains its maximum at an endpoint, or at every occurrence in the constant case. Thus the four statistics determine the winning counts and position sums, including ties across symbols. As the query position moves, its score at each candidate endpoint varies affinely. For each query symbol and head, 146 comparisons suffice to determine the winners. Each comparison can change truth value at most once. For sufficiently many blocks, one block has constant head outputs and constant threshold fields at all its positions for each fixed query symbol. [Winning moments](lean/FractionalProfile.lean#L132) · [Common interval](lean/FractionalPooling.lean#L57)

Change that block. The first-layer states on the two inputs differ by a permutation. The final token’s state is identical, as is the state of any query specified by the circuit, including its gate. Saturated attention at such a query computes the same normalized output on permutations of its keys and values. This contradicts the two different OR answers. The scope is exact arithmetic with binary threshold fields. Rounded positions, real-valued activation outputs, and the general local functions used for Theorem 3 require separate analysis. [Two-layer collision](lean/FractionalDepthOne.lean#L75) · [Circuit-designated query][rational_gate]

Execution checks compared the serialized answers and all four profile fields for each of 78 block replacements, covering block counts 1 through 12. A separate calculation with rational Q, K and V matrices checked 528 individual attention outputs against the pair of 37-token inputs used for the one-layer witness.

### Advice-free evaluation of the original prefix

At depth one, the first layer marks one token for each true incoming wire of the output gate. Two reverse positional heads find the previous argument delimiter and the previous non-one token. Twelve other heads read a window of assignment bits from the raw serialization. The query chooses the window from its own position and token before the heads run. The activation uses the returned lengths and boundaries to identify the source, select its bit and test whether this token represents the wire. Distinct occurrences of a repeated pointer contribute separately. [Assignment bit](lean/AssignmentWindow.lean#L149) · [Wire count](lean/PointerHits.lean#L95)

The second layer reads the output descriptor and counts the true flags in parallel. The last token applies the descriptor to that count. The universal proof covers both threshold directions, repeated wires, empty fan-in, empty assignments, and outputs that are primary inputs. Depth zero reads the last assignment token. At depths two and above the stack uses the routing evaluator below, then copies residual fields to reach exactly `2d` layers. [Depth-one correctness][depth_one] · [All-depth theorem][prefix_network]

The format has `b = 2(floor(log₂ N)+1)+2` for serialization length `N` in Lean's natural-number logarithm convention. The embedding has access to the common precision. All heads use the signed-magnitude sum. For normalized weights the rule rounds down to `b` fractional bits when at least one such unit survives, and retains the floating-point quotient below that scale. The quotient program returns its fields in logarithmic work space even when expanding the represented integer would require many more bits. [Binary weights](lean/PrefixWeight.lean#L34) · [Division machine](lean/GridDivision.lean#L165)

Fixed field programs implement the new key scores and projections, weighted products, representative flags, and readout decisions. The first-layer flag machine receives 14 routing fields, four fields for the two reverse heads and 24 fields for the twelve window heads. Its correctness and tape bounds apply to the raw results at each position of every valid circuit input. [Scores](lean/DepthOneSpace.lean#L28) · [Products](lean/PointerProduct.lean#L101) · [Flags](lean/PointerMachine.lean#L171) · [Readout](lean/DepthOneSpace.lean#L114)

Direct execution of the final stack matched circuit evaluation on 113 cases. These included 96 small threshold circuits and assignments across every legal cutoff for four wire lists, a zero-input gate, two assignments to a gate with a repeated long pointer, two depth-zero readouts, and a two-gate chain tested at depth budgets two through seven. A separate check compared the field-level division program with the integer specification on 6,400 choices of significands, exponents and precision, including zero denominators.

The [routing layer](lean/PrefixRoutingLayer.lean#L37) reads the raw token and position and runs five heads in parallel. They recover the input length, input count, total and preceding node counts, and the next non-one boundary. The decoder stops each unary pointer at the circuit/assignment boundary, even when the assignment starts with ones. The positional value is a dyadic that depends on the token index and the shared precision parameter.

Each argument occurrence keeps the value of its source node. An update reads a node’s rule and counts its true arguments in parallel. A separate answer field tracks the final node at every token. After an initial update loads the assigned input values, one further update per circuit level suffices. The [correctness theorem](lean/PrefixEvaluator.lean#L74) includes repeated arguments, both threshold directions and empty fan-in. It assumes a valid prefix serialization and a bound on the output node’s level.

The [field programs](lean/PrefixSpace.lean#L99) have checked binary work-tape executions for routing activation, update access and threshold decisions on the indicated fields. Their space bound is logarithmic in the length of the serialized input. The head uses the signed-magnitude arithmetic and general binary similarities of this construction. The paper’s restricted dot-product and threshold-linear layer model is a separate claim.

## Independent polynomial-advice construction for §7.2

The advice describes each gate on a rectangular grid of bits. A position
identifies a gate, a lane and a column. Four lanes encode the incoming wire
occurrences, primary input addresses, the unary cutoff and the comparison
direction. The network keeps the original bit and position at every token.
A first layer reads the previous source values. A second compares two means
over equal-length windows, one for the true incoming wires and one for the
cutoff. The normalization factor is positive and common to the two means,
so the comparison preserves equality. Lean proves this for each row,
including empty and repeated fan-ins. [Gate update](lean/AdviceRowEvaluation.lean#L81)

The classifier reads the final token after one round to load the inputs
and one round per gate level. Legal prefix circuits of depth `d` take
`2(d+1)` layers. For a single-output threshold network of depth `D`, the
compiler handles arbitrary natural cutoffs and focuses on the designated
port. This gives `2(D+2)` layers. The advice depends only on the circuit at
each input length. Distinct incoming sources, as in a simple directed graph,
give the polynomial advice bound. [Language theorem][advice_language]

Each head computes binary scores over the full input, sums the scores,
divides by the finite-precision normalizer and sums the weighted Boolean
coordinate using Appendix A addition. For the local computations, fixed
counter programs implement position decoding, similarity, float comparison,
and the contribution fields. They run on binary field tapes within
`K (floor(log₂ N)+2)` cells per tape for total token length `N`.
[Normalized attention](lean/AdviceNormalizedHead.lean#L81) · [Local machine bound][advice_local]

Execution checks covered the complete classifier on both one-bit inputs and
both directions of a nullary gate. Another 24 checks evaluated a gate with
a repeated wire, using every legal cutoff, both directions and all two-bit
assignments. The local programs also matched the specified outputs on
676 score queries, 98 signed comparisons, 1,274 gather activations and
64 contribution cases (magnitude and exponent).
