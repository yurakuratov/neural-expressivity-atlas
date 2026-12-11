# Model specification fields

A family records the alternatives admitted by the cited definition. A variant inherits those fields and records its restrictions. A research setting can explicitly replace an interface. A derived property carries its own evidence and stays outside the assumptions. The same variant may appear in several grids.

Use the same spelling for the same mathematical value. Keep the measured object, unit, relation and independent variable intact. For example, a bound on one token’s hidden state and a bound on one scalar coordinate have different meanings even when both display `O(log n)`. An exact formula can accompany an asymptotic upper bound. A fixed dimension can depend on the chosen recognizer.

`none` means an explicitly absent component. `unspecified by source` means the indexed definition supplies no separate value. `unrestricted by definition` means the definition explicitly permits arbitrary choices. `not applicable` means the quantity has no object to measure. `not yet indexed` records a field awaiting curation and makes no assertion about the source. Alternatives joined by “or” are choices admitted by the definition. A variant records any correlations between choices.

[Model definitions and source notes](MODELS.md) · [Offline atlas](index.html)

## Input

| ID | Field | Unit or value format | Applies to |
| --- | --- | --- | --- |
| input | Input representation | encoding or domain | all |
| alphabet | Alphabet | set or cardinality | sequence |
| length | Original input length | definition of n | sequence |
| evaluated | Evaluated sequence length | count of occupied positions | sequence |
| markers | Special tokens | ordered placements | sequence |

## Precision and arithmetic

| ID | Field | Unit or value format | Applies to |
| --- | --- | --- | --- |
| object | Precision measured per | one token’s hidden state / one scalar coordinate / other named object | all |
| data | Stored activation datatype | numeric domain or encoding | all |
| bits | Stored activation precision | total bits per measured object | all |
| fractional | Fractional precision | fractional bits per scalar | all |
| range | Integer range | interval or unbounded | all |
| exact | Precision rule | exact formula or quantified bound | all |
| weightType | Weight datatype | numeric domain or encoding | all |
| weightBits | Weight precision | total bits per scalar weight | all |
| weightFractional | Weight fractional precision | fractional bits per scalar weight | all |
| weightRange | Weight integer range | interval or unbounded | all |
| weightRule | Weight precision rule | exact formula or quantified bound | all |
| accType | Accumulator datatype | numeric domain or encoding | all |
| accBits | Accumulator precision | total bits per accumulator | all |
| accFractional | Accumulator fractional precision | fractional bits per accumulator | all |
| accRange | Accumulator integer range | interval or unbounded | all |
| accRule | Accumulator precision rule | exact formula or quantified bound | all |
| round | Rounding | rule | all |
| roundTie | Rounding ties | rule on equidistant values | all |
| overflow | Overflow | rule outside representable range | all |
| sum | Summation order | order or n-ary operation | all |
| roundAt | Rounding point | operation boundary | all |

## Architecture and parameters

| ID | Field | Unit or value format | Applies to |
| --- | --- | --- | --- |
| architecture | Architecture | whole-model encoder and decoder stack roles | transformer |
| depth | Depth | layers or bound on layers | all |
| width | Hidden width | coordinates or bound on coordinates | all |
| heads | Head count | heads per layer | transformer recurrent |
| params | Parameter count | scalar parameters or growth bound | all |
| dependence | Parameters across input lengths | fixed / length-indexed / construction-specific | all |
| positions | Sharing across positions | shared / position-dependent / specified components | sequence |
| layers | Sharing across layers | tied / untied / specified components | all |
| steps | Sharing across decoding steps | tied / untied / specified components | transformer |
| local | Local computation | named function class or effectiveness condition | all |
| activation | Feedforward activation | function or family of functions | all |
| norm | Normalization | operator | sequence |
| normAt | Normalization placement | pre / post / named location | sequence |
| read | Readout positions | selection of states or positions | sequence |
| decoder | Decoder | function or class of functions | all |

## Attention and position

| ID | Field | Unit or value format | Applies to |
| --- | --- | --- | --- |
| score | Score function | function or family | transformer |
| rule | Attention weights | weighting rule | transformer |
| tie | Attention ties | selection or averaging rule | transformer |
| mask | Visible keys at query i | set of indices j | transformer |
| pool | Value aggregation | reduction | transformer |
| pe | Positional encoding | formula or family | transformer |
| inject | Position injection | embedding operation | transformer |

## Feedback and inference

| ID | Field | Unit or value format | Applies to |
| --- | --- | --- | --- |
| channel | Feedback channel | none / discrete token / hidden vector / mixed token and vector | sequence |
| payload | Payload per generated item | representation bits or named components | sequence |
| budget | Generated steps | count or bound on T(n) | sequence |
| history | Accessible history | set of retained items | sequence |
| padding | Padding | predetermined blank positions | sequence |
| loops | Repeated blocks | number of applications to existing positions | sequence |
| deadline | Acceptance convention | stopping rule or promise | sequence |

## Recurrent and state-space models

| ID | Field | Unit or value format | Applies to |
| --- | --- | --- | --- |
| update | State update | equation or named cell | recurrent |
| nonlinear | Recurrent nonlinearity | function inside the state update | recurrent |
| factors | Householder factors per token | factor count per head per recurrent layer | recurrent |
| matrix | Transition structure | structural constraint on matrix | recurrent |
| matrixInput | Transition dependence | fixed / input-dependent | recurrent |
| exposed | Exposed state | object passed to the readout | recurrent |
| internal | Internal state | carried state additional to exposed output | recurrent |
| window | Input window | number of symbols used to compute gates | recurrent |
| scan | Updates per symbol | transition count per layer | recurrent |
| post | Post-input updates | transition count | recurrent |
| reachable | Reachable configurations | derived cardinality at input length n | recurrent |

## Domain-specific operators

| ID | Field | Unit or value format | Applies to |
| --- | --- | --- | --- |
| aggregate | Neighborhood aggregation | multiset operator | graph |
| combine | Node update | function on local state and aggregate | graph |
| graphRead | Graph readout | function on node states | graph |
| action | Group action | group and transformation | geometry |
| features | Feature representation | space or representation | geometry algebra |
| filters | Spatial filter | kernel or message rule | geometry |
| metric | Approximation metric | norm | approximation |
| target | Approximation targets | function space | approximation |
| pooling | Pooling | arithmetic operation | algebra |
| topology | Pooling topology | tree or grouping of modes | algebra |
