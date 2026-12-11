// All groups are fixed before the model and the input length are chosen.
const trackingTasks = {
  xor: {
    name:'Binary PARITY · ℤ₂', bound:'Uniform TC⁰ · outside AC⁰',
    definition:'One bit per token. Combine by exclusive OR. The final bit is 1 exactly when the Hamming weight is odd.',
    input:['1','0','1','1'], prefixes:['1','1','0','1'], identity:'0',
    complexity:'For each odd k ≤ n, test “at least k” and “fewer than k+1” ones, then OR these tests. These thresholds have a logspace-uniform description. Furst, Saxe and Sipser exclude polynomial-size constant-depth AND/OR/NOT circuits even without uniformity.',
    refs:'[Paper 04 v2, parity example](REFERENCES.md#p04) · [Furst–Saxe–Sipser](REFERENCES.md#fss)'
  },
  z60: {
    name:'Cyclic product · ℤ₆₀', bound:'In TC⁰',
    definition:'Tokens are residues 0 through 59. Add the residues modulo 60.',
    input:['58','5','59'], prefixes:['58','3','2'], identity:'0', experiment:true,
    complexity:'This fixed cyclic group is abelian. Threshold circuits can count each of the 60 symbols and reduce their fixed weighted sum modulo 60.',
    refs:'[Paper 04 v2, §§3 and 6](REFERENCES.md#p04)'
  },
  a4z5: {
    name:'A₄ × ℤ₅', bound:'In TC⁰',
    definition:'Each of the 60 tokens encodes an even permutation of four points and a residue modulo 5. Multiply permutations and add residues.',
    input:['((123), 4)','((124), 3)'], prefixes:['((123), 4)','((13)(24), 2)'], identity:'(id, 0)', experiment:true,
    complexity:'This fixed group is solvable: A₄ has the normal Klein four subgroup with cyclic quotient, and ℤ₅ is cyclic. Fixed solvable group products admit TC⁰ circuits even when multiplication is noncommutative.',
    refs:'[Paper 04 v2, §6, discussion of A₄ × ℤ₅](REFERENCES.md#p04)'
  },
  a5: {
    name:'Alternating group · A₅', bound:'Identity test NC¹-complete (AC⁰ reductions)',
    definition:'One token per even permutation of five points (60 tokens). Multiply them in input order.',
    input:['(123)','(124)'], prefixes:['(123)','(13)(24)'], identity:'id', experiment:true,
    complexity:'A₅ is a fixed nonsolvable group. Its identity language is NC¹-complete under AC⁰ reductions. A balanced tree of constant-size multiplication tables computes the full product in logarithmic depth.',
    refs:'[Barrington, fixed-group completeness](REFERENCES.md#barrington) · [Paper 04 v2, §§3 and 6](REFERENCES.md#p04)'
  },
  s5: {
    name:'Symmetric group · S₅', bound:'Identity test NC¹-complete (AC⁰ reductions)',
    definition:'One token per permutation of five points (120 tokens). The product can include odd permutations such as transpositions.',
    input:['(12)','(23)'], prefixes:['(12)','(123)'], identity:'id',
    complexity:'S₅ contains A₅ and is nonsolvable. Its identity language is NC¹-complete under AC⁰ reductions. A balanced multiplication tree computes the full product with logarithmic depth and polynomial size.',
    refs:'[Barrington, fixed-group completeness](REFERENCES.md#barrington) · [Paper 04 v2, §3.1](REFERENCES.md#p04)'
  },
  majority: {
    name:'Strict MAJORITY', bound:'In TC⁰ · outside AC⁰', decision:true,
    definition:'One bit per token. Accept exactly when the number of ones exceeds the number of zeros. Ties are rejected.',
    input:['1','1','0','0'], prefixes:['yes','yes','yes','no'],
    complexity:'At length n, a single threshold gate tests whether at least ⌊n/2⌋ + 1 bits are one. The language is outside nonuniform AC⁰.',
    refs:'[Paper 13, §6](REFERENCES.md#p13) · [One-head construction](../../materials/13-2106.16213-merrill-sabharwal-smith-saturated-transformers/SatAttnTC0-v2.tex#L507)'
  }
};
const sequenceTaskIds=Object.keys(trackingTasks);
const trackingIds=sequenceTaskIds.filter(id=>!trackingTasks[id].decision);
maps.tracking=['sequence','State-tracking tasks','tasks',sequenceTaskIds.join(' ')];
for(const id of trackingIds) predicates[id]=['Group product',trackingTasks[id].name];

const trackingExperiment='Figure 3 plots sequence lengths 3 through 12 and 20 across the three 60-element groups. Each position is labeled with its running product. Training also includes all 3,600 length-two words. The metric counts a sequence as correct when every prefix label is correct. The caption reports the minimum layer count exceeding 90% validation accuracy. Section 6 describes the criterion as 90% test accuracy. Curves cover different subsets of the plotted lengths. [Figure 3, v2](../../materials/04-merrill-et-al-illusion-of-state/figures/group_data.pdf) · [Experimental setup, v2](../../materials/04-merrill-et-al-illusion-of-state/SSM-NoStateTracking.tex#L720)';

function trackingRow(id,name,base,setting,final,prefix){
  row('tracking',id,name,base,setting,final);
  modelRows[id].prefixCells=prefix;
}
trackingRow('track-dyadic',modelRows.dyadic.name,'t13',
  'Full saturated attention over dyadic floats with size-preserving functions. The strict-majority construction reads the whole word at its first position.',
  {majority:lean('sat-majority')},{});
modelRows['track-dyadic'].variantId='dyadic';
const researchTaskClaims = {xor:'new-xor',z60:'new-z60',a4z5:'new-a4'};
for (const [id,name,setting,claims] of [
  ['track-indexed-one','Indexed full attention · one layer','All indices visible, arbitrary position- and symbol-dependent binary scores and scalar Boolean payloads, one layer, a fixed number of heads, and a pointwise decoder.',
    {...researchTaskClaims,a4z5:'new-a4-one',a5:'new-a5-one',s5:'new-s5-one'}],
  ['track-indexed','Full attention · binary positions','Advice-free indexed rounded heads. Each task uses a fixed layer and head count.',researchTaskClaims],
  ['track-orderless','Full attention · no positions','Token-only embedding, shared state-only maps, exact aligned sum then one truncation. Last-state or pointwise prefix readout.',{a4z5:'new-nope'}]
]) {
  const cells = Object.fromEntries(Object.entries(claims).map(([task,claim]) =>
    [task,{kind:['new-nope','new-a4-one','new-a5-one','new-s5-one'].includes(claim)?'no-lean':'lean',ids:[claim],research:true}]));
  const hard = prefix => id === 'track-indexed' ? hardGroupExclusions('r01-nu',prefix) : {};
  trackingRow(id,name,'t01',setting,{...cells,...hard(false)},{...cells,...hard(true)});
}
function hardGroupExclusions(id,prefix){
  const cells={};
  for(const group of ['a5','s5']){
    const steps=['The cited fixed-depth simulation gives a TC⁰ circuit for the output. Comparing a fixed-size product label to the identity takes constant depth.'];
    if(prefix)steps.push('Read the last prefix label of the single-run output to recover the final product.');
    steps.push('Barrington’s NC¹-hard identity test for this fixed nonsolvable group would then lie in nonuniform TC⁰. Closure under AC⁰ reductions would imply TC⁰ = NC¹. [Barrington](REFERENCES.md#barrington)');
    cells[group]={...chain([id],steps,true),condition:'if TC⁰ ≠ NC¹'};
  }
  return cells;
}
// The final-product cells share legacy citations but have a separate output contract.
for (const [setup, record] of Object.entries(globalThis.atlasCatalog?.a4z5PrefixRecords || {})) {
  const row = modelRows[setup];
  row.prefixCells.a4z5 = {...row.prefixCells.a4z5, record};
}
function searchedProduct(model, task, prefix) {
  const name = trackingTasks[task].name;
  const source = model === 's4'
    ? 'The time-invariant exclusion assumes fixed fractional precision and rational-angle diagonal multipliers. Paper 04 bounds a growing-precision S4 convolution.'
    : 'The Mamba parity exclusion assumes a fixed number of fractional bits. Paper 04 bounds the S6 convolution with O(log n)-bit floats.';
  const taskNote = task === 'xor' ? 'A unary length counter cannot distinguish binary strings of the same length with different Hamming weights.'
    : task === 'z60' ? 'Counting positions modulo 60 gives the product only on the restricted input consisting entirely of generator 1.'
    : 'The two-layer construction for this solvable group permits input-dependent complex diagonal phases. S4 has a fixed transition and standard S6 has real nonnegative gates.';
  const note = 'No matching all-length '+(prefix?'single-run prefix':'final')+' theorem was located for '+name+'. '+source+' '+taskNote+
    (prefix?' A prefix tracker would supply the final label. A circuit upper bound supplies no per-position tracker.':' Membership in TC⁰ supplies no model construction.');
  return {kind:'searched',gap:'g-ssm-products',note};
}
for(const [id,name,base,source,setting] of [
  ['s4','S4','s04-s4','r04-s4','Constant depth, log precision, non-gated convolution and fixed output decoding.'],
  ['s6','S6 / Mamba','s04-s6','r04-s6','Constant depth, log precision and convolutional evaluation. S6 exponentiates a fixed real diagonal generator with an input-dependent step.'],
  ['tf','Log-precision transformer','t01','r01-nu','Paper 01 signed-magnitude simulation. Constant depth and head bound, O(log n)-bit state words and fixed-size group output.']
]){
  const final = hardGroupExclusions(source,false), prefix = hardGroupExclusions(source,true);
  if (id === 'tf') {
    final.xor = prefix.xor = {kind:'lean',ids:['new-xor'],research:true};
  }
  if (id === 's4' || id === 's6') {
    for (const task of ['xor','z60','a4z5']) {
      final[task] = searchedProduct(id,task,false);
      prefix[task] = searchedProduct(id,task,true);
    }
  }
  trackingRow('track-'+id,name,base,setting,final,prefix);
}

for(const [id,name,base,source,encoding] of [
  ['rnn','Sign RNN-SSM','s04-rnn','r04-rnn','The sign-RNN construction simulates DFA transitions in its recurrent state. A fixed finite readout decodes the simulated DFA state after a symbol.'],
  ['ids4','IDS4 · full transitions','s04-ids4','r04-ids4','BOS loads a one-hot identity state. The matrix selected by g maps the basis vector for h to that for h·g. Thus after position i the one-hot state names the running group product.']
]){
  const final={},prefix={};
  for(const task of trackingIds){
    const steps=['Use the group elements as DFA states, start at the identity, and on token g update h to h·g.',encoding];
    final[task]=chain([source],[...steps,'Decode the last state as one group-element label.']);
    prefix[task]=chain([source],[...steps,'Use the same state readout at each position of this causal scan. All prefix labels come from one run.']);
  }
  trackingRow('track-'+id,name,base,'One recurrent layer of fixed width for the chosen group; per-position finite state readout.',final,prefix);
}

// Both proofs encode the active DFA transition at every time in the saturation limit.
for (const [id, base, claim, line] of [
  ['srn', 'r05-s', 'r05-reg', 531],
  ['gru', 'r05-gru', 'gru-reg', 586]
]) {
  const final = {}, prefix = {};
  for (const task of trackingIds) {
    const steps = [
      'Use group elements as DFA states. Start at the identity and update h to h·g on input g.',
      'In the pointwise saturation limit, the hidden coordinates identify the previous DFA state and current symbol. For each group element, a fixed threshold tests whether this transition ends there. Together these tests give one group label. [DFA construction](../../materials/05-merrill-sequential-neural-networks-as-automata/acl2019.tex#L' + line + ')'
    ];
    final[task] = chain([claim], [...steps, 'Decode the last state. For the empty input return the initial group identity.']);
    prefix[task] = chain([claim], [...steps, 'Apply the same finite readout after each symbol of this scan. Every prefix label is obtained in one run in the saturation limit.']);
  }
  trackingRow('track-' + id, modelRows[id].name, base,
    'One layer of fixed width for the chosen group. Pointwise scaling limit for each finite word.', final, prefix);
}

const ahatFinal={},ahatPrefix={};
for(const task of ['a5','s5']){
  const steps=['Paper 06’s conditional converse excludes the identity word problem of this nonsolvable group for log-precision causal AHAT under TC⁰ ≠ NC¹. Testing whether an exact product is the identity would recognize that language.'];
  ahatFinal[task]={...chain(['r06-conv'],steps,true),condition:'if TC⁰ ≠ NC¹'};
  ahatPrefix[task]={...chain(['r06-conv'],[...steps,'The last prefix label supplies the final product.'],true),condition:'if TC⁰ ≠ NC¹'};
}
for(const task of ['xor','z60','a4z5']){
  const implementsGroup='The group is soluble. Paper 06’s construction represents each partial product in a one-hot subspace at its token position. [Implementation criterion](../../materials/06-2611.03094v1-petty-et-al-state-tracking-hierarchy/main.tex#L142) · [Soluble-monoid construction](../../materials/06-2611.03094v1-petty-et-al-state-tracking-hierarchy/appendix-proofs.tex#L244)';
  ahatFinal[task]=chain(['r06-sol'],[implementsGroup,'Read that subspace at the last token.']);
  ahatPrefix[task]=chain(['r06-sol'],[implementsGroup,'Apply the shared readout at every token of the same causal forward pass.']);
}
trackingRow('track-ahat','Averaging-hard transformer','t06','Causal j ≤ i, log precision, fixed architecture per group.',ahatFinal,ahatPrefix);

for(const [id,name,base,source,setting] of [
  ['guhat','Unique hard attention','t-gu','haf-binary','Full visibility, leftmost tie-breaking, length-aware inputs, output classifier on the end marker.'],
  ['invariant','Fixed diagonal · rational phases','svh-invariant','svh-phase-parity','Fixed fractional precision, unbounded integer range, time-invariant complex diagonal multipliers with rational angles and the paper’s mixing and normalization.'],
  ['nonnegative','Nonnegative diagonal SSM','svh','svh-parity','Nonnegative multipliers, a fixed number of fractional bits, unbounded integer range and the paper’s readout assumptions.']
]){
  const final={},prefix={};
  for(const task of trackingIds){
    const reduction= task==='xor'?'An exact XOR bit decides even Hamming weight by interchanging the two labels.':
      'Restrict input tokens to the identity and a fixed element of order two in this group. On this subalphabet the product has two possible labels and equals the identity exactly at even Hamming weight.';
    const witness = id === 'invariant'
      ? ' Choose a common phase period W. On repeated blocks consisting of 1 followed by W−1 zeros, the exposed block-end activation eventually stabilizes while parity alternates (Theorem 13).'
      : '';
    final[task]=chain([source],[reduction+witness,'This would recognize the binary language excluded by the cited result.'],true);
    prefix[task]=chain([source],[reduction+witness, id==='guhat'?'The GUHAT circuit simulation computes token activations in AC⁰. Selecting the label at the last data position gives an AC⁰ parity circuit.':'The state after the last symbol and its label would already distinguish even from odd, contradicting the cited parity obstruction.'],true);
  }
  trackingRow('track-'+id,name,base,setting,final,prefix);
}

for (const layers of [1, 2]) {
  const claim = layers === 1 ? 'dcd-one' : 'dcd-stack';
  const final = {}, prefix = {};
  for (const task of trackingIds) {
    const abelian = task === 'xor' || task === 'z60';
    const possible = abelian || (layers === 2 && task === 'a4z5');
    const reason = abelian
      ? 'This group is cyclic. One complex coordinate can represent its elements as roots of unity. A second layer can pass through the label (the extra series factor is trivial).'
      : task === 'a4z5'
        ? (layers === 1 ? 'A₄ × ℤ₅ is nonabelian, which violates the single-layer criterion.' :
          'Use the normal subgroup V₄ × {0}. It is abelian and the quotient is ℤ₃ × ℤ₅, also abelian. This gives the required two factors.')
        : 'A₅ is nonabelian simple and S₅ contains A₅. Neither group has a subnormal series with abelian factors at any fixed depth.';
    prefix[task] = chain([claim],[reason, 'The source defines tracking as emitting each running product after its token in one causal scan (§2.2).'], !possible);
    final[task] = chain([claim],[reason, possible
      ? 'Read the last emitted label. At length zero the product is the identity.'
      : 'With a fixed initial state and the same time-independent decoder, a final answer correct at every length would also be correct on each prefix of this scan.'], !possible);
  }
  trackingRow('track-dcd'+layers,'Complex diagonal SSM · '+layers+(layers===1?' layer':' layers'),'dcd',
    'Input-dependent complex diagonal transitions and fixed group alphabet. Appendix C assumes absorbing overflow and distinguishes roots of unity at sufficient precision. The paper leaves the exact bit layout and per-operation rounding unspecified.',final,prefix);
}

{
  const final = {}, prefix = {};
  for (const task of ['s5','a5']) {
    const steps = ['Theorem 1(i) at degree five gives one ungated layer with four Householder factors per token. Appendix B.2 decodes the product at every position. [Theorem 3(i), v7](../../materials/44-2502.10297v7-deltaproduct/neurips_2024.tex#L878)'];
    if (task === 'a5') steps.push('Restrict the token alphabet to the 60 even permutations. Inverses and products of even permutations stay in A₅, so every emitted label belongs to A₅.');
    steps.push('The source multiplies the newest input on the left. Encode each token g as g⁻¹ in the transition lookup. At position i the source label is gᵢ⁻¹⋯g₁⁻¹. Invert it in the same finite decoder to emit g₁⋯gᵢ. Both lookup maps are fixed across lengths.');
    prefix[task] = chain(['dp44-prefix'],[...steps,'Emit this label after each token in one scan. The empty input emits no labels.']);
    final[task] = chain(['dp44-prefix'],[...steps,'Read the last label. With no tokens the initial state (1,2,3,4,5) decodes to the identity.']);
  }
  trackingRow('track-deltaproduct','DeltaProduct · one layer','dp44',
    'Ungated, one head, four generalized Householder factors per token. Five permutation coordinates, a task-dependent initial state and a fixed group-label decoder.',final,prefix);
}
