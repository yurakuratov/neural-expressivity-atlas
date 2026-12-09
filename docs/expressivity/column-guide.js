// These definitions describe questions. Cell evidence supplies the answers for each row.
const columnGroups = {
  'Sequence output':'One run returns one exact label per input position at every length.',
  'Prediction loss':'Compare the expected next-symbol cross-entropy to the true source distribution at growing prefix lengths. Vanishing excess loss means that the difference from the optimal predictor tends to zero.',
  Generation:'One fixed positive probability threshold must work at every length. A marked word belongs exactly when every observed next token meets that threshold given its prefix.',
  Arithmetic:'The input encodes a finite-field calculation. The output is the exact value or solution in the specified encoding.',
  'Classification loss':'The target is a yes/no label for the complete input. A single model chosen for a tolerance must have low binary cross-entropy on every input.',
  'Support':'The support consists of complete strings whose probability is strictly positive, including termination.',
  'Statistical approximation':'The paper requires an approximation and a sample-complexity guarantee using a surrogate loss, for each input distribution.',
  Recognition: 'A language is a set of finite strings. To recognize it, one permitted model must accept every member and reject every other string, at every input length.',
  'Language class': 'Take all the languages recognized by models allowed in this row. Equality (=) asks for both directions. Every such model must decide a language in the named class, and every language in that class must have a model.',
  'Upper bound': 'An upper bound limits what every model in the row can do. A ⊆ B means that every member of A belongs to B. Equality is allowed.',
  'Lower bound': 'A lower bound describes what models in this row can achieve. In A ⊆ languages, each language in A can have its own model, subject to the row’s assumptions.',
  Memory: 'These columns ask what the recurrent state can store or how it can change while the network reads a string.',
  Prediction: 'Given a valid prefix, output the set of symbols that can come next in some word of the language. This asks for an answer at every valid prefix.',
  'Circuit bound': 'Can Boolean circuits reproduce the specified answer for every input? A circuit family has a circuit for each input length n. Its size counts gates. Its depth counts successive layers of gates.',
  'Decision functions': 'A decision function outputs one bit per input, 1 for yes and 0 for no. Equality compares all such functions realizable by the row with all those realizable by the circuit class.',
  Simulation: 'One computational model reproduces another’s specified outputs on every allowed input. The column states which machine is simulated and what resources the simulator may use.',
  'Space bound': 'How much temporary work memory does a deterministic algorithm need to decide membership in any language recognized by the row? Here n is input length and the input can be read again.',
  'Time bound': 'How many steps does a deterministic algorithm need to decide membership in any language recognized by the row, as input length n grows?',
  Separation: 'Strict containment (⊊) says every language in the smaller class belongs to the larger class and at least one language belongs only to the larger class.',
  'Promise task': 'The required inputs satisfy a stated condition, called a promise. Correctness is required on every input satisfying it.',
  Representation: 'Can the model encode the specified mathematical values exactly using the datatype allowed by the row?',
  Evaluation: 'Here the input itself describes a circuit and assigns values to its inputs. The model must return the value of its designated output gate.',
  Distinguishability: 'Can the network give two graphs different outputs whenever the specified graph test separates them?',
  'Uniform norm': 'Measure approximation error by the largest absolute difference between the target and the network output over the entire input domain.',
  'Group action': 'Equivariance means that transforming the input and then running the layer gives the same result as running the layer and applying the prescribed transformation to its output.',
  Factorization: 'How do the network’s operations express the multidimensional array of coefficients in its score function using smaller factors?',
  'Tensor rank': 'CP rank is the smallest number of rank-one terms whose sum equals the coefficient tensor. Each rank-one term is a product of one vector factor per input mode.'
};

const starFreeMeaning = 'Star-free languages can be built from finite languages using union, concatenation and complement.';
const thresholdMeaning = 'TC⁰ uses polynomially many gates and a depth bound independent of input length. Its gates may have arbitrarily many inputs. A threshold gate can, for example, output 1 when at least half its input bits are 1.';
const acMeaning = 'AC⁰ uses polynomially many AND, OR and NOT gates in constant depth, with arbitrarily many inputs to AND and OR.';
const nonuniformMeaning = 'Nonuniform means that each length may have its own circuit without a required algorithm for constructing it.';
const evaluationMeaning = 'Given the model’s input, evaluation computes its specified output. For the paper 01 transformer this includes the bits of the final state at every token position.';

const foMeaning = 'FO-uniform means fixed first-order logical formulas describe the circuit family’s gate types and wiring.';

const columnMeanings = {
  cubicTime:'Can every binary language decidable in O(n³) deterministic multitape steps be recognized by some fixed model in this row? Here n counts input tokens.',
  quadraticTime:'Can every language recognized by this row be decided in O(n²) deterministic multitape steps on the original word? The model’s own local clock uses the bit length of an individual call.',
  focLower:'Can each sentence in the paper’s two-sorted counting logic be implemented by a classifier? It uses unary modular position tests, exact counts of positions and addition of counts.',
  focUpper:'Can one such counting sentence describe each permitted classifier’s binary decision at every length?',
  monLower:'Can the model recognize every language definable by first-order logic over word order and arbitrary unary predicates on position and length?',
  ltlCount:'Can it implement every formula in the cited extension of linear temporal logic with numerical predicates, counts before and after positions, and linear comparisons?',
  fomUpper:'Does one first-order sentence with majority quantification, order, letter tests and the BIT predicate reproduce the final binary decision at every length?',
  uniformDecision:'For each model, can a logspace machine given the length in unary build a constant-depth, polynomial-size threshold circuit for its membership bit?',
  equalP:'Are these exactly the languages decidable by a deterministic Turing machine within polynomial time? The model and its polynomial may depend on the language.',
  equalRE:'Are these exactly the recursively enumerable languages? Each member must eventually have an accepting witness. A computation on a nonmember may continue forever.',
  lossParity:'Hahn’s two-state source can stop only after an even number of ones. Can expected next-symbol excess cross-entropy on long prefixes tend to zero?',
  lossDyck:'Hahn’s grammar generates two kinds of matching brackets. Can the expected next-symbol excess cross-entropy on long prefixes tend to zero?',
  genCapped:'For each supplied maximum length N, do the thresholded next-symbol probabilities characterize the bounded-Dyck language up to N? The construction may use N explicitly.',
  dfaStates:'For each fixed finite transition table, start state and horizon T, can some model return the correct states after positions 1 through T on every length-T word?',
  solvStates:'The same trajectory question for machines whose transformation semigroup has only solvable subgroups. Both the table and the start state are fixed before choosing the simulator.',
  nonsolvStates:'For a nonsolvable semiautomaton, can the bounded family realize the state trajectory with the paper’s continuous simulation on every horizon?',
  arithAnswer:'For a fixed prime p, evaluate each valid bracketed expression over the prime field. A transcript construction must finish with the correct value.',
  eqAnswer:'For a fixed prime p, return the solution of each valid uniquely solvable system of m linear equations in m variables over the field.',
  allCFL:'For each fixed context-free language, can the stated family decide membership on every input of every length? A grammar may be fixed in advance.',
  cfgInput:'Given both a canonical context-free grammar and a word, decide whether the grammar generates that word. The grammar is part of this input.',
  dpSim:'For each dynamic program meeting the four hypotheses in paper 58 and each length cap, can the model emit the ordered state/value trace and compute the answer?',
  classLoss:'For every η > 0, does one choice of parameters give odd binary PARITY a correct membership label with loss at most η on every word?',
  positiveP:'Does every polynomial-time decidable language occur as the set of strings with strictly positive generator weight?',
  smTime:'Can the specified class approximate bounded-time machines with Wei et al.’s distributional 0–1 error and sample bound for the all-layer margin surrogate?',
  dyckSpace:'For k bracket types and depth cap m, must a generator store at least m log₂(k) bits across all coordinates between steps?',
  uniformSim:'Can every decision of the row’s recognizers be reproduced by an arbitrary-precision recognizer whose attention is uniform?',
  fastUniform:'Can each language be decided by constant-depth polynomial-size threshold circuits with DLOGTIME-uniform wiring?',
  floatZeros:'For fixed total precision p, do all entries of a uniform attention vector round to zero at sufficiently large lengths in the specified float format?',
  normalBits:'Does each recognizer have an equivalent informative normal form with O(log n) bits per activation and per attention score at each position?',
  oddParity:'Accept binary words with an odd number of ones. Thus 1011 is accepted, while 11 and the empty word are rejected.',
  majority:'On nonempty binary words, accept iff there are strictly more ones than zeros. Reject ties, including 10.',
  dyckOne:'One bracket type and no depth limit. Every prefix must have at least as many opens as closes, and the final counts must match.',
  shuffleDyck:'For every fixed k ≥ 1, can a model recognize words whose projection to each bracket type is balanced? Crossings such as ([)] are allowed.',
  boundedDyck:'For every fixed k,D ≥ 1, can a model chosen for k and D check properly nested types and maximum stack depth D on all word lengths? Crossings such as ([)] fail.',
  genBounded:'For fixed k and D, do next-token probabilities characterize exactly the marked Dyck(k,D) words by the threshold test? Input length can grow arbitrarily.',
  genDyck:'For fixed k, does the same threshold test characterize properly nested marked words with no maximum stack depth?',
  sscm:'Does every simplified stateless counter language have a recognizer? The current symbol chooses each integer increment and state. The final decision sees that state and the counter zero flags.',
  foMod:'Is the language class exactly first-order logic over ordered word positions and letter tests, enriched with unary tests for position modulo fixed integers?',
  foMon:'Is this class exactly first-order logic on ordered word positions with letter tests and arbitrary unary numerical predicates on position and length?',
  ones:'At each position output the number of 1s from the first bit through this position, inclusive. The empty word has no output positions.',
  count: 'Accept exactly a block of a’s followed by equally many b’s. For example, aabb is accepted and aab is rejected.',
  prefix: 'Accept if the string starts with k a’s followed by k b’s for some k > 0. Any suffix is allowed. For example, aabba qualifies because it starts with aabb.',
  regular: 'REG consists of languages a finite automaton can decide using a fixed finite set of states. Does the row recognize exactly these languages?',
  counters: 'Can every language recognized by the row be decided by a machine with finite control and finitely many integer counters, taking one transition per input symbol?',
  states: 'Fix the model and its width k. Across all strings of length n, count the distinct reachable cell states (hidden states for cells with no separate memory). Is this count at most C·nᵏ for some constant C and all sufficiently large n?',
  operations: 'Can input symbols cause a stored count to increase by one, decrease by one or reset to zero, under the row’s numerical assumptions?',
  parity: 'Over the one-letter alphabet {a}, accept strings of even length, including the empty string, aa and aaaa. The star allows zero or more repetitions of aa.',
  bitparity: 'On a binary string, accept exactly when the number of 1s is even. For example, 11 is accepted and 10 is rejected, although their lengths agree.',
  predictive: 'Restrict attention to regular languages. Are the ones whose valid next symbols the model can predict exactly the star-free languages?',
  tc: 'For each permitted model, can a TC⁰ circuit for each input length reproduce its output bits on every input of that length?',
  uniform: 'Can TC⁰ circuits reproduce the model’s output bits with a single circuit generator? Given n in unary (a string of n ones), the generator must write the length-n circuit using O(log n) work space.',
  fo: 'Does the row recognize exactly the languages decidable by FO-uniform TC⁰ circuits?',
  loop: 'For each fixed d ≥ 1, does the row recognize exactly the languages decidable by polynomial-size threshold circuits of depth O((log n)ᵈ) with FO uniformity?',
  convert: 'Given any eligible encoder with full attention, positional feature 1/i and depth ℓ, can a causal decoder of the same depth, with no positional encoding and ℓn appended blanks, match all n encoder outputs at its last n positions?',
  equalac: 'Are the row’s yes/no functions exactly those computable by nonuniform AC⁰?',
  equaltc: 'Are the row’s yes/no functions exactly those computable by nonuniform TC⁰?',
  ac: 'For every language recognized by the row, can nonuniform AC⁰ circuits compute the accept/reject bit?',
  star: 'Does the row recognize every star-free language and only those languages?',
  starupper: 'Is every language recognized by the row star-free?',
  past: 'Does the row recognize exactly the languages described by token tests, Boolean connectives and the temporal test “this property held at some earlier position”?',
  soluble: 'Fix any finite soluble monoid, a set with an associative product and identity whose subgroups are all solvable. Can a model chosen for that monoid compute the ordered product of the input symbols for every word length?',
  converse: 'Assume TC⁰ ≠ NC¹, where NC¹ allows polynomial-size circuits of logarithmic depth with bounded fan-in. Under that hypothesis, must every finite monoid whose word problem this row solves have only solvable subgroups?',
  space: 'Can every language recognized by the row be decided with O(log n) work space? L is the class of languages with such a deterministic algorithm.',
  linear: 'Can every language recognized by the row be decided with O(n) work space? DSPACE(n) is deterministic linear space.',
  time: 'Can every language recognized by the row be decided in polynomial time by a deterministic algorithm? P is the class of languages with such an algorithm.',
  hard: 'For every language decidable in deterministic polynomial time (P), is there a model satisfying the row’s assumptions that recognizes it at every input length?',
  allreg: 'For every language decidable by a finite automaton, can a model in this row recognize it at every length under the stated resource bounds?',
  hierarchy: 'CoT(r) allows O(r(n)) intermediate reasoning tokens. Under the theorem’s budget conditions, does allowing O(r(n)¹⁺ᵋ) tokens, for fixed ε > 0, add at least one language while preserving all the old ones?',
  graph: 'Given a directed graph, a start vertex and two candidates, exactly one candidate is reachable from the start. Can the decoder identify it under the stated context and reasoning-step bounds?',
  ram: 'For each fixed word-RAM program, can a decoder reproduce t ≥ n machine steps using O(t κ(w)) decoding steps? A word RAM operates on w-bit words in random-access memory. κ(w) counts the serial work allowed per instruction.',
  ac1: 'Does the row recognize exactly the languages decided by polynomial-size, O(log n)-depth circuits with unbounded-input AND and OR gates and NOT gates?',
  tc1: 'Does the row recognize exactly the languages decided by polynomial-size, O(log n)-depth circuits with unbounded-input threshold gates?',
  upper0: 'Can a nonuniform TC⁰ circuit family decide every language recognized by the row?',
  embed: 'Can every positional fraction required by the proposed circuit encoding be stored with its exact value at every valid input length? PE means positional encoding.',
  cvp: 'CVP means circuit value problem. Given a valid prefix encoding of a depth-one threshold circuit and an input assignment, can the row compute the output bit? Here “prefix” names the circuit serialization.',
  cvpd: 'For each depth bound d, can one 2d-layer transformer compute the output bit for every valid prefix encoding of a depth-d threshold circuit and assignment, across circuit sizes?',
  wl: 'The 1-dimensional Weisfeiler–Leman test (1-WL) refines each node’s label using its current label and the multiset of neighbor labels. Whenever the test separates two graphs, can a network in the row distinguish them?',
  beyond: 'If a network distinguishes a pair of graphs, must 1-WL also distinguish them? This is the reverse inclusion to the “Matches 1-WL distinction” column.',
  dense: 'For every continuous real-valued target on the m-dimensional unit cube and every error tolerance ε > 0, is there a network whose error is below ε at every point?',
  rotate: 'SO(3) is the group of rotations in three dimensions. Does rotating the input positions and features rotate the outputs according to their specified representations?',
  translate: 'If all input points shift by the same vector, do the output points shift by that vector while their attached features retain their values?',
  cp: 'Can the network’s coefficient tensor be written as a sum of outer products, with a rank-one term for each hidden channel? This is its CP decomposition.',
  ht: 'Does the architecture build the coefficient tensor by recursively combining factors for groups of inputs along a tree? This is a hierarchical Tucker decomposition.',
  rank: 'For the balanced hierarchy with N input modes, M features per mode and bottom rank r₀, are at least min(M,r₀)^(N/2) rank-one terms required for almost every choice of real parameters? “Almost every” allows an exceptional set of Lebesgue measure zero.'
};

// Display each shared term once, next to the columns that use it.
const guideTerms = [
  ['Evaluation ∈', evaluationMeaning+' Here ∈ means that a circuit family of the named kind can compute this function.', ['tc','uniform']],
  ['Star-free', starFreeMeaning, ['star','starupper','predictive']],
  ['AC⁰', acMeaning, ['equalac','ac','xor']],
  ['TC⁰', thresholdMeaning, ['tc','uniform','fo','equaltc','upper0','converse','xor','z60','a4z5']],
  ['Nonuniform', nonuniformMeaning, ['tc','ac','ac1','tc1','upper0','equalac','equaltc']],
  ['FO-uniform', foMeaning, ['fo','loop']],
  ['Uniform', 'The circuit family for binary XOR can be generated by one algorithm using logarithmic work space. Outside AC⁰ means that even a separate constant-depth polynomial-size AND/OR/NOT circuit for each length cannot solve it at all lengths.', ['xor']],
  ['NC¹-complete under AC⁰ reductions', 'The identity decision has bounded-input, polynomial-size circuits of logarithmic depth. Every problem in NC¹ can be translated into an instance of this decision problem by AC⁰ circuits.', ['a5','s5']]
];

const assumptionColumns = {
  'Iteration interface': {
    vector:'Append the last hidden vector as a new input position on each iteration.',
    loop:'Apply the same block again to the hidden states at the existing positions.'
  },
  'Precision per coordinate': {
    fixed:'Each stored coordinate has a constant bit budget independent of input length n.',
    log:'The number of bits per stored coordinate grows at most logarithmically with n.'
  },
  'Recurrent encoder': {
    qrnn:'A one-layer saturated quasi-recurrent network computes its gates from a fixed window of input symbols.',
    lstm:'A one-layer saturated long short-term memory network carries its cell state and uses the previous hidden state to compute its gates.'
  },
  'Final decoder': {
    d1:'Decide membership by comparing one weighted sum of the final exposed state, plus a bias, to a threshold.',
    d2:'Apply one layer of threshold tests to the final exposed state, then apply a second threshold to their outputs.'
  },
  'Feedback channel': {
    token:'Emit one symbol from a fixed finite vocabulary and re-embed it as the next input.',
    vector:'Append the rounded final hidden vector as the next input embedding. With d coordinates of p bits each, the item can carry up to dp bits.'
  },
  'Sequential budget': {
    log:'Use at most O(log n) generated reasoning steps for n original input tokens.',
    linear:'Use at most O(n) generated reasoning steps for n original input tokens.',
    poly:'Use at most polynomially many generated steps, with a fixed exponent independent of n.'
  },
  'Attention rule': {
    avg:'Select all visible positions tied for the largest score and average their values equally.',
    soft:'Exponentiate the visible scores and normalize them to weights that sum to one, then take the weighted sum of values under the row’s arithmetic.'
  },
  'Visible keys': {
    causal:'A query at position i can attend to every position from 1 through i, including itself.',
    strict:'A query at i can attend only to earlier positions, from 1 through i − 1.',
    full:'A query can attend to every position of the supplied sequence, including later positions.'
  },
  'Activation precision': {
    constant:'The number p of bits used to store a scalar is fixed across input lengths.',
    log:'A scalar uses p = c log n bits, with input length n and fixed c > 0.',
    poly:'A scalar uses p = nᶜ bits, with input length n and fixed c > 0.'
  },
  'Position encoding': {
    none:'The input has no supplied positional encoding. The causal mask and beginning-of-sequence marker still apply.',
    inverse:'At one-based position i, supply the rounded value 1/i in a reserved input coordinate.'
  },
  'Source setting': {defined:'Use the model assumptions in the cited definition for each row.'}
};

// Headings and their accessible descriptions point to the same visible guide entries.
function guideId(group, label='') {
  return 'guide-'+encodeURIComponent(group)+'/'+encodeURIComponent(label);
}

function headingDescriptions(s, id, label, group) {
  const ids=[guideId(group,label)];
  if(s.view==='capabilities') {
    for(const [term,,predicates] of guideTerms) {
      if(predicates.includes(id)) ids.push(guideId('Terms in these columns',term));
    }
  }
  return ids.join(' ');
}

function guideBlock(title, intro, entries) {
  const items=entries.map(([label,meaning])=>'<div><dt>'+enc(label)+'</dt><dd id="'+enc(guideId(title,label))+'">'+enc(meaning)+'</dd></div>').join('');
  return '<section><h3>'+enc(title)+'</h3>'+(intro?'<p id="'+enc(guideId(title))+'">'+enc(intro)+'</p>':'')+'<dl>'+items+'</dl></section>';
}

function columnGuide(s, displayed) {
  const inSlice=s.view==='assumptions';
  const ids=inSlice?[s.predicate]:displayed.cols.map(([id])=>id);
  const blocks=[];
  if(s.map==='tracking'){
    const prefix=s.output==='prefix';
    const output=prefix?'Output the running product at every position in one run.':'Output the final product of the whole sequence.';
    blocks.push(guideBlock('Group product',
      'Each column fixes a finite group and encodes one element per input token. '+output+
      ' The class under the heading describes the computational difficulty of the task. The badge answers whether the row’s architecture can perform it.',
      ids.filter(id=>!trackingTasks[id].decision).map(id=>{
        const t=trackingTasks[id];
        const result=prefix?t.prefixes.join(', '):t.prefixes.at(-1);
        return [t.name,t.definition+' For input '+t.input.join(' · ')+', the '+(prefix?'running products are ':'final product is ')+result+'.'];
      })));
    for(const id of ids.filter(id=>trackingTasks[id].decision)){
      const t=trackingTasks[id];
      const output=prefix?'Return the majority decision at every prefix in one run.':'Return one decision for the whole word.';
      blocks.push(guideBlock(predicates[id][0],'A recognition task asks for a yes/no decision.',[
        [t.name,output+' '+t.definition+' For input '+t.input.join(' · ')+', the output is '+(prefix?t.prefixes.join(', '):t.prefixes.at(-1))+'.']
      ]));
    }
  }else{
    const groups=new Map();
    for(const id of ids){
      const [group,label]=predicates[id];
      if(!groups.has(group))groups.set(group,[]);
      groups.get(group).push([label,columnMeanings[id]]);
    }
    for(const [group,entries] of groups)blocks.push(guideBlock(group,columnGroups[group],entries));
    if(inSlice){
      const axis=displayed.axes[1];
      const entries=displayed.cols.map(([id,label])=>[label,axis==='Model variant'?modelRows[id].setting:assumptionColumns[axis][id]]);
      blocks.push(guideBlock(axis,'Each column fixes this setting for the question above.',entries));
    }
  }
  const terms=guideTerms.filter(([, ,uses])=>uses.some(id=>ids.includes(id)));
  if(terms.length)blocks.push(guideBlock('Terms in these columns','',terms));
  return blocks.join('');
}
