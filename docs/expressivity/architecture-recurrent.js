// The same IDs select the model card and both output modes in the tracking catalog.
const recurrentColumns = {
  'track-srn': {heading:'Elman · saturated tanh', claim:'r05-reg', paper:'05', line:531},
  'track-gru': {heading:'GRU · saturated gates', claim:'gru-reg', paper:'05', line:586},
  'track-rnn': {heading:'Sign RNN-SSM', claim:'r04-rnn', paper:'04', line:597},
  'track-deltaproduct': {heading:'DeltaProduct · 4 Householder factors', claim:'dp44-prefix', paper:'44', line:884},
  'track-s4': {heading:'S4 · fixed transition', claim:'r04-s4', paper:'04', line:491},
  'track-s6': {heading:'S6 / Mamba · diagonal', claim:'r04-s6', paper:'04', line:546},
  'track-ids4': {heading:'IDS4 · full transitions', claim:'r04-ids4', paper:'04', line:647},
  'track-invariant': {heading:'Fixed diagonal · rational phases · fixed fractional bits', claim:'svh-phase-parity'},
  'track-nonnegative': {heading:'Nonnegative diagonal (includes Mamba) · fixed fractional bits', claim:'svh-parity'},
  'track-dcd1': {heading:'Complex diagonal · 1 layer', claim:'dcd-one', section:'S4.SS1'},
  'track-dcd2': {heading:'Complex diagonal · 2 layers', claim:'dcd-stack', section:'S4.SS2'}
};

function recurrentFields(id) {
  const variant = specVariant(id);
  const {values} = specification(variant.base, variant);
  const fields = {Setting:modelRows[id].setting};
  for (const key of ['length','update','nonlinear','matrix','factors','matrixInput','input','markers','depth','width',
    'data','bits','fractional','range','overflow','local','sum','scan','post','dependence','read','decoder']) {
    if (values[key] && values[key] !== unindexed) fields[evidence.fieldDictionary[key].label] = values[key];
  }
  return fields;
}

function recurrentRefs(id) {
  const {claim, paper, line, section} = recurrentColumns[id];
  const refs = [[evidence.claims[claim].label + ' · atlas claim', 'index.html#map=tracking&panel=claim&item=' + claim]];
  if (paper) {
    const record = papers[paper];
    refs.push([record.title, 'https://arxiv.org/abs/' + record.version],
      ['Pinned theorem or construction · line ' + line, record.tex + '#L' + line]);
  } else if (section) {
    refs.push(['Group tracking classification', 'https://arxiv.org/html/2603.01959v1#'+section],
      ['Finite precision in the proof', 'https://arxiv.org/html/2603.01959v1#A3.SS1']);
  } else if (id === 'track-invariant') {
    refs.push(['SVH · Theorem 13, time-invariant PARITY', 'https://arxiv.org/abs/2405.17394v1'],
      ['Pinned assumptions and proof', '../../materials/35-2405.17394v1-state-space-formal-languages/draft_arxiv.tex#L790']);
  } else {
    refs.push(['State-space PARITY obstruction · Theorem 2 and Appendix B.2', 'https://arxiv.org/html/2405.17394v1#A2.SS2']);
  }
  return refs;
}

function recurrentTracking(id, task, output) {
  const row = modelRows[id];
  const cell = (output === 'prefix' ? row.prefixCells : row.cells)[task];
  const refs = recurrentRefs(id);
  if (cell?.kind === 'searched') {
    refs.push(['Search record and comparison papers','index.html#map=tracking&panel=gap&item='+cell.gap],
      ['Precision and PARITY restrictions','REFERENCES.md#svh'],['Mixed S4D and Mamba stacks','REFERENCES.md#unified'],
      ['Modular position predicates','REFERENCES.md#anl'],
      ['Counter with explicit modulo readout','REFERENCES.md#negative']);
    if (task === 'a4z5') refs.push(['Complex diagonal group classification','REFERENCES.md#dcd']);
    refs.push(['Closest fixed-fractional-precision result','#'+new URLSearchParams({target:task,
      model:id==='track-s4'?'track-invariant':'track-nonnegative',output,direction:'lower'})]);
    return {kind:'missing',tag:'Searched',refs,why:cell.note};
  }
  if (!cell) {
    return {kind:'missing', tag:'Gap', refs, why:'A result for this product and output mode under the selected model assumptions remains to be indexed.'};
  }
  const why = cell.steps.join(' ').replace(/\[([^\]]+)\]\(([^)]+)\)/g, (_, label, href) => {
    refs.push([label, href]);
    return '';
  }).trim();
  return {kind:cell.condition ? 'depends' : cell.kind === 'no-chain' ? 'fails' : 'covers',
    tag:'Lit → derived', condition:cell.condition, why, refs};
}

// Class rows quantify over decision languages. A construction for one group
// supplies a witness for a separation, never containment of an entire class.
function recurrentBound(id, target, direction) {
  const refs = recurrentRefs(id);
  const result = (kind, why) => ({kind, why, refs, tag:kind === 'missing' ? 'Gap' : 'Lit → derived'});
  const convolution = id === 'track-s4' || id === 'track-s6';
  const saturated = id === 'track-srn' || id === 'track-gru';
  if (id === 'track-deltaproduct') {
    return result('missing','The indexed construction computes permutation products. The atlas has no indexed proof of this whole-class inclusion for this model.');
  }
  if (id === 'track-invariant') {
    if (direction === 'lower' && target !== 'ac0')
      return result('fails','Every displayed class from TC⁰ upward contains binary PARITY. The time-invariant rational-phase theorem excludes it for this precision and readout.');
    return result('missing','The cited theorem excludes one decision language. This inclusion remains unindexed.');
  }
  if (recurrentColumns[id].section) {
    refs.push(['Finiteness of stored states · Appendix C.5', 'https://arxiv.org/html/2603.01959v1#A3.SS5']);
    const finite = 'With fixed width, fixed finite precision and shared parameters, the joint state has finitely many distinguishable configurations (Appendix C.5). Include the last input symbol in the state for the source’s decoder. This gives a DFA for every such decision.';
    if (direction === 'lower') return result('fails',finite+' The language {0ᵏ1ᵏ} is nonregular yet belongs to nonuniform AC⁰: at each even length a single AND of literals checks the required word. It lies in every displayed class.');
    if (target !== 'ac0' && target !== 'tc0') return result('covers',finite+' Compose its fixed-size transition tables on a balanced binary tree of logarithmic depth. This gives nonuniform NC¹ circuits, contained in the selected class.');
    if (target === 'ac0') {
      refs.push(['PARITY lower bound', 'REFERENCES.md#fss']);
      return result('fails','The cyclic group of order two admits a tracker. Reading the final parity bit witnesses a decision language outside nonuniform AC⁰.');
    }
    return result('missing','The cited characterization concerns full group labels at every prefix. The NC¹ simulation for a fixed finite state set leaves this TC⁰ decision upper bound unsettled in the atlas.');
  }
  if (direction === 'lower') {
    if (saturated) return result('fails','These saturation-limit decisions are exactly REG. The nonregular language {0ᵏ1ᵏ} lies in nonuniform AC⁰: at each even length test the one permitted bit pattern with a single AND of literals. All row classes contain it.');
    if (id === 'track-nonnegative') return result('fails','The convergence proof already excludes alternating acceptance on all-one inputs. The even-length language requires that alternation and has a constant-output nonuniform AC⁰ circuit at each length.');
    if (convolution && !['ac0','tc0'].includes(target))
      return result('depends','If nonuniform TC⁰ is strictly contained in this row class, the TC⁰ simulation rules out coverage of the whole class.');
  } else {
    if (convolution && target !== 'ac0')
      return result('covers','The L-uniform TC⁰ circuit simulates the convolutional output, including a designated Boolean output. Forget uniformity and use nonuniform TC⁰ containment in the selected class.');
    if (!convolution && id !== 'track-nonnegative') {
      if (target === 'ac0') {
        refs.push(['PARITY lower bound', 'REFERENCES.md#fss']);
        return result('fails','The DFA construction recognizes binary PARITY, which lies outside nonuniform AC⁰.');
      }
      if (target === 'tc0') {
        refs.push(['Fixed-group completeness', 'REFERENCES.md#barrington']);
        return result('depends','If nonuniform TC⁰ ≠ NC¹, the fixed S₅ identity language separates the model from TC⁰. A finite automaton tracks its product, and the language is NC¹-complete under AC⁰ reductions.');
      }
      if (saturated || id === 'track-rnn')
        return result('covers','For fixed hidden width these states range over a finite set (' +
          (saturated ? 'the published REG characterization' : 'each coordinate is a sign') +
          '). Compose the symbol transitions in a balanced tree of fixed-size lookup tables. The decision has nonuniform NC¹ circuits, contained in the selected class.');
    }
  }
  return result('missing','The indexed result concerns ' + evidence.claims[recurrentColumns[id].claim].label +
    '. A proof of this direction of inclusion for the whole row class has not been indexed.');
}
