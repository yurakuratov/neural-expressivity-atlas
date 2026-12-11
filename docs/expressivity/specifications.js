// The field schema is compiled from FIELDS.md. Row IDs remain valid URL aliases.
'use strict';
const unspecified = 'unspecified by source';
const unindexed = 'not yet indexed';
const inapplicable = 'not applicable';
const unrestricted = 'unrestricted by definition';
const fixed = 'independent of n';
const coord = 'one scalar coordinate';
const tokenState = 'one token’s hidden state';
const logBits = 'O(log n)';
const contextBits = 'O(log(n + T))';
const fixedBits = 'O(1)';
const full = '{j ∣ 1 ≤ j ≤ N}';
const causal = '{j ∣ 1 ≤ j ≤ i}';
const past = '{j ∣ 1 ≤ j < i}';
const future = '{j ∣ i < j ≤ N}';
const weighted = 'weighted sum';
const meanMax = {rule:'argmax', tie:'uniform over maximizers', pool:'mean of maximizing values'};
const softmax = {rule:'softmax', tie:inapplicable, pool:weighted};
const uniqueMax = {rule:'argmax', pool:'selected value', accType:inapplicable, accBits:inapplicable};
const noPE = {pe:'none', inject:inapplicable};
const onePass = {channel:'none', budget:'0', payload:inapplicable, history:inapplicable};
const tokenItem = {channel:'discrete token', payload:'≤ ⌈log₂ |Σ|⌉', history:'all earlier appended items', steps:'shared'};
const vectorItem = {channel:'hidden vector', payload:'d coordinates', history:'all earlier appended items', steps:'shared'};
const sizeFixed = {depth:fixed, width:fixed, heads:fixed, dependence:fixed};
const preNorm = {norm:'projected layer norm', normAt:'pre'};
const noteRef = key => '['+key.toUpperCase()+'](REFERENCES.md#'+key+')';
const proofDir = '../../lean/Papers/01-2207.00729v4-ParallelismTradeoff/lean/';
const leanRef = (decl,file,line) => '['+decl+']('+proofDir+file+'.lean#L'+line+')';
const families = Object.create(null);
const variants = Object.create(null);
const variantAliases = Object.create(null);
const sequence = {input:'token sequence', length:'n = number of original input tokens', alphabet:'fixed finite Σ'};
const types = {
  transformer:['sequence','transformer'], recurrent:['sequence','recurrent'],
  autoregressive:['sequence'], graph:['graph'], geometry:['geometry'], approximation:['approximation'], algebra:['algebra']
};
function family(id, type, fields, source, symbols={}, derived={}) {
  const base = types[type].includes('sequence') ? sequence : {};
  const values={...base,...fields};
  if (type==='transformer' && values.channel==='none') values.steps=inapplicable;
  if (values.accType===inapplicable)
    for(const key of ['accBits','accFractional','accRange','accRule','sum'])values[key]=inapplicable;
  families[id] = {type, fields:values, source, symbols, derived};
}
const generalAttention = {...onePass, mask:full, score:'specified binary similarity', rule:'normalized similarity',
  pool:weighted, pe:'symbol and position function', inject:'joint input embedding', depth:fixed, heads:fixed, params:unspecified,norm:unspecified,
  object:tokenState, bits:logBits};
family('t01','transformer',{...generalAttention,local:'O(log n)-space local functions (§4 definition)'},noteRef('p01')+' §4');
family('t01-general','transformer',{...generalAttention, input:'prefix threshold circuit and assignment',
  depth:'2D', dependence:fixed, data:'two signed-magnitude fields', read:'designated circuit output',
  local:'bounded activation', deadline:'valid prefix encodings'},noteRef('p01')+' §§4, 7 · '+evidence.claims['r01-cvp'].lean,
  {D:'depth bound of the encoded circuit, fixed across input sizes'});
family('t01-eval','transformer',{...onePass,...meanMax, score:'dot product', mask:full,
  input:'prefix threshold circuit and assignment', pe:'length-dependent fractional features',
  depth:'2 at circuit depth 1', data:'Appendix A floats or exact rationals (separate interpretations)'},
  noteRef('p01')+' §7 · '+evidence.claims['r01-emb'].lean+' · '+evidence.claims['r01-route'].lean);
const padded = {...sizeFixed,...onePass,...meanMax,...preNorm, norm:'projected layer norm or projected RMS norm', object:coord, data:'p-bit datatype',
  bits:'p', positions:'shared', params:fixed, exact:'p = c log n or p = nᶜ', weightType:'ℚ', score:'dot product', activation:'ReLU',
  round:'nearest representable', roundTie:'higher value', sum:'n-ary sum', roundAt:'once per sum or normalization',
  markers:'BOS prepended', padding:'polynomially many blanks permitted'};
family('t02','transformer',{...padded,...noPE,mask:causal,depth:'fixed or shared-block iteration'},noteRef('p02')+' model and datatype appendix');
family('t02-full','transformer',{...padded,markers:unspecified,mask:full,pe:'1/i',depth:'ℓ ≥ 1'},noteRef('p02')+' unmasked-to-causal lemma and fixed-depth theorem');
const decoder03 = {...sizeFixed,...tokenItem,...preNorm, object:coord, data:'p-precision float',weightBits:unspecified,accBits:unspecified,
  bits:contextBits, params:fixed, round:'p-truncation', sum:'n-ary sum', read:'last position', decoder:'linear vocabulary readout',
  activation:'linear-time scalar nonlinearity', positions:'shared', layers:'layer-specific', local:'effective single-step evaluation'};
family('t03','transformer',{...decoder03,mask:causal+' or '+past, rule:'normalized similarity', pool:weighted,
  score:'scaled dot product',pe:'O(log n)-time position function',inject:'additive'},noteRef('p03')+' decoder definition and resource bounds');
family('t03-tm','transformer',{...decoder03,...meanMax,pe:'none or supplied position encoding',mask:past,markers:'BOS or first-position indicator',
  score:'dot product'},noteRef('p03')+' strict decoder construction');
family('t07','transformer',{...sizeFixed,...tokenItem,...meanMax,mask:'{j ∣ 1 ≤ j ≤ i} ∖ Eᵢ',
  pe:'length-indexed position channels', inject:'token plus position', object:coord, bits:contextBits,
  history:'earlier tokens subject to step-specific masks', norm:'optional multi-layer norm', read:'last position',
  decoder:'accept-symbol test'},noteRef('p07')+' decoder and appendix mask',{E:'positions excluded by the designated decoding-step mask'});
family('t13-q','transformer',{...onePass,...meanMax,mask:full,depth:fixed,heads:fixed,width:fixed,
  alphabet:'binary',inject:'joint input embedding',pe:'symbol and position function',positions:'shared',
  data:'exact rational',object:coord,range:'unbounded',accType:'exact rational',round:'none',sum:'exact rational sum',
  local:'score and activation time O(m²)',read:'first position',decoder:'affine threshold'},
  noteRef('p13')+' Appendix C · [Local clock](../../materials/13-2106.16213-merrill-sabharwal-smith-saturated-transformers/appendix.tex#L39)',
  {m:'bit length of the complete encoded input to one local call'});
family('t13-f','transformer',{...onePass,...meanMax,mask:full,depth:fixed,heads:fixed,width:fixed,
  alphabet:'binary',inject:'joint input embedding',pe:'symbol and position function',positions:'shared',
  data:'dyadic float',object:coord,range:'unbounded',accType:'dyadic float',pool:'weighted sum of maximizing values',
  round:'truncate the reciprocal of the tie count',sum:'align dyadic denominators and sum numerators',
  local:'score and activation time O(m²)',read:'first position',decoder:'affine threshold'},
  noteRef('p13')+' Appendices A and C · '+evidence.claims['r13-f-cubic'].lean,
  {m:'bit length of the complete encoded input to one local call'});
family('t13','transformer',{...onePass,...meanMax,mask:full,depth:fixed,heads:fixed,pe:'symbol and position function',
  inject:'joint input embedding',data:'dyadic float',object:'encoded value', local:'size-preserving functions',
  sum:'align dyadic denominators and sum numerators',read:'first position',decoder:'affine threshold'},
  noteRef('p13')+' saturated attention and size preservation',{}, {bits:{value:logBits,source:noteRef('p13')+' saturated-size corollary'}});
family('t-gu','transformer',{...onePass,...uniqueMax,mask:full,depth:fixed,heads:fixed,score:'real-valued function',
  tie:'leftmost maximizer', data:'arbitrary activation set', bits:unrestricted,object:'activation',
  pe:'symbol, position and length function', inject:'joint input embedding',markers:'EOS appended',evaluated:'n + 1',
  read:'last position',local:unrestricted,decoder:'acceptance function'},noteRef('haf')+' GUHAT definition');
const hard = {...onePass,...uniqueMax,depth:fixed, heads:fixed, width:fixed,dependence:fixed,
  tie:'leftmost or rightmost maximizer', mask:past+' or '+future,read:'last position',norm:'none'};
const flArithmetic={...onePass,positions:'shared',object:coord,round:unspecified,accBits:unspecified};
family('bag','transformer',{...flArithmetic,...noPE,...softmax,mask:causal,score:'zero dot product',activation:'ReLU',
  data:'exact normalized integer counts',bits:unspecified,norm:'none',dependence:fixed},noteRef('p46')+' §4 and counter-machine appendix');
family('cc-parity-model','transformer',{...flArithmetic,...softmax,score:'scaled dot product',mask:full,
  markers:'CLS prepended',evaluated:'n + 1',data:'real',bits:unspecified,activation:'ReLU',inject:'additive',
  read:'CLS',decoder:'sigmoid above one half',dependence:fixed},noteRef('p47')+' encoder and PARITY construction');
const yaoSource=noteRef('p48')+' model definitions and bounded-depth theorems';
family('yao','transformer',{object:coord,bits:'O(log N)',score:'dot product',width:'O(log k)',
  markers:'BOS prepended, EOS appended',evaluated:'n + 2',inject:'position coordinates',accBits:unspecified,round:unspecified},
  yaoSource,{k:'number of bracket types, fixed before choosing the network',D:'positive maximum stack depth, fixed before choosing the network'});
family('yca-mon-model','transformer',{...hard,pe:'arbitrary finite image over positions and lengths',inject:'dedicated predicate coordinates permitted',object:coord},
  noteRef('yca')+' finite-image position corollary');
family('t-star','transformer',{...hard,...noPE,object:coord},noteRef('yca')+' base equivalence',{},
  {bits:{value:fixedBits,source:noteRef('yca')+' finite-image argument for a fixed NoPE network'}});
family('yca-inclusive','transformer',{...hard,...noPE,mask:causal+' or {j ∣ i ≤ j ≤ N}'},noteRef('yca')+' Theorem 6');
family('yca-sine','transformer',{...hard,pe:'sinusoidal, rational frequencies in turns per position',inject:'additive'},noteRef('yca')+' Corollary 8');
family('t-fp','transformer',{...onePass,...sizeFixed,...softmax,...noPE,score:'dot product',mask:past,
  markers:'EOS appended',evaluated:'n + 1',object:coord,bits:fixedBits,data:'fixed finite numeric domain',
  norm:'layer norm',normAt:'post',read:'last position',decoder:'positive classifier score'},
  noteRef('lc')+' §3 and Appendix B');
const monoid = {...onePass,...sizeFixed,...noPE,mask:causal,score:'dot product',object:coord,bits:logBits,
  weightType:'ℚ',positions:'shared',params:fixed,normAt:'pre',activation:'ReLU',read:'last position',decoder:'argmax',input:'normalized token lookup'};
family('t06','transformer',{...monoid,...meanMax},noteRef('p06')+' AHAT and log precision');
family('r06-soft','transformer',{...monoid,...softmax},noteRef('p06')+' SMAT and log precision');
family('t-coco','transformer',{budget:unspecified,bits:unspecified,channel:'mixed token and vector',payload:'one vocabulary symbol or d coordinates',
  mask:causal,history:'all earlier appended items',markers:'latent start and end markers',
  decoder:'LM head at vocabulary positions',steps:'shared'},noteRef('coco')+' latent and language modes');
family('t-graph','transformer',{...vectorItem,...softmax,mask:causal,score:'dot product',weightType:'ℝ',data:'ℝ',object:coord,bits:unrestricted,
  input:'serialized edges, root and two candidates',markers:'prompt and answer markers',depth:'2',width:'O(|Σ|)',
  pe:'sinusoidal',inject:'dedicated subspace',norm:'L2',budget:'C > graph diameter',evaluated:'bounded total context',
  dependence:'fixed per context cap',read:'answer position',decoder:'candidate selection'},noteRef('zhu')+' reachability construction',
  {C:'number of continuous thoughts within the total context cap'});
const ygSource=noteRef('yg')+' §2 and Appendix J';
family('t-yg','transformer',{...sizeFixed,...vectorItem,...softmax,mask:causal,score:'scaled dot product',alphabet:'{0, 1}',
  markers:'BOS prepended, EOS appended',evaluated:'n + 2 + T',weightType:'ℚ',object:coord,data:'binary grid',
  round:'floor',roundAt:'coordinate writes at prescribed working and storage precisions',norm:'layer norm',normAt:'post',
  activation:'ReLU',pe:'geometric offset or none',budget:'polynomial deadline H(n)',history:'persistent key/value cache',
  read:'designated final-state coordinate',decoder:'two thresholds with fixed acceptance gap',
  deadline:'positive crosses high by deadline, negative stays below low'},ygSource,
  {a:'fixed positive integer precision coefficient',B:'fixed rational base greater than 1',H:'deadline in generated steps after EOS'});
const ordered = {...onePass,...softmax,...noPE,object:coord,data:'finite floating point',bits:fixedBits,accType:'finite floating point',accBits:fixedBits,
  sum:'left to right',roundAt:'each floating-point operation',depth:fixed,dependence:fixed,decoder:'memoryless acceptance'};
family('ncb-soft','transformer',{...ordered,mask:past},noteRef('ncb')+' §4 and Theorem 32');
family('ncb-free','transformer',{...ordered,mask:past,local:'arbitrary total finite-interface maps',
  layers:'Definition 33 cascade wiring'},noteRef('ncb')+' Definition 33');
const nonuniformDecoder = {depth:fixed,dependence:'length-indexed',width:'polynomial in n',object:coord,
  data:'truncated binary arithmetic',mask:causal,positions:'shared',decoder:'Boolean decision token'};
family('t-xs','transformer',{...nonuniformDecoder,...vectorItem,bits:'O(1) or O(log n)',budget:'T(n)',
  pe:'position features',rule:'softmax or saturated attention'},noteRef('xs')+' Definitions 2.2, 3.7 and Appendix A');
family('xs-token','transformer',{...nonuniformDecoder,...tokenItem,alphabet:'fixed finite vocabulary',heads:'polynomial in n',read:'suffix of input and appended tokens',rule:'softmax or saturated attention',bits:'O(1) or O(log n)',budget:'T(n)'},noteRef('xs')+' Definition 3.7 and Lemma 3.13');
family('xs-loop','transformer',{...nonuniformDecoder,...onePass,mask:full,loops:'T(n)',layers:'shared repeated block',
  bits:'O(1) or O(log n)'},noteRef('xs')+' Definitions 2.3, 3.7 and A.4',{T:'budget of repeated block applications'});
family('t-lk','transformer',{...onePass,...softmax,object:coord,data:'fixed point',bits:'O(1) or O(log n)',
  depth:fixed,heads:fixed,width:'c log n',mask:causal+' or '+full,score:'dot product',pe:'length-indexed position vectors',inject:'additive or concatenated',
  dependence:'length-indexed',padding:'nᶜ',fractional:'p(n)',exact:'2p(n) total bits',round:'nearest representable',overflow:'saturating clamp',sum:'left to right',roundAt:'each arithmetic operation',accType:'fixed point',accRule:'2p(n) total bits',accFractional:'p(n)',decoder:'Boolean decision'},
  noteRef('pause')+' §§3–4 (nonuniform family)');
family('t-ram','transformer',{...meanMax,mask:causal,score:'dot product',depth:fixed,width:fixed,heads:fixed,dependence:fixed,object:coord,
  bits:'O(log(n + t))',local:'fully uniform',channel:'mixed token and vector',
  budget:'O(t κ(w))',history:'addressable earlier writes',steps:'shared',payload:'discrete tag and fixed-dimensional soft token (RAM word w = log(n + t) + O(1))'},
  noteRef('ram')+' §5, Theorem 3',{t:'simulated RAM steps, at least n',w:'bits per RAM word',κ:'serial cost per instruction at word length w'});

const scan = {...onePass,positions:'shared',scan:'1',post:'0',read:'last exposed state',width:fixed,dependence:fixed};
const saturated = {...scan,depth:'1',local:'pointwise saturation under positive weight scaling',exposed:'hᵢ',
  data:'pointwise saturation limit',object:coord};
family('r05-s','recurrent',{...saturated,update:'hᵢ = tanh(W·xᵢ + U·hᵢ₋₁ + b)',nonlinear:'saturated tanh',
  width:'k',internal:'none'},noteRef('p05')+' SRN',{}, {reachable:{value:'≤ 2ᵏ hidden states',source:evidence.claims['srn-memory'].citation}});
family('r05-gru','recurrent',{...saturated,width:'k',update:'GRU reset and gated interpolation',
  nonlinear:'saturated sigmoid and tanh',internal:'none'},noteRef('p05')+' GRU',{},
  {reachable:{value:'O(1) hidden states',source:evidence.claims['gru-memory'].citation}});
const lstm = {exposed:'hᵢ',internal:'cᵢ',update:'cᵢ = fᵢ ⊙ cᵢ₋₁ + uᵢ ⊙ zᵢ',width:'k'};
family('r05-l','recurrent',{...saturated,...lstm,nonlinear:'saturated gates, identity or tanh cell output'},
  noteRef('p05')+' LSTM',{}, {reachable:{value:'O(nᵏ) cell states',source:evidence.claims['r05-states'].citation}});
family('r-wgy','recurrent',{...scan,...lstm,nonlinear:'sigmoid gates and tanh',data:'finite precision',range:'distinguishable integer counts (counting argument)'},
  noteRef('wgy')+' §§2–4');
const threshold1='one affine threshold';
const threshold2='two threshold layers, arbitrary fixed hidden width';
family('r14','recurrent',{...saturated,...lstm,weightType:'ℚ',window:'fixed finite window',exposed:'hᵢ = oᵢ ⊙ cᵢ',nonlinear:'saturated window gates',
  decoder:unrestricted},noteRef('p14')+' ifo-QRNN and suffix-attack theorem');
family('r14-l','recurrent',{...saturated,...lstm,weightType:'ℚ',nonlinear:'saturated gates and tanh cell output',decoder:threshold1},
  noteRef('p14')+' single-layer LSTM construction');
const linearSSM = {...onePass, positions:'shared', width:fixed,depth:fixed,object:coord,bits:logBits,data:'log-precision float',
  update:'hᵢ = Aᵢ·hᵢ₋₁ + Bᵢ·xᵢ',nonlinear:'none',local:'L-uniform TC⁰ parameter maps',
  sum:'convolutional evaluation',read:'output positions',decoder:'linear state and input map'};
family('s04','recurrent',{...linearSSM,matrix:'diagonal',matrixInput:'input-dependent allowed'},noteRef('p04')+' diagonal convolution theorem');
family('s04-s4','recurrent',{...linearSSM,matrixInput:'fixed',local:'fixed transition, input and output maps'},noteRef('p04')+' S4 corollary');
family('s04-s6','recurrent',{...linearSSM,matrixInput:'input-dependent',matrix:'exp(δᵢ A), fixed real diagonal A'},noteRef('p04')+' S6 corollary and its proof',{δ:'input-dependent discretization step'});
family('s04-rnn','recurrent',{...scan,depth:'1',data:'log-precision float',object:coord,bits:logBits,
  update:'hᵢ = sign(A·hᵢ₋₁ + B·xᵢ)',nonlinear:'sign',matrixInput:'fixed',read:'each state after input',
  input:'linearly independent token vectors',decoder:'finite DFA-state readout'},noteRef('p04')+' RNN-SSM construction');
family('s04-ids4','recurrent',{...scan,depth:'1',data:'log-precision float',object:coord,bits:logBits,
  update:'hᵢ = A(xᵢ)·hᵢ₋₁ + B·xᵢ',matrix:'full',matrixInput:'input-dependent',markers:'BOS prepended',
  read:'each state after input',decoder:'one-hot state readout'},noteRef('p04')+' IDS4 construction');
const dpSource = noteRef('p44')+' Appendix B.1';
const dpFields = {...scan,object:coord,bits:fixedBits,data:'finite set of values in the construction',
  round:unspecified,weightBits:unspecified,accBits:unspecified,internal:'matrix state',
  update:'Hᵢ = A(xᵢ) Hᵢ₋₁ + B(xᵢ)',nonlinear:'none inside affine update',
  matrixInput:'input-dependent',matrix:'product of generalized Householder factors',factors:'positive integer',
  local:'continuous parameter maps and decoder, arbitrary on the finite inputs of the construction'};
const dpSymbols = {H:'recurrent state',A:'token-dependent transition',B:'token-dependent additive update'};
family('dp44','recurrent',dpFields,dpSource,dpSymbols);
family('gdp44','recurrent',{...dpFields,depth:'finite, chosen per language and factor count',
  matrix:'scalar retention gate in [0,1] times the Householder product',decoder:'binary membership decision'},
  dpSource+' and Theorem 2',dpSymbols);
family('r06','recurrent',{...scan,depth:fixed,internal:'matrix Sᵢ',exposed:'Sᵢᵀqᵢ',matrixInput:'input-dependent',
  update:'Sᵢ = α(I − β·k·kᵀ)Sᵢ₋₁ + β·k·vᵀ',matrix:'α(I − β·k·kᵀ), 0 ≤ α, β ≤ 1',object:coord},
  noteRef('p06')+' GDN⁺ definition',{v:'value vector at the current position',α:'retention gate',β:'write strength',k:'normalized key vector',I:'identity matrix'});
family('dcd','recurrent',{...scan,depth:fixed,object:coord,data:'complex, finite precision',
  input:'one token per group element',matrix:'diagonal',matrixInput:'input-dependent',
  update:'hᵢ = λ(xᵢ) ⊙ hᵢ₋₁ + b(xᵢ)',nonlinear:'none inside affine update',
  overflow:'absorbing infinity above magnitude threshold',local:'universal maps for transition, offset and decoder',
  read:'each state after input',decoder:'group label from current state and input'},noteRef('dcd')+' §§2.1–2.2, 4 and Appendix C.1',{λ:'diagonal transition multipliers',b:'input-dependent offset'});
family('svh-invariant','recurrent',{...scan,depth:fixed,object:coord,data:'fixed fractional precision',bits:'unbounded',
  fractional:'p (fixed)',range:'unbounded',matrix:'complex diagonal, rational angles in turns',matrixInput:'fixed',
  update:'hᵢ = A ⊙ hᵢ₋₁ + B(xᵢ)',nonlinear:'none',markers:'BOS prepended, EOS appended',
  local:'linear, GLU or SwiGLU mixing with the source normalization',read:'last exposed state',decoder:'binary membership decision'},
  noteRef('svh')+' §2 and Appendix B, time-invariant parity theorem',{p:'number of fractional bits, fixed independently of n'});
family('svh','recurrent',{...scan,depth:fixed,object:coord,data:'fixed fractional precision',bits:'unbounded',
  fractional:'p (fixed)',range:'unbounded',matrix:'nonnegative diagonal',matrixInput:'input-dependent allowed',
  update:'hᵢ = A(xᵢ) ⊙ hᵢ₋₁ + B(xᵢ)',nonlinear:'none',markers:'BOS prepended, EOS appended',
  decoder:'recognition or valid-next-symbol prediction',read:'last state or each prefix'},noteRef('svh')+' §2, §3.2 and Appendix E',
  {p:'number of fractional bits, fixed independently of n'});

family('gin','graph',{input:'node-labeled graphs',aggregate:'permutation-invariant multiset function',
  combine:'node and neighborhood function',graphRead:'permutation-invariant'},noteRef('gin')+' Lemma 2 and Theorem 3');
family('g-pool','graph',{input:'graphs with constant node labels in witness',aggregate:'mean or coordinatewise maximum',
  combine:'own state and pooled transformed neighbors',graphRead:'permutation-invariant'},noteRef('gin')+' pooling counterexamples');
const shallow = {input:'[0,1]ᵐ',depth:'1 hidden layer',width:'arbitrary finite width',weightType:'ℝ',
  decoder:'linear combination',data:'ℝ',target:'continuous real-valued functions on [0,1]ᵐ',metric:'uniform norm'};
family('cybenko','approximation',{...shallow,activation:'fixed continuous sigmoidal'},noteRef('cybenko')+' Theorem 2');
family('a-ridge','approximation',{...shallow,activation:'fixed admissible activation (Theorem 1)',local:'affine units with biases'},
  noteRef('llps')+' Theorem 1');
family('tfn','geometry',{input:'3D point cloud with tensor features',action:'SO(3) rotations and translations',
  features:'direct sums of SO(3) representations',filters:'relative displacements, radial functions and spherical harmonics',
  local:'Clebsch–Gordan tensor product'},noteRef('tfn')+' tensor field layers');
family('egnn','geometry',{input:'3D coordinates, scalar node and invariant edge features',
  action:'x ↦ Qx + t, Q ∈ O(3)',features:'invariant scalar features and equivariant coordinates',
  filters:'squared distances and weighted relative displacements'},noteRef('egnn')+' Eqs. 3–6',
  {x:'point coordinate',Q:'orthogonal 3 × 3 matrix',t:'translation vector in three dimensions'});
family('cac','algebra',{input:'tuple of local input patches',depth:'1 hidden layer',pooling:'product',
  topology:'global pooling',features:'local representation functions',decoder:'linear combination'},noteRef('cac')+' shallow construction');
family('deep','algebra',{input:'tuple of local input patches',pooling:'product',topology:'binary mode tree',
  features:'local representation functions',decoder:'linear combination'},noteRef('cac')+' Eq. 4');

family('pbm-major','transformer',{...meanMax,...noPE,depth:'1 encoder layer and 1 decoder layer',
  width:'2',mask:'all encoder positions in cross-attention',score:'equal scores',read:'first decoder output',
  decoder:'positive first coordinate',data:'ℚ',object:coord,budget:'1 output vector',channel:'hidden vector'},
  noteRef('p49')+' strict-majority proposition and appendix construction');
family('pbm-machine','transformer',{...vectorItem,...meanMax,depth:'1 encoder layer and 3 decoder layers',
  width:fixed,weightType:'ℚ',data:'ℚ',object:coord,mask:'full encoder and cross-attention, decoder prefix including seed',
  score:'negative absolute dot product',pe:'i, 1/i, 1/i²',inject:'additive',activation:'piecewise linear saturated sigmoid',
  decoder:'membership in polynomial-time decidable final set',read:'any generated vector',params:fixed},
  noteRef('p55')+' Definition 1, Theorem 6, §4.2 and Corollary 12');
family('ccp-classifier','transformer',{...onePass,...sizeFixed,...softmax,mask:full,markers:'CLS prepended',
  evaluated:'n + 1',pe:'sinusoids with rational frequencies in turns per position',inject:'additive',
  norm:'none or post-layer normalization as in appendix',score:'scaled dot product',read:'CLS position',
  decoder:'sigmoid ≥ 1/2',object:coord,activation:'ReLU'},noteRef('p50')+' transformer classifier definition and layer-normalization appendix');
family('bklp-encoder','transformer',{...onePass,...sizeFixed,input:'nonempty token sequence',pe:'position and length function',
  inject:'additive',data:'ℝ',object:coord,activation:'coordinatewise ReLU layers',score:'dot product after affine projections',
  read:'first position',decoder:'strict sign of linear functional'},noteRef('p51')+' encoder and language definitions');
family('hahn-encoder','transformer',{...onePass,...sizeFixed,pe:'token-independent position vectors',
  inject:'combine token and position embeddings',read:'last position'},noteRef('p52')+' self-attention definition');
family('ms-classifier','transformer',{...onePass,...sizeFixed,...softmax,mask:full,read:'last position',decoder:'binary classifier',
  object:coord,data:'binary float with signed mantissa and exponent',bits:logBits,params:fixed,
  pe:'O(log n)-time position function',inject:'additive',norm:'layer norm',normAt:'pre',score:'scaled dot product',exact:'O(log n)-time precision schedule',round:'p-truncated arithmetic'},
  noteRef('p53')+' classifier definition and fixed-parameter theorem');
family('strobl-heads','transformer',{...onePass,...sizeFixed,...meanMax,mask:full,score:'linear-space computable on two operand words',
  object:coord,data:'binary float with signed mantissa and exponent',bits:logBits,exact:'p = c₁ log n + c₀',
  round:'truncation to representable float',roundAt:'after taking the mean over maximizers',
  local:'uniformly simulable local components',pe:'log-precision encoding with logspace-uniform circuit construction',
  decoder:'binary decision'},noteRef('p54')+' head definition and final simulation theorem');

// Primary models used in the prose of Strobl et al., outside Table 1.
family('bpg-sim','transformer',{...vectorItem,...meanMax,data:'ℚ',object:coord,bits:'unbounded',
  heads:'1',weightType:'ℚ',params:fixed,budget:'unbounded',activation:'clipped linear on [0,1]',
  decoder:'simulated machine acceptance'},noteRef('p56')+' simulation theorems');
family('wei-sm','transformer',{...vectorItem,...meanMax,mask:'decoder prefix and full encoder input, each with null key',
  score:'dot product',activation:'three ReLU layers per decoder block',pe:'binary timestep',budget:'T',
  depth:'Θ(log T)',width:'Ω(s·a + log T)',decoder:'binary machine output'},noteRef('p57')+' bounded-time approximation theorem',
  {s:'number of machine states',a:'tape alphabet size',T:'machine time bound and decoding horizon'});
family('feng-dec','transformer',{...softmax,mask:causal,activation:'GeLU',norm:'none in stated equations',
  score:'dot product',read:'last position',dependence:'parameters may depend on problem-size cap',pe:'position features supplied by construction'},
  noteRef('p58')+' decoder definition and arithmetic and DP theorems');
family('liu-dfa','transformer',{...onePass,...softmax,mask:causal,positions:'shared',layers:'layer-specific',
  dependence:'parameters may depend on horizon and start state',read:'all positions',decoder:'state decoder at each position',
  input:'one symbol per transition',activation:'ReLU'},noteRef('p59')+' simulation definition and shortcut theorems',
  {T:'input length chosen before the simulator',Q:'finite state set of the semiautomaton'});
family('lin-local','autoregressive',{input:'token sequence',params:'polynomial-size advice',local:'polynomial-time local normalization',
  decoder:'positive whole-string probability',markers:'end-of-string symbol'},noteRef('p60')+' ELNCP definition and support theorem');
family('hewitt-gen','recurrent',{data:'finite set of rationals',object:coord,bits:fixedBits,scan:'1',post:'0',
  decoder:'distribution over brackets and termination',positions:'shared',read:'after each prefix'},
  noteRef('p61')+' finite-precision generators and truncated support',
  {k:'number of bracket types',m:'maximum stack depth',p:'bits per stored state coordinate'});

function variant(id, base, fields={}, source='', options={}) {
  if(variants[id])throw Error('Duplicate specification '+id);
  variants[id]={id,base,fields,source:source || families[base].source,...options};
}
const wordRule = leanRef('width','FloatAccumulator',15);
const affineRule = leanRef('WidthRule.bits','UnaryScoreReader',17);
const workingWidth = leanRef('magnitudeWidth','FloatAccumulator',66)+' · '+leanRef('signedCircuit','FloatSumCircuit',33);
const leanWord = {object:tokenState,data:'two signed-magnitude fields',bits:logBits,
  accType:'signed integer',accRule:'s + 2(2ˢ − 1) + ⌊log₂ n⌋ + 2 (signed-adder branch)',sum:'exact integer sum of aligned contributions',roundAt:'once after accumulation'};
variant('nonuniform','t01',{...leanWord,depth:'≤ D',heads:'≤ H', exact:'w(n) ≤ c⌊log₂ n⌋ for all sufficiently large n',
  local:'length-indexed local maps allowed',dependence:'length-indexed',input:'k-bit tokens',read:'all final state bits'},
  leanRef('corollary_one_one','NonuniformTC0',109)+' · '+wordRule+' · '+workingWidth,
  {name:'Log-precision transformer · nonuniform simulation (Theorem 1 [01])',
   note:'Lean fixes the input token width and length-independent upper bounds on depth and heads. Here n counts input tokens and w(n) counts bits per token state. The constant c and the cutoff are independent of n. The embedding, local operations and layers may be specified separately at each length n. Each length’s circuit can encode the corresponding local truth tables.',
   symbols:{s:'magnitude bits per signed field at this input length',c:'fixed natural-number bound coefficient',k:'input bits per token, fixed',D:'length-independent depth bound',H:'length-independent head bound'}});
variant('weighted-fixed','t01',{...variants.nonuniform.fields,bits:fixedBits,exact:'w(n) ≤ W for all n'},
  variants.nonuniform.source,{name:'Normalized weighted sum · O(1) bits per whole state',kind:'Derived setting',
    note:'Restrict the nonuniform simulation to a bounded stored word. The aligned integer accumulator can grow with the number of summands.',
    symbols:{...variants.nonuniform.symbols,W:'fixed upper bound in bits for one complete token state'}});
variant('effective','t01',{...leanWord,exact:'s(n) = a⌊log₂ n⌋ + b, w(n) = 2(s(n) + 1)',
  local:'fixed space-bounded local transducers',dependence:fixed,input:'k-bit tokens',read:'all final state bits'},
  leanRef('corollary_two_one','FullTransformerFamily',138)+' · '+affineRule+' · '+wordRule+' · '+workingWidth,
  {name:'Log-precision transformer · uniform simulation (Theorem 2 [01])',
   note:'Lean fixes the token width, the list of head counts across layers, the signed-magnitude width rule and the machines for the embedding and local operations. Here n counts input tokens, a and b are fixed natural numbers, s(n) counts magnitude bits per signed field, and w(n) counts bits per token state. At every length these machines must compute the specified maps within their logarithmic work-space budget. One generator then writes the circuit for length n given n in unary.',
   symbols:{k:'input bits per token, fixed',a:'fixed nonnegative coefficient',b:'fixed nonnegative offset',s:'magnitude bits per signed field'}});
variant('q1','r14',{decoder:threshold1},evidence.claims['r14-one'].citation);
variant('q2','r14',{decoder:threshold2},evidence.claims['r14-two'].citation);
variant('gdn','r06',{data:'D(p,25)',bits:fixedBits,overflow:'distinguished overflow value',exact:'numerator in [−2ᵖ, 2ᵖ], denominator 25'},
  evidence.claims['r06-gdn'].citation,{symbols:{p:'sufficiently large fixed numerator exponent'}});
variant('padding','t02',{depth:fixed,padding:'O(nᵏ)',loops:'0',evaluated:'1 + n + P'},evidence.claims['r02-fixed'].citation);
variant('looped','t02',{depth:'O(logᵈ n)',padding:'O(nᵏ)',loops:'O(logᵈ n)',layers:'shared middle block',evaluated:'1 + n + P'},
  evidence.claims['r02-loop'].citation,{symbols:{d:'fixed positive integer loop exponent'}});
variant('unmasked','t02-full',{depth:'ℓ ≥ 1',read:'all encoder positions'},evidence.claims['r02-mask'].citation,
  {note:'The matching causal simulator uses ℓn blanks. This budget belongs to the simulator.'});
variant('padded-full','t02-full',{depth:fixed,padding:'O(nᵏ)'},evidence.claims['r02-fixed'].citation);
const strictInput = {...noPE,markers:'BOS prepended',evaluated:'1 + n + T'};
const strictToken = {...strictInput,budget:logBits};
variant('tokenlog','t03-tm',strictToken,evidence.claims['r03-space'].citation);
variant('tokenlin','t03',{budget:'O(n)'},evidence.claims['r03-space'].citation);
variant('tokenpoly','t03-tm',{...strictInput,budget:'polynomial in n'},evidence.claims['r03-tm'].citation);
const researchVector = {...strictInput,...vectorItem,budget:logBits,bits:logBits,payload:'≤ d·p bits',decoder:'vocabulary readout at decision step',
  local:'next-vector arithmetic pending',deadline:unspecified};
variant('vectorlog','t03-tm',researchVector,'[Research record](#g-vector)',{kind:'Research setting',
  note:'The research question replaces token emission with the rounded final vector as the next raw embedding. The stopping rule and arithmetic of this interface are pending.',
  symbols:{p:'stored bits per coordinate, O(log n)',d:'hidden width, fixed independently of n'}});
variant('budget','t07',{budget:'O(r(n)) or O(r(n)¹⁺ᵋ)'},evidence.claims['r07-h'].citation,
  {symbols:{r:'time-constructible, nondecreasing, unbounded budget ≥ n with log r(n+1)/log r(n) → 1',ε:'fixed positive exponent increment'}});
variant('geo','t-yg',{fractional:'a(n + i + 2)² (base precision)',pe:'−(i − 1) log B',inject:'same additive offset in each coordinate'},ygSource);
variant('nope','t-yg',{fractional:'a(n + i + 2)⁹ (base precision)',...noPE},ygSource);
variant('embed','t01-eval',{data:'Appendix A float',exact:'exact fractional position features'},evidence.claims['r01-emb'].lean);
variant('routing','t01-eval',{data:'ℚ',local:'finite first-layer binary threshold features',decoder:'second saturated readout'},
  evidence.claims['r01-route'].lean);
variant('gin','gin',{aggregate:'injective multiset function',combine:'injective',graphRead:'injective',depth:'sufficient propagation rounds'},evidence.claims['gin-wl'].citation);
variant('mean','g-pool',{aggregate:'mean'},evidence.claims['gin-mean'].citation);
variant('max','g-pool',{aggregate:'coordinatewise maximum'},evidence.claims['gin-max'].citation);
variant('relu','a-ridge',{activation:'ReLU'},evidence.claims['llps-relu'].citation);
variant('poly','a-ridge',{activation:'fixed polynomial'},evidence.claims['llps-poly'].citation);
for (const [id,base] of [['xs','t-xs'],['xs-loop','xs-loop'],['pause','t-lk']]) {
  for (const [regime,bits] of [['fixed',fixedBits],['log',logBits]]) {
    const key=id+'-'+regime;
    const extra=id==='xs'?{budget:logBits,payload:'≤ d·p bits'}:id==='pause'?{mask:causal,fractional:regime==='fixed'?'p(n) = c':'p(n) = c log n'}:{loops:logBits};
    variant(key,base,{bits,...extra},evidence.claims[key].citation);
  }
}
Object.assign(variantAliases,{'track-srn':'srn','track-gru':'gru','track-tf':'nonuniform','track-ahat':'monoid','track-guhat':'unique','track-nonnegative':'ssm-positive'});
// These grid variants use their complete family definition without overrides.
for(const id of [
  'srn','lstm','ib','dyadic','ssm','unique','strict','finite','monoid','softmonoid','reach','coco',
  'general','ssm-positive','gru','lstm-d1','inclusive','sine','ordered','wired','mixed-ram',
  'cybenko','tfn','egnn','cac','deep','track-s4','track-s6','track-rnn','track-ids4'
]) variant(id,modelRows[id].base);

// The pause theorems permit both masks. The capability grid chooses the causal one.
for(const regime of ['fixed','log']){
  const id='pause-'+regime, {bits,fractional}=variants[id].fields;
  variant(id+'-both','t-lk',{bits,fractional},evidence.claims[id].citation,
    {name:specName(variants[id])+' · both masks'});
}
variant('conversion-decoder','t02',{depth:'ℓ ≥ 1',padding:'ℓ·n',read:'final n positions'},evidence.claims['r02-mask'].citation,
  {name:'Causal NoPE decoder · mask conversion',symbols:{ℓ:'source encoder depth'}});
variant('xs-discrete','xs-token',{bits:logBits,budget:logBits},evidence.claims['xs-token-log'].citation);
variant('xs-token-fixed','xs-token',{bits:fixedBits,budget:logBits},noteRef('xs')+' Definition A.2 and Appendix B.7',
  {kind:'Derived setting',name:'Discrete CoT · O(1) bits',note:'At O(log n) discrete steps, transcript enumeration gives the AC⁰ upper bound. Polynomially many saturated heads gather the input and Lemma B.10 realizes AC⁰ gates.'});
// Budget instances of the same deterministic, nonuniform families (XS Definition 3.7).
for (const id of ['xs-discrete','xs-token-fixed','xs-fixed','xs-log','xs-loop-fixed','xs-loop-log']) {
  const v = variants[id], loop = v.base === 'xs-loop', token = v.base === 'xs-token';
  const bound = token ? 'Lemma 3.13' : 'Theorem 3.12';
  variant(id+'-log2',v.base,{...v.fields,[loop ? 'loops' : 'budget']:'O((log n)²)'},
    noteRef('xs')+' Definition 3.7 and '+bound+' at k = 2', {
      name:(loop ? 'Looped block' : token ? 'Discrete-token CoT' : 'Latent CoT')+' · '+(v.fields.bits || logBits)+' bits · O((log n)²) '+(loop ? 'repeats' : 'steps'),
      note:id === 'xs-token-fixed' ? 'Logarithmic blocks of transcript checks give a nonuniform AC¹ upper bound. Checking all transcripts at once gives a quasipolynomial-size constant-depth circuit, excluding PARITY by Håstad’s bound.' : token ? 'Lemma 3.13 gives a TC¹ upper bound at logarithmic precision.' :
        'Theorem 3.12 at k = 2 gives AC² at fixed precision and TC² at logarithmic precision, for polynomial width.'
    });
}
// Some theorem statements quantify over a broader family than any displayed row.
variant('decoder-bounds','t03',{budget:'T(n)'},noteRef('p03')+' time and space theorems',{name:'Decoder with a general step budget'});
variant('regular-simulator','t03-tm',{budget:'n + 1'},evidence.claims['tok-reg'].citation,{name:'Regular-language construction'});
variant('tm-simulator','t03-tm',{budget:'t(n) + output-writing steps'},evidence.claims['r03-tm'].citation,
  {name:'Multitape machine construction',symbols:{t:'machine running-time bound'}});
variant('arbitrary-qrnn-decoder','r14',{decoder:unrestricted},evidence.claims['qr-prefix'].citation,{name:'Saturated QRNN with arbitrary final decoder'});
variant('message-passing','gin',{},evidence.claims['gin-beyond'].citation,{name:'Neighborhood aggregation'});
variant('track-deltaproduct','dp44',{depth:'1',heads:'1',factors:'4',exposed:'five permutation coordinates',
  input:'one token per group element',read:'each state after input',matrix:'five-point permutation matrix',
  decoder:'fixed lookup from permuted coordinates to group label'},evidence.claims['dp44-prefix'].citation,
  {note:'Initialize the state to (1,2,3,4,5) and set the additive update to zero. Each token selects up to four swaps, using identity factors for unused slots. The source specifies finite values, with no prescribed binary rounding format.'});
variant('gated-deltaproduct','gdp44',{},evidence.claims['dp44-reg'].citation,
  {note:'The initial state can depend on the task and has rank at most the factor count. Each layer can read the outputs of all earlier layers. The proof uses gate values zero and one for resets and permutations.'});
variant('track-invariant','svh-invariant',{},evidence.claims['svh-phase-parity'].citation);
variant('track-dcd1','dcd',{depth:'1'},evidence.claims['dcd-one'].citation);
variant('track-dcd2','dcd',{depth:'2',local:'universal maps, second layer receives current token and first-layer state'},evidence.claims['dcd-stack'].citation);
variant('dcd-stack','dcd',{depth:'k ≥ 1'},evidence.claims['dcd-stack'].citation,
  {name:'Complex diagonal SSM · k layers',symbols:{k:'fixed number of stacked recurrent layers'}});
variant('svh-recognition','svh',{read:'last position',decoder:'binary membership decision'},evidence.claims['svh-parity'].citation,{name:'Nonnegative diagonal SSM · recognition'});
variant('svh-prediction','svh',{read:'each prefix',decoder:'valid-next-symbol set'},evidence.claims['svh-predict'].citation,{name:'Nonnegative diagonal SSM · prediction'});

const researchBase = {evaluated:'n',markers:'none',padding:'0',loops:'0',data:'Binary float with signed mantissa and exponent',
  score:'indicator of j ≤ i or j < i',rule:'normalize binary scores by their sum',tie:inapplicable,norm:'none',
  bits:logBits,positions:'shared',sum:'exact integer sum of aligned contributions',roundAt:'once after accumulation',
  pe:'binary absolute index',inject:'joint input embedding',local:'shared pointwise functions',
  exact:'b = 2(⌊log₂ n⌋ + 1) + 2; b + 2 bits per signed head field',
  read:'each position or final position',depth:'≤ 2',heads:'≤ 59 per layer'};
function researchVariant(id, claim, name, fields) {
  variant(id,'t01',{...researchBase,...fields},evidence.claims[claim].lean,
    {name,kind:'Project theorem',symbols:{b:'binary reciprocal precision parameter at this length',H:'head budget independent of input length'}});
}
researchVariant('track-indexed','new-a4','Full attention · indexed rounded prefix heads',{
  input:'one token per group element',depth:'1 or 2',decoder:'pointwise task label'});
researchVariant('indexed-counter','new-counter','Exact prefix counter',{depth:'1',heads:'1',score:'indicator of j ≤ i',input:'binary tokens',decoder:'rounded count in integer units'});
researchVariant('indexed-xor','new-xor','Binary prefix XOR',{depth:'1',heads:'1',score:'indicator of j ≤ i',input:'one bit per token',decoder:'rounded count modulo two',local:'four fixed space-bounded lookup programs',read:'bit 0 at each position or at the final position'});
researchVariant('indexed-z60','new-z60','Cyclic prefix tracker',{depth:'1',heads:'59',score:'indicator of j ≤ i',input:'one token per residue',decoder:'sum of threshold counts modulo sixty'});
researchVariant('indexed-a4','new-a4','Ordered tetrahedral-group tracker',{depth:'2',heads:'6 then 2',input:'one token per group element',decoder:'two translation bits, rotation and residue'});
researchVariant('track-indexed-one','new-a4-one','One indexed layer · Boolean scores and values',{
  input:'one token per group element',depth:'1',heads:'≤ H',score:'arbitrary Boolean function of both indexed tokens',
  pool:'normalized sum of scalar Boolean payloads',local:'arbitrary pointwise decoder',
  exact:'paper 01 signed fields; arbitrary field width allowed by the lower bound',dependence:'length-indexed allowed',
  read:'last position or each position',decoder:'group label from residual and head outputs'});
researchVariant('track-orderless','new-nope','Full attention · token-only embedding',{...noPE,score:'shared function of query and key states',
  rule:'state-dependent scores and contributions; two full reductions',exact:'any signed head format',depth:'any finite depth',heads:'any finite head count',local:'shared arbitrary pointwise functions',
  input:'one token per group element',dependence:'length-indexed allowed',read:'last state or pointwise prefix readout'});
for (const r of Object.values(modelRows)) {
  if (r.variantId && r.id !== r.variantId) variantAliases[r.id]=r.variantId;
}
variant('dyadic-clock','t13-f',{depth:'2',heads:'1',width:'4',markers:'none',evaluated:'n',
  exact:'sign bit and two equally padded interleaved binary fields',deadline:'fixed answer on the empty word'},
  evidence.claims['r13-f-cubic'].lean);
variant('rational-clock','t13-q',{depth:'2',heads:'1',width:'3',markers:'none',evaluated:'n',
  exact:'sign bit and two equally padded interleaved binary fields',deadline:'fixed answer on the empty word'},
  '[cubic_rational_ahat](../../lean/Papers/13-2106.16213v3-SaturatedTransformers/lean/QuadraticLocalModel.lean#L236)');
variant('fl-majority','t13',{depth:'1',heads:'1',score:'constant',...noPE,input:'one-hot binary symbol',
  decoder:'strict comparison of the two scaled counts'},evidence.claims['sat-majority'].citation);
variant('fl-balance','bag',{depth:'1 counting layer plus sequence readout',heads:'1 counting head',width:'2k',
  read:'all prefix states and final state',decoder:'every prefix balance nonnegative and final balances zero'},
  evidence.claims['bag-shuffle'].citation,{symbols:{k:'fixed number of bracket types'}});
variant('fl-counter','bag',{width:'2k + alphabet size',read:'last position',local:'prefix mean plus input residual',
  decoder:'final zero flags and current-symbol state'},evidence.claims['bag-counters'].citation,{symbols:{k:'fixed number of counters'}});
variant('fl-cc','cc-parity-model',{depth:'2',heads:'2',width:'9',pe:'(i/N, cos(πi))',norm:'none'},
  evidence.claims['cc-parity'].citation,{symbols:{i:'zero-based position, CLS at zero',π:'circle constant'}});
variant('fl-yao','yao',{...onePass,depth:'D + 1',...uniqueMax,tie:unspecified,mask:past+' or '+future+' or self (per head)',
  pe:'i/N',read:'last position',decoder:'binary membership decision'},evidence.claims['yao-bounded'].citation);
const depthGenerator={depth:'2',mask:causal,rule:'prefix averaging and depth matching',pool:'mean and selected value',
  norm:'layer normalization',local:'residual feedforward maps',read:'each successive prefix',
  decoder:'next-token probabilities with one positive threshold for all words'};
variant('fl-gen-bounded','yao',{...depthGenerator,pe:'i/N'},evidence.claims['yao-gen'].citation);
variant('fl-gen-free','yao',{...depthGenerator,pe:'i/N³, i/N, N'},evidence.claims['yao-gen-free'].citation);
variant('yao-hard-gen','yao',{...uniqueMax,tie:unspecified,depth:'D',pe:'(i/N, i, N)',mask:past+' or '+future+' or self (per head)',
  markers:'start token and final generation token',read:'generation token',decoder:'thresholded next-token probabilities'},
  evidence.claims['yao-hard-gen'].citation,{symbols:{N:'upper bound on the generated sequence length',i:'position index'}});
variant('fl-mon','yca-mon-model',{},evidence.claims['yca-mon'].citation);
variant('pbm-majority','pbm-major');
variant('pbm-time','pbm-machine',{budget:'T(n) = O(nᵏ)',bits:'O(log T(n))',deadline:'accepting witness by step T(n)'},
  noteRef('p55')+' Corollary 12',{symbols:{k:'fixed polynomial exponent',T:'time bound of the simulated machine'}});
variant('pbm-semi','pbm-machine',{budget:'unbounded',bits:'unbounded',deadline:'finite witness on members'},noteRef('p55')+' Definition 1 and Theorem 6');
variant('ccp-lower','ccp-classifier',{data:'ℝ',bits:'unbounded'},evidence.claims['ccp-lower'].citation);
variant('ccp-upper','ccp-classifier',{data:'signed fixed point',bits:fixedBits,fractional:'fixed',range:'fixed finite range',
  roundAt:'compute positional averages exactly, then round'},evidence.claims['ccp-upper'].citation);
variant('bklp-fo','bklp-encoder',{...uniqueMax,mask:full,tie:'leftmost maximizer'},evidence.claims['bklp-fo'].citation);
variant('bklp-count','bklp-encoder',{...meanMax,mask:full+' or '+causal+' by layer'},evidence.claims['bklp-count'].citation);
variant('hahn-hard','hahn-encoder',{...uniqueMax,tie:'leftmost maximizer',mask:full,markers:'EOS appended',
  decoder:'binary membership decision',data:'arbitrary internal representations'},evidence.claims['hahn-hard-parity'].citation);
variant('hahn-soft','hahn-encoder',{...softmax,data:'ℝ',mask:'all positions of supplied prefix',
  pe:'uniformly bounded position embeddings',local:'Lipschitz position-wise maps',decoder:'Lipschitz next-symbol probabilities'},
  evidence.claims['hahn-loss-parity'].citation);
variant('ms-fom-upper','ms-classifier');
variant('strobl-uniform','strobl-heads');

variant('bpg-position','bpg-sim',{depth:'1 encoder and 1 decoder layer',pe:'i',score:'negative absolute dot product',
  mask:'full encoder and cross-attention, decoder prefix',markers:'start and end markers'},evidence.claims['bpg-position'].citation);
variant('bpg-direction','bpg-sim',{depth:'1 encoder and 2 decoder layers',...noPE,score:'dot product',
  mask:'inclusive prefix in encoder, decoder and cross-attention',markers:'start and end markers'},evidence.claims['bpg-direction'].citation);
variant('wei-machine','wei-sm');
const directFeng={...onePass,depth:fixed,width:'polynomial in problem size',object:coord,bits:'O(log N)',data:'floating point'};
variant('feng-direct','feng-dec',directFeng,evidence.claims['feng-arith-direct'].citation,
  {symbols:{N:'maximum input size in the problem family'}});
const traceFeng={channel:'discrete token',payload:'one transcript symbol',budget:'polynomial in problem size',history:'all earlier transcript positions',
  width:fixed};
variant('feng-arith-cot','feng-dec',{...traceFeng,depth:'5',heads:'5 per layer',params:fixed,object:coord,data:'floating point',bits:'O(log N)',pe:'absolute index'},evidence.claims['feng-arith-cot'].citation,{symbols:{N:'maximum input length'}});
variant('feng-eq-cot','feng-dec',{...traceFeng,depth:'4',heads:'5 per layer',alphabet:'field elements, variable identifiers and equation syntax',object:coord,data:'floating point',bits:'O(log N)',pe:'absolute index',input:'variable token features (j, m² sin(2πj/m), m² cos(2πj/m)); zero for other tokens'},evidence.claims['feng-eq-cot'].citation,{symbols:{j:'variable index',m:'upper bound on variable count',π:'circle constant',N:'maximum input length'}});
variant('feng-dp','feng-dec',{...traceFeng,depth:fixed,heads:fixed,alphabet:'discrete problem domains',
  channel:'projected vector',payload:'one discrete state index and value per vector',decoder:'nearest element of the discrete output domain',
  input:'problem tokens, then returned vectors without re-embedding'},evidence.claims['feng-dp'].citation);
variant('liu-all','liu-dfa',{depth:'⌈log₂ T⌉',heads:'2',width:'2∣Q∣ + 2',bits:'O(log T) per scalar (Appendix A)',data:'truncated real arithmetic'},evidence.claims['liu-all'].citation);
variant('liu-sol','liu-dfa',{depth:'independent of T',local:'ReLU MLP width O(T) for fixed semiautomaton'},evidence.claims['liu-sol'].citation);
variant('liu-periodic','liu-dfa',{depth:'independent of T',activation:'ReLU with auxiliary periodic neurons',params:'parameter count independent of T'},
  evidence.claims['liu-sol'].citation);
variant('liu-hard','liu-dfa',{depth:'independent of T',width:'polynomial in T',bits:'O(log T)',object:coord},evidence.claims['liu-hard'].citation);
variant('lin-support','lin-local');
variant('hewitt-simple','hewitt-gen',{update:'simple sigmoid recurrent cell',nonlinear:'finite-input saturating sigmoid',
  width:'6m⌈log₂ k⌉ − 2m for k > 1',internal:'none',decoder:'affine softmax'},evidence.claims['hewitt-simple'].citation);
variant('hewitt-lstm','hewitt-gen',{...lstm,nonlinear:'finite-input saturating sigmoid and tanh',
  width:'3m⌈log₂ k⌉ − m for k > 1',local:'zero hidden-to-candidate matrix',decoder:'affine softmax'},evidence.claims['hewitt-lstm'].citation);
variant('hewitt-memory','hewitt-gen',{update:'arbitrary deterministic state update',width:'d',exact:'p bits per coordinate',
  decoder:'arbitrary next-symbol distribution'},evidence.claims['hewitt-memory'].citation);
variant('cc-class-loss','cc-parity-model',{norm:'layer normalization with ε = 0',decoder:'sigmoid binary membership classifier',
  pe:'normalized index and alternating sign'},evidence.claims['cc-class-loss'].citation,{symbols:{ε:'layer-normalization stabilizer'}});

variant('ms-uniform-zero','ms-classifier',{bits:fixedBits,round:'nearest representable',object:'one normalized attention weight',
  roundAt:'each normalized weight separately',exact:'fixed p'},evidence.claims['ms-uniform-zero'].citation);
const claimVariants = {
  'cc-parity':['fl-cc'],
  'haf-normal-bits':['unique'],
  'feng-arith-direct':['feng-direct'],'feng-eq-direct':['feng-direct'],'feng-cfl-direct':['feng-direct'],
  'ccp-uniform-sim':['ccp-upper'],'liu-sol':['liu-sol','liu-periodic'],
  'hahn-hard-parity':['hahn-hard'],'hahn-hard-dyck':['hahn-hard'],'hahn-loss-parity':['hahn-soft'],'hahn-loss-dyck':['hahn-soft'],
  'yca-mon':['fl-mon'],'r13':['dyadic'],'r13-f-cubic':['dyadic-clock'],'r13-f-quadratic':['dyadic-clock'],'r13-cubic':['rational-clock'],'r13-quadratic':['rational-clock'],'sat-majority':['fl-majority'],'bag-shuffle':['fl-balance'],'bag-counters':['fl-counter'],
  'yao-bounded':['fl-yao'],'yao-gen':['fl-gen-bounded'],'yao-gen-free':['fl-gen-free'],
  'new-a4-one':['track-indexed-one'],'new-a5-one':['track-indexed-one'],'new-s5-one':['track-indexed-one'],'new-counter':['indexed-counter'],'new-xor':['indexed-xor'],'new-z60':['indexed-z60'],'new-a4':['indexed-a4'],'new-nope':['track-orderless'],
  'r01-nu':['nonuniform'],'r01-u':['effective'],'r01-emb':['embed'],'r01-route':['routing'],'r01-cvp':['general'],
  'pause-fixed':['pause-fixed-both'],'pause-log':['pause-log-both'],
  'r02-mask':['unmasked'],'r02-fixed':['padding','padded-full'],'r02-loop':['looped'],
  'r03-space':['decoder-bounds'],'r03-time':['decoder-bounds'],'r03-tm':['tm-simulator'],'tok-reg':['regular-simulator'],
  'r14-one':['q1'],'r14-two':['q2'],'qr-prefix':['arbitrary-qrnn-decoder'],
  'yg-geo':['geo'],'yg-nope':['nope'],'gin-beyond':['message-passing'],'gin-wl':['gin'],
  'gin-mean':['mean'],'gin-max':['max'],'llps-relu':['relu'],'llps-poly':['poly'],
  'xs-gates':['xs-token-fixed','xs-discrete'],'xs-token-log':['xs-discrete'],
  'dcd-one':['track-dcd1'],'dcd-stack':['dcd-stack'],
  'svh-parity':['svh-recognition'],'svh-predict':['svh-prediction']
};
for (const [id,claim] of Object.entries(evidence.claims)) {
  if (claimVariants[id]) continue;
  if (variants[id] && variants[id].base===claim.model) claimVariants[id]=[id];
  else {
    const candidates=Object.values(modelRows).filter(r=>r.base===claim.model)
      .map(r=>variantAliases[r.id] || r.id);
    const ids=[...new Set(candidates)];
    if(ids.length!==1) throw Error('Specify the model for theorem '+id);
    claimVariants[id]=ids;
  }
}

// Coordinate pairs identify variants in presets, including the uninvestigated settings.
const sliceModels = {
  latentPrecision:{'vector/fixed':'xs-fixed','vector/log':'xs-log','loop/fixed':'xs-loop-fixed','loop/log':'xs-loop-log'},
  decoder:{'qrnn/d1':'q1','qrnn/d2':'q2','lstm/d1':'lstm-d1','lstm/d2':'lstm-d2'},
  mask:{'avg/causal':'monoid','soft/causal':'softmonoid'},
  feedback:{'token/log':'tokenlog','vector/log':'vectorlog','token/poly':'tokenpoly'},
  precision:{}
};
variant('lstm-d2','r14-l',{decoder:threshold2},evidence.claims['lstm-count'].citation,{kind:'Derived setting',name:'Saturated LSTM · D₂',note:'The derived cell adds a threshold layer that copies the decision.'});
for(const [axis,mask] of [['strict',past],['full',full]]) {
  for(const [kind,base] of [['avg','t06'],['soft','r06-soft']]) {
    const id='mask-'+kind+'-'+axis;
    variant(id,base,{mask},noteRef('p06')+' causal reference setting',{name:'Monoid '+kind+' · '+axis+' mask',kind:'Research setting'});
    sliceModels.mask[kind+'/'+axis]=id;
  }
}
for(const [axis,budget] of [['linear','O(n)'],['poly','polynomial in n']]){
  const id='strict-vector-'+axis;
  variant(id,'t03-tm',{...researchVector,budget},'[Research record](#g-vector)',{name:'Rounded vector · '+axis+' steps',
    kind:'Research setting',symbols:variants.vectorlog.symbols,note:variants.vectorlog.note});
  sliceModels.feedback['vector/'+axis]=id;
}
variant('strict-token-linear','t03-tm',{...strictInput,budget:'O(n)'},noteRef('p03'),{name:'Strict saturated token decoder · linear steps'});
sliceModels.feedback['token/linear']='strict-token-linear';
for(const [regime,exact] of [['constant','p fixed independently of n'],['log','p = c log n'],['poly','p = nᶜ']]){
  for(const feature of ['none','inverse']){
    const id='padded-'+regime+'-'+feature;
    const fields={...variants.padding.fields,exact, ...(feature==='inverse'?{pe:'1/i',inject:'reserved coordinate'}:noPE)};
    variant(id,'t02',fields,noteRef('p02')+' datatype appendix and mask-conversion lemma',
      {name:'Padded causal AHAT · '+regime+' precision · '+(feature==='none'?'NoPE':'1/i'),
       kind:regime==='constant'?'Research setting':feature==='inverse'?'Derived setting':'Variant'});
    sliceModels.precision[regime+'/'+feature]=id;
  }
}
function forSlice(slice,r,c) {
  const preset = Object.keys(sliceModels).find(key=>slices[key].axes===slice.axes);
  return specVariant(sliceModels[preset]?.[r+'/'+c]);
}
function specVariant(id) {return variants[variantAliases[id] || id];}
function specName(v) {return v.name || modelRows[v.id].name;}

const commonSymbols={
  n:'original input length in tokens', N:'number of positions in the current evaluated sequence, including present markers, blanks and earlier generated items',
  T:'number of intermediate decoding steps', i:'current position (one-based)',j:'key position (one-based)',Σ:'finite token vocabulary',
  p:'encoding precision parameter in bits',d:'number of stored coordinates per hidden vector',k:'hidden width, fixed coordinate count',
  P:'number of appended blank positions',ℓ:'encoder depth',c:'fixed positive constant',w:'total bits in one encoded state word',
  m:'input dimension of the unit cube', h:'exposed recurrent state', x:'current input vector',
  A:'state transition map',B:'input map',W:'input weights',U:'recurrent weights',b:'bias',
  f:'forget gate',u:'input gate',z:'cell candidate',S:'matrix state',q:'query vector',o:'output gate',I:'identity matrix'
};
function symbolsFor(fields, substitutions) {
  const available={...commonSymbols,...substitutions};
  const asciiSuper={'ᵏ':'k','ᶜ':'c','ᵈ':'d','ᵐ':'m','ᵖ':'p','ᵋ':'ε','ˢ':'s','ᵀ':''};
  const values=Object.values(fields).join(' ').replace(/[ᵏᶜᵈᵐᵖᵋˢᵀ]/gu,c=>' '+asciiSuper[c]+' ')
    .replaceAll('ᵢ',' i ').replaceAll('₋₁','').replaceAll('₁','');
  const names=new Set(values.match(/\p{L}+(?:[’']\p{L}+)*/gu) || []);
  return Object.fromEntries(Object.entries(available).filter(([k])=>names.has(k)));
}
function specification(base, v) {
  const f=families[base], applicable=['all',...types[f.type]];
  const values={}, metadata={};
  for(const [field,definition] of Object.entries(evidence.fieldDictionary)){
    if(!definition.applies.some(type=>applicable.includes(type)))continue;
    const changed=v && Object.hasOwn(v.fields,field);
    const derived=f.derived[field];
    const value=changed?v.fields[field]:derived?.value ?? f.fields[field] ?? unindexed;
    values[field]=value;
    metadata[field]={role:changed?(v.kind || 'Variant'):derived?'Derived':'Family',
      source:changed?v.source:derived?.source || f.source};
  }
  let architecture;
  if (f.type==='transformer') {
    const registry=evidence.transformerArchitectures;
    architecture=registry.variants[v?.id] || registry.families[base] || registry.pending;
    values.architecture=architecture.value;
    if(architecture.citation) metadata.architecture={role:'Source',source:architecture.citation};
  }
  const localSymbols={...f.symbols,...v?.symbols};
  if(values.padding==='O(nᵏ)')localSymbols.k='padding exponent, fixed per family member';
  if(values.internal==='cᵢ') localSymbols.c='internal cell state';
  const vars=symbolsFor(values,localSymbols);
  return {values,metadata,vars,architecture};
}
