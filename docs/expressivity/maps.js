// A predicate always has the same direction within a column.
// Rows are quantified model classes (parameters may vary across recognizers).
const predicates = {
  ones: ['Sequence output','Emits exact prefix counts'],
  count: ['Recognition','Recognizes {aⁿbⁿ}', 'Can a recognizer of this type recognize {aⁿbⁿ} on all lengths?'],
  prefix: ['Recognition','Has a prefix aᵏbᵏ (k > 0)','Can some recognizer decide whether a binary word begins with aᵏbᵏ for some k > 0?'],
  starupper: ['Upper bound','Languages ⊆ star-free'],
  predictive: ['Prediction','Regular predictive languages = star-free'],
  upper0: ['Upper bound','Languages ⊆ nonuniform TC⁰'],
  allreg: ['Lower bound','REG ⊆ languages'],
  ram: ['Simulation','Simulates t RAM steps in O(t κ(w)) decoding steps'],
  ac1: ['Language class','Languages = nonuniform AC¹'], tc1: ['Language class','Languages = nonuniform TC¹'],
  equalac: ['Decision functions','Decisions = nonuniform AC⁰'], equaltc: ['Decision functions','Decisions = nonuniform TC⁰'],
  rank: ['Tensor rank','Generic CP rank ≥ min(M,r₀)^(N/2)','Does the Eq. 4 hierarchy of order N with M features and bottom rank r₀ satisfy this CP-rank bound for Lebesgue-almost every parameter choice?'],
  regular: ['Language class','Languages = REG','Are the recognizable languages exactly the regular languages?'],
  counters: ['Upper bound','Languages ⊆ real-time counter languages'],
  states: ['Memory','Cell configurations ∈ O(nᵏ)','For fixed width k, are there O(nᵏ) reachable cell configurations after n inputs?'],
  operations: ['Memory','Implements counter operations'],
  parity: ['Recognition','Recognizes (aa)*','Over the unary alphabet, can the model recognize even input length?'],
  bitparity: ['Recognition','Recognizes even Hamming weight'],
  ac: ['Circuit bound','Languages ⊆ nonuniform AC⁰'],
  tc: ['Circuit bound','Evaluation ∈ nonuniform TC⁰'],
  uniform: ['Circuit bound','Evaluation ∈ L-uniform TC⁰'],
  fo: ['Language class','Languages = FO-uniform TC⁰'],
  loop: ['Language class','Languages = FO-uniform TCᵈ'],
  convert: ['Simulation','Same-depth causal simulation','Can a causal NoPE decoder reproduce the encoder’s n outputs using ℓn blanks at depth ℓ?'],
  star: ['Language class','Languages = star-free'], past: ['Language class','Languages = Boolean LTL with past-exists'],
  soluble: ['Recognition','Solves every soluble word problem','For every finite soluble monoid, does some recognizer solve its word problem?'],
  converse: ['Upper bound','Recognized monoids soluble if TC⁰ ≠ NC¹','Assuming TC⁰ ≠ NC¹, must a finite monoid be soluble if its word problem is recognized?'],
  space: ['Space bound','Languages ⊆ L'], linear: ['Space bound','Languages ⊆ DSPACE(n)'],
  time: ['Time bound','Languages ⊆ P'], hard: ['Lower bound','P ⊆ languages'],
  hierarchy: ['Separation','CoT(r) ⊊ CoT(r¹⁺ᵋ)','Under the main theorem’s regularity hypotheses on r ≥ n, does raising the step budget strictly increase power?'],
  graph: ['Promise task','Selects reachable candidate','Can this model solve the stated two-candidate, bounded-context reachability task?'],
  embed: ['Representation','Exact fractional PE on all encodings'],
  cvp: ['Evaluation','Solves depth-one prefix CVP'],
  cvpd: ['Evaluation','Solves depth-d CVP in 2d layers'],
  wl: ['Distinguishability','Matches 1-WL distinction'], beyond: ['Upper bound','Distinctions ⊆ 1-WL'],
  dense: ['Uniform norm','Dense in C([0,1]ᵐ)'],
  rotate: ['Group action','SO(3)-equivariant layers'], translate: ['Group action','Translation-equivariant layers'],
  cp: ['Factorization','Uses CP decomposition'], ht: ['Factorization','Uses hierarchical Tucker decomposition']
};
const domains = {sequence:'Sequence models', formal:'Formal languages', graphs:'Graph distinguishability', approx:'Approximation', geometry:'Equivariance', algebra:'Algebraic efficiency'};
const maps = {
  recurrent: ['sequence','Recurrent networks','cell','count prefix regular allreg counters states operations parity predictive'],
  circuits: ['sequence','Transformer & SSM circuits','circuit','tc uniform fo loop convert equalac equaltc'],
  attention: ['sequence','Attention & languages','attention','ac star starupper past soluble converse parity bitparity ones'],
  decoding: ['sequence','Sequential feedback','steps','space linear time hard allreg hierarchy graph ram'],
  latent: ['sequence','Nonuniform iterative models','steps','ac1 tc1 upper0 equalac equaltc'],
  evaluation: ['sequence','Circuit evaluators','circuit','embed cvp cvpd'],
  graphs: ['graphs','Graph networks','graph','wl beyond'],
  approx: ['approx','Shallow networks','function','dense'],
  geometry: ['geometry','Geometric graph layers','geometry','rotate translate'],
  algebra: ['algebra','Arithmetic circuits','circuit','cp ht rank']
};
const yes = (id, note='') => ({kind:'lit',ids:[id],note});
const no = (id) => ({kind:'no-lit',ids:[id]});
const lean = (id, issue=false) => ({kind:'lean',ids:[id],issue});
const refuted = id => ({kind:'no-lean',ids:[id],issue:true});
const chain = (ids, steps, negative=false) => ({kind:negative?'no-chain':'chain',ids,steps});
const na = note => ({kind:'na',note});
const searched = (gap,note) => ({kind:'searched',gap,note});
const modelRows = {};
function row(map,id,name,base,setting,cells) {
  modelRows[id]={map,id,name,base,setting,cells};
}
row('recurrent','q1','Saturated QRNN · D₁','r14','One recurrent layer; one linear threshold on the last exposed state.',{count:no('r14-one')});
row('recurrent','q2','Saturated QRNN · D₂','r14','Same recurrent encoder; a two-layer threshold decoder of arbitrary fixed width.',{count:yes('r14-two')});
row('recurrent','srn','Saturated Elman RNN','r05-s','Fixed-width, one-layer real-time SRN; asymptotic acceptance.',{
  regular:yes('r05-reg'), count:chain(['r05-reg'],['05-Regular identifies the class as REG (literature).','A DFA with k states repeats a state on two of the prefixes ε,a,…,aᵏ. Appending as many b’s as the shorter prefix length distinguishes them. Thus {aⁿbⁿ} is nonregular.'],true),
  parity:chain(['r05-reg'],['A two-state DFA toggles on each a and accepts the even state.','05-Regular realizes every regular language (literature).'])});
row('recurrent','lstm','Saturated LSTM','r05-l','Fixed k cell coordinates; asymptotic acceptance.',{states:yes('r05-states'),counters:yes('r05-counter')});
row('recurrent','ib','Input-bound LSTM','r-wgy','Input-driven counts must remain distinguishable.',{operations:yes('wgy-count')});
row('recurrent','gated-deltaproduct','Gated DeltaProduct','gdp44','For each positive factor count and regular language, choose a finite stack shared across input lengths.',{allreg:yes('dp44-reg')});
row('recurrent','gdn','Gated DeltaNet⁺','r06','Fixed D(p,25) rounded arithmetic for sufficiently large p.',{parity:yes('r06-gdn')});
row('circuits','t01','Log-precision transformer','t01','Merrill–Sabharwal §4. The local values use O(log n) bits and the local functions are computable in O(log n) work space.',{
  tc:{...lean('r01-nu'),theorem:'Theorem 1 [01]',scope:'Length-indexed local maps',
    note:'Theorem 2 [01] also implies this nonuniform bound for its fixed-machine setting by forgetting the circuit generator.'},
  uniform:{...lean('r01-u'),theorem:'Theorem 2 [01]',scope:'Fixed machines and width rule'}
});
row('circuits','dyadic','Saturated float transformer','t13','Size-preserving functions over the paper’s dyadic floats.',{tc:lean('r13')});
row('circuits','padding','Fixed-depth padded AHAT','t02','Causal NoPE, BOS, fixed depth, union over polynomial padding exponents.',{fo:yes('r02-fixed')});
row('circuits','looped','Looped padded AHAT','t02','Fixed d ≥ 1, shared block repeated O(logᵈ n) times; polynomial padding.',{loop:yes('r02-loop')});
row('circuits','unmasked','Unmasked 1/i encoder','t02-full','All positions visible; ℓ ≥ 1. Compare to causal decoder with ℓn blanks.',{convert:yes('r02-mask')});
row('circuits','padded-full','Padded unmasked 1/i encoder','t02-full','Union over fixed depths and polynomial padding exponents. The fixed-depth characterization explicitly includes unmasked encoders with 1/i positions.',{fo:yes('r02-fixed')});
row('circuits','ssm','Diagonal linear SSM','s04','Convolutional form, effective diagonal transition and local parameter maps.',{uniform:yes('r04-ssm'),convert:na('The predicate is defined for an attention encoder.')});
row('attention','indexed-counter','Indexed rounded head','t01','One binary prefix head and a local count decoder.',{ones:{...lean('new-counter'),research:true}});
row('attention','unique','Generalized unique hard attention','t-gu','Full mask, leftmost maximizer, arbitrary activation set.',{ac:yes('haf-ac')});
row('attention','strict','Strict hard attention','t-star','One-sided strict masks, deterministic ties and no PE.',{star:yes('yca-star')});
row('attention','finite','Fixed-precision soft attention','t-fp','Strict past access, EOS readout, LC numerical idealization.',{past:yes('lc-past')});
row('attention','monoid','Monoid AHAT','t06','Causal averaging-hard attention, log precision.',{soluble:yes('r06-sol'),converse:{...yes('r06-conv'),condition:'if TC⁰ ≠ NC¹'}});
row('attention','softmonoid','Monoid softmax transformer','r06-soft','Replace averaging hard attention by softmax in paper 06’s log-precision comparison (SMATℓ).',{soluble:{kind:'open',gap:'g-monoid',note:'Reported unresolved in paper 06 v1 (2026), discussion of log-precision SMAT. This is a dated status.'}});
modelRows.softmonoid.cells.converse=yes('soft-sol-upper');
row('decoding','tokenlog','Token decoder · log steps','t03-tm','Strict saturated causal, BOS, no PE, O(log n) intermediate tokens.',{space:yes('r03-space'),linear:yes('r03-space'),time:yes('r03-time')});
row('decoding','vectorlog','Vector decoder · log steps','t03-tm','Research variant: feed back the rounded final vector, fixed width and O(log n)-bit coordinates, full appended history and O(log n) steps.',{space:searched('g-vector','The next-vector primitive and acceptance convention must be matched before transferring a token theorem.')});
row('decoding','tokenlin','Token decoder · linear steps','t03','At most O(n) discrete intermediate symbols.',{linear:yes('r03-space'),time:yes('r03-time')});
row('decoding','tokenpoly','Token decoder · polynomial steps','t03-tm','Polynomial step budget, union over fixed exponents; BOS, strict saturated attention and projected pre-norm.',{time:yes('r03-time'),hard:yes('r03-tm')});
row('decoding','budget','Hierarchy decoder','t07','Time-constructible nondecreasing unbounded r(n) ≥ n, log r(n+1)/log r(n) → 1; ε > 0.',{hierarchy:yes('r07-h')});
row('decoding','reach','Continuous graph decoder','t-graph','Two-layer bounded-context construction, C greater than graph diameter.',{graph:yes('zhu-graph')});
for (const [id,style] of [['geo','Geometric PE'],['nope','NoPE']]) {
  row('decoding',id,'Vector decoder · '+style,'t-yg',style+'; polynomial feedback deadline, fixed acceptance gap, model-specific polynomial precision.',{time:yes('yg-'+id),hard:yes('yg-'+id)});
}
row('decoding','coco','Coconut hybrid decoder','t-coco','Mixed latent and vocabulary positions. The experimental protocol supplies no asymptotic deadline.',{hierarchy:na('This protocol does not define the hierarchy of token-budget classes in paper 07.')});
row('evaluation','embed','§7 · exact float embedding','t01-eval','Exact fractional features on every valid depth-one prefix encoding, Appendix A floats.',{embed:refuted('r01-emb')});
row('evaluation','routing','§7 · rational routing','t01-eval','Fixed finite first layer with exact rational projections and binary thresholds; specified saturated readout.',{cvp:refuted('r01-route')});
row('evaluation','general','§4 · general evaluator','t01-general','General binary similarity and bounded local activation in the signed-magnitude realization.',{cvpd:lean('r01-cvp',true),cvp:chain(['r01-cvp'],['The Lean theorem supplies one prefix evaluator for every depth bound d.','Instantiate d = 1. Its general-similarity heads are essential to this use.'])});

row('recurrent','ssm-positive','Nonnegative diagonal SSM','svh','Fixed fractional precision with unbounded integer range.',{
  parity:no('svh-parity'),predictive:yes('svh-predict'),
  regular:chain(['svh-parity'],['Even Hamming weight is regular and is excluded by Theorem 3.2. Hence equality to REG fails.'],true)
});
const tokenGather = 'In the nonuniform saturated-attention decoder, use n scalar heads and n one-hot positional coordinates. At the last position, head r uniquely selects token r by its position bit. The feedforward layers then simulate the Boolean circuit a layer at a time in fresh coordinates (Lemma B.10).';
const fixedTokenEquality = chain(['xs-gates'],[tokenGather,'At constant precision AND, OR and NOT suffice. For the reverse inclusion, enumerate polynomially many O(log n)-token continuations of the fixed alphabet. Check every next-token prediction on its hard-wired prefix in parallel using the AC⁰ one-block simulation. AND each transcript’s checks, then OR the accepting transcripts. [Fixed-precision block](https://arxiv.org/html/2509.25239v3#A2.SS7) · [Transcript argument](https://arxiv.org/html/2402.12875v2#S3.Thmtheorem1)']);
const logTokenEquality = chain(['xs-token-log','xs-gates'],[tokenGather,'Logarithmic precision also supports MAJORITY. Lemma 3.13 gives the reverse inclusion at O(log n) discrete steps.']);
row('latent','xs-token-fixed','Discrete CoT · O(1) bits','xs-token','Polynomial width, fixed finite vocabulary and O(log n) generated tokens.',{equalac:fixedTokenEquality});
row('latent','xs-discrete','Discrete CoT · log precision','xs-token','O(log n) intermediate tokens and polynomial width.',{upper0:yes('xs-token-log'),equaltc:logTokenEquality});
for(const [id,name,key] of [['xs-loop-fixed','Constant','ac1'],['xs-loop-log','Logarithmic','tc1']]){
  row('latent',id,name+' precision · looped block','xs-loop','Iterate the block on the whole sequence at '+name.toLowerCase()+' precision.',{[key]:yes(id)});
}
// Single-layer recurrent language and memory bounds.
row('recurrent','gru','Saturated GRU','r05-gru','Fixed hidden width per recognizer under asymptotic acceptance.',{
  regular:yes('gru-reg'), states:yes('gru-memory'),
  count:chain(['gru-reg'],['Every recognized language is regular. For i < j, the suffix bⁱ distinguishes prefixes aⁱ and aʲ, requiring infinitely many DFA states.'],true),
  parity:chain(['gru-reg'],['Use a two-state DFA that toggles for each a.']),
  counters:chain(['gru-reg'],['A real-time counter machine may simulate a DFA in finite control with no counter updates.'])
});
modelRows.srn.cells.states=yes('srn-memory');
modelRows.srn.cells.counters=chain(['r05-reg'],['A counter machine can run the DFA entirely in its finite control.']);
for (const [id,claim] of [['srn','r05-reg'],['gru','gru-reg'],['lstm','lstm-reg']]) {
  modelRows[id].cells.allreg=chain([claim],['The cited class characterization includes all regular languages.']);
}
modelRows.lstm.cells.regular=no('lstm-reg');
modelRows.lstm.cells.parity=chain(['lstm-reg'],['All regular languages are included. Unary even length has a two-state DFA.']);
for(const id of ['q1','q2']){
  modelRows[id].cells.prefix=no('qr-prefix');
  modelRows[id].cells.parity=chain(['r14-one'],['On a sufficiently long unary input the same window, gates and output mask recur. A reset coordinate is then constant. Every other coordinate is affine in the remaining length. Each first-layer affine threshold along this ray is eventually constant, so any fixed second threshold layer is eventually constant too. Even length keeps alternating.'],true);
  modelRows[id].cells.states=chain(['r14-one'],['In the ifo-QRNN counter representation used in the impossibility proof, a coordinate increments or decrements by one, holds, or resets to a bounded constant at a step. Each coordinate has O(n) possible integer values. Fixed k gives O(nᵏ) cell vectors, independently of the final decoder.']);
}
modelRows.q1.cells.regular=chain(['r14-two'],['The QRNN counting witness exposes a coordinate for #a − #b. A single threshold can accept when this coordinate is positive. Its language is nonregular: for i < j, appending bⁱ distinguishes the prefixes aⁱ and aʲ.'],true);
modelRows.q2.cells.regular=chain(['r14-two'],['This class contains {aⁿbⁿ}. Prefixes aⁱ have pairwise distinguishable continuations bⁱ, so the language is nonregular.'],true);
row('recurrent','lstm-d1','Saturated LSTM · D₁','r14-l','One affine threshold at the last position.',{count:yes('lstm-count'),prefix:yes('lstm-prefix')});

row('attention','inclusive','Inclusive hard attention','yca-inclusive','Each layer may look left or right and include its own position.',{
  star:chain(['yca-stutter'],['Every recognized language is stutter-invariant. The singleton language {a} is star-free and distinguishes a from aa.'],true),
  parity:chain(['yca-stutter'],['Repeating the only letter cannot change membership in a stutter-invariant language.'],true)
});
row('attention','sine','Hard attention · rational frequencies','yca-sine','Strict masks, rational-frequency sinusoidal positions.',{
  ac:yes('yca-period'),parity:yes('yca-period'),
  star:chain(['yca-period'],['Corollary 8 includes unary even length, which the authors give as an example outside star-free.'],true)
});
modelRows.strict.cells.parity=chain(['yca-star','yca-period'],['The NoPE class equals star-free. The example after Corollary 8 states that unary even length is outside star-free.'],true);
modelRows.strict.cells.ac=chain(['yca-star','yca-period'],['The periodic-PE model can realize a constant position embedding (zero frequencies) and absorb that constant in its word embeddings. Corollary 8 bounds this larger class by AC⁰.']);
row('attention','ordered','Left-to-right floating-point soft attention','ncb-soft','NoPE, fixed finite floating-point domain and ordered accumulation.',{starupper:yes('ncb-upper')});
row('attention','wired','Ordered soft attention · free wiring','ncb-free','Add arbitrary finite-interface maps and allowed cascade order of Definition 33.',{star:yes('ncb-equal'),starupper:yes('ncb-upper')});
for(const id of ['strict','inclusive','ordered','wired']){
  const source={strict:'yca-star',inclusive:'yca-stutter',ordered:'ncb-upper',wired:'ncb-equal'}[id];
  modelRows[id].cells.soluble=chain([source,'yca-period'],['Every language here is star-free. The order-two group is soluble. On an input consisting only of its nonidentity element, its identity word problem is unary even length. Restricting a star-free language to this subalphabet preserves star-freeness. Unary even length is outside the class.'],true);
}
modelRows.monoid.cells.parity=chain(['r06-sol'],['In the cyclic group of order two, the word consisting of n copies of the generator has product identity exactly for even n. Use that element for each unary input symbol.']);
modelRows.monoid.cells.ac=chain(['r06-sol','yca-period'],['Encode a binary 1 by the generator of the order-two group and a 0 by its identity. Accepting the identity product computes even Hamming weight. The AC⁰ parity lower bound cited after Corollary 8 also excludes its complement.'],true);
modelRows.unique.cells.bitparity=no('haf-binary');
modelRows.unique.cells.soluble=chain(['haf-binary'],['The identity word problem of the order-two group on its two elements is even Hamming weight. This group is soluble.'],true);
modelRows.unique.cells.parity=chain(['haf-ac'],['In the GUHAT definition the unrestricted input function sees the length including the end marker. At that marker encode the parity of the preceding unary length, preserve the bit in a residual activation, and read it at the output.']);
modelRows.monoid.cells.bitparity=chain(['r06-sol'],['Map 0 to the identity and 1 to the generator of the soluble order-two group. The identity test accepts even Hamming weight.']);
modelRows.strict.cells.starupper=yes('yca-star');
modelRows.inclusive.cells.starupper=yes('yca-stutter');
for(const id of ['ordered','wired']){
  modelRows[id].cells.parity=chain(['ncb-upper','yca-period'],['The ordered soft-attention upper bound is star-free. Unary even length is outside this class.'],true);
}
for(const [id,precision,classKey] of [['pause-fixed','Constant','equalac'],['pause-log','Logarithmic','equaltc']]){
  row('circuits',id,precision+' precision · pause tokens','t-lk',precision+' fixed-point precision; nonuniform logarithmic width and polynomial padding.',{[classKey]:yes(id),tc:chain([id],[classKey==='equalac'?'The Boolean output function has an AC⁰ circuit. A TC⁰ circuit may use the same Boolean gates.':'Equality supplies the nonuniform threshold upper bound for the Boolean output.'])});
}
modelRows.ssm.cells.tc=chain(['r04-ssm'],['The L-uniform threshold family for the convolutional output also supplies a nonuniform circuit family.']);
for(const id of ['tokenlin','tokenpoly'])modelRows[id].cells.allreg=yes('tok-reg');
row('decoding','mixed-ram','Mixed tag and vector · Word RAM','t-ram','One fixed decoder per RAM program. Theorem 3 applies for t ≥ n.',{ram:yes('ram-sim')});
for(const [id,precision,target] of [['xs-fixed','Constant','ac1'],['xs-log','Logarithmic','tc1']]){
  row('latent',id,precision+' precision · hidden vectors','t-xs',precision+' precision, polynomial embedding width, O(log n) steps; one model per input length.',{[target]:yes(id)});
}

row('graphs','gin','Injective neighborhood GNN','gin','Injective aggregation, update and graph readout. Sufficiently many rounds.',{wl:yes('gin-wl'),beyond:yes('gin-beyond')});
for(const [id,name] of [['mean','Mean'],['max','Max']]){
  row('graphs',id,name+' neighborhood pooling','g-pool','Use '+name.toLowerCase()+' aggregation at every layer.',{
    wl:no('gin-'+id),beyond:chain(['gin-beyond'],['Lemma 2 applies to any neighborhood-aggregation network of this form, including this choice of aggregation.'])
  });
}
row('approx','cybenko','Single hidden layer · sigmoidal','cybenko','Continuous sigmoidal activation.',{dense:yes('cybenko-dense')});
row('approx','relu','Single hidden layer · ReLU','a-ridge','Fixed ReLU and affine biases.',{dense:yes('llps-relu')});
row('approx','poly','Single hidden layer · polynomial','a-ridge','One fixed polynomial activation across all widths.',{dense:no('llps-poly')});
row('geometry','tfn','Tensor field network','tfn','Spherical filters and tensor features.',{rotate:yes('tfn-rotate'),translate:yes('tfn-translate')});
row('geometry','egnn','E(3)-equivariant graph layer','egnn','In 3D, specialize the orthogonal matrix to SO(3) or to the identity for translations.',{rotate:yes('egnn-action'),translate:yes('egnn-action')});
row('algebra','cac','Shallow arithmetic circuit','cac','Product pooling with a single hidden layer.',{cp:yes('cac-cp')});
row('algebra','deep','Deep arithmetic circuit','deep','Binary mode tree and hierarchical product pooling as in Eq. 4.',{ht:yes('cac-ht'),rank:yes('cac-rank')});

// Each slice is a Cartesian product. Only the overrides carry evidence.
const slices={
  latentPrecision:{
    title:'Latent interface × precision',map:'latent',predicate:'tc1',axes:['Iteration interface','Precision per coordinate'],
    fixed:'Xu–Sato v3, Definitions 2.2–2.3 and 3.7 · polynomial width · separate deterministic model for each n · O(log n) iterations · Boolean decision',
    rows:[['vector','Append final hidden state'],['loop','Iterate block on sequence']],cols:[['fixed','Constant'],['log','O(log n)']],
    cells:{'vector/log':yes('xs-log'),'loop/log':yes('xs-loop-log')}},
  decoder:{
    title:'Encoder × decoder',map:'recurrent',predicate:'count',axes:['Recurrent encoder','Final decoder'],
    fixed:'Single recurrent layer · fixed width per recognizer · saturated gates · real-time input · final exposed state',
    rows:[['qrnn','Saturated QRNN · fixed window'],['lstm','Saturated LSTM']],cols:[['d1','Linear threshold'],['d2','Two threshold layers']],
    cells:{'qrnn/d1':no('r14-one'),'qrnn/d2':yes('r14-two'),'lstm/d1':yes('lstm-count'),'lstm/d2':chain(['lstm-count'],['Use the first threshold to compute the D₁ decision and the second to copy that Boolean bit.'])}},
  feedback:{
    title:'Feedback × step budget',map:'decoding',predicate:'space',axes:['Feedback channel','Sequential budget'],
    fixed:'Fixed depth and width · strict causal saturated attention · BOS · no PE · projected pre-norm · effective local primitives · log-precision stored coordinates · accessible appended history',
    rows:[['token','Discrete token'],['vector','Rounded hidden vector']],cols:[['log','O(log n)'],['linear','O(n)'],['poly','Polynomial']],
    cells:{'token/log':yes('r03-space'),'vector/log':searched('g-vector','Replace one fixed-alphabet symbol by the rounded d-coordinate final state at every step. The full O(log n)-step transcript may take O(log² n) bits. A P characterization under polynomial precision and polynomial deadlines does not answer this question.')}},
  mask:{
    title:'Attention × mask',map:'attention',predicate:'soluble',axes:['Attention rule','Visible keys'],
    fixed:'Paper 06 monoid word problems · fixed rational architecture per monoid · normalized token lookup · log precision · same residual and readout rules · one pass',
    rows:[['avg','Average all maxima'],['soft','Softmax']],cols:[['causal','j ≤ i'],['strict','j < i'],['full','All positions']],
    cells:{'avg/causal':yes('r06-sol'),'soft/causal':modelRows.softmonoid.cells.soluble}},
  precision:{
    title:'Precision × position',map:'circuits',predicate:'fo',axes:['Activation precision','Position encoding'],
    fixed:'Paper 02 causal AHAT · fixed depth, width and parameters · BOS · projected pre-norm · polynomial padding · p-precise n-ary sum · ties rounded upward · supplied PE in a reserved coordinate',
    rows:[['constant','Fixed p'],['log','p = c log n'],['poly','p = nᶜ']],cols:[['none','No PE'],['inverse','Supplied 1/i']],
    cells:{'log/none':yes('r02-fixed'),'poly/none':yes('r02-fixed')}}
};
slices.latentConstant={...slices.latentPrecision,predicate:'ac1',listed:false,
  cells:{'vector/fixed':yes('xs-fixed'),'loop/fixed':yes('xs-loop-fixed')}};
// In the padded T02 model the BOS indicator allows a causal uniform head to supply 1/i.
for(const regime of ['log','poly']){
  slices.precision.cells[regime+'/inverse']=chain(['r02-mask','r02-fixed'],[
    'The image includes every NoPE recognizer by reserving a position-feature coordinate that its projections ignore.',
    'Conversely, the mask-conversion proof obtains 1/i by averaging the BOS indicator over j ≤ i. In a preparatory causal layer write this p-precise scalar into the reserved input coordinate, using the same rounding as the supplied feature. The number of extra layers is constant.',
    'The fixed-depth polynomial-padding characterization for NoPE therefore gives both inclusions.'
  ]);
}
// The same experimental controls also support asking about other complexity bounds.
for (const [predicate,cells] of Object.entries({
  linear:{'token/log':yes('r03-space'),'token/linear':yes('r03-space')},
  time:{'token/log':yes('r03-time'),'token/linear':yes('r03-time'),'token/poly':yes('r03-time')},
  allreg:{'token/linear':yes('tok-reg'),'token/poly':yes('tok-reg')},
  hard:{'token/poly':yes('r03-tm')}
})) {
  slices['feedback-'+predicate]={...slices.feedback,predicate,cells,listed:false};
}
// The supplied 1/i occupies a reserved coordinate rounded to the slice datatype.
const statusInfo={
  lean:['✓','Lean','Locally proved'], 'no-lean':['✗','Lean','Local counterexample'],
  lit:['✓','Lit','Literature proof'], 'no-lit':['✗','Lit','Literature impossibility'],
  chain:['✓','Derived','Claim follows from cited results'], 'no-chain':['✗','Derived','Cited results rule out the claim'],
  open:['?','Open','Cited open problem'],searched:['◇','Searched','Search recorded'],
  unknown:['·','','Uninvestigated'],na:['—','','Inapplicable']
};

// Stable evidence keys are shared by the grid, the static catalog and site search.
const evidenceLabels = {
  atlas: 'Atlas result · Lean checked',
  literature: 'Literature result · Lean checked',
  awaiting: 'Literature result · Awaiting Lean',
  derived: 'Derived',
  open: 'Reported open',
  searched: 'Searched · No matching result',
  unknown: 'No search recorded',
  conditional: 'Conditional',
  pending: 'Declaration verification pending',
  na: 'Not applicable'
};
const auditContributions = new Set(['r01-emb','r01-route','r13-quadratic','r13-f-quadratic','r13-cubic','r13-f-cubic']);
function cellEvidence(cell) {
  if (cell.record) return globalThis.atlasCatalog.results[cell.record].evidence;
  if (['lean','no-lean','lit','no-lit'].includes(cell.kind)) {
    const records=registeredLinks(cell.ids).map(id=>globalThis.atlasCatalog.results[id].evidence);
    if(records.length && records.every(key=>key===records[0])) return records[0];
  }
  switch (cell.kind) {
    case 'lean': case 'no-lean':
      return cell.research || cell.ids?.some(id=>id.startsWith('new-') || auditContributions.has(id)) ? 'atlas' : 'literature';
    case 'lit': case 'no-lit': return 'awaiting';
    case 'chain': case 'no-chain': return 'derived';
    default: return cell.kind;
  }
}
function claimEvidence(id) {
  const claim = evidence.claims[id];
  return cellEvidence({kind:claim.lean==='Unformalized'?'lit':'lean', ids:[id]});
}
function premiseText(condition) {
  return condition ? 'Conditional on ' + condition.replace(/^if\s+/i,'') : '';
}
function evidenceText(key,condition) {
  return [evidenceLabels[key],premiseText(condition)].filter(Boolean).join(' · ');
}
function boundsEvidence(result) {
  if (result.record) return globalThis.atlasCatalog.results[result.record].evidence;
  if(result.claimId) return cellEvidence({kind:'lit',ids:[result.claimId]});
  if (result.tag.includes('derived')) return 'derived';
  if (result.tag.startsWith('Lean')) return result.tag.includes('new') ? 'atlas' : 'literature';
  if (result.tag.startsWith('Lit')) return 'awaiting';
  if (result.tag==='Searched') return 'searched';
  if (result.tag==='Gap') return 'unknown';
  return null;
}
function boundLabel(result) {
  const key=boundsEvidence(result);
  const premise = key==='derived' && result.tag.startsWith('Lean') ? ' · Lean-checked premise' : '';
  return (evidenceLabels[key] || result.tag) + premise + (result.kind==='depends' && !result.condition ? ' · Conditional' : '');
}
const gapEvidence = {
  'g-ssm-products':'searched','g-vector':'unknown','g-mask':'awaiting','g-monoid':'open'
};
function registeredLinks(ids) {
  const records=globalThis.atlasCatalog?.byLegacy || {};
  return [...new Set((ids || []).flatMap(id=>records[id] || []))];
}

// Formal-language decisions, next-token generation and whole-class inclusions
// have different output contracts, even when the bracket alphabet is shared.
Object.assign(maps,{
  formal:['formal','Word recognition','language','oddParity majority count dyckOne shuffleDyck boundedDyck'],
  generation:['formal','Next-token generation','language','genBounded genDyck'],
  languageClasses:['formal','Language-class bounds','language','star foMod foMon regular allreg sscm ac']
});
Object.assign(predicates,{
  oddParity:['Recognition','Recognizes odd binary PARITY'],
  majority:['Recognition','Recognizes strict MAJORITY'],
  dyckOne:['Recognition','Recognizes Dyck-1'],
  shuffleDyck:['Recognition','Recognizes Shuffle-Dyck(k)'],
  boundedDyck:['Recognition','Recognizes Dyck(k,D)'],
  genBounded:['Generation','Generates Dyck(k,D)'],
  genDyck:['Generation','Generates unbounded Dyck(k)'],
  sscm:['Lower bound','Stateless counter languages ⊆ languages'],
  foMod:['Language class','Languages = FO[MOD]'],
  foMon:['Language class','Languages = FO[Mon]']
});
function languageRow(map,id,name,base,setting,cells,variantId=id){
  row(map,id,name,base,setting,cells);
  modelRows[id].variantId=variantId;
}
languageRow('formal','fl-unique','Unique hard · full attention','t-gu',modelRows.unique.setting,{
  oddParity:chain(['haf-binary'],['Complement the arbitrary final Boolean readout. An odd-parity recognizer would recognize even parity as well.'],true),
  majority:chain(['haf-majority'],['Swap the zero and one embeddings and complement the answer. A strict-majority test would then accept exactly when ones are at least as numerous as zeros, contradicting the cited exclusion.'],true),
  dyckOne:no('haf-dyck'),
  shuffleDyck:chain(['haf-dyck'],['The family includes k = 1, where Shuffle-Dyck is exactly Dyck-1.'],true)
},'unique');
languageRow('formal','fl-majority','Saturated · one uniform head','t13','Strict comparison of two counts at the first position of a nonempty word.',{majority:lean('sat-majority')});
languageRow('formal','fl-balance','Causal uniform means · no PE','bag','Width 2k. Read prefix violations and final balances.',{
  dyckOne:yes('bag-shuffle','The proof explicitly identifies the one-bracket-type instance.'),
  shuffleDyck:yes('bag-shuffle')
});
languageRow('formal','fl-cc','Full softmax · normalized index and alternating sign','cc-parity-model','Two layers, two heads, width nine, prepended CLS and exact real operations.',{oddParity:yes('cc-parity')});
languageRow('formal','fl-indexed','Indexed full attention · one rounded head','t01','Advice-free, designated final PARITY bit, false on empty input.',{oddParity:{...lean('new-xor'),research:true}},'indexed-xor');
languageRow('formal','fl-yao','Hard attention · left and right masks','yao','Bounded bracket depth fixed before choosing the model.',{boundedDyck:yes('yao-bounded')});
languageRow('formal','fl-strict','Strict hard attention · no PE','t-star',modelRows.strict.setting,{
  count:chain(['yca-star'],['The language has infinitely many distinct residuals: after aⁱ, the suffix bⁱ accepts exactly that prefix length. Star-free languages are regular.'],true),
  boundedDyck:{...yes('yca-bounded'),issue:true,issueRefs:[
    ['Claimed precision lower bound','../../materials/48-2105.11115v3-bounded-hierarchical-languages/supp-text/hardness.tex#L7'],
    ['Published correction naming Lemma C.2','../../materials/16-2310.13897v1-masked-hard-attention-star-free/main.tex#L332']]},
  dyckOne:chain(['yca-star'],['Star-free languages are regular. Prefixes of successively more opening brackets need different DFA states, since a matching closing suffix distinguishes any two.'],true),
  shuffleDyck:chain(['yca-star'],['At k = 1 this family already contains the nonregular Dyck-1 language.'],true),
  oddParity:chain(['yca-star','yca-period'],['Restrict to the unary symbol 1 and complement the odd decision. A star-free description would give unary even length, which lies outside star-free.'],true),
  majority:chain(['yca-star'],['For i < j, the prefixes of i and j ones are distinguished by i trailing zeros. A finite automaton cannot recognize strict majority.'],true)
},'strict');
languageRow('generation','fl-gen-bounded','Depth matching · bounded depth code','yao','Two layers with i/N position and depth bound fixed in the construction.',{genBounded:yes('yao-gen')});
languageRow('generation','fl-gen-free','Depth matching · length-dependent code','yao','The unbounded-depth construction uses additional length features.',{genDyck:yes('yao-gen-free')});
languageRow('languageClasses','fl-counter','Causal uniform means · input residual','bag','One update vector per input symbol, last-symbol state and final counter zero flags.',{sscm:yes('bag-counters')});
languageRow('languageClasses','fl-mon','Strict hard attention · finite-image PE','yca-mon-model','Unary position predicates may depend on length.',{foMon:yes('yca-mon')});
for (const [id,source,columns] of [
  ['class-strict','strict',['star','ac']],['class-unique','unique',['ac']],
  ['class-periodic','sine',['ac']],['class-srn','srn',['regular','allreg']],['class-gated','gated-deltaproduct',['allreg']]
]) {
  const original=modelRows[source];
  languageRow('languageClasses',id,original.name,original.base,original.setting,
    Object.fromEntries(columns.map(key=>[key,original.cells[key]])),source);
}

modelRows['class-periodic'].cells.foMod=yes('yca-period','The proof of Corollary 8 identifies rational-frequency sinusoidal embeddings with modular position predicates.');
const unaryObstruction=chain(['yca-star','yca-period'],['Unary even length is regular and outside the star-free languages.'],true);
modelRows['class-strict'].cells.allreg=unaryObstruction;
modelRows['class-strict'].cells.regular=unaryObstruction;
modelRows['class-unique'].cells.allreg=chain(['haf-binary'],['A two-state DFA recognizes even Hamming weight. GUHAT cannot recognize it.'],true);
modelRows['fl-mon'].cells.ac=chain(['yca-mon'],['At each input length hardwire the unary position predicates. Expand the fixed formula’s quantifiers into unbounded AND and OR gates over positions. Fixed formula size gives constant depth and polynomial circuit size.']);
languageRow('formal','fl-mid','Strict hard · finite-image position predicates','yca-mon-model',modelRows['fl-mon'].setting,{
  count:chain(['yca-mon'],['At even length mark the start of the second half. Require a at every earlier position and b from the mark onward. Handle the empty word separately. This is the midpoint-predicate example in the source. [Midpoint formula](../../materials/16-2310.13897v1-masked-hard-attention-star-free/main.tex#L950)']),
  boundedDyck:chain(['yca-bounded','yca-mon'],['A constant positional embedding has finite image. Choose it to be zero and use the NoPE bounded-depth construction.'])
},'fl-mon');
for (const id of ['q1','q2','lstm-d1']) {
  const r=modelRows[id];
  languageRow('formal','fl-'+id,r.name,r.base,r.setting,{count:r.cells.count},id);
}

// Table 1 of the Strobl survey uses several different output contracts.
Object.assign(maps,{
  logicBounds:['formal','Logical bounds','language','focLower focUpper monLower ltlCount fomUpper uniformDecision'],
  machineBounds:['formal','Machine bounds','language','hard equalP equalRE cubicTime quadraticTime'],
  predictionLoss:['formal','Next-symbol prediction loss','language','lossParity lossDyck']
});
Object.assign(predicates,{
  focLower:['Lower bound','FOC[MOD; +] ⊆ languages'],
  focUpper:['Upper bound','Languages ⊆ FOC[MOD; +]'],
  monLower:['Lower bound','FO[Mon] ⊆ languages'],
  ltlCount:['Lower bound','LTL+C[Mon] ⊆ languages'],
  fomUpper:['Upper bound','Languages ⊆ FO(M) with BIT'],
  uniformDecision:['Upper bound','Languages ⊆ L-uniform TC⁰'],
  equalP:['Language class','Languages = P'],
  equalRE:['Language class','Languages = RE'],
  cubicTime:['Lower bound','DTIME(n³) ⊆ languages'],
  quadraticTime:['Upper bound','Languages ⊆ DTIME(n²)'],
  lossParity:['Prediction loss','Attains optimal PARITY loss asymptotically'],
  lossDyck:['Prediction loss','Attains optimal Dyck-2 loss asymptotically']
});
languageRow('formal','pbm-majority','NoPE encoder–decoder · uniform cross-attention','pbm-major','One decoder vector suffices to compare the two counts.',{majority:yes('pbm-majority')});
languageRow('formal','hahn-hard','Full leftmost-hard · final EOS','hahn-encoder','Hard attention with fixed heads and layers. The restriction argument allows arbitrary internal representations.',{
  oddParity:chain(['hahn-hard-parity'],['An odd-weight recognizer with its final decision complemented would recognize even weight.'],true),
  dyckOne:no('hahn-hard-dyck')
});
languageRow('predictionLoss','hahn-soft','Softmax · bounded positions · Lipschitz readout','hahn-encoder','Read the last state on each supplied prefix. The original equations allow all positions in that prefix to interact. The survey describes prediction as future-masked. A single pass with a triangular mask in every layer is a distinct implementation.',{
  lossParity:no('hahn-loss-parity'),lossDyck:no('hahn-loss-dyck')
});
languageRow('logicBounds','ccp-lower','Softmax · rational frequencies · arbitrary precision','ccp-classifier','Choose the frequencies and encoder for the sentence.',{focLower:yes('ccp-lower')});
languageRow('logicBounds','ccp-upper','Softmax · rational frequencies · O(1) bits','ccp-classifier','Fixed integer and fractional bit counts. Exact averages across positions, then round.',{focUpper:yes('ccp-upper')});
languageRow('logicBounds','bklp-fo','Full leftmost-hard · length-dependent position','bklp-encoder','Read the first position of a nonempty word.',{monLower:yes('bklp-fo')});
languageRow('logicBounds','bklp-count','Average-hard · optional inclusive prefix mask','bklp-encoder','Full and inclusive prefix layers available in one encoder. Position may depend on length.',{ltlCount:yes('bklp-count')});
languageRow('logicBounds','ms-fom-upper','Full softmax · effective embeddings · O(log n) bits','ms-classifier','Fixed parameters. The effective precision schedule and embedding are part of the model.',{fomUpper:yes('ms-fom-upper')});
languageRow('logicBounds','strobl-uniform','Full average-hard · effective inputs · O(log n) bits','strobl-heads','Logspace-uniform input encoding and layer components. The conclusion concerns the accepted language.',{uniformDecision:yes('strobl-uniform')});
languageRow('machineBounds','rational-clock','Full saturated attention · rational local clocks','t13-q',
  'Two layers, width three, one head per layer. Each local call takes O(m²) on m input bits. The class columns measure n original tokens.',
  {cubicTime:lean('r13-cubic'),quadraticTime:refuted('r13-quadratic')});
languageRow('machineBounds','dyadic-clock','Full saturated attention · dyadic local clocks','t13-f',
  'Two layers, width four, one head per layer. The local clock is quadratic in the input bits of each call. The class columns count original input tokens.',
  {cubicTime:lean('r13-f-cubic'),quadraticTime:refuted('r13-f-quadratic')});
languageRow('machineBounds','pbm-time','Rational vector decoder · O(nᵏ) steps','pbm-machine','Union over fixed polynomial time bounds. On members the simulation has a bounded accepting witness.',{
  hard:chain(['pbm-time'],['Choose a polynomial time bound for a deterministic machine deciding the language. Corollary 12 supplies the vector decoder with that bound.'])
});
languageRow('machineBounds','pbm-semi','Rational vector decoder · unbounded steps','pbm-machine','Acceptance is existential over finite output times. A nonmember may run forever.',{
  equalRE:chain(['pbm-semi'],['The simulation accepts every Turing-recognizable language. Conversely a Turing machine computes the rational encoder and each successive decoder vector, testing the effective final set after each step. It halts on an accepting witness.'])
});
languageRow('machineBounds','fl-token-poly','Discrete token decoder · O(nᵏ) steps','t03-tm',modelRows.tokenpoly.setting,{
  hard:yes('r03-tm'),equalP:chain(['r03-tm','r03-time'],['Choose the strict saturated, no-position construction for each polynomial-time machine. The general polynomial-time simulation applies to this effective decoder as well. Take the union over fixed polynomial budgets.'])
},'tokenpoly');

// Consequences with the same model and output contract.
modelRows['bklp-count'].cells.monLower=chain(['bklp-fo','bklp-count'],[
  'Translate FO[Mon] to temporal logic with the same unary predicates as in the unique-hard proof. This fragment belongs to the counting logic implemented by the average-hard encoder.'
]);
modelRows['ms-fom-upper'].cells.uniformDecision=chain(['ms-fom-upper'],[
  'The proof identifies FO(M) with BIT with DLOGTIME-uniform TC⁰. A logspace generator can enumerate gate indices and run its logarithmic-time wiring test.'
]);
modelRows['ccp-upper'].cells.uniformDecision=chain(['ccp-upper'],[
  'The paper places its counting logic inside DLOGTIME-uniform TC⁰. Enumerate gates and test the wiring in logspace to generate the circuit.'
]);
modelRows['pbm-semi'].cells.hard=chain(['pbm-semi'],[
  'Every polynomial-time decider is a Turing recognizer. Apply the rational vector simulation to that machine.'
]);

// In printed order. Each target names an existing grid row and its predicate(s).
const stroblTableOne = {
  'Lower bounds':[
    ['pbm-majority',['majority'],'p49','Pérez et al. (2019)','One encoder layer and one decoder output, with no position encoding.'],
    ['fl-balance',['shuffleDyck'],'p46','Bhattamishra et al.','Uniform causal means and a sequence readout for prefix violations.'],
    ['fl-counter',['sscm'],'p46','Bhattamishra et al.','The residual retains the input symbol for the last-state decision.'],
    ['fl-gen-free',['genDyck'],'p48','Yao et al.','The length features support unbounded-depth Dyck generation under the next-token threshold criterion.'],
    ['pbm-time',['hard'],'p55','Pérez et al. (2021)','A polynomial bound on output vectors and logarithmic precision in that bound.'],
    ['fl-cc',['oddParity'],'p47','Chiang & Cholak','The sign of the CLS decision suffices, even with a margin that shrinks with length.'],
    ['ccp-lower',['focLower'],'p50','Chiang et al.','Arbitrary precision. The construction chooses rational frequencies for the formula.'],
    ['bklp-fo',['monLower'],'p51','Barceló et al.','Full leftmost-hard attention over nonempty words.'],
    ['bklp-count',['ltlCount'],'p51','Barceló et al.','The counting construction permits both full and inclusive future-masked layers.']
  ],
  'Upper bounds and exclusions':[
    ['hahn-hard',['oddParity','dyckOne'],'p52','Hahn','The original excludes even parity. Complementing the decision gives the odd-parity cell. The Dyck proof treats one bracket type explicitly.'],
    ['hahn-soft',['lossParity','lossDyck'],'p52','Hahn','Table 1 says future-masked. Hahn evaluates the supplied prefix with full attention inside it. This cell uses his distributional loss, bounded position vectors and Lipschitz maps.'],
    ['class-unique',['ac'],'haf','Hao et al.','The AC⁰ upper bound also covers the generalized unique-hard model.'],
    ['dyadic',['tc'],'p13','Merrill et al.','Full saturated attention with size-preserving functions on dyadic floats.'],
    ['ccp-upper',['focUpper'],'p50','Chiang et al.','O(1) bits with exact positional averages followed by rounding.'],
    ['t01',['uniform'],'p01','Merrill & Sabharwal (paper 01)','The Lean proof uses fixed local machines and its specified width rule.'],
    ['ms-fom-upper',['fomUpper'],'p53','Merrill & Sabharwal (majority logic)','Fixed parameters, effective embedding and precision schedule. The sentence has BIT.'],
    ['strobl-uniform',['uniformDecision'],'p54','Strobl','O(log n)-bit floats. Uniform generation also requires an effective position encoding.']
  ],
  'Equivalences':[
    ['pbm-semi',['equalRE'],'p55','Pérez et al. (2021)','An accepting vector may appear after arbitrarily many steps. The reverse inclusion uses effective rational arithmetic.'],
    ['class-strict',['star'],'yca','Yang et al.','FO over word order equals star-free. Strict causal attention with rightmost ties suffices.'],
    ['class-periodic',['foMod'],'yca','Yang et al.','Rational-frequency sinusoids supply periodic position predicates.'],
    ['fl-mon',['foMon'],'yca','Yang et al.','Position features may depend on length but their joint image is finite across lengths.'],
    ['fl-token-poly',['equalP'],'p03','Merrill & Sabharwal (CoT)','Polynomially many discrete symbols with effective evaluation. Both directions apply to the strict saturated construction.']
  ]
};

// A simulator chosen for a fixed horizon has different quantifiers from one
// recognizer that must use the same weights at every length.
Object.assign(maps,{
  trajectories:['formal','Finite-horizon automata','language','dfaStates solvStates nonsolvStates'],
  transcripts:['formal','Direct answers and transcripts','language','arithAnswer eqAnswer allCFL cfgInput dpSim'],
  contracts:['formal','Loss, support and approximation','language','classLoss positiveP smTime']
});
Object.assign(predicates,{
  dfaStates:['Simulation','Outputs every finite automaton’s state trajectory'],
  solvStates:['Simulation','Outputs every solvable semiautomaton’s trajectory'],
  nonsolvStates:['Simulation','Continuously simulates a fixed nonsolvable semiautomaton'],
  arithAnswer:['Arithmetic','Solves finite-field arithmetic expressions'],
  eqAnswer:['Arithmetic','Solves unique finite-field linear systems'],
  allCFL:['Recognition','Can decide every fixed context-free language'],
  cfgInput:['Recognition','Decides membership given grammar and word'],
  dpSim:['Simulation','Solves the specified class of dynamic programs'],
  classLoss:['Classification loss','PARITY label loss ≤ η at every length'],
  positiveP:['Support','Every language in P is a positive support'],
  smTime:['Statistical approximation','SM-approximates bounded-time machines'],
  dyckSpace:['Memory','Bounded-Dyck generation requires ≥ m log₂(k) state bits'],
  uniformSim:['Simulation','Simulable by arbitrary-precision uniform attention'],
  fastUniform:['Upper bound','Languages ⊆ DLOGTIME-uniform TC⁰']
});
predicates.genCapped=['Generation','Generates bounded Dyck up to a supplied length cap'];
maps.generation[3]+=' dyckSpace genCapped';
languageRow('generation','yao-hard-gen','Hard attention · two mask directions · length cap','yao','Append a generation token to each supplied prefix. Fix bracket types and depth first.',{genCapped:yes('yao-hard-gen')});
maps.logicBounds[3]+=' uniformSim fastUniform';
for (const [id,name] of [['bpg-position','One decoder layer · explicit index'],['bpg-direction','Two decoder layers · directional masks · no PE']]) {
  languageRow('machineBounds',id,name,'bpg-sim','Exact rational hidden-vector feedback with unbounded decoding.',{equalRE:yes(id)});
}
languageRow('contracts','wei-machine','Bounded vector decoder · binary timestep','wei-sm','Time and sample budgets are part of the approximation guarantee.',{smTime:yes('wei-machine')});
languageRow('contracts','lin-support','Locally normalized generator · compact parameters','lin-local','Positive support of complete strings, including termination.',{
  positiveP:{...no('lin-support'),condition:'if NP ⊈ P/poly'}
});
languageRow('contracts','cc-class-loss','Full softmax · layer norm ε = 0','cc-parity-model','Choose the model for the desired error tolerance and use it on every input length.',{
  classLoss:chain(['cc-class-loss'],['Use the layer-normalized PARITY recognizer. Apply the loss-amplification proposition with the specified tolerance.'])
});
for(const [row,applicable] of [['lin-support','positiveP'],['cc-class-loss','classLoss'],['wei-machine','smTime']]){
  for(const predicate of maps.contracts[3].split(' ')){
    if(predicate!==applicable)modelRows[row].cells[predicate]=na('This row specifies '+modelRows[row].setting+' The column requires a different output contract.');
  }
}
const circuitSeparation = id=>({...no(id),condition:'if TC⁰ ≠ NC¹'});
languageRow('transcripts','feng-direct','Direct answer · O(log N) bits · polynomial width','feng-dec','Each fixed depth and polynomial width bound fails at some size under the stated circuit hypothesis.',{
  arithAnswer:circuitSeparation('feng-arith-direct'),eqAnswer:circuitSeparation('feng-eq-direct'),allCFL:circuitSeparation('feng-cfl-direct'),
  cfgInput:{...chain(['feng-cfl-direct'],['Fix a canonical grammar for the hard regular language in the proof. A universal direct-answer circuit would still decide that language after hardwiring the constant grammar encoding, with constant depth and polynomial size.'],true),condition:'if TC⁰ ≠ NC¹'}
});
languageRow('transcripts','feng-arith-cot','Arithmetic trace · five layers','feng-dec','Five heads per layer. Emit the successive arithmetic reductions.',{arithAnswer:yes('feng-arith-cot')});
languageRow('transcripts','feng-eq-cot','Equation trace · four layers','feng-dec','Five heads per layer. Emit the prescribed Gaussian elimination trace.',{eqAnswer:yes('feng-eq-cot')});
languageRow('transcripts','feng-dp','DP vector trace · O(1) width and depth','feng-dec','The family can depend on the size cap. Each output is projected onto a discrete state/value pair and returned directly without tokenization.',{
  dpSim:yes('feng-dp'),allCFL:chain(['feng-dp'],['Choose a canonical grammar for the fixed language. In its CYK-style dynamic program, incorporate the finite rule table into the transition function. The states, enumeration and aggregation have the same polynomial bounds, so the DP theorem gives a decoder per length cap.']),cfgInput:chain(['feng-dp'],['Use the appendix’s canonical grammar encoding, polynomial state space and CYK-style recurrence. Apply the DP construction to obtain the membership bit.'])
});
languageRow('trajectories','liu-all','Causal softmax · logarithmic depth','liu-dfa','Choose a simulator for the automaton, start state and horizon.',{dfaStates:yes('liu-all'),nonsolvStates:chain(['liu-all'],['Specialize the continuous simulation theorem in Appendix C to the fixed nonsolvable semiautomaton. The logarithmic depth may increase with the horizon.']),solvStates:chain(['liu-all'],['Apply the trajectory simulation to the subclass of solvable semiautomata.'])});
languageRow('trajectories','liu-sol','Causal softmax · fixed depth · ReLU','liu-dfa','For a fixed solvable semiautomaton the MLP width bound grows with the horizon.',{solvStates:yes('liu-sol')});
languageRow('trajectories','liu-periodic','Fixed depth · periodic auxiliary neurons','liu-dfa','Parameter count is independent of the horizon. Parameter values may depend on it.',{solvStates:chain(['liu-sol'],['Use the periodic-neuron implementation of the modular counters in the Krohn–Rhodes construction, removing the horizon-dependent MLP width factor.'])});
languageRow('trajectories','liu-hard','Fixed depth · polynomial width · O(log T) bits','liu-dfa','Continuous simulation in the paper’s sense, with a decoded state at every step.',{nonsolvStates:circuitSeparation('liu-hard')});
for (const [id,name] of [['hewitt-simple','Finite-precision sigmoid RNN'],['hewitt-lstm','Finite-precision LSTM · gate-only construction']]) {
  languageRow('generation',id,name,'hewitt-gen','Choose bracket types and maximum depth first. Read the next-symbol distribution after every prefix.',{genBounded:yes(id)});
}
languageRow('generation','hewitt-memory','Arbitrary update · finite state memory','hewitt-gen','Count every coordinate carried between updates. Distinct full stacks require distinguishable memories.',{dyckSpace:yes('hewitt-memory')});
modelRows['ccp-upper'].cells.uniformSim=chain(['ccp-upper','ccp-lower','ccp-uniform-sim'],['Translate the fixed-precision classifier into its counting sentence, then implement the sentence with uniform attention and positionwise FFNs. The primary construction allows formula-dependent depth.']);
modelRows['ms-fom-upper'].cells.fastUniform=chain(['ms-fom-upper'],['The paper’s circuit–logic equivalence identifies FO(M) with BIT with DLOGTIME-uniform TC⁰. Apply it to the classifier’s sentence.']);

Object.assign(predicates,{
  normalBits:['Memory','Equivalent normal form uses O(log n) bits'],
  floatZeros:['Representation','Rounded uniform weights eventually vanish']
});
maps.logicBounds[3]+=' floatZeros normalBits';
languageRow('logicBounds','ms-uniform-zero','Rounded normalized weights · O(1) float bits','ms-classifier','Round each exact 1/n separately to the nearest float.',{floatZeros:yes('ms-uniform-zero')});
languageRow('logicBounds','haf-bits','Full leftmost-hard · equivalent normal form','t-gu','The logarithmic encoding is a property of the simulated representation.',{normalBits:yes('haf-normal-bits')},'unique');

function gridResultId(map,row,column,output,predicate) {
  return ['grid',map,predicate,row,column,output].filter(Boolean).join('-');
}
function boundResultId(model,direction,target,output,budget) {
  return ['bound',model,budget===2?'log2':'',direction,target,output].filter(Boolean).join('-');
}

function conditionalPage(map,row,column,output) {
  return 'result-cell-'+[map,row,column,output].filter(Boolean).join('-')+'.html';
}

function paperEvidence(item) {
  const status=item.verdict || item.status;
  if (['pending','literature'].includes(status)) return 'awaiting';
  if (['partial','obstruction'].includes(status)) return null;
  if (item.origin==='atlas' || status==='counterexample' || !item.source) return 'atlas';
  return 'literature';
}
