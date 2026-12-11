function architectureBounds(root) {
const detail=root?.querySelector('.detail');
const rows=['AC⁰','TC⁰','NC¹','AC¹','TC¹','NC²','AC²','TC²'];
const groups=['One pass','One pass','Discrete-token CoT','Latent CoT','Looped block'];
const budgets=['O(1)','O(log n)'];
const transformerChoice=j=>j>=10?['Length-indexed maps','Fixed local machines','O(nᶜ) advice'][j-10]:j<4?(j%2?'O(nᶜ) pauses':'0 pauses'):'Precision: '+budgets[j%2]+' bits';
const precision=j=>j>=10?'O(log n)':j<4?budgets[Math.floor(j/2)]:budgets[j%2];
const iterative = j => j >= 4 && j <= 9;
const stepBound = () => budget === 2 ? 'O((log n)²)' : 'O(log n)';
function exactClass(j) {
  if (j === 1) return 'ac0';
  if (j === 3) return 'tc0';
  if (j >= 6 && j <= 9) return (j % 2 ? 'tc' : 'ac') + budget;
  return null;
}
const labels={equal:'＝',covers:'✓',fails:'✕',depends:'△',missing:'▧'};
const book={lk:'https://arxiv.org/html/2505.21024v1',xs:'https://arxiv.org/html/2509.25239v3',ms:'https://arxiv.org/abs/2207.00729v4',fss:'https://archive.model.in.tum.de/um/courses/complexity/SS19/slides/Furst-Saxe-Sipser-ParityCircuitsAndThePolynomialTimeHierarchy-1984-AC0-Parity.pdf'};
const src=(name,url)=>[name,url];
const modelIds = [
  'one-pass-fixed', 'pause-fixed-both', 'one-pass-log', 'pause-log-both',
  'xs-token-fixed', 'xs-discrete', 'xs-fixed', 'xs-log', 'xs-loop-fixed', 'xs-loop-log',
  'nonuniform', 'effective', 'polynomial-advice', ...Object.keys(recurrentColumns), 'track-indexed', 'track-orderless', 'track-indexed-one', 'dyadic', 'track-guhat', 'fl-cc',
  'liu-all', 'softmax-log-depth-fixed', 'weighted-fixed'
];
const fixedWeighted = modelIds.indexOf('weighted-fixed');
const liu = modelIds.indexOf('liu-all');
const fixedSoftmax = modelIds.indexOf('softmax-log-depth-fixed');
const logDepthSoftmax = j => j === liu || j === fixedSoftmax;
const liuDir = '../../materials/59-2210.10749v2-automata-shortcuts/arxiv_files/';
const liuRefs = [
  src('Liu et al. · Theorem 1 and its construction', liuDir+'C-proofs.tex#L118'),
  src('Arithmetic and bit precision · Appendix A', liuDir+'A-background.tex#L250'),
  src('Paper 59 · arXiv v2', 'https://arxiv.org/abs/2210.10749v2')
];
const fixedSoftmaxGap = {kind:'missing',tag:'Gap',refs:liuRefs,
  why:'No matching proof is indexed for this cell at fixed precision O(1). Liu et al. allow the bit budget to grow with input length so their attention heads can distinguish the positions needed for each composition.'};
const softmaxParity = modelIds.indexOf('fl-cc');
const softmaxRefs = [
  src('Paper 47 · PARITY proposition and construction', papers['47'].tex + '#L199'),
  src('Chiang and Cholak · pinned paper', papers['47'].recordUrl)
];
const guhat = modelIds.indexOf('track-guhat');
const hafRefs = (label, line) => [
  src(label, '../../materials/15-2204.06618v1-hard-attention-circuit-complexity/constant-depth.tex#L'+line),
  src('Paper 15 · arXiv v1', 'https://arxiv.org/abs/2204.06618v1')
];
const dyadic = modelIds.indexOf('dyadic');
const paper13 = papers['13'];
const paper13Source = (label, line) => src(label, paper13.tex + '#L' + line);
const dyadicBoundSource = paper13Source('TC⁰ upper-bound theorem',775);
const majoritySource = paper13Source('Strict MAJORITY · proposition and one-head construction',498);
const paper13Record = src('Paper 13 · arXiv v3',paper13.recordUrl);
const column = j => recurrentColumns[modelIds[j]];
const researchHeadings = {
  'track-orderless':'Token only · no advice',
  'track-indexed-one':'Binary index · 1 layer · no advice',
  'track-indexed':'Binary index · ≤2 layers · no advice'
};
const research = j => Object.hasOwn(researchHeadings,modelIds[j]);
const researchRefs = [src('Arithmetic model · paper 01, Appendix A',book.ms)];
const choice = j => j === fixedWeighted ? 'Length-indexed maps · no advice' : j === liu ? 'O(log n) precision' : j === fixedSoftmax ? 'Fixed precision O(1)' : j === softmaxParity ? '2 layers · 2 heads · width 9' : j === guhat ? 'GUHAT · leftmost maximizer · fixed depth and heads' : j === dyadic ? 'Size-preserving maps' : researchHeadings[modelIds[j]] || column(j)?.heading || transformerChoice(j);
const configs = [...Object.keys(recurrentColumns).map(id => modelIds.indexOf(id)), fixedWeighted,10,11,12,modelIds.indexOf('track-orderless'),modelIds.indexOf('track-indexed-one'),modelIds.indexOf('track-indexed'),softmaxParity,liu,fixedSoftmax,dyadic,guhat,0,1,2,3,4,5,6,7,8,9];
const classIds = ['ac0', 'tc0', 'nc1', 'ac1', 'tc1', 'nc2', 'ac2', 'tc2'];
const audit = papers['01'].audit;
const proofs = ['corollary_one_one', 'corollary_two_one', 'advice_language'].map(key => audit.declarations[key]);
let direction, row, model, task, output, renderedHash, level = 1, budget = 1;
// Keep bookmarks to the original island viewer, including bookmarked comparisons.
const mapKeys = ['arch','island','axes','site','compare','relation','task','output','view'];
function visitLegacyMap(params) {
  if (params.has('target') || params.has('direction')) return false;
  if (!mapKeys.some(key => params.has(key))) return false;
  location.replace('architecture-maps.html' + location.hash);
  return true;
}
// A candidate transcript fixes every generated token. Its prefix checks share only
// the original input, so all next-token circuits in that transcript run in parallel.
function fixedTokenSimulation() {
  const refs = [src('Xu–Sato · discrete decoder and fixed-precision block',book.xs+'#A2.SS7'),
    src('Li et al. · transcript simulation, Theorem 3.1','https://arxiv.org/html/2402.12875v2#S3.Thmtheorem1')];
  const check = 'For a fixed finite vocabulary and deterministic decoding, guess each candidate token transcript. On its hard-wired prefixes, compute all predicted next tokens in parallel with the fixed-depth, polynomial-size AC⁰ block of Appendix B.7. AND the consistency checks and OR over candidates with the required answer.';
  const upper = budget === 1 ? check + ' At O(log n) steps the number of candidates is polynomial.'
    : check + ' Split O((log n)²) steps into O(log n) blocks of O(log n) steps. In each block enumerate polynomially many candidates, emitting every selected token bit by an OR over consistent candidates. Wire that block’s tokens and earlier history into the next block. The polynomial-size simulation has O(log n) depth.';
  const exclusion = budget === 1 ? upper + ' PARITY is outside nonuniform AC⁰.'
    : check + ' Enumerating the entire transcript at once instead gives constant depth and size exp(O((log n)²)). Håstad’s correlation bound excludes exact PARITY even at that size for every fixed depth.';
  return {refs, upper, exclusion};
}
function tokenRealization(j) {
  const threshold = j === 5;
  const why = 'Use the polynomial-width, per-length decoder with saturated attention (Def. A.1). Give position r its one-hot position vector and store the input bit in a separate coordinate. At the last position, head r uses a constant query and reads position coordinate r as its scalar key. Its unique maximizer copies bit r exactly. Concatenating n heads exposes all n bits in one state, using only 0 and 1 for addressing. Reserve fresh coordinates for each circuit layer and its constant inputs. In parallel, the feedforward construction of Lemma B.10 simulates unbounded AND and OR'+
    (threshold ? ' and MAJORITY at O(log n) bits' : ' at O(1) bits')+
    '. Boolean NOT is one minus the bit. Constant circuit depth gives constant block depth and polynomial size gives polynomial width. Project the decision bit to a token on the first decoding call, within either step budget.';
  return {why, refs:[src('Xu–Sato · attention, position embeddings and output',book.xs+'#A1.SS2'),
    src('Xu–Sato · Lemma B.10, feedforward gate simulation',book.xs+'#A2.SS7')]};
}
function fixedTokenParityRefs() {
  return budget === 1 ? src('Furst–Saxe–Sipser · PARITY',book.fss)
    : src('Håstad · quantitative PARITY lower bound','https://doi.org/10.1137/120897432');
}
function answer(i,j,mode=direction){
 if (j === fixedWeighted) {
   const bound = answer(i,modelIds.indexOf('nonuniform'),mode);
   if (!bound.proof) return {...bound,why:'The fixed-word specialization gives a nonuniform TC⁰ evaluation upper bound. This inclusion remains unsettled for the selected direction and class.'};
   return {...bound,tag:'Lean → derived',why:'Let W bound the bits in a whole state. For n ≥ 2, w(n) ≤ W ≤ W⌊log₂ n⌋, satisfying Corollary 1.1. '+bound.why};
 }
 if (j === fixedSoftmax) return fixedSoftmaxGap;
 if (j === liu) {
   if (mode === 'upper' && i === 0) return {kind:'fails',tag:'Lit → derived',
     refs:[...liuRefs,src('PARITY lower bound for nonuniform AC⁰',book.fss)],
     why:'Apply Theorem 1 to the two-state parity automaton and read its last state. This recognizes odd PARITY, which lies outside nonuniform AC⁰.'};
   return {kind:'missing',tag:'Gap',refs:liuRefs,why:'Theorem 1 simulates any fixed finite automaton. A whole-class inclusion in this direction requires a separate result.'};
 }
 if (j === softmaxParity) {
   if (mode === 'upper' && i === 0) return {kind:'fails',tag:'Lit → derived',
     refs:[...softmaxRefs,src('PARITY lower bound for nonuniform AC⁰',book.fss)],
     why:'This configuration recognizes odd binary PARITY, which is outside nonuniform AC⁰.'};
   return {kind:'missing',tag:'Gap',refs:softmaxRefs,why:'The PARITY construction settles one language. A whole-class inclusion in the selected direction remains to be indexed for this configuration.'};
 }
 if (j === guhat) {
   const refs = hafRefs('GUHAT circuit upper bound',413);
   if (mode === 'upper') return {kind:'covers',tag:i?'Lit → derived':'Lit',refs,
     why:evidence.claims['haf-ac'].statement.replaceAll('**','')+(i?' Apply nonuniform AC⁰ ⊆ '+rows[i]+'.':'')};
   if (i === 0) return {kind:'missing',tag:'Gap',refs,why:'The paper simulates GUHAT in AC⁰. Realizing every nonuniform AC⁰ language in this model is a separate inclusion.'};
   return {kind:'fails',tag:'Lit → derived',refs:[...refs,hafRefs('Corollary 2 · PARITY exclusion',489)[0]],
     why:'Binary PARITY belongs to TC⁰ and hence to '+rows[i]+'. Corollary 2 excludes it from GUHAT, giving a witness against the lower inclusion.'};
 }
 if (j === dyadic) {
   const refs = [dyadicBoundSource,paper13Record];
   if (mode === 'upper' && i === 0) return {kind:'fails',tag:'Lean',proof:paper13.audit.declarations.one_layer_not_subset_AC0,
     refs:[majoritySource,src('Paper 13 · strict MAJORITY separation','papers.html#paper=13&item=theorem-3'),...refs],
     why:'The paper’s strict MAJORITY recognizer witnesses a language outside nonuniform AC⁰.'};
   if (mode === 'upper') return {kind:'covers',tag:i===1?'Lean':'Lean → derived',proof:paper13.audit.declarations.saturated_nonuniform_tc0,refs:[...refs,src('Paper 13 · simulation and Lean proof','papers.html#paper=13&item=theorem-5')],
     why:evidence.claims.r13.statement.replaceAll('**','')+(i===1?'':' Use nonuniform TC⁰ ⊆ '+rows[i]+'.')};
   return {kind:'missing',tag:'Gap',refs,why:'The simulation proves model ⊆ TC⁰. A construction of strict MAJORITY establishes one language; coverage of the entire selected class requires a separate theorem.'};
 }
 if (research(j)) return {kind:'missing',tag:'Gap',refs:researchRefs,why:'This project record checks specific sequence tasks. A class containment for the selected direction under these exact assumptions has yet to be indexed.'};
 if (column(j)) return recurrentBound(modelIds[j], classIds[i], mode);
 if(j>=10){
 const advice=j===12,target=rows[i],refs=[src('Merrill–Sabharwal v4 · '+(advice?'Corollary 3.2':j===10?'Theorem 1 and Corollary 1.1':'Theorem 2 and Corollary 2.1'),book.ms)];
 const out=(kind,tag,why,checked=false)=>({kind,tag,why,refs,proof:checked?proofs[j-10]:null});
 if(advice){
  if(mode==='lower' && i===1)return out('covers','Lean · DAGs','For every Boolean language computed by a polynomial-size, depth-D family of simple threshold DAGs, Lean constructs one transformer for D and a polynomial-length binary advice string per input length. Its final answer agrees on every input.',true);
  if(mode==='lower' && i===0)return out('covers','Lean → derived','Represent AND and OR by threshold gates and use the signed Boolean gate encoding for negation. A simple-edge AC⁰ circuit family is a special case of the simple threshold families in the checked language_inclusion theorem.',true);
  if(mode==='upper' && i===0){refs.push(src('PARITY lower bound',book.fss));return out('fails','Lean → derived','A polynomial-size family of simple threshold DAGs computes PARITY: test every Hamming-weight threshold and combine adjacent tests for odd weights. The checked advice theorem realizes this family, while PARITY is outside nonuniform AC⁰.',true);}
  return out('missing','Gap','The checked direction for this advised construction is simple-DAG TC⁰ ⊆ model. A proof for the selected direction and class, under this exact input and advice convention, is not indexed here.');
 }
 if(mode==='upper' && i>=1){
 const direct=i===1 && j===10;
 return out('covers',direct?'Lean · bit port':'Lean → derived',
  (j===10?'Corollary 1.1 proves the nonuniform TC⁰ upper bound simultaneously for every final state bit.':'Corollary 2.1 generates a threshold circuit in logarithmic space and proves correctness at every output bit. Forgetting the generator gives the nonuniform bound displayed in this row.')+
  ' The Boolean readout uses a designated output port; at length zero use a fixed answer.'+(i>1?' The final step uses nonuniform TC⁰ ⊆ '+target+'.':''),true);
 }
 if(mode==='lower' && i>1)return out('depends','Lean → derived','If TC⁰ ⊊ '+target+', this model cannot recognize the entire row class: its designated decision bit has a nonuniform TC⁰ simulation. Lean checks the simulation used as a premise.',true);
 return out('missing','Gap','The checked simulation bounds evaluation from above by TC⁰. It does not settle this cell. The advice construction has an additional length-dependent input.');
 }

 const k=classIds.indexOf(exactClass(j)),target=rows[i],lk=j<4,token=j===4||j===5;
 const premise=lk?(j<2?'London–Kanade, Thm 4.1 and Cor 4.2':'London–Kanade, Thm 4.5 and §4.2'):(token?'Xu–Sato, Def 3.7 and Lemma 3.13 (k = '+budget+')':'Xu–Sato, Thm 3.12 (k = '+budget+')');
 const refs=[src(premise,(lk?book.lk+'#S4':book.xs+'#S3.SS3'))];
 const result=(kind,tag,why)=>({kind,tag,why,refs});
 if (token) {
   const baseline = j === 4 ? 0 : 1;
   const build = tokenRealization(j);
   if (budget === 1 && i === baseline) {
     const sim = j === 4 ? fixedTokenSimulation() : null;
     refs.push(...build.refs,...(sim?.refs || []));
     return result('equal','Lit → derived',build.why+' '+(sim?.upper || 'Lemma 3.13 at k = 1 gives the matching nonuniform TC⁰ upper bound.'));
   }
   if (mode === 'lower' && i <= baseline) {
     refs.push(...build.refs);
     return result('covers','Lit → derived',build.why+(i < baseline ? ' AC⁰ is contained in TC⁰.' : ''));
   }
   if (mode === 'upper' && j === 5 && i === 0) {
     refs.push(...build.refs,src('PARITY lower bound',book.fss));
     return result('fails','Lit → derived',build.why+' TC⁰ contains PARITY, which lies outside AC⁰.');
   }
 }
 if (j === 4) {
   const sim = fixedTokenSimulation();
   refs.push(...sim.refs);
   const rank = classIds.indexOf(budget === 1 ? 'ac0' : 'ac1');
   if (mode === 'upper' && i >= rank) return result('covers','Lit → derived',sim.upper +
     (i === rank ? '' : ' Use '+rows[rank]+' ⊆ '+target+'.'));
   if (mode === 'lower' && i >= 1) {
     refs.push(fixedTokenParityRefs());
     return result('fails','Lit → derived',sim.exclusion+' Every class from TC⁰ upward contains PARITY.');
   }
   return result('missing','Gap',sim.upper+' This argument leaves the selected inclusion unsettled.');
 }
 if (token || j === 2) {
   const cap = token && budget === 2 ? 'tc1' : 'tc0';
   const rank = classIds.indexOf(cap), upper = rows[rank];
   const reason = token
     ? 'Lemma 3.13 at k = ' + budget + ' puts discrete CoT with ' + stepBound() + ' steps and polynomial width in ' + upper + '.'
     : 'The logarithmic-precision simulation in §4.2 covers zero pause tokens and gives a TC⁰ upper bound.';
   if (mode === 'upper' && i >= rank) {
     return result('covers', i === rank && j === 5 ? 'Lit' : 'Lit → derived',
       reason + (i > rank ? ' Apply ' + upper + ' ⊆ ' + target + '.' : ''));
   }
   if (mode === 'lower' && i > rank) {
     return result('depends','Lit → derived',reason + ' If ' + upper + ' ⊊ ' + target +
       ', the model cannot cover ' + target + '. Equality of the circuit classes would still leave the model lower bound to prove.');
   }
   return result('missing','Gap',reason + (mode === 'upper'
     ? ' A simulation in the smaller class ' + target + ' remains to be indexed.'
     : ' The cited upper bound supplies no realization of the entire class ' + target + '.'));
 }
 if(mode==='upper'){
   if(j===0)return result('covers',i===0?'Lit':'Lit → derived',
     'Corollary 4.2 and Theorem 4.1 put the zero-pause family strictly inside AC⁰.'+(i?' Since AC⁰ ⊆ '+target+', this bounds the family by the row class.':' Thus every language it recognizes has AC⁰ circuits.'));
   if(i===k)return result('equal','Lit','The cited characterization proves both inclusions between this precise model and '+target+'.');
   if(i>k)return result('covers','Lit → derived','The model equals '+rows[k]+'. Every '+rows[k]+' language belongs to '+target+', giving the selected upper bound.');
   if(i===0){refs.push(src('Furst–Saxe–Sipser · PARITY',book.fss));return result('fails','Lit → derived','This model captures '+rows[k]+', which includes TC⁰. It can therefore decide binary PARITY, a language outside AC⁰.');}
   return result('depends','Lit → derived','The model equals '+rows[k]+', and '+target+' ⊆ '+rows[k]+'. The selected upper inclusion holds exactly if '+rows[k]+' = '+target+'.');
 }
 if(j===0)return i===0?result('fails','Lit','The source establishes strict containment in AC⁰ without pauses. Keeping precision and width fixed and allowing polynomially many pauses yields all of AC⁰.'):
   result('fails','Lit → derived','Corollary 4.2 and Theorem 4.1 give a language in AC⁰ that this family misses. This row contains AC⁰, so it contains the same witness.');
 if(k===i)return result('equal','Lit','The cited theorem gives equality with '+target+', including both circuit simulation and realization of the decision class.');
 if(i<k)return result('covers','Lit → derived','The source classifies the model as '+rows[k]+'. Since '+target+' ⊆ '+rows[k]+', each language in the selected row has a model family.');
 if(k===0){refs.push(src('Furst–Saxe–Sipser · PARITY lower bound',book.fss));return result('fails','Lit → derived','The model class is AC⁰. Binary PARITY lies in TC⁰ and outside AC⁰. Every target at or above TC⁰ contains that witness.');}
 return result('depends','Lit → derived','The source gives exactly '+rows[k]+'. This target contains '+rows[k]+', so coverage holds exactly if '+rows[k]+' = '+target+'.');
}
function fields(j, selectedTask=''){
 if(j===fixedWeighted){
   const v=specVariant('weighted-fixed'), {values}=specification(v.base,v);
   const keys=['mask','rule','pool','pe','depth','heads','object','bits','exact','accType','sum','roundAt','local'];
   return {...Object.fromEntries(keys.map(k=>[evidence.fieldDictionary[k].label,values[k]])),
     'Width bound':'W is independent of input length n','Advice':'None','Decision readout':'Designated final state bit, with a fixed answer on the empty input'};
 }
 if(logDepthSoftmax(j)) return {
   'Attention':'Two causal softmax heads. Each position can read itself and all earlier positions.',
   'Depth':'O(log n) layers in one forward pass',
   'Width':'Embedding and ReLU MLP widths are independent of n for each task.',
   'Scalar precision':j===liu?'O(log n) bits. Appendix A uses truncated real values with inverse-polynomial error.':'Fixed precision O(1) bits per scalar, including position features and attention arithmetic. The bit budget alone leaves rounding and accumulation order unspecified.',
   'Position inputs':'Length-dependent position embeddings allowed',
   'Padding':'O(n) input-independent prefix padding allowed',
   'Readout':'Pointwise state decoder at data positions'
 };
 if(j===guhat || j===softmaxParity){
   const variant=specVariant(modelIds[j]), {values}=specification(variant.base,variant);
   const keys=j===softmaxParity
     ? ['evaluated','markers','width','pe','depth','heads','mask','score','data','norm','activation','read','decoder']
     : ['evaluated','markers','pe','depth','heads','mask','tie','score','data','bits','read','decoder'];
   return Object.fromEntries(keys.map(k=>[evidence.fieldDictionary[k].label,values[k]]));
 }
 if(j===dyadic){
   const v=specVariant(selectedTask==='majority' && output==='final'?'fl-majority':'dyadic');
   const {values}=specification(v.base,v);
   const keys=['depth','heads','mask','tie','pe','data','local','sum','read','decoder'];
   return {...Object.fromEntries(keys.map(k=>[evidence.fieldDictionary[k].label,values[k]])),
     'Encoding size (proved)':values.bits+' per representation at fixed depth'};
 }
 if (research(j)) {
   const id = modelIds[j];
   const record = task && modelRows[id].cells[task];
   const v = specVariant(record?.research ? claimVariants[record.ids[0]][0] : id);
   const {values} = specification(v.base,v);
   const keys = ['input','depth','heads','pe','mask','score','data','exact','sum','roundAt','padding','budget','read','decoder'];
   return Object.fromEntries(keys.map(k=>[evidence.fieldDictionary[k].label,values[k]]));
 }
 if (column(j)) return recurrentFields(modelIds[j]);
 if(j>=10){
 const common={'Input':'n Boolean tokens (k = 1 for the decision comparison)','Feedback':'0 generated steps','Attention':'All keys · normalized general binary scores','Number format':'Signed-magnitude states; exact aligned integer addition before truncation'};
 if(j===12)return {...common,'Precision':'O(log(n + |a(n)| + 2)) bits per complete token state','Model':'Polynomial binary advice · general similarity','Advice':'a(n) depends on length and circuit family; |a(n)| ≤ Q(n) for a fixed polynomial Q','Circuit hypothesis':'Single output; polynomial size; depth ≤ fixed D; no duplicate incoming source per gate (GraphEdges)','Transformer depth':'2(D + 2) layers','Local operations':'Fixed logarithmic-space machines in the total token length','Readout':'Final-token Boolean classification'};
 return {...common,'Precision':'w(n) = O(log n) bits per complete token state','Width hypothesis':j===10?'Eventually w(n) ≤ c⌊log₂ n⌋':'s(n) = a⌊log₂ n⌋ + b; w(n) = 2(s(n)+1)','Local maps':j===10?'May depend on input length':'Fixed space-bounded transducers · LocalBanks.Computes','Depth / heads':j===10?'Bounded independently of n':'Fixed list of head counts across layers','Circuit family':j===10?'Nonuniform TC⁰':'L-uniform TC⁰ (stronger than the row upper bound)','Readout':'Designated state bit, with a fixed empty-input answer'};
 }

 const lk=j<4,bits=precision(j),loop=j>=8,latent=j===6||j===7;
 const common={'Input / decision':'n original bits · deterministic final Boolean answer','Depth':'O(1) layers per block'};
 if(lk)return {...common,'Width':'d(n) = c log n','Heads':'O(1)','Scalar precision':bits+' total bits; 2p bits in the source format','Exact width rule':'p(n) = '+(j<2?'c':'c log n')+' fractional bits; c fixed per family','Padding':j%2?'B(n) = nᶜ; union over fixed c':'B(n) = 0','Feedback / repeats':'0 generated tokens · 0 block repeats','Attention / mask':'Softmax · causal or full visibility','Position encoding':'Length-indexed vectors, added or concatenated','Arithmetic':'Fixed point · nearest rounding · saturating overflow · sum left to right, rounding each addition'};
 return {...common,'Width':'d(n) = O(nᵃ), union over fixed a','Heads':'Polynomially many permitted within polynomial model width','Scalar precision':bits+' per coordinate; signed mantissa model (App. B.1)','Sequential budget':loop?'R(n) = '+stepBound()+' block applications':'T(n) = '+stepBound()+' appended items','Feedback':loop?'0 appended items · shared block acts on all n states':latent?'One d(n)-coordinate hidden vector per step':'One token per step from a fixed finite vocabulary, deterministic argmax','History':loop?'Previous length-n state sequence':'Original prefix and all appended items','Mask':loop?'Full attention within each repetition (Def. A.4)':'Causal attention (Defs. A.2–A.3)','Position inputs':loop?'Word embeddings at initialization (Eq. 8)':'Word and position embeddings per Appendix A','Arithmetic':'Nearest representable scalar; iterative rounding of sums (Defs. B.1–B.3)','Readout':'Final projected decision token'};
}

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function link(label, href) {
  const node = element('a', label);
  node.href = href;
  return node;
}

function modelName(j) {
  if (j===fixedWeighted) return specName(specVariant('weighted-fixed'));
  if (logDepthSoftmax(j)) return 'Causal softmax · O(log n) depth · ' + choice(j);
  if (j===softmaxParity) return modelRows['fl-cc'].name;
  if (j===guhat) return modelRows['track-guhat'].name+' (GUHAT)';
  if (j===dyadic) return 'Full attention · Average-hard (saturated) · dyadic floats';
  if (research(j)) return modelRows[modelIds[j]].name;
  if (column(j)) return modelRows[modelIds[j]].name;
  const group = j >= 10 ? 'Full attention · Normalized weighted sum' : groups[Math.floor(j / 2)];
  const bits = j < 4 ? ' · Precision: ' + precision(j) : '';
  return group + bits + ' · ' + choice(j) + (iterative(j) ? ' · ' + stepBound() + (j >= 8 ? ' repeats' : ' steps') : '');
}

function sources(j, result) {
  const links = result.refs.map(([name, href]) => link(name, href));
  if (j===fixedWeighted) return [...links,
    link('Model card','index.html#map=circuits&panel=variant&item=weighted-fixed'),
    link('Paper 01 · checked simulation','papers.html#paper=01&item=corollary-1-1')];
  if (logDepthSoftmax(j)) return [...links,link('Liu et al. · logarithmic-precision model card','index.html#map=trajectories&panel=variant&item=liu-all')];
  if (j===softmaxParity) return [...links,
    link('Model card','index.html#map=formal&panel=variant&item=fl-cc'),
    link('Odd PARITY · word recognition','index.html#map=formal&row=fl-cc&column=oddParity&panel=cell')];
  if (j===guhat) return [...links,
    link('Model card','index.html#map=tracking&panel=variant&item=track-guhat'),
    link('All paper 15 findings on this page','#paper-15')];
  if (j===dyadic) {
    const witness=task==='majority' && output==='final', row=witness?modelRows['fl-majority']:modelRows.dyadic;
    links.push(link('Model card','index.html#map='+row.map+'&panel=variant&item='+(witness?'fl-majority':'dyadic')),
      link(witness?'MAJORITY evidence':'TC⁰ upper-bound evidence','index.html#map='+row.map+'&row='+(witness?'fl-majority&column=majority':'dyadic&column=tc')+'&panel=cell'),
      link('Paper 13 · local PDF',paper13.pdf));
    return links;
  }
  if (research(j)) {
    const id = modelIds[j], claim = task && modelRows[id].cells[task]?.ids[0];
    const ownProof = task && modelRows[id].cells[task]?.research;
    const variant = ownProof ? claimVariants[claim][0] : id;
    links.push(link('Exact model card','index.html#map=tracking&panel=variant&item='+variant));
    if (output === 'prefix' && modelRows[id].prefixCells[task]?.record) {
      links.push(link('Configure transformer', '../../'+globalThis.atlasCatalog.results[modelRows[id].prefixCells[task].record].configure));
    }
    if (ownProof) {
      links.push(link('Research record and supporting Lean declarations','index.html#map=tracking&panel=claim&item='+claim));
      if (task === 'a5' || task === 's5') links.push(link('Compare the fixed-depth circuit bound',
        '#'+selectionParams(direction,task,'nonuniform',output,level,budget)));
      if (task === 'a4z5' && id !== 'track-orderless') {
        const other = id === 'track-indexed-one' ? 'track-indexed' : 'track-indexed-one';
        links.push(link(other === 'track-indexed' ? 'Compare the two-layer construction' : 'Compare the one-layer lower bound',
          '#'+selectionParams(direction,task,other,output,level,budget)));
        links.push(link('One-layer literature search','REFERENCES.md#one-indexed-layer'));
      }
      links.push(link('Exact prefix counter and local machine','index.html#map=attention&panel=claim&item=new-counter'));
    }
    return links;
  }
  if (column(j)) {
    links.push(link('Model card', 'index.html#map=tracking&panel=variant&item=' + specVariant(modelIds[j]).id));
    if (trackingIds.includes(task)) {
      const params = new URLSearchParams({map:'tracking', predicate:task, row:modelIds[j], column:task, output, panel:'cell'});
      links.push(link('Tracking evidence for this setting', 'index.html#' + params));
    }
    return links;
  }
  if (j >= 10) {
    if (task && (j===10 || j===11) && researchTaskClaims[task]) {
      links.push(link('New Lean construction · indexed general-similarity heads',
        '#'+selectionParams(direction,task,'track-indexed',output,level,budget)));
    }
    const id = ['corollary-1-1', 'corollary-2-1', 'corollary-3-2'][j - 10];
    links.push(link('Paper audit · assumptions and Lean evidence', 'papers.html#paper=01&item=' + id));
    links.push(link('Pinned paper PDF', papers['01'].pdf));
  } else {
    links.push(link('Model definition', j < 4 ? book.lk + '#S3' : book.xs + '#A1'));
    if (j >= 4) links.push(link('Precision and arithmetic', book.xs + '#A2.SS1'));
  }
  // The padded and unadvised model cards do not describe the no-pause or advised variants.
  if (![0, 2, 12].includes(j)) {
    links.push(link('Model card', 'index.html#map=circuits&panel=variant&item=' + modelIds[j] + (iterative(j) && budget === 2 ? '-log2' : '')));
  }
  return links;
}

// Decision-class bounds are applied to a task only with an explicit encoding and readout.
function majorityAnswer(j) {
  if(output==='prefix')return {kind:'missing',tag:'Gap',refs:[majoritySource,paper13Record],
    why:j===dyadic
      ? 'The cited head assigns the same score to every token and reads the whole word. This cell asks for one run to return the majority decision of each prefix at its own position.'
      : 'This cell requires the strict-majority decision for each prefix from a single run. No matching construction is indexed for this configuration.'};
  if(j===dyadic) return {kind:'covers',tag:'Lean',proof:paper13.audit.declarations.one_head_strict_majority,refs:[majoritySource,
    src('Paper 13 · checked majority head','papers.html#paper=13&item=majority'),paper13Record],
    why:'A fixed layer embeds 0 and 1 as one-hot vectors. Its single head gives every position the same score, so the two counts share a positive scale factor. The first position accepts exactly when the scaled count of ones exceeds that of zeros.'};
  const lower=answer(1,j,'lower');
  if(['equal','covers'].includes(lower.kind))return {kind:'covers',tag:lower.proof?'Lean → derived':'Lit → derived',proof:lower.proof,
    refs:[...lower.refs,majoritySource],why:'Strict majority has a single unweighted threshold gate at each input length. Apply the indexed TC⁰ lower inclusion to that family and use its Boolean decision readout. '+lower.why};
  const upper=answer(0,j,'upper');
  if(['equal','covers'].includes(upper.kind))return {kind:'fails',tag:'Lit → derived',refs:[...upper.refs,majoritySource],
    why:'Every language of this model lies in nonuniform AC⁰. Strict binary MAJORITY is outside AC⁰, as used in the paper 13 proposition.'};
  return {kind:'missing',tag:'Gap',refs:lower.refs,why:'No strict-MAJORITY decision result is indexed for this configuration. Paper 13 uses a different model.'};
}
function taskAnswer(id, j) {
  if(j===fixedWeighted && id==='xor') return {kind:'missing',tag:'Gap',
    refs:[...researchRefs,src('Logarithmic-precision tracker · precision budget','../../lean/Research/PrefixCounting.lean#L139')],
    why:'The checked tracker stores a binary position and uses a growing bit budget to recover the prefix count. Its construction does not fit a fixed whole-state budget at all lengths. PARITY belongs to TC⁰, so the evaluation upper bound leaves this '+(output==='prefix'?'all-prefix':'final-output')+' question unsettled.'};
  if(j===fixedSoftmax) return fixedSoftmaxGap;
  if(j===liu){
    if(trackingTasks[id].decision) return {kind:'missing',tag:'Gap',refs:liuRefs,
      why:'Strict MAJORITY over arbitrary lengths requires an unbounded count difference. The finite-automaton simulation does not settle this task.'};
    return {kind:'covers',tag:'Lit → derived',refs:liuRefs,
      why:'Use the elements of '+taskName(id)+' as automaton states. Start at the identity. Each token updates the state by multiplying on the right by that element. Theorem 1 returns the state after every token in one run. '+
        (output==='prefix'?'These states are exactly the requested prefix products in order.':'Read the last state to obtain the final product.')+
        ' The theorem covers n ≥ 1. At n = 0 the atlas uses the empty-product convention.'};
  }
  if(j===softmaxParity){
    if(id==='xor' && output==='final') return {kind:'covers',tag:'Lit',claimId:'cc-parity',refs:softmaxRefs,
      why:evidence.claims['cc-parity'].statement+' The CLS sigmoid exceeds ½ exactly when the number of ones is odd, giving the final XOR bit. The proof uses exact real arithmetic.'};
    return {kind:'missing',tag:'Gap',refs:softmaxRefs,why:id==='xor'
      ? 'The theorem gives one CLS decision for the whole word. The prefix question requires a parity bit at every data position in one run.'
      : 'Paper 47 constructs a whole-word binary PARITY recognizer. A proof for the selected task and readout under these assumptions remains to be indexed.'};
  }
  if(j===guhat){
    if(id==='majority') return {kind:'fails',tag:'Lit → derived',refs:hafRefs('Corollary 2 · weak MAJORITY exclusion',489),
      why:'Swap the two input symbols and complement a strict-majority decision to decide weak majority. Corollary 2 excludes weak majority in GUHAT.'+
        (output==='prefix'?' The AC⁰ simulation computes every position. Selecting the final data position from an all-prefix run would decide strict majority.':'')};
    const variant=modelRows['track-guhat'];
    const cell=(output==='prefix'?variant.prefixCells:variant.cells)[id];
    return {kind:'fails',tag:'Lit → derived',refs:hafRefs('Corollary 2 · even Hamming weight',489),why:cell.steps.join(' ')};
  }
  if(id==='majority')return majorityAnswer(j);
  if(j===dyadic) {
    const refs=[dyadicBoundSource,paper13Record];
    if(id==='a5'||id==='s5')return {kind:'depends',tag:'Lit → derived',condition:'if TC⁰ ≠ NC¹',
      refs:[...refs,src('Barrington · fixed-group word problem','https://people.cs.umass.edu/~barring/publications/bwbp.pdf')],
      why:'The simulation computes the final representations. Testing a decoded product against the identity, at the last position for prefix products, would decide the fixed group’s NC¹-complete word problem in nonuniform TC⁰.'};
    return {kind:'missing',tag:'Gap',refs,why:'The dyadic simulation gives a circuit upper bound. Neither that simulation nor the strict-majority construction supplies this group-product readout.'};
  }
  if (id === 'xor' && (j === 10 || j === 11 || ['track-indexed','track-indexed-one'].includes(modelIds[j]))) {
    const prefix = output === 'prefix';
    const proofs = evidence.researchProofs;
    const proof = prefix ? proofs.uniform_prefix_parity : proofs.uniform_decision_parity;
    return {kind:'covers',tag:'Lean · new',proof,paritySimulation:true,
      why:'One advice-free layer takes one bit per token, a binary position and one rounded inclusive counting head. The decoder reads the count modulo two. '+
        (prefix ? 'The generated circuit exposes one parity bit per position in the same run.' : 'The generated decision circuit ends at the last token’s parity bit. On empty input it emits a two-gate circuit for false.'),
      refs:[...researchRefs,src('Global proof map · PARITY','../proof-map/index.html#result='+(prefix?'uniform-prefix':'uniform-decision')),src('Exact PARITY variant','index.html#map=tracking&panel=variant&item=indexed-xor'),
        src('Agreement with the original tracker',proofs.agrees_with_tracker.href),
        src('Fixed local lookup programs',proofs.local_programs.href)]};
  }
  if (research(j)) {
    const row = modelRows[modelIds[j]];
    const cell = (output === 'prefix' ? row.prefixCells : row.cells)[id];
    if (cell?.condition) {
      const general = taskAnswer(id,modelIds.indexOf('nonuniform'));
      return {...general, why:'These indexed prefix heads use a fixed number of O(log n)-bit fields. Each head counts selected positions and selected true payloads with parallel threshold gates. A lookup on those two counts gives its rounded output. The pointwise maps on O(log n) bits also have polynomial-size lookup circuits. Composing at most two layers preserves constant depth. '+general.why};
    }
    if (!cell) return {kind:'missing',tag:'Gap',refs:researchRefs,why:'No local result for this task and output mode is indexed for this precise embedding. See the neighboring position setting.'};
    const negative = cell.kind==='no-lean', prefix = output==='prefix';
    const impossibility = {
      'new-nope':['no_final_product','no_prefix_product'],
      'new-a4-one':['one_layer_final_impossible','one_layer_prefix_impossible'],
      'new-a5-one':['A5_final_impossible','A5_prefix_impossible'],
      'new-s5-one':['S5_final_impossible','S5_prefix_impossible']
    };
    const names = negative ? impossibility[cell.ids[0]] : {
      xor:['network_final_parity','network_parity'],z60:['network_final_z60','network_z60'],a4z5:['network_final_A4Z5','network_A4Z5']
    }[id];
    const claim = evidence.claims[cell.ids[0]];
    return {kind:negative?'fails':'covers',tag:'Lean · new',record:cell.record,proof:evidence.researchProofs[names[Number(prefix)]],
      why:claim.statement+' '+claim.audit,refs:researchRefs};
  }
  if (column(j)) return recurrentTracking(modelIds[j], id, output);
  const prefix = output === 'prefix';
  const hard = id === 'a5' || id === 's5';
  const refs = [src('State tracking · paper 04, §§3 and 6', 'https://arxiv.org/abs/2404.08819v2')];
  if (hard) refs.push(src('Barrington · fixed-group identity problem', 'https://people.cs.umass.edu/~barring/publications/bwbp.pdf'));
  function fromBound(i, mode) {
    const bound = answer(i, j, mode);
    refs.push(...bound.refs);
    return bound.proof;
  }
  const result = (kind, why, proof, condition) => ({
    kind, why, refs, proof, condition,
    tag: kind === 'missing' ? 'Gap' : proof ? 'Lean → derived' : 'Lit → derived'
  });
  if (prefix && j >= 4 && j <= 7) {
    const discrete = j <= 5;
    refs.push(src(discrete ? 'Discrete output suffix · Definition A.2' : 'Latent output suffix · Definition A.3',
      book.xs + (discrete ? '#A1.Thmtheorem2' : '#A1.Thmtheorem3')));
    return result('fails','The source returns a suffix of the append-only sequence. Set its output length to n for all prefixes in one run. At a sufficiently large length the fixed iteration count T(n) is below n−1. The second returned position is then original position T(n)+2. '+
      (discrete ? 'It contains the original token.' : 'Its stored input embedding depends only on that token and position, and OUT decodes it pointwise.')+
      ' Compare the all-identity input with the same word starting with a nonidentity element. That returned position is identical on the two runs, but their second prefix products differ. This uses the native suffix readout and the fixed per-length step count.');
  }
  if (j === 5 && !hard && !prefix) {
    const build = tokenRealization(j);
    refs.push(...build.refs);
    return result('covers',build.why+' For this fixed solvable group the product has TC⁰ circuits. Encode each token by its fixed-size symbol bits. The same heads copy each bit, and the feedforward layers compute one indicator per possible product. Project those indicators to the fixed output vocabulary. This emits one exact product label.');
  }
  if (j === 4) {
    const sim = fixedTokenSimulation();
    refs.push(...sim.refs,fixedTokenParityRefs());
    return result('fails',sim.exclusion+' Restrict group inputs to the identity and a fixed element of order two. The final label then gives PARITY.'+
      (prefix ? ' An all-prefix tracker also returns that last label.' : ''));
  }
  if (j < 2) {
    fromBound(0, 'upper');
    refs.push(src('Binary PARITY lower bound', book.fss));
    return result('fails', 'The fixed-precision simulation is in AC⁰. Restrict tokens to the identity and an element of order two. The final label then encodes binary PARITY, which is outside AC⁰.' +
      (prefix ? ' Reading the last prefix label in the simulated run gives the same contradiction.' : ''));
  }
  if (hard && (j === 2 || j === 3 || j === 5 && budget === 1 || j === 10 || j === 11 || j === fixedWeighted)) {
    const proof = fromBound(1, 'upper');
    return result('depends', 'Encode each fixed-group symbol in a constant number of bits. Its embedding is a lookup on that fixed alphabet, and the cited TC⁰ simulation computes the selected output. Compare the fixed-size label to the identity in constant depth. The resulting decision circuit would solve an NC¹-complete language under AC⁰ reductions.' +
      (prefix ? ' Taking the last label of a prefix tracker recovers the final product.' : '') +
      ' This excludes such a tracker if nonuniform TC⁰ ≠ NC¹.', proof, 'if TC⁰ ≠ NC¹');
  }
  if ((j === 7 && !prefix) || j === 9) {
    refs.push(src('Xu–Sato · Theorem 3.6 and Assumptions 3.3–3.4', book.xs + '#S3.SS2'));
    refs.push(src(j === 9 ? 'Loop output at each position · Eq. 73–74' : 'Latent output symbol · Eq. 78–79',
      book.xs + (j === 9 ? '#A2.SS5' : '#A2.SS6')));
    return result('covers', 'Build a balanced tree of ordered pairwise group multiplications. Each node is a fixed lookup table on two one-hot symbols, implementable by a constant-size feedforward network. ' +
      (prefix ? 'Build one tree for each prefix in the same DAG. It has O(n²) nodes and O(log n) depth. In the loop construction, position i selects output node i and decodes its one-hot label in the final iteration.' :
        'The graph has O(n) nodes, O(log n) depth and one output symbol. The log-precision DAG construction computes that symbol in O(log n) iterations at polynomial width.') + (budget === 2 ? ' The logarithmic iteration count fits the selected squared-log budget.' : ''));
  }
  if (id === 'xor' && !prefix && (j === 3 || j === 6 || j === 8 || j === 12)) {
    const proof = fromBound(j === 12 || j === 3 ? 1 : 3, 'lower');
    return result('covers', 'Test each Hamming-weight threshold, isolate each odd weight, and OR the indicators. This gives polynomial-size, constant-depth simple threshold DAGs for XOR. The cited lower inclusion realizes their Boolean output as the final product bit.', proof);
  }
  refs.push(...answer(1, j, 'upper').refs);
  if (hard && j === 5 && budget === 2)
    return result('missing','At O((log n)²) discrete steps Lemma 3.13 gives a TC¹ decision upper bound. The NC¹-complete identity test already lies in TC¹. A matching model construction or exclusion for the requested product readout remains to be indexed.');
  return result('missing', prefix ?
    'A matching construction must produce every prefix label in one run at this budget. Parallel copies of a final-product circuit establish a circuit bound, but do not supply a per-position model readout.' :
    'A matching construction must consume one token per group element and return the product label at all lengths. The indexed decision-class evidence alone does not establish this readout for this configuration.');
}

function taskFields(j) {
  const attrs = fields(j,task);
  if(task==='majority')return {...attrs,'Task input':'Nonempty binary word, one token per bit',
    'Required readout':output==='prefix'?'One majority decision at each position in a single run':'One whole-word membership decision'};
  delete attrs.Input;
  delete attrs['Input / decision'];
  attrs.Input = 'n group elements · one token per element · fixed finite alphabet';
  attrs['Required readout'] = output === 'prefix' ? 'n group labels in one run, in input order' : 'one final group label';
  if (attrs.Readout) {
    attrs['Base model readout'] = attrs.Readout;
    delete attrs.Readout;
  }
  if (j >= 4 && j <= 7) attrs['Base model readout'] = j <= 5
    ? 'Last m tokens of the input plus appended tokens (Definition A.2)'
    : 'Last m pointwise-decoded entries of the original embeddings plus appended vectors (Definition A.3)';
  if (j === 9) attrs['Position inputs'] = 'Theorem 3.6 construction: position and designated output-node indicators (Eq. 65)';
  return attrs;
}

// Scope belongs to the mathematical claim, independently of its evidence badge.
function modelScope(id) {
  if (id==='liu-all' || id==='softmax-log-depth-fixed') return {label:'Nonuniform model',text:'A separate network may be chosen for each task and input length. The same network handles every word of that length.'};
  if (id === 'fl-cc') return {label:'Fixed model',text:'One encoder works at every input length. The positional encoding uses the zero-based index i and marked length N = n + 1, including CLS.'};
  if (id === 'track-guhat') return {label:'Fixed model',text:'One recognizer for all lengths, with fixed depth, head count and functions. The input function receives the token, position and marked length.'};
  if (id === 'dyadic') return {label:'Fixed model',text:'The depth, heads and size-preserving functions are fixed per recognizer. The circuit simulation is nonuniform.'};
  if (id === 'track-indexed-one') return {label:'Length-indexed allowed',text:'The head budget is independent of length. The score, Boolean payload, arithmetic format and pointwise decoder can be chosen for each length.'};
  if (id === 'track-indexed') return {label:'Fixed construction',text:'The score, layer recipe and head counts are independent of input length. The signed field format grows with length.'};
  if (id === 'track-orderless') return {label:'Any parameters',text:'The obstruction allows arbitrary length-specific parameters shared across positions.'};
  if (id === 'polynomial-advice') return {
    label:'Length advice', text:'The transformer is fixed for the depth bound. Its polynomial-length advice string may be chosen separately at each input length.'
  };
  if (id === 'effective') return {
    label:'Fixed transducers', text:'The precision rule, architecture and local transducers are fixed across input lengths.'
  };
  if (Object.hasOwn(recurrentColumns, id)) return {
    label:'Fixed model', text:'The model parameters are fixed across input lengths. For a group-product construction, the model may depend on the chosen finite group.'
  };
  return {
    label:'Nonuniform model', text:'The theorem variant permits a separate model or local maps at each input length. It imposes no algorithm for generating those choices.'
  };
}

function uniformity(id, isTask, result) {
  const model = modelScope(id);
  const fields = {'Model across lengths':model.text};
  let label = model.label;
  if (!isTask) {
    fields['Circuit class in this row'] = 'Nonuniform. A polynomial-size circuit may be chosen separately for each length, without a generator.';
    label = id === 'polynomial-advice' ? 'Nonuniform · advice' : 'Nonuniform class';
  }
  // These premises concern evaluation. A gap supplies no solution or simulation for the queried result.
  const logspaceSim = (id === 'effective' && result.proof) ||
    (['track-s4','track-s6'].includes(id) && result.kind !== 'missing');
  if (result.paritySimulation) {
    fields['Circuit simulation used'] = 'One fixed generator reads the length in unary and emits a polynomial-size threshold circuit of depth ≤ 52 in O(log(n + 2)) work space. This guarantee applies to the indexed PARITY construction.';
    label = 'L-uniform sim.';
  } else if (logspaceSim) {
    fields['Circuit simulation used'] = 'L-uniform TC⁰. One machine given the length in unary generates the evaluation circuit using O(log n) work space.';
    fields['Use in this cell'] = isTask
      ? 'The exclusion uses this simulation and the displayed nonuniform class-separation hypothesis.'
      : 'The row uses the nonuniform consequence of the evaluation theorem. Its stronger generator guarantee concerns the simulated output ports.';
    label = 'L-uniform sim.';
  }
  return {label, fields};
}

function taskName(id) {
  return trackingTasks[id].name;
}
function taskContract(id) {
  if(id==='majority')return output==='prefix'?'Every prefix in one run':'Final decision';
  return output==='prefix'?'Every prefix in one run':'Final product';
}
function showDetail() {
  const result = task ? taskAnswer(task, model) : answer(row, model);
  const title = (task ? taskName(task) : rows[row]) + ' × ' + modelName(model);
  detail.querySelector('h2').textContent = title;
  detail.querySelector('.status').textContent =
    (task ? taskContract(task) : direction === 'lower' ? 'Lower bound' : 'Upper bound') + ' · ' + (result.condition ? '✕' : labels[result.kind]) + ' ' + boundLabel(result) + (result.condition ? ' · '+premiseText(result.condition) : '');
  detail.querySelector('.both').replaceChildren(...(task ? [] : ['lower', 'upper']).map(mode => {
    const other = answer(row, model, mode);
    const inclusion = mode === 'lower' ? rows[row] + ' ⊆ model' : 'model ⊆ ' + rows[row];
    const params = selectionParams(mode, classIds[row], modelIds[model], output, level, budget);
    return link(inclusion + '  ' + labels[other.kind] + ' ' + boundLabel(other), '#' + params);
  }));
  detail.querySelector('.argument').textContent = result.why;
  const match=Object.entries(globalThis.atlasCatalog?.results || {}).find(([,r])=>
    result.proof && r.declaration?.split('.').pop()===result.proof.name && !result.tag.includes('derived'));
  const associated=(result.record && [result.record, globalThis.atlasCatalog.results[result.record]]) || match || (result.claimId && registeredLinks([result.claimId]).map(id=>[id,globalThis.atlasCatalog.results[id]])[0]);
  if(associated){
    detail.querySelector('.argument').append(' ',link(associated[1].title+' · '+associated[1].verification,'../../result-'+associated[0]+'.html'));
    if(associated[1].configure) detail.querySelector('.argument').append(' ',link('Explore this result’s setup','../../'+associated[1].configure));
  }else if(['atlas','literature'].includes(boundsEvidence(result))){
    detail.querySelector('.argument').append(' · Lean declaration checked · Setup check pending');
  }
  const legacyConfig=globalThis.atlasCatalog?.legacyConfigurations?.[result.claimId];
  if (!associated && legacyConfig) detail.querySelector('.argument').append(' ',link('Explore this result’s setup','../../'+legacyConfig));
  const mapKey=boundResultId(modelIds[model],task?'lower':direction,task || classIds[row],task && output,iterative(model)?budget:1);
  const mapRecord=globalThis.atlasCatalog?.mapConfigurations?.[mapKey];
  if(mapRecord && mapRecord!==associated?.[0])
    detail.querySelector('.argument').append(' ',link('Explore this bound','../../configure.html?result='+encodeURIComponent(mapRecord)));
  detail.querySelector('#guhat-encoding').hidden = model !== guhat;
  const scope = uniformity(modelIds[model], Boolean(task), result);
  if (!task) {
    const gate = {nc:'bounded-fan-in Boolean gates', ac:'unbounded-fan-in AND/OR and NOT', tc:'unbounded-fan-in threshold gates'};
    const id = classIds[row], depth = ['O(1)', 'O(log n)', 'O((log n)²)'][Number(id.at(-1))];
    scope.fields['Target circuit depth and gates'] = depth + ' depth · ' + gate[id.slice(0,2)];
  }
  const assumptions = {...scope.fields, ...(task ? taskFields(model) : fields(model))};
  const maskField=evidence.fieldDictionary.mask.label;
  const selectedVariant=specVariant(modelIds[model]);
  if(!column(model)) assumptions.Architecture=(selectedVariant && specification(selectedVariant.base,selectedVariant).architecture || evidence.transformerArchitectures.pending).text;
  const rawMask=assumptions[maskField] || (selectedVariant && specification(selectedVariant.base,selectedVariant).values.mask);
  if(rawMask && rawMask!==unindexed && rawMask!==inapplicable) assumptions[maskField]=AtlasMasks.indexed(rawMask);
  else if(assumptions['Attention / mask']==='Softmax · causal or full visibility')
    assumptions[maskField]=AtlasMasks.indexed('causal or full visibility');
  else if(model===fixedSoftmax) assumptions[maskField]=AtlasMasks.describe(AtlasMasks.causal);
  else if(modelIds[model]==='polynomial-advice') assumptions[maskField]=AtlasMasks.describe(AtlasMasks.full);
  const attrs = Object.entries(assumptions).map(([key, value]) => {
    const pair = element('div');
    pair.append(element('dt', key), element('dd', value));
    return pair;
  });
  detail.querySelector('dl').replaceChildren(...attrs);
  detail.querySelector('.refs').replaceChildren(...sources(model, result));

  const examples = detail.querySelector('.task-example');
  examples.replaceChildren();
  if (task) {
    const t = trackingTasks[task];
    const qs = new URLSearchParams({map:'tracking', predicate:task, output, panel:'task', item:task});
    const emptyInput = t.decision
      ? 'The indexed construction is for nonempty words. At length zero there are no prefix decisions.'
      : 'At length zero the final product is ' + t.identity + ' and the prefix list is empty.';
    examples.append(element('h3','Task and complexity'), element('p',t.definition), element('p',t.bound + ' · ' + t.complexity),
      element('p',t.input.join(' · ') + ' → ' + (output === 'prefix' ? t.prefixes.join(' · ') : t.prefixes.at(-1)) + '. ' + emptyInput),
      link('Worked example and cross-architecture evidence', 'index.html#' + qs));
    if (task === 's5' || task === 'a5') examples.append(element('p','Equivalently, multiply permutation matrices in input order. The dimension and group are fixed for all sequence lengths.'));
  }
  const proof = result.proof;
  const local = detail.querySelector('.local'), preview = detail.querySelector('.proof');
  preview.replaceChildren();
  if (proof) {
    const label = result.tag.includes('derived') ? 'Checked premise' : 'Lean proof';
    local.replaceChildren(label + ' · ', link(proof.name, proof.href));
    const disclosure = element('details');
    disclosure.append(element('summary', 'Read ' + proof.name), element('pre', proof.body));
    preview.append(disclosure);
  } else {
    local.textContent = result.kind === 'missing' ? 'No matching Lean proof indexed.' : 'No local Lean proof indexed for this result.';
  }
}

// The site builder indexes precisely the answers and bookmarks produced here.
if (!root) {
  const entries=[];
  function add(result,j,target,title) {
    const isTask=sequenceTaskIds.includes(target);
    const id=modelIds[j];
    const gridCell=isTask && research(j) && modelRows[id].cells[target];
    const setup=gridCell?.research ? claimVariants[gridCell.ids[0]][0] :
      j===dyadic && target==='majority' && output==='final' ? 'fl-majority' : id+(iterative(j) && budget===2?'-log2':'');
    const variant=specVariant(setup);
    const evidence=boundsEvidence(result);
    const explorer=['atlas','literature','derived','awaiting','pending'].includes(evidence) && {
      id:boundResultId(id,direction,target,isTask && output,budget), setup:variant?.id || setup,
      predicate:target, output:isTask && output, description:result.why, record:result.record,
      answer:{covers:'Construction or inclusion',equal:'Equality',fails:'Exclusion',depends:'Conditional'}[result.kind],
      template:variant?undefined:{title:modelName(j),values:fields(j)}
    };
    entries.push({explorer,title:title+' · '+modelName(j),kind:'Architecture bound',
      evidence:boundsEvidence(result), condition:result.condition,
      conditional:result.kind==='depends', keywords:[target,modelIds[j],result.why,
        result.proof?.name,...result.refs.map(([name])=>name)].filter(Boolean).join(' '),
      url:'docs/expressivity/architectures.html#'+selectionParams(direction,target,modelIds[j],output,2,budget)});
  }
  for (const j of configs) {
    for (budget of iterative(j)?[1,2]:[1]) {
      output='final';
      for (direction of ['lower','upper'])
        classIds.forEach((key,i)=>add(answer(i,j),j,key,rows[i]+' · '+direction+' bound'));
      direction='lower';
      for (output of ['final','prefix'])
        for (const key of sequenceTaskIds) add(taskAnswer(key,j),j,key,taskName(key)+' · '+output);
    }
  }
  return entries;
}
const choices = root.querySelector('#proof-choices');
// Keep focused cells clear of the pinned labels when the heading text wraps.
const scrollRegion = root.querySelector('.scroll');
const table = choices.closest('table');
const axisCorner = table.tHead.querySelector('.axis');
// Give both hard-attention columns room for their precision and encoding bounds.
for (const familyHeading of table.tHead.rows[0].cells) {
  const group = element('colgroup');
  if (familyHeading.id === 'full-attention') {
    const weighted = element('col');
    weighted.span = table.tHead.querySelector('#weighted-sum').colSpan;
    const causalSoftmax = element('col');
    causalSoftmax.span = table.tHead.querySelector('#softmax-log-depth').colSpan;
    group.append(element('col'), weighted, element('col'), causalSoftmax, element('col', undefined, 'encoding-width'), element('col', undefined, 'encoding-width'));
  } else {
    group.span = familyHeading.colSpan;
  }
  table.insertBefore(group, table.tHead);
}
new ResizeObserver(() => {
  const {height, width} = axisCorner.getBoundingClientRect();
  scrollRegion.style.setProperty('--heading-height', (height + 4) + 'px');
  scrollRegion.style.setProperty('--axis-width', (width + 4) + 'px');
}).observe(axisCorner);
for (const j of configs) {
  const heading = element('th', choice(j), 'choice');
  if (j===fixedWeighted || logDepthSoftmax(j) || j===softmaxParity || j===guhat || j===dyadic || research(j) || (j>=10 && j<=12)) {
    const subgroup = j===fixedWeighted ? 'weighted-sum-fixed' : logDepthSoftmax(j) ? 'softmax-log-depth' : j===softmaxParity ? 'softmax-real' : j===guhat ? 'unique-hard' : j===dyadic ? 'average-hard' : 'weighted-sum';
    heading.setAttribute('headers', 'full-attention ' + subgroup);
  }
  heading.scope = 'col';
  heading.dataset.modelHeading = modelIds[j];
  choices.append(heading);
}
const body = root.querySelector('#class-rows');
const tasksBody = root.querySelector('#task-rows');
tasksBody.querySelector('.task-divider').colSpan = configs.length + 1;
function addRow(section, id, label) {
  const tr = section.insertRow(), heading = element('th', label, 'rname');
  tr.dataset.row = id;
  heading.scope = 'row';
  tr.append(heading);
  for (const j of configs) {
    const button = element('button');
    button.type = 'button';
    button.dataset.target = id;
    button.dataset.model = modelIds[j];
    const td = tr.insertCell();
    if (j < 10 && j % 2 === 0) td.className = 'cut';
    td.append(button);
  }
}
for (let i = rows.length - 1; i >= 0; i--) addRow(body, classIds[i], rows[i]);
const taskNames = {xor:'PARITY', z60:'ℤ₆₀', a4z5:'A₄ × ℤ₅', a5:'A₅', s5:'S₅', majority:trackingTasks.majority.name};
for (const id of sequenceTaskIds) addRow(tasksBody, id, taskNames[id]);

function restore() {
  const params = new URLSearchParams(location.hash.slice(1));
  if (visitLegacyMap(params) || renderedHash === location.hash) return;
  renderedHash = location.hash;
  direction = params.get('direction') === 'upper' ? 'upper' : 'lower';
  const target = params.get('target');
  task = sequenceTaskIds.includes(target) ? target : '';
  row = classIds.indexOf(target);
  const secondLevelTarget = row >= 0 && classIds[row].endsWith('2');
  level = params.get('level') === '1' && !secondLevelTarget ? 1 : 2;
  budget = params.get('budget') === '2' ? 2 : 1;
  root.querySelector('#circuit-level').value = String(level);
  root.querySelector('#reasoning-budget').value = String(budget);
  for (const tr of body.rows) tr.hidden = level === 1 && tr.dataset.row.endsWith('2');
  for (const node of root.querySelectorAll('[data-step-bound]')) node.textContent = stepBound();
  for (const heading of choices.cells) {
    const j = modelIds.indexOf(heading.dataset.modelHeading);
    heading.title = Object.entries(fields(j)).map(([k,v]) => k + ' · ' + v).join('\n');
  }
  output = params.get('output') === 'prefix' ? 'prefix' : 'final';
  tasksBody.querySelector('.task-divider').textContent = 'State tracking · ' + (output === 'prefix' ? 'every prefix output in one run' : 'exact final output');
  for (const b of root.querySelectorAll('[data-product]')) b.setAttribute('aria-pressed', String(b.dataset.product === output));
  model = modelIds.indexOf(params.get('model'));
  if (row < 0) row = 1;
  if (model < 0) model = 12;
  for (const b of root.querySelectorAll('[data-dir]')) b.setAttribute('aria-pressed', String(b.dataset.dir === direction));
  root.querySelector('.question').textContent = direction === 'lower'
    ? 'Can the model recognize every language in the row class?'
    : 'Does every language recognized by the model belong to the row class?';
  for (const button of root.querySelectorAll('tbody button')) {
    const i = classIds.indexOf(button.dataset.target), j = modelIds.indexOf(button.dataset.model);
    const id = button.dataset.target;
    const result = i < 0 ? taskAnswer(id, j) : answer(i, j);
    button.className = result.kind + (result.proof ? ' local-tag' : '');
    button.replaceChildren(result.condition ? '✕' : labels[result.kind], element('small', boundLabel(result)));
    if (result.condition) button.append(element('small', premiseText(result.condition)));
    const scope = uniformity(modelIds[j], i < 0, result);
    const badge = element('span', scope.label, 'uniformity');
    badge.title = Object.values(scope.fields).join(' ');
    button.append(badge);
    button.setAttribute('aria-pressed', String(id === (task || classIds[row]) && j === model));
    button.setAttribute('aria-label', [i < 0 ? taskContract(id) : direction + ' bound', i < 0 ? taskName(id) : rows[i], modelName(j), result.kind, boundLabel(result), premiseText(result.condition), scope.label].filter(Boolean).join(' · '));
  }
  showDetail();
}

function selectionParams(dir, target, selectedModel, product, maxLevel, exponent) {
  const params = new URLSearchParams({direction:dir, target, model:selectedModel});
  if (product === 'prefix' || sequenceTaskIds.includes(target)) params.set('output', product);
  if (maxLevel === 1) params.set('level','1');
  if (exponent === 2) params.set('budget','2');
  return params;
}

root.addEventListener('change', event => {
  if (!['circuit-level','reasoning-budget'].includes(event.target.id)) return;
  const nextLevel = Number(root.querySelector('#circuit-level').value);
  const nextBudget = Number(root.querySelector('#reasoning-budget').value);
  let target = task || classIds[row];
  if (!task && nextLevel === 1 && target.endsWith('2')) target = target.slice(0,2) + '1';
  location.hash = selectionParams(direction, target, modelIds[model], output, nextLevel, nextBudget);
  restore();
});

root.addEventListener('click', event => {
  const paperCell = event.target.closest('#paper-15 a[href^="#direction="]');
  if (paperCell && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
    event.preventDefault();
    location.hash = paperCell.hash;
    restore();
    root.querySelector('tbody button[aria-pressed="true"]').scrollIntoView({block:'nearest',inline:'nearest'});
    detail.querySelector('h2').focus();
    return;
  }
  const button = event.target.closest('button');
  if (!button) return;
  const target = button.dataset.target || task || (button.dataset.product ? 'xor' : classIds[row]);
  location.hash = selectionParams(button.dataset.dir || direction, target,
    button.dataset.model || modelIds[model], button.dataset.product || output, level, budget);
  restore();
  if (button.dataset.model) detail.scrollIntoView({block:'nearest'});
});
window.addEventListener('hashchange', restore);
restore();
}
if(typeof document!=='undefined') architectureBounds(document.getElementById('tf-lean-bounds'));
