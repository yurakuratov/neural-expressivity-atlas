// Coordinates select source-backed configurations. Unfilled entries have their own model card.
const archNames = {transformer:'Transformers', recurrent:'Recurrent networks', ssm:'State-space models'};
const site = (variant,label,cell) => ({variant,label,cell});
const uncharted = () => ({kind:'unknown'});
const chart = (title,question,fixed,axes,rows,columns,sites,relations=[]) =>
  ({title,question,fixed,axes,rows,columns,sites,relations});
const coordinate = (r,c) => r+'/'+c;

function sliceChart(key,title,question,scope,answers) {
  const s=slices[key], sites={};
  for(const [r] of s.rows) for(const [c] of s.cols){
    const point=coordinate(r,c), cell=s.cells[point] || uncharted();
    sites[point]=site(forSlice(s,r,c).id,answers[point] || '',cell);
  }
  return chart(title,question,s.fixed+' · '+scope,s.axes,s.rows,s.cols,sites);
}
const landscapes={
  mask:sliceChart('mask','Attention × mask','Can the model solve every finite soluble monoid word problem?',
    'One fixed-width model per monoid, effective log-precision arithmetic, identity decision.',{'avg/causal':'All soluble monoids'}),
  position:sliceChart('precision','Precision × position','Which settings recognize exactly FO-uniform TC⁰?',
    'Language recognition under the paper’s fixed rational architecture and datatype rules.',
    {'log/none':'= FO-uniform TC⁰','log/inverse':'= FO-uniform TC⁰','poly/none':'= FO-uniform TC⁰','poly/inverse':'= FO-uniform TC⁰'}),
  feedback:sliceChart('feedback','Feedback × budget','Are the recognized languages contained in deterministic logspace (L)?',
    'Uniform local computations · final vocabulary decision · n counts original tokens.',{'token/log':'Languages ⊆ L'}),
  decoder:sliceChart('decoder','Encoder × decoder','Can the network recognize aⁿbⁿ at every input length?',
    'One parameter setting for all lengths · saturation semantics of paper 14 · final-state threshold decoder.',
    {'qrnn/d1':'Cannot recognize','qrnn/d2':'Recognizes','lstm/d1':'Recognizes','lstm/d2':'Recognizes'})
};
landscapes.feedback.sites['vector/log'].incomplete=true;
for(const budget of ['linear','poly']) landscapes.feedback.sites['vector/'+budget].incomplete=true;

landscapes.pause=chart('Precision × padding','Which nonuniform Boolean decision functions can this family compute?',
  'London–Kanade · fixed depth and head count, logarithmic width · nonuniform parameters · softmax · either allowed mask · fixed-point arithmetic with saturation and rounding at each operation · Boolean decision.',
  ['Blank-token budget','Fixed-point precision'],[['poly','Polynomial pauses']],[['fixed','Constant'],['log','Logarithmic']],{
    'poly/fixed':site('pause-fixed-both','= nonuniform AC⁰',yes('pause-fixed')),
    'poly/log':site('pause-log-both','= nonuniform TC⁰',yes('pause-log'))
  },['parity']);
landscapes.iterations=chart('Mechanism × precision','Which nonuniform decision languages are expressible with O(log n) iterations?',
  'Xu–Sato · polynomial width · per-length deterministic families · fixed block depth · truncated binary arithmetic · Boolean decision. For loops the budget counts repetitions. For feedback it counts appended items.',
  ['Reasoning mechanism','Bits per coordinate'],[['token','Discrete tokens'],['vector','Latent vectors'],['loop','Repeated block']],
  [['fixed','Constant'],['log','O(log n)']],{
    'token/fixed':site('xs-token-fixed','= nonuniform AC⁰',fixedTokenEquality),'token/log':site('xs-discrete','= nonuniform TC⁰',logTokenEquality),
    'vector/fixed':site('xs-fixed','= nonuniform AC¹',yes('xs-fixed')),'vector/log':site('xs-log','= nonuniform TC¹',yes('xs-log')),
    'loop/fixed':site('xs-loop-fixed','= nonuniform AC¹',yes('xs-loop-fixed')),'loop/log':site('xs-loop-log','= nonuniform TC¹',yes('xs-loop-log'))
  },['token-latent','equal-fixed','equal-log']);
landscapes.depth=chart('Depth × padding','Which uniform language class is captured at each depth budget?',
  'Paper 02 · causal NoPE AHAT, BOS · fixed width, heads and weights · p-precise n-ary sums · the two source precision regimes · Boolean language recognition.',
  ['Depth budget','Blank-token budget'],[['fixed','Fixed depth'],['loop','Shared O(logᵈ n)']],[['poly','Polynomial']],{
    'fixed/poly':site('padding','= FO-uniform TC⁰',yes('r02-fixed')),'loop/poly':site('looped','= FO-uniform TCᵈ',yes('r02-loop'))
  });
landscapes.simulation=chart('Local maps × uniformity','Which circuit family computes every final state bit?',
  'Paper 01 §4 · constant depth and head bound · O(log n) bits per token state · signed-magnitude sum · all output ports · see each card for its width hypothesis.',
  ['Local computation','Circuit generator'],[['indexed','Length-indexed maps'],['effective','Fixed transducers']],[['nu','Nonuniform'],['uniform','L-uniform']],{
    'indexed/nu':site('nonuniform','Evaluation ∈ TC⁰',modelRows.t01.cells.tc),
    'effective/uniform':site('effective','Evaluation ∈ L-uniform TC⁰',modelRows.t01.cells.uniform),
    'effective/nu':site('effective','Evaluation ∈ TC⁰',chain(['r01-u'],['Forget the generator of the L-uniform circuit family. The same circuits compute all state bits.']))
  });
landscapes.evaluator=chart('Routing × representation','Which steps of the prefix circuit evaluator hold in their specified models?',
  'Paper 01 · serialized threshold circuits · depth-bound evaluator · hypotheses, similarity, pooling, width rule and readout vary by landmark. Select two to see all indexed differences.',
  ['Evaluator','State representation'],[['restricted','Restricted §7'],['general','General §4']],[['float','Appendix A'],['rat','Exact rational'],['signed','Signed magnitude']],{
    'restricted/float':site('embed','Exact positions fail',modelRows.embed.cells.embed),
    'restricted/rat':site('routing','Depth one fails',modelRows.routing.cells.cvp),
    'general/signed':site('general','CVP in 2d layers',modelRows.general.cells.cvpd)
  });

const archRelations={
  parity:{kind:'strict',name:'Binary PARITY',from:'poly/fixed',to:'poly/log',ids:['pause-fixed','pause-log'],
    text:'Both settings allow polynomial pauses, logarithmic hidden width and nonuniform parameters. Change the fixed-point precision regime, including its fractional and accumulator widths. Theorems 4.1 and 4.5 give exact AC⁰ and TC⁰ decision classes. PARITY is outside nonuniform AC⁰ and is in TC⁰, so the inclusion is strict.',refs:['pause','fss'],task:'xor'},
  'token-latent':{kind:'conditional',name:'if TC⁰ ⊊ TC¹',from:'token/log',to:'vector/log',ids:['xs-token-log','xs-log'],
    text:'Keep polynomial width and logarithmically many iterations. A token carries a fixed-vocabulary symbol, while a latent step passes a vector. Lemma 3.13 bounds token CoT by TC⁰. Theorem 3.12 gives TC¹ for latent thought. Theorem 3.15 proves strict containment under the displayed hypothesis (k = 1).',refs:['xs']},
  'equal-fixed':{kind:'equal',name:'Same decision languages',from:'vector/fixed',to:'loop/fixed',ids:['xs-fixed','xs-loop-fixed'],refs:['xs'],
    text:'At constant precision, Theorem 3.12 (k = 1) identifies both polynomial-width families with nonuniform AC¹. Appending vectors and repeating a block on the sequence have equal deterministic decision-language power in this regime.'},
  'equal-log':{kind:'equal',name:'Same decision languages',from:'vector/log',to:'loop/log',ids:['xs-log','xs-loop-log'],refs:['xs'],
    text:'At logarithmic precision, Theorem 3.12 (k = 1) identifies both polynomial-width families with nonuniform TC¹. The equality concerns deterministic decision languages across all input lengths.'}
};
const trackingFamilies={
  transformer:['tf','ahat','guhat'],recurrent:['srn','gru','rnn','deltaproduct'],ssm:['s4','s6','ids4','rnn','nonnegative','invariant','dcd1','dcd2']
};
function trackingLandscape(arch,output){
  const rows=trackingFamilies[arch].map(id=>[id,modelRows['track-'+id].name]);
  const columns=trackingIds.map((id,i)=>[id,['PARITY','ℤ₆₀','A₄ × ℤ₅','A₅','S₅'][i]]);
  const sites={};
  for(const [r] of rows){
    const row=modelRows['track-'+r];
    for(const [task] of columns){
      const cell=(output==='prefix'?row.prefixCells:row.cells)[task] || uncharted();
      sites[coordinate(r,task)]=site(specVariant(row.id).id,
        ['unknown','searched'].includes(cell.kind)?'':cell.kind.startsWith('no-')?'Impossible':'Constructive',cell);
    }
  }
  return chart('State tracking',output==='prefix'?'Does one run output every prefix product exactly?':'Can the model output the final product exactly at every length?',
    'One token per element of a fixed group · all input lengths · one model per group as specified. Width, arithmetic, uniformity and readout follow each model card.',
    ['Architecture variant','Fixed group'],rows,columns,sites);
}

// Overview positions are purely editorial. The zoomed sites carry the mathematical coordinates.
const island=(name,charts,pins)=>({name,charts,pins});
const architectureIslands={
 transformer:{
   attention:island('Attention and masking',['mask','evaluator'],[['Soluble word problems','mask','avg/causal'],['Restricted routing','evaluator','restricted/rat']]),
   precision:island('Precision and padding',['pause','position','simulation'],[['PARITY border','pause','@parity'],['Theorem 1 · nonuniform','simulation','indexed/nu'],['Theorem 2 · uniform','simulation','effective/uniform']]),
   reasoning:island('Discrete and latent CoT',['feedback','iterations'],[['Token-space bound','feedback','token/log'],['CoT ⊊ latent if TC⁰ ⊊ TC¹','iterations','@token-latent']]),
   loops:island('Looped computation',['iterations','depth'],[['Equal decision classes','iterations','@equal-log'],['Shared-block depth','depth','loop/poly']]),
   tracking:island('State tracking',['tracking'],[['Group products','tracking']])
 },
 recurrent:{
   recognition:island('Recurrent recognition',['decoder'],[['One threshold','decoder','qrnn/d1'],['Two thresholds','decoder','qrnn/d2']]),
   tracking:island('State tracking',['tracking'],[['Sign RNN-SSM','tracking','rnn/{task}']])
 },
 ssm:{
   tracking:island('State tracking',['tracking'],[['S6 · diagonal transitions','tracking','s6/{task}'],['Full transitions','tracking','ids4/{task}']])
 }
};

landscapes.conversion=chart('Mask × positions','Can a causal decoder reproduce all n encoder outputs?',
  'Paper 02 AHAT · depth ℓ ≥ 1 · same depth on both sides · final n decoder outputs must match the n encoder outputs.',
  ['Attention mask','Position encoding'],[['full','Full encoder'],['causal','Causal decoder']],[['inverse','1/i'],['none','NoPE']],{
    'full/inverse':site('unmasked','Encoder to simulate',yes('r02-mask')),
    'causal/none':site('conversion-decoder','Same n outputs',yes('r02-mask'))
  },['mask-simulation']);
archRelations['mask-simulation']={kind:'simulation',name:'Same depth →',from:'full/inverse',to:'causal/none',ids:['r02-mask'],refs:['p02'],
  text:'For every unmasked depth-ℓ encoder with 1/i positions, there exists a causal NoPE decoder of depth ℓ with ℓn extra blanks. Its final n outputs reproduce the source outputs in order. The theorem provides this direction of simulation.'};
architectureIslands.transformer.attention.charts.push('conversion');
landscapes.ssm=chart('Transition × input dependence','Which architectures have a logspace-uniform circuit simulation?',
  'Paper 04 · fixed depth, log precision, convolutional evaluation and the specified effective parameter maps · circuits compute sequence outputs.',
  ['Transition model','Input dependence'],[['s4','S4'],['s6','S6 / Mamba']],[['fixed','Fixed'],['input','Input dependent']],{
    's4/fixed':site('track-s4','Evaluation ∈ L-uniform TC⁰',yes('r04-s4')),
    's6/input':site('track-s6','Evaluation ∈ L-uniform TC⁰',yes('r04-s6'))
  },['shared-simulation']);
archRelations['shared-simulation']={kind:'bound',name:'Shared upper bound',from:'s4/fixed',to:'s6/input',ids:['r04-s4','r04-s6'],refs:['p04'],
  text:'Each specified convolution is simulable by L-uniform TC⁰. An upper-bound simulation leaves the expressive classes of S4 and S6 free to differ.'};
architectureIslands.ssm={circuits:island('Circuit simulations',['ssm'],[['S4 and S6','ssm','@shared-simulation']]),...architectureIslands.ssm};

landscapes.recurrentClass=chart('Cell × measured quantity','Which language and reachable-memory bounds hold for a saturated recurrent cell?',
  'Paper 05 · one recurrent layer · fixed width k per recognizer · shared parameters and real-time updates · asymptotic acceptance. Memory counts configurations reachable after n inputs.',
  ['Recurrent cell','Measured quantity'],[['srn','Elman SRN'],['gru','GRU'],['lstm','LSTM']],[['class','Languages'],['states','Reachable states']],{
    'srn/class':site('srn','= REG',yes('r05-reg')),'srn/states':site('srn','Hidden states ≤ 2ᵏ',yes('srn-memory')),
    'gru/class':site('gru','= REG',yes('gru-reg')),'gru/states':site('gru','O(1) hidden states',yes('gru-memory')),
    'lstm/class':site('lstm','⊋ REG',yes('lstm-reg')),'lstm/states':site('lstm','O(nᵏ) cell states',yes('r05-states'))
  },['finite-state-class']);
archRelations['finite-state-class']={kind:'equal',name:'Same decision languages',from:'srn/class',to:'gru/class',ids:['r05-reg','gru-reg'],refs:['p05'],
  text:'Under asymptotic acceptance, the SRN and GRU each capture exactly REG. Width stays fixed for a given recognizer and may grow when a different language is chosen.'};
architectureIslands.recurrent.memory=island('Memory and languages',['recurrentClass'],[['SRN and GRU','recurrentClass','@finite-state-class'],['Reachable LSTM states','recurrentClass','lstm/states']]);
archRelations['qrnn-decoder']={kind:'strict',name:'Witness: aⁿbⁿ',from:'qrnn/d1',to:'qrnn/d2',ids:['r14-one','r14-two'],refs:['p14'],
  text:'Fix the same saturated QRNN encoder family. A second threshold layer can pass through any one-threshold Boolean answer. The language aⁿbⁿ is recognized with two threshold layers and excluded with a single threshold, giving strict containment.'};
landscapes.decoder.relations.push('qrnn-decoder');

landscapes.ssmReadout=chart('Arithmetic × readout','What follows from nonnegative diagonal recurrence with fixed fractional precision?',
  'SVH · a fixed number of fractional bits per coordinate · unbounded integer range · nonnegative diagonal transitions · shared finite architecture · readout varies by theorem.',
  ['State arithmetic','Readout'],[['fraction','Fixed fractional bits']],[['last','Membership'],['next','Valid next symbols']],{
    'fraction/last':site('svh-recognition','Binary PARITY excluded',no('svh-parity')),
    'fraction/next':site('svh-prediction','Regular predictive = star-free',yes('svh-predict'))
  });
architectureIslands.ssm.readout=island('Recurrence and readout',['ssmReadout'],[['Binary PARITY','ssmReadout','fraction/last'],['Predictive languages','ssmReadout','fraction/next']]);
