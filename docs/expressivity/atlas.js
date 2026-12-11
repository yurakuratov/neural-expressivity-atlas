'use strict';
const $ = id => document.getElementById(id);
const escapeHTML = s => String(s ?? '').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const unknown = {kind:'unknown'};
const mapsIn = domain => Object.keys(maps).filter(k=>maps[k][0]===domain);
const rowsIn = map => Object.values(modelRows).filter(r=>r.map===map);
const colsIn = map => maps[map][3].split(' ');
const caption = p => predicates[p][2] || predicates[p][1];
const special = (map,p) => Object.keys(slices).find(k=>slices[k].map===map && slices[k].predicate===p);
let state, grid, focused;

for(const [key,label] of Object.entries(evidenceLabels)){
  if(!['na','pending'].includes(key))$('filter').add(new Option(label,key));
}
function readState() {
  const q=new URLSearchParams(location.hash.slice(1));
  const map=Object.hasOwn(maps,q.get('map'))?q.get('map'):'recurrent';
  const predicate=colsIn(map).includes(q.get('predicate'))?q.get('predicate'):colsIn(map)[0];
  // Old circuit-cell links used the theorem variants as row IDs (columns when flipped).
  const modelAxis=q.get('view')==='assumptions' && q.get('orientation')==='reversed'?'column':'row';
  if(map==='circuits' && ['nonuniform','effective'].includes(q.get(modelAxis)))q.set(modelAxis,'t01');
  return {map,predicate,output:map==='tracking'&&q.get('output')==='prefix'?'prefix':'final',view:map!=='tracking'&&q.get('view')==='assumptions'?'assumptions':'capabilities',
    flip:q.get('orientation')==='reversed',filter:['frontier','targets','issues',...Object.keys(evidenceLabels)].includes(q.get('filter'))?q.get('filter'):'all',
    row:q.get('row')||'',col:q.get('column')||'',panel:q.get('panel')||'',item:q.get('item')||''};
}
function fragment(s) {
  const slice=s.view==='assumptions'&&slices[special(s.map,s.predicate)];
  const axes=s.view==='capabilities'?['Model','Predicate']:slice?.axes||['Model variant','Source setting'];
  const [rowAxis,colAxis]=s.flip&&s.view==='assumptions'?[...axes].reverse():axes;
  const q=new URLSearchParams({domain:maps[s.map][0],map:s.map,view:s.view,predicate:s.predicate,
    rows:rowAxis,columns:colAxis,fixed:slice?.fixed||'Per-model source definitions'});
  if(s.map==='tracking')q.set('output',s.output||'final');
  if(s.flip)q.set('orientation','reversed');
  if(s.filter!=='all')q.set('filter',s.filter);
  for(const [k,v] of [['row',s.row],['column',s.col],['panel',s.panel],['item',s.item]])if(v)q.set(k,v);
  return '#'+q;
}
function change(fields) {
  const next={...state,row:'',col:'',panel:'',item:'',...fields};
  const hash=fragment(next);
  if(hash!==location.hash)history.pushState(null,'',hash);
  render();
}
function goMap(map) { change({map,output:'final',view:'capabilities',predicate:colsIn(map)[0],flip:false}); }
function inspect(panel,item='') { change({panel,item}); }
function assumption(p=state.predicate) { change({predicate:p,view:'assumptions',flip:false}); }
function cellModel(row,predicate) {
  const cell=row.cells[predicate];
  return cell?.theorem ? specVariant(claimVariants[cell.ids[0]][0]) : row;
}
function baseGrid(s) {
  const rows=rowsIn(s.map);
  if(s.view==='capabilities')return {
    rows:rows.map(r=>[r.id,r.name]),cols:colsIn(s.map).map(p=>[p,s.map==='tracking'?trackingTasks[p].name:predicates[p][1],predicates[p][0]]),
    axes:['Model variant','Capability'], get:(r,c)=>(s.map==='tracking'&&s.output==='prefix'?modelRows[r].prefixCells:modelRows[r].cells)[c]||unknown,
    model:(r,c)=>cellModel(modelRows[r],c),pred:(_,c)=>c
  };
  const slice=slices[special(s.map,s.predicate)];
  if(slice)return {...slice,model:(r,c)=>forSlice(slice,r,c),get:(r,c)=>slice.cells[r+'/'+c]||unknown,pred:()=>s.predicate};
  // The fallback projects the predicate across the explicitly specified source models.
  return {rows:rows.map(r=>[r.id,r.name]),cols:[['defined','As defined in source']],axes:['Model variant','Source setting'],
    fixed:'Each row uses its cited model definition. Inspect the row to compare assumptions.',
    model:r=>cellModel(modelRows[r],s.predicate),get:r=>modelRows[r].cells[s.predicate]||unknown,pred:()=>s.predicate};
}
function displayGrid(s) {
  const g=baseGrid(s);
  if(!s.flip||s.view!=='assumptions')return g;
  return {...g,rows:g.cols,cols:g.rows,axes:[g.axes[1],g.axes[0]],get:(r,c)=>g.get(c,r),
    pred:(r,c)=>g.pred(c,r),model:g.model?(r,c)=>g.model(c,r):undefined};
}
const enc=escapeHTML;
const button=(label,action,value,cl='action')=>'<button class="'+cl+'" data-action="'+action+'" data-value="'+enc(value)+'">'+enc(label)+'</button>';
function prose(str) {
  // Inline Markdown subset used by the source catalog. Escape text and accept only known link schemes.
  const pattern=/\[([^\]]+)\]\(([^)]+)\)|\*\*([^*]+)\*\*|`([^`]+)`/g;
  let out='',pos=0;
  for(const m of String(str).matchAll(pattern)){
    out+=enc(str.slice(pos,m.index));
    if(m[1]){
      const href=m[2]; const [file,id]=href.split('#');
      let action=file==='REFERENCES.md'&&id==='search-scope'?'scope':
        file==='REFERENCES.md'&&Object.hasOwn(evidence.references,id)?'source':
        file==='MODELS.md'&&Object.hasOwn(evidence.models,id)?'model':
        !file&&Object.hasOwn(evidence.claims,id)?'claim':!file&&Object.hasOwn(evidence.gaps,id)?'gap':'';
      if(action)out+='<a href="'+enc(fragment({...state,panel:action,item:id}))+'" data-action="'+action+'" data-value="'+enc(id)+'">'+enc(m[1])+'</a>';
      else if(href.startsWith('https://') || /^(\.\.\/\.\.\/(materials|lean)\/|papers\.html#|REFERENCES\.md|MODELS\.md)/.test(href))out+='<a href="'+enc(href)+'" target="_blank" rel="noopener">'+enc(m[1])+'</a>';
      else out+=enc(m[1]);
    }else out+=m[3]?'<strong>'+enc(m[3])+'</strong>':'<code>'+enc(m[4])+'</code>';
    pos=m.index+m[0].length;
  }
  return out+enc(str.slice(pos));
}
function dl(fields){return '<dl>'+Object.entries(fields).map(([k,v])=>'<dt>'+enc(k)+'</dt><dd>'+prose(v)+'</dd>').join('')+'</dl>';}
function badge(cell, showTheorem=false){
  const [symbol]=statusInfo[cell.kind];
  const label=evidenceLabels[cellEvidence(cell)];
  return '<b class="symbol">'+symbol+'</b>'+(label?'<small>'+label+'</small>':'')+(cell.condition?'<small class="condition">'+enc(premiseText(cell.condition))+'</small>':'')+(showTheorem && cell.theorem?'<span class="cell-theorem">'+enc(cell.theorem)+'</span><small class="cell-scope">'+enc(cell.scope)+'</small>':'')+(cell.issue?' <span class="issue" title="Issue in the printed argument">⚑</span>':'');
}
function hit(c) {
  if(state.filter==='conditional')return !!c.condition;
  if(Object.hasOwn(evidenceLabels,state.filter))return cellEvidence(c)===state.filter;
  if(state.filter==='frontier')return !!c.condition || ['open','searched','unknown'].includes(c.kind);
  if(state.filter==='targets')return cellEvidence(c)==='awaiting' || c.kind.includes('chain')&&c.ids.some(id=>evidence.claims[id].lean==='Unformalized');
  if(state.filter==='issues')return !!c.issue;
  return true;
}
function select(label,id,options,value){
  return '<label>'+enc(label)+'<select id="'+id+'">'+options.map(([k,v])=>'<option value="'+enc(k)+'"'+(k===value?' selected':'')+'>'+enc(v)+'</option>').join('')+'</select></label>';
}
function columnHeading([id,label,group]) {
  const desc=enc(headingDescriptions(state,id,label,group || grid.axes[1]));
  const attr=' aria-describedby="'+desc+'"';
  const tracking=state.map==='tracking';
  let content;
  if(state.view==='capabilities'){
    content='<button data-action="'+(tracking?'task':'predicate')+'" data-value="'+enc(id)+'"'+attr+'>'+
      enc(label)+(tracking?'<small class="task-bound">'+enc(trackingTasks[id].bound)+'</small>':'')+'</button>';
  }else{
    content='<span class="plain" tabindex="0"'+attr+'>'+enc(label)+'</span>';
  }
  return '<th class="col" scope="col" data-explain="'+desc+'">'+content+'</th>';
}

function render(){
  hideHeadingTip();
  state=readState();grid=displayGrid(state);
  const [domain,mapName]=maps[state.map],cap=state.view==='capabilities';
  $('navigation').innerHTML=Object.entries(domains).map(([k,label])=>
    '<button class="domain" data-action="map" data-value="'+mapsIn(k)[0]+'" '+(k===domain?'aria-current="true"':'')+'>'+enc(label)+'<span aria-hidden="true">'+(k===domain?'−':'+')+'</span></button>'+
    (k===domain?mapsIn(k).map(map=>button(maps[map][1],'map',map,'sub '+(map===state.map?'selected':''))).join(''):'')).join('');
  $('presets').innerHTML=Object.entries(slices).filter(([,slice])=>slice.listed!==false).map(([id,slice])=>button(slice.title,'preset',id,
    'sub '+(!cap&&special(state.map,state.predicate)===id?'selected':''))).join('');
  $('breadcrumb').textContent=domains[domain]+'  /  '+(cap?'Capabilities':'Assumptions');
  $('title').textContent=mapName;
  $('question').textContent=cap?'Which capabilities have been established for each model variant?':caption(state.predicate);
  const tracking=state.map==='tracking', prefix=state.output==='prefix';
  if(tracking){
    $('question').textContent=prefix?'Can one run return the exact output for every prefix?':'Can the model return the exact output for the whole sequence?';
    $('breadcrumb').textContent='Sequence models  /  Tasks';
  }
  if(cap && domain==='formal') $('question').textContent={
    formal:'Which words can each model recognize correctly at every length?',
    generation:'Which bracket languages can each model generate under a uniform next-token probability threshold?',
    trajectories:'At each chosen length, can a transformer output the state after every input symbol in one run?',
    transcripts:'Which tasks can a length-indexed decoder solve directly or with its specified transcript?',
    contracts:'What does the theorem guarantee about labels, positive support or statistical approximation?',
    logicBounds:'Which direction of the logical or circuit bound holds at this precision?',
    machineBounds:'Which deterministic time bounds or recognition guarantees hold for this model on complete input words?',
    predictionLoss:'Can expected next-symbol loss approach the source’s optimal loss as prefix length grows?',
    languageClasses:'Which sets of languages can each model recognize under its stated assumptions?'
  }[state.map];
  $('cap').textContent=tracking?'Final output':'Capability grid';
  $('assume').textContent=tracking?'All prefix outputs':'Assumption grid';
  $('cap').setAttribute('aria-pressed',tracking?!prefix:cap);
  $('assume').setAttribute('aria-pressed',tracking?prefix:!cap);
  $('pickers').innerHTML=select('Map','map-select',mapsIn(domain).map(k=>[k,maps[k][1]]),state.map)+
    (cap?'':select('Predicate','pred-select',colsIn(state.map).map(k=>[k,predicates[k][1]]),state.predicate)+button('Swap axes','flip',''));
  $('map-select').onchange=e=>goMap(e.target.value);
  if(!cap)$('pred-select').onchange=e=>assumption(e.target.value);
  $('filter').value=state.filter;
  $('settings').innerHTML=grid.fixed?'<div class="fixed"><b>Held fixed</b> &nbsp;'+enc(grid.fixed)+'</div>':'';
  if(tracking)$('settings').innerHTML='<div class="fixed">One token per bit or fixed-group element. Select a heading for the task definition, example and complexity bound.</div>';
  const grps=[];
  for(const [, ,group] of grid.cols){
    const label=group||grid.axes[1],last=grps.at(-1);
    if(last?.label===label)last.count++;else grps.push({label,count:1});
  }
  let known=0,conditional=0,highlight=0;
  if(domain==='formal' && cap) $('settings').innerHTML='<div class="fixed">Survey guide · <a href="papers.html#paper=45">Strobl et al. v3</a>. Each filled cell links to its primary theorem or checked proof.</div>';
  $('matrix').innerHTML='<thead><tr><th rowspan="2" class="corner" scope="col">'+enc(grid.axes[0])+'</th>'+
    grps.map(g=>{
      const desc=enc(guideId(g.label));
      return '<th scope="colgroup" tabindex="0" data-explain="'+desc+'" aria-describedby="'+desc+'" colspan="'+g.count+'">'+enc(g.label)+'</th>';
    }).join('')+
    '</tr><tr>'+grid.cols.map(columnHeading).join('')+'</tr></thead><tbody>'+
    grid.rows.map(([r,name])=>{
      const rowModel=cap||!state.flip&&!special(state.map,state.predicate)?modelRows[r]:null;
      const title=rowModel?'<button data-action="'+(specVariant(r)?'variant':'model')+'" data-value="'+r+'">'+enc(name)+'<small>'+enc(rowModel.base.toUpperCase())+'</small></button>':'<span style="display:block;padding:10px">'+enc(name)+'</span>';
      return '<tr><th class="rowtitle" scope="row">'+title+'</th>'+grid.cols.map(([c,col])=>{
        const cell=grid.get(r,c);if(cell.condition)conditional++;
        else if(!['na','open','searched','unknown'].includes(cell.kind))known++;
        if(hit(cell))highlight++;
        return '<td><button class="cell '+cell.kind+(state.filter==='all'?'':hit(cell)?' hit':' dim')+'" data-cell="'+enc(r+'/'+c)+'" aria-label="'+enc(name+' · '+col+' · '+evidenceText(cellEvidence(cell),cell.condition)+' · '+statusInfo[cell.kind][2])+'">'+badge(cell)+'</button></td>';
      }).join('')+'</tr>';
    }).join('')+'</tbody>';
  $('summary').textContent=known+' unconditional · '+conditional+' conditional / '+grid.rows.length*grid.cols.length+' cells'+(state.filter==='all'?'':' · '+highlight+' highlighted');
  $('relations').hidden=domain!=='sequence';
  $('key').innerHTML=['lean','no-lean','lit','no-lit','chain','no-chain','open','searched','unknown','na'].map(k=>{
    const [s,,title]=statusInfo[k], l=evidenceLabels[cellEvidence({kind:k})];return '<span class="key"><b class="'+k+'">'+s+' '+l+'</b>'+enc(title)+'</span>';
  }).join('')+'<span class="key">⚑ Printed proof issue</span>';
  $('column-guide').innerHTML=columnGuide(state,grid);
  syncDrawer();
}
function section(title,html){return '<section><h3>'+enc(title)+'</h3>'+html+'</section>';}
const paragraph=s=>'<p>'+prose(s)+'</p>';
const sourceLines={
  'r04-rnn':['SSM-NoStateTracking L597'], 'r04-ids4':['SSM-NoStateTracking L647'],
  'r04-s4':['SSM-NoStateTracking L491'], 'r04-s6':['SSM-NoStateTracking L546'],
  'qr-prefix':['qrnn_anbn L61'], 'lstm-count':['lstm_pos_proofs L6'], 'lstm-prefix':['lstm_pos_proofs L24'],
  'gru-reg':['acl2019 L286'], 'gru-memory':['acl2019 L567'], 'srn-memory':['acl2019 L191'],
  'lstm-reg':['acl2019 L296'], 'tok-reg':['CoT-Decoders L418'],
  'r01-nu':['LogPrecUnifTC0 L612','LogPrecUnifTC0 L638'], 'r01-u':['LogPrecUnifTC0 L702','LogPrecUnifTC0 L744'],
  'r01-emb':['LogPrecUnifTC0 L797'], 'r01-route':['LogPrecUnifTC0 L797'], 'r01-cvp':['LogPrecUnifTC0 L836'],
  'r02-fixed':['TransformersWithPadding L419'], 'r02-mask':['TransformersWithPadding L277'], 'r02-loop':['TransformersWithPadding L567'],
  'r03-time':['CoT-Decoders L624'], 'r03-space':['CoT-Decoders L646'], 'r03-tm':['CoT-Decoders L484'],
  'r04-ssm':['SSM-NoStateTracking L497'], 'r05-reg':['acl2019 L204'], 'r05-states':['acl2019 L232'], 'r05-counter':['acl2019 L260'],
  'dp44-prefix':['Theorem 1','Theorem 3(i) prefix construction'], 'dp44-reg':['Theorem 2','Appendix B.3 proof'],
  'r06-gdn':['main L175'], 'r06-sol':['main L183'], 'r06-conv':['main L190'],
  'r07-h':['main_arxiv L559'], 'r13':['SatAttnTC0-v2 L775'], 'r14-one':['qrnn_anbn L3'], 'r14-two':['qrnn_anbn L44']
};
function primary(id,key){
  const ref=evidence.references[key]||'';
  const links=[...ref.matchAll(/\[([^\]]+)\]\(([^)]+)\)/g)];
  const exact=links.filter(m=>sourceLines[id]?.includes(m[1]));
  const chosen=exact.length?exact:links.filter(m=>m[2].startsWith('https://')).slice(0,1);
  return chosen.map(m=>paragraph(m[0])).join('');
}
function claimBody(id) {
  const c=evidence.claims[id];
  const key=c.citation.match(/REFERENCES\.md#([a-z0-9-]+)/)?.[1];
  const configs=registeredLinks([id]).map(key=>globalThis.atlasCatalog.results[key]).filter(r=>r.configure);
  const indexed=globalThis.atlasCatalog?.legacyConfigurations?.[id];
  return section(c.label,paragraph(evidenceLabels[claimEvidence(id)])+
    (indexed?'<p><a href="../../'+enc(indexed)+'">Explore this result’s setup</a></p>':'')+
    configs.map(r=>'<p><a href="../../'+enc(r.configure)+'">Explore setup · '+enc(r.title)+'</a></p>').join('')+
    (['atlas','literature'].includes(claimEvidence(id)) && !registeredLinks([id]).length ? paragraph('Lean declaration checked · Setup check pending') : '')+paragraph(c.statement)+paragraph(c.citation)+primary(id,key))+
    dl({[id.startsWith('new-') || ['r13-quadratic','r13-cubic','r13-f-quadratic','r13-f-cubic'].includes(id)?'Project argument':'Printed argument']:c.audit,'Local Lean evidence':c.lean,'Next obligation':c.next})+
    section('Theorem model',claimVariants[id].map(variantLink).join(''))+
    (key?'<details><summary>Primary source and theorem locations</summary>'+paragraph(evidence.references[key])+'</details>':'');
}
function variantLink(id) {
  const v=specVariant(id);
  return button(specName(v),'variant',v.id);
}
function sourceLinks(text) {
  // Keep theorem locators and declaration names. Discard narrative in Lean reports.
  return text.includes('.lean#') ? [...text.matchAll(/\[[^\]]+\]\([^)]+\)/g)].map(m=>m[0]).join(' · ') : text;
}
function cardBody(base,v) {
  const {values,metadata,vars,architecture}=specification(base,v);
  const groups=new Map(), missing=[], pending=[], sources=[];
  for(const [key,value] of Object.entries(values)){
    const def=evidence.fieldDictionary[key];
    if(key==='architecture' && architecture.value===unindexed){
      const group=def.group;
      if(!groups.has(group))groups.set(group,[]);
      groups.get(group).push('<div data-field="architecture"><dt>Architecture</dt><dd><span>'+enc(architecture.text)+'</span></dd></div>');
      continue;
    }
    if(key!=='architecture' && (value===unspecified || value===unindexed)){
      (value===unspecified?missing:pending).push(def.label);
      continue;
    }
    const {role,source}=metadata[key];
    if(!sources.includes(source))sources.push(source);
    const group=role==='Derived'?'Theorem-derived properties':def.group;
    if(!groups.has(group))groups.set(group,[]);
    const origin=role==='Family'?'':('<small>'+enc(role)+'</small>');
    const ref=sources.indexOf(source)+1;
    groups.get(group).push('<div data-field="'+key+'"><dt title="'+enc(def.unit)+'">'+enc(def.label)+'</dt><dd><span>'+
      enc(key==='architecture'?architecture.text:key==='mask'?AtlasMasks.indexed(value):value)+'</span>'+origin+' <button class="spec-cite" data-action="spec-source" data-value="'+ref+'" aria-label="Go to source '+ref+'">['+ref+']</button></dd></div>');
  }
  const rows=[...groups].map(([group,entries])=>section(group,'<dl class="spec-values">'+entries.join('')+'</dl>')).join('');
  const variantsHere=Object.values(variants).filter(item=>item.base===base);
  const nav=v?button('Family · '+base.toUpperCase(),'model',base):'';
  const model=evidence.models[base];
  const familyNotes=Object.values(model.fields).map(paragraph).join('');
  const rowNote=v && modelRows[v.id]?.setting;
  const variantNote=v?.note || rowNote;
  const configure = v && globalThis.atlasCatalog && "configure.html?setup="+encodeURIComponent(v.id);
  return nav+(configure ? '<p><a href="../../'+enc(configure)+'">Explore architecture setup</a></p>' : '')+rows+
    (Object.keys(vars).length?section('Notation',dl(vars)):'')+
    (missing.length?'<details><summary>Unspecified by source ('+missing.length+')</summary><p>'+enc(missing.join(' · '))+'</p></details>':'')+
    (pending.length?'<details><summary>Fields awaiting curation ('+pending.length+')</summary><p>'+enc(pending.join(' · '))+'</p></details>':'')+
    section('Sources','<ol>'+sources.map((source,i)=>'<li tabindex="-1" id="spec-source-'+(i+1)+'">'+prose(sourceLinks(source))+'</li>').join('')+'</ol>')+
    (variantNote?section('Variant note',paragraph(variantNote)):'')+
    '<details><summary>Source notes for the family</summary>'+familyNotes+'</details>'+
    (!v?section('Variants',variantsHere.map(item=>variantLink(item.id)).join('')):'')+
    '<p><a href="FIELDS.md">Field dictionary</a></p>';
}
function modelBody(r) {
  const v=specVariant(r.id);
  return cardBody(v.base,v);
}
function gapBody(id){
  const [question,status,next]=evidence.gaps[id];return (gapEvidence[id]?paragraph(evidenceLabels[gapEvidence[id]]):'')+paragraph(question)+dl({'Search or proof status':status,'What would settle it':next});
}
function comparison(r,c,nr,nc){
  const terms=[];
  if(r!==nr)terms.push(grid.axes[0]+': '+grid.rows.find(x=>x[0]===r)[1]+' → '+grid.rows.find(x=>x[0]===nr)[1]);
  if(c!==nc)terms.push(grid.axes[1]+': '+grid.cols.find(x=>x[0]===c)[1]+' → '+grid.cols.find(x=>x[0]===nc)[1]);
  const a=grid.model?.(r,c),b=grid.model?.(nr,nc);
  if(a&&b&&a.id!==b.id){
    const av=specVariant(a.id),bv=specVariant(b.id);
    const af=specification(a.base,av),bf=specification(b.base,bv);
    for(const k of new Set([...Object.keys(af.values),...Object.keys(bf.values)])){
      const describe=spec=>(spec.values[k] ?? inapplicable)+(spec.metadata[k]?.role==='Derived'?' (derived)':'');
      if(describe(af)!==describe(bf))terms.push(evidence.fieldDictionary[k].label+': '+describe(af)+' → '+describe(bf));
    }
  }
  return terms;
}
function nearby(r,c){
  const known=[];
  for(const [nr] of grid.rows)for(const [nc] of grid.cols){
    const cell=grid.get(nr,nc);
    if(cell.condition || ['unknown','open','searched','na'].includes(cell.kind))continue;
    const diff=comparison(r,c,nr,nc);
    known.push({nr,nc,diff,score:(grid.pred(r,c)===grid.pred(nr,nc)?0:1000)+diff.length});
  }
  known.sort((a,b)=>a.score-b.score);
  if(!known.length)return '<p>No unconditional comparison is indexed in this slice.</p>';
  const {nr,nc,diff}=known[0];
  return button('Inspect '+grid.rows.find(x=>x[0]===nr)[1]+' · '+grid.cols.find(x=>x[0]===nc)[1],'cell',nr+'/'+nc)+
    '<details open><summary>Differences in the catalog</summary><ul>'+diff.map(s=>'<li>'+prose(s)+'</li>').join('')+'</ul></details>';
}
function taskBody(id){
  const t=trackingTasks[id];
  if(t.decision)return paragraph(t.definition)+dl({
    'Example input':t.input.join(' · '),'Prefix decisions':t.prefixes.join(' → '),'Final decision':t.prefixes.at(-1),
    'Empty input':'Paper 13’s construction takes nonempty words. There are no prefix decisions at length zero.'
  })+section('Circuit complexity',paragraph(t.complexity)+paragraph(t.refs));
  let html=paragraph(t.definition)+dl({
    'Encoding':'One fixed token for each element. Multiply left to right in input order. In cycle notation the rightmost permutation acts first.',
    'Example input':t.input.join(' · '),'Running products':t.prefixes.join(' → '),'Final product':t.prefixes.at(-1),
    'Empty input':'The empty product is '+t.identity+'. The prefix output is empty. For interfaces requiring a data token, use this fixed empty-input convention.'
  })+section('Circuit complexity',paragraph(t.complexity)+paragraph(t.refs));
  html+=section('Decision, final product and prefix products',paragraph('A product label decides equality to the identity. Conversely, test w followed by g⁻¹ for each g in the fixed group. Exactly one identity test succeeds, naming the product of w. For circuits, run a final-product circuit in parallel on each prefix. The total size stays polynomial and depth stays in the same class. The prefix grid asks for all labels in a single architecture run.'));
  if(t.experiment)html+=section('Prefix-tagging experiment · paper 04 v2',paragraph(trackingExperiment));
  if(id==='xor')html+=section('Related predicate',paragraph('Unary even length depends only on the position of the end marker. Binary XOR must distinguish equal-length strings such as 00 and 01.')+button('Unary even length · recurrent models','unary',''));
  return html;
}
function cellBody(r,c) {
  const cell=grid.get(r,c),p=grid.pred(r,c),m=grid.model?.(r,c);
  const fields={[grid.axes[0]]:grid.rows.find(x=>x[0]===r)[1],[grid.axes[1]]:grid.cols.find(x=>x[0]===c)[1]};
  const variant=m && specVariant(m.id);
  if(variant){
    const spec=specification(variant.base,variant);
    if(spec.architecture) fields.Architecture=spec.architecture.text;
    const wording=spec.values.mask;
    if(wording && wording!==unindexed && wording!==inapplicable)fields['Visible keys']=AtlasMasks.indexed(wording);
  }
  const mode=trackingTasks[p]?.decision
    ? (state.output==='prefix'?'All prefix decisions':'Final decision')
    : (state.output==='prefix'?'All prefix products':'Final product');
  let out='<div class="badge '+cell.kind+'">'+badge(cell,true)+'</div><h2 id="drawer-title">'+enc(state.map==='tracking'?mode+' · '+trackingTasks[p].name:caption(p))+'</h2>'+dl(fields);
  if(grid.fixed)out+=section('Fixed assumptions',paragraph(grid.fixed));
  if(cell.theorem){
    const v=specVariant(m.id);
    out+=section('Lean assumptions · '+cell.theorem,paragraph(v.note)+dl({
      'Total bits per token state':v.fields.bits,'Width condition':v.fields.exact,'Local functions':v.fields.local
    })+variantLink(v.id));
  }else if(m){
    out+=section('Model for this cell',specVariant(m.id)?variantLink(m.id):button(m.name,'model',m.base));
  }
  if(state.map==='tracking'&&cell.kind==='unknown'&&!trackingTasks[p].decision)out+=paragraph('The indexed TC⁰ upper bound constrains the model. Membership of this task in TC⁰ alone provides neither a construction nor an impossibility result for this architecture.');
  if(cell.note)out+=paragraph(cell.note);
  if(cell.kind==='unknown')out+=paragraph('Valid setting awaiting a literature search. No verdict is recorded for this predicate.');
  if(cell.condition && state.view==='capabilities' && globalThis.atlasCatalog)
    out+=section('Conditional result','<a href="../../'+enc(conditionalPage(state.map,r,c,state.map==='tracking'?state.output:''))+'">Read the result and its premises</a>');
  if (cell.record) out+='<p><a href="../../'+enc(globalThis.atlasCatalog.results[cell.record].configure)+'">Configure transformer</a></p>';
  const slice=state.view==='assumptions' && slices[special(state.map,state.predicate)];
  const [row,column]=slice && state.flip?[c,r]:[r,c];
  const mapKey=gridResultId(state.map,row,column,state.map==='tracking'?state.output:'',slice && p);
  const mapRecord=globalThis.atlasCatalog?.mapConfigurations?.[mapKey];
  if(mapRecord && !cell.record) out+='<p><a href="../../configure.html?result='+enc(mapRecord)+'">Explore this grid answer</a></p>';
  const claims=cell.record ? [cell.record] : registeredLinks(cell.ids);
  if(claims.length)out+=section('Registered claims',claims.map(id=>{
    const r=globalThis.atlasCatalog.results[id];
    return '<p><a href="../../result-'+enc(id)+'.html">'+enc(r.title)+'</a> · '+enc(r.label)+'</p>';
  }).join(''));
  else if(['atlas','literature'].includes(cellEvidence(cell)))out+=paragraph('Lean declaration checked · Setup check pending');
  if(cell.steps)out+=section('Derivation','<ol>'+cell.steps.map(s=>'<li>'+prose(s)+'</li>').join('')+'</ol>');
  if(cell.gap)out+=section('Research record',gapBody(cell.gap));
  for(const id of cell.ids||[])out+=claimBody(id);
  if(cell.issueRefs)out+=section('Published disagreement',cell.issueRefs.map(([label,href])=>paragraph('['+label+']('+href+')')).join(''));
  else if(cell.issue)out+=section('Related evidence',button('Restricted rational routing','claim','r01-route')+button('Independent general evaluator','claim','r01-cvp'));
  if(['unknown','open','searched'].includes(cell.kind))out+=section('Nearest unconditional result',nearby(r,c));
  if(cell.gap==='g-vector')out+=section('Other vector-feedback bounds',button('Polynomial width · O(log n) steps','claim','xs-log')+button('Mixed tags and vectors · RAM','claim','ram-sim')+button('Polynomial deadline · NoPE','claim','yg-nope')+button('Bounded-context graph task','claim','zhu-graph'));
  if(state.map==='tracking'){
    out+=section('Task and complexity',button(trackingTasks[p].name+' · '+trackingTasks[p].bound,'task',p));
  }else if(state.view==='capabilities')out+=section('Compare assumptions',button('Open assumption grid','predicate',p));
  if(p==='parity'||p==='bitparity')out+=section('State-tracking tasks',button('Binary PARITY · final and prefix XOR','tracking','xor'));
  return out;
}
function diagram(){
  const edges=[['GUHAT','nonuniform AC⁰','haf-ac'],['Saturated dyadic transformer','nonuniform TC⁰','r13'],[modelRows.t01.name,'L-uniform TC⁰','r01-u'],['Log-token CoT','L','r03-space'],['P','Polynomial-token CoT (TM model)','r03-tm']];
  return '<p>Each arrow means language-class containment under the linked model assumptions.</p>'+edges.map(([from,to,id])=>'<div class="edge"><span>'+enc(from)+'</span> ⊆ <span>'+enc(to)+'</span>'+button('Evidence','claim',id,'')+'</div>').join('');
}
function syncDrawer(){
  const d=$('drawer');let html='',title='',type='Evidence';
  const id=state.item;
  if(state.panel==='cell'&&grid.rows.some(x=>x[0]===state.row)&&grid.cols.some(x=>x[0]===state.col))html=cellBody(state.row,state.col);
  else if(state.panel==='task'&&state.map==='tracking'&&Object.hasOwn(trackingTasks,id)){
    title=trackingTasks[id].name;type='Task and complexity';html=taskBody(id);
  }else if(state.panel==='claim'&&Object.hasOwn(evidence.claims,id)){
    title=evidence.claims[id].label;html=claimBody(id);
  }else if(state.panel==='variant'&&specVariant(id)){
    const v=specVariant(id);title=specName(v);type=v.kind || 'Model variant';html=modelBody(v);
  }else if(state.panel==='model'&&Object.hasOwn(evidence.models,id)){
    title=evidence.models[id].name.replace(/\s*\[[^\]]+\]\([^)]+\)/g,'').trim();
    type='Model family';html=cardBody(id);
  }else if(state.panel==='gap'&&Object.hasOwn(evidence.gaps,id)){
    title='Research question';html=gapBody(id);
  }else if(state.panel==='scope'){
    title='Literature search scope';type='Research';html=paragraph(evidence.searchScope);
  }else if(state.panel==='gaps'){
    title='Research gaps';type='Research';html=Object.keys(evidence.gaps).map(k=>'<article>'+gapBody(k)+'</article>').join('');
  }else if(state.panel==='sources'||state.panel==='source'&&Object.hasOwn(evidence.references,id)){
    title=state.panel==='sources'?'Bibliography':'Primary source';type='References';
    const entries=state.panel==='sources'?Object.entries(evidence.references):[[id,evidence.references[id]]];
    html=entries.map(([key,reference])=>{
      const number=/^p(\d{2})$/.exec(key)?.[1];
      const paper=number?'<a href="papers.html#paper='+number+'">Open paper '+number+'</a>':'';
      return '<article>'+paragraph(reference)+paper+'</article>';
    }).join('');
  }else if(state.panel==='diagram'){title='Class inclusions';type='Relations';html=diagram();}
  if(!html){
    if(d.open){d.close();document.querySelector(focused||'#cap')?.focus();}
    return;
  }
  if(title)html='<h2 id="drawer-title">'+enc(title)+'</h2>'+html;
  $('drawer-type').textContent=type;$('detail').innerHTML=html;
  if(!d.open)d.showModal();d.scrollTop=0;$('close').focus();
}
function openCell(value){
  const [row,col]=value.split('/');
  change({row,col,panel:'cell',predicate:state.map==='tracking'?col:state.predicate});
}
document.addEventListener('click',e=>{
  const el=e.target.closest('[data-action],[data-cell]');if(!el)return;
  if(!el.closest('dialog'))focused=el.dataset.cell?'[data-cell="'+el.dataset.cell+'"]':'[data-action="'+el.dataset.action+'"][data-value="'+el.dataset.value+'"]';
  if(el.dataset.cell){openCell(el.dataset.cell);return;}
  const {action,value}=el.dataset;
  if(el.tagName==='A'&&(e.metaKey||e.ctrlKey||e.shiftKey))return;
  e.preventDefault();
  if(action==='spec-source')$('spec-source-'+value)?.focus();
  else if(action==='cell')openCell(value);
  else if(action==='task')change({predicate:value,panel:'task',item:value,row:state.row,col:value});
  else if(action==='tracking')change({map:'tracking',view:'capabilities',flip:false,output:'final',predicate:value,panel:'task',item:value});
  else if(action==='unary')change({map:'recurrent',view:'assumptions',predicate:'parity',flip:false});
  else if(action==='map')goMap(value);
  else if(action==='preset'){
    const slice=slices[value];change({map:slice.map,predicate:slice.predicate,view:'assumptions',flip:false});
  }
  else if(action==='predicate')assumption(value);
  else if(action==='flip')change({flip:!state.flip});
  else inspect(action,value);
});
$('cap').onclick=()=>change({view:'capabilities',output:'final',flip:false});
$('assume').onclick=()=>state.map==='tracking'?change({output:'prefix'}):assumption();
$('filter').onchange=e=>change({filter:e.target.value});
$('gaps').onclick=()=>inspect('gaps');$('sources').onclick=()=>inspect('sources');
$('relations').onclick=()=>inspect('diagram');
$('close').onclick=()=>change({});
$('drawer').addEventListener('cancel',e=>{e.preventDefault();change({});});
$('drawer').onclick=e=>{if(e.target===$('drawer')&&e.clientX<$('drawer').getBoundingClientRect().left)change({});};
// The floating copy sits outside the scrollable matrix. Assistive technology
// reads the original legend via aria-describedby, even before the tip opens.
const headingTip=$('heading-tip');
let activeHeading=null;
function hideHeadingTip(){
  activeHeading=null;
  headingTip.hidden=true;
}
function positionHeadingTip(){
  if(!activeHeading)return;
  const rect=activeHeading.getBoundingClientRect();
  const clip=$('matrix').parentElement.getBoundingClientRect();
  const left=Math.max(0,clip.left,rect.left), right=Math.min(innerWidth,clip.right,rect.right);
  const top=Math.max(0,clip.top,rect.top), bottom=Math.min(innerHeight,clip.bottom,rect.bottom);
  if(left>=right || top>=bottom){hideHeadingTip();return;}
  const above=top-8, below=innerHeight-bottom-8;
  headingTip.style.maxHeight=Math.max(1,above,below)+'px';
  const box=headingTip.getBoundingClientRect();
  headingTip.style.left=Math.max(8,Math.min((left+right-box.width)/2,innerWidth-box.width-8))+'px';
  headingTip.style.top=(box.height<=above || above>=below?top-box.height:bottom)+'px';
}
function showHeadingTip(heading){
  if(!heading || activeHeading===heading)return;
  activeHeading=heading;
  const paragraphs=heading.dataset.explain.split(' ').map(id=>{
    const p=document.createElement('p');
    p.textContent=$(id).textContent;
    return p;
  });
  headingTip.replaceChildren(...paragraphs);
  headingTip.scrollTop=0;
  headingTip.hidden=false;
  positionHeadingTip();
}
const matrix=$('matrix');
const headingAt=el=>el?.closest?.('th[data-explain]');
matrix.addEventListener('pointerover',e=>{
  if(e.pointerType!=='touch')showHeadingTip(headingAt(e.target));
});
matrix.addEventListener('focusin',e=>showHeadingTip(headingAt(e.target)));
function leaveHeadingTip(e){
  if(!activeHeading || activeHeading.contains(e.relatedTarget) || headingTip.contains(e.relatedTarget))return;
  if(e.type==='pointerout' && activeHeading.contains(document.activeElement))return;
  hideHeadingTip();
}
matrix.addEventListener('pointerout',leaveHeadingTip);
matrix.addEventListener('focusout',leaveHeadingTip);
headingTip.addEventListener('pointerout',leaveHeadingTip);
document.addEventListener('keydown',e=>{if(e.key==='Escape')hideHeadingTip();});
document.addEventListener('scroll',positionHeadingTip,true);
window.addEventListener('resize',positionHeadingTip);
window.addEventListener('hashchange',render);
render();
if(!location.hash)history.replaceState(null,'',fragment(state));
