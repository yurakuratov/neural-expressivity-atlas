'use strict';
const esc = value => String(value).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const anchor = (href,label,cls='') => '<a class="'+esc(cls)+'" href="'+esc(href)+'">'+esc(label)+'</a>';
const route = (paper,options={}) => '#'+new URLSearchParams({paper:paper.number,...options});
const sectionLink = (p,section,text) => anchor(route(p,{section}),text);
const nodeLink = (p,node) => anchor(route(p,{item:node.id}),node.name);
const allNodes = p => [...p.audit.results,...p.audit.constructions];
const category = {
  checked:{name:'Lean checked',match:r=>['counterexample','proved'].includes(r.verdict)},
  proved:{name:'Proved in the stated Lean model',match:r=>r.verdict==='proved'},
  errors:{name:'Errors found',match:r=>r.verdict==='counterexample'},
  corrected:{name:'Corrected statements proved',match:r=>Boolean(r.correction?.length)}
};
const paperCategories = p => p.audit?.format==='source-map' ? {
  checked:category.checked,proved:category.proved,errors:{name:'Statement counterexamples',match:category.errors.match},
  partial:{name:'Partial results',match:r=>r.verdict==='partial'}
} : category;
const note = p => p.audit?.format==='source-map'
  ? 'All '+p.audit.results.length+' numbered statements have source records. Lean coverage counts completed proofs and statement counterexamples. Partial results can contain checked proof steps.'
  : overlap;
const edgeLabels={uses:'Published dependency',reuse:'Reused construction',disputed:'Disputed dependency',alternative:'Alternative Lean proof'};
const overlap='Counts overlap. Lean coverage includes checked counterexamples. Errors count numbered lemmas with a counterexample under the stated interpretation. A corrected statement leaves that lemma in the error count.';

function counts(p) {
  const results=p.audit.results;
  const total=id=>results.filter(paperCategories(p)[id].match).length;
  return '<div class="paper-counts">'+Object.entries(paperCategories(p)).map(([id,f])=>{
    let value=String(total(id));
    if(id==='checked')value+='/'+results.length;
    if(p.audit.format==='source-map' && id==='errors' && !total(id) && results.some(r=>r.verdict==='pending'||r.verdict==='partial')) value='In review';
    const detail={checked:'numbered results',errors:p.audit.format==='source-map'?'under the recorded interpretation':'numbered lemmas',corrected:'of the '+total('errors')+' lemmas with errors'}[id] || '';
    return '<a href="'+esc(route(p,{section:'results',filter:id}))+'"><span>'+esc(f.name)+'</span><strong>'+value+'</strong><small>'+esc(detail)+'</small></a>';
  }).join('')+'</div>';
}
function inline(text,audit) {
  const tokens=/\[([^\]]+)\]\[([^\]]+)\]|\*\*([^*]+)\*\*|`([^`]+)`/g;
  let html='',end=0;
  for(const m of text.matchAll(tokens)){
    html+=esc(text.slice(end,m.index));
    if(m[1])html+=anchor(audit.declarations[m[2]].href,m[1]);
    else html+=m[3]?'<strong>'+esc(m[3])+'</strong>':'<code>'+esc(m[4])+'</code>';
    end=m.index+m[0].length;
  }
  return html+esc(text.slice(end));
}
function tags(r){
  if(['pending','partial','literature','obstruction'].includes(r.verdict || r.status))
    return '<span class="paper-tag">'+({pending:evidenceLabels.awaiting,partial:'Partial proof',literature:'Literature prerequisite · Awaiting Lean',obstruction:'Checked proof issue'}[r.verdict || r.status])+'</span>';
  const issue=(r.verdict || r.status)==='counterexample';
  return '<span class="paper-tag '+(issue?'error':'proved')+'">'+((issue?'Counterexample · ':'')+evidenceLabels[paperEvidence(r)])+'</span>'+
    (r.correction?'<span class="paper-tag repair">Corrected statement proved</span>':'')+
    (r.alternative?'<span class="paper-tag repair">'+(r.alternative==='generator'?'Alternative Lean construction':'Independent Lean proof')+'</span>':'');
}
function metadata(p){return '<p class="byline">'+esc(p.authors)+' <span>· '+esc(p.versionLabel)+'</span></p>';}
function library(){
  return '<header class="paper-title"><div class="crumb">Neural Expressivity Atlas</div><h1>Papers</h1></header>'+
    '<div class="paper-list">'+Object.values(papers).sort((a,b)=>a.number.localeCompare(b.number)).map(p=>
      '<article><div class="paper-number">'+p.number+'</div><div><h2>'+anchor(route(p),p.title)+'</h2>'+metadata(p)+
      (p.audit?counts(p)+'<p class="paper-note">' +note(p)+'</p>':p.number==='45'?'<p class="pending">Survey · formal languages</p>':'<p class="pending">Result inventory pending</p>')+'</div></article>').join('')+'</div>';
}
function sources(p){
  return '<div class="source-links">'+[anchor(p.pdf,'Paper PDF'),...(p.tex?[anchor(p.sourceUrl,'Versioned source')]:[]),
    anchor(p.recordUrl,p.versionLabel),...(p.audit?[anchor(p.audit.audit,'Full audit (RESULTS.md)')]:[])].join('')+'</div>';
}
function header(p,section,node){
  const links=p.audit?[['overview','Overview'],['results','Results'],['definitions','Definitions'],['map','Proof map']]:[['overview','Overview']];
  if(p.number==='45')links.push(['prose','Beyond Table 1']);
  return '<header class="paper-title"><div class="crumb">'+anchor('papers.html','Papers')+' / Paper '+p.number+'</div><h1>'+esc(p.title)+'</h1>'+metadata(p)+'</header>'+
    '<nav class="paper-tabs" aria-label="Paper sections">'+links.map(([key,label])=>
      '<a href="'+esc(route(p,{section:key}))+'"'+((node?(node.verdict?'results':'map'):section)===key?' aria-current="page"':'')+'>'+label+'</a>').join('')+'</nav>';
}
function atlasLink(panel,id,label,map){
  const q=new URLSearchParams({map,panel,item:id});
  return anchor('index.html#'+q,label);
}
function modelLink(id){
  const variant=specVariant(id);
  const row=modelRows[id] || Object.values(modelRows).find(r=>r.base===variant.base);
  return atlasLink('variant',id,specName(variant),row.map);
}
function claimLink(id){
  const claim=evidence.claims[id], row=Object.values(modelRows).find(r=>r.base===claim.model);
  return atlasLink('claim',id,claim.label,row.map);
}
function claimList(ids){
  return '<ul class="claim-list">'+ids.map(id=>{
    const config=globalThis.atlasCatalog?.legacyConfigurations?.[id];
    return '<li>'+claimLink(id)+' <span>'+esc(evidence.claims[id].statement.replace(/\*\*/g,''))+'</span>'+
      (config?' · '+anchor('../../'+config,'Explore setup'):'')+'</li>';
  }).join('')+'</ul>';
}
function surveyTable() {
  return Object.entries(stroblTableOne).map(([group, rows])=>{
    const body=rows.map(([id, columns, source, author, scope])=>{
      const row=modelRows[id];
      const cells=columns.map(column=>{
        const url=new URLSearchParams({map:row.map,row:id,column,panel:'cell'});
        const [symbol]=statusInfo[row.cells[column].kind], label=evidenceText(cellEvidence(row.cells[column]),row.cells[column].condition);
        return anchor('index.html#'+url,symbol+' '+label+' · '+predicates[column][1]);
      });
      const cited=papers[source.slice(1)];
      const sourceHref=cited ? route(cited) : 'index.html#'+new URLSearchParams({map:row.map,panel:'source',item:source});
      return '<tr><th scope="row">'+anchor(sourceHref,author)+'</th><td>'+cells.join('<br>')+'</td><td>'+esc(scope)+'</td></tr>';
    });
    return '<h3>'+esc(group)+'</h3><table class="survey-claims"><thead><tr><th>Primary source</th><th>Atlas cell</th><th>Assumptions and interpretation</th></tr></thead><tbody>'+body.join('')+'</tbody></table>';
  }).join('');
}
function surveyProse(){
  return '<h2>Beyond Table 1</h2><p>Select a survey passage to read it in the pinned LaTeX. The evidence links lead to the original result, its atlas cell, or the experiment behind an observation.</p>'+
    Object.entries(evidence.surveyProse).map(([group,rows])=>'<h3>'+esc(group)+'</h3><dl class="survey-prose">'+rows.map(({passage,assessment,sources})=>
      '<dt>'+anchor(passage[1],passage[0])+'</dt><dd><p>'+esc(assessment)+'</p><div class="source-links">'+sources.map(([label,href])=>anchor(href,label)).join('')+'</div></dd>'
    ).join('')+'</dl>').join('');
}
function overview(p){
  const a=p.audit;
  let content=sources(p)+'<p class="paper-note">'+esc(p.edition)+'</p>';
  if(p.number==='45')return content+'<h2>Formal languages</h2><p>Table 1 compares transformer models and §6 reviews their expressivity. The atlas follows those citations to the original theorem statements.</p><div class="source-links">'+
    sectionLink(p,'prose','Survey results beyond Table 1')+anchor('index.html#map=formal','Word recognition')+anchor('index.html#map=generation','Next-token generation')+anchor('index.html#map=languageClasses','Language-class bounds')+'</div><h2>Table 1 · claims and assumptions</h2><p>Follow each cell to its primary theorem, model and evidence status.</p>'+surveyTable();
  if(p.number==='48')content+='<p>The published precision lower bound in Theorem 4.3 is disputed. '+
    anchor('index.html#map=formal&row=fl-strict&column=boundedDyck&panel=cell','Compare the bounded-Dyck construction and the disputed lemma')+'.</p>';
  if(a){
    const date=a.buildDate && new Intl.DateTimeFormat('en-GB',{day:'numeric',month:'long',year:'numeric',timeZone:'UTC'}).format(new Date(a.buildDate+'T00:00:00Z'));
    content+='<h2>Proof status</h2>'+counts(p)+'<p class="paper-note">' +note(p)+'</p>'+
      '<h2>Verification record</h2><p>'+ (date?'<strong>Build performed on '+date+'.</strong> ':'')+inline(a.buildRecord[0].toUpperCase()+a.buildRecord.slice(1),a)+'</p>';
  }else if(!p.claims.length){
    return content+'<h2>Result inventory pending</h2>'+((Number(p.number)>=62 && Number(p.number)<=67)?'<p>The Strobl survey discusses this work as experimental or methodological evidence. '+anchor('#paper=45&section=prose','Read the survey comparison')+'.</p>':'');
  }else content+='<h2>Result inventory pending</h2><p>The atlas currently indexes individual claims from this paper.</p>';
  return content+'<h2>Claims in the model grids</h2>'+claimList(p.claims);
}
function results(p,filter){
  const records=filter?p.audit.results.filter(paperCategories(p)[filter].match):p.audit.results;
  return '<h2>Numbered results</h2><nav class="paper-filters" aria-label="Filter results">'+
    [['','All'],...Object.entries(paperCategories(p)).map(([id,v])=>[id,v.name])].map(([id,name])=>
      '<a href="'+esc(route(p,{section:'results',...(id?{filter:id}:{})}))+'"'+(id===filter?' aria-current="true"':'')+'>'+esc(name)+'</a>').join('')+'</nav>'+
    '<p class="paper-note">'+records.length+' of '+p.audit.results.length+' numbered results</p><ol class="result-list">'+
    records.map(r=>'<li><div><a href="'+esc(route(p,{item:r.id}))+'"><b>'+esc(r.name)+'</b> '+esc(r.title)+'</a><small>'+esc(r.section)+'</small></div><div>'+tags(r)+'</div></li>').join('')+'</ol>';
}
function texSource(src){
  return '<details><summary>Statement in the pinned LaTeX</summary><pre>'+esc(src.excerpt)+'</pre>'+
    anchor(src.href,'Open '+src.href.split('/').pop().replace('#L',' · line '))+'</details>';
}
function definitions(p){
  return '<h2>Definitions</h2><ol class="definition-list">'+p.audit.definitions.map(d=>
    '<li><h3>'+esc(d.name)+'</h3><p>'+esc(d.summary)+'</p>'+texSource(d.source)+'</li>').join('')+'</ol>';
}
function dependencies(p,id){
  const nodes=new Map(allNodes(p).map(node=>[node.id,node]));
  const edges=p.audit.edges.filter(([a,b])=>!id || a===id || b===id);
  return '<ul class="dependencies">'+edges.map(([a,b,kind])=>'<li data-kind="'+kind+'"><span class="edge-label">'+edgeLabels[kind]+'</span><span>'+
    nodeLink(p,nodes.get(a))+' <span aria-label="is used by">→</span> '+nodeLink(p,nodes.get(b))+(p.audit.edgeSources?' · '+anchor(p.audit.edgeSources[a+'/'+b].href,p.audit.edgeSources[a+'/'+b].label || 'Source passage'):'')+'</span></li>').join('')+'</ul>';
}
function mapPage(p){
  const a=p.audit,[width,height]=a.mapSize;
  const hotspots=allNodes(p).map(n=>{
    const [x,y,h=1.62]=n.box;
    const scope=n.directions?' · '+n.mapScope+' · '+n.directions.map(d=>d.mapRelation+' '+d.mapVerdict).join(' · '):'';
    return '<a aria-label="'+esc((n.mapLabel || n.name)+' · '+n.title+scope)+'" title="'+esc(n.name)+'" href="'+esc(route(p,{item:n.id}))+
      '" style="left:'+(x-2.7)/width*100+'%;top:'+(y-h/2)/height*100+'%;width:'+5.4/width*100+'%;height:'+h/height*100+'%"></a>';
  }).join('');
  return '<h2>Proof map</h2><p>Arrows point from a prerequisite to the proof that uses it. Select a numbered result or construction to inspect its evidence.</p>'+
    '<div class="source-links">'+['pdf','png','tex'].map(ext=>anchor(a.artifacts[ext],'Map '+ext.toUpperCase())).join('')+'</div>'+
    '<div class="map-scroll"><div class="paper-map"><img src="'+esc(a.artifacts.png)+'" alt="Paper proof dependencies. The linked nodes and the dependency list below provide the text equivalent.">'+hotspots+'</div></div>'+
    allNodes(p).filter(n=>n.directions).map(n=>'<h3>'+esc(n.mapLabel || n.name)+' · '+esc(n.mapScope)+'</h3><ul>'+
      n.directions.map(d=>'<li>'+esc(d.name)+' · '+anchor(a.declarations[d.proof].href,d.mapVerdict+' in Lean')+'</li>').join('')+
      '</ul><p>'+esc(n.remaining)+'</p>').join('')+
    '<h2>Dependencies</h2>'+dependencies(p)+
    '<h2>Map nodes</h2><div class="node-links">'+allNodes(p).map(n=>nodeLink(p,n)).join('')+'</div>';
}
function leanDetails(p,refs){
  return [...new Set(refs)].map(key=>{
    const decl=p.audit.declarations[key];
    return '<details><summary><code>'+esc(decl.name)+'</code></summary>'+(decl.build?'<small>'+esc(decl.build)+'</small>':'')+'<pre>'+esc(decl.signature)+'</pre>'+anchor(decl.href,'Open Lean proof · '+decl.name)+'</details>';
  }).join('');
}
function itemPage(p,r){
  const a=p.audit;
  let body='<div class="item-title"><div class="crumb">'+esc(r.name)+(r.section?' · '+esc(r.section):'')+'</div><h2>'+esc(r.title)+'</h2></div>';
  if(r.verdict){
    body+='<div>'+tags(r)+'</div><h3>Published claim</h3><p>'+inline(r.claim,a)+(r.bound?' '+esc(r.bound):'')+'</p>'+texSource(r.source)+
      '<h3>Published argument</h3><p>'+inline(r.argument,a)+'</p><h3>Lean evidence and scope</h3><p>'+inline(r.lean,a)+'</p>';
    if(r.correction)body+='<h3>Corrected statement</h3><p>'+esc(r.repair)+'</p>'+leanDetails(p,r.correction);
    if(r.remaining)body+='<h3>Remaining question</h3><p>'+esc(r.remaining)+'</p>';
  }else if(r.source)body+=tags(r)+'<p>'+esc(r.claim)+'</p>'+texSource(r.source);
  else body+='<p>Alternative Lean construction</p>';
  if(['atlas','literature'].includes(paperEvidence(r)) &&
      !Object.values(globalThis.atlasCatalog?.results || {}).some(record=>
        record.paper===p.number && record.item===r.id && record.verification==='Setup checked'))
    body+='<p>Lean declaration checked · Setup check pending</p>';
  if(r.links?.length)body+='<div class="source-links">'+r.links.map(([label,href])=>anchor(href,label)).join('')+'</div>';
  for(const d of r.directions || [])body+='<h3 id="direction-'+(d.mapRelation==='TIME ⊆ AHAT'?'reverse':'upper')+'">'+esc(d.name)+'</h3><p><strong>'+esc(d.status)+'.</strong> '+esc(d.text)+'</p>'+anchor(a.declarations[d.proof].href,'Lean proof · '+d.proof)+texSource(d.source);
  for(const id of r.related || [])body+=nodeLink(p,allNodes(p).find(n=>n.id===id));
  for(const src of r.passages || [])body+=texSource(src);
  body+='<h3>Lean declarations</h3>'+leanDetails(p,r.refs.filter(ref=>!r.correction?.includes(ref)));
  if(a.edges.some(([x,y])=>x===r.id || y===r.id))body+='<h3>Proof dependencies</h3>'+dependencies(p,r.id);
  const claims=r.claims || [], models=new Set(claims.flatMap(id=>claimVariants[id]));
  if(r.model)models.add(r.model);
  if(claims.length || models.size)body+='<h3>In the model grids</h3><div class="node-links">'+claims.map(claimLink).join('')+[...models].map(modelLink).join('')+'</div>';
  return body+'<nav class="source-links">'+sectionLink(p,'results','All results')+sectionLink(p,'map','Proof map')+'</nav>';
}
function renderPapers(){
  const q=new URLSearchParams(location.hash.slice(1)), p=papers[q.get('paper')];
  const main=document.getElementById('paper-content');
  if(!p || !Object.hasOwn(papers,q.get('paper'))){
    main.innerHTML=library();
    document.title='Papers · Neural Expressivity Atlas';
  }else{
    const section=q.get('section') || 'overview';
    const item=p.audit && allNodes(p).find(n=>n.id===q.get('item'));
    const filter=p.audit && Object.hasOwn(paperCategories(p),q.get('filter'))?q.get('filter'):'';
    let body;
    if(item)body=itemPage(p,item);
    else if(section==='prose' && p.number==='45')body=surveyProse();
    else if(section==='results' && p.audit)body=results(p,filter);
    else if(section==='definitions' && p.audit)body=definitions(p);
    else if(section==='map' && p.audit)body=mapPage(p);
    else body=overview(p);
    const registered=Object.entries(globalThis.atlasCatalog?.results || {}).filter(([,r])=>
      r.paper===p.number && (!item || r.item===item.id));
    if(registered.length)body+='<h2>Registered claims</h2><ul>'+registered.map(([id,r])=>
      '<li>'+anchor('../../result-'+id+'.html',r.title)+' · '+esc(r.label)+' · '+esc(r.verification)+(r.configure?' · '+anchor('../../'+r.configure,'Explore setup'):'')+'</li>').join('')+'</ul>';
    const auditConfig=item && globalThis.atlasCatalog?.auditConfigurations?.[p.number]?.[item.id];
    if(auditConfig) body+='<p>'+anchor('../../'+auditConfig,'Explore this result’s setup')+'</p>';
    main.innerHTML=header(p,section,item)+'<div class="paper-body">'+body+'</div>';
    if(item && q.get('direction')==='reverse') document.getElementById('direction-reverse')?.scrollIntoView();
    document.title=(item?item.name+' · ':'')+p.title+' · Neural Expressivity Atlas';
  }
}
window.addEventListener('hashchange',()=>{
  renderPapers();
  if(new URLSearchParams(location.hash.slice(1)).get('direction')==='reverse') return;
  const heading=document.querySelector('.item-title h2') || document.querySelector('.paper-title h1');
  heading.tabIndex=-1;
  heading.focus({preventScroll:true});
  window.scrollTo(0,0);
});
renderPapers();
