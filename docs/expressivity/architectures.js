'use strict';
const root=document.getElementById('architecture-atlas');
const h=value=>String(value).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const has=(obj,key)=>Object.hasOwn(obj,key);
const link=(href,label,cls='')=>'<a href="'+h(href)+'" class="'+h(cls)+'">'+h(label)+'</a>';
const gridLink=(panel,item,map='circuits')=>'index.html#'+new URLSearchParams({map,panel,item});
const variantLink=id=>link(gridLink('variant',id),specName(specVariant(id)));
const relationTypes={strict:'Proved separation',conditional:'Conditional separation',equal:'Equal decision languages',simulation:'One-way simulation',bound:'Shared upper bound'};
const statusLabel={unknown:evidenceLabels.unknown,open:evidenceLabels.open,searched:evidenceLabels.searched,na:evidenceLabels.na};
const siteName=(g,key)=>{const [r,c]=key.split('/');return [g.rows.find(x=>x[0]===r)[1],g.columns.find(x=>x[0]===c)[1]].join(' · ');};
function reading(s) {
  if(!s) return 'Outside this map';
  return s.label || (s.incomplete?'Definition incomplete':statusLabel[s.cell.kind] || statusInfo[s.cell.kind][2]);
}
function tone(s){
  if(!s || s.cell.kind==='na')return 'outside';
  if(statusLabel[s.cell.kind])return 'gap';
  if(s.cell.kind.startsWith('no-'))return 'negative';
  return s.label.includes('TC¹') || s.label.includes('TC⁰')?'blue':'green';
}
function current(){
  const q=new URLSearchParams(location.hash.slice(1)),a=q.get('arch'),arch=has(archNames,a)?a:'transformer';
  const collection=architectureIslands[arch], i=q.get('island'), island=has(collection,i)?i:'';
  const available=island?collection[island].charts:[];
  const axes=available.includes(q.get('axes'))?q.get('axes'):available[0] || '';
  const task=trackingIds.includes(q.get('task'))?q.get('task'):'xor', output=q.get('output')==='prefix'?'prefix':'final';
  const g=axes==='tracking'?trackingLandscape(arch,output):landscapes[axes];
  const point=k=>g && has(g.sites,q.get(k))?q.get(k):'';
  return {arch,island,axes,task,output,g,site:point('site'),compare:point('compare'),
    relation:g?.relations.includes(q.get('relation'))?q.get('relation'):'',view:q.get('view')==='text'?'text':'map'};
}
const smallMap=window.matchMedia('(max-width:680px)');
let state;
function url(changes={}){
  const v={...state,...changes};
  const q=new URLSearchParams();
  for(const key of ['arch','island','axes','site','compare','relation','task','output','view'])if(v[key])q.set(key,v[key]);
  return '#'+q;
}
const zoom=(island,axes,site='',relation='')=>url({island,axes,site,compare:'',relation});
const at=key=>url({site:key,compare:'',relation:'',...(state.axes==='tracking'?{task:key.split('/')[1]}:{})});
const mapMode=(name,value)=>'<a href="'+h(url({view:value}))+'" '+(state.view===value?'aria-current="true"':'')+'>'+name+'</a>';
function rich(text){
  const pattern=/\[([^\]]+)\]\(([^)]+)\)|\*\*([^*]+)\*\*|`([^`]+)`/g;
  let html='',end=0;
  for(const m of String(text).matchAll(pattern)){
    html+=h(text.slice(end,m.index));
    if(m[1]){
      const [file,id]=m[2].split('#');
      let href=m[2];
      if(file==='REFERENCES.md' && id)href=id==='search-scope'?gridLink('scope',''):gridLink('source',id);
      else if(!file && has(evidence.claims,id))href=gridLink('claim',id);
      html+=/^(?:https:\/\/|index\.html#|\.\.\/\.\.\/|REFERENCES\.md|MODELS\.md)/.test(href)?link(href,m[1]):h(m[1]);
    }else html+=m[3]?'<strong>'+h(m[3])+'</strong>':'<code>'+h(m[4])+'</code>';
    end=m.index+m[0].length;
  }
  return html+h(text.slice(end));
}
function sourceLink(id){
  const match=evidence.references[id].match(/\[[^\]]+\]\((https:\/\/[^)]+)\)/);
  return link(match[1],id.toUpperCase()+' · primary source ↗');
}
function evidenceItem(id){
  const c=evidence.claims[id];
  const paperLinks=[];
  for(const p of Object.values(papers)){
    if(!p.claims.includes(id))continue;
    const numbered=p.audit?.results.filter(r=>r.claims?.includes(id)) || [];
    if(numbered.length)for(const r of numbered)paperLinks.push(link('papers.html#paper='+p.number+'&item='+r.id,'Paper '+p.number+' · '+r.name));
    else paperLinks.push(link('papers.html#paper='+p.number,'Paper '+p.number));
  }
  const sources=[...c.citation.matchAll(/REFERENCES\.md#([\w-]+)/g)].map(m=>sourceLink(m[1]));
  return '<article class="citation"><b>'+link(gridLink('claim',id),c.label)+'</b><p>'+rich(c.statement)+'</p><p>'+rich(c.audit)+'</p><p>'+rich(c.lean)+'</p><div class="ref-links">'+
    [...sources,...paperLinks,...claimVariants[id].map(variantLink)].join('')+'</div></article>';
}
const chartHints={
 recurrentClass:'Asymptotic recurrent networks',ssmReadout:'Nonnegative diagonal recurrence',mask:'Soluble word problems',position:'Uniform language class',evaluator:'Circuit evaluation',simulation:'Circuit simulation',
 conversion:'Encoder simulation',feedback:'Logspace upper bound',pause:'Boolean decision class',iterations:'Decision languages',
 depth:'Uniform language class',decoder:'Recognition',tracking:'Exact group products',ssm:'Circuit simulation'
};
function controls(){
  const tracking=state.island==='tracking';
  return '<div class="atlas-tools"><nav aria-label="Architecture">'+Object.entries(archNames).map(([k,v])=>{
    const href=url({arch:k,island:tracking?'tracking':'',axes:tracking?'tracking':'',site:'',compare:'',relation:''});
    return '<a href="'+h(href)+'" '+(k===state.arch?'aria-current="page"':'')+'>'+h(v)+'</a>';
  }).join('')+'</nav><div class="task-controls"><label>Task overlay<select id="task"><option value=""'+(!tracking?' selected':'')+'>Architecture results</option>'+
    trackingIds.map(k=>'<option value="'+k+'" '+(tracking && state.task===k?'selected':'')+'>'+h(trackingTasks[k].name)+'</option>').join('')+
    '</select></label>'+(tracking?'<label>Output<select id="output"><option value="final">Final product</option><option value="prefix" '+(state.output==='prefix'?'selected':'')+'>All prefix products</option></select></label>':'')+'</div></div>';
}
const texture='<defs><marker id="arrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M0 0L10 5L0 10z" fill="#486f65"/></marker><pattern id="sea" width="21" height="18" patternUnits="userSpaceOnUse"><circle cx="2" cy="2" r=".85" fill="#aabbad" opacity=".7"/></pattern><pattern id="gap" width="7" height="7" patternUnits="userSpaceOnUse"><rect width="7" height="7" fill="#f4f0df"/><path d="M-1 1L1 -1M0 7L7 0M6 8L8 6" stroke="#b4a781" stroke-width="1"/></pattern></defs>';
const inks=['#d3e3c3','#d5e6e4','#ebdecb','#d8dfec','#e3e2ba'];
function coast(cx,cy,rx,ry,seed){
  const points=Array.from({length:40},(_,i)=>{
    const a=2*Math.PI*i/40,scale=1+.09*Math.sin(3*a+seed)+.055*Math.cos(6*a-seed)+.034*Math.sin(9*a+2*seed);
    return [cx+rx*scale*Math.cos(a),cy+ry*scale*Math.sin(a)];
  });
  const mid=(a,b)=>a.map((v,i)=>(v+b[i])/2);
  return 'M'+mid(points.at(-1),points[0]).join(' ')+points.map((p,i)=>' Q'+p.join(' ')+' '+mid(p,points[(i+1)%points.length]).join(' ')).join('')+' Z';
}
const svgLink=(href,label,inside,cls='')=>'<a class="map-hit '+cls+'" href="'+h(href)+'" aria-label="'+h(label)+'"><title>'+h(label)+'</title>'+inside+'</a>';
const svgText=(x,y,text,cls,anchor='start')=>'<text x="'+x+'" y="'+y+'" text-anchor="'+anchor+'" class="'+cls+'">'+h(text)+'</text>';
function overviewNodes(){
  const entries=Object.entries(architectureIslands[state.arch]);
  const positions=entries.length===3?[[194,140],[504,258],[809,130]]:entries.length>2?[[164,112],[497,105],[821,124],[310,328],[680,333]]:[[270,165],[717,210]];
  const nodes=entries.map(([key,v],i)=>{
    const [x,y]=positions[i];
    const pins=v.pins.map(([name,axes,point])=>{
      const target=(point||'').replace('{task}',state.task);
      const kind=target.startsWith('@')?archRelations[target.slice(1)].kind:'point';
      return {name,kind,href:zoom(key,axes,target.startsWith('@')?'':target,target.startsWith('@')?target.slice(1):'')};
    });
    return {name:v.name,href:zoom(key,v.charts[0]),pins,x,y,ink:inks[i]};
  });
  if(state.arch==='transformer')nodes.push(
    {name:'Softmax on soluble monoids?',href:zoom('attention','mask','soft/causal'),pins:[],x:183,y:224,frontier:true},
    {name:'Fixed-width latent feedback?',href:zoom('reasoning','feedback','vector/log'),pins:[],x:638,y:227,frontier:true}
  );
  return nodes;
}
function overviewMap(nodes){
  const narrow=smallMap.matches;
  const width=narrow?374:990,height=narrow?nodes.filter(n=>!n.frontier).length*166+nodes.filter(n=>n.frontier).length*56+26:nodes.length>3?448:368;
  return '<svg class="island-map" viewBox="0 0 '+width+' '+height+'" role="group" aria-label="Architecture islands and theorem landmarks">'+texture+
    '<rect width="100%" height="100%" fill="#eaf0e7"/><rect width="100%" height="100%" fill="url(#sea)"/>'+
    nodes.map(({name,href,pins,x,y,ink,frontier},i)=>{
      if(narrow){
        x=187+(i%2?10:-10);
        const islands=nodes.filter(n=>!n.frontier).length;
        y=frontier?islands*166+(i-islands)*56+35:i*166+91;
      }
      if(frontier)return svgLink(href,name,'<path d="'+coast(x,y,132,21,i)+'" fill="url(#gap)" stroke="#ab9670"/>'+svgText(x,y+4,name,'frontier-label','middle'),'gap-hit');
      const d=coast(x,y,147,76,i+.6);
      const shores=[15,8].map(size=>'<path d="'+d+'" fill="none" stroke="#c0ccbe" stroke-width="1" transform="translate('+x+' '+y+') scale('+(1+size/147)+' '+(1+size/76)+') translate('+(-x)+' '+(-y)+')"/>').join('');
      return svgLink(href,'Explore '+name,shores+'<path d="'+d+'" fill="'+ink+'" stroke="#86998a" stroke-width="1.4"/>'+
        svgText(x,y-(pins.length>2?28:17),name,'island-title','middle'))+pins.map((p,j)=>{
        const mark={strict:'<path d="M-5 -6v12 M-2 -6v12" stroke="#944829" stroke-width="2"/>',conditional:'<path d="M-3 -7v14" stroke="#944829" stroke-width="3" stroke-dasharray="3 2"/>',equal:svgText(0,4,'≡','pin-mark','middle')}[p.kind] || '<circle r="3.5" fill="#285042"/>';
        return svgLink(p.href,p.name,'<g transform="translate('+(x-103)+' '+(y+(pins.length>2?-5:6)+j*22)+')"><rect x="-7" y="-12" width="212" height="21" fill="transparent"/>'+mark+svgText(10,4,p.name,'pin-label')+'</g>');
      }).join('');
    }).join('')+'</svg>';
}
function overviewList(nodes){
  return '<div class="text-islands">'+nodes.map(n=>'<article><h3>'+link(n.href,n.name)+'</h3>'+n.pins.map(p=>link(p.href,p.name)).join('')+'</article>').join('')+'</div>';
}
function legend(){
  return '<div class="map-key"><span><i class="sample known"></i>Indexed result</span><span><i class="sample hatched"></i>Research gap</span><span><i class="sample strict"></i>Proved separation</span><span><i class="sample conditional"></i>Conditional separation</span><span>≡ Equal decision class</span><span>→ Simulation</span></div>';
}
function lineText(x,y,text,cls,limit=24){
  const lines=[''];
  for(const word of text.split(' ')){
    const last=lines.length-1;
    if(lines[last] && lines[last].length+word.length>=limit)lines.push(word);
    else lines[last]+=(lines[last]?' ':'')+word;
  }
  return lines.map((s,i)=>svgText(x,y+(i-(lines.length-1)/2)*16,s,cls,'middle')).join('');
}
function configMap(g){
  const cw=250, left=175,top=93,rh=112;
  const width=left+cw*g.columns.length+18,height=top+rh*g.rows.length+13;
  const loc=key=>{
    const [r,c]=key.split('/');
    return [left+cw*(.5+g.columns.findIndex(v=>v[0]===c)),top+rh*(.5+g.rows.findIndex(v=>v[0]===r))];
  };
  const cells=[];
  for(const [r] of g.rows)for(const [c] of g.columns){
    const id=coordinate(r,c),s=g.sites[id],[x,y]=loc(id),selected=state.site===id || state.compare===id;
    if(!s){cells.push(svgText(x,y,'Outside this slice','outside-text','middle'));continue;}
    const color=tone(s),label=reading(s);
    const detail=evidenceText(cellEvidence(s.cell),s.cell.condition) || '';
    cells.push(svgLink(at(id),siteName(g,id)+' · '+label+' '+detail,
      '<rect x="'+(x-cw/2+3)+'" y="'+(y-38)+'" width="'+(cw-6)+'" height="76" rx="6" class="region '+color+(selected?' chosen':'')+(state.axes==='tracking' && state.task===c?' active-task':'')+'"/>'+
      lineText(x,y-(detail?5:0),label,'region-title',cw/7.8)+(detail?lineText(x,y+20,detail,'region-meta',cw/6):''),selected?'chosen':''));
  }
  const edges=g.relations.map(id=>{
    const r=archRelations[id],a=loc(r.from),b=loc(r.to);
    const x=(a[0]+b[0])/2,y=(a[1]+b[1])/2;
    const style=r.kind==='strict'?'solid':r.kind;
    const vertical=a[1]===b[1],label=r.kind==='equal'?'≡ '+r.name:r.name;
    const ly=vertical?y+46:y+4;
    const path=vertical?'M'+x+' '+(y-37)+' v74':a[0]===b[0]?'M'+(x-cw/2+6)+' '+y+' h'+(cw-12):
      'M'+(a[0]+(b[0]-a[0])*.34)+' '+(a[1]+(b[1]-a[1])*.34)+' L'+(a[0]+(b[0]-a[0])*.66)+' '+(a[1]+(b[1]-a[1])*.66);
    return svgLink(url({relation:id,site:'',compare:''}),relationTypes[r.kind]+' · '+r.name,
      '<path class="border '+style+'" d="'+path+'" '+(r.kind==='simulation'?'marker-end="url(#arrow)"':'')+'/>'+
      '<rect class="edge-plate" x="'+(x-label.length*3.8-7)+'" y="'+(ly-12)+'" width="'+(label.length*7.6+14)+'" height="19" rx="7"/>'+svgText(x,ly+1,label,'edge-name','middle'));
  }).join('');
  return '<svg role="group" aria-label="Configuration map" class="coordinate-map" viewBox="0 0 '+width+' '+height+'">'+texture+
    '<rect width="'+width+'" height="'+height+'" fill="#f3f4e9"/>'+svgText(left,24,g.axes[1],'axis-name')+
    svgText(12,66,g.axes[0],'axis-name')+g.columns.map(([c,label],j)=>svgText(left+cw*(j+.5),66,label,'axis-value','middle')).join('')+
    g.rows.map(([r,label],i)=>lineText(left/2,top+rh*(i+.5),label,'axis-value',21)).join('')+cells.join('')+edges+'</svg>';
}
function configText(g){
  return '<ul class="site-list">'+Object.entries(g.sites).map(([key,s])=>'<li>'+link(at(key),siteName(g,key))+' <span>'+h(reading(s))+' '+h(evidenceText(cellEvidence(s.cell),s.cell.condition))+'</span></li>').join('')+'</ul>';
}
function relationLinks(g){
  if(!g.relations.length)return '';
  return '<div class="rel-links">'+g.relations.map(id=>{
    const r=archRelations[id];return link(url({site:'',compare:'',relation:id}),relationTypes[r.kind]+' · '+r.name,'rel '+r.kind);
  }).join('')+'</div>';
}
const resolved=s=>{const v=specVariant(s.variant);return specification(v.base,v);};
function sharedFields(g){
  const all=Object.values(g.sites).map(resolved);
  const fields=Object.entries(all[0].values).filter(([key,val])=>val!==unindexed && val!==inapplicable && all.every(s=>key==="mask"?AtlasMasks.idFor(s.values[key])===AtlasMasks.idFor(val):s.values[key]===val));
  return '<details class="fixed-details"><summary>Shared specification fields ('+fields.length+')</summary><dl class="fields">'+fields.map(([k,v])=>'<div><dt>'+h(evidence.fieldDictionary[k].label)+'</dt><dd>'+h(k==='architecture'?evidence.transformerArchitectures.options[v]?.label ?? 'Unspecified by source':k==='mask'?AtlasMasks.indexed(v):v)+'</dd></div>').join('')+'</dl></details>';
}
function fieldTable(s){
  const spec=resolved(s);
  return '<details><summary>Configuration fields and notation</summary><dl class="fields">'+Object.entries(spec.values).filter(([k,v])=>k==='architecture' || v!==unindexed).map(([k,v])=>
    '<div><dt>'+h(evidence.fieldDictionary[k].label)+'</dt><dd>'+h(k==='architecture'?spec.architecture.text:k==='mask'?AtlasMasks.indexed(v):v)+'</dd></div>').join('')+
    Object.entries(spec.vars).map(([k,v])=>'<div><dt>'+h(k)+'</dt><dd>'+h(v)+'</dd></div>').join('')+'</dl></details>';
}
function differences(g,left,right){
  const a=resolved(g.sites[left]),b=resolved(g.sites[right]);
  const rows=[];
  for(const [group,label] of [['values',''],['vars','Variable ']])for(const k of new Set([...Object.keys(a[group]),...Object.keys(b[group])])){
    const av=a[group][k] ?? inapplicable,bv=b[group][k] ?? inapplicable;
    if(k==='mask' && AtlasMasks.idFor(av)===AtlasMasks.idFor(bv))continue;
    if(av!==bv) rows.push([label+(group==='values'?evidence.fieldDictionary[k].label:k),k==="architecture"?a.architecture?.text ?? av:k==="mask"?AtlasMasks.indexed(av):av,k==="architecture"?b.architecture?.text ?? bv:k==="mask"?AtlasMasks.indexed(bv):bv]);
  }
  const sameTask=state.axes==='tracking' && left.split('/')[1]===right.split('/')[1] &&
    !statusLabel[g.sites[left].cell.kind] && g.sites[left].cell.kind===g.sites[right].cell.kind && g.sites[left].cell.condition===g.sites[right].cell.condition;
  const cards=[left,right].map(k=>variantLink(g.sites[k].variant)).join('');
  return '<h3>Configuration differences</h3><div class="ref-links">'+cards+'</div>'+(sameTask?'<p>Shared task answer for the selected group and output mode.</p>':'')+
    '<div class="diff-scroll"><table class="diff"><thead><tr><th>Field</th><th>'+h(siteName(g,left))+'</th><th>'+h(siteName(g,right))+'</th></tr></thead><tbody>'+
    rows.map(([k,av,bv])=>'<tr><th>'+h(k)+'</th><td>'+h(av)+'</td><td>'+h(bv)+'</td></tr>').join('')+'</tbody></table></div>'+
    (!rows.length?'<p>These locations use the same indexed model specification.</p>':'');
}
function comparisonControl(g,key){
  return '<label class="compare">Compare this location with<select id="compare"><option value="">Choose a configuration</option>'+
    Object.keys(g.sites).filter(k=>k!==key).map(k=>'<option value="'+h(k)+'" '+(state.compare===k?'selected':'')+'>'+h(siteName(g,k))+'</option>').join('')+'</select></label>';
}
function relationPanel(g,id){
  const r=archRelations[id];
  return '<div class="inspector" id="selection"><div class="crumb">'+relationTypes[r.kind]+'</div><h2>'+h(r.name)+'</h2><p>'+h(r.text)+'</p><div class="ref-links">'+
    [link(at(r.from),siteName(g,r.from)),link(at(r.to),siteName(g,r.to)),...r.refs.map(sourceLink)].join('')+'</div>'+
    (r.task?'<p>'+h(trackingTasks[r.task].complexity)+' '+link(gridLink('task',r.task,'tracking'),'PARITY task and encoding')+'</p>':'')+
    differences(g,r.from,r.to)+'<h3>Evidence</h3>'+r.ids.map(evidenceItem).join('')+'</div>';
}
function sitePanel(g,key){
  const s=g.sites[key],c=s.cell;
  const task=state.axes==='tracking'?key.split('/')[1]:'';
  const relevant=g.relations.filter(id=>[archRelations[id].from,archRelations[id].to].includes(key));
  return '<section id="selection" class="inspector"><div class="crumb">'+h(chartHints[state.axes])+' / '+h(statusInfo[c.kind][1] || 'Research setting')+'</div><h2>'+h(siteName(g,key))+'</h2>'+
    '<p class="answer">'+h(reading(s))+' · '+h(evidenceText(cellEvidence(c),c.condition))+'</p><div class="ref-links">'+variantLink(s.variant)+
    (task?link('index.html#'+new URLSearchParams({map:'tracking',output:state.output,row:'track-'+key.split('/')[0],column:task,panel:'cell'}),'Open corresponding task cell'):'')+'</div>'+
    (c.note?'<p>'+rich(c.note)+'</p>':'')+(c.steps?'<h3>Derivation</h3><ol>'+c.steps.map(v=>'<li>'+rich(v)+'</li>').join('')+'</ol>':'')+
    (c.gap?'<h3>'+h(statusLabel[c.kind])+'</h3>'+evidence.gaps[c.gap].map(s=>'<p>'+rich(s)+'</p>').join('')+link(gridLink('gap',c.gap),'Research record'):'')+
    (s.incomplete?'<p><strong>Definition incomplete.</strong> Specify the rounding point, next-vector primitive and stopping rule.</p>':'')+
    (c.kind==='unknown'?'<p>Does this configuration satisfy “'+h(g.question)+'” under the assumptions above? The atlas has no indexed answer for this location.</p>':'')+
    (c.gap==='g-vector'?'<h3>Nearest indexed results</h3>'+link(at('token/log'),'Fixed width · discrete tokens')+' · '+link(zoom('reasoning','iterations','vector/log'),'Polynomial width · latent vectors'):'')+
    (c.ids || []).map(evidenceItem).join('')+fieldTable(s)+relationLinks({...g,relations:relevant})+
    comparisonControl(g,key)+(state.compare?differences(g,key,state.compare):'')+'</section>';
}
function allVariants(){
  const relevant=v=>{
    const isSSM=v.base.startsWith('s04') || v.base==='svh';
    return state.arch==='ssm'?isSSM:state.arch==='transformer'?families[v.base].type==='transformer':
      families[v.base].type==='recurrent' && (!isSSM || v.base==='s04-rnn');
  };
  const vs=Object.values(variants).filter(relevant).sort((a,b)=>specName(a).localeCompare(specName(b)));
  return '<details class="catalog"><summary>All indexed configurations ('+vs.length+')</summary><ul>'+vs.map(v=>'<li>'+variantLink(v.id)+'</li>').join('')+'</ul></details>';
}
function render(){
  state=current();
  const {arch,island,axes,g,site:key,relation}=state, entry=architectureIslands[arch][island];
  const heading=entry?entry.name:archNames[arch];
  let body;
  if(!entry){
    const nodes=overviewNodes();
    body=state.view==='text'?overviewList(nodes):overviewMap(nodes);
  }else{
    body='<nav class="chart-nav" aria-label="Configuration maps">'+entry.charts.map(k=>{
      const label=k==='tracking'?'Group products':landscapes[k].title;
      return '<a href="'+h(zoom(island,k))+'" '+(axes===k?'aria-current="true"':'')+'>'+h(label)+'</a>';
    }).join('')+'</nav><h2 class="question">'+h(g.question)+'</h2><div class="fixed-scope">'+h(g.fixed)+sharedFields(g)+'</div>'+
      (axes==='tracking'?'<p class="tracking-info">'+link(gridLink('task',state.task,'tracking'),trackingTasks[state.task].name)+' · '+h(trackingTasks[state.task].bound)+'</p>':'')+
      (state.view==='text'?configText(g):'<div class="plane-scroll" tabindex="0" aria-label="Scrollable configuration map">'+configMap(g)+'</div>')+relationLinks(g);
  }
  const overview=url({island:'',axes:'',site:'',compare:'',relation:''});
  root.innerHTML='<div class="atlas-crumb">Neural Expressivity Atlas <span>/</span> Architectures'+(entry?' <span>/</span> '+link(overview,archNames[arch]):'')+'</div>'+
    '<header class="arch-title"><h1>'+h(heading)+'</h1><nav class="view-switch" aria-label="Display">'+mapMode('Map','map')+mapMode('Text','text')+'</nav></header>'+
    controls()+'<div class="map-frame">'+body+'</div>'+legend()+
    (!entry?'<p class="reading-note">Select an island to explore its assumptions, or a landmark to inspect the evidence. Island size and distance are for navigation.</p>':'')+
    (relation?relationPanel(g,relation):key?sitePanel(g,key):'')+(!entry?allVariants():'');
  document.title=heading+' · Neural Expressivity Atlas';
  if(axes==='tracking' && smallMap.matches){
    const scroll=root.querySelector('.plane-scroll'), active=scroll?.querySelector('.active-task');
    if(active)scroll.scrollLeft+=active.getBoundingClientRect().left-scroll.getBoundingClientRect().left-
      (scroll.clientWidth-active.getBoundingClientRect().width)/2;
  }
}
root.addEventListener('change',e=>{
  const {id,value}=e.target;
  if(id==='task')location.hash=value?url({island:'tracking',axes:'tracking',task:value,site:state.site && state.axes==='tracking'?state.site.split('/')[0]+'/'+value:'',compare:'',relation:''}):url({island:'',axes:'',site:'',compare:'',relation:''});
  if(id==='output')location.hash=url({output:value});
  if(id==='compare')location.hash=url({compare:value});
});
window.addEventListener('hashchange',()=>{
  render();
  const target=document.querySelector('#selection') || root.querySelector('h1');
  target.tabIndex=-1;target.focus({preventScroll:true});target.scrollIntoView({block:'start'});
});
smallMap.addEventListener('change',render);
render();
