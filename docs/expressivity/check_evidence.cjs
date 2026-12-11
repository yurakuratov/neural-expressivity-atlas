// Run with Node from any directory. Check the same records the offline matrix reads.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const scripts = ['evidence.js', 'maps.js', 'tracking.js', 'specifications.js', 'paper-data.js'].map(name =>
  fs.readFileSync(path.join(__dirname, name), 'utf8')
);
const catalog = vm.runInNewContext([...scripts, `({
  stroblTableOne, papers, evidence, modelRows, maps, slices, predicates, statusInfo, trackingTasks, trackingExperiment,
  families, variants, claimVariants, forSlice, specVariant, specification, types
})`].join('\n'));
const {evidence, modelRows, maps, slices, predicates, statusInfo, trackingTasks, trackingExperiment,
  families, variants, claimVariants, forSlice, specVariant, specification, types} = catalog;

const keys = Object.keys;
const seen = new Set();
const primaryKeys = s => [...s.matchAll(/\]\(REFERENCES\.md#([\w-]+)\)/g)].map(m => m[1]);
function checkRefs(text, context) {
  const refs = primaryKeys(text);
  assert(refs.length, context + ' is missing a bibliography link');
  for (const key of refs) {
    assert.match(evidence.references[key] || '', /\]\(https:\/\//, context + ' has no primary URL for ' + key);
  }
}
// The public checkout includes a versioned bibliography. Audit sources are
// checksum-verified in the cache; a local full archive permits additional checks.
const paperDir = path.resolve(__dirname,'../../catalog/papers');
const sourceRecords = fs.readdirSync(paperDir).map(f => JSON.parse(fs.readFileSync(path.join(paperDir,f))));
function sourceFile(file) {
  if (!file.startsWith('../../materials/')) return path.resolve(__dirname,file);
  const name = file.slice('../../materials/'.length);
  const cached = path.resolve(__dirname,'../../.cache/sources',name);
  if (fs.existsSync(cached)) return cached;
  const local = path.resolve(__dirname,file);
  if (fs.existsSync(local)) return local;
  const record = sourceRecords.find(p => name.startsWith(p.archiveStem+'/') || name===p.archiveStem+'.pdf');
  const publisher = name.match(/^publisher-editions\/(\d+)-/);
  assert(record || (publisher && sourceRecords.some(p=>p.id===publisher[1])), 'Unknown citation '+file);
  return null;
}
for (const [key, record] of Object.entries(evidence.references)) {
  assert.match(record,/https?:\/\//,key);
  for (const [,file] of record.matchAll(/\]\((\.\.\/\.\.\/materials\/[^)#]+)\)/g)) sourceFile(file);
}
for (const [id, claim] of Object.entries(evidence.claims)) {
  assert(evidence.models[claim.model], id + ' has no model definition');
  checkRefs(claim.citation, id);
}
for (const [id, model] of Object.entries(evidence.models)) checkRefs(model.name, id);

function checkCell(cell, where) {
  assert(Object.hasOwn(statusInfo, cell.kind), where + ' has an unknown status');
  if (cell.kind === 'na') return assert(cell.note, where + ' needs an applicability reason');
  if (['open', 'searched'].includes(cell.kind)) {
    const record = evidence.gaps[cell.gap];
    assert(record, where + ' is missing its research record');
    const scope = record.join(' ');
    if (cell.kind === 'searched') {
      assert(scope.includes('REFERENCES.md#search-scope') && evidence.searchScope, where);
    } else checkRefs(scope, where);
    return;
  }
  assert(cell.ids?.length, where + ' needs a cited theorem');
  for (const id of cell.ids) {
    assert(evidence.claims[id], where + ' cites missing claim ' + id);
    seen.add(id);
  }
  if (cell.kind.includes('chain')) assert(cell.steps?.length, where + ' needs a derivation');
}
for(const [id,task] of Object.entries(trackingTasks))checkRefs(task.refs,id);
for (const [id, row] of Object.entries(modelRows)) {
  assert(evidence.models[row.base], id);
  const columns = maps[row.map][3].split(' ');
  for (const [p, cell] of [...Object.entries(row.cells), ...Object.entries(row.prefixCells||{})]) {
    assert(predicates[p] && columns.includes(p), id + ' has an invisible predicate ' + p);
    checkCell(cell, id + '/' + p);
  }
}
for (const [id, slice] of Object.entries(slices)) {
  assert(maps[slice.map][3].split(' ').includes(slice.predicate), id);
  for (const [coordinates, cell] of Object.entries(slice.cells)) {
    const [r,c] = coordinates.split('/');
    assert(slice.rows.some(x => x[0] === r) && slice.cols.some(x => x[0] === c), id + '/' + coordinates);
    checkCell(cell, id + '/' + coordinates);
  }
}
assert.deepEqual([...seen].sort(), keys(evidence.claims).sort(), 'unreachable claims');
const gatedRecognition = modelRows['gated-deltaproduct'].cells.allreg;
assert.equal(gatedRecognition.kind,'lit');
assert.deepEqual([...gatedRecognition.ids],['dp44-reg']);
const productTracker = modelRows['track-deltaproduct'];
for (const cells of [productTracker.cells,productTracker.prefixCells]) {
  for (const group of ['s5','a5']) {
    assert.equal(cells[group].kind,'chain');
    assert.deepEqual([...cells[group].ids],['dp44-prefix']);
  }
}
const locations = new Set();
for (const rows of Object.values(evidence.surveyProse)) for (const {passage,assessment,sources} of rows) {
  assert(assessment && sources.length,passage[0]);
  for(const [label,href] of [passage,...sources]) {
    const [file,fragment]=href.split('#');
    if(file==='papers.html')assert(catalog.papers[new URLSearchParams(fragment).get('paper')],label);
    else if(file==='index.html'){
      const q=new URLSearchParams(fragment);
      assert(maps[q.get('map')],href);
      if(q.has('row')){
        const row=modelRows[q.get('row')];
        assert.equal(row.map,q.get('map'),href);
        assert(row.cells[q.get('column')]?.ids?.length,href);
      }
    }else{
      assert.match(fragment,/^L[1-9][0-9]*$/,href);
      const filename=sourceFile(file);
      if(filename) assert(fs.readFileSync(filename,'utf8').split('\n')[Number(fragment.slice(1))-1]?.trim(),href);
      locations.add(href);
    }
  }
}
assert.equal(modelRows['lin-support'].cells.positiveP.condition,'if NP ⊈ P/poly');
assert.equal(modelRows['feng-direct'].cells.cfgInput.condition,'if TC⁰ ≠ NC¹');
assert.equal(modelRows['feng-dp'].cells.cfgInput.kind,'chain');

for (const match of JSON.stringify([evidence,modelRows,trackingTasks,trackingExperiment,families,variants]).matchAll(/\[([^\]]+)\]\((\.\.\/\.\.\/[^)]+)#L(\d+)\)/g)) {
  const [,label,file,line] = match;
  const filename = sourceFile(file);
  if (!filename) continue;
  const entry = fs.readFileSync(filename, 'utf8').split('\n')[Number(line)-1];
  assert(entry?.trim(), file + ':' + line);
  if (file.endsWith('.lean')) assert(entry.includes(label), label + ' has moved');
  locations.add(file+'#L'+line);
}
console.log(seen.size + ' reachable claims, ' + keys(evidence.references).length + ' references, ' +
  locations.size + ' distinct local source locations. All evidence checks passed.');

// Model evidence and schema
const dictionary=evidence.fieldDictionary;
const schemaTypes=new Set(['all',...Object.values(types).flat()]);
for (const [id,field] of Object.entries(dictionary)) {
  assert(field.group && field.label && field.unit && field.applies.length,id);
  for (const type of field.applies) assert(schemaTypes.has(type),id+' applicability');
}
assert.deepEqual(keys(families).sort(),keys(evidence.models).sort());
function checkSource(source,where) {
  const links=[...source.matchAll(/\[[^\]]+\]\(([^)]+)\)/g)].map(m=>m[1]);
  assert(links.length,where+' needs a source');
  for(const href of links) {
    if(href.startsWith('REFERENCES.md#')) assert(evidence.references[href.split('#')[1]],where+' '+href);
    else if(href.startsWith('#')) assert(evidence.gaps[href.slice(1)] || evidence.claims[href.slice(1)],where+' '+href);
    else {
      assert.match(href,/^\.\.\/\.\.\/(lean|materials)\/.+#L\d+$/,where+' '+href);
      const filename=sourceFile(href.split('#')[0]);
      if(filename) assert(fs.existsSync(filename),where+' '+href);
    }
  }
}
function verifySpec(base,v) {
  const f=families[base], spec=specification(base,v), where=v?.id || base;
  const inheritedValues=v && specification(base).values;
  for(const key of [...keys(f.fields),...keys(f.derived),...keys(v?.fields || {})]){
    assert(Object.hasOwn(spec.values,key),where+' invalid or inapplicable field '+key);
  }
  for(const [key,value] of Object.entries(spec.values)) {
    assert.equal(typeof value,'string',where+' '+key);
    assert(value.trim(),where+' '+key);
    const meta=spec.metadata[key];
    checkSource(meta.source,where+' '+key);
    if(v && !Object.hasOwn(v.fields,key) && !(key==='architecture' && evidence.transformerArchitectures.variants[v.id])) {
      const inherited=inheritedValues[key];
      assert.equal(value,inherited,where+' inheritance of '+key);
    }
  }
  // Check mathematical identifiers, including superscripts and indexed states.
  // Words label operations and domains. Single-letter identifiers bind in the card.
  const superscripts={'ᵏ':'k','ᶜ':'c','ᵈ':'d','ᵐ':'m','ᵖ':'p','ᵋ':'ε','ˢ':'s','ᵀ':''};
  const reserved=new Set(['O','Ω','Θ','ℚ','ℝ','ℤ','D','L']); // complexity notation, domains, named datatype and norm
  for(const value of Object.values(spec.values)){
    const expression=value.replace(/[ᵏᶜᵈᵐᵖᵋˢᵀ]/gu,c=>' '+superscripts[c]+' ').replaceAll('ᵢ',' i ');
    for(const token of expression.match(/\p{L}+(?:[’']\p{L}+)*/gu) || []){
      if(token.length===1 && !reserved.has(token))assert(spec.vars[token],where+' undefined '+token+' in '+value);
    }
  }
  if(spec.values.bits && /^O\(/.test(spec.values.bits))
    assert.notEqual(spec.values.object,'unspecified by source',where+' precision has no measured object');
}
for(const key of keys(evidence.transformerArchitectures.families)) assert.equal(families[key]?.type,'transformer',key);

for(const base of keys(families))verifySpec(base);
for(const v of Object.values(variants))verifySpec(v.base,v);
for(const r of Object.values(modelRows)){
  const v=specVariant(r.id);
  assert.equal(v?.base ?? (families[r.id] && r.id),r.base,'row '+r.id);
}
for(const [id,slice] of Object.entries(slices))for(const [r] of slice.rows)for(const [c] of slice.cols)
  assert(forSlice(slice,r,c),id+' lacks a specification for '+r+'/'+c);
assert.deepEqual(keys(claimVariants).sort(),keys(evidence.claims).sort());
for(const [id,targets] of Object.entries(claimVariants)){
  assert(targets.length,id);
  for(const key of targets)assert(variants[key] && variants[key].kind!=='Research setting',id+' invalid theorem setting '+key);
}
console.log('Model evidence: '+keys(dictionary).length+' field definitions, '+keys(families).length+
  ' families, '+keys(variants).length+' variants. Units, notation, provenance, inheritance and navigation passed.');

// Comparisons that are easily lost in prose.
function resolved(id){const v=specVariant(id);return specification(v.base,v);}
const val=id=>resolved(id).values;
const nu=val('nonuniform'), uniform=val('effective');
assert.equal(dictionary.object.label,'Precision measured per');
assert.equal(nu.object,'one token’s hidden state');
assert.equal(val('tokenlog').object,'one scalar coordinate');
assert.equal(uniform.bits,nu.bits);
assert.equal(nu.bits,'O(log n)');
assert.match(nu.exact,/≤.*sufficiently large n/);
assert.match(uniform.exact,/2\(s\(n\) \+ 1\)/);
assert.notEqual(nu.local,uniform.local);
const q1=val('q1'),q2=val('q2');
assert.deepEqual(keys(q1).filter(k=>q1[k]!==q2[k]),['decoder']);
assert.equal(val('ssm-positive').fractional,'p (fixed)');
assert.equal(val('ssm-positive').range,'unbounded');
assert.equal(val('ssm-positive').bits,'unbounded');
assert.equal(val('tokenlog').budget,val('vectorlog').budget);
assert.equal(val('tokenlog').bits,'O(log(n + T))');
assert.notEqual(val('tokenlog').payload,val('vectorlog').payload);
assert.equal(resolved('dyadic').metadata.bits.role,'Derived');
assert.equal(resolved('lstm').metadata.reachable.role,'Derived');
assert.equal(val('decoder-bounds').budget,'T(n)');
assert.match(val('decoder-bounds').mask,/≤ i.*or.*< i/);
assert.match(val('padding').exact,/c log n or p = nᶜ/);
for(const [alias,id] of [['track-tf','nonuniform'],['track-ahat','monoid'],['track-guhat','unique'],['track-nonnegative','ssm-positive']])
  assert.equal(specVariant(alias),specVariant(id));
console.log('Model comparisons: word widths, QRNN decoder depth, fractional precision and feedback payloads passed.');

// Check the offline bundle against the files a reader actually opens.
const papers = catalog.papers;
assert.deepEqual(keys(papers).sort(), ['01','02','03','04','05','06','07','13','14','44','45','46','47','48','49','50','51','52','53','54','55',...Array.from({length:12},(_,i)=>String(56+i))]);
function paperFile(href) {
  const [file,line] = href.split('#L');
  const filename = sourceFile(file);
  assert(filename && fs.statSync(filename).isFile(), href);
  return line ? fs.readFileSync(filename,'utf8').split('\n').slice(Number(line)-1).join('\n') : filename;
}
for (const [number,paper] of Object.entries(papers)) {
  assert.match(paper.pdf,/^https?:\/\//);
  if (paper.tex) assert.match(paper.sourceUrl,/^https:\/\//);
  else assert.match(paper.edition,/No journal LaTeX located/);
  const bib = evidence.references['p'+number];
  for (const value of [paper.title,paper.authors,paper.version]) assert(bib.includes(value), value);
  assert.deepEqual([...paper.claims].sort(), keys(evidence.claims).filter(id=>
    !id.startsWith('new-') && primaryKeys(evidence.claims[id].citation).includes('p'+number)).sort());
  for (const id of paper.claims) assert(Object.values(modelRows).some(r=>r.base===evidence.claims[id].model), id);
  if (!['01','13'].includes(number)) assert.equal(paper.audit,undefined);
}
// The pinned table has nine lower bounds, eight upper bounds and five equivalences.
assert.deepEqual(Array.from(Object.values(catalog.stroblTableOne), rows=>rows.length),[9,8,5]);
for (const rows of Object.values(catalog.stroblTableOne)) for (const [id,columns,source] of rows) {
  const row=modelRows[id];
  for (const column of columns) {
    assert(maps[row.map][3].split(' ').includes(column),id+'/'+column);
    assert(row.cells[column]?.ids.some(claim=>primaryKeys(evidence.claims[claim].citation).includes(source)),
      id+'/'+column+' does not cite the primary work listed in Table 1');
  }
}
const audit = papers['01'].audit;
assert.deepEqual([...audit.results].map(r=>r.name), ['Lemma 1','Theorem 1','Corollary 1.1','Lemma 2',
  'Theorem 2','Corollary 2.1','Lemma 3','Theorem 3','Corollary 3.1','Corollary 3.2','Lemma 4','Lemma 5']);
assert.equal(audit.definitions.length,15);
assert.equal(audit.buildDate,'2026-12-05');
const summary = [r=>r.refs.length,r=>r.verdict==='proved',r=>r.verdict==='counterexample',r=>r.correction?.length];
assert.deepEqual(summary.map(test=>audit.results.filter(test).length),[12,9,3,2]);
for (const ext of ['pdf','png','tex']) paperFile(audit.artifacts[ext]);
paperFile(audit.audit);
const nodes = new Set([...audit.results,...audit.constructions].map(node=>node.id));
assert.equal(nodes.size,15);
for (const node of [...audit.results,...audit.constructions]) {
  for (const key of node.refs) assert(audit.declarations[key],key);
  const [x,y] = node.box;
  assert(0<x && x<audit.mapSize[0] && 0<y && y<audit.mapSize[1],node.id);
  if (node.model) assert(specVariant(node.model),node.model);
}
for (const item of [...audit.results,...audit.definitions]) {
  const type = item.verdict ? item.name.split(' ')[0].toLowerCase() : 'definition';
  const begin = '\\begin{'+type+'}';
  assert(paperFile(item.source.href).trimStart().startsWith(begin),item.name);
  assert(item.source.excerpt.startsWith(begin) && item.source.excerpt.endsWith('\\end{'+type+'}'),item.name);
}
for (const [key,decl] of Object.entries(audit.declarations)) {
  const source = paperFile(decl.href);
  assert.equal(decl.signature.split(/\s+/)[1],decl.name,key);
  assert(source.startsWith(decl.signature+' :='),key);
  assert.match(source.slice(decl.signature.length).split('\n')[0],/^ :=(?: by)?$/,key);
}
for (const [a,b,kind] of audit.edges) {
  assert(nodes.has(a) && nodes.has(b),a+' → '+b);
  assert(['uses','reuse','disputed','alternative'].includes(kind),kind);
}
assert(audit.edges.some(([a,b,k])=>a==='lemma-3' && b==='theorem-3' && k==='disputed'));
assert(audit.edges.some(([a,b,k])=>a==='prefix-evaluator' && b==='theorem-3' && k==='alternative'));
console.log('Papers: '+keys(papers).length+' bibliography entries, 12 results, 15 definitions, '+keys(audit.declarations).length+
  ' Lean declarations and '+audit.edges.length+' dependencies passed. Checked / proved / errors / corrected = 12 / 9 / 3 / 2.');

// Paper 13 keeps every status, source environment and dependency in one index.
const saturatedAudit = papers['13'].audit;
assert.deepEqual(Array.from(saturatedAudit.results,r=>r.name), ['Theorem 1','Theorem 2','Theorem 3',
  'Lemma 1','Theorem 4','Corollary 4.1','Lemma 2','Corollary 2.1','Lemma 3','Theorem 5']);
assert.equal(saturatedAudit.definitions.length,10);
assert.deepEqual(['proved','counterexample','partial'].map(status=>
  saturatedAudit.results.filter(r=>r.verdict===status).length),[8,2,0]);
const saturatedNodes = new Map([...saturatedAudit.results,...saturatedAudit.constructions].map(n=>[n.id,n]));
for (const [id,n] of saturatedNodes) {
  assert(n.refs.length>0,id);
  for (const key of n.refs) assert(saturatedAudit.declarations[key],key);
  const [x,y] = n.box;
  assert(x>=2.7 && x+2.7<=saturatedAudit.mapSize[0] && y>=.81 && y+.81<=saturatedAudit.mapSize[1],id);
  for (const target of n.related || []) assert(saturatedNodes.has(target),target);
  for (const src of [n.source,...n.passages]) assert(paperFile(src.href).trimStart().startsWith(src.excerpt.split('\n')[0]),src.href);
}
for (const d of saturatedAudit.definitions) assert(paperFile(d.source.href).startsWith('\\begin{definition}'),d.name);
for (const n of saturatedAudit.results) {
  const env = {Theorem:/^\\begin\{(proposition|restatable\}\{proposition)/,Lemma:/^\\begin\{lemma\}/,
    Corollary:/^\\begin\{(corollary|lemcorollary)\}/}[n.name.split(' ')[0]];
  assert.match(n.source.excerpt,env);
}
const mainLeanVersion = fs.readFileSync(path.join(__dirname,'../../lean-toolchain'),'utf8')
  .trim().replace(/^leanprover\/lean4:v/, '');
for (const [key,decl] of Object.entries(saturatedAudit.declarations)) {
  assert.equal(decl.name,key);
  assert(paperFile(decl.href).startsWith(decl.body+'\n'),key);
  assert(decl.href.startsWith('../../lean/Papers/13-2106.16213v3-SaturatedTransformers/lean/'),decl.href);
  assert.equal(decl.build,'Main · Lean '+mainLeanVersion);
}
const resource = saturatedNodes.get('theorem-2');
assert.deepEqual(Array.from(resource.directions,d=>d.name), ['AHAT(D,T) ⊆ TIME(T)','TIME(T) ⊆ AHAT(D,T)']);
assert.deepEqual(Array.from(resource.directions,d=>d.status), ['Refuted over ℚ at T(m) = m² · Lean','Lean for ℚ at m² · general case partial']);
for (const dir of resource.directions) paperFile(dir.source.href);
const dyadicClock = saturatedNodes.get('theorem-2-dyadic');
assert.deepEqual(Array.from(dyadicClock.directions,d=>[d.mapVerdict,d.proof]),
  [['counterexample','theorem2_dyadic_counterexample'],['proved','quadratic_dyadic_ahat']]);
assert.equal(modelRows['dyadic-clock'].cells.quadraticTime.kind,'no-lean');
assert.equal(modelRows['dyadic-clock'].cells.cubicTime.kind,'lean');
assert(resource.related.includes(dyadicClock.id));
const clockNode = saturatedNodes.get('quadratic-clock');
assert.equal(resource.verdict,'counterexample');
assert.equal(clockNode.status,'proved');
assert.equal(modelRows['rational-clock'].cells.quadraticTime.kind,'no-lean');
assert.equal(modelRows['rational-clock'].cells.cubicTime.kind,'lean');
assert.equal(saturatedAudit.edgeSources['quadratic-clock/theorem-2'].href,
  saturatedAudit.declarations.theorem2_quadratic_counterexample.href);
for (const key of ['rational_decoder_time','field_expand_time','cubic_rational_ahat','theorem2_quadratic_counterexample'])
  assert(clockNode.refs.includes(key) && resource.refs.includes(key),key);
assert.match(fs.readFileSync(paperFile(clockNode.links[0][1]),'utf8'),/Time on encoded inputs/);
for (const [a,b,kind] of saturatedAudit.edges) {
  assert(saturatedNodes.has(a) && saturatedNodes.has(b));
  const src=saturatedAudit.edgeSources[a+'/'+b];
  if (kind==='alternative') assert.match(paperFile(src.href),/^theorem /);
  else assert(paperFile(src.href).trimStart().startsWith(src.excerpt.split('\n')[0]));
}
for (const [a,b,kind] of [['lemma-1','theorem-4','uses'],['theorem-4','theorem-5','disputed'],
  ['corrected-theorem-4','corollary-4-1','alternative'],['size-repair','corollary-4-1','alternative'],
  ['corollary-4-1','theorem-5','alternative'],['size-repair','theorem-5','alternative'],['resource-decoder','theorem-2','alternative'],['quadratic-clock','theorem-2','alternative']])
  assert(saturatedAudit.edges.some(e=>e.join('/')===[a,b,kind].join('/')));
for (const href of Object.values(saturatedAudit.artifacts)) paperFile(href);
assert(fs.readFileSync(paperFile(saturatedAudit.audit),'utf8').includes('**10/10**'));
console.log('Paper 13 passed for ten numbered results, ten definitions, '+saturatedNodes.size+
  ' map nodes, '+saturatedAudit.edges.length+' cited edges and '+keys(saturatedAudit.declarations).length+
  ' linked Lean declarations. Eight proved, two statement counterexamples.');

// Every colored site, border and comparison uses the atlas's own evidence catalog.
const geography=vm.runInNewContext([...scripts,fs.readFileSync(path.join(__dirname,'architecture-maps.js'),'utf8'),
  '({landscapes,archRelations,architectureIslands,trackingLandscape})'].join('\n'));
let siteCount=0;
function checkLandscape(g){
  for(const [key,s] of Object.entries(g.sites)){
    const [r,c]=key.split('/');
    assert(g.rows.some(([k])=>k===r) && g.columns.some(([k])=>k===c),key);
    assert(specVariant(s.variant),s.variant);
    if(s.cell.kind!=='unknown')checkCell(s.cell,key);
    siteCount++;
  }
  for(const id of g.relations){
    const rel=geography.archRelations[id];
    assert(g.sites[rel.from] && g.sites[rel.to],id);
    assert(rel.refs.every(ref=>Object.hasOwn(evidence.references,ref)),id);
    assert(rel.ids.every(ref=>Object.hasOwn(evidence.claims,ref)),id);
  }
}
for(const g of Object.values(geography.landscapes))checkLandscape(g);
for(const [arch,islands] of Object.entries(geography.architectureIslands)){
  for(const mode of ['final','prefix'])checkLandscape(geography.trackingLandscape(arch,mode));
  for(const i of Object.values(islands)){
    for(const key of i.charts)assert(key==='tracking' || geography.landscapes[key],key);
    for(const [,axes,k] of i.pins){
      assert(i.charts.includes(axes),axes);
      if(k){
        const g=axes==='tracking'?geography.trackingLandscape(arch,'final'):geography.landscapes[axes];
        assert(k.startsWith('@')?g.relations.includes(k.slice(1)):g.sites[k.replace('{task}','xor')],k);
      }
    }
  }
}
console.log('Architecture evidence: '+siteCount+' plotted sites across source settings and task modes, '+Object.keys(geography.archRelations).length+' labeled relationships passed.');
