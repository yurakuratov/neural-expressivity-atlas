// Executed in the same data context as the offline atlas.
function frontierIndex() {
  const entries = [];
  function cellEntry(row, predicate, cell, query, title, setup) {
    if (cell.kind === 'na') return;
    const refs = (cell.ids || []).map(id => evidence.claims[id]);
    const keywords = [row, predicate, setup, query.output, cell.theorem, cell.note,
      ...refs.flatMap(r => [r.label, r.lean, r.citation])].filter(Boolean).join(' ');
    const resultPage=cell.condition && !query.view ? conditionalPage(query.map,row,predicate,query.output) : null;
    const slice=query.view && Object.values(slices).find(s=>s.map===query.map && s.predicate===predicate);
    const variant=slice ? forSlice(slice,row,query.column) : cell.theorem ? specVariant(claimVariants[cell.ids[0]][0]) : specVariant(row);
    const recordKey=gridResultId(query.map,row,query.column,query.output,query.view && predicate);
    const mapped=variant && ['atlas','literature','derived','awaiting','pending'].includes(cellEvidence(cell));
    const explorer=mapped && {id:recordKey, setup:variant.id, predicate, output:query.output, record:cell.record,
      description:[cell.note,...(cell.steps?.length ? cell.steps : refs.map(c=>c.statement))].filter(Boolean).join(' ')};
    entries.push({title, resultPage, explorer, answer:cell.kind.startsWith('no-')?'Exclusion':'Affirmative', steps:cell.steps, premises:cell.ids, kind:'Grid answer', evidence:cellEvidence(cell), condition:cell.condition,
      keywords, url:'docs/expressivity/index.html#'+new URLSearchParams({...query,panel:'cell'})});
  }
  for (const row of Object.values(modelRows)) {
    const outputs = row.map === 'tracking' ? ['final','prefix'] : [''];
    for (const output of outputs) {
      const cells = output === 'prefix' ? row.prefixCells : row.cells;
      for (const predicate of maps[row.map][3].split(' ')) {
        const title = [trackingTasks[predicate]?.name || predicates[predicate][1],
          output, row.name].filter(Boolean).join(' · ');
        cellEntry(row.id,predicate,cells[predicate] || {kind:'unknown'},
          {map:row.map,row:row.id,column:predicate,output},title,row.base);
      }
    }
  }
  for (const slice of Object.values(slices)) {
    for (const [row,rname] of slice.rows) for (const [column,cname] of slice.cols) {
      const cell=slice.cells[row+'/'+column] || {kind:'unknown'};
      cellEntry(row,slice.predicate,cell,{map:slice.map,predicate:slice.predicate,
        view:'assumptions',row,column},[predicates[slice.predicate][1],rname,cname].join(' · '),column);
    }
  }
  for (const [id,r] of Object.entries(evidence.claims)) {
    entries.push({title:r.label,kind:'Claim',evidence:claimEvidence(id),
      keywords:[id,r.statement,r.lean,r.citation,...claimVariants[id]].join(' '),
      url:'docs/expressivity/index.html#panel=claim&item='+id});
  }
  for (const [id,[title,status,next]] of Object.entries(evidence.gaps)) {
    entries.push({title,kind:'Research question',evidence:gapEvidence[id],keywords:status+' '+next,
      url:'docs/expressivity/index.html#panel=gap&item='+id});
  }
  for (const p of Object.values(papers)) {
    if (!p.audit) continue;
    for (const r of [...p.audit.results,...p.audit.constructions]) {
      const status=r.verdict || r.status;
      const key=paperEvidence(r);
      entries.push({title:[r.name,r.title].filter(Boolean).join(' · '),kind:'Paper audit',evidence:key,
        keywords:[p.title,'Paper '+p.number,p.versionLabel,status,...(r.refs || [])].join(' '),
        url:'docs/expressivity/papers.html#paper='+p.number+'&item='+r.id});
    }
  }
  return entries;
}
