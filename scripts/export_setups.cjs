// Use exactly the same inheritance and applicability rules as the legacy atlas.
const fs = require("node:fs");
const vm = require("node:vm");
const path = require("node:path");
const dir = path.resolve(__dirname, "../docs/expressivity");
const scripts = ["evidence", "maps", "tracking", "masks", "specifications", "paper-data", "architecture-recurrent", "architecture-bounds"].map((name) =>
  fs.readFileSync(path.join(dir, name + ".js"), "utf8"),
);
const data = vm.runInNewContext(
  [
    ...scripts,
    fs.readFileSync(path.join(__dirname,"export_evidence.js"),"utf8"),
    `({
  auditedPaperCount:Object.values(papers).filter(paper=>paper.audit).length,
  architectureOptions:evidence.transformerArchitectures.options,
  architectureReviews:evidence.transformerArchitectures.variants,
  pendingArchitecture:evidence.transformerArchitectures.pending,
  maskIds: [...Object.keys(AtlasMasks.definitions), ...Object.keys(AtlasMasks.profiles)],
  maskSourceWordings: AtlasMasks.sourceWordings,
  fields: evidence.fieldDictionary,
  legacyConfigurations: Object.fromEntries(Object.entries(evidence.claims)
    .filter(([id]) => !registeredLinks([id]).length)
    .map(([id,c]) => [id,{
      title:c.label, claim:c.statement, scope:c.audit, setups:claimVariants[id],
      label:evidenceLabels[claimEvidence(id)], evidence:claimEvidence(id),
      paper:Object.values(papers).find(p=>p.claims.includes(id))?.number,
      map:Object.values(modelRows).find(r=>r.base===c.model)?.map
    }])),

  auditConfigurations: Object.values(papers).filter(p=>p.audit).flatMap(p=>
    [...p.audit.results,...p.audit.constructions].map(r=>({
      id:r.id, paper:p.number, title:[r.name,r.title].filter(Boolean).join(' · '),
      setups:[...new Set([r.model,...(r.claims || []).flatMap(id=>claimVariants[id])].filter(Boolean))],
      claims:r.claims || [], locator:r.name, evidence:paperEvidence(r), verdict:r.verdict || r.status,
      claim:r.claim || r.title, scope:r.lean || r.claim || r.title
    }))),
  reverse: Object.fromEntries([...papers['13'].audit.results,...papers['13'].audit.constructions]
    .flatMap(node=>(node.directions || []).filter(d=>d.mapRelation==='TIME ⊆ AHAT')
      .map(d=>[node.id,papers['13'].audit.declarations[d.proof]]))),
  labels:evidenceLabels, search:[...frontierIndex(), ...architectureBounds(null)],
  variants: Object.fromEntries(Object.entries(variants).map(([id,v]) => {
    const {values,vars,architecture} = specification(v.base,v);
    return [id, {
    family: families[v.base].type, title: v.name || modelRows[id]?.name || id,
    source: v.source, values, architecture, precisionLength: values.bits === "O(log N)" ? vars.N : undefined
  }]; }))
})`,
  ].join("\n"), { URLSearchParams, atlasCatalog:JSON.parse(fs.readFileSync(0,"utf8") || "{}") },
);
process.stdout.write(JSON.stringify(data));
