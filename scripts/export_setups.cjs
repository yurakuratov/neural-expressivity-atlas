// Use exactly the same inheritance and applicability rules as the legacy atlas.
const fs = require("node:fs");
const vm = require("node:vm");
const path = require("node:path");
const dir = path.resolve(__dirname, "../docs/expressivity");
const scripts = ["evidence", "maps", "tracking", "specifications", "paper-data", "architecture-recurrent", "architecture-bounds"].map((name) =>
  fs.readFileSync(path.join(dir, name + ".js"), "utf8"),
);
const data = vm.runInNewContext(
  [
    ...scripts,
    fs.readFileSync(path.join(__dirname,"export_evidence.js"),"utf8"),
    `({
  fields: evidence.fieldDictionary,
  reverse: Object.fromEntries([...papers['13'].audit.results,...papers['13'].audit.constructions]
    .flatMap(node=>(node.directions || []).filter(d=>d.mapRelation==='TIME ⊆ AHAT')
      .map(d=>[node.id,papers['13'].audit.declarations[d.proof]]))),
  labels:evidenceLabels, search:[...frontierIndex(), ...architectureBounds(null)],
  variants: Object.fromEntries(Object.entries(variants).map(([id,v]) => [id, {
    family: families[v.base].type, title: v.name || modelRows[id]?.name || id,
    source: v.source, values: specification(v.base,v).values
  }]))
})`,
  ].join("\n"), { URLSearchParams, atlasCatalog:JSON.parse(fs.readFileSync(0,"utf8") || "{}") },
);
process.stdout.write(JSON.stringify(data));
