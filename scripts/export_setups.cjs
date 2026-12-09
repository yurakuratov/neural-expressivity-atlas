// Use exactly the same inheritance and applicability rules as the legacy atlas.
const fs = require("node:fs");
const vm = require("node:vm");
const path = require("node:path");
const dir = path.resolve(__dirname, "../docs/expressivity");
const scripts = ["evidence", "maps", "tracking", "specifications"].map((name) =>
  fs.readFileSync(path.join(dir, name + ".js"), "utf8"),
);
const data = vm.runInNewContext(
  [
    ...scripts,
    `({
  fields: evidence.fieldDictionary,
  variants: Object.fromEntries(Object.entries(variants).map(([id,v]) => [id, {
    family: families[v.base].type, title: v.name || modelRows[id]?.name || id,
    source: v.source, values: specification(v.base,v).values
  }]))
})`,
  ].join("\n"),
);
process.stdout.write(JSON.stringify(data));
