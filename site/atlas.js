"use strict";
const get = (id) => document.getElementById(id);
const params = new URLSearchParams(location.search);
async function start() {
  const copy = document.querySelector("[data-copy]");
  if (copy)
    copy.onclick = async () => {
      try {
        await navigator.clipboard.writeText(
          copy.nextElementSibling.textContent,
        );
        copy.textContent = "Copied";
      } catch {
        const range = document.createRange();
        range.selectNodeContents(copy.nextElementSibling);
        window.getSelection().removeAllRanges();
        window.getSelection().addRange(range);
        copy.textContent = "Selected for copying";
      }
    };
  if (get("search")) {
    const data = await (await fetch("search.json")).json();
    const normalize = (value) => value.normalize("NFKD").toLowerCase()
      .replaceAll("₄", "4").replaceAll("₅", "5").replaceAll("×", "x");
    const searchable = data.map(entry => ({
      entry, text: normalize([entry.title,entry.kind,entry.label,entry.keywords,
        entry.conditional && "Conditional",entry.condition && "Conditional on "+entry.condition].filter(Boolean).join(" ")),
    }));
    let limit = 30;
    function search() {
      const query = normalize(get("search").value.trim());
      const words = query.split(/\s+/).filter(Boolean);
      const filter = get("evidence-filter").value;
      const list = get("matches");
      list.replaceChildren();
      const matches = words.length || filter ? searchable.filter(({entry,text}) => {
        if (!words.every(word => text.includes(word))) return false;
        if (filter === "conditional") return entry.conditional || entry.condition;
        if (filter === "derived") return entry.derived || entry.evidence === "derived";
        return !filter || filter === entry.evidence;
      }) : [];
      for (const {entry} of matches.slice(0,limit)) {
        const li=document.createElement("li"), a=document.createElement("a");
        a.href=entry.url;
        a.textContent=[entry.title,entry.kind,entry.label,entry.condition ?
          "Conditional on "+entry.condition.replace(/^if\s+/i,"") : entry.conditional ? "Conditional" : ""].filter(Boolean).join(" · ");
        li.append(a);
        list.append(li);
      }
      get("more-results").hidden=matches.length<=limit;
      get("match-count").textContent=matches.length ? matches.length+" matching entries" :
        words.length || filter ? "No matching entries." : "";
    }
    function reset() { limit=30; search(); }
    get("search").addEventListener("input",reset);
    get("evidence-filter").addEventListener("change",reset);
    get("more-results").onclick=()=>{limit+=30; search();};
    search();
  }
  if (get("file-locator")) {
    get("file-locator").textContent = [
      params.get("file"),
      location.hash.slice(1),
    ]
      .filter(Boolean)
      .join(" · ");
  }
  if (!get("left")) return;
  const { variants, fields } = await (await fetch("architectures.json")).json();
  const entries = Object.entries(variants).sort((a, b) =>
    a[1].title.localeCompare(b[1].title),
  );
  const families = [...new Set(entries.map(([, v]) => v.family))].sort();
  const family = get("family");
  families.forEach((f) => family.add(new Option(f, f)));
  const preferred = params.get("left") || "effective";
  family.value = variants[preferred]?.family || variants.effective.family;
  function choices(left, right) {
    for (const [side, target] of [
      ["left", left],
      ["right", right],
    ]) {
      const select = get(side);
      select.replaceChildren(
        ...entries
          .filter(([, v]) => v.family === family.value)
          .map(([id, v]) => new Option(v.title, id)),
      );
      if ([...select.options].some((o) => o.value === target))
        select.value = target;
      else if (side === "right" && select.options.length > 1)
        select.selectedIndex = 1;
    }
  }
  function display() {
    const ids = [get("left").value, get("right").value];
    const [a, b] = ids.map((id) => variants[id]);
    const body = get("rows");
    body.replaceChildren();
    for (const [key, field] of Object.entries(fields)) {
      const av = a.values[key],
        bv = b.values[key];
      if (
        (av === undefined && bv === undefined) ||
        (av === bv && get("diff").value === "different")
      )
        continue;
      const row = body.insertRow();
      for (const v of [
        field.label,
        av ?? "not applicable",
        bv ?? "not applicable",
      ])
        row.insertCell().textContent = v;
    }
    get("left-name").textContent = a.title;
    get("right-name").textContent = b.title;
    get("field-count").textContent = body.rows.length + " fields shown";
    for (const [i, side] of ["left", "right"].entries()) {
      const link = get(side + "-source");
      link.href = variants[ids[i]].url;
      link.textContent = "Definition and sources · " + variants[ids[i]].title;
    }
    const panel=get("setup-claims");
    panel.replaceChildren();
    for (const variant of new Set([a,b])) {
      if (!variant.claims?.length) continue;
      const heading=document.createElement("h2");
      heading.textContent="Results for "+variant.title;
      const list=document.createElement("ul");
      for (const claim of variant.claims) {
        const li=document.createElement("li"), link=document.createElement("a");
        link.href="result-"+claim.id+".html";
        link.textContent=claim.title+" · "+claim.label;
        li.append(link); list.append(li);
      }
      panel.append(heading,list);
    }
    history.replaceState(
      null,
      "",
      "?" +
        new URLSearchParams({
          left: ids[0],
          right: ids[1],
          fields: get("diff").value,
        }),
    );
  }
  choices(preferred, params.get("right") || "indexed-xor");
  if (params.get("fields") === "all") get("diff").value = "all";
  family.onchange = () => {
    choices();
    display();
  };
  for (const id of ["left", "right", "diff"]) get(id).onchange = display;
  display();
}
start().catch((e) => {
  const el = document.createElement("p");
  el.setAttribute("role", "alert");
  el.textContent = "Could not load atlas data. Reload the page to retry.";
  document.querySelector("main").append(el);
  console.error(e);
});
