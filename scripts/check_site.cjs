// Mount the artifact below the same project prefix as GitHub Pages.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const http = require("node:http");
const { chromium } = require("playwright");
const prefix = "/neural-expressivity-atlas/";
const root = path.resolve(__dirname, "../dist");
const types = {
  ".html": "text/html",
  ".js": "text/javascript",
  ".css": "text/css",
  ".json": "application/json",
  ".svg": "image/svg+xml",
};
async function checkFamilies(page, base) {
  await page.goto(base + "families.html#mamba-bit/gated-rounded");
  const table = page.locator("#lf-table");
  assert.equal(await table.locator("td button").count(), 121);
  assert.equal(await table.locator('td button[aria-pressed=true]').innerText(), "∥");
  assert.equal(await page.locator("#lf-detail .lf-no").count(), 2);
  await page.locator("#lf-swap").click();
  await page.waitForURL(/#gated-rounded\/mamba-bit$/);
  await table.locator('td[data-row="gated-rounded"][data-col="mamba-bit"] button[aria-pressed=true]').waitFor();
  await page.locator('[data-view="classes"]').click();
  await page.waitForURL(/#nd-path\/fb-ta$/);
  await table.locator('td[data-row="nd-path"][data-col="fb-ta"] button[aria-pressed=true]').waitFor();
  assert.equal(await table.locator("td button").count(), 88);
  assert.equal(await page.locator("#lf-detail .lf-open").count(), 1);
  assert.equal(await page.locator("#lf-detail .lf-no").count(), 1);
  await table.locator('td[data-row="nd-path"][data-col="cfl"] button').click();
  await page.waitForURL(/#nd-path\/cfl$/);
  await table.locator('td[data-row="nd-path"][data-col="cfl"] button[aria-pressed=true]').waitFor();
  assert.equal(await page.locator("#lf-detail .lf-yes").count(), 2);
  await page.locator('#lf-detail a[href="result-path-context-free.html"]').first().click();
  assert.match(await page.locator("main").innerText(), /path_eq_context_free/);
}

async function checkTrackingConfigurator(page, base) {
  await page.goto(base + "task-prefix-product-a4z5.html");
  await page.getByRole("link", { name: "Configure transformer", exact: true }).click();
  await page.locator("#setting-mask").waitFor();
  assert.equal(await page.locator("#architecture-choice").inputValue(),"track-indexed");
  assert.equal(await page.locator("#task-choice").inputValue(),"prefix-product-a4z5");
  assert(await page.locator("#pinned-comparison").isHidden());
  await page.getByRole("link",{name:/Compare both prefix-product proofs/}).click();
  const positions = page.getByLabel("Positions", { exact: true });
  const mask = page.getByLabel("Mask", { exact: true });
  const panel = page.locator("#proof-comparison > section:visible");
  assert.equal(await positions.inputValue(), "indexed");
  assert.equal(await mask.inputValue(), "mask.full");

  for (const [mode, id, kind, reason] of [
    ["indexed", "indexed-a4z5-prefix", "Construction", /zero-based index/],
    ["token", "positionless-a4z5-prefix", "Exclusion", /noncommuting symbols/],
  ]) {
    await positions.selectOption(mode);
    assert.match(await panel.locator("article h3").innerText(), new RegExp(kind));
    assert.match(await panel.locator("article").innerText(), reason);
    assert.match(await panel.locator(".label").innerText(), /Atlas result · Lean checked/);
    await panel.locator("article a").click();
    assert.equal(page.url(), base + "result-" + id + ".html");
    assert(await page.getByText("Setup checked", {exact:true}).isVisible());
    await page.goBack();

    await mask.selectOption("mask.causal");
    const url = base + "configure.html?positions=" + mode + "&mask=mask.causal";
    assert.equal(page.url(), url);
    await page.reload();
    assert.equal(await positions.inputValue(), mode);
    assert.equal(await mask.inputValue(), "mask.causal");
    assert.match(await panel.innerText(), /No matching checked proof in this comparison/);
    assert.match(await panel.innerText(), /future keys are removed before aggregation/);
    assert.match(await panel.innerText(), /different histories/);
    assert.equal(await panel.locator("article").count(), 0);
    assert.doesNotMatch(await panel.innerText(), /Reported open|Searched · No matching result/);
    await page.goBack();
    assert.equal(await mask.inputValue(), "mask.full");
    await page.goForward();
    assert.equal(await mask.inputValue(), "mask.causal");
    await mask.selectOption("mask.full");
  }
  for (const [setup, id] of [
    ["track-indexed", "indexed-a4z5-prefix"],
    ["track-orderless", "positionless-a4z5-prefix"],
  ]) {
    await page.goto(base + "compare.html?left=" + setup);
    await page.locator('#setup-claims a[href="configure.html?setup='+setup+'"]').click();
    await page.locator("#setting-mask").waitFor();
    assert.equal(await page.locator("#architecture-choice").inputValue(),setup);
    const grid = base+"docs/expressivity/index.html#map=tracking&panel=cell&column=a4z5&row="+setup;
    await page.goto(grid+"&output=prefix");
    assert(await page.locator('#detail a[href="../../result-'+id+'.html"]').isVisible());
    await page.locator("#detail").getByRole("link", {name:"Configure transformer"}).click();
    await page.locator("#setting-mask").waitFor();
    assert.equal(await page.locator("#architecture-choice").inputValue(),setup);
    assert(await page.locator("#pinned-comparison").isVisible());
    assert.equal(await page.locator("#task-choice").inputValue(),"prefix-product-a4z5");
    await page.goto(grid+"&output=final");
    assert.match(await page.locator("#detail").innerText(), /Final product/);
    assert.equal(await page.locator('#detail a[href="../../result-'+id+'.html"]').count(),0);
    assert.equal(await page.locator("#detail").getByRole("link",{name:"Configure transformer"}).count(),0);
  }
}
async function checkResultExplorer(page,base) {
  const path = "configure.html?result=softmax-final-parity";
  const grid = "docs/expressivity/index.html#map=formal&panel=cell&row=fl-cc&column=oddParity";
  for (const route of ["docs/expressivity/papers.html#paper=47",grid]) {
    await page.goto(base+route);
    await page.locator('a[href="../../'+path+'"]').first().click();
    await page.waitForSelector('#setting-mask option',{state:"attached"});
    assert.equal(await page.locator('#architecture-choice').inputValue(),"fl-cc");
    assert.equal(await page.locator('#task-choice').inputValue(),"final-parity");
    assert(await page.locator('#pinned-comparison').isVisible());
  }
  const initialViewport=page.viewportSize();
  for(const width of [1024,724,390,320]) {
    await page.setViewportSize({width,height:844});
    const fields=page.locator("#field-groups");
    assert(await fields.getByLabel("Attention",{exact:true}).isVisible());
    assert(await fields.getByLabel("Visible keys",{exact:true}).isVisible());
    assert(await fields.getByLabel("Position features",{exact:true}).isVisible());
    const editor=await fields.boundingBox(), answer=await page.locator(".setup-answer").boundingBox();
    if(width>650) assert(answer.x>=editor.x+editor.width);
    else assert(answer.y>=editor.y+editor.height);
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
  }
  await page.setViewportSize(initialViewport);
  const pick=(id,value)=>page.locator("#"+id).selectOption(value);
  const changeIndex=async(id,value)=>{
    await page.locator("#"+id).fill(value);
    await page.locator("#"+id).press("Tab");
  };
  const evidence=()=>page.locator(".setup-answer").innerText();
  const trace=async()=>{
    const panel=page.locator("#input-trace");
    await panel.waitFor({state:"visible"});
    if(!await panel.evaluate(el=>el.open)) await panel.locator("summary").click();
    return page.locator("#trace-output").innerText();
  };
  assert.match(await trace(),/3\/160 → accept/);
  await pick("edit-scope","head");
  await changeIndex("head-index","2");
  await pick("setting-mask","mask.causal");
  assert.match(await evidence(),/Final PARITY · Derived/);
  await changeIndex("layer-index","2");
  await changeIndex("head-index","1");
  await pick("setting-mask","mask.causal");
  assert.match(await evidence(),/this construction fails/);
  await page.getByLabel("Show field definitions and inherited values").check();
  assert.match(await page.locator("#definition-mask").innerText(),/H1 Causal/);
  assert.match(await trace(),/-1\/160 → reject/);
  const saved=page.url();
  await page.reload();
  await page.waitForSelector("#config-diff button");
  assert.equal(await page.locator("#config-diff button").count(),2);
  assert.equal(page.url(),saved);
  await page.locator("#config-diff button").last().click();
  assert.match(await evidence(),/Final PARITY · Derived/);
  await page.goBack();
  assert.match(await trace(),/-1\/160 → reject/);
  await page.goto(base+path+"&L2.mask=mask.causal&L2H1.mask=query.any");
  await page.waitForSelector("#config-diff button");
  assert.match(await evidence(),/coverage undetermined/);
  await pick("edit-scope","head");
  await changeIndex("layer-index","2");
  await pick("setting-mask","");
  assert.match(await page.locator("#setting-mask option:checked").textContent(),/Inherit · Causal/);
  await page.goto(base+path+"&stack.readPrecision=nearest+1%2F16%2C+ties+to+even");
  await page.waitForSelector("#input-trace:visible");
  assert.match(await trace(),/Selected: 0 → reject/);
  await page.locator("#trace-word").fill("");
  assert.match(await trace(),/Published: 0 → reject. Selected: 0 → reject/);
  await page.goto(base+path+"&stack.channel=hidden+vector");
  await page.waitForSelector("#config-diff button");
  assert.match(await evidence(),/Transfer needs a proof/);
  assert(await page.locator("#input-trace").isHidden());
  await page.getByText("Resources and uniformity",{exact:true}).click();
  await pick("setting-width","custom");
  await page.getByRole("spinbutton",{name:"Custom hidden width",exact:true}).fill("37");
  await page.getByRole("button",{name:"Apply",exact:true}).click();
  await page.reload();
  await page.waitForSelector("#config-diff button");
  assert.match(await page.locator("#config-diff").innerText(),/Hidden width: 9 → 37/);
  await page.getByRole("button",{name:"Reset architecture edits"}).click();
  assert(await page.locator("#changes-block").isHidden());
  assert(!page.url().includes("stack."));
  await page.goto(base+"configure.html?result=indexed-a4z5-prefix&stack.pe=none");
  await page.waitForSelector("#config-diff button");
  assert.match(await evidence(),/Exclusion · Atlas result · Lean checked/);
  await page.goto(base+"docs/expressivity/papers.html#paper=52");
  await page.locator('a[href="../../configure.html?result=claim-hahn-hard-parity"]').click();
  await page.waitForSelector("#setting-mask option",{state:"attached"});
  await page.locator("#evidence-notes summary").click();
  assert.match(await page.locator("#original-claim").innerText(),/leftmost-hard/);
  assert.match(await page.locator("#original-result").getAttribute("href"),/panel=claim&item=hahn-hard-parity/);
  await page.goto(base+"configure.html?result=uniform-simulation");
  await page.waitForSelector("#setting-mask option",{state:"attached"});
  await page.locator("#evidence-notes summary").click();
  assert.match(await page.locator("#original-source").innerText(),/Target:/);
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
}

async function checkArchitectureField(page,base) {
  const field=page.getByRole("combobox",{name:"Architecture",exact:true});
  const pin=page.locator("#pin-comparison");
  const fieldChildren=page.locator("#whole-model > div > *");
  const result=base+"configure.html?result=softmax-final-parity";
  await page.goto(result);
  await field.waitFor();
  assert.equal(await field.inputValue(),"transformer.encoder-only");
  assert.deepEqual(await field.locator("option").allTextContents(),["Encoder-only","Decoder-only","Encoder–decoder","Any"]);
  assert.deepEqual(await fieldChildren.evaluateAll(nodes=>nodes.map(node=>node.tagName)),["LABEL","SELECT"]);
  await page.locator("#edit-scope").selectOption("head");
  await field.selectOption("transformer.decoder-only");
  assert.equal(new URL(page.url()).searchParams.get("stack.architecture"),"transformer.decoder-only");
  assert.match(await pin.innerText(),/Encoder-only to Decoder-only/);
  assert.equal(await page.locator("#matching-results article").count(),0);
  await page.reload();
  assert.equal(await field.inputValue(),"transformer.decoder-only");
  await field.selectOption("query.any");
  assert.match(await page.locator("#matching-results").innerText(),/Matching completion/);
  await page.goto(result+"&stack.architecture=query.any&L2H1.mask=mask.causal");
  await field.waitFor();
  assert.match(await pin.innerText(),/this construction fails/);
  await page.goto(result+"&stack.architecture=decoder+only");
  assert.equal(await field.inputValue(),"transformer.decoder-only");
  assert.equal(new URL(page.url()).searchParams.get("stack.architecture"),"transformer.decoder-only");
  for(const scope of ["L2","L2H1"]){
    await page.goto(result+"&"+scope+".architecture=transformer.decoder-only");
    await page.getByRole("heading",{name:"Configuration unavailable"}).waitFor();
  }
  for(const [setup,label] of [["bpg-direction","Encoder–decoder"],["tokenlin","Decoder-only"],
    ["dyadic-clock","Unspecified by source"],["fl-yao","Not yet indexed"]]){
    await page.goto(base+"configure.html?setup="+setup);
    await field.waitFor();
    assert.equal(await field.locator("option:checked").textContent(),label);
  }
  await page.goto(base+"configure.html?setup=track-s4");
  await page.locator("#matching-results > *").first().waitFor({state:"attached"});
  assert.equal(await field.count(),0);
  await page.goto(base+"docs/expressivity/index.html#panel=variant&item=bpg-direction");
  assert.match(await page.locator('[data-field="architecture"]').innerText(),/transformer.encoder-decoder.*one layer encoder and two layer decoder/);
  await page.goto(base+"result-softmax-final-parity.html");
  assert.match(await page.locator("main").innerText(),/transformer.encoder-only.*sigmoid output layer/);
  await page.goto(base+"compare.html?left=fl-cc&right=bpg-direction");
  const row=page.locator("#rows tr").filter({has:page.getByRole("cell",{name:"Architecture",exact:true})});
  assert.match(await row.innerText(),/transformer.encoder-only.*transformer.encoder-decoder/s);
}

async function checkCanonicalMasks(page,base) {
  const path=base+"configure.html?result=softmax-final-parity";
  const readVerdict=async (scope,mask)=>{
    await page.goto(path+"&"+new URLSearchParams({[scope+".mask"]:mask}));
    await page.locator("#config-diff button").waitFor();
    return Promise.all(["#pin-comparison","#result-for-setup","#config-diff","#trace-output"].map(id=>page.locator(id).textContent()));
  };
  const retired=["mask.causal-exclusive","mask.suffix-inclusive","mask.suffix-strict","mask.prefix-except",
    "mask-profile.prefix-choice","mask-profile.strict-direction","mask-profile.inclusive-direction","mask-profile.prefix-or-full",
    "mask-profile.full-or-prefix-per-layer","mask-profile.aligned-prefix"];
  const rejected=["causal","mask.prefix-inclusive","mask.prefix-strict","{j ∣ 1 ≤ j ≤ i}","{j ∣ 1 ≤ j < i}"];
  async function expectInvalid(url,mask) {
    await page.goto(url);
    await page.getByRole("heading",{name:"Configuration unavailable"}).waitFor();
    assert((await page.locator("#result-explorer").textContent()).includes("Unknown mask ID “"+mask+"”"));
    assert.equal(await page.locator("#matching-results").count(),0);
  }
  for(const scope of ["stack","L2","L2H1"]){
    for(const id of ["mask.causal","mask.causal-excluding-self"]) await readVerdict(scope,id);
    for(const id of rejected) await expectInvalid(path+"&"+new URLSearchParams({[scope+".mask"]:id}),id);
  }
  for(const id of [...retired,"{j ∣ i ≤ j ≤ N}","causal or full visibility"]) {
    await expectInvalid(path+"&"+new URLSearchParams({"stack.mask":id}),id);
  }
  assert.match((await readVerdict("L2H1","mask.causal-excluding-self"))[0],/undetermined/);
  assert(await page.locator("#input-trace").isHidden());
  await page.goto(path+"&stack.mask=mask.causal");
  const mask=page.locator("#setting-mask");
  await mask.waitFor();
  assert.equal(await mask.inputValue(),"mask.causal");
  assert.equal(await mask.locator('option[value="causal"]').count(),0);
  assert.match(await page.locator("#definition-mask").innerText(),/Indexed wording:.*mask.full/s);
  await mask.selectOption("mask.causal-excluding-self");
  assert.equal(new URL(page.url()).searchParams.get("stack.mask"),"mask.causal-excluding-self");
  const tracker=base+"configure.html?positions=indexed&";
  await page.goto(tracker+"mask=mask.causal");
  assert.equal(await page.locator("#mask").inputValue(),"mask.causal");
  assert.match(await page.locator("#proof-comparison > section:visible").innerText(),/No matching checked proof/);
  await page.goto(tracker+"mask=mask.causal-excluding-self");
  await page.locator("#setting-mask").waitFor();
  assert.equal(await page.locator("#setting-mask").inputValue(),"mask.causal-excluding-self");
  for(const id of rejected) await expectInvalid(tracker+new URLSearchParams({mask:id}),id);
  await page.goto(base+"docs/expressivity/index.html#panel=variant&item=padding");
  assert.match(await page.locator('[data-field="mask"]').innerText(),/1 ≤ j ≤ i.*Causal \(mask.causal\)/s);
  for(const [variant,wording,canonical] of [
    ["strict","{j ∣ 1 ≤ j < i} or {j ∣ i < j ≤ N}","Causal or future, excluding self (mask-profile.direction-excluding-self)"],
    ["budget","{j ∣ 1 ≤ j ≤ i} ∖ Eᵢ","Causal with exclusions (mask.causal-except)"],
  ]) {
    await page.goto(base+"docs/expressivity/index.html#panel=variant&item="+variant);
    await page.locator('[data-field="mask"]').filter({hasText:canonical}).waitFor();
    assert((await page.locator('[data-field="mask"]').innerText()).includes(wording));
  }
  await page.goto(base+"configure.html?setup=fl-yao");
  await page.locator("#setting-mask").waitFor();
  const profile=await page.locator("#definition-mask").innerText();
  for(const id of ["mask.causal-excluding-self","mask.future-excluding-self","mask.self"])assert(profile.includes(id));
  assert(profile.includes("Each head"));
  await page.goto(base+"configure.html?setup=wei-machine");
  await page.locator("#setting-mask").waitFor();
  const sites=await page.locator("#definition-mask").innerText();
  assert.match(sites,/Decoder self-attention.*mask.causal.*null key/);
  assert.match(sites,/Cross-attention over encoder keys.*mask.full.*null key/);
  await page.locator("#mask-glossary summary").click();
  assert.equal(await page.locator("#mask-definitions dt").count(),7);
}

async function checkPrecisionChoices(page,base) {
  const bits=page.locator("#setting-bits");
  const options=bits.locator("option");
  await page.goto(base+"configure.html?result=claim-new-counter");
  await options.first().waitFor({state:"attached"});
  const labels=await options.allTextContents();
  assert.equal(new Set(labels).size,labels.length);
  assert.equal(labels.filter(label=>label.includes("simulator input horizon")).length,1);
  assert(labels.some(label=>label.includes("simulated RAM steps")));
  assert(labels.some(label=>label.includes("decoding steps")));
  assert(labels.includes("Logarithmic in evaluated sequence length"));
  assert(labels.includes("Logarithmic in maximum input length"));
  await page.goto(base+"configure.html?setup=liu-all&stack.bits="+encodeURIComponent("O(log T) per scalar (Appendix A)"));
  await options.first().waitFor({state:"attached"});
  assert(await page.locator("#changes-block").isHidden());
  assert.match(await bits.locator("option:checked").textContent(),/per scalar · simulator input horizon/);
}

async function checkIndependentQueries(page, base) {
  const architecture=page.getByRole("combobox",{name:"Architecture setup",exact:true});
  const task=page.getByLabel("Task",{exact:true});
  const matches=page.locator("#matching-results"), pin=page.locator("#pinned-comparison");
  const ready=()=>page.locator("#matching-results article, #matching-results > p").first().waitFor();
  const chooseArchitecture=async id=>{
    await Promise.all([page.waitForNavigation(),architecture.selectOption(id)]);
    await ready();
  };
  await page.goto(base+"configure.html");
  await ready();
  assert.equal(await task.inputValue(),"any");
  assert.equal(await matches.locator(":scope > article").count(),3);
  assert(await pin.isHidden());
  const setups=await architecture.locator("option").allTextContents();
  await task.selectOption("prefix-parity");
  assert.equal(await matches.locator(":scope > article").count(),1);
  assert.deepEqual(await architecture.locator("option").allTextContents(),setups);
  await chooseArchitecture("indexed-counter");
  assert.equal(await task.inputValue(),"prefix-parity");
  assert.equal(await matches.locator("article").count(),0);
  await task.selectOption("any");
  await matches.locator(":scope > article").getByRole("link",{name:"Explore from this theorem"}).click();
  await ready();
  assert.equal(await task.inputValue(),"prefix-count");
  assert.match(await pin.innerText(),/New Lean · Prefix count/);
  await task.selectOption("final-parity");
  assert.equal(await matches.locator("article").count(),0);
  assert.match(await page.locator("#pin-comparison").innerText(),/does not address this task/);
  await chooseArchitecture("fl-cc");
  assert.match(await matches.innerText(),/full softmax encoder recognizes final PARITY/);
  assert.match(await pin.innerText(),/New Lean · Prefix count/);
  await page.reload();
  await ready();
  await page.locator("#restore-pin").click();
  await ready();
  assert.equal(await architecture.inputValue(),"indexed-counter");
  assert.equal(await task.inputValue(),"prefix-count");
  await page.locator("#setting-mask").selectOption("query.any");
  await task.selectOption("any");
  await page.goBack();
  assert.equal(await task.inputValue(),"prefix-count");
  assert.equal(await page.locator("#setting-mask").inputValue(),"query.any");
  await page.locator("#unpin").click();
  await ready();
  assert(await pin.isHidden());
  assert.match(await matches.innerText(),/Matching completion/);
  assert.equal(await page.locator("#setting-mask").inputValue(),"query.any");
  await chooseArchitecture("threshold-ports");
  await task.selectOption("any");
  assert.match(await matches.innerText(),/Simulating an effective transformer/);
  await task.selectOption("prefix-count");
  assert.equal(await matches.locator("article").count(),0);
  await page.goto(base+"result-cell-tracking-track-s4-a5-prefix.html");
  await page.getByRole("link",{name:"Explore this result’s setup"}).click();
  await ready();
  assert.equal(await task.inputValue(),"prefix-product-a5");
  assert.match(await matches.innerText(),/Conditional on TC⁰ ≠ NC¹/);
  assert.equal(await page.locator('#edit-scope option[value="head"]').count(),0);

  await page.goto(base+"docs/expressivity/architectures.html#direction=upper&target=tc0&model=one-pass-log");
  await page.getByRole("link",{name:"Explore this bound"}).click();
  await ready();
  assert.equal(await architecture.inputValue(),"one-pass-log");
  assert.equal(await task.inputValue(),"any");
  assert(await pin.isVisible());
  await page.goto(base+"docs/expressivity/index.html#map=recurrent&row=q1&column=regular&panel=cell");
  await page.getByRole("link",{name:"Explore this grid answer"}).click();
  await ready();
  assert.equal(await architecture.inputValue(),"q1");
  assert.equal(await task.inputValue(),"regular-membership");

  // Exercise the real renderer with each record, including non-transformer families.
  const records=JSON.parse(fs.readFileSync(path.join(root,"configuration-results.json"),"utf8"));
  for (const [id,r] of Object.entries(records)) {
    await page.goto(base+"configure.html?result="+id);
    await page.locator("#pinned-comparison:visible, #result-explorer > h1:text-is(\"Configuration unavailable\")").first().waitFor();
    assert.equal(await page.locator("#original-result").textContent(),r.title,id);
    assert.equal(await architecture.inputValue(),r.setups[0] || "unindexed",id);
    assert.equal(await task.inputValue(),Object.keys(r.tasks)[0] || "any",id);
    if(r.setups.length) assert(await matches.getByRole("link",{name:r.title,exact:true}).first().isVisible(),id);
    else assert(await page.locator("#no-setup-record").isVisible(),id);
  }
}

async function main() {
  const server = http.createServer((req, res) => {
    const url = new URL(req.url, "http://localhost");
    const filename = path.resolve(
      root,
      "." +
        decodeURIComponent(url.pathname.slice(prefix.length - 1)) +
        (url.pathname.endsWith("/") ? "index.html" : ""),
    );
    if (
      !url.pathname.startsWith(prefix) ||
      !filename.startsWith(root + path.sep) ||
      !fs.existsSync(filename)
    ) {
      res.writeHead(404).end();
      return;
    }
    res.writeHead(200, {
      "content-type": types[path.extname(filename)] || "text/plain",
    });
    fs.createReadStream(filename).pipe(res);
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  let browser;
  try {
    browser = await chromium.launch();
    const base = "http://127.0.0.1:" + server.address().port + prefix;
    const page = await browser.newPage({
      viewport: { width: 390, height: 844 },
    });
    const errors = [];
    page.on("pageerror", (e) => errors.push(e.message));
    page.on("response", (r) => {
      if (r.url().startsWith(base) && r.status() >= 400) errors.push(r.url());
    });
    const views = ["index.html", "task-prefix-parity.html", "result-uniform-simulation.html",
      "compare.html", "docs/expressivity/index.html", "docs/expressivity/architectures.html",
      "docs/expressivity/architecture-maps.html", "docs/expressivity/papers.html#paper=13",
      "docs/proof-map/index.html"];
    const mark = await page.request.get(base+"brand/atlas-mark.svg");
    assert.equal(mark.status(),200);
    assert.match(mark.headers()["content-type"],/image\/svg\+xml/);
    for (const route of views) {
      await page.goto(base+route);
      const brand = page.locator(".atlas-header .atlas-brand");
      assert.equal(await brand.textContent(),"Neural Expressivity Atlas");
      assert.equal(await brand.evaluate(a=>a.href),base+"index.html");
      assert.equal(await page.locator('link[rel="icon"]').evaluate(el=>el.href),base+"brand/atlas-mark.svg");
      assert((await brand.evaluate(a=>getComputedStyle(a,"::before").backgroundImage)).includes(base+"brand/atlas-mark.svg"));
      assert.deepEqual(await page.getByRole("navigation",{name:"Primary",exact:true})
        .getByRole("link").evaluateAll(links=>links.map(link=>link.href)),
        ["tasks.html","compare.html","results.html","docs/expressivity/papers.html","contribute.html"].map(path=>base+path));
      assert((await page.title()).includes("Neural Expressivity Atlas"));
      assert(await page.locator(".atlas-header").evaluate(el=>el.scrollWidth<=window.innerWidth));
    }
    await page.locator(".atlas-brand").click();
    assert.equal(page.url(),base+"index.html");
    await page.goto(base);
    await page.getByLabel("Search the atlas").fill("PARITY");
    await page.locator("#matches a").first().waitFor();
    const guide=page.locator(".path-panel");
    assert.deepEqual(await guide.getByRole("link").evaluateAll(links=>links.map(link=>link.href)),
      ["docs/expressivity/papers.html","results.html","docs/expressivity/index.html","configure.html"].map(path=>base+path));
    await page.locator(".atlas-primary").getByRole("link", {name:"Tasks",exact:true}).click();
    await page.getByRole("link", { name: /Prefix PARITY/ }).click();
    await page.getByRole("link", { name: /One layer computes/ }).click();
    await page
      .getByRole("link", { name: /Reading the final parity bit/ })
      .click();
    assert.match(await page.locator("main").innerText(), /two-gate circuit/);
    assert.match(await page.locator("[data-copy] + pre").innerText(), /decidesFinalParity/);
    await page.goto(base + "compare.html?left=track-s4&right=track-s6");
    await page.locator("#rows tr").first().waitFor();
    assert.equal(await page.locator("#right").inputValue(), "track-s6");
    assert.match(await page.locator("#rows").innerText(), /input-dependent/);
    assert(
      await page.evaluate(
        () => document.documentElement.scrollWidth <= innerWidth,
      ),
    );
    await page.goto(
      base + "docs/expressivity/papers.html#paper=13&item=theorem-2",
    );
    const locator = page.locator('a[href*="source-13.html?file="]').first();
    await page
      .getByText("Statement in the pinned LaTeX", { exact: true })
      .first()
      .click();
    await locator.click();
    assert.match(await page.locator("#file-locator").textContent(), /\.tex/);
    for (const id of ["01", "13"]) {
      await page.goto(
        base + "docs/expressivity/papers.html#paper=" + id + "&section=map",
      );
      await page.locator("main img").first().waitFor();
    }
    const homeSearch = async (query, filter="") => {
      await page.goto(base);
      await page.getByLabel("Search the atlas").fill(query);
      await page.getByLabel("Evidence", {exact:true}).selectOption(filter);
      await page.locator("#matches a").first().waitFor();
      return page.locator("#matches a");
    };
    for (const [query,id,label] of [
      ["uniform_prefix_parity","prefix-xor","Atlas result · Lean checked"],
      ["corollary_two_one","uniform-simulation","Literature result · Lean checked"],
      ["softmax final parity","softmax-final-parity","Literature result · Awaiting Lean"],
    ]) {
      const matches=await homeSearch(query);
      await matches.filter({hasText:label}).and(page.locator('[href="result-'+id+'.html"]')).click();
      assert.match(await page.locator("main").innerText(),new RegExp(label));
      if (id!=="softmax-final-parity") {
        await page.getByText("Checked signature",{exact:true}).click();
        assert(await page.getByText("Setup checked",{exact:true}).isVisible());
      }
    }
    await page.goto(base+"task-final-parity.html");
    await page.getByRole("link",{name:/full softmax encoder/i}).click();
    assert(page.url().endsWith("/result-softmax-final-parity.html"));
    await page.goto(base+"compare.html?left=threshold-ports");
    await page.locator('#setup-claims a[href="result-uniform-simulation.html"]').click();
    assert.match(await page.locator("main").innerText(),/Source setup[\s\S]+Target setup/);
    for (const [id,proof] of [["rational","cubic_rational_ahat"],["dyadic","quadratic_dyadic_ahat"]]) {
      await page.goto(base+"result-"+id+"-clock-obstruction.html");
      assert(await page.getByRole("link",{name:proof,exact:true}).isVisible());
      await page.getByRole("link",{name:"Reverse inclusion at the quadratic clock"}).click();
      assert(await page.locator("#direction-reverse").isVisible());
    }
    const s4=await homeSearch("S4 final PARITY","searched");
    await s4.filter({hasText:"Can S4 compute final PARITY"}).click();
    assert.match(await page.locator("#s4-final-parity").innerText(),/2026-12-06/);
    for (const [filter,label] of [["unknown","No search recorded"],["open","Reported open"],["awaiting","Literature result · Awaiting Lean"]]) {
      const matches=await homeSearch("",filter);
      assert((await matches.allTextContents()).every(text=>text.includes(label)));
    }
    const conditional=await homeSearch("A5 prefix full attention","conditional");
    await conditional.and(page.locator('[href="result-cell-tracking-track-indexed-a5-prefix.html"]')).click();
    assert.match(await page.locator("main").innerText(),/Conditional on TC⁰ ≠ NC¹/);
    await page.getByRole("link",{name:/exact model and task/}).click();
    assert.match(await page.locator("#detail").innerText(),/TC⁰ ≠ NC¹/);
    await page.goto(base+"docs/expressivity/index.html#map=tracking&output=prefix&filter=frontier");
    assert.match(await page.locator("#summary").innerText(),/60 unconditional · 10 conditional \/ 108/);
    assert.equal(await page.locator(".hit:has(.condition)").count(),10);
    await page.locator("#filter").selectOption("conditional");
    assert.equal(await page.locator(".hit").count(),10);
    for(const [row,col,label,id] of [["t01","uniform","Literature result · Lean checked","uniform-simulation"],
                                     ["track-indexed","xor","Atlas result · Lean checked","prefix-xor"]]){
      await page.goto(base+"docs/expressivity/index.html#map="+(row==="t01"?"circuits":"tracking")+
        "&output=prefix&panel=cell&row="+row+"&column="+col);
      assert((await page.locator("#detail .badge").innerText()).includes(label));
      await page.locator('#detail a[href="../../result-'+id+'.html"]').click();
      assert((await page.locator("main").innerText()).includes(label));
    }
    await checkTrackingConfigurator(page,base);
    await checkFamilies(page,base);
    await checkResultExplorer(page,base);
    await checkArchitectureField(page,base);
    await checkCanonicalMasks(page,base);
    await checkPrecisionChoices(page,base);
    await checkIndependentQueries(page,base);
    assert.deepEqual(errors, []);
  } finally {
    if (browser) await browser.close();
    server.close();
  }
}
main().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
