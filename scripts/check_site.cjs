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
    await page.getByRole("link", { name: "Explore tasks →" }).click();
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
