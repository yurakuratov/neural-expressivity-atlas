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
    assert.match(await page.locator("pre").innerText(), /decidesFinalParity/);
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
