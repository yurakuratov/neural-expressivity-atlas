// Exercise the map as a local file, with network access disabled.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {pathToFileURL, fileURLToPath} = require('node:url');
const {chromium} = require(process.env.PW_MODULE || 'playwright');
const config = JSON.parse(fs.readFileSync(path.join(__dirname,'results.json'),'utf8'));
const url = pathToFileURL(path.join(__dirname,'index.html')).href;
(async () => {
  const browser = await chromium.launch({executablePath:process.env.PW_CHROME});
  try {
    const page = await browser.newPage({offline:true,viewport:{width:1280,height:820}});
    const errors = [];
    page.on('pageerror',error => errors.push(String(error)));
    const dialog = page.locator('#proof');
    for (const view of ['index','architectures','architecture-maps','papers']) {
      await page.goto(new URL('../expressivity/'+view+'.html',url).href);
      await page.getByRole('link',{name:'Global proof map',exact:true}).click();
      assert.equal(page.url(),url);
    }
    for (const node of config.results) {
      const pick = page.locator('#graph a[href="#result='+node.id+'"]');
      await pick.focus();
      await page.keyboard.press('Enter');
      await dialog.waitFor({state:'visible'});
      assert.equal(await page.locator('#proof-title').innerText(),node.title.join(' '));
      const src = new URL(await page.locator('#source').getAttribute('href'),page.url());
      const lines = fs.readFileSync(fileURLToPath(src),'utf8').split('\n');
      const line = Number(src.hash.slice(2))-1;
      const body = await page.locator('#code').textContent();
      assert.match(lines[line],new RegExp('theorem '+node.theorem+'\\b'));
      assert.equal(body,lines.slice(line,line+body.split('\n').length).join('\n'));
      assert.match(body,/ :=(?: by)?\n  \S/);
      for (const id of node.uses || []) assert.equal(await dialog.locator('a[href="#result='+id+'"]').count(),1);
      await page.keyboard.press('Escape');
      await dialog.waitFor({state:'hidden'});
    }
    await page.goto(url+'#result=uniform-decision');
    await dialog.locator('a[href="#result=uniform-prefix"]').click();
    await page.reload();
    await dialog.waitFor({state:'visible'});
    assert.match(await page.locator('#code').textContent(),/^theorem uniform_prefix_parity/);
    await page.goBack();
    await page.waitForFunction(()=>document.querySelector('#code').textContent.startsWith('theorem uniform_decision_parity'));
    await page.getByRole('button',{name:'Close proof'}).click();
    await page.setViewportSize({width:375,height:800});
    assert.equal(await page.locator('#list .mobile-node').count(),config.results.length);
    await page.locator('#list .mobile-node > a[href="#result=bit-parity"]').click();
    await dialog.waitFor({state:'visible'});
    assert.match(await page.locator('#code').textContent(),/^theorem run_bit/);
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    assert.deepEqual(errors,[]);
    console.log('All '+config.results.length+' map results, source lines, complete proof previews, atlas entry points, keyboard navigation, deep links, reload, Back and mobile passed offline.');
  } finally {await browser.close();}
})().catch(error=>{console.error(error);process.exitCode=1;});
