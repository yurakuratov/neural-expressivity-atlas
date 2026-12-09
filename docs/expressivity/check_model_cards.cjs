// Run with Playwright and its Chromium installed. PW_MODULE and PW_CHROME can select existing installations.
const {chromium}=require(process.env.PW_MODULE || 'playwright');
const {pathToFileURL}=require('url');
const path=require('path'), assert=require('assert/strict');
(async()=>{
  const browser=await chromium.launch({executablePath:process.env.PW_CHROME,headless:true});
  try {
    const context=await browser.newContext({offline:true});
    const page=await context.newPage(),errors=[];
    page.on('pageerror',e=>{errors.push(e.message);console.error(e);});
    const url=pathToFileURL(path.join(__dirname,'index.html')).href;
    const open=async hash=>{await page.goto(url+'#'+hash);await page.waitForFunction(()=>document.querySelector('dialog').open)};
    const datum=key=>page.locator('#detail [data-field="'+key+'"] dd span').textContent();
    await open('domain=sequence&map=circuits&view=capabilities&predicate=tc&rows=Model&columns=Predicate&fixed=Per-model+source+definitions&panel=variant&item=nonuniform');
    assert.equal(await datum('bits'),'O(log n)');
    await page.locator('#detail [data-action=model]').click();
    await page.locator('#detail [data-action=variant][data-value=effective]').click();
    assert.match(await datum('exact'),/2\(s\(n\) \+ 1\)/);
    await page.reload();
    assert.match(await datum('local'),/transducers/);
    const beforeSource=page.url();
    await page.locator('[data-field=exact] .spec-cite').click();
    assert.match(await page.evaluate(()=>document.activeElement.id),/^spec-source-/);
    assert.equal(page.url(),beforeSource);
    await page.locator('#detail a[data-action=source]').first().click();
    assert.equal(await page.locator('#drawer-type').textContent(),'References');
    await open('map=circuits&panel=claim&item=r01-nu');
    await page.locator('#detail [data-action=variant][data-value=nonuniform]').click();
    const direct=await page.locator('#detail').innerText();
    await open('map=tracking&output=prefix&panel=variant&item=track-tf');
    assert.equal(await page.locator('#detail').innerText(),direct);
    await page.goto(url+'#map=circuits');
    const transformer=page.locator('tr').filter({has:page.locator('th.rowtitle button[data-value=t01]')});
    assert.equal(await transformer.count(),1);
    assert.equal(await page.locator('th.rowtitle button:is([data-value=effective],[data-value=nonuniform])').count(),0);
    await transformer.locator('th button').click();
    assert.equal(await page.locator('#drawer-type').textContent(),'Model family');
    await page.locator('#close').click();
    for(const [column,theorem,variant,rule] of [['tc','Theorem 1 [01]','nonuniform','for all sufficiently large n'],['uniform','Theorem 2 [01]','effective','2(s(n) + 1)']]){
      const cell=transformer.locator('[data-cell="t01/'+column+'"]');
      assert.equal((await cell.innerText()).replace(/\s+/g,''),'✓Literatureresult·Leanchecked');
      await cell.click();
      const assumptions=page.locator('#detail section').filter({has:page.getByRole('heading',{name:'Lean assumptions · '+theorem,exact:true})});
      assert((await assumptions.innerText()).includes(rule));
      assert(await assumptions.locator('[data-action=variant][data-value='+variant+']').isVisible());
      await page.locator('#close').click();
      await open('map=circuits&panel=cell&row='+variant+'&column='+column);
      assert(await assumptions.isVisible());
      await page.locator('#close').click();
    }
    for (const [row,column,decl] of [['rational-clock','cubicTime','cubic_rational_ahat'],
      ['rational-clock','quadraticTime','theorem2_quadratic_counterexample'],
      ['dyadic-clock','cubicTime','cubic_dyadic_ahat'],['dyadic-clock','quadraticTime','theorem2_dyadic_counterexample']]) {
      await open('map=machineBounds&row='+row+'&column='+column+'&panel=cell');
      assert(await page.locator('#detail').getByRole('link',{name:decl,exact:true}).isVisible());
      await page.reload();
      assert(await page.locator('#detail').getByRole('link',{name:decl,exact:true}).isVisible());
    }
    for(const [row,id] of [['qrnn/d1','q1'],['qrnn/d2','q2']]){
      const [r,c]=row.split('/');
      await open('map=recurrent&view=assumptions&predicate=count&row='+r+'&column='+c+'&panel=cell');
      await page.locator('#detail [data-action=variant][data-value='+id+']').first().click();
      assert.match(await datum('decoder'),id==='q1'?/one affine/:/two threshold/);
    }
    await open('map=decoding&view=assumptions&predicate=space&orientation=reversed&row=log&column=vector&panel=cell');
    await page.locator('#detail [data-action=variant][data-value=vectorlog]').click();
    assert.equal(await datum('channel'),'hidden vector');
    assert.match(await datum('payload'),/d·p/);
    await open('map=recurrent&panel=variant&item=ssm-positive');
    assert.equal(await datum('range'),'unbounded');
    await open('map=circuits&panel=claim&item=pause-log');
    await page.locator('#detail [data-action=variant][data-value=pause-log-both]').click();
    assert.match(await datum('mask'),/ or /);
    await page.setViewportSize({width:375,height:667});
    assert(await page.locator('dialog').evaluate(d=>d.scrollWidth<=d.clientWidth));
    const inventory=await page.evaluate(()=>({ids:Object.keys(variants),families:Object.keys(families),claims:Object.keys(claimVariants)}));
    for(const [panel,ids] of [['variant',inventory.ids],['model',inventory.families],['claim',inventory.claims]]){
      for(const id of ids){
        await page.evaluate(([panel,id])=>inspect(panel,id),[panel,id]);
        assert(await page.locator('#drawer-title').isVisible(),panel+' '+id);
        if(panel==='claim')assert(await page.locator('#detail [data-action=variant]').count()>0,id);
        else assert(await page.locator('#detail [data-field]').count()>0,id);
      }
    }
    // Check that the visible legend follows the actual headings, including swapped axes.
    const counts=await page.evaluate(()=>{
      const settings=Object.keys(maps).map(map=>({map,view:'capabilities',predicate:colsIn(map)[0]}));
      for(const slice of Object.values(slices)){
        for(const flip of [false,true])settings.push({map:slice.map,predicate:slice.predicate,view:'assumptions',flip});
      }
      for(const flip of [false,true])settings.push({map:'circuits',predicate:'uniform',view:'assumptions',flip});
      settings.push({map:'tracking',predicate:'xor',view:'capabilities',output:'prefix'});
      for(const options of settings){
        change({flip:false,output:'final',...options});
        const guide=document.querySelector('#column-guide');
        const definitions=new Map([...guide.querySelectorAll('dt')].map(term=>[term.textContent,term.nextElementSibling.textContent]));
        for(const [,label] of grid.cols){
          if(!definitions.get(label)?.trim())throw Error('Missing column guide for '+state.map+' / '+label);
        }
        for(const th of document.querySelectorAll('#matrix thead th[data-explain]')){
          const trigger=th.matches('[aria-describedby]')?th:th.querySelector('[aria-describedby]');
          if(trigger.getAttribute('aria-describedby')!==th.dataset.explain)throw Error('Mismatched description');
          for(const id of th.dataset.explain.split(' ')){
            if(!guide.contains(document.getElementById(id)))throw Error('Missing tooltip definition for '+id);
          }
        }
        if(guide.textContent.includes('undefined'))throw Error('Incomplete guide for '+state.map);
        if(state.map==='tracking' && !guide.textContent.includes(state.output==='prefix'?'the running products are 1, 1, 0, 1':'the final product is 1'))
          throw Error('Wrong XOR example for '+state.output);
      }
      return {views:settings.length,maps:Object.keys(maps).length};
    });
    // A heading can be read in place by mouse or keyboard, including from a scrolled grid.
    await page.goto(url+'#map=circuits');
    const uniform=page.locator('thead button[data-value=uniform]');
    const tip=page.locator('#heading-tip');
    await uniform.scrollIntoViewIfNeeded();
    const position=()=>page.locator('.matrix-scroll').evaluate(el=>[scrollY,el.scrollTop,el.scrollLeft]);
    const before=await position();
    await uniform.hover();
    assert.match(await tip.innerText(),/O\(log n\) work space/);
    assert.match(await tip.innerText(),/threshold gate/);
    assert.deepEqual(await position(),before);
    const box=await tip.boundingBox();
    assert(box.x>=0 && box.x+box.width<=375 && box.y>=0 && box.y+box.height<=667);
    await tip.hover();
    assert(await tip.isVisible());
    await page.keyboard.press('Escape');
    assert(await tip.isHidden());
    await uniform.focus();
    assert(await tip.isVisible());
    await uniform.press('Enter');
    assert(await tip.isHidden());
    assert.match(page.url(),/view=assumptions/);
    await page.goto(url+'#map=recurrent&view=assumptions&predicate=count');
    await page.locator('thead .plain').first().hover();
    assert.match(await tip.innerText(),/one weighted sum/);
    await page.locator('thead [scope=colgroup]').hover();
    assert.match(await tip.innerText(),/Each column fixes/);
    await page.goto(url+'#map=tracking&output=prefix');
    const xor=page.locator('thead button[data-value=xor]');
    await xor.hover();
    assert.match(await tip.innerText(),/running products are 1, 1, 0, 1/);
    await xor.click();
    assert(await page.locator('#drawer').isVisible());
    assert(await tip.isHidden());
    const majorityCell='map=tracking&row=track-dyadic&column=majority&panel=cell';
    await open(majorityCell+'&output=final');
    assert.match(await page.locator('#detail .badge').textContent(),/Lean/);
    assert.equal(await page.locator('#detail a[href$="SatAttnTC0-v2.tex#L507"]').count(),1);
    await open(majorityCell+'&output=prefix');
    assert(await page.locator('#detail .badge.unknown').isVisible());
    assert.equal(await page.locator('#drawer-title').textContent(),'All prefix decisions · Strict MAJORITY');
    console.log('Column legends passed across '+counts.maps+' maps and '+counts.views+' views.');
    await page.goto(url+'#map=formal');
    await page.locator('[data-cell="fl-strict/boundedDyck"]').click();
    await page.getByRole('heading',{name:'Published disagreement'}).waitFor();
    assert.equal(await page.locator('#detail a[href*="hardness.tex#L7"]').count()>0,true);
    await page.reload();
    await page.getByRole('heading',{name:'Published disagreement'}).waitFor();
    await open('map=formal&row=fl-indexed&column=oddParity&panel=cell');
    assert(await page.locator('#detail a[href*="ParityDecision.lean#L"]').count()>0);
    await page.goto(url.replace('index.html','papers.html')+'#paper=45');
    const surveyUrl=page.url();
    assert.equal(await page.locator('.survey-claims tbody tr').count(),22);
    const cellLinks=await page.locator('.survey-claims td a').evaluateAll(links=>links.map(link=>link.href));
    for (const href of cellLinks) {
      await page.goto(href);
      await page.waitForFunction(()=>document.querySelector('dialog').open);
      assert(await page.locator('#detail a[href*="materials/"], #detail [data-action="source"]').count()>0,href);
    }
    await page.goto(surveyUrl);
    await page.getByRole('link',{name:'Beyond Table 1',exact:true}).click();
    await page.getByRole('heading',{name:'Beyond Table 1',exact:true}).waitFor();
    await page.reload();
    const proseCells=await page.locator('.survey-prose a[href*="panel=cell"]').evaluateAll(links=>links.map(link=>link.href));
    assert(proseCells.length>=20);
    for(const href of new Set(proseCells)){
      await page.goto(href);
      await page.waitForFunction(()=>document.querySelector('dialog').open);
      assert(await page.locator('#detail a[href*="materials/"], #detail [data-action="source"]').count()>0,href);
    }
    await page.goto(surveyUrl);
    await page.getByRole('link',{name:'Next-token generation',exact:true}).click();
    await page.locator('[data-cell="fl-gen-bounded/genBounded"]').click();
    assert(await page.locator('#detail a[href$="theory-result.tex#L13"]').count()>0);
    await checkPaperViewer(page,url);
    assert.deepEqual(errors,[]);
    console.log('Offline Chromium: '+inventory.ids.length+' variants, '+inventory.families.length+' families, '+inventory.claims.length+' claims; family and theorem navigation, legacy links, swapped axes, cross-grid identity, mobile width and reload passed.');
  } finally {await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1});

async function checkPaperViewer(page,gridUrl) {
  await page.setViewportSize({width:1120,height:800});
  await page.goto(gridUrl);
  await page.getByRole('link',{name:'Papers',exact:true}).click();
  const base = page.url();
  const list = page.locator('.paper-list article');
  assert.equal(await list.count(),33);
  assert.equal(await page.getByText('Result inventory pending',{exact:true}).count(),30);
  assert.deepEqual(await list.first().locator('.paper-counts strong').allTextContents(),['12/12','9','3','2']);
  const countLink = list.first().locator('a[href*="filter=corrected"]');
  await countLink.click();
  await page.locator('.result-list').waitFor();
  assert.equal(await page.locator('.result-list li').count(),2);
  await page.locator('.result-list a[href$="item=lemma-2"]').click();
  await page.getByRole('heading',{name:'Corrected statement'}).waitFor();
  const repairUrl = page.url();
  assert.match(await page.locator('.paper-body').innerText(),/Fix the natural width constant c and output width m first/);
  await page.locator('summary').filter({hasText:'linear_space_generator'}).click();
  assert(await page.getByRole('link',{name:'Open Lean proof · linear_space_generator',exact:true}).isVisible());
  await page.reload();
  assert.equal(page.url(),repairUrl);
  assert(await page.getByRole('heading',{name:'Corrected statement'}).isVisible());
  await page.goBack();
  await page.locator('.result-list').waitFor();
  assert.equal(await page.locator('.result-list li').count(),2);

  await page.getByRole('link',{name:'Proof map',exact:true}).click();
  const map = page.locator('.paper-map');
  await map.waitFor();
  assert.equal(await map.locator('a').count(),15);
  assert(await map.locator('img').evaluate(async img=>{await img.decode();return img.naturalWidth>0}));
  const lemma3 = map.getByRole('link',{name:/^Lemma 3 ·/});
  await lemma3.focus();
  await lemma3.press('Enter');
  const body = page.locator('.paper-body');
  await page.getByRole('heading',{name:'Remaining question'}).waitFor();
  assert.match(await body.innerText(),/rounded positions.*unresolved/i);
  assert.match(await body.innerText(),/exact rational matrices/);
  await body.locator('.dependencies [data-kind=disputed] a[href$="item=theorem-3"]').click();
  await page.getByRole('heading',{name:'The general circuit evaluator',exact:true}).waitFor();
  assert.match(await body.innerText(),/Independent Lean proof/);
  await body.locator('.dependencies [data-kind=alternative] a[href$="item=prefix-evaluator"]').click();
  await page.getByText('theorem_three',{exact:true}).click();
  const proof = page.getByRole('link',{name:'Open Lean proof · theorem_three',exact:true});
  assert.match(await proof.getAttribute('href'),/PrefixDepthBound\.lean#L141$/);
  await proof.click();
  assert.match(page.url(),/PrefixDepthBound\.lean#L141$/);
  await page.goBack();
  assert(await page.getByRole('heading',{name:'Lean declarations'}).isVisible());
  await page.goto(base+'#paper=01&item=theorem-3');
  await page.reload();
  await page.locator('a[href*="panel=variant"]').first().click();
  assert(await page.locator('dialog [data-field]').count()>0);

  await page.goto(base+'#paper=01');
  assert(await page.getByText('Build performed on 5 December 2026.',{exact:true}).isVisible());
  await page.getByRole('link',{name:'Definitions',exact:true}).click();
  await page.locator('.definition-list').waitFor();
  assert.equal(await page.locator('.definition-list details').count(),15);
  await page.goto(base+'#paper=01&section=results');
  await page.locator('.result-list').waitFor();
  const resultLinks = await page.locator('.result-list a').evaluateAll(links=>links.map(a=>[a.href,a.querySelector('b').textContent]));
  assert.equal(resultLinks.length,12);
  for (const [href,name] of resultLinks) {
    await page.goto(href);
    await body.locator('.item-title .crumb').filter({hasText:name+' ·'}).waitFor();
    assert(await body.getByRole('heading',{name:'Published argument'}).isVisible(),href);
    assert(await body.locator('a[href*=".lean#L"]').count()>0,href);
    assert(await body.locator('a[href*=".tex#L"]').count()>0,href);
  }
  for (const width of [1120,375]) {
    await page.setViewportSize({width,height:800});
    await page.goto(base+'#paper=13');
    assert.deepEqual(await body.locator('.paper-counts strong').allTextContents(),['10/10','8','2','0']);
    await page.getByRole('link',{name:'Proof map',exact:true}).first().click();
    const nodes = page.locator('.paper-map a');
    await nodes.first().waitFor();
    const links = await nodes.evaluateAll(xs=>xs.map(x=>[x.href,x.title]));
    assert.equal(links.length,21);
    for (const [href,name] of links) {
      await page.goto(href);
      await body.locator('.item-title .crumb').filter({hasText:name}).waitFor();
      assert(await body.locator('a[href*=".lean#L"]').count()>0,href);
      assert(await body.locator('a[href*=".tex#L"]').count()>0,href);
    }
    await page.goto(base+'#paper=13&section=map');
    const time = map.getByRole('link',{name:/Theorem 2 .*Rationals, T/});
    for (const [scope,negative,positive] of [
      ['Rationals','theorem2_quadratic_counterexample','cubic_rational_ahat'],
      ['Dyadics','theorem2_dyadic_counterexample','quadratic_dyadic_ahat']]) {
      const node=map.getByRole('link',{name:new RegExp('Theorem 2 .*'+scope+', T')});
      assert.match(await node.getAttribute('aria-label'),/AHAT ⊆ TIME counterexample · TIME ⊆ AHAT proved/);
      const list=body.getByRole('heading',{name:'Theorem 2 · '+scope+', T(m) = m²'}).locator('+ ul');
      for (const [label,key] of [['counterexample in Lean',negative],['proved in Lean',positive]]) {
        const href=await list.getByRole('link',{name:label,exact:true}).getAttribute('href');
        assert.equal(href,await page.evaluate(k=>papers['13'].audit.declarations[k].href,key));
      }
    }
    await time.focus();
    await time.press('Enter');
    await page.reload();
    assert.match(await body.innerText(),/AHAT\(D,T\) ⊆ TIME\(T\)/);
    assert.match(await body.innerText(),/TIME\(T\) ⊆ AHAT\(D,T\)/);
    assert.match(await body.innerText(),/Refuted over ℚ/);
    await body.locator('a[href*="item=quadratic-clock"]').first().click();
    await body.locator('.item-title .crumb').filter({hasText:'Quadratic local clock'}).waitFor();
    assert(await body.getByRole('link',{name:'Counterexample and local running times'}).isVisible());
    assert(await body.getByText('theorem2_quadratic_counterexample',{exact:true}).count()>0);
    assert(await body.locator('a[href*="QuadraticLocalModel.lean#L"]').count()>0);
    await page.goBack();
    await body.locator('.item-title .crumb').filter({hasText:'Theorem 2'}).waitFor();
    await page.goBack();
    await map.waitFor();
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
  }
  await page.setViewportSize({width:1120,height:800});
  for (const number of ['02','03','04','05','06','07','14','44','46','47','48','49','50','51','52','53','54','55']) {
    await page.goto(base+'#paper='+number);
    await page.locator('.paper-title .crumb').filter({hasText:'Paper '+number}).waitFor();
    assert(await body.getByRole('heading',{name:'Result inventory pending'}).isVisible(),number);
    assert.equal(await page.locator('.paper-counts').count(),0);
    assert.equal(await body.getByRole('link',{name:'Versioned source'}).isVisible(),number!=='55');
    assert(await body.locator('.claim-list a').count()>0,number);
  }
  await body.locator('.claim-list a').first().click();
  assert(await page.locator('dialog').isVisible());
  await page.setViewportSize({width:375,height:667});
  for (const hash of ['','#paper=01','#paper=01&section=map','#paper=01&item=lemma-4']) {
    await page.goto(base+hash);
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),hash);
  }
  await page.goto(base+'#paper=01&section=map');
  const mobileEdge = body.locator('.dependencies [data-kind=disputed] a[href$="item=theorem-3"]');
  await mobileEdge.click();
  await page.getByRole('heading',{name:'The general circuit evaluator',exact:true}).waitFor();
  assert.match(await body.innerText(),/general signed-magnitude model/);
  console.log('Offline paper navigation passed: 33 papers, corrections, all result pages, keyboard map links, proof sources, model cards, reload, Back and mobile layout.');
}
