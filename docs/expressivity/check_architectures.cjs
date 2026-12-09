const assert=require('node:assert/strict');
const {pathToFileURL}=require('node:url');
const path=require('node:path');
const {chromium}=require(process.env.PW_MODULE || 'playwright');

(async()=>{
  const browser=await chromium.launch({executablePath:process.env.PW_CHROME,headless:true});
  try{
    const context=await browser.newContext({offline:true,viewport:{width:1280,height:900}});
    const page=await context.newPage(),errors=[];
    page.on('pageerror',e=>{errors.push(e.message);console.error(e)});
    const base=pathToFileURL(path.join(__dirname,'architecture-maps.html')).href;
    const go=async hash=>{await page.goto(base+'#'+hash);await page.waitForFunction(()=>state && state.arch===current().arch && state.axes===current().axes && state.relation===current().relation && state.site===current().site && state.view===current().view)};
    const pin=name=>page.locator('svg').getByRole('link',{name,exact:true});
    const panel=page.locator('#selection');
    await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
    await page.getByRole('link',{name:'Architecture bounds',exact:true}).click();
    const grid = page.locator('#tf-lean-bounds');
    await grid.getByRole('heading',{name:'Sequence model classes and state tracking'}).waitFor();
    const gridURL = page.url();
    async function checkPinnedHeadings() {
      const region = grid.locator('.scroll');
      await region.scrollIntoViewIfNeeded();
      const readable = await region.evaluate(el => {
        const box = selector => el.querySelector(selector).getBoundingClientRect();
        const family = box('#full-attention'), weighted = box('#weighted-sum'), averaged = box('#average-hard');
        const fixedWeighted = box('#weighted-sum-fixed'), fixedWord = box('[data-model-heading="weighted-fixed"]');
        const first = box('[data-model-heading="nonuniform"]'), last = box('[data-model-heading="track-indexed"]');
        const softmax = box('#softmax-real'), cc = box('[data-model-heading="fl-cc"]');
        const causal = box('#softmax-log-depth'), log = box('[data-model-heading="liu-all"]');
        const fixed = box('[data-model-heading="softmax-log-depth-fixed"]');
        const dyadic = box('[data-model-heading="dyadic"]');
        const unique = box('#unique-hard'), guhat = box('[data-model-heading="track-guhat"]');
        const parityCell = box('[data-target="xor"][data-model="track-guhat"]');
        const aligned = (a,b) => Math.abs(a-b)<1;
        return aligned(family.left,fixedWord.left) && aligned(fixedWeighted.left,fixedWord.left) && aligned(fixedWeighted.right,fixedWord.right) && aligned(weighted.left,first.left) &&
          aligned(softmax.left,cc.left) && aligned(softmax.right,cc.right) &&
          aligned(causal.left,log.left) && aligned(causal.right,fixed.right) &&
          aligned(weighted.right,last.right) && aligned(averaged.left,dyadic.left) &&
          aligned(averaged.right,dyadic.right) && aligned(family.right,guhat.right) &&
          aligned(unique.left,guhat.left) && aligned(unique.right,guhat.right) &&
          aligned(unique.left,parityCell.left) && aligned(unique.right,parityCell.right) &&
          el.querySelector('[data-model-heading="track-guhat"]').headers==='full-attention unique-hard' &&
          [...el.querySelectorAll('thead th,.rname')].every(th=>th.scrollWidth<=th.clientWidth+1) &&
          el.clientHeight-box('thead').height>=3*box('#task-rows button').height;
      });
      assert(readable,'full-attention subgroups align with their results and leave readable data rows');
      const pinned = await region.evaluate(el => {
        el.scrollTop = el.scrollHeight;
        el.scrollLeft = el.scrollWidth;
        const bounds = el.getBoundingClientRect();
        const corner = el.querySelector('.axis').getBoundingClientRect();
        const group = el.querySelector('thead .group:last-child').getBoundingClientRect();
        const choice = el.querySelector('.choice:last-child').getBoundingClientRect();
        const label = el.querySelector('#task-rows tr:last-child .rname').getBoundingClientRect();
        const hit = rect => document.elementFromPoint(rect.x + rect.width/2, rect.y + rect.height/2);
        return el.scrollTop > 0 && el.scrollLeft > 0 &&
          Math.abs(group.top - bounds.top) < 5 && Math.abs(corner.left - bounds.left) < 5 &&
          Math.abs(label.left - corner.left) < 3 && choice.top >= group.bottom &&
          hit(corner)?.closest('th') === el.querySelector('.axis') &&
          hit(choice)?.closest('th') === el.querySelector('.choice:last-child') &&
          hit(label)?.closest('th') === el.querySelector('#task-rows tr:last-child .rname');
      });
      assert(pinned,'column headings, row labels and corner stay visible after diagonal scrolling');
      await region.evaluate(el => el.scrollTo(0,0));
    }
    await checkPinnedHeadings();
    const details = grid.locator('.detail');
    const cell = (target,model) => grid.locator(`[data-target="${target}"][data-model="${model}"]`);
    assert.equal(await grid.locator('#class-rows button:visible').count(), 264);
    assert.match(await details.innerText(), /simple threshold DAGs/);
    await grid.locator('[data-dir=upper]').click();
    await cell('tc0','nonuniform').focus();
    await page.keyboard.press('Enter');
    await details.locator('a[href*="NonuniformTC0.lean#L"]').waitFor();
    const saved = page.url();
    assert.match(saved,/direction=upper&target=tc0&model=nonuniform$/);
    await page.reload();
    await details.getByText('Read corollary_one_one',{exact:true}).click();
    assert.match(await details.locator('pre').innerText(), /theorem corollary_one_one/);
    await grid.locator('[data-dir=lower]').click();
    await page.waitForFunction(()=>document.querySelector('.detail .status').textContent.includes('No search recorded'));
    assert.equal(await cell('tc0','nonuniform').getAttribute('aria-pressed'),'true');
    await page.goBack();
    await details.locator('a[href*="NonuniformTC0.lean#L"]').waitFor();
    assert.equal(page.url(), saved);
    await details.getByRole('link',{name:'Model card',exact:true}).click();
    await page.locator('dialog [data-field=bits]').waitFor();
    await page.goBack();
    await details.getByRole('link',{name:'Paper audit',exact:false}).click();
    await page.locator('.item-title .crumb').filter({hasText:'Corollary 1.1'}).waitFor();
    await page.goBack();
    // Inspect all directional cells offline, including gap evidence and embedded source.
    const checkedProofs = new Set();
    for (const direction of ['lower','upper']) {
      const entries = await grid.locator('#class-rows button').evaluateAll(buttons=>buttons.map(b=>({...b.dataset})));
      for (const {target,model} of entries) {
        await page.goto(gridURL+'#'+new URLSearchParams({direction,target,model}));
        const button = cell(target,model);
        await page.waitForFunction(([d,t,m])=>
          document.querySelector(`[data-dir="${d}"]`)?.getAttribute('aria-pressed')==='true' &&
          document.querySelector(`[data-target="${t}"][data-model="${m}"]`)?.getAttribute('aria-pressed')==='true',
          [direction,target,model]);
        assert(await details.locator('dl dt').count()>=5);
        assert(await details.locator('.refs a[href^="https://"]').count()>0);
        assert((await details.locator('.argument').textContent()).length>10);
        const badge = await button.locator('small').textContent();
        if (model === 'softmax-log-depth-fixed') assert.equal(badge,'No search recorded');
        if (model === 'liu-all' && target === 'ac0' && direction === 'upper') assert.match(await button.textContent(),/✕Derived/);
        assert.match(badge,/^(Atlas result|Literature result|Derived|No search recorded)/);
        assert.match(await details.locator('dl').innerText(), /Circuit class in this row/);
        assert(await button.locator('.uniformity').isVisible());
        const proof = details.locator('.local a[href*=".lean#L"]');
        assert.equal(await proof.count(),/Lean checked|Lean-checked premise/.test(badge)?1:0);
        if(await proof.count()){
          const [file,line]=(await proof.getAttribute('href')).split('#L');
          const source=require('node:fs').readFileSync(path.resolve(__dirname,file),'utf8').split('\n').slice(Number(line)-1).join('\n');
          const body=await details.locator('pre').textContent();
          assert(body.includes(' :=') && source.startsWith(body+'\n'),file);
          checkedProofs.add(file);
        }
      }
    }
    assert.equal(checkedProofs.size,5);
    await cell('tc0','weighted-fixed').click();
    assert.match(await details.locator('.status').innerText(),/Upper bound · ✓ Derived · Lean-checked premise/);
    assert.match(await details.locator('.argument').innerText(),/w\(n\) ≤ W/);
    await details.getByRole('link',{name:'corollary_one_one',exact:true}).waitFor();
    for (const output of ['final','prefix']) {
      await page.goto(gridURL+'#direction=upper&target=xor&model=weighted-fixed&output='+output);
      await page.reload();
      assert.match(await details.locator('.status').innerText(),/No search recorded/);
      assert.match(await details.locator('.argument').innerText(),/PARITY belongs to TC⁰/);
    }
    await grid.getByRole('link',{name:'Paper 15 · hard attention',exact:true}).click();
    await grid.getByRole('link',{name:'Inspect the upper-bound cell'}).click();
    assert.match(await details.locator('.status').innerText(),/Upper bound · ✓ Literature result · Awaiting Lean$/);
    assert.match(await details.locator('dl').innerText(),/leftmost maximizer/);
    await grid.getByRole('link',{name:'Paper 15 · hard attention',exact:true}).click();
    await grid.getByRole('link',{name:'Inspect the PARITY cell'}).click();
    await page.reload();
    assert.match(await details.locator('.status').innerText(),/✕ Derived/);
    assert.match(await details.locator('.argument').innerText(),/even Hamming weight/);
    await cell('xor','fl-cc').click();
    assert.match(await details.locator('.status').innerText(),/✓ Literature result · Awaiting Lean$/);
    assert.match(await details.locator('.attrs').innerText(),/cos\(πi\)/);
    assert.equal(await details.locator('a[href$="parity.tex#L199"]').count(),1);
    await grid.locator('[data-product=prefix]').click();
    await page.reload();
    assert.match(await details.locator('.status').innerText(),/No search recorded/);
    assert.match(await details.locator('.argument').innerText(),/every data position in one run/);
    await grid.locator('[data-product=final]').click();
    await cell('tc0','dyadic').click();
    assert.equal(await details.locator('.status').innerText(),'Upper bound · ✓ Literature result · Lean checked');
    assert.equal(await details.locator('a[href$="SatAttnTC0-v2.tex#L775"]').count(),1);
    assert.match(await details.locator('.attrs').innerText(),/size-preserving functions/);
    await details.locator('a[href$="paper=13&item=theorem-5"]').click();
    await page.locator('.paper-body summary').filter({hasText:'saturated_nonuniform_tc0'}).click();
    const saturationProof=page.getByRole('link',{name:'Open Lean proof · saturated_nonuniform_tc0'});
    await saturationProof.click();
    assert.match(page.url(),/Endpoints\.lean#L\d+$/);
    await page.goBack();
    await page.goBack();
    await grid.locator('[data-dir=lower]').click();
    assert.match(await details.locator('.status').innerText(),/No search recorded/);
    await cell('majority','dyadic').click();
    await page.reload();
    assert.equal(await grid.locator('#task-rows [data-target=majority][data-model=dyadic]').count(),1);
    assert.equal(await details.locator('.status').innerText(),'Final decision · ✓ Literature result · Lean checked');
    assert.equal(await details.locator('a[href$="SatAttnTC0-v2.tex#L498"]').count(),1);
    assert.equal(await details.locator('a[href$="panel=variant&item=fl-majority"]').count(),1);
    assert.match(await details.locator('.attrs').innerText(),/one token per bit/);
    await grid.locator('[data-product=prefix]').click();
    await page.reload();
    assert.equal(await details.locator('.status').innerText(),'Every prefix in one run · ▧ No search recorded');
    assert.match(await details.locator('.task-example').innerText(),/yes · yes · yes · no/);
    await grid.locator('[data-product=final]').click();
    assert.equal(await details.locator('.status').innerText(),'Final decision · ✓ Literature result · Lean checked');
    await grid.locator('[data-dir=upper]').click();
    for (const model of ['track-dcd1','track-dcd2']) {
      assert.match(await cell('nc1',model).textContent(),/✓Derived/);
      assert.match(await cell('ac0',model).textContent(),/✕Derived/);
      assert.match(await cell('tc0',model).textContent(),/No search recorded/);
    }
    // Compare the same cell under the two budgets, including a lower-level target.
    const levels = grid.getByLabel('Circuit levels'), budget = grid.getByLabel('CoT steps / loop repeats');
    await levels.selectOption('2');
    assert.equal(await grid.locator('#class-rows button:visible').count(),264);
    const order = ['ac0','tc0','nc1','ac1','tc1','nc2','ac2','tc2'];
    const reasoning = ['xs-discrete','xs-token-fixed','xs-fixed','xs-log','xs-loop-fixed','xs-loop-log'];
    for (const dir of ['lower','upper']) {
      await grid.locator(`[data-dir="${dir}"]`).click();
      for (const exponent of [1,2]) {
        await budget.selectOption(String(exponent));
        for (const model of reasoning) {
          const token = ['xs-discrete','xs-token-fixed'].includes(model);
          const boundClass = token ? (model==='xs-token-fixed'?'ac':'tc')+(exponent-1) : (model.endsWith('fixed')?'ac':'tc')+exponent;
          const rank = order.indexOf(boundClass);
          const badges = await grid.locator(`#class-rows [data-model="${model}"]`).evaluateAll(bs=>
            Object.fromEntries(bs.map(b=>[b.dataset.target,[b.classList[0],b.querySelector('small').textContent]])));
          for (const [i,target] of order.entries()) {
            let kind;
            if (token) {
              const fixed = model === 'xs-token-fixed', base = fixed ? 0 : 1;
              if (exponent === 1 && i === base) kind = 'equal';
              else if (dir === 'upper') kind = i >= rank ? 'covers' : !fixed && i === 0 ? 'fails' : 'missing';
              else kind = i <= base ? 'covers' : fixed ? 'fails' : i > rank ? 'depends' : 'missing';
            }
            else if (i===rank) kind='equal';
            else if (dir==='lower') kind=i<rank?'covers':'depends';
            else kind=i>rank?'covers':i===0?'fails':'depends';
            assert.equal(badges[target][0],kind,[exponent,dir,model,target].join('/'));
            if (i===rank && !token) assert.equal(badges[target][1],'Literature result · Awaiting Lean');
          }
        }
      }
    }
    for (const [target,model] of [['ac2','xs-fixed'],['tc2','xs-loop-log']]) {
      await cell(target,model).click();
      await budget.selectOption('1');
      assert.match(await details.locator('.status').innerText(),/✓ Derived/);
      await budget.selectOption('2');
      assert.match(await details.locator('.status').innerText(),/＝ Lit/);
      assert.equal(await cell(target,model).getAttribute('aria-pressed'),'true');
      await details.locator('.both a').first().click();
      assert.equal(await budget.inputValue(),'2');
      assert.equal(await levels.inputValue(),'2');
      await details.locator('.status').filter({hasText:'Lower bound · ＝ Lit'}).waitFor();
      await page.reload();
      await details.getByRole('link',{name:'Model card',exact:true}).click();
      await page.locator('dialog [data-field]').filter({hasText:'O((log n)²)'}).first().waitFor();
      await page.goBack();
      await grid.locator('[data-dir=upper]').click();
    }
    await cell('tc1','xs-discrete').click();
    await levels.selectOption('1');
    assert.equal(await budget.inputValue(),'2');
    assert.match(await details.locator('.status').innerText(),/✓ Literature result · Awaiting Lean$/);
    assert.match(await details.locator('.argument').innerText(),/k = 2.*TC¹/);
    await grid.locator('[data-dir=lower]').click();
    assert.match(await details.locator('.status').innerText(),/No search recorded/);
    await cell('s5','xs-discrete').click();
    assert.match(await details.locator('.status').innerText(),/No search recorded/);
    await budget.selectOption('1');
    assert.match(await details.locator('.status').innerText(),/Conditional on TC⁰ ≠ NC¹/);
    await page.goBack();
    await page.waitForFunction(()=>document.querySelector('#reasoning-budget').value==='2');
    await levels.selectOption('2');
    await cell('nc2','nonuniform').click();
    await levels.selectOption('1');
    assert.equal(await cell('nc1','nonuniform').getAttribute('aria-pressed'),'true');
    assert.equal(await budget.inputValue(),'2');
    await budget.selectOption('1');
    const taskCells = grid.locator('#task-rows button');
    assert.equal(await taskCells.count(),198);
    for (const output of ['final','prefix']) {
      const entries = await taskCells.evaluateAll(bs=>bs.map(b=>({...b.dataset})));
      for (const {target,model} of entries) {
        await page.goto(gridURL+'#'+new URLSearchParams({direction:'lower',target,model,output}));
        await page.waitForFunction(([t,m,o]) =>
          document.querySelector(`[data-product="${o}"]`)?.getAttribute('aria-pressed')==='true' &&
          document.querySelector(`[data-target="${t}"][data-model="${m}"]`)?.getAttribute('aria-pressed')==='true',
          [target,model,output]);
        assert(await details.locator('.refs a[href^="https://"]').count()>=1);
        if (model === 'liu-all' || model === 'softmax-log-depth-fixed') {
          const proved = model === 'liu-all' && target !== 'majority';
          assert.match(await details.locator('.status').innerText(),proved ? /✓ Derived$/ : /▧ No search recorded$/);
          assert.equal(await details.locator('a[href$="A-background.tex#L250"]').count(),1);
          if (proved) assert.match(await details.locator('.argument').innerText(),output === 'prefix' ? /prefix products in order/ : /last state/);
        }
        if (model === 'track-deltaproduct' && ['a5','s5'].includes(target)) {
          assert.match(await cell(target,model).textContent(),/✓Derived/);
          const reason = await details.locator('.argument').innerText();
          assert.match(reason,/gᵢ⁻¹⋯g₁⁻¹/);
          if (target === 'a5') assert.match(reason,/60 even permutations/);
          assert.match(reason,output === 'prefix' ? /each token in one scan/ : /initial state/);
          assert(await details.locator('a[href$="neurips_2024.tex#L884"]').count());
        }
        assert((await details.locator('.task-example').textContent()).includes('length zero'));
        assert.match(await details.locator('dl').innerText(),target==='majority'?/one token per bit/:/one token per element/);
        assert.equal(await details.locator('.both').textContent(),'');
      }
    }
    for (const output of ['final','prefix']) {
      await grid.locator(`[data-product="${output}"]`).click();
      for (const target of ['xor','z60','a4z5','a5','s5']) {
        for (const model of ['track-srn','track-gru','track-rnn','track-ids4']) {
          assert.match(await cell(target,model).textContent(),/✓Derived/);
        }
        for (const layers of [1,2]) {
          const possible = ['xor','z60'].includes(target) || layers===2 && target==='a4z5';
          assert.match(await cell(target,'track-dcd'+layers).textContent(),possible ? /✓Derived/ : /✕Derived/);
        }
        for (const exponent of ['1','2']) {
          await budget.selectOption(exponent);
          assert.match(await cell(target,'xs-token-fixed').textContent(),/✕DerivedNonuniform model$/);
          if (output==='prefix') {
            for (const model of ['xs-discrete','xs-fixed','xs-log'])
              assert.match(await cell(target,model).textContent(),/✕DerivedNonuniform model$/);
          }
          if (output==='final' && ['xor','z60','a4z5'].includes(target))
            assert.match(await cell(target,'xs-discrete').textContent(),/✓Derived/);
        }
        await budget.selectOption('1');
        assert.match(await cell(target,'track-invariant').textContent(),/✕Derived/);
        assert.match(await cell(target,'track-nonnegative').textContent(),/✕Derived/);
        for (const model of ['track-s4','track-s6']) {
          const expected=['a5','s5'].includes(target)?/✕DerivedConditional on TC⁰ ≠ NC¹/:/▧Searched/;
          assert.match(await cell(target,model).textContent(),expected);
        }
      }
    }
    for (const [mode,proof] of [['final','network_final_A4Z5'],['prefix','network_A4Z5']]) {
      await grid.locator('[data-product='+mode+']').click();
      await cell('xor','effective').click();
      await details.getByRole('link',{name:mode==='final'?'uniform_decision_parity':'uniform_prefix_parity',exact:true}).waitFor();
      assert.match(await details.locator('dl').textContent(),/depth ≤ 52/);
      await cell('a4z5','track-indexed').click();
      await details.getByRole('link',{name:proof,exact:true}).waitFor();
      assert.match(await cell('a4z5','track-indexed').textContent(),/✓Atlas result · Lean checked/);
      await details.getByRole('link',{name:'Compare the one-layer lower bound'}).click();
      await details.getByRole('link',{name:mode==='final'?'one_layer_final_impossible':'one_layer_prefix_impossible',exact:true}).waitFor();
      assert.match(await cell('a4z5','track-indexed-one').textContent(),/✕Atlas result · Lean checked/);
      for (const group of ['a5','s5']) {
        await cell(group,'track-indexed-one').click();
        assert.match(await cell(group,'track-indexed-one').textContent(),/✕Atlas result · Lean checked/);
        await details.getByRole('link',{name:group.toUpperCase()+'_'+mode+'_impossible',exact:true}).waitFor();
        await cell(group,'track-indexed').click();
        assert.match(await cell(group,'track-indexed').textContent(),/Conditional on TC⁰ ≠ NC¹/);
      }
      await cell('a4z5','track-orderless').click();
      assert.match(await cell('a4z5','track-orderless').textContent(),/✕Atlas result · Lean checked/);
    }
    await cell('a4z5','track-s4').click();
    assert.match(await details.locator('.argument').textContent(),/rational-angle/);
    await details.getByRole('link',{name:'Closest fixed-fractional-precision result'}).click();
    await details.locator('.argument').filter({hasText:'common phase period'}).waitFor();
    assert.match(page.url(),/model=track-invariant/);
    await page.goBack();
    await details.getByRole('link',{name:'Search record and comparison papers'}).click();
    await page.locator('dialog').getByText(/Searched, 6 December/).waitFor();
    await page.goBack();
    await cell('s5','track-ids4').click();
    await page.reload();
    assert.match(await details.locator('.argument').innerText(),/one run/);
    assert.match(await details.locator('dl').innerText(),/BOS prepended/);
    await details.getByRole('link',{name:'Tracking evidence for this setting'}).click();
    await page.locator('dialog').getByText(/All prefix labels come from one run/).first().waitFor();
    await page.goBack();
    await cell('xor','track-gru').click();
    await details.getByRole('link',{name:'Model card',exact:true}).click();
    await page.locator('dialog [data-field=update]').waitFor();
    await page.goBack();
    for (const [target,model,scope] of [
      ['tc0','effective','L-uniform sim.'], ['tc0','nonuniform','Nonuniform class'],
      ['xor','track-rnn','Fixed model'], ['s5','track-s6','L-uniform sim.'],
      ['xor','track-s6','Fixed model'], ['xor','polynomial-advice','Length advice'],
      ['s5','xs-loop-log','Nonuniform model'], ['xor','effective','L-uniform sim.']
    ]) {
      await grid.locator('[data-dir=upper]').click();
      await cell(target,model).click();
      assert.equal(await cell(target,model).locator('.uniformity').textContent(),scope);
      assert((await cell(target,model).getAttribute('aria-label')).includes(scope));
      assert((await details.locator('dl').textContent()).includes('Model across lengths'));
    }
    await cell('xor','pause-fixed-both').click();
    assert.match(await details.locator('.status').textContent(),/✕ Derived/);
    await cell('s5','nonuniform').click();
    assert.match(await cell('s5','nonuniform').textContent(),/Conditional on TC⁰ ≠ NC¹/);
    await details.locator('.local a[href*="NonuniformTC0.lean#L"]').waitFor();
    await cell('s5','xs-loop-log').click();
    await grid.locator('[data-product=final]').click();
    await grid.locator('[data-product=prefix]').click();
    await page.reload();
    assert.match(await details.locator('.argument').textContent(),/position i selects output node i/);
    const taskStatus=await details.locator('.status').textContent();
    await grid.locator('[data-dir=upper]').click();
    assert.equal(await details.locator('.status').textContent(),taskStatus);
    await details.getByRole('link',{name:'Worked example and cross-architecture evidence'}).click();
    await page.locator('dialog').getByText(/arbitrary permutations|One token per permutation/).first().waitFor();
    await page.goBack();
    await page.setViewportSize({width:375,height:700});
    await checkPinnedHeadings();
    await cell('ac1','xs-loop-fixed').click();
    await details.getByRole('heading',{name:/AC¹ × Looped block/}).waitFor();
    assert.match(await details.locator('.status').textContent(),/＝ Lit/);
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    await page.setViewportSize({width:1280,height:900});
    const legacy='#arch=transformer&island=precision&axes=simulation&site=indexed%2Fnu';
    await page.goto(gridURL+legacy);
    await panel.locator('a[href*=".lean#L"]').first().waitFor();
    assert.equal(page.url(),base+legacy);
    await page.goto(gridURL);
    await grid.getByRole('link',{name:'Configuration maps',exact:true}).click();
    assert.equal(await page.locator('.island-map .island-title').count(),5);
    if(process.env.ARCH_MAP_PREVIEW)await page.screenshot({path:process.env.ARCH_MAP_PREVIEW});
    await pin('PARITY border').focus();
    await page.keyboard.press('Enter');
    await panel.getByRole('heading',{name:'Binary PARITY',exact:true}).waitFor();
    assert.match(await panel.innerText(),/outside nonuniform AC⁰/);
    assert.equal(await panel.locator('a[href*="2505.21024v1"]').count()>0,true);
    assert(await panel.locator('a[href*="1984-AC0-Parity.pdf"]').count()>0);
    await panel.locator('a[href*="panel=variant"]').first().click();
    assert(await page.locator('dialog [data-field=bits]').isVisible());
    await page.goBack();
    await panel.getByRole('heading',{name:'Binary PARITY',exact:true}).waitFor();
    await go('');
    await pin('Equal decision classes').click();
    await panel.getByRole('heading',{name:'Same decision languages'}).waitFor();
    assert.match(await panel.innerText(),/nonuniform TC¹/);
    assert.match(await panel.locator('.diff').innerText(),/Feedback channel/);
    for(const id of ['xs-log','xs-loop-log'])
      assert(await panel.locator('a[href*="panel=variant"][href$="item='+id+'"]').count()>0,id);
    await pin('Conditional separation · if TC⁰ ⊊ TC¹').click();
    await panel.getByRole('heading',{name:'if TC⁰ ⊊ TC¹'}).waitFor();
    const conditional=page.url();
    await page.reload();
    assert.equal(page.url(),conditional);
    assert(await pin('Conditional separation · if TC⁰ ⊊ TC¹').isVisible());
    await go('');
    await pin('Fixed-width latent feedback?').click();
    await panel.getByRole('heading',{name:'Nearest indexed results'}).waitFor();
    const gapText=await panel.innerText();
    for(const word of ['logspace','rounding','stopping','Polynomial width'])assert(gapText.toLowerCase().includes(word.toLowerCase()),word);
    await page.locator('#compare').selectOption('token/log');
    await panel.locator('.diff').waitFor();
    assert.match(await panel.locator('.diff').innerText(),/Payload|Information|Feedback channel/i);
    await page.reload();assert(await panel.locator('.diff').isVisible());
    await go('arch=transformer&island=precision&axes=simulation&site=indexed%2Fnu');
    assert(await panel.locator('a[href*=".lean#L"]').count()>0);
    await go('arch=transformer&island=attention&axes=evaluator&site=restricted%2Frat');
    assert(await panel.locator('a[href*="item=lemma-3"]').count()>0);
    await go('');
    await page.locator('#task').selectOption('s5');
    await page.locator('#output').selectOption('prefix');
    await page.getByRole('link',{name:'State-space models',exact:true}).click();
    await pin('IDS4 · full transitions · S₅ · Constructive Derived').click();
    await panel.getByRole('heading',{name:'Derivation'}).waitFor();
    assert.match(await panel.innerText(),/All prefix labels come from one run/);
    await page.locator('#output').selectOption('final');
    await page.waitForFunction(()=>document.querySelector('#selection')?.textContent.includes('Decode the last state'));
    await page.getByRole('link',{name:'Transformers',exact:true}).click();
    await pin('Log-precision transformer · S₅ · Impossible Derived · Conditional on TC⁰ ≠ NC¹').click();
    await page.waitForFunction(()=>document.querySelector('#selection')?.textContent.includes('Conditional on TC⁰ ≠ NC¹'));
    assert.equal(await page.locator('#task').inputValue(),'s5');
    await page.getByRole('link',{name:'Recurrent networks',exact:true}).click();
    await page.waitForFunction(()=>state.arch==='recurrent');
    assert.equal(await page.locator('#task').inputValue(),'s5');
    await page.setViewportSize({width:375,height:700});
    for(const arch of ['transformer','recurrent','ssm']){
      await go('arch='+arch);
      assert(await page.locator('.island-map').isVisible());
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
      await page.getByRole('link',{name:'Text',exact:true}).click();
      await page.locator('.text-islands').waitFor();
      await page.getByRole('link',{name:'State tracking',exact:true}).click();
      await page.locator('.site-list').waitFor();
      assert(await page.locator('.site-list a').count()>=5);
      await page.locator('.site-list a').first().click();
      await panel.waitFor();
      assert(await panel.locator('a[href*="panel=variant"]').count()>0);
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    }
    const charts=await page.evaluate(()=>Object.entries(architectureIslands).flatMap(([arch,islands])=>
      Object.entries(islands).flatMap(([island,data])=>data.charts.map(axes=>({arch,island,axes})))));
    for(const chart of charts){
      await go(String(new URLSearchParams({...chart,view:'text'})));
      const sites=await page.locator('.site-list a').count();
      assert.equal(sites,await page.evaluate(()=>Object.keys(state.g.sites).length),chart.axes);
      await page.locator('.site-list a').last().click();
      await panel.getByRole('heading',{level:2}).waitFor();
      assert(await panel.locator('a[href*="panel=variant"]').count()>0,chart.axes);
    }
    assert.deepEqual(errors,[]);
    console.log('Offline architecture atlas passed: 528 directional class cells at the logarithmic budget, independent level/budget selections, squared-log results and model cards, 396 task/output combinations, Liu et al. and fixed precision, paper 15 hard attention, paper 13 and strict MAJORITY, source-matched Lean proofs, grid bookmarks, legacy links, PARITY proof, conditional border, equivalence, model cards, Lean sources, latent gap, field comparison, task and output changes, keyboard, text view, Back, reload and mobile.');
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
