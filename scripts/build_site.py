"""Build the setup-first site and the existing atlas at their stable URLs."""
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from html import escape as e
from pathlib import Path
from string import Template
from urllib.parse import quote
from fetch_sources import prepare
from registry import ROOT, load, location, checked_results

REPO = 'https://github.com/yurakuratov/neural-expressivity-atlas'
LEGACY = 'docs/expressivity/'
HEADER = Template((ROOT/'site/header.html').read_text())
TEMPLATE = Template((ROOT/'site/layout.html').read_text())


def link(url, text):
    return f'<a href="{e(url, quote=True)}">{e(text)}</a>'


def tile(url, title, note):
    return f'<a class="tile" href="{e(url)}"><strong>{e(title)}</strong><span>{e(note)}</span></a>'


def grid(items):
    return '<div class="grid">'+''.join(items)+'</div>'


def terms(rows):
    return '<dl class="contract">'+''.join(f'<dt>{e(k)}</dt><dd>{e(v)}</dd>' for k,v in rows)+'</dl>'


def payload(out, name, data):
    (out/name).write_text(json.dumps(data,ensure_ascii=False)+'\n')


def build(out, revision, require_verification=False):
    db = load()
    papers, setups, tasks, results, gaps = (db[k] for k in ('papers','setups','tasks','results','gaps'))
    verified = checked_results(revision, require_verification)
    by_legacy = {}
    public = {}
    for id,r in results.items():
        for key in r.get('legacyClaims',[]): by_legacy.setdefault(key,[]).append(id)
        proof = verified.get(id) if r.get('declaration') else None
        if proof:
            key = r['origin']
        elif r.get('declaration'):
            key = 'pending'
        elif r.get('derivation'):
            key = 'derived'
        else:
            key = 'awaiting'
        public[id] = dict(title=r['title'],evidence=key,derived=bool(r.get('derivation')),paper=r.get('paper'),
                          item=r.get('auditItem'),declaration=r.get('declaration'))
    public_catalog = dict(results=public,byLegacy=by_legacy)
    registry = json.loads(subprocess.check_output(['node','scripts/export_setups.cjs'],cwd=ROOT,
                          input=json.dumps(public_catalog),text=True))
    labels = registry.pop('labels')
    legacy_search = registry.pop('search')
    reverse = registry.pop('reverse')
    for id,row in public.items():
        row['label'] = labels[row['evidence']]
        if row['derived'] and row['evidence'] != 'derived':
            row['label'] = labels['derived']+' · '+row['label']
        row['verification'] = 'Setup checked' if verified.get(id,{}).get('contract') else row['label']
    variants = registry['variants']
    for id, variant in variants.items():
        variant['url'] = LEGACY + 'index.html#panel=variant&item=' + id
        variant['family'] = {'transformer':'Transformer', 'recurrent':'Recurrent'}.get(
            variant['family'], variant['family'].capitalize())
    for id, setup in setups.items():
        if 'variant' in setup:
            if setup['variant'] not in variants:
                raise ValueError(f'Unknown architecture variant in {id}')
            variant = dict(variants[setup['variant']])
        else:
            paper = papers[setup['paper']]
            variant = dict(url=paper['recordUrl'], values=setup['fields'])
            for field in variant['values']:
                if field not in registry['fields']:
                    raise ValueError(f'Unknown architecture field {field} in {id}')
        variants[id] = {**variant, 'title':setup['title'], 'family':setup['family']}
    for id,v in variants.items():
        v['claims']=[dict(id=k,title=r['title'],label=public[k]['label'])
                     for k,r in results.items() if id in r['setups']]
    payload(out,'architectures.json',registry)
    stamp = link(REPO+'/commit/'+revision,revision[:10]) if revision else 'Local preview'
    def page(name,title,body):
        (out/name).write_text(TEMPLATE.substitute(title=e(title),revision=stamp,body=body,header=HEADER.substitute(root='')))
    def cards(records,prefix,caption):
        return grid(tile(prefix+r['id']+'.html',r['title'],caption(r)) for r in records)
    def result_cards(records):
        return cards(records,'result-',lambda r:r['kind']+' · '+public[r['id']]['label'])
    def setup_link(id):
        return link('compare.html?left='+id,variants[id]['title'])
    def result_link(id):
        return link('result-'+id+'.html',results[id]['title'])
    titles = [('uniform-simulation','General simulation'),('prefix-xor','One-layer prefix tracker'),('decision-xor','Final decision family')]
    walk = '<aside class="walk"><h2>The PARITY walkthrough</h2><ol>'+''.join('<li>'+link('result-'+key+'.html',title)+'</li>' for key,title in titles)+'</ol></aside>'
    collections = grid([
        tile(LEGACY+'architectures.html','Architecture bounds','Browse constructions and exclusions by task, resources, and output.'),
        tile(LEGACY+'papers.html','Paper audits','Inspect theorem statements, counterexamples, and repairs.'),
        tile('docs/proof-map/index.html','Proof dependencies','Trace how paper theorems are used in later constructions.'),
        tile(LEGACY+'index.html','Full evidence matrix','Explore languages, circuits, state tracking, and literature evidence.'),
        tile('contribute.html','Open questions','Find a scoped question or submit a result.'),
    ])
    home = Template((ROOT/'site/home.html').read_text())
    page('index.html', 'Home', home.substitute(walk=walk, collections=collections, filters=''.join(
        '<option value="'+k+'">'+e(v)+'</option>' for k,v in labels.items() if k not in ('pending','na'))))
    page('tasks.html','Task setups','<h1>Task setups</h1><p class="lead">Choose the input, output timing, and criterion for a correct answer.</p>'+cards(tasks.values(),'task-',lambda r:r['output'])+'<h2>More tasks in the atlas</h2>'+link(LEGACY+'index.html#map=tracking','Group products and state tracking')+' · '+link(LEGACY+'index.html#map=formal','Formal languages'))
    for id,t in tasks.items():
        covered=[r for r in results.values() if id in r['tasks']]
        related=[g for g in gaps.values() if g['task']==id]
        contract_lean = '<pre>import NNExpressivity\n#check '+e(t['lean'])+'</pre>' if t.get('lean') else ''
        body=link('tasks.html' ,'Task setups')+'<h1>'+e(t['title'])+'</h1>'+terms([*t.get('parameters',{}).items(), *((k.title(),t[k]) for k in ('input','domain','output','timing','success'))])+contract_lean+'<h2>Results and evidence</h2>'+result_cards(covered)+'<p>'+link(t['comparison'],'Compare constructions, exclusions, and literature evidence for this output')+'</p>'
        if related: body+='<h2>Open work</h2>'+''.join(link('contribute.html#'+g['id'],g['title']) for g in related)
        page('task-'+id+'.html',t['title'],body+'<h2>Compare task contracts</h2>'+cards([x for x in tasks.values() if x['id']!=id],'task-',lambda r:r['output']))
    page('compare.html', 'Compare architectures', (ROOT/'site/compare.html').read_text())
    page('results.html','Results','<h1>Results</h1>'+result_cards(results.values())+'<h2>Explore the wider collection</h2>'+link(LEGACY+'papers.html','Published papers and audits')+' · '+link(LEGACY+'index.html','Literature, derived bounds, and gaps'))
    for id,r in results.items():
        proof = verified.get(id)
        status = public[id]
        body = link('results.html','Results')+'<h1>'+e(r['title'])+'</h1>'
        body += '<p class="label">'+e(r['kind'])+' · '+e(status['label'])+'</p>'
        if r.get('condition'):
            body += '<p><strong>Conditional on '+e(r['condition'])+'</strong></p>'
        body += '<p class="lead">'+e(r['claim'])+'</p><h2>Scope and hypotheses</h2><p>'+e(r['correspondence'])+'</p>'
        ends = r.get('endpoints',{})
        for role,setup in ends.items():
            body += '<p>'+role.title()+' setup · '+setup_link(setup)+'</p>'
        body += '<p>'+' · '.join([setup_link(k) for k in r['setups'] if k not in ends.values()]
                                  +[link('task-'+k+'.html',tasks[k]['title']) for k in r['tasks']])+'</p>'
        if 'paper' in r:
            p=papers[r['paper']]
            body += '<p>'+link('source-'+p['id']+'.html',p['title'])+' · '+link(p['recordUrl'],p['version']+' · '+r['locator'])+'</p>'
            if r.get('auditItem'):
                audit = LEGACY+'papers.html#paper='+p['id']+'&item='+r['auditItem']
                body += '<p>'+link(audit,'Read the source audit and its directions')+'</p>'
                if r['paper']=='13' and r['auditItem'] in reverse:
                    direction=reverse[r['auditItem']]
                    proof_path=direction['href'].removeprefix('../../')
                    href=REPO+'/blob/'+revision+'/'+proof_path if revision else proof_path
                    body += '<p>'+link(audit+'&direction=reverse','Reverse inclusion at the quadratic clock')+' · '+link(href,direction['name'])+'</p>'
            review = r.get('review')
            body += '<h2>Source correspondence review</h2>'
            body += terms([('Verdict',review['verdict']),('Reviewer',review['reviewer']),
                           ('Source version',review['version'])]) if review else '<p>No independent review recorded for this statement.</p>'
        if r.get('derivation'):
            body+='<h2>Derivation</h2><ol>'+''.join('<li>'+e(step)+'</li>' for step in r['derivation'])+'</ol>'
        if r['uses']: body += '<h2>Uses</h2>'+' · '.join(result_link(x) for x in r['uses'])
        downstream=[x for x in results.values() if id in x['uses']]
        if downstream: body += '<h2>Used by</h2>'+result_cards(downstream)
        if r.get('declaration'):
            file,line=location(r)
            source=REPO+'/blob/'+revision+'/'+quote(file.as_posix())+'#L'+str(line) if revision else file.as_posix()+'#L'+str(line)
            code='import '+r['module']+'\n#check '+r['declaration']
            if id=='decision-xor': code=(ROOT/'examples/downstream/Example.lean').read_text().strip()
            body += '<h2>Lean verification</h2><p>'+e(status['verification'])+'</p>'
            if proof:
                body += '<details><summary>Checked signature</summary><pre>'+e(proof['signature'])+'</pre></details>'
            body += '<h2>Use in Lean</h2><button data-copy>Copy Lean example</button><pre><code>'+e(code)+'</code></pre>'+link(source,r['declaration']+' ↗')
        credits=[('Result authors',', '.join(r['authors']))]
        if r.get('sourceAuthors'): credits.append(('Authors of the audited paper',', '.join(r['sourceAuthors'])))
        if r.get('formalizers'): credits.append(('Formalization',', '.join(r['formalizers'])))
        body += '<h2>Provenance</h2>'+terms(credits)
        page('result-'+id+'.html',r['title'],body)
    body='<h1>Contribute</h1><p class="lead">Bring a paper, a setup correction, a Lean proof, or a question with a precise success criterion.</p>'+link(REPO+'/issues/new/choose','Open a contribution issue')+' · '+link(REPO+'/blob/'+(revision or 'main')+'/CONTRIBUTING.md','Contributor guide')
    for g in gaps.values():
        details=[('Evidence',labels[g['evidence']]),('Prior work',g['prior']),('Resolution',g['resolution']),('Starting definition',g['startingPoint'])]
        if g.get('date'): details.append(('Evidence date',g['date']))
        body+='<section class="section" id="'+g['id']+'"><h2>'+e(g['title'])+'</h2><p>'+setup_link(g['setup'])+' · '+link('task-'+g['task']+'.html',tasks[g['task']]['title'])+'</p>'+terms(details)
        if g.get('scope'): body+=link(g['scope'],'Dated source or search scope')+' · '
        body+=link(g['url'],'Prior evidence')+'</section>'
    page('contribute.html','Contribute',body+'<h2>More research questions</h2>'+link(LEGACY+'index.html#panel=gaps','Research gaps in the full atlas'))
    search = [dict(title=g['title'],kind='Research question',evidence=g['evidence'],
                   url='contribute.html#'+g['id'], keywords=' '.join([g['id'],tasks[g['task']]['title'],g['prior']]))
              for g in gaps.values()]
    for id,r in results.items():
        search.append(dict(title=r['title'],url='result-'+id+'.html',kind=r['kind'],
            evidence=public[id]['evidence'],derived=public[id]['derived'],label=public[id]['label'],condition=r.get('condition'),
            keywords=' '.join([r.get('declaration',''),r['claim'],r['correspondence'],
                *[tasks[k]['title'] for k in r['tasks']],*[variants[k]['title'] for k in r['setups']],
                *r['setups'],*r['authors'],papers.get(r.get('paper'),{}).get('title',''),
                'Paper '+r['paper'] if r.get('paper') else '',r.get('locator','')])))
    search += [dict(title=t['title'],url='task-'+t['id']+'.html',kind='Task') for t in tasks.values()]
    search += [dict(title=v['title'],url='compare.html?left='+key,kind=v['family']) for key,v in variants.items()]
    for p in papers.values():
        id=p['id']
        associated=[r for r in results.values() if r.get('paper')==id]
        paper_body='<h1>'+e(p['title'])+'</h1><p id="file-locator"></p><p>'+link(p['recordUrl'],'Paper record')+' · '+link(p.get('sourceUrl',p['pdf']),'Versioned source')+'</p>'
        if associated: paper_body+='<h2>Registered claims</h2>'+result_cards(associated)
        page('source-'+id+'.html',p['title'],paper_body)
        paper_url=LEGACY+'papers.html#paper='+id if p.get('viewer') else 'source-'+id+'.html'
        search.append(dict(title=p['title'],url=paper_url,kind='Paper',keywords='Paper '+id+' '+p.get('version',p['recordUrl'])))
    for entry in legacy_search:
        result_page=entry.pop('resultPage',None)
        answer=entry.pop('answer',None)
        steps=entry.pop('steps',None)
        premises=entry.pop('premises',None)
        if result_page:
            grid_url=entry['url']
            body='<h1>'+e(entry['title'])+'</h1><p>'+e(answer)+' · '+e(labels[entry['evidence']])+'</p>'
            body+='<p><strong>Conditional on '+e(entry['condition'].removeprefix('if '))+'</strong></p>'
            if steps:
                body+='<h2>Derivation</h2><ol>'+''.join('<li>'+e(re.sub(r'\[([^\]]+)\]\([^)]+\)',r'\1',step))+'</li>' for step in steps)+'</ol>'
            for key in premises or []:
                body+='<p>'+link(LEGACY+'index.html#panel=claim&item='+key,'Premise and evidence · '+key)+'</p>'
            body+='<p>'+link(grid_url,'Inspect the exact model and task in the grid')+'</p>'
            page(result_page,entry['title'],body)
            entry['url']=result_page
    search.extend(legacy_search)
    for entry in search:
        entry.setdefault('label',labels.get(entry.get('evidence'),''))
    payload(out,'search.json',search)
    public_js = 'globalThis.atlasCatalog = '+json.dumps(public_catalog,ensure_ascii=False)+';\n'
    copy_legacy(out,papers,revision)
    (out/LEGACY/'registered-claims.js').write_text(public_js)
    shutil.copytree(ROOT/'site/brand',out/'brand')
    for name in ('atlas.css','atlas.js'): shutil.copyfile(ROOT/'site'/name,out/name)


def copy_legacy(out,papers,revision):
    """Keep legacy routes. Resolve offline bibliography links in the Pages build."""
    def public_text(text):
        for p in papers.values():
            prefix = r'(?:\.\./)+materials/'+re.escape(p['archiveStem'])
            text=re.sub(prefix+r'\.pdf',lambda _:p['pdf'],text)
            text=re.sub(prefix+'/',lambda _:'../../source-'+p['id']+'.html?file=',text)
        text=re.sub(r'(?:\.\./)+materials/publisher-editions/(\d+)-[^\s)"\']+',lambda m:papers[m[1]]['recordUrl'],text)
        text=re.sub(r'(?:\.\./)+materials/README\.md(?:#[\w-]+)?','../../docs/expressivity/papers.html',text)
        return text
    for folder in ('docs','lean'):
        for src in (ROOT/folder).rglob('*'):
            if src.suffix not in {'.html','.js','.css','.md','.json','.lean','.png','.tex','.pdf'}:
                continue
            rel=src.relative_to(ROOT)
            dest=out/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            if src.suffix in {'.js','.html','.md'}:
                text=public_text(src.read_text())
                # Legacy pages sit two directories below the root; audit notes sit three below.
                if folder=='lean': text=text.replace('../../source-', '../../../source-')
                if src.suffix=='.html':
                    text=text.replace('<script defer src="maps.js">','<script defer src="registered-claims.js"></script><script defer src="maps.js">')
                    root='../' * (len(rel.parts)-1)
                    text=text.replace('../../site/brand/',root+'brand/')
                    text=re.sub(r'<header class="atlas-header" data-offline>.*?</header>',
                                lambda _:HEADER.substitute(root=root),text,count=1,flags=re.S)
                    text=re.sub(r'<a data-offline [^>]*>Papers</a>','',text)
                if revision and src.suffix in {'.html','.js'}:
                    text=re.sub(r'\.\./\.\./(lean/[^)\s\x22\x27]+\.lean#L\d+)', lambda m: REPO+'/blob/'+revision+'/'+m[1], text)
                dest.write_text(text)
            else: shutil.copyfile(src,dest)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--serve',action='store_true')
    parser.add_argument('--require-verification',action='store_true')
    args=parser.parse_args()
    prepare()
    subprocess.run(['python3','docs/expressivity/build_catalog.py'],cwd=ROOT,check=True)
    revision=os.environ.get('GITHUB_SHA','')
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        stage=Path(temp)/'site';stage.mkdir()
        build(stage,revision,args.require_verification)
        dest=ROOT/'dist'
        if dest.exists(): shutil.rmtree(dest)
        stage.rename(dest)
    if args.serve:
        subprocess.run(['python3','-m','http.server','8000','--bind','127.0.0.1','--directory',str(dest)],check=True)


if __name__=='__main__':
    main()
