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
from registry import ROOT, load, location

REPO = 'https://github.com/yurakuratov/neural-expressivity-atlas'
LEGACY = 'docs/expressivity/'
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


def build(out, revision):
    db = load()
    papers, setups, tasks, results, gaps = (db[k] for k in ('papers','setups','tasks','results','gaps'))
    registry = json.loads(subprocess.check_output(['node','scripts/export_setups.cjs'],cwd=ROOT))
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
    payload(out,'architectures.json',registry)
    stamp = link(REPO+'/commit/'+revision,revision[:10]) if revision else 'Local preview'
    def page(name,title,body):
        (out/name).write_text(TEMPLATE.substitute(title=e(title),revision=stamp,body=body))
    def cards(records,prefix,caption):
        return grid(tile(prefix+r['id']+'.html',r['title'],caption(r)) for r in records)
    def result_cards(records):
        return cards(records,'result-',lambda r:r['kind']+' · integrated Lean proof')
    def setup_link(id):
        return link('compare.html?left='+id,variants[id]['title'])
    def result_link(id):
        return link('result-'+id+'.html',results[id]['title'])
    titles = [('uniform-simulation','General simulation'),('prefix-xor','One-layer prefix tracker'),('decision-xor','Final decision family')]
    walk = '<aside class="walk"><h2>The PARITY walkthrough</h2><ol>'+''.join('<li>'+link('result-'+key+'.html',title)+'</li>' for key,title in titles)+'</ol></aside>'
    page('index.html','Home','<div class="hero"><div><h1>Neural Expressivity Atlas</h1><p class="lead">Explore what neural architectures can compute under specific assumptions. Follow a claim from its paper to its Lean proof.</p><div class="actions"><a class="button" href="tasks.html">Explore tasks →</a>'+link('compare.html','Compare architectures')+'</div></div>'+walk+'</div><section class="section"><h2>Find a setup, theorem, or paper</h2><label for="search">Search the atlas</label><input id="search" type="search" placeholder="Try PARITY, S4, or saturated attention"><ul class="search-results" id="matches" aria-live="polite"></ul></section><section class="section"><h2>Research collections</h2>'+grid([tile(LEGACY+'architectures.html','Architecture bounds','Browse constructions and exclusions by task, resources, and output.'),tile(LEGACY+'papers.html','Paper audits','Inspect theorem statements, counterexamples, and repairs.'),tile('docs/proof-map/index.html','Proof dependencies','Trace how paper theorems are used in later constructions.'),tile(LEGACY+'index.html','Full evidence matrix','Explore languages, circuits, state tracking, and literature evidence.'),tile('contribute.html','Open questions','Find a scoped question or submit a result.')])+'</section>')
    page('tasks.html','Task setups','<h1>Task setups</h1><p class="lead">Choose the input, output timing, and criterion for a correct answer.</p>'+cards(tasks.values(),'task-',lambda r:r['output'])+'<h2>More tasks in the atlas</h2>'+link(LEGACY+'index.html#map=tracking','Group products and state tracking')+' · '+link(LEGACY+'index.html#map=formal','Formal languages'))
    for id,t in tasks.items():
        covered=[r for r in results.values() if id in r['tasks']]
        related=[g for g in gaps.values() if g['task']==id]
        contract_lean = '<pre>import NNExpressivity\n#check '+e(t['lean'])+'</pre>' if t.get('lean') else ''
        body=link('tasks.html' ,'Task setups')+'<h1>'+e(t['title'])+'</h1>'+terms([(k.title(),t[k]) for k in ('input','domain','output','timing','success')])+contract_lean+'<h2>Checked results</h2>'+result_cards(covered)+'<p>'+link(t['comparison'],'Compare constructions, exclusions, and literature evidence for this output')+'</p>'
        if related: body+='<h2>Open work</h2>'+''.join(link('contribute.html#'+g['id'],g['title']) for g in related)
        page('task-'+id+'.html',t['title'],body+'<h2>Compare task contracts</h2>'+cards([x for x in tasks.values() if x['id']!=id],'task-',lambda r:r['output']))
    page('compare.html','Compare architectures','<h1>Compare architectures</h1><p class="lead">Select two setups to see which assumptions change. Follow a definition for its sources and derived properties.</p><label>Architecture family<select id="family"></select></label><div class="pair"><label>First setup<select id="left"></select></label><label>Second setup<select id="right"></select></label></div><label>Show fields<select id="diff"><option value="different">Differences</option><option value="all">All fields</option></select></label><p id="field-count" aria-live="polite"></p><p class="actions"><a id="left-source"></a><a id="right-source"></a></p><div class="tablewrap"><table><thead><tr><th>Field</th><th id="left-name">First setup</th><th id="right-name">Second setup</th></tr></thead><tbody id="rows"></tbody></table></div>')
    page('results.html','Results','<h1>Results</h1>'+result_cards(results.values())+'<h2>Explore the wider collection</h2>'+link(LEGACY+'papers.html','Published papers and audits')+' · '+link(LEGACY+'index.html','Literature, derived bounds, and gaps'))
    for id,r in results.items():
        file,line=location(r)
        source=REPO+'/blob/'+revision+'/'+quote(file.as_posix())+'#L'+str(line) if revision else file.as_posix()+'#L'+str(line)
        body=link('results.html','Results')+'<h1>'+e(r['title'])+'</h1><p class="label">'+e(r['kind'])+' · Lean proof</p><p class="lead">'+e(r['claim'])+'</p><h2>Scope and hypotheses</h2><p>'+e(r['correspondence'])+'</p><p>'+ ' · '.join([setup_link(i) for i in r['setups']]+[link('task-'+i+'.html',tasks[i]['title']) for i in r['tasks']])+'</p>'
        if 'paper' in r:
            p=papers[r['paper']]
            body+='<p>'+link(p['recordUrl'],p['title']+' · '+p['version']+' · '+r['locator'])+' · '+link(LEGACY+'papers.html#paper='+p['id'],'Full audit')+'</p>'
        if r['uses']: body+='<h2>Uses</h2>'+ ' · '.join(result_link(x) for x in r['uses'])
        downstream=[x for x in results.values() if id in x['uses']]
        if downstream: body+='<h2>Used by</h2>'+result_cards(downstream)
        code='import '+r['module']+'\n#check '+r['declaration']
        if id=='decision-xor': code=(ROOT/'examples/downstream/Example.lean').read_text().strip()
        body+='<h2>Use in Lean</h2><pre><code>'+e(code)+'</code></pre>'+link(source,r['declaration']+' ↗')
        credit='Paper authors' if 'paper' in r else 'Original result'
        body+='<h2>Provenance</h2>'+terms([(credit,', '.join(r['authors'])),('Formalization',', '.join(r['formalizers'])),('Independent reviewers',', '.join(r['reviewers']) or 'No independent reviewer recorded')])
        page('result-'+id+'.html',r['title'],body)
    body='<h1>Contribute</h1><p class="lead">Bring a paper, a setup correction, a Lean proof, or a question with a precise success criterion.</p>'+link(REPO+'/issues/new/choose','Open a contribution issue')+' · '+link(REPO+'/blob/'+(revision or 'main')+'/CONTRIBUTING.md','Contributor guide')
    for g in gaps.values():
        body+='<section class="section" id="'+g['id']+'"><h2>'+e(g['title'])+'</h2><p>'+setup_link(g['setup'])+' · '+link('task-'+g['task']+'.html',tasks[g['task']]['title'])+'</p>'+terms([('Status',g['status']),('Prior work',g['prior']),('Resolution',g['resolution']),('Starting definition',g['startingPoint'])])+link(g['url'],'Search scope and prior evidence')+'</section>'
    page('contribute.html','Contribute',body+'<h2>More research questions</h2>'+link(LEGACY+'README.md#research-gaps','Research gaps in the full atlas'))
    search=[dict(title=r['title'],url=stem+r['id']+'.html',kind=kind) for rows,stem,kind in [(tasks,'task-','Task'),(results,'result-','Result')] for r in rows.values()]
    search += [dict(title=v['title'],url='compare.html?left='+key,kind=v['family']) for key,v in variants.items()]
    for p in papers.values():
        id=p['id']
        page('source-'+id+'.html',p['title'],'<h1>'+e(p['title'])+'</h1><p id="file-locator"></p><p>'+link(p['recordUrl'],'Paper record')+' · '+link(p.get('sourceUrl',p['pdf']),'Versioned source')+'</p>')
        search.append(dict(title=p['title'],url=LEGACY+'papers.html#paper='+id if p.get('viewer') else p['recordUrl'],kind='Paper'))
    payload(out,'search.json',search)
    copy_legacy(out,papers,revision)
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
                    text=text.replace('<body>','<body><nav aria-label="Atlas home" style="padding:.45em 2%;background:#edf3ec"><a href="../../index.html">← Setup-first atlas</a></nav>',1)
                if revision and src.suffix in {'.html','.js'}:
                    text=re.sub(r'\.\./\.\./(lean/[^)\s\x22\x27]+\.lean#L\d+)', lambda m: REPO+'/blob/'+revision+'/'+m[1], text)
                dest.write_text(text)
            else: shutil.copyfile(src,dest)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--serve',action='store_true')
    args=parser.parse_args()
    prepare()
    subprocess.run(['python3','docs/expressivity/build_catalog.py'],cwd=ROOT,check=True)
    revision=os.environ.get('GITHUB_SHA','')
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        stage=Path(temp)/'site';stage.mkdir()
        build(stage,revision)
        dest=ROOT/'dist'
        if dest.exists(): shutil.rmtree(dest)
        stage.rename(dest)
    if args.serve:
        subprocess.run(['python3','-m','http.server','8000','--bind','127.0.0.1','--directory',str(dest)],check=True)


if __name__=='__main__':
    main()
