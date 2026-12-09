'use strict';
const byId = new Map(proofMap.map(node => [node.id, node]));
const graph = document.getElementById('graph');
const list = document.getElementById('list');
const dialog = document.getElementById('proof');
const title = node => node.title.join(' ');
const resultURL = node => '#result=' + encodeURIComponent(node.id);
const origin = node => node.group + ' · ' + node.label;
function svg(tag, attributes, parent, text) {
  const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
  for (const [key, value] of Object.entries(attributes)) el.setAttribute(key, value);
  if (text !== undefined) el.textContent = text;
  parent.append(el);
  return el;
}
function link(href, text) {
  const el = document.createElement('a');
  el.href = href;
  el.textContent = text;
  return el;
}
function relations(container, label, nodes) {
  if (!nodes.length) return;
  const line = document.createElement('div');
  line.className = 'dependencies';
  const caption = document.createElement('strong');
  caption.textContent = label;
  line.append(caption, ...nodes.map(node => link(resultURL(node), title(node))));
  container.append(line);
}

const defs = svg('defs', {}, graph);
const arrow = svg('marker', {id:'arrow', viewBox:'0 0 8 8', refX:7, refY:4,
  markerWidth:7, markerHeight:7, orient:'auto'}, defs);
svg('path', {d:'M0 0 L8 4 L0 8 Z', fill:'#667970'}, arrow);
const width = 220, height = 84;
for (const node of proofMap) {
  const parents = node.uses || [];
  parents.forEach((id, index) => {
    const parent = byId.get(id);
    const x = parent.xy[0] + width, y = parent.xy[1] + height / 2;
    const endX = node.xy[0] - 3;
    const endY = node.xy[1] + height * (index + 1) / (parents.length + 1);
    const middle = (x + endX) / 2;
    svg('path', {class:'edge', 'aria-hidden':'true', 'marker-end':'url(#arrow)',
      d:`M${x} ${y} C${middle} ${y},${middle} ${endY},${endX} ${endY}`}, graph);
  });
}
for (const node of proofMap) {
  const [x,y] = node.xy;
  const a = svg('a', {href:resultURL(node), class:'node ' + (node.group.startsWith('Paper ') ? 'paper' : 'project'),
    'aria-label':origin(node) + '. ' + title(node), transform:`translate(${x} ${y})`}, graph);
  svg('rect', {width, height, rx:5}, a);
  svg('text', {class:'origin', x:12, y:21}, a, origin(node));
  node.title.forEach((line, i) => svg('text', {class:'label', x:12, y:46+i*20}, a, line));

  const item = document.createElement('div');
  item.className = 'mobile-node';
  const category = document.createElement('small');
  category.textContent = origin(node);
  item.append(category, link(resultURL(node),title(node)));
  relations(item,'Uses', (node.uses || []).map(id => byId.get(id)));
  list.append(item);
}

function renderProof() {
  const id = new URLSearchParams(location.hash.slice(1)).get('result');
  const node = byId.get(id);
  if (!node) {
    if (dialog.open) dialog.close();
    return;
  }
  document.getElementById('origin').textContent = origin(node);
  document.getElementById('proof-title').textContent = title(node);
  document.getElementById('claim').textContent = node.summary;
  const related = document.getElementById('relations');
  related.replaceChildren();
  relations(related,'Uses on this map',(node.uses || []).map(id => byId.get(id)));
  relations(related,'Used by',proofMap.filter(result => result.uses?.includes(id)));
  document.getElementById('context-links').replaceChildren(...(node.links || []).map(([label,url]) => link(url,label)));
  const source = document.getElementById('source');
  source.textContent = node.file + '.lean · ' + node.theorem + ' ↗';
  source.href = node.source;
  document.getElementById('code').textContent = node.code;
  if (!dialog.open) dialog.showModal();
  dialog.scrollTop = 0;
  document.getElementById('proof-title').focus({preventScroll:true});
}
function closeProof() {
  history.replaceState(null, '', location.pathname + location.search);
  dialog.close();
}
document.getElementById('close').addEventListener('click', closeProof);
dialog.addEventListener('cancel', event => {event.preventDefault(); closeProof();});
window.addEventListener('hashchange', renderProof);
renderProof();
