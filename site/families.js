(() => {
  'use strict';

  const byId = (id) => document.getElementById(id);
  const data = JSON.parse(byId('family-data').textContent);
  const table = byId('lf-table');
  const viewButtons = document.querySelectorAll('#families [data-view]');

  const MEANING = {
    '=': 'same family',
    '⊊': 'row strictly inside column',
    '⊋': 'row strictly contains column',
    '∥': 'incomparable',
    '⊉': 'row does not contain column',
    '?': 'direction unknown',
  };
  const OPEN = { value: null, steps: [] };
  const NO_CELL = { mark: '?', forward: OPEN, reverse: OPEN };

  // Last pair visited in each view, starting from the defaults.
  const last = {
    models: initialPair('models', 'mamba-bit', 'gated-rounded'),
    classes: initialPair('classes', 'nd-path', 'fb-ta'),
  };
  let current = null;

  function initialPair(view, left, right) {
    return data.models.includes(left) && data[view].includes(right)
      ? { view, left, right }
      : { view, left: data.models[0], right: data[view][0] };
  }

  function el(tag, attrs = {}, ...children) {
    const node = document.createElement(tag);
    for (const [name, value] of Object.entries(attrs)) node.setAttribute(name, value);
    node.append(...children);
    return node;
  }

  const title = (id) => data.nodes[id]?.title ?? id;
  const cellAt = (row, col) => data.cells[row]?.[col] ?? NO_CELL;
  const isOpen = (cell) => cell.forward.value === null || cell.reverse.value === null;
  const markText = (cell) => (isOpen(cell) && cell.mark !== '?' ? `${cell.mark}?` : cell.mark);

  function describe(row, col) {
    const cell = cellAt(row, col);
    const parts = [MEANING[cell.mark] ?? cell.mark];
    if (isOpen(cell) && cell.mark !== '?') parts.push(MEANING['?']);
    return `Row ${title(row)}, column ${title(col)}: ${parts.join(', ')}`;
  }

  /* Table */

  function rowHeading(id) {
    const [name, ...assumptions] = title(id).split(' · ');
    const heading = el('th', { scope: 'row', 'data-row': id, title: data.nodes[id]?.scope ?? '' }, name);
    if (assumptions.length) heading.append(' ', el('small', {}, assumptions.join(' · ')));
    return heading;
  }

  function tableCell(row, col) {
    const cell = cellAt(row, col);
    const label = describe(row, col);
    const button = el('button', {
      type: 'button', tabindex: '-1', title: label, 'aria-label': label, 'data-mark': cell.mark,
    }, markText(cell));
    return el('td', { 'data-row': row, 'data-col': col, class: cell.mark === '=' ? 'lf-eq' : '' }, button);
  }

  function buildTable(view) {
    const columns = data[view];
    const headings = columns.map((id) => el('th', {
      scope: 'col', 'data-col': id, title: title(id), 'aria-label': title(id),
    }, data.nodes[id]?.short ?? id));
    table.replaceChildren(
      el('thead', {}, el('tr', {}, el('th', { scope: 'col' }, 'Row vs column'), ...headings)),
      el('tbody', {}, ...data.models.map((row) =>
        el('tr', {}, rowHeading(row), ...columns.map((col) => tableCell(row, col))))),
    );
  }

  function setTabStop(button) {
    table.querySelector('button[tabindex="0"]')?.setAttribute('tabindex', '-1');
    button.setAttribute('tabindex', '0');
  }

  function highlight({ left, right }) {
    for (const node of table.querySelectorAll('[data-row], [data-col]')) {
      const { row, col } = node.dataset;
      node.classList.toggle('lf-on', row === left || col === right);
      const button = node.querySelector('button');
      if (!button) continue;
      const selected = row === left && col === right;
      button.setAttribute('aria-pressed', selected);
      if (selected) setTabStop(button);
    }
  }

  /* Inspector */

  function scopeEntry(id) {
    const { scope = '', setup } = data.nodes[id] ?? {};
    const body = el('dd', {}, scope);
    if (setup) {
      body.append(el('a', { href: `configure.html?setup=${encodeURIComponent(setup)}` }, 'Open setup'));
    }
    return [el('dt', {}, title(id)), body];
  }

  function reasoning(from, to, { value, steps }) {
    if (value === null) return 'Neither an inclusion nor an exclusion is recorded.';
    if (from === to) return 'Every family contains itself.';
    if (!steps.length) return 'No proof path is recorded.';
    const [first] = steps;
    if (steps.length === 1 && first.from === from && first.to === to) return 'Direct result.';
    if (value) return 'The inclusions below compose by transitivity.';
    const exclusion = steps.find((step) => !step.yes);
    return 'This inclusion would imply '
      + `${title(exclusion.from)} ⊆ ${title(exclusion.to)}, which the recorded exclusion rules out.`;
  }

  function stepItem({ from, to, yes, source }) {
    const item = el('li', {}, `${title(from)} ${yes ? '⊆' : '⊈'} ${title(to)}`);
    const record = data.sources[source];
    if (!record) {
      item.append(el('div', { class: 'lf-label' }, 'Source not recorded'));
      return item;
    }
    item.append(
      el('a', { href: record.url }, record.title),
      el('span', { class: 'lf-label' }, record.label),
    );
    if (record.note) item.append(el('details', {}, el('summary', {}, 'Proof details'), el('p', {}, record.note)));
    return item;
  }

  function directionSection(from, to, result) {
    const [symbol, verdict, tone] = {
      true: ['⊆', 'Included', 'lf-yes'],
      false: ['⊈', 'Not included', 'lf-no'],
      null: ['⊆?', 'Unknown', 'lf-open'],
    }[result.value];
    const section = el('section', { class: 'lf-direction' },
      el('h3', {}, `${title(from)} ${symbol} ${title(to)}`),
      el('p', {}, el('strong', { class: tone }, `${verdict}. `), reasoning(from, to, result)));
    if (result.steps.length) section.append(el('ol', {}, ...result.steps.map(stepItem)));
    return section;
  }

  function inspect({ view, left, right }) {
    const cell = cellAt(left, right);
    byId('lf-pair').replaceChildren(
      title(left), ' ', el('span', { 'data-mark': cell.mark }, markText(cell)), ' ', title(right),
    );
    byId('lf-swap').hidden = view !== 'models' || left === right;
    const members = [...new Set([left, right])];
    byId('lf-detail').replaceChildren(
      el('dl', { class: 'lf-scope' }, ...members.flatMap(scopeEntry)),
      directionSection(left, right, cell.forward),
      ...(left === right ? [] : [directionSection(right, left, cell.reverse)]),
    );
  }

  /* Navigation: the hash is the only source of the selected pair */

  function pairFromHash() {
    const match = /^#([a-z0-9-]+)\/([a-z0-9-]+)$/.exec(location.hash.replace(/%2f/i, '/'));
    if (!match) return null;
    const [, left, right] = match;
    const view = ['models', 'classes'].find((name) => data[name].includes(right));
    return view && data.models.includes(left) ? { view, left, right } : null;
  }

  function go({ left, right }) {
    location.hash = `${left}/${right}`;
  }

  function show(pair) {
    if (current?.view !== pair.view) buildTable(pair.view);
    current = pair;
    last[pair.view] = pair;
    for (const button of viewButtons) button.setAttribute('aria-pressed', button.dataset.view === pair.view);
    highlight(pair);
    inspect(pair);
    // Keep a deep-linked cell visible inside the horizontal scroll area.
    const wrap = table.parentElement;
    const rect = table.querySelector('[aria-pressed="true"]').getBoundingClientRect();
    const start = table.rows[0].cells[0].getBoundingClientRect().right;
    const end = wrap.getBoundingClientRect().right;
    if (rect.left < start) wrap.scrollLeft -= start - rect.left;
    if (rect.right > end) wrap.scrollLeft += rect.right - end;
  }

  function sync() {
    const pair = pairFromHash();
    const invalid = !pair && /\/|%2f/i.test(location.hash);
    byId('lf-notice').textContent = invalid ? 'The link names an unknown pair, so another pair is shown.' : '';
    if (pair) show(pair);
    // Other fragments, such as the skip link, keep the current selection.
    else if (!current || !location.hash) show(initialPair('models', 'mamba-bit', 'gated-rounded'));
  }

  table.addEventListener('click', (event) => {
    const cell = event.target.closest('td');
    if (cell) go({ left: cell.dataset.row, right: cell.dataset.col });
  });

  table.addEventListener('keydown', (event) => {
    const cell = event.target.closest('td');
    if (!cell || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
    const row = cell.parentElement;
    const at = (dy, dx) => table.tBodies[0].rows[row.sectionRowIndex + dy]?.cells[cell.cellIndex + dx];
    const targets = {
      ArrowLeft: () => at(0, -1),
      ArrowRight: () => at(0, 1),
      ArrowUp: () => at(-1, 0),
      ArrowDown: () => at(1, 0),
      Home: () => row.cells[1],
      End: () => row.cells[row.cells.length - 1],
    };
    if (!Object.hasOwn(targets, event.key)) return;
    event.preventDefault();
    const button = targets[event.key]()?.querySelector('button');
    if (!button) return;
    setTabStop(button);
    button.focus();
  });

  for (const button of viewButtons) {
    button.addEventListener('click', () => {
      if (button.dataset.view !== current.view) go(last[button.dataset.view]);
    });
  }
  byId('lf-swap').addEventListener('click', () => go({ left: current.right, right: current.left }));
  window.addEventListener('hashchange', sync);

  byId('lf-legend').append(...Object.entries(MEANING).map(([mark, meaning]) =>
    el('li', {}, el('b', { 'data-mark': mark }, mark), meaning)));
  sync();
})();
