/* ================================================================
   Order × Operations — game logic
   - generates random arithmetic expressions (6-10 ops)
   - tracks order: parentheses > powers > × ÷ > + -
   - persists progress in a cookie (oop_state)
   ================================================================ */

'use strict';

// ---------- Levels ----------
const LEVELS = [
  {
    id: 1, name: 'Warm-up',  roman: 'I',
    desc: 'no powers · light brackets',
    minOps: 5, maxOps: 6,
    allowPow: false, allowCube: false,
  },
  {
    id: 2, name: 'Standard', roman: 'II',
    desc: 'squares · regular brackets',
    minOps: 6, maxOps: 8,
    allowPow: true, allowCube: false,
  },
  {
    id: 3, name: 'Advanced', roman: 'III',
    desc: 'cubes · nested brackets',
    minOps: 7, maxOps: 9,
    allowPow: true, allowCube: true,
  },
  {
    id: 4, name: 'Master',   roman: 'IV',
    desc: 'everything · full chaos',
    minOps: 8, maxOps: 10,
    allowPow: true, allowCube: true,
  },
];

// ---------- State ----------
const state = {
  level: 2,
  streak: 0,
  best: 0,
  correct: 0,       // problems solved with no mistakes
  wrong: 0,         // problems with at least one wrong tap / hint / skip
  wrongTaps: 0,     // total wrong taps across all problems
  problemNo: 1,
  problemMistakes: 0,
  problemHintUsed: false,
  strict: true,     // brackets-first PEMDAS vs. leftmost-at-precedence
};

let currentTree = null;

// ---------- Persistence (cookies, with localStorage as a quiet fallback) ----------
const COOKIE_NAME = 'oop_state';

function setCookie(name, value, days = 365) {
  try {
    const expires = new Date(Date.now() + days * 86400000).toUTCString();
    document.cookie = `${name}=${encodeURIComponent(value)};expires=${expires};path=/;SameSite=Lax`;
  } catch (e) {}
}

function getCookie(name) {
  const m = document.cookie.match(new RegExp('(?:^|;\\s*)' + name + '=([^;]*)'));
  return m ? decodeURIComponent(m[1]) : null;
}

function deleteCookie(name) {
  try {
    document.cookie = `${name}=;expires=Thu, 01 Jan 1970 00:00:00 GMT;path=/`;
  } catch (e) {}
}

function lsSet(name, value) { try { localStorage.setItem(name, value); } catch (e) {} }
function lsGet(name)        { try { return localStorage.getItem(name); } catch (e) { return null; } }
function lsRemove(name)     { try { localStorage.removeItem(name); } catch (e) {} }

function saveState() {
  const data = JSON.stringify({
    level: state.level,
    streak: state.streak,
    best: state.best,
    correct: state.correct,
    wrong: state.wrong,
    wrongTaps: state.wrongTaps,
    problemNo: state.problemNo,
    strict: state.strict,
  });
  setCookie(COOKIE_NAME, data);
  lsSet(COOKIE_NAME, data);          // mirror to localStorage so file:// still works
}

function loadState() {
  const raw = getCookie(COOKIE_NAME) || lsGet(COOKIE_NAME);
  if (!raw) return;
  try {
    const data = JSON.parse(raw);
    if (typeof data === 'object' && data) Object.assign(state, data);
  } catch (e) {}
}

function clearStored() {
  deleteCookie(COOKIE_NAME);
  lsRemove(COOKIE_NAME);
}

// ---------- Tree primitives ----------
let nodeIdCounter = 0;
const nodeId = () => 'n' + (++nodeIdCounter);

const numLeaf = v => ({ type: 'num', value: v, id: nodeId() });
const binop   = (op, l, r) => ({ type: 'binop', op, left: l, right: r, id: nodeId() });
const powNode = (base, exp) => ({ type: 'pow', base, exp, id: nodeId() });

const rand = (a, b) => Math.floor(Math.random() * (b - a + 1)) + a;
const pick = arr => arr[Math.floor(Math.random() * arr.length)];

function collectLeaves(node, out = []) {
  if (node.type === 'num') out.push(node);
  else if (node.type === 'pow') collectLeaves(node.base, out);
  else { collectLeaves(node.left, out); collectLeaves(node.right, out); }
  return out;
}

function replaceNode(root, targetId, newNode) {
  if (root.id === targetId) return newNode;
  if (root.type === 'pow') {
    const nb = replaceNode(root.base, targetId, newNode);
    return nb === root.base ? root : { ...root, base: nb };
  }
  if (root.type === 'binop') {
    const nl = replaceNode(root.left,  targetId, newNode);
    const nr = replaceNode(root.right, targetId, newNode);
    return (nl === root.left && nr === root.right) ? root : { ...root, left: nl, right: nr };
  }
  return root;
}

function findNode(root, id) {
  if (root.id === id) return root;
  if (root.type === 'pow') return findNode(root.base, id);
  if (root.type === 'binop') return findNode(root.left, id) || findNode(root.right, id);
  return null;
}

function depth(node) {
  if (node.type === 'num') return 0;
  if (node.type === 'pow') return 1 + depth(node.base);
  return 1 + Math.max(depth(node.left), depth(node.right));
}

function countOps(node) {
  if (node.type === 'num') return 0;
  if (node.type === 'pow') return 1 + countOps(node.base);
  return 1 + countOps(node.left) + countOps(node.right);
}

function countDistinctOpKinds(node, kinds = new Set()) {
  if (node.type === 'num') return kinds;
  if (node.type === 'pow') { kinds.add('^'); return countDistinctOpKinds(node.base, kinds); }
  kinds.add(node.op);
  countDistinctOpKinds(node.left, kinds);
  countDistinctOpKinds(node.right, kinds);
  return kinds;
}

// ---------- Evaluation ----------
function precedence(op) {
  if (op === '+' || op === '-') return 1;
  if (op === '*' || op === '/') return 2;
  return 0;
}

function evalDirect(node) {
  if (node.type === 'num') return node.value;
  if (node.type === 'pow') return Math.pow(evalDirect(node.base), node.exp);
  const l = evalDirect(node.left);
  const r = evalDirect(node.right);
  switch (node.op) {
    case '+': return l + r;
    case '-': return l - r;
    case '*': return l * r;
    case '/': return l / r;
  }
}

/* Step-by-step validation: every intermediate value must be a
   non-negative integer in a sane range. Rejects expressions that
   produce fractions, negatives, or oversized numbers. */
function evalSafe(node) {
  if (node.type === 'num') return { ok: true, value: node.value };

  if (node.type === 'pow') {
    const b = evalSafe(node.base);
    if (!b.ok) return { ok: false };
    const v = Math.pow(b.value, node.exp);
    if (!Number.isInteger(v) || v < 0 || v > 400) return { ok: false };
    return { ok: true, value: v };
  }

  const l = evalSafe(node.left);
  if (!l.ok) return { ok: false };
  const r = evalSafe(node.right);
  if (!r.ok) return { ok: false };

  let v;
  switch (node.op) {
    case '+': v = l.value + r.value; break;
    case '-':
      v = l.value - r.value;
      if (v < 0) return { ok: false };
      break;
    case '*': v = l.value * r.value; break;
    case '/':
      if (r.value === 0) return { ok: false };
      v = l.value / r.value;
      if (!Number.isInteger(v)) return { ok: false };
      break;
  }
  if (v < 0 || v > 999) return { ok: false };
  return { ok: true, value: v };
}

// ---------- Generation ----------
function makeBinopPair(targetLeaf, op) {
  /* Pick the other operand and decide which side it goes on,
     biased so the immediate operation gives a clean integer. */
  const v = targetLeaf.value;

  if (op === '+') {
    const other = numLeaf(rand(1, 9));
    return Math.random() < 0.5 ? [targetLeaf, other] : [other, targetLeaf];
  }
  if (op === '-') {
    if (v >= 2 && Math.random() < 0.5) {
      return [targetLeaf, numLeaf(rand(1, Math.min(v, 9)))];
    }
    const other = numLeaf(rand(v + 1, Math.min(v + 8, 14)));
    return [other, targetLeaf];
  }
  if (op === '*') {
    const other = numLeaf(rand(2, 9));
    return Math.random() < 0.5 ? [targetLeaf, other] : [other, targetLeaf];
  }
  if (op === '/') {
    if (Math.random() < 0.5 && v >= 2) {
      const divisors = [];
      for (let d = 2; d <= 9; d++) if (v % d === 0) divisors.push(d);
      if (divisors.length) return [targetLeaf, numLeaf(pick(divisors))];
    }
    const k = rand(2, 6);
    return v >= 1 ? [numLeaf(v * k), targetLeaf] : [targetLeaf, numLeaf(rand(2, 9))];
  }
  return [targetLeaf, numLeaf(rand(2, 9))];
}

function generateExpression(levelId) {
  const L = LEVELS.find(l => l.id === levelId);
  const targetOps = rand(L.minOps, L.maxOps);

  for (let attempt = 0; attempt < 800; attempt++) {
    nodeIdCounter = 0;
    let root = numLeaf(rand(2, 9));
    let added = 0;
    let guard = 0;

    while (added < targetOps && guard < 80) {
      guard++;
      const leaves = collectLeaves(root);
      const target = pick(leaves);
      const curDepth = depth(root);
      const wantPow = L.allowPow && Math.random() < 0.16 && curDepth < 5;

      let newNode;
      if (wantPow) {
        const useCube = L.allowCube && Math.random() < 0.30;
        const exp = useCube ? 3 : 2;
        const baseMax = useCube ? 5 : 9;
        const base = numLeaf(rand(2, baseMax));
        newNode = powNode(base, exp);
      } else {
        const op = pick(['+', '-', '*', '/']);
        const [l, r] = makeBinopPair(target, op);
        newNode = binop(op, l, r);
      }
      root = replaceNode(root, target.id, newNode);
      added++;
    }

    if (countOps(root) < L.minOps) continue;

    const check = evalSafe(root);
    if (!check.ok) continue;
    /* prefer variety: at least three distinct operation kinds */
    if (countDistinctOpKinds(root).size < Math.min(3, targetOps)) continue;

    return root;
  }

  return fallbackExpression(levelId);
}

function fallbackExpression(levelId) {
  nodeIdCounter = 0;
  if (levelId >= 3) {
    return binop('+',
      binop('*', numLeaf(2), powNode(numLeaf(3), 2)),
      binop('-',
        binop('*', binop('+', numLeaf(4), numLeaf(2)), numLeaf(3)),
        numLeaf(7)
      )
    );
  }
  if (levelId === 2) {
    return binop('+',
      numLeaf(3),
      binop('/',
        binop('*', numLeaf(4), powNode(binop('-', numLeaf(5), numLeaf(2)), 2)),
        numLeaf(6)
      )
    );
  }
  return binop('+',
    binop('*', numLeaf(3), numLeaf(4)),
    binop('-',
      binop('+', numLeaf(10), numLeaf(5)),
      numLeaf(6)
    )
  );
}

// ---------- Next-op detection ----------
/* An operation is "ready" when all its operands are numbers.
   Walk in-order so list index matches left-to-right reading order. */
function collectReadyOps(node, out = []) {
  if (node.type === 'num') return out;

  if (node.type === 'pow') {
    if (node.base.type === 'num') {
      out.push({ id: node.id, prec: 3, node });
    } else {
      collectReadyOps(node.base, out);
    }
    return out;
  }

  collectReadyOps(node.left, out);
  if (node.left.type === 'num' && node.right.type === 'num') {
    out.push({ id: node.id, prec: precedence(node.op), node });
  }
  collectReadyOps(node.right, out);
  return out;
}

/* Returns the candidate ready ops by priority:
   - strict mode: deepest bracket > highest precedence > leftmost
   - lenient   : highest precedence > leftmost (brackets only matter via tree) */
function candidates(tree) {
  annotateBracketDepth(tree, null, null, 0);
  const ready = collectReadyOps(tree);
  if (!ready.length) return [];

  let pool = ready;
  if (state.strict) {
    const maxDepth = Math.max(...pool.map(o => o.node._bd));
    pool = pool.filter(o => o.node._bd === maxDepth);
  }
  const topPrec = Math.max(...pool.map(o => o.prec));
  return pool.filter(o => o.prec === topPrec);
}

function findNextOp(tree) {
  const c = candidates(tree);
  return c.length ? c[0] : null;          // leftmost (collectReadyOps walks in-order)
}

function isCorrectChoice(tree, opId) {
  return candidates(tree).some(o => o.id === opId);
}

// ---------- Rendering ----------
function needsParens(child, parent, side) {
  if (child.type === 'num') return false;
  if (parent.type === 'pow') return true;             // pow's non-num base always gets brackets
  if (child.type === 'pow') return false;             // power binds tightest
  if (child.type === 'binop' && parent.type === 'binop') {
    const cp = precedence(child.op);
    const pp = precedence(parent.op);
    if (cp < pp) return true;                          // lower prec child needs parens
    if (cp === pp && side === 'right') return true;    // right-side equal-prec keeps eval order explicit
    return false;
  }
  return false;
}

/* Mark each node with how deep in brackets it ends up *as rendered*.
   Strict PEMDAS treats brackets as priority: a ready op deeper inside
   brackets must run before any ready op at a shallower depth, even at
   the same precedence. */
function annotateBracketDepth(node, parent, side, depth) {
  const d = parent && needsParens(node, parent, side) ? depth + 1 : depth;
  node._bd = d;
  if (node.type === 'pow') annotateBracketDepth(node.base, node, 'base', d);
  else if (node.type === 'binop') {
    annotateBracketDepth(node.left,  node, 'left',  d);
    annotateBracketDepth(node.right, node, 'right', d);
  }
}

function opSymbol(op) {
  return { '+': '+', '-': '−', '*': '×', '/': '÷' }[op];
}
function opName(op) {
  return { '+': 'plus', '-': 'minus', '*': 'times', '/': 'divided by' }[op];
}

function renderExpression(tree, freshId = null) {
  const el = document.getElementById('expression');
  el.innerHTML = '';
  el.classList.remove('entering');
  void el.offsetWidth;
  el.classList.add('entering');

  const frag = document.createDocumentFragment();
  renderNode(tree, frag, freshId);
  el.appendChild(frag);
}

function renderNode(node, container, freshId) {
  if (node.type === 'num') {
    const span = document.createElement('span');
    span.className = 'num';
    if (node.id === freshId) span.classList.add('fresh');
    span.dataset.nodeId = node.id;
    span.textContent = String(node.value);
    container.appendChild(span);
    return;
  }

  if (node.type === 'pow') {
    const baseNeedsParens = node.base.type !== 'num';
    if (baseNeedsParens) appendParen(container, '(');
    renderNode(node.base, container, freshId);
    if (baseNeedsParens) appendParen(container, ')');

    const btn = document.createElement('button');
    btn.className = 'op-btn pow-btn';
    btn.dataset.nodeId = node.id;
    btn.setAttribute('aria-label', node.exp === 2 ? 'squared' : 'cubed');
    btn.innerHTML = `<span class="sup">${node.exp === 2 ? '²' : '³'}</span>`;
    container.appendChild(btn);
    return;
  }

  if (node.type === 'binop') {
    const lp = needsParens(node.left, node, 'left');
    if (lp) appendParen(container, '(');
    renderNode(node.left, container, freshId);
    if (lp) appendParen(container, ')');

    const btn = document.createElement('button');
    btn.className = 'op-btn';
    btn.dataset.nodeId = node.id;
    btn.setAttribute('aria-label', opName(node.op));
    btn.textContent = opSymbol(node.op);
    container.appendChild(btn);

    const rp = needsParens(node.right, node, 'right');
    if (rp) appendParen(container, '(');
    renderNode(node.right, container, freshId);
    if (rp) appendParen(container, ')');
  }
}

function appendParen(container, ch) {
  const s = document.createElement('span');
  s.className = 'paren';
  s.textContent = ch;
  container.appendChild(s);
}

function subExprString(node) {
  if (node.type === 'num') return String(node.value);
  if (node.type === 'pow') {
    const baseStr = node.base.type === 'num'
      ? String(node.base.value)
      : `(${subExprString(node.base)})`;
    return `${baseStr}${node.exp === 2 ? '²' : '³'}`;
  }
  return `${subExprString(node.left)} ${opSymbol(node.op)} ${subExprString(node.right)}`;
}

// ---------- Game flow ----------
function newProblem() {
  nodeIdCounter = 0;
  currentTree = generateExpression(state.level);
  state.problemMistakes = 0;
  state.problemHintUsed = false;

  document.getElementById('scratchSteps').innerHTML = '';
  document.getElementById('celebrate').hidden = true;
  document.getElementById('expressionStage').style.opacity = '1';
  document.getElementById('hintLine').style.opacity = '';
  document.getElementById('question').textContent = pick([
    'Which step runs first?',
    'What comes next?',
    'Pick the next operation.',
    'Order matters — what now?',
  ]);
  renderExpression(currentTree);
  updateStats();
}

function onOpClick(e) {
  const btn = e.target.closest('.op-btn');
  if (!btn) return;
  if (!document.getElementById('celebrate').hidden) return;

  const id = btn.dataset.nodeId;
  const node = findNode(currentTree, id);
  if (!node) return;

  if (isCorrectChoice(currentTree, id)) {
    btn.classList.add('correct');
    setTimeout(() => applyMove(node), 280);
  } else {
    btn.classList.remove('wrong');
    void btn.offsetWidth;
    btn.classList.add('wrong');
    state.problemMistakes++;
    state.wrongTaps++;
    saveState();
    setTimeout(() => btn.classList.remove('wrong'), 700);
  }
}

function applyMove(node) {
  const value = evalDirect(node);
  const stepStr = subExprString(node);
  addScratchStep(stepStr, value);

  const replacement = numLeaf(value);
  currentTree = replaceNode(currentTree, node.id, replacement);
  renderExpression(currentTree, replacement.id);

  if (currentTree.type === 'num') {
    setTimeout(() => onProblemSolved(currentTree.value), 480);
  }
}

function addScratchStep(expr, result) {
  const list = document.getElementById('scratchSteps');
  const li = document.createElement('li');
  const stepNum = String(list.children.length + 1).padStart(2, '0');
  li.innerHTML =
    `<span class="step-num">${stepNum}</span>` +
    `<span class="step-body">${escapeHtml(expr)} <span class="step-eq">=</span> <strong>${result}</strong></span>`;
  list.appendChild(li);
}

function escapeHtml(s) {
  return s.replace(/[&<>"']/g, c => ({
    '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'
  }[c]));
}

function onProblemSolved(result) {
  const clean = state.problemMistakes === 0 && !state.problemHintUsed;
  if (clean) {
    state.correct++;
    state.streak++;
    if (state.streak > state.best) state.best = state.streak;
  } else {
    state.wrong++;
    state.streak = 0;
  }
  state.problemNo++;
  saveState();
  updateStats(/* bump */ clean);

  const stamp = document.getElementById('stamp');
  if (clean) {
    stamp.textContent = 'SOLVED';
    stamp.classList.remove('with-mistakes');
  } else {
    stamp.textContent = 'DONE';
    stamp.classList.add('with-mistakes');
  }

  document.getElementById('finalResult').textContent = result;
  document.getElementById('celebrate').hidden = false;
  document.getElementById('expressionStage').style.opacity = '0.35';
  document.getElementById('hintLine').style.opacity = '0';
  setTimeout(() => {
    const next = document.getElementById('nextBtn');
    if (next) next.focus({ preventScroll: true });
  }, 500);
}

function showHint() {
  if (!document.getElementById('celebrate').hidden) return;
  const next = findNextOp(currentTree);
  if (!next) return;
  const btn = document.querySelector(`.op-btn[data-node-id="${next.id}"]`);
  if (!btn) return;
  btn.classList.remove('hinted');
  void btn.offsetWidth;
  btn.classList.add('hinted');
  setTimeout(() => btn.classList.remove('hinted'), 2200);

  if (!state.problemHintUsed) {
    state.problemHintUsed = true;
  }
}

function skipProblem() {
  if (!document.getElementById('celebrate').hidden) {
    newProblem();
    return;
  }
  state.wrong++;
  state.streak = 0;
  state.problemNo++;
  saveState();
  newProblem();
}

// ---------- UI updates ----------
function updateStats(bumpStreak = false) {
  const L = LEVELS.find(l => l.id === state.level) || LEVELS[0];
  setText('levelDisplay',    L.roman);
  setText('streakDisplay',   state.streak);
  setText('bestDisplay',     state.best);
  setText('correctCount',    state.correct);
  setText('wrongCount',      state.wrong);
  setText('problemNo',       state.problemNo);

  if (bumpStreak) {
    const el = document.getElementById('streakDisplay');
    el.classList.remove('bump');
    void el.offsetWidth;
    el.classList.add('bump');
  }
}

function setText(id, val) {
  const el = document.getElementById(id);
  if (el) el.textContent = val;
}

// ---------- Modal ----------
function buildLevelOptions() {
  const container = document.getElementById('levelOptions');
  container.innerHTML = '';
  LEVELS.forEach(L => {
    const btn = document.createElement('button');
    btn.className = 'level-option' + (L.id === state.level ? ' active' : '');
    btn.innerHTML = `
      <div>
        <div class="name">${L.name}</div>
        <div class="desc">${L.desc}</div>
      </div>
      <div class="roman">${L.roman}</div>
    `;
    btn.addEventListener('click', () => {
      if (state.level !== L.id) {
        state.level = L.id;
        state.streak = 0;
        saveState();
        newProblem();
      }
      closeModal();
    });
    container.appendChild(btn);
  });
}

function updateModalStats() {
  const total = state.correct + state.wrong;
  setText('modalCorrect',   state.correct);
  setText('modalWrong',     state.wrong);
  setText('modalTotal',     total);
  setText('modalBest',      state.best);
  setText('modalWrongTaps', state.wrongTaps);
  setText('modalAccuracy',  total > 0 ? Math.round(100 * state.correct / total) + '%' : '—');
}

function openModal() {
  buildLevelOptions();
  updateModalStats();
  document.getElementById('strictToggle').checked = !!state.strict;
  document.getElementById('levelModal').hidden = false;
}
function closeModal() {
  document.getElementById('levelModal').hidden = true;
}

function resetAll() {
  if (!confirm('Clear all saved progress? Your level, streak, score, and history will be erased.')) return;
  clearStored();
  state.level = 1;
  state.streak = 0;
  state.best = 0;
  state.correct = 0;
  state.wrong = 0;
  state.wrongTaps = 0;
  state.problemNo = 1;
  state.problemMistakes = 0;
  state.problemHintUsed = false;
  state.strict = true;
  saveState();
  closeModal();
  newProblem();
}

// ---------- Init ----------
function init() {
  loadState();

  document.getElementById('expression').addEventListener('click',   onOpClick);
  document.getElementById('hintBtn').addEventListener('click',      showHint);
  document.getElementById('skipBtn').addEventListener('click',      skipProblem);
  document.getElementById('nextBtn').addEventListener('click',      newProblem);
  document.getElementById('levelBtn').addEventListener('click',     openModal);
  document.getElementById('settingsBtn').addEventListener('click',  openModal);
  document.getElementById('closeModal').addEventListener('click',   closeModal);
  document.getElementById('modalBackdrop').addEventListener('click', closeModal);
  document.getElementById('resetBtn').addEventListener('click',     resetAll);
  document.getElementById('strictToggle').addEventListener('change', e => {
    state.strict = e.target.checked;
    saveState();
  });

  document.addEventListener('keydown', e => {
    const modalOpen = !document.getElementById('levelModal').hidden;
    if (e.key === 'Escape' && modalOpen) closeModal();
    else if (e.key === 'h' && !modalOpen) showHint();
    else if (e.key === 's' && !modalOpen) skipProblem();
  });

  newProblem();
}

if (document.readyState === 'loading') {
  document.addEventListener('DOMContentLoaded', init);
} else {
  init();
}
