// Backgammon — PewPlay
// Full rules: the bar, hits, bearing off, doubles played four times, the obligation to use as much
// of the dice as possible, gammon and backgammon. Against the computer, two players on one device
// or online with the PewPlay module (the host is the referee: it rolls the dice and checks moves).
// board[1..24]: >0 white checkers (player 1, moves 24 → 1), <0 black checkers (player 2, 1 → 24).
// Plain script (no modules): works by opening index.html directly.
(function () {
  'use strict';

  const GAME_ID = 'backgammon';
  const LEVELS = ['Easy', 'Normal', 'Hard'];
  const BW = 1000, BH = 760;          // board in local units
  const M = 20, TRAY = 80, BAR = 60;
  const PW = (BW - 2 * M - TRAY - BAR) / 12, PH = 300, CR = Math.min(PW / 2 - 2, 30);
  const WAIT_AFTER = 9000, GIVE_UP_AFTER = 30000, AWAY_LIMIT = 15000;

  // ── colours (light / dark, like the site) ─────────
  const COL = {};
  const THEMES = {
    light: {
      bg: '#e9dcc0', bg2: '#d9c096', frame: '#8a6544', frameEdge: '#6d4c2f', felt: '#f6f0e4', bar: '#a97e57', tray: '#ece2cf', trayLine: '#cdbd9f',
      ptA: '#c4603f', ptB: '#4f7d99', white: '#ffffff', whiteRing: '#9c9486', black: '#2a2a33', blackRing: '#6b6b7d',
      die: '#ffffff', dieRing: '#b9b0a0', pip: '#161622', sel: '#d97706', hint: 'rgba(217,119,6,.6)', target: 'rgba(217,119,6,.65)', zone: 'rgba(217,119,6,.18)',
    },
    dark: {
      bg: '#241a12', bg2: '#170f09', frame: '#4a3421', frameEdge: '#332315', felt: '#3d2f21', bar: '#4a3421', tray: '#2e2118', trayLine: '#5a4630',
      ptA: '#b4573a', ptB: '#3f7396', white: '#f4f0e6', whiteRing: '#9c9486', black: '#14100c', blackRing: '#a08b6d',
      die: '#f4f0e6', dieRing: '#6b6b7d', pip: '#161622', sel: '#f0a832', hint: 'rgba(240,168,50,.65)', target: 'rgba(240,168,50,.7)', zone: 'rgba(240,168,50,.2)',
    },
  };
  function applyTheme() {
    const t = (window.PewPlayTheme && window.PewPlayTheme.get()) || 'dark';
    Object.assign(COL, THEMES[t] || THEMES.dark);
  }
  applyTheme();
  window.addEventListener('pewplay-theme', applyTheme);

  const store = {
    get(k, d) { try { const v = localStorage.getItem(GAME_ID + ':' + k); return v === null ? d : JSON.parse(v); } catch (e) { return d; } },
    set(k, v) { try { localStorage.setItem(GAME_ID + ':' + k, JSON.stringify(v)); } catch (e) { /* blocked */ } },
  };
  const randInt = (a, b) => a + Math.floor(Math.random() * (b - a + 1));
  const lerp = (a, b, t) => a + (b - a) * t;
  const ease = t => (t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2);

  // ── DOM ───────────────────────────────────────────
  const $ = id => document.getElementById(id);
  const canvas = $('game');
  const ctx = canvas.getContext('2d');
  const overlay = $('overlay'), ovTitle = $('ov-title'), ovText = $('ov-text');
  const startEl = $('start'), recordEl = $('record');
  const ovPrimary = $('ov-primary'), ovSecondary = $('ov-secondary');
  const btnPause = $('btn-pause'), btnSound = $('btn-sound'), btnFs = $('btn-fullscreen');
  const hudMode = $('hud-mode'), hudModeName = $('hud-mode-name'), hudModeSub = $('hud-mode-sub');
  const scoreEl = $('scoreboard'), sbStatus = $('sb-status'), pingEl = $('ping'), pingMs = $('ping-ms');
  const sbSide = [$('sb-side-l'), $('sb-side-r')], sbName = [$('sb-name-l'), $('sb-name-r')];
  const sbPips = [$('sb-pips-l'), $('sb-pips-r')], sbOff = [$('sb-off-l'), $('sb-off-r')];
  const actionsBar = $('turn-actions'), btnUndo = $('btn-undo'), btnDone = $('btn-done');
  const segBtns = Array.from(document.querySelectorAll('.seg-btn'));

  // ── state ─────────────────────────────────────────
  let W = 0, H = 0, dpr = 1;
  let view = { s: 1, x: 0, y: 0, rot: false };
  let mode = 'cpu';                 // cpu | duo | online
  let level = store.get('level', 1);
  let soundOn = store.get('sound', true);
  let state = 'menu';               // menu | playing | paused | over
  let st, turn = 1, dice = [], diceUsed = [], turnStart, phase = 'move', selected = null;
  let aiTimer = 0, aiQueue = [], winner = 0, winKind = 1, rollAnim = 0, noMoveT = 0, anims = [];
  let legalCache = null, moveCount = 0, lastMove = null, ver = 0;
  let cursor = 0, kbd = false;
  let ovActions = {};
  let room = null, net = null;

  // ── sound ─────────────────────────────────────────
  let actx = null;
  function audio() {
    if (!soundOn) return null;
    if (!actx) {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (!AC) return null;
      try { actx = new AC(); } catch (e) { return null; }
    }
    if (actx.state === 'suspended') actx.resume();
    return actx;
  }
  function tone(f, dur, type, vol, delay) {
    const a = audio(); if (!a) return;
    const t = a.currentTime + (delay || 0);
    const o = a.createOscillator(), g = a.createGain();
    o.type = type || 'sine'; o.frequency.setValueAtTime(f, t);
    g.gain.setValueAtTime(0.0001, t);
    g.gain.exponentialRampToValueAtTime(vol || 0.1, t + 0.008);
    g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    o.connect(g).connect(a.destination); o.start(t); o.stop(t + dur + 0.02);
  }
  function rattle() { for (let i = 0; i < 5; i++) tone(900 + Math.random() * 900, 0.03, 'square', 0.025, i * 0.045); }
  const sfx = {
    roll: rattle,
    move() { tone(520, 0.06, 'triangle', 0.11); },
    hit() { tone(240, 0.12, 'triangle', 0.14); tone(160, 0.1, 'sine', 0.08, 0.04); },
    off() { tone(700, 0.08, 'triangle', 0.1); },
    undo() { tone(420, 0.08, 'sine', 0.08); },
    no() { tone(170, 0.08, 'square', 0.04); },
    click() { tone(660, 0.04, 'sine', 0.05); },
    win() { [523, 659, 784, 1046].forEach((f, i) => tone(f, 0.25, 'triangle', 0.12, i * 0.1)); },
    lose() { [392, 330, 262].forEach((f, i) => tone(f, 0.3, 'sine', 0.1, i * 0.13)); },
  };

  // ── rules ─────────────────────────────────────────
  const sign = p => (p === 1 ? 1 : -1);
  function fresh() {
    const b = Array(25).fill(0);
    b[24] = 2; b[13] = 5; b[8] = 3; b[6] = 5;
    b[1] = -2; b[12] = -5; b[17] = -3; b[19] = -5;
    return { b, bar: [0, 0, 0], off: [0, 0, 0] };
  }
  const clone = s => ({ b: s.b.slice(), bar: s.bar.slice(), off: s.off.slice() });
  function allHome(s, p) {
    if (s.bar[p]) return false;
    for (let i = 1; i <= 24; i++) { const v = s.b[i]; if (p === 1 && v > 0 && i > 6) return false; if (p === 2 && v < 0 && i < 19) return false; }
    return true;
  }
  // single moves with one die: { from, to, die } — from 0 = bar, to 0/25 = borne off
  function singleMoves(s, p, die) {
    const out = [], sg = sign(p);
    const open = to => sg * s.b[to] >= -1;
    if (s.bar[p]) {
      const to = p === 1 ? 25 - die : die;
      if (open(to)) out.push({ from: 0, to, die });
      return out;
    }
    const home = allHome(s, p);
    for (let i = 1; i <= 24; i++) {
      if (sg * s.b[i] <= 0) continue;
      const to = p === 1 ? i - die : i + die;
      if (to >= 1 && to <= 24) { if (open(to)) out.push({ from: i, to, die }); }
      else if (home) {
        const dist = p === 1 ? i : 25 - i;
        if (dist === die) out.push({ from: i, to: p === 1 ? 0 : 25, die });
        else if (dist < die) {
          // a higher die bears off only the farthest checker
          let farther = false;
          for (let j = 1; j <= 24; j++) { const d = p === 1 ? j : 25 - j; if (sg * s.b[j] > 0 && d > dist && d <= 6) farther = true; }
          if (!farther) out.push({ from: i, to: p === 1 ? 0 : 25, die });
        }
      }
    }
    return out;
  }
  function applyMove(s, p, m) {
    const sg = sign(p);
    if (m.from === 0) s.bar[p]--; else s.b[m.from] -= sg;
    let hit = false;
    if (m.to === 0 || m.to === 25) s.off[p]++;
    else {
      if (s.b[m.to] === -sg) { s.b[m.to] = 0; s.bar[3 - p]++; hit = true; }
      s.b[m.to] += sg;
    }
    return hit;
  }
  // every legal sequence (using as much of the dice as possible; the higher die if only one fits)
  function sequences(s, p, ds) {
    const results = [], seen = new Set();
    function rec(cur, remaining, path) {
      let any = false;
      const tried = new Set();
      for (let k = 0; k < remaining.length; k++) {
        const die = remaining[k];
        if (tried.has(die)) continue;
        tried.add(die);
        for (const m of singleMoves(cur, p, die)) {
          any = true;
          const n = clone(cur); applyMove(n, p, m);
          rec(n, remaining.slice(0, k).concat(remaining.slice(k + 1)), path.concat([m]));
        }
      }
      if (!any) {
        const key = cur.b.join() + '|' + cur.bar.join() + '|' + cur.off.join() + '|' + path.length;
        if (!seen.has(key)) { seen.add(key); results.push({ path, s: cur }); }
      }
    }
    rec(s, ds, []);
    const max = Math.max(0, ...results.map(r => r.path.length));
    let best = results.filter(r => r.path.length === max);
    if (max === 1 && ds.length === 2 && ds[0] !== ds[1]) {
      const hi = Math.max(...ds);
      if (best.some(r => r.path[0].die === hi)) best = best.filter(r => r.path[0].die === hi);
    }
    return best;
  }
  const remaining = () => { const r = dice.slice(); for (const u of diceUsed) { const i = r.indexOf(u); if (i >= 0) r.splice(i, 1); } return r; };
  // single moves allowed now (each one is the start of a longest legal sequence)
  function legalNow() {
    if (legalCache) return legalCache;
    const seqs = sequences(st, turn, remaining());
    const out = [], k = new Set();
    for (const q of seqs) if (q.path.length) { const m = q.path[0]; const key = m.from + '-' + m.to + '-' + m.die; if (!k.has(key)) { k.add(key); out.push(m); } }
    legalCache = out;
    return out;
  }
  function pips(s, p) {
    let n = s.bar[p] * 25;
    for (let i = 1; i <= 24; i++) { const v = s.b[i] * sign(p); if (v > 0) n += v * (p === 1 ? i : 25 - i); }
    return n;
  }

  // ── computer ──────────────────────────────────────
  function raceOnly(s) {
    if (s.bar[1] || s.bar[2]) return false;
    let lastW = 0, firstB = 25;
    for (let i = 1; i <= 24; i++) { if (s.b[i] > 0) lastW = Math.max(lastW, i); if (s.b[i] < 0) firstB = Math.min(firstB, i); }
    return lastW < firstB;
  }
  function evalFor(s, p) {
    const o = 3 - p, sg = sign(p);
    let v = pips(s, o) - pips(s, p);
    v += s.off[p] * 12 - s.off[o] * 12;
    v += s.bar[o] * 18 - s.bar[p] * 18;
    const contact = !raceOnly(s);
    for (let i = 1; i <= 24; i++) {
      const c = s.b[i] * sg;
      const d = p === 1 ? i : 25 - i;
      if (c >= 2) v += 5 + (d <= 6 ? 6 : d <= 9 ? 3 : 0);
      if (c === 1 && contact) {
        let threat = 0;
        for (let j = 1; j <= 24; j++) { const oc = s.b[j] * sign(o); if (oc <= 0) continue; const dist = p === 1 ? i - j : j - i; if (dist < 0 && -dist <= 12) threat++; }
        if (s.bar[o]) threat += 2;
        v -= (level === 2 ? 4 : 3) * Math.min(threat, 4) * (d <= 6 ? 1.5 : 1);
      }
    }
    let run = 0, bestRun = 0;
    for (let i = 1; i <= 24; i++) { if (s.b[i] * sg >= 2) { run++; bestRun = Math.max(bestRun, run); } else run = 0; }
    v += bestRun * bestRun * (level === 2 ? 2 : 1);
    return v;
  }
  function aiChoose() {
    const seqs = sequences(st, turn, dice.slice());
    if (!seqs.length || !seqs[0].path.length) return [];
    if (level === 0) return seqs[Math.floor(Math.random() * seqs.length)].path;
    let best = seqs[0], bv = -Infinity;
    for (const q of seqs) { const v = evalFor(q.s, turn) + Math.random() * (level === 1 ? 3 : 0.5); if (v > bv) { bv = v; best = q; } }
    return best.path;
  }

  // ── game flow ─────────────────────────────────────
  const isCpuTurn = () => mode === 'cpu' && turn === 2;
  const myTurn = () => mode === 'duo' || (mode === 'cpu' && turn === 1) || (mode === 'online' && net && turn === net.me);
  function newGame() {
    st = fresh(); winner = 0; anims = []; selected = null; moveCount = 0; lastMove = null;
    // opening roll: each side rolls one die, the higher starts with both numbers
    let a, b; do { a = randInt(1, 6); b = randInt(1, 6); } while (a === b);
    turn = a > b ? 1 : 2;
    beginTurn([Math.max(a, b), Math.min(a, b)]);
  }
  function beginTurn(forced) {
    const d = forced || [randInt(1, 6), randInt(1, 6)];
    dice = d[0] === d[1] ? [d[0], d[0], d[0], d[0]] : d;
    diceUsed = []; legalCache = null; selected = null; cursor = 0;
    rollAnim = 0.5;
    turnStart = clone(st);
    sfx.roll();
    ver++;
    phase = 'move';
    if (!legalNow().length) { noMoveT = 1.8; phase = 'nomove'; return; }
    if (isCpuTurn()) { aiQueue = aiChoose(); aiTimer = 0.8; }
  }
  function doMove(m) {
    const before = clone(st);
    const hit = applyMove(st, turn, m);
    diceUsed.push(m.die); legalCache = null;
    moveCount++; lastMove = { from: m.from, to: m.to, p: turn };
    anims.push({ from: m.from, to: m.to, p: turn, t: 0, fromState: before });
    if (hit) sfx.hit(); else if (m.to === 0 || m.to === 25) sfx.off(); else sfx.move();
    selected = null; cursor = 0;
    ver++;
    if (st.off[turn] === 15) {
      if (mode === 'online' && net && !net.host) { phase = 'wait'; return; }   // the host announces the end
      return finish(turn);
    }
    // a player confirms with Done (so the moves can still be undone); the computer goes on by itself
    if (!remaining().length || !legalNow().length) { phase = 'done'; aiTimer = isCpuTurn() ? 0.5 : Infinity; }
  }
  function endTurn() { turn = 3 - turn; beginTurn(); }
  function undo() {
    if (!diceUsed.length || isCpuTurn() || winner) return false;
    st = clone(turnStart); diceUsed = []; phase = 'move'; selected = null; legalCache = null; cursor = 0;
    ver++;
    sfx.undo();
    return true;
  }
  function gammonKind(p) {
    const o = 3 - p;
    if (st.off[o] > 0) return 1;
    if (st.bar[o]) return 3;
    for (let i = 1; i <= 24; i++) { const v = st.b[i] * sign(o); if (v > 0 && (p === 1 ? i <= 6 : i >= 19)) return 3; }
    return 2;
  }
  function finish(p) {
    winner = p; winKind = gammonKind(p); phase = 'over'; ver++;
    setTimeout(() => showEnd(), 900);
  }
  function playerName(p) {
    if (mode === 'cpu') return p === 1 ? 'You' : 'Computer';
    if (mode === 'online' && net) return p === net.me ? 'You' : 'Rival';
    return p === 1 ? 'White' : 'Black';
  }
  function showEnd() {
    if (!winner || state === 'menu') return;
    state = 'over';
    keysReset();
    const kind = ['', '', 'A gammon! ', 'A backgammon! '][winKind];
    let title, text = kind + playerName(1) + ' ' + st.off[1] + ' off · ' + playerName(2) + ' ' + st.off[2] + ' off';
    const iWon = mode === 'cpu' ? winner === 1 : mode === 'online' && net ? winner === net.me : true;
    if (mode === 'cpu') {
      const s = store.get('stats-' + level, { w: 0, l: 0 });
      if (winner === 1) s.w++; else s.l++;
      store.set('stats-' + level, s);
      title = winner === 1 ? 'You win!' : 'The computer wins';
      text += '\n' + LEVELS[level] + ': ' + wl(s);
    } else if (mode === 'duo') title = (winner === 1 ? 'White' : 'Black') + ' wins!';
    else title = iWon ? 'You win!' : 'Your rival wins';
    if (iWon) sfx.win(); else sfx.lose();
    if (mode === 'online') showActions(title, text, 'Rematch', askRematch, 'Leave', () => { leaveOnline(); openMenu(); });
    else showActions(title, text, 'Play again', () => startLocal(mode), 'Main menu', openMenu);
  }

  function update(dt) {
    for (const a of anims) a.t += dt * 4;
    anims = anims.filter(a => a.t < 1);
    if (winner) return;
    if (mode === 'online' && (!net || !net.host)) return;   // the guest only shows what the host sends
    if (phase === 'nomove') { noMoveT -= dt; if (noMoveT <= 0) endTurn(); return; }
    if (phase === 'done' && isCpuTurn()) { aiTimer -= dt; if (aiTimer <= 0 && !anims.length) endTurn(); return; }
    if (isCpuTurn() && phase === 'move' && !anims.length) {
      aiTimer -= dt;
      if (aiTimer <= 0 && rollAnim <= 0) {
        const m = aiQueue.shift();
        if (m) { doMove(m); aiTimer = 0.45; } else { phase = 'done'; aiTimer = 0.3; }
      }
    }
  }

  // ── player actions (local or online) ──────────────
  function playMove(m) {
    if (mode === 'online' && net && !net.host) {
      doMove(m);
      sendReq('mv', { from: m.from, to: m.to, die: m.die });
      return;
    }
    doMove(m);
  }
  function playUndo() {
    if (!myTurn() || phase === 'wait' || phase === 'over' || phase === 'nomove') return;
    if (!undo()) return;
    if (mode === 'online' && net && !net.host) sendReq('undo', null);
  }
  function playDone() {
    if (!myTurn() || phase !== 'done') return;
    if (mode === 'online' && net && !net.host) { phase = 'wait'; sendReq('done', null); return; }
    endTurn();
  }

  // ── geometry ──────────────────────────────────────
  const EDGE = 16, CTRL_SIDE = 24, CTRL_BOTTOM = 26, GAP = 14;
  let SAFE = { t: 0, r: 0, b: 0, l: 0 }, safeEl = null;
  function readSafe() {   // zona sicura del telefono (notch, angoli, barra dei gesti)
    if (!safeEl) {
      safeEl = document.createElement('div');
      safeEl.style.cssText = 'position:fixed;left:0;top:0;visibility:hidden;pointer-events:none;padding:env(safe-area-inset-top) env(safe-area-inset-right) env(safe-area-inset-bottom) env(safe-area-inset-left)';
      document.body.appendChild(safeEl);
    }
    const cs = getComputedStyle(safeEl);
    SAFE = { t: parseFloat(cs.paddingTop) || 0, r: parseFloat(cs.paddingRight) || 0, b: parseFloat(cs.paddingBottom) || 0, l: parseFloat(cs.paddingLeft) || 0 };
  }
  function resize() {
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    W = window.innerWidth; H = window.innerHeight;
    canvas.width = Math.round(W * dpr); canvas.height = Math.round(H * dpr);
    readSafe();
    // margini (px CSS): tavola a EDGE dai bordi; sotto la riga in alto (stato e pips a 16 px dall'alto, vedi
    // .hud in style.css); Undo/Done sotto (26 px dal fondo, 48 px di altezza) o, col telefono in orizzontale,
    // a destra (24 px dal lato, 110 px di larghezza); GAP tra pulsanti e tavola; più la zona sicura (SAFE)
    const short = H <= 520 && W > H;
    const narrow = W <= 640 && !short;
    // zero-bar HUD: mode + scoreboard row on top (two rows on a portrait phone)
    const top = SAFE.t + (narrow ? 14 + 42 + 10 + 76 + 12 : short ? 14 + 62 + 10 : 18 + 88 + 14);
    const bottom = SAFE.b + (short ? EDGE : CTRL_BOTTOM + 52 + GAP);
    const right = SAFE.r + (short ? CTRL_SIDE + 110 + GAP : EDGE), left = SAFE.l + EDGE;
    const rot = H > W * 1.1;
    const w = rot ? BH : BW, h = rot ? BW : BH;
    const aw = W - left - right, ah = H - top - bottom;
    const s = Math.min(aw / w, ah / h);
    view = { s, rot, x: left + (aw - w * s) / 2, y: top + (ah - h * s) / 2 };
  }
  function boardTransform() {
    const s = view.s;
    if (view.rot) ctx.setTransform(0, s * dpr, -s * dpr, 0, (view.x + BH * s) * dpr, view.y * dpr);
    else ctx.setTransform(s * dpr, 0, 0, s * dpr, view.x * dpr, view.y * dpr);
  }
  function toLocal(px, py) {
    if (view.rot) return { x: (py - view.y) / view.s, y: BH - (px - view.x) / view.s };
    return { x: (px - view.x) / view.s, y: (py - view.y) / view.s };
  }
  // online guest sees the board from Black's side: point i is drawn where point 25 − i would be
  const flipped = () => mode === 'online' && net && net.me === 2;
  const dp = i => (flipped() ? 25 - i : i);
  const bottomP = () => (flipped() ? 2 : 1);
  function pointX(d) {
    const col = d <= 12 ? 12 - d : d - 13;      // 0..11 from the left
    return M + col * PW + (col >= 6 ? BAR : 0) + PW / 2;
  }
  const isTop = d => d >= 13;
  function checkerPos(i, k, n) {
    const d = dp(i);
    const step = n > 5 ? (PH - CR * 2) / (n - 1) : CR * 2;
    return { x: pointX(d), y: isTop(d) ? M + CR + k * step : BH - M - CR - k * step };
  }
  const barX = M + 6 * PW + BAR / 2;
  function barPos(p, k) { return { x: barX, y: p === bottomP() ? BH / 2 + 50 + k * CR * 1.6 : BH / 2 - 50 - k * CR * 1.6 }; }
  function offPos(p, k) { return { x: BW - TRAY / 2 - 6, y: p === bottomP() ? BH - M - 10 - k * 15 : M + 10 + k * 15 }; }
  function pointAt(l) {
    for (let d = 1; d <= 24; d++) if (Math.abs(l.x - pointX(d)) < PW / 2 && (isTop(d) ? l.y < BH / 2 : l.y > BH / 2)) return dp(d);
    return -1;
  }

  // ── drawing ───────────────────────────────────────
  function rr(x, y, w, h, r) {
    ctx.beginPath();
    ctx.moveTo(x + r, y); ctx.arcTo(x + w, y, x + w, y + h, r); ctx.arcTo(x + w, y + h, x, y + h, r);
    ctx.arcTo(x, y + h, x, y, r); ctx.arcTo(x, y, x + w, y, r); ctx.closePath();
  }
  function ring(x, y, r, c, w) { ctx.strokeStyle = c; ctx.lineWidth = w; ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2); ctx.stroke(); }
  function disc(x, y, r, c) { ctx.fillStyle = c; ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2); ctx.fill(); }
  function drawBoard() {
    ctx.save();
    ctx.shadowColor = 'rgba(40,26,12,.45)'; ctx.shadowBlur = 34; ctx.shadowOffsetY = 14;
    rr(0, 0, BW, BH, 22); ctx.fillStyle = COL.frame; ctx.fill();
    ctx.restore();
    rr(3, 3, BW - 6, BH - 6, 19); ctx.strokeStyle = COL.frameEdge; ctx.lineWidth = 3; ctx.stroke();
    ctx.fillStyle = COL.felt;
    ctx.fillRect(M, M, PW * 6, BH - 2 * M);
    ctx.fillRect(M + PW * 6 + BAR, M, PW * 6, BH - 2 * M);
    ctx.fillStyle = COL.bar; ctx.fillRect(M + PW * 6, M, BAR, BH - 2 * M);
    ctx.fillStyle = COL.tray; ctx.fillRect(BW - TRAY - 4, M, TRAY - 12, BH - 2 * M);
    ctx.fillStyle = COL.trayLine; ctx.fillRect(BW - TRAY - 4, BH / 2 - 1, TRAY - 12, 2);
    for (let d = 1; d <= 24; d++) {
      const x = pointX(d), top = isTop(d);
      ctx.fillStyle = d % 2 ? COL.ptB : COL.ptA;
      ctx.beginPath();
      if (top) { ctx.moveTo(x - PW / 2 + 3, M); ctx.lineTo(x + PW / 2 - 3, M); ctx.lineTo(x, M + PH); }
      else { ctx.moveTo(x - PW / 2 + 3, BH - M); ctx.lineTo(x + PW / 2 - 3, BH - M); ctx.lineTo(x, BH - M - PH); }
      ctx.closePath(); ctx.fill();
    }
  }
  function checker(x, y, p) {
    ctx.save();
    ctx.shadowColor = 'rgba(40,26,12,.35)'; ctx.shadowBlur = 5; ctx.shadowOffsetY = 3;
    disc(x, y, CR, p === 1 ? COL.white : COL.black);
    ctx.restore();
    ring(x, y, CR - 1.5, p === 1 ? COL.whiteRing : COL.blackRing, 3);
    ring(x, y, CR * 0.55, p === 1 ? COL.whiteRing : COL.blackRing, 2);
    disc(x - CR * 0.34, y - CR * 0.38, CR * 0.2, p === 1 ? 'rgba(255,255,255,.9)' : 'rgba(255,255,255,.28)');
  }
  const PIPS = { 1: [[0, 0]], 2: [[-1, -1], [1, 1]], 3: [[-1, -1], [0, 0], [1, 1]], 4: [[-1, -1], [1, -1], [-1, 1], [1, 1]], 5: [[-1, -1], [1, -1], [0, 0], [-1, 1], [1, 1]], 6: [[-1, -1], [1, -1], [-1, 0], [1, 0], [-1, 1], [1, 1]] };
  function die(x, y, n, size, used, rollT) {
    ctx.save(); ctx.translate(x, y);
    if (rollT > 0) ctx.rotate(rollT * 6);
    ctx.globalAlpha = used ? 0.35 : 1;
    ctx.shadowColor = 'rgba(40,26,12,.4)'; ctx.shadowBlur = 8; ctx.shadowOffsetY = 4;
    rr(-size / 2, -size / 2, size, size, size * 0.18); ctx.fillStyle = COL.die; ctx.fill();
    ctx.shadowColor = 'transparent'; ctx.shadowBlur = 0; ctx.shadowOffsetY = 0;
    ctx.strokeStyle = COL.dieRing; ctx.lineWidth = 2; ctx.stroke();
    const show = rollT > 0 ? 1 + Math.floor((rollT * 40) % 6) : n;
    for (const [a, b] of PIPS[show]) disc(a * size * 0.26, b * size * 0.26, size * 0.09, COL.pip);
    ctx.restore();
  }
  // where the keyboard cursor can go
  function choices() {
    const legal = legalNow();
    if (selected === null) {
      const from = [...new Set(legal.map(m => m.from))];
      from.sort((a, b) => (a === 0 ? -1 : b === 0 ? 1 : turn === 1 ? b - a : a - b));
      return from.map(f => ({ from: f }));
    }
    const out = [], seen = new Set();
    for (const m of legal.filter(m => m.from === selected).sort((a, b) => b.die - a.die)) if (!seen.has(m.to)) { seen.add(m.to); out.push({ move: m }); }
    return out;
  }
  function targetPos(m) {
    if (m.to === 0 || m.to === 25) return { x: BW - TRAY / 2 - 6, y: turn === bottomP() ? BH * 0.75 : BH * 0.25 };
    const n = Math.abs(st.b[m.to]);
    const blot = n === 1 && Math.sign(st.b[m.to]) !== sign(turn);
    return checkerPos(m.to, blot ? 0 : n, blot ? 1 : n + 1);
  }
  function sourcePos(f) {
    if (f === 0) return barPos(turn, st.bar[turn] - 1);
    const n = Math.abs(st.b[f]);
    return checkerPos(f, n - 1, n);
  }

  function draw() {
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const grad = ctx.createLinearGradient(0, 0, 0, H);
    grad.addColorStop(0, COL.bg); grad.addColorStop(1, COL.bg2);
    ctx.fillStyle = grad; ctx.fillRect(0, 0, W, H);
    if (!st) return;
    boardTransform();
    drawBoard();
    const human = state !== 'menu' && !winner && phase === 'move' && myTurn() && !anims.length;
    const legal = human ? legalNow() : [];
    const moving = new Map();
    for (const a of anims) if (a.to >= 1 && a.to <= 24) moving.set(a.to, (moving.get(a.to) || 0) + 1);
    for (let i = 1; i <= 24; i++) {
      const v = st.b[i]; if (!v) continue;
      const p = v > 0 ? 1 : 2, n = Math.abs(v);
      for (let k = 0; k < n - (moving.get(i) || 0); k++) { const pos = checkerPos(i, k, n); checker(pos.x, pos.y, p); }
    }
    for (const p of [1, 2]) {
      const offMoving = anims.filter(a => a.p === p && (a.to === 0 || a.to === 25)).length;
      for (let k = 0; k < st.bar[p]; k++) { const pos = barPos(p, k); checker(pos.x, pos.y, p); }
      for (let k = 0; k < st.off[p] - offMoving; k++) {
        const pos = offPos(p, k);
        rr(pos.x - 26, pos.y - 6, 52, 12, 4); ctx.fillStyle = p === 1 ? COL.white : COL.black; ctx.fill();
        ctx.strokeStyle = p === 1 ? COL.whiteRing : COL.blackRing; ctx.lineWidth = 1.5; ctx.stroke();
      }
    }
    // checkers that can move, and the selected one
    if (human) {
      for (const f of new Set(legal.map(m => m.from))) { const pos = sourcePos(f); ring(pos.x, pos.y, CR + 3, f === selected ? COL.sel : COL.hint, f === selected ? 5 : 3); }
      if (selected !== null) {
        for (const m of legal.filter(m => m.from === selected)) {
          if (m.to === 0 || m.to === 25) { ctx.fillStyle = COL.zone; ctx.fillRect(BW - TRAY - 4, turn === bottomP() ? BH / 2 : M, TRAY - 12, BH / 2 - M); }
          const pos = targetPos(m);
          disc(pos.x, pos.y, CR * 0.5, COL.target);
        }
      }
      if (kbd) {
        const ch = choices();
        if (ch.length) {
          const c = ch[Math.min(cursor, ch.length - 1)];
          const pos = c.from !== undefined ? sourcePos(c.from) : targetPos(c.move);
          ring(pos.x, pos.y, CR + 9, COL.sel, 3);
        }
      }
    }
    // checkers in motion
    for (const a of anims) {
      const t = ease(Math.min(1, a.t)), fs = a.fromState;
      const fromPos = a.from === 0 ? barPos(a.p, fs.bar[a.p] - 1) : (() => { const n = Math.abs(fs.b[a.from]); return checkerPos(a.from, n - 1, n); })();
      const toPos = a.to === 0 || a.to === 25 ? offPos(a.p, st.off[a.p] - 1) : (() => { const n = Math.abs(st.b[a.to]); return checkerPos(a.to, n - 1, n); })();
      checker(lerp(fromPos.x, toPos.x, t), lerp(fromPos.y, toPos.y, t) - Math.sin(t * Math.PI) * 40, a.p);
    }
    // dice on the half of the player who rolled
    if (dice.length && state !== 'menu' && !winner) {
      const used = diceUsed.slice();
      const cx = turn === bottomP() ? M + PW * 6 + BAR + PW * 3 : M + PW * 3;
      dice.forEach((d, i) => {
        const ui = used.indexOf(d), isUsed = ui >= 0; if (isUsed) used.splice(ui, 1);
        die(cx + (i - (dice.length - 1) / 2) * 76, BH / 2, d, 60, isUsed, rollAnim);
      });
    }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }

  // ── HUD (HTML): mode top-left, pip scoreboard + status top-centre,
  // mini ping bottom-left (online only). No pills, no chips. ──
  let hudCache = '';
  function hud() {
    const inGame = state !== 'menu' && st;
    hudMode.classList.toggle('hidden', !inGame);
    scoreEl.classList.toggle('hidden', !inGame);
    const ping = inGame && mode === 'online' && net && net.rtt != null;
    pingEl.classList.toggle('hidden', !ping);
    if (ping) {
      const ms = Math.round(net.rtt);
      pingMs.textContent = ms + ' ms';
      pingEl.className = ms <= 150 ? '' : ms <= 400 ? 'warn' : 'bad';
    }
    if (!inGame) { actionsBar.classList.add('hidden'); hudCache = ''; return; }
    let status;
    if (winner) status = playerName(winner) + (playerName(winner) === 'You' ? ' win!' : ' wins!');
    else if (mode === 'online' && net && !net.ready) status = 'Getting the board…';
    else if (phase === 'nomove') status = playerName(turn) + ': no legal moves';
    else if (isCpuTurn()) status = 'Computer is playing…';
    else if (mode === 'online' && net && turn !== net.me) status = "Rival's turn";
    else if (phase === 'wait') status = 'Ending your turn…';
    else if (phase === 'done') status = mode === 'duo' ? (turn === 1 ? 'White' : 'Black') + ': press Done' : 'Press Done to end your turn';
    else status = mode === 'duo' ? (turn === 1 ? "White's move" : "Black's move") : 'Your move' + (mode === 'online' && net ? ' (' + (net.me === 1 ? 'White' : 'Black') + ')' : '');
    const fp = mode === 'online' && net && net.me === 2 ? [2, 1] : [1, 2];
    const modeName = mode === 'cpu' ? 'vs Computer' : mode === 'duo' ? '2 players' : 'Online';
    const modeSub = mode === 'cpu' ? LEVELS[level] + ' · bear off all 15'
      : mode === 'duo' ? 'White vs Black · one device'
      : 'You are ' + (net && net.me === 2 ? 'Black' : 'White') + ' · bear off all 15';
    const showBtns = !winner && myTurn() && (phase === 'move' || phase === 'done') && state !== 'over';
    const key = [status, modeName, modeSub, turn, showBtns, diceUsed.length, phase,
      fp.map(p => pips(st, p) + '/' + st.off[p]).join(',')].join('|');
    if (key === hudCache) return;
    hudCache = key;
    hudModeName.textContent = modeName;
    hudModeSub.textContent = modeSub;
    sbStatus.textContent = status;
    fp.forEach((p, i) => {
      sbName[i].textContent = playerName(p);
      sbPips[i].textContent = pips(st, p);
      sbOff[i].textContent = st.off[p] + ' off' + (st.bar[p] ? ' · ' + st.bar[p] + ' on the bar' : '');
      sbSide[i].classList.toggle('turn', !winner && turn === p);
    });
    actionsBar.classList.toggle('hidden', !showBtns);
    btnUndo.disabled = !diceUsed.length;
    btnDone.disabled = phase !== 'done';
  }

  // ── loop ──────────────────────────────────────────
  let last = performance.now();
  function frame(now) {
    const dt = Math.min(0.05, (now - last) / 1000);
    last = now;
    rollAnim = Math.max(0, rollAnim - dt);
    if (state === 'playing' || (mode === 'online' && net && state !== 'menu')) update(dt);
    else for (const a of anims) a.t = 1;
    if (mode === 'online' && net && net.host && net.sentVer !== ver) hostSnap();
    draw();
    hud();
    requestAnimationFrame(frame);
  }

  // ── online ────────────────────────────────────────
  // Host = White (player 1) and referee: it rolls, checks each of the guest's moves and sends the
  // whole table after every change (numbered). The guest plays its moves at once on its own screen
  // and takes the host's table when all its requests have been answered.
  function sendMsg(k, d) {
    if (!room) return;
    if (!room.sendDirect({ k, d }, { reliable: true })) room.send(k, d).catch(() => {});
  }
  function sendReq(k, d) {
    if (!net) return;
    net.req++;
    sendMsg(k, { r: net.req, d });
  }
  function heard() {
    if (!net) return;
    net.lastSeen = performance.now();
    if (net.waiting) {
      net.waiting = false;
      if (net.restore) { const fn = net.restore; net.restore = null; fn(); }
    }
  }
  function startOnline(r) {
    leaveOnline();
    room = r;
    mode = 'online';
    net = {
      host: r.isHost, me: r.isHost ? 1 : 2, mid: 0, n: 0, req: 0, ack: 0, sentVer: -1, ready: r.isHost, rtt: null,
      again: new Set(), lastSeen: performance.now(), waiting: false, restore: null, hb: 0, timers: [], pending: null,
    };
    if (net.host) r.markPlaying();
    const handle = (k, d) => {
      if (!net) return;
      heard();
      if (k === 'ping') { sendMsg('pong', d); return; }   // mini ping readout (older clients ignore it)
      if (k === 'pong') { if (d && d.t) { const r = performance.now() - d.t; net.rtt = net.rtt == null ? r : net.rtt + (r - net.rtt) * 0.4; } return; }
      if (k === 'hb') return;
      if (net.host) {
        if (k === 'again') { net.again.add('guest'); maybeRematch(); return; }
        if (k === 'hi') { hostSnap(true); return; }
        if (!d || !Number.isInteger(d.r) || d.r <= net.ack) return;
        net.ack = d.r;
        if (turn === 2 && !winner) {
          if (k === 'mv' && phase === 'move' && d.d) {
            const m = legalNow().find(x => x.from === d.d.from && x.to === d.d.to && x.die === d.d.die);
            if (m) doMove(m);
          } else if (k === 'undo') undo();
          else if (k === 'done' && phase === 'done') endTurn();
        }
        hostSnap(true);
      } else if (k === 'snap') guestSnap(d);
    };
    r.on('direct-message', m => { if (m && typeof m.k === 'string') handle(m.k, m.d); });
    r.on('event', e => { if (!e.mine) handle(e.type, e.d); });
    r.on('state', s => { if (net && !net.host && s) handle('snap', s); });
    r.on('players-data', all => { for (const uid in all) if (uid !== r.uid && all[uid]) heard(); });
    r.on('player-left', () => leftAlone('Your rival left the match.'));
    r.on('closed', ev => { if (ev && ev.reason !== 'left') leftAlone('The match was closed.'); });
    // heartbeat every 2 s: nothing else moves while a player is thinking
    net.timers.push(setInterval(() => {
      if (!net || !room) return;
      net.hb++;
      if (!room.sendDirect({ k: 'hb', d: null })) room.send('hb', null).catch(() => {});
      room.setMine({ hb: net.hb }).catch(() => {});
    }, 2000));
    net.timers.push(setInterval(watchdog, 500));
    const probe = () => sendMsg('ping', { t: performance.now() });
    probe();
    net.timers.push(setInterval(probe, 2000));
    hideOverlay();
    state = 'playing';
    if (net.host) newOnlineMatch();
    else {
      st = fresh(); dice = []; diceUsed = []; winner = 0; phase = 'wait'; turn = 1; anims = [];
      sendMsg('hi', null);
      if (r.state) handle('snap', r.state);
    }
  }
  function newOnlineMatch() {
    net.mid = 1 + Math.floor(Math.random() * 1e9);
    net.again.clear();
    newGame();
    state = 'playing';
    hideOverlay();
    hostSnap(true);
  }
  function hostSnap(force) {
    if (!net || !net.host || !room || !net.mid) return;
    if (!force && net.sentVer === ver) return;
    net.sentVer = ver;
    net.n++;
    const s = {
      mid: net.mid, n: net.n, ack: net.ack, b: st.b.slice(1), bar: [st.bar[1], st.bar[2]], off: [st.off[1], st.off[2]],
      t: turn, d: dice.slice(), u: diceUsed.slice(), ph: phase, w: winner, k: winKind, mc: moveCount, lm: lastMove,
    };
    room.sendDirect({ k: 'snap', d: s }, { reliable: true });
    room.replaceState(s).catch(() => {});
  }
  const okNum = (v, a, b) => Number.isInteger(v) && v >= a && v <= b;
  // Firebase RTDB drops null/0-ish holes: arrays arrive as objects with
  // numeric keys and missing entries (empty points are 0 and vanish).
  // Rebuild fixed-length arrays before validating, or every relay
  // snapshot is rejected and the guest never sees the board.
  const arr = (v, len) => {
    const out = new Array(len).fill(0);
    if (Array.isArray(v)) v.forEach((x, i) => { if (i < len) out[i] = x; });
    else if (v && typeof v === 'object') for (const k in v) { const i = +k; if (i >= 0 && i < len) out[i] = v[k]; }
    return out;
  };
  const list = v => Array.isArray(v) ? v
    : (v && typeof v === 'object' ? Object.keys(v).sort((a, b) => a - b).map(k => v[k]) : []);
  function guestSnap(s) {
    if (!net || net.host || !s || !Number.isInteger(s.mid) || !Number.isInteger(s.n)) return;
    s.b = arr(s.b, 24); s.bar = arr(s.bar, 2); s.off = arr(s.off, 2);
    s.d = list(s.d); s.u = list(s.u);
    if (!s.b.every(v => okNum(v, -15, 15))) return;
    if (s.mid === net.mid && s.n <= net.n) return;            // old or out of order
    if (s.mid === net.mid && s.ack < net.req) { if (!net.pending) net.pendingAt = performance.now(); net.pending = s; return; }   // my moves are still on their way
    applySnap(s);
  }
  function applySnap(s) {
    const newMatch = s.mid !== net.mid;
    const prevTurn = turn, prevSt = st ? clone(st) : null;
    net.mid = s.mid; net.n = s.n; net.pending = null; net.ready = true;
    if (newMatch) { net.req = Math.max(net.req, s.ack || 0); anims = []; }
    st = { b: [0].concat(s.b), bar: [0, s.bar[0] | 0, s.bar[1] | 0], off: [0, s.off[0] | 0, s.off[1] | 0] };
    turn = s.t === 2 ? 2 : 1;
    dice = Array.isArray(s.d) ? s.d.filter(v => okNum(v, 1, 6)) : [];
    diceUsed = Array.isArray(s.u) ? s.u.filter(v => okNum(v, 1, 6)) : [];
    phase = ['move', 'done', 'nomove', 'over'].indexOf(s.ph) >= 0 ? s.ph : 'move';
    legalCache = null;
    if (turn !== prevTurn || newMatch) { selected = null; cursor = 0; rollAnim = newMatch || turn !== prevTurn ? 0.5 : 0; if (!newMatch) sfx.roll(); }
    if (turn === net.me && (turn !== prevTurn || !diceUsed.length || newMatch)) turnStart = clone(st);
    // animate the rival's moves
    if (!newMatch && prevSt && s.lm && s.mc > (net.mc || 0) && s.lm.p !== net.me && s.mc === (net.mc || 0) + 1) {
      anims.push({ from: s.lm.from, to: s.lm.to, p: s.lm.p, t: 0, fromState: prevSt });
      sfx.move();
    }
    net.mc = s.mc;
    if (newMatch) {
      winner = 0; state = 'playing';
      if (!net.waiting) hideOverlay();
    }
    if (s.w && !winner) { winner = s.w; winKind = s.k || 1; phase = 'over'; setTimeout(showEnd, 900); }
  }
  function askRematch() {
    if (!net) return;
    ovText.textContent = 'Waiting for your rival…';
    if (net.host) { net.again.add('host'); maybeRematch(); }
    else sendMsg('again', null);
  }
  function maybeRematch() {
    if (!net || !net.host || net.again.size < 2 || !winner) return;
    newOnlineMatch();
  }
  function watchdog() {
    if (!net) return;
    // a table held back while my moves were travelling: take it once they are answered (or after 3 s)
    if (!net.host && net.pending && performance.now() - net.pendingAt > 3000) { net.req = Math.max(net.req, net.pending.ack); applySnap(net.pending); }
    const silent = performance.now() - net.lastSeen;
    if (silent > GIVE_UP_AFTER) { leftAlone('Your rival lost the connection or closed the game.'); return; }
    if (silent > WAIT_AFTER && !net.waiting) {
      net.waiting = true;
      const shown = !overlay.classList.contains('hidden');
      const saved = shown ? { title: ovTitle.textContent, text: ovText.textContent, p1: ovPrimary.textContent, p2: ovSecondary.textContent, a: ovActions, sec: !ovSecondary.classList.contains('hidden') } : null;
      net.restore = () => { if (saved) showActions(saved.title, saved.text, saved.p1, saved.a.primary, saved.sec ? saved.p2 : null, saved.a.secondary); else hideOverlay(); };
      showActions('Connection', 'Waiting for your rival…\nThe match ends if they do not come back.', 'Leave match', () => { leaveOnline(); openMenu(); }, null, null);
    }
  }
  function leftAlone(msg) {
    if (!net) return;
    leaveOnline();
    state = 'over';
    winner = winner || 0;
    showActions('Match over', msg, 'Main menu', openMenu, null, null);
  }
  function leaveOnline() {
    const r = room;
    if (net) net.timers.forEach(t => clearInterval(t));
    net = null; room = null;
    if (r) r.leave().catch(() => {});
  }

  // ── menus & panels ────────────────────────────────
  function startLocal(m, lv) {
    leaveOnline();
    mode = m;
    if (lv !== undefined) { level = lv; store.set('level', lv); }
    newGame();
    state = 'playing';
    hideOverlay();
  }
  function wl(s) { return s.w + (s.w === 1 ? ' win' : ' wins') + ' · ' + s.l + (s.l === 1 ? ' loss' : ' losses'); }
  function recordText() {
    const s = store.get('stats-' + level, { w: 0, l: 0 });
    return s.w + s.l ? LEVELS[level] + ' record: ' + wl(s) : '';
  }
  function paintLevel() { segBtns.forEach(b => b.setAttribute('aria-pressed', String(Number(b.dataset.level) === level))); recordEl.textContent = recordText(); }
  function openMenu() {
    leaveOnline();
    state = 'menu';
    mode = 'cpu';
    winner = 0; anims = [];
    if (!st) st = fresh();
    overlay.classList.add('hidden');
    startEl.classList.remove('hidden');
    startEl.scrollTop = 0;
    paintLevel();
  }
  function showActions(title, text, primary, onPrimary, secondary, onSecondary) {
    ovTitle.textContent = title;
    ovText.textContent = text || '';
    ovPrimary.textContent = primary;
    ovSecondary.textContent = secondary || '';
    ovSecondary.classList.toggle('hidden', !secondary);
    ovActions = { primary: onPrimary, secondary: onSecondary };
    overlay.classList.remove('hidden');
  }
  function hideOverlay() { overlay.classList.add('hidden'); startEl.classList.add('hidden'); }
  function pause() {
    if (state !== 'playing') return;
    state = 'paused';
    if (mode === 'online') showActions('Online match', 'The match goes on while this is open.', 'Back to the board', resume, 'Leave match', () => { leaveOnline(); openMenu(); });
    else showActions('Paused', 'Pips: ' + playerName(1) + ' ' + pips(st, 1) + ' · ' + playerName(2) + ' ' + pips(st, 2), 'Resume', resume, 'Main menu', openMenu);
  }
  function resume() {
    if (state !== 'paused') return;
    state = 'playing';
    last = performance.now();
    hideOverlay();
  }
  function setSound(on) {
    soundOn = on; store.set('sound', on);
    btnSound.setAttribute('aria-pressed', String(on));
    btnSound.setAttribute('aria-label', on ? 'Sound on' : 'Sound off');
  }
  function keysReset() { kbd = false; }

  // ── input ─────────────────────────────────────────
  function canPlay() { return state === 'playing' && !winner && phase === 'move' && myTurn() && !anims.length && (mode !== 'online' || (net && net.ready)); }
  function tryMoveTo(m) {
    const same = legalNow().filter(x => x.from === m.from && x.to === m.to).sort((a, b) => b.die - a.die);
    playMove(same[0] || m);
  }
  canvas.addEventListener('pointerdown', e => {
    audio();
    kbd = false;
    if (!canPlay()) return;
    const l = toLocal(e.clientX, e.clientY);
    const legal = legalNow();
    if (selected !== null) {
      const targets = legal.filter(m => m.from === selected);
      let hit = null;
      const inTray = l.x > BW - TRAY - 10 && l.x < BW + 10;
      for (const m of targets) if ((m.to === 0 || m.to === 25) && inTray) hit = m;
      if (!hit) { const i = pointAt(l); hit = targets.find(m => m.to === i) || null; }
      if (hit) { tryMoveTo(hit); return; }
    }
    if (st.bar[turn]) { if (legal.some(m => m.from === 0)) { selected = 0; sfx.click(); } return; }
    const i = pointAt(l);
    if (i > 0) {
      if (legal.some(m => m.from === i)) { selected = selected === i ? null : i; sfx.click(); }
      else { selected = null; if (st.b[i] * sign(turn) > 0) sfx.no(); }
      return;
    }
    selected = null;
  });
  canvas.addEventListener('contextmenu', e => e.preventDefault());

  document.addEventListener('keydown', e => {
    if (document.querySelector('.ppl')) return; // online lobby is open
    const onButton = e.target && e.target.tagName === 'BUTTON';
    if ((e.code === 'Escape' || e.code === 'KeyP') && !e.repeat) {
      if (e.code === 'Escape' && fsElement()) return; // Esc leaves fullscreen, no pause
      e.preventDefault();
      if (state === 'playing') pause(); else if (state === 'paused') resume();
      return;
    }
    if (!startEl.classList.contains('hidden')) return; // start screen: keyboard goes to its buttons
    if (!overlay.classList.contains('hidden')) {
      if ((e.code === 'Enter' || e.code === 'Space') && !onButton) { e.preventDefault(); ovActions.primary && ovActions.primary(); }
      return;
    }
    if (e.code.startsWith('Arrow') || e.code === 'Space' || e.code === 'Enter' || e.code === 'Backspace') e.preventDefault();
    if (onButton) e.target.blur();
    if (state !== 'playing') return;
    if (e.code === 'KeyZ' || e.code === 'KeyU' || e.code === 'Backspace') { playUndo(); return; }
    if (e.code === 'KeyD') { playDone(); return; }
    if ((e.code === 'Enter' || e.code === 'Space') && phase === 'done') { playDone(); return; }
    if (!canPlay()) return;
    const ch = choices();
    if (!ch.length) return;
    if (e.code === 'ArrowLeft' || e.code === 'ArrowUp') { if (kbd) cursor = (cursor - 1 + ch.length) % ch.length; kbd = true; }
    else if (e.code === 'ArrowRight' || e.code === 'ArrowDown') { if (kbd) cursor = (cursor + 1) % ch.length; kbd = true; }
    else if (e.code === 'KeyX') { selected = null; cursor = 0; }
    else if (e.code === 'Enter' || e.code === 'Space') {
      kbd = true;
      const c = ch[Math.min(cursor, ch.length - 1)];
      if (c.from !== undefined) { selected = c.from; cursor = 0; sfx.click(); }
      else tryMoveTo(c.move);
    }
  });

  function press(btn, fn) { btn.addEventListener('click', e => { audio(); sfx.click(); btn.blur(); fn(e); }); }
  segBtns.forEach(b => press(b, () => { level = Number(b.dataset.level); store.set('level', level); paintLevel(); }));
  press($('btn-cpu'), () => startLocal('cpu', level));
  press($('btn-duo'), () => startLocal('duo'));
  press($('btn-online'), () => {
    if (!window.PewPlayLobby) return;
    window.PewPlayLobby.open({ game: GAME_ID, max: 2, title: 'Play online', gameTitle: 'Backgammon', onReady: startOnline, onCancel: openMenu });
  });
  press(ovPrimary, () => ovActions.primary && ovActions.primary());
  press(ovSecondary, () => ovActions.secondary && ovActions.secondary());
  // ── fullscreen: red button inside the game, menu included ──
  // iPhone Safari has no element fullscreen: the button stays hidden.
  // If the request is refused (iframe without allowfullscreen) it hides.
  function fsElement() { return document.fullscreenElement || document.webkitFullscreenElement || null; }
  function fsSupported() {
    const el = document.documentElement;
    return !!((document.fullscreenEnabled || document.webkitFullscreenEnabled) &&
              (el.requestFullscreen || el.webkitRequestFullscreen));
  }
  function syncFs() { btnFs.setAttribute('aria-label', fsElement() ? 'Exit fullscreen' : 'Enter fullscreen'); }
  if (!fsSupported()) btnFs.classList.add('hidden');
  document.addEventListener('fullscreenchange', syncFs);
  document.addEventListener('webkitfullscreenchange', syncFs);
  press(btnFs, () => {
    try {
      let pr;
      if (fsElement()) pr = document.exitFullscreen ? document.exitFullscreen() : document.webkitExitFullscreen();
      else {
        const el = document.documentElement;
        pr = el.requestFullscreen ? el.requestFullscreen() : el.webkitRequestFullscreen();
      }
      if (pr && pr.catch) pr.catch(() => btnFs.classList.add('hidden'));
    } catch (err) { btnFs.classList.add('hidden'); }
  });
  press(btnPause, () => { if (state === 'playing') pause(); else if (state === 'paused') resume(); });
  press(btnSound, () => setSound(!soundOn));
  press(btnUndo, playUndo);
  press(btnDone, playDone);
  for (const b of [btnPause, btnSound, btnFs, btnUndo, btnDone]) b.addEventListener('pointerdown', e => e.stopPropagation());

  // online: whoever stays away too long leaves the match, so the other player is not stuck
  let awayTimer = 0;
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) {
      pause();
      if (room) awayTimer = setTimeout(() => {
        if (document.hidden && room) { leaveOnline(); state = 'over'; showActions('Match over', 'You were away too long and left the online match.', 'Main menu', openMenu, null, null); }
      }, AWAY_LIMIT);
    } else clearTimeout(awayTimer);
  });
  window.addEventListener('pagehide', () => leaveOnline());
  window.addEventListener('resize', resize);

  // ── start ─────────────────────────────────────────
  setSound(soundOn);
  resize();
  st = fresh();
  openMenu();
  requestAnimationFrame(t => { last = t; frame(t); });
})();
