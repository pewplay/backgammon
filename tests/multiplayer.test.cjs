// Automated multiplayer test (two simulated remote users, relay path).
// Run: node tests/multiplayer.test.cjs [--delay ms] [--jitter ms] [--duplicate 0..1] [--seed n]
// See tests/README.md.
// backgammon online relay, finto Firebase semantica RTDB vera, diretto off.
const { chromium } = require('playwright');
const fs = require('fs'), path = require('path'), http = require('http');
const root = path.join(__dirname, '..');
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.json': 'application/json' };
const server = http.createServer((req, res) => {
  let p = decodeURIComponent(req.url.split('?')[0]); if (p === '/') p = '/index.html';
  fs.readFile(path.join(root, p), (e, d) => { if (e) { res.writeHead(404); res.end(); } else { res.writeHead(200, { 'Content-Type': types[path.extname(p)] || 'text/plain' }); res.end(d); } });
});
const sleep = ms => new Promise(r => setTimeout(r, ms));
const logs = [];
// --- rules replica (from game.js) for bot move choice ---
const sign = p => (p === 1 ? 1 : -1);
const clone = s => ({ b: s.b.slice(), bar: s.bar.slice(), off: s.off.slice() });
function allHome(s, p) {
  if (s.bar[p]) return false;
  for (let i = 1; i <= 24; i++) { const v = s.b[i]; if (p === 1 && v > 0 && i > 6) return false; if (p === 2 && v < 0 && i < 19) return false; }
  return true;
}
function singleMoves(s, p, die) {
  const out = [], sg = sign(p);
  const open = to => sg * s.b[to] >= -1;
  if (s.bar[p]) { const to = p === 1 ? 25 - die : die; if (open(to)) out.push({ from: 0, to, die }); return out; }
  const home = allHome(s, p);
  for (let i = 1; i <= 24; i++) {
    if (sg * s.b[i] <= 0) continue;
    const to = p === 1 ? i - die : i + die;
    if (to >= 1 && to <= 24) { if (open(to)) out.push({ from: i, to, die }); }
    else if (home) {
      const dist = p === 1 ? i : 25 - i;
      if (dist === die) out.push({ from: i, to: p === 1 ? 0 : 25, die });
      else if (dist < die) {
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
  if (m.to === 0 || m.to === 25) s.off[p]++;
  else { if (s.b[m.to] === -sg) { s.b[m.to] = 0; s.bar[3 - p]++; } s.b[m.to] += sg; }
}
function sequences(s, p, ds) {
  const results = [], seen = new Set();
  (function rec(cur, remaining, path) {
    let any = false; const tried = new Set();
    for (let k = 0; k < remaining.length; k++) {
      const die = remaining[k]; if (tried.has(die)) continue; tried.add(die);
      for (const m of singleMoves(cur, p, die)) {
        any = true; const n = clone(cur); applyMove(n, p, m);
        rec(n, remaining.slice(0, k).concat(remaining.slice(k + 1)), path.concat([m]));
      }
    }
    if (!any) {
      const key = cur.b.join() + '|' + cur.bar.join() + '|' + cur.off.join() + '|' + path.length;
      if (!seen.has(key)) { seen.add(key); results.push({ path, s: cur }); }
    }
  })(s, ds, []);
  const max = Math.max(0, ...results.map(r => r.path.length));
  let best = results.filter(r => r.path.length === max);
  if (max === 1 && ds.length === 2 && ds[0] !== ds[1]) {
    const hi = Math.max(...ds);
    if (best.some(r => r.path[0].die === hi)) best = best.filter(r => r.path[0].die === hi);
  }
  return best;
}
function pips(s, p) {
  let n = s.bar[p] * 25;
  for (let i = 1; i <= 24; i++) { const v = s.b[i] * sign(p); if (v > 0) n += v * (p === 1 ? i : 25 - i); }
  return n;
}
function evalFor(s, p) {
  const o = 3 - p, sg = sign(p);
  let v = pips(s, o) - pips(s, p) + s.off[p] * 12 - s.off[o] * 12 + s.bar[o] * 18 - s.bar[p] * 18;
  for (let i = 1; i <= 24; i++) {
    const c = s.b[i] * sg, d = p === 1 ? i : 25 - i;
    if (c >= 2) v += 5 + (d <= 6 ? 6 : d <= 9 ? 3 : 0);
    if (c === 1) v -= 3 * (d <= 6 ? 1.5 : 1);
  }
  return v;
}
function chooseMove(snap) {
  const st = { b: [0].concat(snap.b), bar: [0, snap.bar[0], snap.bar[1]], off: [0, snap.off[0], snap.off[1]] };
  const rem = (snap.d || []).slice();
  for (const u of snap.u || []) { const i = rem.indexOf(u); if (i >= 0) rem.splice(i, 1); }
  const seqs = sequences(st, snap.t, rem);
  if (!seqs.length || !seqs[0].path.length) return null;
  let best = seqs[0], bv = -Infinity;
  for (const q of seqs) { const v = evalFor(q.s, snap.t); if (v > bv) { bv = v; best = q; } }
  return best.path[0];
}
// --- geometry: viewport 1100x800, view x=163.16 y=120 s=0.7737 (see resize()) ---
const BW = 1000, BH = 760, M = 20, TRAY = 80, BAR = 60, PW = (BW - 2 * M - TRAY - BAR) / 12;
const VX = 163.16, VY = 120, VS = 588 / 760;
function pointXY(point, flipped) {
  const d = flipped ? 25 - point : point;
  const col = d <= 12 ? 12 - d : d - 13;
  const lx = M + col * PW + (col >= 6 ? BAR : 0) + PW / 2;
  const ly = d >= 13 ? BH * 0.25 : BH * 0.75;
  return [VX + lx * VS, VY + ly * VS];
}
(async () => {
  await new Promise(r => server.listen(0, r));
  const url = 'http://127.0.0.1:' + server.address().port + '/index.html';
  const browser = await chromium.launch();
  const ctx = await browser.newContext({ viewport: { width: 1100, height: 800 }, reducedMotion: 'reduce' });
  const fake = fs.readFileSync(path.join(__dirname, 'fake-firebase.js'), 'utf8');
  await ctx.addInitScript(() => {
    delete window.RTCPeerConnection;
    window.requestAnimationFrame = cb => setTimeout(() => cb(performance.now()), 30);
    window.__msgs = [];
    try { const bc = new BroadcastChannel('fakefb'); bc.onmessage = m => { try { const s = JSON.stringify(m.data); if (s.includes('"mid"') && s.includes('"b"')) window.__msgs.push(s); } catch (e) {} }; } catch (e) {}
    try { localStorage.setItem('backgammon:sound', 'false'); } catch (e) {}
  });
  const __arg=(n,d)=>{const i=process.argv.indexOf('--'+n);return i>=0?+process.argv[i+1]:d;};
  await ctx.addInitScript(o=>{window.__FAKE_FB__=o;},{delay:__arg('delay',0),jitter:__arg('jitter',0),duplicate:__arg('duplicate',0),seed:__arg('seed',12345)});
  await ctx.route('https://www.gstatic.com/firebasejs/**', r => r.fulfill({ status: 200, contentType: 'text/javascript', headers: { 'Access-Control-Allow-Origin': '*' }, body: fake }));
  async function mkPage(name) {
    const p = await ctx.newPage();
    p.on('console', m => { if ((m.type() === 'error' || m.type() === 'warning') && !/AudioContext/.test(m.text())) logs.push(name + ' console.' + m.type() + ': ' + m.text()); });
    p.on('pageerror', e => logs.push(name + ' PAGEERROR: ' + e.message + (e.stack ? ' | ' + e.stack.split('\n').slice(0, 3).join(' ') : '')));
    await p.goto(url);
    return p;
  }
  const host = await mkPage('HOST'), guest = await mkPage('GUEST');
  const pages = [null, host, guest];
  await sleep(500);
  await host.click('#btn-online');
  await host.waitForSelector('.ppl-btn.primary', { timeout: 20000 });
  await host.click('.ppl-btn.primary');
  await host.waitForSelector('.ppl-code', { timeout: 30000 });
  const code = (await host.$eval('.ppl-code', e => e.textContent)).trim();
  console.log('CODE', code);
  await guest.click('#btn-online');
  await guest.waitForSelector('.ppl-box .ppl-btn', { timeout: 20000 });
  const btns = await guest.$$('.ppl-box .ppl-btn');
  await btns[1].click();
  await guest.fill('.ppl-input', code);
  await guest.keyboard.press('Enter');
  await sleep(3500);
  const info = async p => p.evaluate(() => ({
    panel: !document.getElementById('overlay').classList.contains('hidden'),
    title: document.getElementById('ov-title').textContent,
    name: document.getElementById('ov-name').textContent,
    text: document.getElementById('ov-text').textContent,
    primary: document.getElementById('ov-primary').textContent,
    status: document.getElementById('sb-status').textContent,
    pips: document.getElementById('sb-pips-l').textContent + '/' + document.getElementById('sb-pips-r').textContent,
    ping: document.getElementById('ping').classList.contains('hidden') ? 'hidden' : document.getElementById('ping-ms').textContent,
    doneDisabled: document.getElementById('btn-done').disabled,
  }));
  const show = async label => console.log(label, 'HOST', JSON.stringify(await info(host)), 'GUEST', JSON.stringify(await info(guest)));
  await show('join');
  async function latestSnap() {
    return guest.evaluate(() => {
      for (let i = window.__msgs.length - 1; i >= 0; i--) {
        try { const m = JSON.parse(window.__msgs[i]); const v = m && m.v;
          if (v && typeof v === 'object' && 'mid' in v && 'b' in v && 'bar' in v) {
            const arr = (x, len) => { const o = new Array(len).fill(0);
              if (Array.isArray(x)) x.forEach((y, i) => { if (i < len) o[i] = y; });
              else if (x && typeof x === 'object') for (const k in x) { const i = +k; if (i >= 0 && i < len) o[i] = x[k]; }
              return o; };
            const list = x => Array.isArray(x) ? x : (x && typeof x === 'object' ? Object.keys(x).sort((a, b) => a - b).map(k => x[k]) : []);
            return { ...v, b: arr(v.b, 24), bar: arr(v.bar, 2), off: arr(v.off, 2), d: list(v.d), u: list(v.u),
              _keys: Object.keys(v).sort(), _bIsArray: Array.isArray(v.b), _hasU: 'u' in v, _hasLm: 'lm' in v, _hasD: 'd' in v };
          }
        } catch (e) {}
      }
      return null;
    });
  }
  async function playMatch(label, firstMid) {
    let actions = 0, lastKey = '', lastProgress = Date.now(), mid = firstMid, sawNoU = false, sawNoLm = false;
    for (let step = 0; step < 3000; step++) {
      const snap = await latestSnap();
      if (!snap || (mid && snap.mid !== mid)) { await sleep(400); continue; }
      mid = snap.mid;
      if (!snap._hasU) sawNoU = true;
      if (!snap._hasLm) sawNoLm = true;
      const key = snap.mid + ':' + snap.n + ':' + snap.mc + ':' + snap.ph + ':' + snap.w;
      if (key !== lastKey) { lastKey = key; lastProgress = Date.now(); }
      if (snap.w) {
        await sleep(1500);
        const h = await info(host), g = await info(guest);
        if (h.panel && g.panel && /Rematch/.test(h.primary) && /Rematch/.test(g.primary)) {
          await show(label + ' over');
          console.log(label, 'match over, actions', actions, 'winner', snap.w, 'off', JSON.stringify(snap.off), 'sawNoU', sawNoU, 'sawNoLm', sawNoLm);
          return { ok: true, mid, winner: snap.w, off: snap.off, hostText: h.text, guestText: g.text };
        }
        await sleep(500);
      } else if (snap.ph === 'done') {
        const page = pages[snap.t];
        const dis = await page.$eval('#btn-done', e => e.disabled).catch(() => true);
        if (!dis) { await page.click('#btn-done'); actions++; }
        await sleep(700);
      } else if (snap.ph === 'move') {
        const mv = chooseMove(snap);
        if (!mv) { await sleep(800); }
        else {
          const page = pages[snap.t], flipped = snap.t === 2;
          if (mv.from === 0) { const [x, y] = pointXY(12, flipped); await page.mouse.click(x, y); }
          else { const [x, y] = pointXY(mv.from, flipped); await page.mouse.click(x, y); }
          await sleep(100);
          if (mv.to === 0 || mv.to === 25) await page.mouse.click(VX + (BW - TRAY / 2) * VS, VY + (snap.t === (flipped ? 2 : 1) ? BH * 0.75 : BH * 0.25) * VS);
          else { const [x, y] = pointXY(mv.to, flipped); await page.mouse.click(x, y); }
          actions++;
          if (actions % 40 === 0) console.log(label, 'actions', actions, 'n', snap.n, 'mc', snap.mc, 'turn', snap.t, 'off', JSON.stringify(snap.off));
          const t0 = Date.now();
          while (Date.now() - t0 < 8000) {
            const s2 = await latestSnap();
            if (s2 && (s2.mc !== snap.mc || s2.ph !== snap.ph || s2.w || s2.mid !== snap.mid)) break;
            await sleep(250);
          }
          await sleep(150);
        }
      } else await sleep(700); // nomove / wait
      if (Date.now() - lastProgress > 40000) {
        await guest.screenshot({ path: 'backgammon-stuck-guest.png' }); await host.screenshot({ path: 'backgammon-stuck-host.png' });
        await show(label + ' STUCK'); console.log(label, 'snap', JSON.stringify(snap), 'actions', actions);
        return { ok: false, mid };
      }
    }
    await show(label + ' end-loop');
    return { ok: false, mid };
  }
  const s0 = await latestSnap();
  console.log('first snap keys', s0 && JSON.stringify(s0._keys), 'bIsArray', s0 && s0._bIsArray, 'hasU', s0 && s0._hasU, 'hasLm', s0 && s0._hasLm);
  const r1 = await playMatch('match1', null);
  console.log('match1', JSON.stringify(r1));
  let r2 = { ok: false };
  if (r1.ok) {
    await guest.click('#ov-primary'); await sleep(800);
    await host.click('#ov-primary'); await sleep(2500);
    await show('rematch');
    const s = await latestSnap();
    console.log('rematch snap mid', s && s.mid, 'oldMid', r1.mid);
    r2 = await playMatch('match2-rematch', s && s.mid !== r1.mid ? s.mid : null);
    console.log('match2', JSON.stringify(r2));
  }
  console.log('--- ERROR LOGS (' + logs.length + ') ---');
  logs.slice(0, 15).forEach(l => console.log(l));
  await browser.close(); server.close();
  process.exit(logs.length || !r1.ok || !r2.ok ? 2 : 0);
})().catch(e => { console.error('SCRIPT FAIL', e.message); logs.slice(0, 15).forEach(l => console.log(l)); process.exit(1); });
