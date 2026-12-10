'use strict';
/* ======================================================================
 *  Лабораторна робота №7 · Фрактали · Варіант 1 — IFS-фрактал «Корал».
 *                                                Бейкал Михайло Олександрович
 *
 *  Система ітерованих функцій (IFS) — набір стискаючих афінних
 *  перетворень площини  w_i(x, y) = (a·x + b·y + e,  c·x + d·y + f)
 *  з імовірностями p_i.  Атрактор A — єдина компактна множина, для якої
 *  A = w_1(A) ∪ w_2(A) ∪ … ∪ w_n(A)  (оператор Хатчінсона).
 *
 *  Побудова двома способами:
 *   1) «гра в хаос» — точка (x, y) на кожному кроці переходить у w_k(x, y),
 *      де k вибирається випадково з імовірністю p_k; перші точки
 *      пропускаються, решта лягає на атрактор. Кожне попадання у піксель
 *      накопичується, яскравість = log(1 + попадань) — видно розподіл міри;
 *   2) детермінований алгоритм — початкова фігура F₀ переходить у
 *      F_{n+1} = ∪ w_i(F_n); на етапі n маємо Nⁿ афінних копій фігури.
 *  Стиль — функціональний (як у лаб. 1–6): чисті функції + об'єкт стану S.
 * ==================================================================== */

const $ = id => document.getElementById(id);
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const num = (id, def = 0) => { const v = parseFloat($(id).value); return Number.isFinite(v) ? v : def; };
const fx = (v, d = 3) => (Math.abs(v) < 0.5 * 10 ** -d ? 0 : v).toFixed(d);
const hex = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16));

/* ------------------------------------------ 1. афінні перетворення */
const wApply = (w, x, y) => [w[0] * x + w[1] * y + w[4], w[2] * x + w[3] * y + w[5]];
const det = w => w[0] * w[3] - w[1] * w[2];
/* нерухома точка: (I − A)·X = t  */
function fixedPoint(w) {
    const A = 1 - w[0], B = -w[1], C = -w[2], D = 1 - w[3], dd = A * D - B * C;
    if (Math.abs(dd) < 1e-12) return null;
    return [(w[4] * D - B * w[5]) / dd, (A * w[5] - C * w[4]) / dd];
}
/* сингулярні числа матриці 2×2 → коефіцієнт стиснення (σ_max < 1) */
function sigmas(w) {
    const [a, b, c, d] = w, s1 = a * a + b * b + c * c + d * d, s2 = Math.sqrt((a * a + b * b - c * c - d * d) ** 2 + 4 * (a * c + b * d) ** 2);
    return [Math.sqrt((s1 + s2) / 2), Math.sqrt(Math.max(0, (s1 - s2) / 2))];
}
/* кумулятивні ймовірності для вибору перетворення */
function cumulative(ifs) {
    const s = ifs.reduce((t, w) => t + Math.max(0, w[6]), 0) || 1;
    let acc = 0;
    return ifs.map(w => (acc += Math.max(0, w[6]) / s));
}
/* відтворюваний генератор (mulberry32) — однаковий фрактал при однаковому seed */
function rng(seed) {
    let t = seed >>> 0;
    return () => { t += 0x6D2B79F5; let r = Math.imul(t ^ (t >>> 15), 1 | t); r ^= r + Math.imul(r ^ (r >>> 7), 61 | r); return ((r ^ (r >>> 14)) >>> 0) / 4294967296; };
}
/* межі атрактора за короткою грою в хаос */
function bounds(ifs, n = 30000) {
    const cum = cumulative(ifs), R = rng(7);
    let x = 0, y = 0, x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
    for (let i = 0; i < n; i++) {
        const r = R(); let k = 0; while (k < cum.length - 1 && r > cum[k]) k++;
        [x, y] = wApply(ifs[k], x, y);
        if (i < 30) continue;
        if (!Number.isFinite(x) || Math.abs(x) > 1e6) return [-1, -1, 1, 1];
        x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y);
    }
    return [x0, y0, x1, y1];
}

/* ------------------------------------------ 2. стан */
const S = {
    ifs: CORAL.map(r => r.slice()),
    method: 'chaos',
    N: 600000, skip: 20, seed: 1, color: 'heat', dot: 1,
    depth: 5, shape: 'box', dfill: true,
    view: { sc: 40, xc: 0, yc: 6 },
    show: { grid: true, fix: true, col: true },
    anim: { on: false, mode: 'grow', t: 0, frames: 0 },
    drag: null, box: [-1, -1, 1, 1],
};
const cv = $('stage'), g = cv.getContext('2d');
let W = 0, H = 0, dpr = 1;
const toScr = (x, y) => [W / 2 + (x - S.view.xc) * S.view.sc * dpr, H / 2 - (y - S.view.yc) * S.view.sc * dpr];
const toWorld = (px, py) => [S.view.xc + (px - W / 2) / (S.view.sc * dpr), S.view.yc - (py - H / 2) / (S.view.sc * dpr)];

function setSize() {
    dpr = window.devicePixelRatio || 1;
    const r = cv.getBoundingClientRect();
    W = cv.width = Math.max(1, Math.round(r.width * dpr)); H = cv.height = Math.max(1, Math.round(r.height * dpr));
}
function resize() { setSize(); draw(); }
function fit() {
    S.box = bounds(S.ifs);
    const [x0, y0, x1, y1] = S.box, r = cv.getBoundingClientRect();
    S.view.xc = (x0 + x1) / 2; S.view.yc = (y0 + y1) / 2;
    S.view.sc = 0.86 * Math.min(r.width / Math.max(1e-6, x1 - x0), r.height / Math.max(1e-6, y1 - y0));
}

/* ------------------------------------------ 3. гра в хаос (інкрементний накопичувач) */
const G = { cnt: null, rgb: null, x: 0, y: 0, i: 0, R: null, prev: 0, max: 0 };
function chaosReset() {
    G.cnt = new Float32Array(W * H); G.rgb = S.color === 'map' || S.color === 'prev' ? new Float32Array(W * H * 3) : null;
    G.x = 0; G.y = 0; G.i = 0; G.R = rng(S.seed); G.prev = 0; G.max = 0;
}
function chaosRun(n) {
    const cum = cumulative(S.ifs), ifs = S.ifs, cols = ifs.map((_, k) => hex(MAP_COLORS[k % MAP_COLORS.length]));
    const k1 = S.view.sc * dpr, ox = W / 2 - S.view.xc * k1, oy = H / 2 + S.view.yc * k1, big = S.dot === 2;
    let { x, y, prev } = G; const end = Math.min(S.N + S.skip, G.i + n);
    for (; G.i < end; G.i++) {
        const r = G.R(); let k = 0; while (k < cum.length - 1 && r > cum[k]) k++;
        const w = ifs[k], nx = w[0] * x + w[1] * y + w[4]; y = w[2] * x + w[3] * y + w[5]; x = nx;
        if (G.i >= S.skip) {
            const px = (ox + x * k1) | 0, py = (oy - y * k1) | 0;
            const hit = (qx, qy) => {
                if (qx < 0 || qy < 0 || qx >= W || qy >= H) return;
                const id = qy * W + qx, c = ++G.cnt[id];
                if (c > G.max) G.max = c;
                if (G.rgb) { const cc = cols[S.color === 'map' ? k : prev]; G.rgb[id * 3] += cc[0]; G.rgb[id * 3 + 1] += cc[1]; G.rgb[id * 3 + 2] += cc[2]; }
            };
            hit(px, py); if (big) { hit(px + 1, py); hit(px, py + 1); hit(px + 1, py + 1); }
        }
        prev = k;
    }
    Object.assign(G, { x, y, prev });
}
function heatColor(t) {
    const s = clamp(t, 0, 1) * (HEAT.length - 1), i = Math.min(HEAT.length - 2, s | 0), f = s - i, a = HEAT[i], b = HEAT[i + 1];
    return [a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f];
}
function chaosBlit() {
    const img = g.createImageData(W, H), D = img.data, L = Math.log(1 + G.max || 2), bg = [11, 18, 32];
    for (let id = 0, n = W * H; id < n; id++) {
        const c = G.cnt[id], o = id * 4;
        if (!c) { D[o] = bg[0]; D[o + 1] = bg[1]; D[o + 2] = bg[2]; D[o + 3] = 255; continue; }
        const t = Math.log(1 + c) / L;
        let col;
        if (S.color === 'heat') col = heatColor(0.12 + 0.88 * Math.pow(t, 0.8));
        else if (S.color === 'mono') col = [bg[0] + (245 - bg[0]) * (0.35 + 0.65 * t), bg[1] + (130 - bg[1]) * (0.35 + 0.65 * t), bg[2] + (110 - bg[2]) * (0.35 + 0.65 * t)];
        else { const m = 0.45 + 0.55 * t; col = [G.rgb[id * 3] / c * m, G.rgb[id * 3 + 1] / c * m, G.rgb[id * 3 + 2] / c * m]; }
        D[o] = col[0]; D[o + 1] = col[1]; D[o + 2] = col[2]; D[o + 3] = 255;
    }
    g.putImageData(img, 0, 0);
}

/* ------------------------------------------ 4. детермінований алгоритм */
function startShape() {
    if (S.shape === 'square') return [[0, 0], [10, 0], [10, 10], [0, 10]];
    if (S.shape === 'tri') return [[-5, 0], [5, 0], [0, 9]];
    const [x0, y0, x1, y1] = S.box;
    return [[x0, y0], [x1, y0], [x1, y1], [x0, y1]];
}
/* F_n = ∪ w_i(F_{n−1});  branch — номер першого перетворення (для кольору) */
function hutchinson(n) {
    let F = [{ p: startShape(), br: -1 }];
    for (let s = 0; s < n; s++) {
        const nxt = [];
        for (const f of F) S.ifs.forEach((w, k) => nxt.push({ p: f.p.map(([x, y]) => wApply(w, x, y)), br: f.br < 0 ? k : f.br }));
        F = nxt;
    }
    return F;
}
function drawDet() {
    g.fillStyle = '#0b1220'; g.fillRect(0, 0, W, H);
    const F = hutchinson(S.depth), alpha = clamp(1.6 / Math.sqrt(F.length), 0.05, 0.55);
    g.lineWidth = Math.max(0.5, dpr * (S.depth > 6 ? 0.5 : 1));
    for (const f of F) {
        g.beginPath(); f.p.forEach(([x, y], i) => { const [px, py] = toScr(x, y); i ? g.lineTo(px, py) : g.moveTo(px, py); }); g.closePath();
        const col = f.br < 0 ? '#38bdf8' : MAP_COLORS[f.br % MAP_COLORS.length];
        if (S.dfill) { g.globalAlpha = Math.max(alpha, 0.3); g.fillStyle = col; g.fill(); }
        g.globalAlpha = S.depth > 6 ? 0.35 : 0.9; g.strokeStyle = col; g.stroke(); g.globalAlpha = 1;
    }
    return F.length;
}

/* ------------------------------------------ 5. сітка, нерухомі точки, колаж */
function niceStep(px) { const raw = 70 / px, p = 10 ** Math.floor(Math.log10(raw)), m = raw / p; return p * (m < 2 ? 2 : m < 5 ? 5 : 10); }
function drawGrid() {
    const st = niceStep(S.view.sc), [x0, y1] = toWorld(0, 0), [x1, y0] = toWorld(W, H);
    g.lineWidth = 1; g.font = `${11 * dpr}px Consolas, monospace`;
    for (let x = Math.ceil(x0 / st) * st; x <= x1; x += st) {
        const [px] = toScr(x, 0); g.strokeStyle = Math.abs(x) < st / 2 ? 'rgba(141,160,196,.55)' : 'rgba(34,48,77,.55)';
        g.beginPath(); g.moveTo(px, 0); g.lineTo(px, H); g.stroke();
        g.fillStyle = '#5d6f93'; g.fillText(+x.toFixed(6), px + 3 * dpr, H - 26 * dpr);
    }
    for (let y = Math.ceil(y0 / st) * st; y <= y1; y += st) {
        const [, py] = toScr(0, y); g.strokeStyle = Math.abs(y) < st / 2 ? 'rgba(141,160,196,.55)' : 'rgba(34,48,77,.55)';
        g.beginPath(); g.moveTo(0, py); g.lineTo(W, py); g.stroke();
        g.fillStyle = '#5d6f93'; g.fillText(+y.toFixed(6), W - 46 * dpr, py - 3 * dpr);
    }
}
function drawFixed() {
    g.font = `bold ${12 * dpr}px Consolas, monospace`;
    S.ifs.forEach((w, k) => {
        const p = fixedPoint(w); if (!p) return;
        const [px, py] = toScr(p[0], p[1]), col = MAP_COLORS[k % MAP_COLORS.length];
        g.strokeStyle = '#0b1220'; g.lineWidth = 3 * dpr; g.fillStyle = col;
        g.beginPath(); g.arc(px, py, 5 * dpr, 0, 7); g.stroke(); g.fill();
        g.lineWidth = 3 * dpr; g.strokeText(`x*${k + 1}`, px + 8 * dpr, py - 6 * dpr); g.fillText(`x*${k + 1}`, px + 8 * dpr, py - 6 * dpr);
    });
}
function drawCollage() {
    const c = $('vCol'), x = c.getContext('2d'), w = c.width, h = c.height;
    x.fillStyle = '#0b1220'; x.fillRect(0, 0, w, h);
    const [x0, y0, x1, y1] = S.box, k = 0.84 * Math.min(w / (x1 - x0 || 1), h / (y1 - y0 || 1));
    const P = (X, Y) => [w / 2 + (X - (x0 + x1) / 2) * k, h / 2 - (Y - (y0 + y1) / 2) * k];
    const cum = cumulative(S.ifs), R = rng(3); let X = 0, Y = 0;
    x.fillStyle = 'rgba(219,228,245,.35)';
    for (let i = 0; i < 9000; i++) {
        const r = R(); let j = 0; while (j < cum.length - 1 && r > cum[j]) j++;
        [X, Y] = wApply(S.ifs[j], X, Y); if (i > 20) { const [px, py] = P(X, Y); x.fillRect(px, py, 1, 1); }
    }
    const box = [[x0, y0], [x1, y0], [x1, y1], [x0, y1]];
    x.setLineDash([3, 3]); x.strokeStyle = '#8da0c4'; x.lineWidth = 1;
    x.beginPath(); box.forEach((q, i) => { const [px, py] = P(...q); i ? x.lineTo(px, py) : x.moveTo(px, py); }); x.closePath(); x.stroke(); x.setLineDash([]);
    S.ifs.forEach((wf, j) => {
        const col = MAP_COLORS[j % MAP_COLORS.length], img = box.map(([a, b]) => P(...wApply(wf, a, b)));
        x.beginPath(); img.forEach(([px, py], i) => i ? x.lineTo(px, py) : x.moveTo(px, py)); x.closePath();
        x.globalAlpha = 0.18; x.fillStyle = col; x.fill(); x.globalAlpha = 1; x.strokeStyle = col; x.lineWidth = 1.5; x.stroke();
        /* кут (x0, y0) — щоб було видно орієнтацію образу (віддзеркалення) */
        x.fillStyle = col; x.beginPath(); x.arc(img[0][0], img[0][1], 2.6, 0, 7); x.fill();
        const cx = img.reduce((s, q) => s + q[0], 0) / 4, cy = img.reduce((s, q) => s + q[1], 0) / 4;
        x.font = 'bold 11px Consolas, monospace'; x.fillText('w' + (j + 1), cx - 8, cy + 4);
    });
}

/* ------------------------------------------ 6. головне малювання */
let lastInfo = '';
function draw(progressive = false) {
    if (!W) return;
    const t0 = performance.now();
    if (S.method === 'chaos') {
        if (!progressive) { chaosReset(); chaosRun(S.N + S.skip); }
        chaosBlit();
        lastInfo = `гра в хаос: ${Math.max(0, G.i - S.skip).toLocaleString('uk')} точок`;
    } else {
        const n = drawDet();
        lastInfo = `етап n = ${S.depth}: ${n.toLocaleString('uk')} копій фігури`;
    }
    if (S.show.grid) drawGrid();
    if (S.show.fix) drawFixed();
    $('insets').hidden = !S.show.col;
    if (S.show.col) drawCollage();
    $('status').textContent = `${lastInfo} · ${(performance.now() - t0).toFixed(0)} мс · масштаб ${S.view.sc.toFixed(1)} пкс/од.`;
    report();
}

/* ------------------------------------------ 7. панелі */
function buildTable() {
    /* таблиця транспонована: рядки — коефіцієнти a…p, стовпці — перетворення w1…wn */
    const names = ['a', 'b', 'c', 'd', 'e', 'f', 'p'];
    $('ifsHead').innerHTML = '<th></th>' + S.ifs.map((_, i) => `<th style="color:${MAP_COLORS[i % MAP_COLORS.length]}">w${i + 1}</th>`).join('');
    $('ifsBody').innerHTML = names.map((nm, j) => `<tr><td>${nm}</td>${S.ifs.map((w, i) => `<td><input type="number" step="${j === 6 ? 0.01 : 0.001}" data-i="${i}" data-j="${j}" value="${+w[j].toFixed(6)}"></td>`).join('')}</tr>`).join('');
    $('ifsBody').querySelectorAll('input').forEach(inp => inp.oninput = () => {
        const v = parseFloat(inp.value); if (!Number.isFinite(v)) return;
        S.ifs[+inp.dataset.i][+inp.dataset.j] = v; S.box = bounds(S.ifs); draw();
    });
}
function report() {
    const sp = S.ifs.reduce((s, w) => s + w[6], 0);
    $('mapInfo').textContent = S.ifs.map((w, i) => {
        const fp = fixedPoint(w), [s1, s2] = sigmas(w);
        return `w${i + 1}: det A = ${fx(det(w), 4)}${det(w) < 0 ? ' (дзеркальне)' : ''}\n    σ = ${fx(s1)} / ${fx(s2)}  ${s1 < 1 ? 'стискаюче ✓' : 'НЕ стискаюче!'}\n    x* = (${fp ? fx(fp[0]) + '; ' + fx(fp[1]) : '—'})`;
    }).join('\n') + `\nΣp = ${fx(sp, 4)}${Math.abs(sp - 1) > 1e-3 ? '  (буде нормовано)' : ''}`;
    const [x0, y0, x1, y1] = S.box;
    $('bInfo').textContent = `${lastInfo}\nатрактор: x ∈ [${fx(x0)}; ${fx(x1)}]\n          y ∈ [${fx(y0)}; ${fx(y1)}]\nпопадань у найяскравіший піксель: ${S.method === 'chaos' ? G.max : '—'}`;
    $('vInfo').textContent = `центр (${fx(S.view.xc)}; ${fx(S.view.yc)})\nмасштаб ${S.view.sc.toFixed(2)} пкс на одиницю`;
    $('aInfo').textContent = `кадр ${S.anim.frames}\n${lastInfo}`;
}
function syncAll() {
    $('method').value = S.method; $('bN').value = S.N; $('bNr').value = Math.log10(S.N); $('bSkip').value = S.skip; $('bSeed').value = S.seed;
    $('bColor').value = S.color; $('bDot').value = S.dot; $('dN').value = $('dNr').value = S.depth; $('dShape').value = S.shape; $('dFill').checked = S.dfill;
    $('vSc').value = S.view.sc.toFixed(2); $('vX').value = fx(S.view.xc); $('vY').value = fx(S.view.yc);
    $('vGrid').checked = S.show.grid; $('vFix').checked = S.show.fix; $('vColShow').checked = S.show.col;
    $('aMode').value = S.anim.mode;
    $('pal').innerHTML = S.color === 'heat' ? HEAT.map(c => `<i style="background:rgb(${c})"></i>`).join('')
        : S.ifs.map((_, k) => `<i style="background:${MAP_COLORS[k % MAP_COLORS.length]}"></i>`).join('');
}

/* ------------------------------------------ 8. анімація */
function animStep() {
    const A = S.anim, sp = num('aSpeed', 4), nmax = clamp(Math.round(num('aMax', 8)), 1, 10);
    A.frames++;
    if (A.mode === 'grow') {
        if (S.method !== 'chaos') { S.method = 'chaos'; $('method').value = 'chaos'; }
        if (A.frames === 1 || G.i >= S.N + S.skip) { if (A.frames > 1 && !$('aLoop').checked) return false; chaosReset(); }
        chaosRun(Math.ceil(S.N * sp / 400)); draw(true); return true;
    }
    if (A.mode === 'stages') {
        S.method = 'det'; $('method').value = 'det';
        const per = Math.round(60 / sp);
        if (A.frames % per === 1 || per === 1) { S.depth = S.depth >= nmax ? ($('aLoop').checked ? 0 : nmax) : S.depth + 1; syncAll(); draw(); }
        return $('aLoop').checked || S.depth < nmax;
    }
    /* morph: зсуви e, f ростуть від 0 до заданих — «гілки» коралу розходяться */
    if (!A.base) A.base = S.ifs.map(w => w.slice());
    const t = 0.5 - 0.5 * Math.cos(A.frames * sp * 0.006);
    S.ifs = A.base.map(w => [w[0], w[1], w[2], w[3], w[4] * t, w[5] * t, w[6]]);
    S.N = Math.min(S.N, 200000); draw(); return true;
}
function loop() { if (!S.anim.on) return; if (!animStep()) { toggleAnim(false); return; } requestAnimationFrame(loop); }
function toggleAnim(on = !S.anim.on) {
    const A = S.anim;
    if (!on && A.base) { S.ifs = A.base; A.base = null; S.box = bounds(S.ifs); buildTable(); draw(); }
    A.on = on; A.mode = $('aMode').value; if (on) A.frames = 0;
    $('btnAnim').innerHTML = on ? '■ Зупинити <kbd>Space</kbd>' : '▶ Запустити анімацію <kbd>Space</kbd>';
    if (on) requestAnimationFrame(loop);
}

/* ------------------------------------------ 9. події */
const pair = (a, b, f) => { $(a).oninput = () => { $(b).value = $(a).value; f(+$(a).value); draw(); }; $(b).oninput = () => { $(a).value = $(b).value; f(+$(b).value); draw(); }; };
$('bN').onchange = () => { S.N = clamp(Math.round(num('bN', 1e5)), 1000, 5e6); $('bNr').value = Math.log10(S.N); draw(); };
$('bNr').oninput = () => { S.N = Math.round(10 ** num('bNr') / 1000) * 1000; $('bN').value = S.N; draw(); };
$('bSkip').onchange = () => { S.skip = clamp(Math.round(num('bSkip', 20)), 0, 1000); draw(); };
$('bSeed').onchange = () => { S.seed = Math.round(num('bSeed', 1)); draw(); };
$('bColor').onchange = () => { S.color = $('bColor').value; syncAll(); draw(); };
$('bDot').onchange = () => { S.dot = +$('bDot').value; draw(); };
$('method').onchange = () => { S.method = $('method').value; draw(); };
pair('dN', 'dNr', v => { S.depth = clamp(Math.round(v), 0, 10); S.method = 'det'; $('method').value = 'det'; });
$('dShape').onchange = () => { S.shape = $('dShape').value; draw(); };
$('dFill').onchange = () => { S.dfill = $('dFill').checked; draw(); };
$('vGrid').onchange = () => { S.show.grid = $('vGrid').checked; draw(); };
$('vFix').onchange = () => { S.show.fix = $('vFix').checked; draw(); };
$('vColShow').onchange = () => { S.show.col = $('vColShow').checked; draw(); };
['vSc', 'vX', 'vY'].forEach(id => $(id).onchange = () => { S.view.sc = Math.max(0.5, num('vSc', 40)); S.view.xc = num('vX'); S.view.yc = num('vY'); draw(); });
$('btnFit').onclick = () => { fit(); syncAll(); draw(); };
$('btnZoom').onclick = () => {
    /* образ габариту під w1 — найбільша гілка */
    const [x0, y0, x1, y1] = S.box, P = [[x0, y0], [x1, y0], [x1, y1], [x0, y1]].map(([a, b]) => wApply(S.ifs[0], a, b));
    const xs = P.map(p => p[0]), ys = P.map(p => p[1]), r = cv.getBoundingClientRect();
    S.view.xc = (Math.min(...xs) + Math.max(...xs)) / 2; S.view.yc = (Math.min(...ys) + Math.max(...ys)) / 2;
    S.view.sc = 0.9 * Math.min(r.width / (Math.max(...xs) - Math.min(...xs)), r.height / (Math.max(...ys) - Math.min(...ys)));
    syncAll(); draw();
};
$('btnAdd').onclick = () => { S.ifs.push([0.3, 0, 0, 0.3, 0, 0, 0.1]); S.box = bounds(S.ifs); buildTable(); syncAll(); draw(); };
$('btnDel').onclick = () => { if (S.ifs.length > 1) S.ifs.pop(); S.box = bounds(S.ifs); buildTable(); syncAll(); draw(); };
$('btnDet').onclick = () => { const d = S.ifs.map(w => Math.max(0.01, Math.abs(det(w)))), s = d.reduce((a, b) => a + b); S.ifs.forEach((w, i) => w[6] = +(d[i] / s).toFixed(4)); buildTable(); draw(); };
$('btnNorm').onclick = () => { const s = S.ifs.reduce((a, w) => a + Math.max(0, w[6]), 0) || 1; S.ifs.forEach(w => w[6] = +(Math.max(0, w[6]) / s).toFixed(6)); buildTable(); draw(); };
$('btnVar').onclick = () => { S.ifs = CORAL.map(r => r.slice()); buildTable(); fit(); syncAll(); draw(); };
$('btnAnim').onclick = () => toggleAnim();

document.querySelectorAll('#tabs button').forEach(b => b.onclick = () => selectTab(b.dataset.tab));
function selectTab(t) {
    document.querySelectorAll('#tabs button').forEach(x => x.classList.toggle('on', x.dataset.tab === t));
    document.querySelectorAll('.pane').forEach(p => p.hidden = p.id !== 'pane-' + t);
}

cv.addEventListener('pointerdown', e => { S.drag = { x: e.clientX, y: e.clientY }; cv.setPointerCapture(e.pointerId); cv.classList.add('grab'); });
cv.addEventListener('pointermove', e => {
    const r = cv.getBoundingClientRect(), [wx, wy] = toWorld((e.clientX - r.left) * dpr, (e.clientY - r.top) * dpr);
    if (!S.drag) { $('status').textContent = `${lastInfo} · курсор (${fx(wx, 2)}; ${fx(wy, 2)})`; return; }
    S.view.xc -= (e.clientX - S.drag.x) / S.view.sc; S.view.yc += (e.clientY - S.drag.y) / S.view.sc;
    S.drag.x = e.clientX; S.drag.y = e.clientY; syncAll(); draw();
});
cv.addEventListener('pointerup', () => { S.drag = null; cv.classList.remove('grab'); });
cv.addEventListener('dblclick', () => { fit(); syncAll(); draw(); });
cv.addEventListener('wheel', e => {
    e.preventDefault();
    const r = cv.getBoundingClientRect(), [wx, wy] = toWorld((e.clientX - r.left) * dpr, (e.clientY - r.top) * dpr), k = Math.exp(-e.deltaY * 0.0015);
    S.view.sc *= k; S.view.xc = wx + (S.view.xc - wx) / k; S.view.yc = wy + (S.view.yc - wy) / k;
    syncAll(); draw();
}, { passive: false });
window.addEventListener('keydown', e => {
    if (e.target.tagName === 'INPUT' || e.target.tagName === 'SELECT') return;
    if (e.code === 'Space') { e.preventDefault(); toggleAnim(); }
});
window.addEventListener('resize', resize);

/* ?s={...} — відтворюваний стан для знімків екрана */
function fromQuery() {
    const q = new URLSearchParams(location.search).get('s');
    if (!q) return;
    try {
        const o = JSON.parse(q);
        for (const k of ['method', 'N', 'skip', 'seed', 'color', 'dot', 'depth', 'shape', 'dfill']) if (k in o) S[k] = o[k];
        if (o.ifs) S.ifs = o.ifs;
        if (o.show) Object.assign(S.show, o.show);
        S.box = bounds(S.ifs);
        if (o.fit !== false) fit();
        if (o.view) Object.assign(S.view, o.view);
        if (o.zoomW1) $('btnZoom').onclick();
        if (o.anim) {
            for (const [id, v] of Object.entries(o.anim)) if ($(id)) $(id).value = v;
            S.anim.mode = $('aMode').value;
            for (let i = 0; i < (o.anim.frames || 0); i++) animStep();
            if (S.anim.base) { /* кадр морфінгу лишається видимим */ }
        }
        if (o.tab) selectTab(o.tab);
    } catch (err) { console.warn('bad ?s=', err); }
}
buildTable(); setSize();
S.box = bounds(S.ifs); fit();
fromQuery(); syncAll(); buildTable();
if (!S.anim.frames) draw();
