'use strict';
/* ======================================================================
 *  Лабораторна робота №2 · Побудова чудових кривих · Варіант 1
 *  Листок Декарта   x³ + y³ = 3axy        Бейкал Михайло Олександрович
 *
 *  Параметричний запис (методичка, формула (8)):
 *        x = 3at / (1 + t³),   y = 3at² / (1 + t³),   t = tg φ
 *  Похідні виведено вручну (x′, y′, x″, y″ за t), чисельні методи —
 *  складена формула Сімпсона. Стиль — функціональний: невеликі чисті
 *  функції + один об'єкт стану; перемальовування викликає render().
 * ==================================================================== */

const PI = Math.PI;
const $ = id => document.getElementById(id);
const rad = d => d * PI / 180;
const deg = r => r * 180 / PI;

/* ------------------------------------------------ 1. модель кривої */
const A_DEFAULT = 2;
const den = t => 1 + t * t * t;
const P  = (t, a) => [3 * a * t / den(t), 3 * a * t * t / den(t)];
const dP = (t, a) => {                      // (x′, y′)
    const d2 = den(t) ** 2;
    return [3 * a * (1 - 2 * t ** 3) / d2, 3 * a * (2 * t - t ** 4) / d2];
};
const ddP = (t, a) => {                     // (x″, y″)
    const d3 = den(t) ** 3;
    return [-18 * a * t * t * (2 - t ** 3) / d3, 6 * a * (1 - 7 * t ** 3 + t ** 6) / d3];
};
const speed = (t, a) => Math.hypot(...dP(t, a));
const cross = (t, a) => { const [x1, y1] = dP(t, a), [x2, y2] = ddP(t, a); return x1 * y2 - y1 * x2; };   // x′y″ − y′x″
const curvature = (t, a) => cross(t, a) / speed(t, a) ** 3;
const radiusOfCurvature = (t, a) => 1 / Math.abs(curvature(t, a));

/* область визначення за φ = arctg t: гілка t < −1 і гілка t > −1 (t = −1 — полюс) */
const EPS = 1e-7;
const PHI_INTERVALS = [[-PI / 2 + EPS, -PI / 4 - EPS], [-PI / 4 + EPS, PI / 2 - EPS]];

/* --------------------------------------------- 2. чисельні методи */
function simpson(f, lo, hi, n = 4000) {
    if (n % 2) n++;
    const h = (hi - lo) / n;
    let s = f(lo) + f(hi);
    for (let i = 1; i < n; i++) s += f(lo + i * h) * (i % 2 ? 4 : 2);
    return s * h / 3;
}
/** ∫ g(t) dt по t∈[t1; t2] (t2 може бути ∞) через підстановку t = tg φ — тоді проміжок скінченний */
function integrateT(g, t1, t2) {
    if (t1 < -1 && t2 > -1) return NaN;                       // інтервал містить полюс
    const p1 = Math.atan(t1), p2 = Math.atan(t2);
    const eps = Number.isFinite(t2) ? 0 : 1e-9;
    return simpson(p => { const t = Math.tan(p), s = g(t); return s * (1 + t * t); }, p1, p2 - eps, 8000);
}
const arcLength = (t1, t2, a) => integrateT(t => speed(t, a), t1, t2);
const loopArea = a => integrateT(t => { const [x, y] = P(t, a), [dx, dy] = dP(t, a); return 0.5 * (x * dy - y * dx); }, 0, Infinity);

/** знаки x′y″−y′x″ вздовж кривої: пошук коренів методом поділу навпіл */
function inflectionParams(a) {
    const roots = [];
    for (const [p0, p1] of PHI_INTERVALS) {
        const n = 4000; let prevP = p0 + 1e-3, prevF = cross(Math.tan(prevP), a);
        for (let i = 1; i <= n; i++) {
            const p = p0 + 1e-3 + (p1 - p0 - 2e-3) * i / n, f = cross(Math.tan(p), a);
            if (Number.isFinite(f) && Number.isFinite(prevF) && f * prevF < 0) {
                let lo = prevP, hi = p;
                for (let k = 0; k < 60; k++) { const m = (lo + hi) / 2; (cross(Math.tan(lo), a) * cross(Math.tan(m), a) <= 0) ? hi = m : lo = m; }
                roots.push(Math.tan((lo + hi) / 2));
            }
            prevP = p; prevF = f;
        }
    }
    return roots;
}

/* ---------------------------------------- 3. матриці зсуву й обертання */
const mul3 = (A, B) => A.map(r => [0, 1, 2].map(j => r[0] * B[0][j] + r[1] * B[1][j] + r[2] * B[2][j]));
const mShift = (dx, dy) => [[1, 0, 0], [0, 1, 0], [dx, dy, 1]];
const mRot = (d, px, py) => {
    const c = Math.cos(rad(d)), s = Math.sin(rad(d));
    return [[c, s, 0], [-s, c, 0], [-px * (c - 1) + py * s, -px * s - py * (c - 1), 1]];
};
/** toTransform(p) з методички: P' = P·T */
const toTransform = (p, T) => [p[0] * T[0][0] + p[1] * T[1][0] + T[2][0], p[0] * T[0][1] + p[1] * T[1][1] + T[2][1]];
const rotateVec = (v, d) => { const c = Math.cos(rad(d)), s = Math.sin(rad(d)); return [v[0] * c - v[1] * s, v[0] * s + v[1] * c]; };

/* ---------------------------------------------------- 4. стан */
const S = {
    a: A_DEFAULT, sc: 38,
    shift: [0, 0], rot: { x: 0, y: 0, a: 0 },
    idx: 0, store: [],                       // контейнер ⟨φ, точка⟩
    show: { tan: true, nor: true, asy: true, circ: false, loop: true },
    anim: { on: false, dir: 1, acc: 0, last: 0 },
    calc: { t1: 0, t2: 3 }
};
// матриця діє на точку: спочатку зсув, потім обертання навколо (x, y) у світових координатах
const Tcur = () => mul3(mShift(S.shift[0], S.shift[1]), mRot(S.rot.a, S.rot.x, S.rot.y));

/* ------------------------------------------------- 5. малювання */
const cv = $('stage'), g = cv.getContext('2d');
let W = 800, H = 600, dpr = 1;
const origin = () => [W * 0.46, H * 0.56];
const toScr = p => { const o = origin(); return [o[0] + p[0] * S.sc, o[1] - p[1] * S.sc]; };
const fromScr = (x, y) => { const o = origin(); return [(x - o[0]) / S.sc, (o[1] - y) / S.sc]; };
const finite = q => Math.abs(q[0]) < 6e4 && Math.abs(q[1]) < 6e4;

function polyline(pts, close = false) {
    g.beginPath();
    let pen = false;
    for (const q of pts) {
        if (!q || !finite(q)) { pen = false; continue; }
        pen ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]); pen = true;
    }
    if (close) g.closePath();
}
function drawGrid() {
    const o = origin();
    g.lineWidth = 1; g.strokeStyle = '#17233d';
    g.beginPath();
    for (let i = Math.floor(-o[0] / S.sc); i <= (W - o[0]) / S.sc; i++) { g.moveTo(o[0] + i * S.sc, 0); g.lineTo(o[0] + i * S.sc, H); }
    for (let j = Math.floor(-(H - o[1]) / S.sc); j <= o[1] / S.sc; j++) { g.moveTo(0, o[1] - j * S.sc); g.lineTo(W, o[1] - j * S.sc); }
    g.stroke();
    // осі: X — червона, Y — зелена, як на рисунках методички
    g.lineWidth = 1.6;
    g.strokeStyle = '#ef4444'; g.beginPath(); g.moveTo(0, o[1]); g.lineTo(W, o[1]); g.stroke();
    g.strokeStyle = '#22c55e'; g.beginPath(); g.moveTo(o[0], 0); g.lineTo(o[0], H); g.stroke();
    g.fillStyle = '#6f84ab'; g.font = '10.5px Consolas, monospace';
    for (let i = Math.ceil(-o[0] / S.sc); i <= (W - o[0]) / S.sc; i++) if (i && i % 2 === 0) g.fillText(i, o[0] + i * S.sc - 4, o[1] + 14);
    for (let j = Math.ceil(-(H - o[1]) / S.sc); j <= o[1] / S.sc; j++) if (j && j % 2 === 0) g.fillText(j, o[0] + 6, o[1] - j * S.sc + 4);
    g.fillStyle = '#9fb3d9'; g.font = '12px Consolas, monospace';
    g.fillText('x', W - 14, o[1] - 8); g.fillText('y', o[0] + 8, 14);
}

function drawCurve(T) {
    g.lineWidth = 2.4; g.strokeStyle = '#e8eefc'; g.setLineDash([]);
    S.store = [];
    const N = 3000, STEP = 8;
    for (const [p0, p1] of PHI_INTERVALS) {
        const pts = [];
        for (let i = 0; i <= N; i++) {
            const u = i / N, phi = p0 + (p1 - p0) * (1 - Math.cos(PI * u)) / 2;
            const t = Math.tan(phi), w = P(t, S.a);
            pts.push(toScr(toTransform(w, T)));
            if (i % STEP === 0) S.store.push({ phi, t, w });
        }
        polyline(pts); g.stroke();
    }
    if (S.show.loop) {                         // заливка петлі t ∈ [0; ∞)
        const loop = [];
        for (let i = 0; i <= 400; i++) {
            const phi = (PI / 2 - 1e-9) * i / 400;
            loop.push(toScr(toTransform(P(Math.tan(phi), S.a), T)));
        }
        polyline(loop, true); g.fillStyle = 'rgba(56,189,248,.12)'; g.fill();
    }
}

function lineThrough(p, dir, T, half) {
    const a = toScr(toTransform([p[0] - dir[0] * half, p[1] - dir[1] * half], T));
    const b = toScr(toTransform([p[0] + dir[0] * half, p[1] + dir[1] * half], T));
    g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke();
}

function pointData() {
    const rec = S.store[Math.min(S.idx, S.store.length - 1)];
    if (!rec) return null;
    const t = rec.t, a = S.a;
    const [x, y] = rec.w, [dx, dy] = dP(t, a);
    const v = Math.hypot(dx, dy), k = curvature(t, a);
    return { t, phi: rec.phi, x, y, dx, dy, v, k, R: 1 / Math.abs(k), tau: [dx / v, dy / v], nu: [-dy / v, dx / v] };
}

function drawPointItems(T) {
    const m = pointData(); if (!m) return;
    const halfWorld = 200 / S.sc;                        // 200 px в обидва боки — симетрична дотична (рис. 16 методички)
    g.setLineDash([]);
    if (S.show.asy) {
        g.strokeStyle = '#ef7a85'; g.lineWidth = 1.4; g.setLineDash([8, 5]);
        lineThrough([-S.a / 2, -S.a / 2], [Math.SQRT1_2, -Math.SQRT1_2], T, 120);   // x + y + a = 0
        g.setLineDash([]);
    }
    const P0 = [m.x, m.y];
    if (S.show.tan) { g.strokeStyle = '#4ade80'; g.lineWidth = 1.6; lineThrough(P0, m.tau, T, halfWorld); }
    if (S.show.nor) { g.strokeStyle = '#38bdf8'; g.lineWidth = 1.6; lineThrough(P0, m.nu, T, halfWorld); }
    if (S.show.circ && Number.isFinite(m.R) && m.R < 400) {
        const sgn = Math.sign(m.k) || 1;
        const c = [m.x + sgn * m.nu[0] * m.R, m.y + sgn * m.nu[1] * m.R];
        const cs = toScr(toTransform(c, T));
        g.strokeStyle = '#fbbf24'; g.lineWidth = 1.2; g.setLineDash([4, 4]);
        g.beginPath(); g.arc(cs[0], cs[1], m.R * S.sc, 0, 2 * PI); g.stroke(); g.setLineDash([]);
        g.fillStyle = '#fbbf24'; g.beginPath(); g.arc(cs[0], cs[1], 2.5, 0, 7); g.fill();
    }
    const q = toScr(toTransform(P0, T));
    g.fillStyle = '#facc15'; g.strokeStyle = '#0b1220'; g.lineWidth = 2;
    g.beginPath(); g.arc(q[0], q[1], 5.5, 0, 7); g.fill(); g.stroke();
    g.fillStyle = '#facc15'; g.font = 'bold 13px sans-serif'; g.fillText('M', q[0] + 9, q[1] - 9);

    // центр обертання
    const c = toScr([S.rot.x, S.rot.y]);
    if (S.rot.a !== 0) {
        g.strokeStyle = '#fb7185'; g.lineWidth = 1.2;
        g.beginPath(); g.arc(c[0], c[1], 7, 0, 7); g.moveTo(c[0] - 11, c[1]); g.lineTo(c[0] + 11, c[1]); g.moveTo(c[0], c[1] - 11); g.lineTo(c[0], c[1] + 11); g.stroke();
    }
}

function render() {
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, W, H);
    drawGrid();
    const T = Tcur();
    drawCurve(T);
    S.idx = Math.min(S.idx, S.store.length - 1);
    $('pSlider').max = S.store.length - 1; $('pSlider').value = S.idx;
    drawPointItems(T);
    updateTexts(T);
}

/* ---------------------------------------------- 6. текстові звіти */
const f4 = v => Number.isFinite(v) ? (Math.round(v * 1e4) / 1e4).toString() : '∞';
const f5 = v => Number.isFinite(v) ? v.toFixed(5) : '∞';
function eqLine(p, d) {                       // y − y₀ = k (x − x₀)
    if (Math.abs(d[0]) < 1e-9) return `x = ${f4(p[0])}`;
    if (Math.abs(d[1]) < 1e-9) return `y = ${f4(p[1])}`;
    const k = d[1] / d[0];
    return `y = ${f4(p[1])} ${k < 0 ? '−' : '+'} ${f4(Math.abs(k))}·(x ${p[0] < 0 ? '+' : '−'} ${f4(Math.abs(p[0]))})`;
}
function updateTexts(T) {
    const m = pointData(); if (!m) return;
    const Mw = toTransform([m.x, m.y], T);
    const s = arcLength(0, m.t > 0 ? m.t : 0, S.a);
    $('pInfo').textContent = [
        `φ = ${deg(m.phi).toFixed(3)}°   t = tg φ = ${f4(m.t)}`,
        `M(кривої) = (${f4(m.x)}; ${f4(m.y)})`,
        `M(після перетворень) = (${f4(Mw[0])}; ${f4(Mw[1])})`,
        '',
        `Дотична:  ${eqLine([m.x, m.y], [m.dx, m.dy])}`,
        `Нормаль:  ${eqLine([m.x, m.y], [-m.dy, m.dx])}`,
        '',
        `Кривина k = ${f5(m.k)}`,
        `Радіус кривини R = ${f5(m.R)}`,
        m.t > 0 ? `Довжина дуги від O до M = ${f5(s)}` : 'M поза петлею (t ≤ 0)'
    ].join('\n');

    const infl = inflectionParams(S.a);
    const t1 = S.calc.t1, t2 = S.calc.t2;
    const L = arcLength(t1, t2, S.a), Lloop = arcLength(0, Infinity, S.a), Sl = loopArea(S.a);
    $('calc').textContent = [
        `Інтервал t ∈ [${f4(t1)}; ${Number.isFinite(t2) ? f4(t2) : '∞'}]`,
        `Довжина дуги L = ${Number.isNaN(L) ? 'інтервал містить полюс t = −1' : f5(L)}`,
        '',
        `Довжина петлі = ${f5(Lloop)}`,
        `Площа петлі (чисельно) = ${f5(Sl)}`,
        `Площа петлі 3a²/2 = ${f5(1.5 * S.a * S.a)}`,
        `Площа між гілками та`,
        `асимптотою = 3a²/2 = ${f5(1.5 * S.a * S.a)}`,
        '',
        `Асимптота: x + y + a = 0  →  y = −x − ${f4(S.a)}`,
        `Точки перегину: ${infl.length ? infl.map(t => `t = ${f4(t)}`).join(', ') : 'немає'}`,
        infl.length ? '' : `  x′y″ − y′x″ = 18a² / (1+t³)² > 0 усюди,`,
        infl.length ? '' : `  кривина не змінює знак`,
        `Радіус кривини у вершині петлі (t=1): R = ${f5(radiusOfCurvature(1, S.a))}`
    ].filter((x, i, arr) => x !== '' || arr[i - 1] !== '').join('\n');

    $('mInfo').textContent = 'Матриця T (рядки: x, y, 1):\n' + T.map(r => r.map(v => (Math.round(v * 1e3) / 1e3).toFixed(3).padStart(9)).join('')).join('\n');
}

/* ------------------------------------------- 7. анімація параметра */
function animTick(now) {
    if (!S.anim.on) return;
    const perSec = +$('aSpeed').value * 10;                     // кількість кроків за секунду
    S.anim.acc += (now - S.anim.last) * perSec / 1000; S.anim.last = now;
    const lo = +$('aMin').value, hi = +$('aMax').value;
    while (S.anim.acc >= 1) {
        S.anim.acc -= 1;
        S.a += S.anim.dir * 0.05;
        if (S.a >= hi) { S.a = hi; S.anim.dir = -1; }
        if (S.a <= lo) { S.a = lo; S.anim.dir = 1; }
    }
    S.a = Math.round(S.a * 100) / 100;
    $('a').value = S.a; $('aRange').value = S.a;
    render();
    requestAnimationFrame(animTick);
}

/* -------------------------------------------------- 8. інтерфейс */
const num = id => { const v = parseFloat($(id).value); return Number.isFinite(v) ? v : 0; };
const parseT = id => /inf|∞/i.test($(id).value) ? Infinity : num(id);

function setA(v) {
    S.a = Math.min(6, Math.max(0.5, v));
    $('a').value = S.a; $('aRange').value = S.a; render();
}
function pickNearest(t) {
    let best = 0, bestD = 1e9;
    S.store.forEach((r, i) => { const d = Math.abs(r.t - t); if (d < bestD) { bestD = d; best = i; } });
    S.idx = best;
}
function bind() {
    document.querySelectorAll('#tabs button').forEach(b => b.onclick = () => showTab(b.dataset.tab));
    $('a').oninput = () => setA(num('a'));
    $('aRange').oninput = () => setA(parseFloat($('aRange').value));
    $('scale').oninput = () => { S.sc = Math.max(10, num('scale')); render(); };
    $('btnDefault').onclick = () => { setA(A_DEFAULT); S.sc = 38; $('scale').value = 38; render(); };
    $('btnAnim').onclick = () => {
        S.anim.on = !S.anim.on;
        $('btnAnim').textContent = S.anim.on ? '■ Зупинити анімацію' : '▶ Запустити анімацію';
        if (S.anim.on) { S.anim.last = performance.now(); S.anim.acc = 0; requestAnimationFrame(animTick); }
    };
    for (const [id, key] of [['showTan', 'tan'], ['showNor', 'nor'], ['showAsy', 'asy'], ['showCirc', 'circ'], ['showLoop', 'loop']])
        $(id).onchange = e => { S.show[key] = e.target.checked; render(); };

    $('pSlider').oninput = () => { S.idx = +$('pSlider').value; render(); };
    $('pPrev').onclick = () => { S.idx = Math.max(0, S.idx - 1); render(); };
    $('pNext').onclick = () => { S.idx = Math.min(S.store.length - 1, S.idx + 1); render(); };
    cv.addEventListener('click', e => {
        const r = cv.getBoundingClientRect(), T = Tcur();
        const mx = e.clientX - r.left, my = e.clientY - r.top;
        let best = -1, bestD = 28;
        S.store.forEach((s, i) => {
            const q = toScr(toTransform(s.w, T)); const d = Math.hypot(q[0] - mx, q[1] - my);
            if (d < bestD) { bestD = d; best = i; }
        });
        if (best >= 0) { S.idx = best; render(); }
    });
    cv.addEventListener('wheel', e => {
        e.preventDefault();
        S.sc = Math.min(90, Math.max(10, S.sc + (e.deltaY < 0 ? 2 : -2))); $('scale').value = S.sc; render();
    }, { passive: false });

    const calcRead = () => { S.calc = { t1: parseT('t1'), t2: parseT('t2') }; render(); };
    $('t1').oninput = $('t2').oninput = calcRead;
    $('presetLoop').onclick = () => { $('t1').value = 0; $('t2').value = '∞'; calcRead(); };
    $('presetBr').onclick = () => { $('t1').value = 0; $('t2').value = 1; calcRead(); };

    const moveRead = () => {
        S.shift = [num('shx'), num('shy')]; S.rot = { x: num('rx'), y: num('ry'), a: num('ra') };
        $('raRange').value = S.rot.a; render();
    };
    for (const id of ['shx', 'shy', 'rx', 'ry', 'ra']) $(id).oninput = moveRead;
    $('raRange').oninput = () => { $('ra').value = $('raRange').value; moveRead(); };
    $('btnMoveReset').onclick = () => { for (const id of ['shx', 'shy', 'rx', 'ry', 'ra']) $(id).value = 0; moveRead(); };
    window.addEventListener('resize', fit);
}
function showTab(name) {
    document.querySelectorAll('#tabs button').forEach(b => b.classList.toggle('on', b.dataset.tab === name));
    document.querySelectorAll('.pane').forEach(p => p.hidden = p.id !== 'pane-' + name);
}
function fit() {
    const r = $('stageBox').getBoundingClientRect();
    dpr = window.devicePixelRatio || 1; W = r.width; H = r.height;
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    render();
}

/* початковий стан з адресного рядка (?s={json}) — для знімків екрана */
function applyQuery() {
    const q = new URLSearchParams(location.search).get('s'); if (!q) return;
    try {
        const s = JSON.parse(q);
        if (s.a) { S.a = s.a; $('a').value = s.a; $('aRange').value = s.a; }
        if (s.shift) { S.shift = s.shift; $('shx').value = s.shift[0]; $('shy').value = s.shift[1]; }
        if (s.rot) { Object.assign(S.rot, s.rot); $('rx').value = S.rot.x; $('ry').value = S.rot.y; $('ra').value = S.rot.a; $('raRange').value = S.rot.a; }
        if (s.show) Object.assign(S.show, s.show);
        if (s.tab) showTab(s.tab);
        if (s.anim) setTimeout(() => $('btnAnim').click(), 0);
        S.tOnStart = s.t;
    } catch (e) { /* ignore */ }
}

bind(); applyQuery(); fit();
pickNearest(S.tOnStart !== undefined ? S.tOnStart : 1.2);
render();
