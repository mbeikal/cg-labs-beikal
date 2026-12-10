'use strict';
/* ======================================================================
 *  Лабораторна робота №1 · Лінійні перетворення · Варіант 1
 *  Бейкал Михайло Олександрович
 *
 *  Архітектура: чисті функції + один об'єкт стану.
 *  Деталь = ланцюг названих вершин (A…P, як на кресленні) + кола.
 *  Перетворення деталі накопичуються у СТЕКУ операцій; матриця деталі —
 *  добуток матриць операцій. Система координат (звичайна / афінна /
 *  проективна) задається окремою матрицею. Весь математичний апарат
 *  (рядковий вектор [x y 1]·T, ділення на w) написаний власноруч.
 * ==================================================================== */

const CELL = 10;               // одна поділка сітки = 10 мм = 1 см
const GX = 22, GY = 15;        // кількість поділок осей X / Y
const VIEW0 = { x: 56, y: 46 };// положення початку координат на екрані (px, Y вгору)
const W_EPS = 1e-6;

const $ = id => document.getElementById(id);
const rad = d => d * Math.PI / 180;
const num = id => { const v = parseFloat($(id).value); return Number.isFinite(v) ? v : 0; };

/* ---------- 1. Лінійна алгебра 3×3 (рядкові вектори) ---------- */
const eye = () => [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const mmul = (A, B) => A.map((row, i) => [0, 1, 2].map(j => row[0] * B[0][j] + row[1] * B[1][j] + row[2] * B[2][j]));
function minv(m) {
    const [[a, b, c], [d, e, f], [g, h, i]] = m;
    const A = e * i - f * h, B = f * g - d * i, C = d * h - e * g;
    const det = a * A + b * B + c * C;
    if (Math.abs(det) < 1e-12) return null;
    return [[A, c * h - b * i, b * f - c * e],
            [B, a * i - c * g, c * d - a * f],
            [C, b * g - a * h, a * e - b * d]].map(r => r.map(v => v / det));
}
/* P* = (x·m00 + y·m10 + m20) / w,  (x·m01 + y·m11 + m21) / w   — формули (8)-(9) методички */
function project(p, T) {
    const w = p[0] * T[0][2] + p[1] * T[1][2] + T[2][2];
    if (w < W_EPS) return null;
    return [(p[0] * T[0][0] + p[1] * T[1][0] + T[2][0]) / w,
            (p[0] * T[0][1] + p[1] * T[1][1] + T[2][1]) / w];
}

/* матриці з методички: (11) зсув, (12) обертання, (13) масштаб, (14) симетрія */
const T_shift = (dx, dy) => [[1, 0, 0], [0, 1, 0], [dx, dy, 1]];
function T_rotate(deg, px, py) {
    const c = Math.cos(rad(deg)), s = Math.sin(rad(deg));
    return [[c, s, 0], [-s, c, 0], [-px * (c - 1) + py * s, -px * s - py * (c - 1), 1]];
}
const T_scale = (sx, sy, px = 0, py = 0) => [[sx, 0, 0], [0, sy, 0], [px * (1 - sx), py * (1 - sy), 1]];
const T_mirror = (px, py) => [[-1, 0, 0], [0, -1, 0], [2 * px, 2 * py, 1]];
/* (16) афінна: X, Y — образи точок (10;0) і (0;10) та образ початку, у мм */
const T_affine = a => [[a.Xx / CELL, a.Xy / CELL, 0], [a.Yx / CELL, a.Yy / CELL, 0], [a.Ox, a.Oy, 1]];
/* (17) проективна */
const T_proj = q => [[q.Xx * q.wX, q.Xy * q.wX, q.wX],
                     [q.Yx * q.wY, q.Yy * q.wY, q.wY],
                     [q.Ox * q.w0, q.Oy * q.w0, q.w0]];

/* ---------- 2. Модель деталі ---------- */
const DEFAULTS = {
    AK: 60, AL: 25, LN: 56, NB: 25,       // висота та ширини трьох частин
    CD: 10, DE: 25,                        // глибина та висота виїмки
    hx: 17, hTop: 8, hStep: 45,            // положення малих отворів
    dSmall: 6, dIn: 28, dOut: 42
};
const LABELS = {
    AK: ['|AK| висота', 1], AL: ['|AL| ліва частина', 1], LN: ['|LN| середня', 1], NB: ['|NB| права', 1],
    CD: ['|CD| глибина виїмки', 1], DE: ['|DE| висота виїмки', 1],
    hx: ['вісь O₁O₂ від A', 1], hTop: ['O₁ від верху', 1], hStep: ['|O₁O₂|', 1]
};
const DIA_LABELS = { dSmall: 'Ø отворів', dIn: 'Ø внутр.', dOut: 'Ø зовн.' };
const ORIGIN = { x: 40, y: 40 };   // де деталь стоїть на сітці

/* арка по колу кроком 1° — формула (2) методички */
function arcPoints(cx, cy, r, from, to) {
    const out = [];
    const n = Math.max(1, Math.round(Math.abs(to - from)));
    for (let i = 0; i <= n; i++) {
        const g = rad(from + (to - from) * i / n);
        out.push([cx + r * Math.cos(g), cy + r * Math.sin(g)]);
    }
    return out;
}

/* повертає список примітивів {pts, closed, kind, names?} у системі деталі (мм) */
function buildPart(p) {
    const H = p.AK, W = p.AL + p.LN + p.NB;
    const nh = Math.min(p.DE, H - 4);
    const nd = Math.min(p.CD, p.NB - 2);
    const dOut = Math.min(p.dOut, p.LN - 2, H - 2);
    const dIn = Math.min(p.dIn, dOut - 2);
    const yC = (H - nh) / 2, yF = (H + nh) / 2;
    const V = {                                       // вершини з креслення
        A: [0, 0], B: [W, 0], C: [W, yC], D: [W - nd, yC], E: [W - nd, yF], F: [W, yF],
        G: [W, H], K: [0, H], L: [p.AL, 0], M: [p.AL, H], N: [p.AL + p.LN, 0], P: [p.AL + p.LN, H]
    };
    const o1y = H - p.hTop, o2y = Math.max(p.dSmall, o1y - p.hStep);
    const hx = Math.min(p.hx, p.AL - p.dSmall / 2 - 1);
    const cx = p.AL + p.LN / 2, cy = H / 2;

    const shape = [];
    const poly = (names, closed, kind) => shape.push({ pts: names.map(n => V[n]), closed, kind, names });
    poly(['A', 'B', 'C', 'D', 'E', 'F', 'G', 'K'], true, 'edge');     // зовнішній контур
    poly(['L', 'M'], false, 'seam');
    poly(['N', 'P'], false, 'seam');
    const circle = (x, y, d) => shape.push({ pts: arcPoints(x, y, d / 2, 0, 360), closed: true, kind: 'edge' });
    circle(hx, o1y, p.dSmall);
    circle(hx, o2y, p.dSmall);
    circle(cx, cy, dIn);
    circle(cx, cy, dOut);
    const axial = (x1, y1, x2, y2) => shape.push({ pts: [[x1, y1], [x2, y2]], closed: false, kind: 'axis' });
    axial(-6, cy, W + 6, cy);
    axial(cx, -6, cx, H + 6);
    axial(hx, -4, hx, H + 4);
    shape.names = { O1: [hx, o1y], O2: [hx, o2y], O3: [cx, cy] };
    shape.V = V;
    // перенесення деталі у робоче положення на сітці
    for (const s of shape) s.pts = s.pts.map(q => [q[0] + ORIGIN.x, q[1] + ORIGIN.y]);
    for (const k in V) V[k] = [V[k][0] + ORIGIN.x, V[k][1] + ORIGIN.y];
    for (const k in shape.names) shape.names[k] = [shape.names[k][0] + ORIGIN.x, shape.names[k][1] + ORIGIN.y];
    return shape;
}

/* ---------- 3. Стан ---------- */
const S = {
    ppc: 35,
    part: { ...DEFAULTS },
    ops: [],                                        // стек операцій
    cs: 'std',
    aff: { Xx: 20, Xy: 10, Yx: 0, Yy: 10, Ox: 0, Oy: 0 },
    prj: { Xx: 700, Xy: 50, wX: 3, Yx: 50, Yy: 600, wY: 3.6, Ox: 0, Oy: 0, w0: 500 },
    pivot: [70, 70]
};

const opMatrix = op => ({
    shift: o => T_shift(o.dx, o.dy),
    rotate: o => T_rotate(o.a, o.px, o.py),
    mirror: o => T_mirror(o.px, o.py),
    scale: o => T_scale(o.sx, o.sy, o.px, o.py)
}[op.t](op));
const opText = o => ({
    shift: `Зсув (${o.dx}; ${o.dy})`,
    rotate: `Обертання ${o.a}° навколо (${o.px}; ${o.py})`,
    mirror: `Симетрія відносно (${o.px}; ${o.py})`,
    scale: `Масштаб ×${o.sx}, ×${o.sy} від (${o.px}; ${o.py})`
}[o.t]);

const partMatrix = () => S.ops.reduce((acc, op) => mmul(acc, opMatrix(op)), eye());
function csMatrix() {
    const k = S.ppc / CELL, scale = T_scale(k, k);
    if (S.cs === 'aff') return mmul(T_affine(S.aff), scale);
    if (S.cs === 'prj') return mmul(T_proj(S.prj), T_scale(S.ppc / 35, S.ppc / 35));
    return scale;
}

/* ---------- 4. Малювання ---------- */
const cv = $('stage'), g = cv.getContext('2d');
let viewH = 600, dpr = 1;
const toScreen = q => [q[0] + VIEW0.x, viewH - (q[1] + VIEW0.y)];
const fromScreen = (sx, sy) => [sx - VIEW0.x, viewH - sy - VIEW0.y];

function strokeChain(pts, T, closed) {
    let run = [];
    const flush = () => {
        if (run.length > 1) {
            g.beginPath();
            run.forEach((q, i) => i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]));
            g.stroke();
        }
        run = [];
    };
    const seq = closed ? pts.concat([pts[0]]) : pts;
    for (const p of seq) {
        const q = project(p, T);
        if (q) run.push(toScreen(q)); else flush();
    }
    flush();
}
const segmented = (a, b, n = 40) => Array.from({ length: n + 1 }, (_, i) => [a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n]);

function drawSceneAxes(Tc) {
    g.lineWidth = 1; g.strokeStyle = '#1e2d4a'; g.setLineDash([]);
    for (let i = 0; i <= GX; i++) strokeChain(segmented([i * CELL, 0], [i * CELL, GY * CELL]), Tc, false);
    for (let j = 0; j <= GY; j++) strokeChain(segmented([0, j * CELL], [GX * CELL, j * CELL]), Tc, false);

    g.strokeStyle = '#94a3b8'; g.fillStyle = '#94a3b8'; g.lineWidth = 1.6;
    const ends = [['X', [GX * CELL, 0], [(GX - .6) * CELL, 0]], ['Y', [0, GY * CELL], [0, (GY - .6) * CELL]]];
    for (const [name, tip, pre] of ends) {
        strokeChain(segmented([0, 0], tip), Tc, false);
        const a = project(tip, Tc), b = project(pre, Tc);
        if (!a || !b) continue;
        const A = toScreen(a), B = toScreen(b);
        const L = Math.hypot(A[0] - B[0], A[1] - B[1]) || 1, ux = (A[0] - B[0]) / L, uy = (A[1] - B[1]) / L;
        g.beginPath(); g.moveTo(A[0], A[1]);
        g.lineTo(A[0] - 11 * ux + 4.5 * uy, A[1] - 11 * uy - 4.5 * ux);
        g.lineTo(A[0] - 11 * ux - 4.5 * uy, A[1] - 11 * uy + 4.5 * ux);
        g.closePath(); g.fill();
        g.font = '12px Consolas, monospace';
        g.fillText(name, A[0] + 9, A[1] + (name === 'X' ? 4 : -8));
    }
    g.font = '10.5px Consolas, monospace'; g.fillStyle = '#64748b';
    let last = -99;
    for (let i = 1; i < GX; i += 1) { const q = project([i * CELL, 0], Tc); if (q) { const s = toScreen(q); if (s[0] - last > 26) { g.fillText(i * CELL, s[0] - 7, s[1] + 14); last = s[0]; } } }
    last = 1e9;
    for (let j = 1; j < GY; j += 1) { const q = project([0, j * CELL], Tc); if (q) { const s = toScreen(q); if (last - s[1] > 14) { g.fillText(j * CELL, s[0] - 22, s[1] + 4); last = s[1]; } } }
    const o = project([0, 0], Tc); if (o) { const s = toScreen(o); g.fillText('0', s[0] - 12, s[1] + 14); }
}

function drawPart(T) {
    const shape = buildPart(S.part);
    const showAx = $('showAxial').checked;
    for (const s of shape) {
        if (s.kind === 'axis') {
            if (!showAx) continue;
            g.setLineDash([9, 3, 2, 3]); g.strokeStyle = '#f59e0b'; g.lineWidth = 1;
        } else if (s.kind === 'seam') {
            g.setLineDash([]); g.strokeStyle = '#38bdf8'; g.lineWidth = 1.2;
        } else {
            g.setLineDash([]); g.strokeStyle = '#e8eefc'; g.lineWidth = 2.2;
        }
        strokeChain(s.pts, T, s.closed);
    }
    g.setLineDash([]);
    if ($('showNames').checked) {
        g.font = 'italic 13px "Times New Roman", serif'; g.fillStyle = '#7dd3fc';
        const put = (name, pt, dx, dy) => { const q = project(pt, T); if (q) { const s = toScreen(q); g.fillText(name, s[0] + dx, s[1] + dy); } };
        for (const k in shape.V) put(k, shape.V[k], -12, k === 'A' || k === 'L' || k === 'N' || k === 'B' ? 18 : -8);
        for (const k in shape.names) put(k, shape.names[k], 6, 14);
        g.fillStyle = '#e8eefc';
        for (const k in shape.V) { const q = project(shape.V[k], T); if (q) { const s = toScreen(q); g.fillRect(s[0] - 2, s[1] - 2, 4, 4); } }
    }
}

function drawPivot(Tc) {
    const q = project(S.pivot, Tc); if (!q) return;
    const [x, y] = toScreen(q);
    g.strokeStyle = '#fb7185'; g.lineWidth = 1.5; g.setLineDash([]);
    g.beginPath(); g.arc(x, y, 6, 0, 7); g.moveTo(x - 10, y); g.lineTo(x + 10, y); g.moveTo(x, y - 10); g.lineTo(x, y + 10); g.stroke();
}

function render() {
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, cv.width, cv.height);
    const Tc = csMatrix(), Tm = partMatrix();
    drawSceneAxes(Tc);
    drawPart(mmul(Tm, Tc));
    drawPivot(Tc);
    showMatrices(Tm, Tc);
}

function showMatrices(Tm, Tc) {
    const f = v => (Math.round(v * 1000) / 1000).toFixed(3).padStart(9);
    const dump = (t, m) => t + '\n' + m.map(r => r.map(f).join('')).join('\n');
    $('mx').textContent = dump('Деталь  T_m  (' + S.ops.length + ' опер.)', Tm) + '\n\n' + dump('Координати  T_c  (' + S.cs + ')', Tc);
}

/* ---------- 5. Інтерфейс ---------- */
function buildFields() {
    const lenBox = $('lenBox'), diaBox = $('diaBox');
    for (const k in LABELS) lenBox.insertAdjacentHTML('beforeend',
        `<label>${LABELS[k][0]}<input type="number" id="p_${k}" step="1" min="0"></label>`);
    for (const k in DIA_LABELS) diaBox.insertAdjacentHTML('beforeend',
        `<label>${DIA_LABELS[k]}<input type="number" id="p_${k}" step="1" min="1"></label>`);
    for (const k in DEFAULTS) $('p_' + k).addEventListener('input', () => { S.part[k] = Math.max(0, num('p_' + k)); render(); });
}
function syncFields() {
    for (const k in DEFAULTS) $('p_' + k).value = S.part[k];
    $('ppc').value = S.ppc;
    $('pvx').value = S.pivot[0]; $('pvy').value = S.pivot[1];
}
function refreshStack() {
    $('stack').innerHTML = S.ops.map((o, i) => `<li>${opText(o)}<button data-del="${i}" type="button">×</button></li>`).join('');
}

function bind() {
    $('ppc').addEventListener('input', () => { S.ppc = Math.min(80, Math.max(10, num('ppc'))); render(); });
    $('btnDefault').onclick = () => { S.part = { ...DEFAULTS }; syncFields(); render(); };
    for (const id of ['pvx', 'pvy']) $(id).addEventListener('input', () => { S.pivot = [num('pvx'), num('pvy')]; render(); });
    for (const id of ['showNames', 'showAxial']) $(id).onchange = render;

    document.querySelectorAll('[data-op]').forEach(b => b.onclick = () => {
        const [px, py] = S.pivot;
        const make = {
            shift: () => ({ t: 'shift', dx: num('shx'), dy: num('shy') }),
            rotate: () => ({ t: 'rotate', a: num('rotA'), px, py }),
            mirror: () => ({ t: 'mirror', px, py }),
            scale: () => ({ t: 'scale', sx: num('scx'), sy: num('scy'), px, py })
        }[b.dataset.op];
        S.ops.push(make()); refreshStack(); render();
    });
    $('stack').onclick = e => {
        if (e.target.dataset.del !== undefined) { S.ops.splice(+e.target.dataset.del, 1); refreshStack(); render(); }
    };
    $('btnUndo').onclick = () => { S.ops.pop(); refreshStack(); render(); };
    $('btnClear').onclick = () => { S.ops = []; refreshStack(); render(); };

    const setCS = mode => {
        S.cs = mode;
        document.querySelectorAll('#csTabs button').forEach(b => b.classList.toggle('on', b.dataset.cs === mode));
        $('csAff').hidden = mode !== 'aff'; $('csPrj').hidden = mode !== 'prj';
        render();
    };
    document.querySelectorAll('#csTabs button').forEach(b => b.onclick = () => setCS(b.dataset.cs));
    $('btnAff').onclick = () => {
        S.aff = { Xx: num('aXx'), Xy: num('aXy'), Yx: num('aYx'), Yy: num('aYy'), Ox: num('aOx'), Oy: num('aOy') }; setCS('aff');
    };
    $('btnPrj').onclick = () => {
        S.prj = { Xx: num('pXx'), Xy: num('pXy'), wX: num('pwX'), Yx: num('pYx'), Yy: num('pYy'), wY: num('pwY'),
                  Ox: num('pOx'), Oy: num('pOy'), w0: num('pw0') }; setCS('prj');
    };
    window.setCS = setCS;

    const world = e => {
        const r = cv.getBoundingClientRect();
        const inv = minv(csMatrix());
        const s = fromScreen(e.clientX - r.left, e.clientY - r.top);
        return inv ? project(s, inv) : null;
    };
    cv.addEventListener('pointermove', e => {
        const w = world(e);
        $('coords').textContent = w ? `x: ${w[0].toFixed(1)}  y: ${w[1].toFixed(1)}` : 'x: –  y: –';
    });
    cv.addEventListener('click', e => {
        const w = world(e); if (!w) return;
        S.pivot = [Math.round(w[0] * 2) / 2, Math.round(w[1] * 2) / 2];
        syncFields(); render();
    });
    cv.addEventListener('wheel', e => {
        e.preventDefault();
        S.ppc = Math.min(80, Math.max(10, S.ppc + (e.deltaY < 0 ? 2 : -2)));
        syncFields(); render();
    }, { passive: false });
}

function fit() {
    const box = $('stageBox').getBoundingClientRect();
    dpr = window.devicePixelRatio || 1;
    viewH = box.height;
    cv.width = Math.round(box.width * dpr); cv.height = Math.round(box.height * dpr);
    render();
}

/* початковий стан із адресного рядка (?s={json}) — для автоматичних знімків */
function applyQuery() {
    const q = new URLSearchParams(location.search).get('s');
    if (!q) return;
    try {
        const s = JSON.parse(q);
        if (s.ops) S.ops = s.ops;
        for (const k of ['ppc', 'aff', 'prj', 'pivot']) if (s[k] !== undefined) S[k] = s[k];
        if (s.part) Object.assign(S.part, s.part);
        if (s.cs) window.setCS(s.cs);
    } catch (e) { /* ignore */ }
}

buildFields(); bind(); syncFields(); applyQuery(); refreshStack();
window.addEventListener('resize', fit);
fit();
