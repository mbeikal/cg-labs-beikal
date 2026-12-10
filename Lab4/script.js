'use strict';
/* ======================================================================
 *  Лабораторна робота №4 · Побудова гладких криволінійних контурів · Варіант 1
 *  (розвиток лаб. №3) Контур №30 «Гроза», метод №10 — дуги кубічних парабол.
 *                                                Бейкал Михайло Олександрович
 *
 *  Кожна дуга контуру — кубічна парабола, записана ЯВНО у локальній
 *  системі координат своєї хорди AB (вісь u — від A до B, вісь v — ліворуч):
 *        v(u) = a₃u³ + a₂u² + a₁u,        u ∈ [0; L],  L = |AB|
 *  Чотири умови v(0) = 0, v(L) = 0, v′(0) = k_A, v′(L) = k_B дають
 *        a₃ = (k_A + k_B) / L²,   a₂ = −(2k_A + k_B) / L,   a₁ = k_A,
 *  де k_A = tg α, k_B = tg β — нахили дотичних у кінцях дуги відносно хорди.
 *  Характеристичний багатокутник дуги: A → T_A → T_B → B, де реперні точки
 *  T_A, T_B лежать на дотичних над точками u = L/3 та u = 2L/3.
 *  Кубічна парабола, на відміну від конічних перерізів, може мати точку
 *  перегину u* = −a₂ / 3a₃ всередині дуги — це використано для S-подібних
 *  ділянок (блискавка, завитки).
 *
 *  Лаб. 4 — гладкість 1-го порядку (G1). У кожному стиковому вузлі k
 *  абсолютний напрям дотичної наприкінці дуги k−1 і на початку дуги k:
 *        γ_in(k)  = φ_{k−1} + arctg(λ·tg β_{k−1}),
 *        γ_out(k) = φ_k     + arctg(λ·tg α_k),          φ — кут нахилу хорди.
 *  Вузлова точка: γ_in = γ_out, тобто реперні точки T_B(k−1), вузол k та
 *  T_A(k) колінеарні. Перетягування однієї крайньої реперної точки змінює
 *  кут протилежної так, що умова зберігається; при русі самого вузла
 *  зберігаються напрями дотичних у ньому та в сусідніх гладких вузлах.
 *  Точка зламу — стиковий вузол, де умова не накладається.
 *  Стиль — функціональний (як у лаб. 1–3): чисті функції + об'єкт стану S.
 * ==================================================================== */

const PI = Math.PI;
const $ = id => document.getElementById(id);
const rad = d => d * PI / 180;
const deg = r => r * 180 / PI;
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const lerp = (a, b, t) => a + (b - a) * t;
const ALIM = 75;                                  // |α|, |β| ≤ 75° — явна форма вимагає скінченного нахилу

/* ------------------------------------------ 1. дуга кубічної параболи */
function chordFrame(A, B) {
    const dx = B[0] - A[0], dy = B[1] - A[1], L = Math.hypot(dx, dy) || 1e-9;
    return { A, L, u: [dx / L, dy / L], v: [-dy / L, dx / L] };
}
const fromLocal = (F, u, v) => [F.A[0] + F.u[0] * u + F.v[0] * v, F.A[1] + F.u[1] * u + F.v[1] * v];
const toLocal = (F, p) => { const dx = p[0] - F.A[0], dy = p[1] - F.A[1]; return [dx * F.u[0] + dy * F.u[1], dx * F.v[0] + dy * F.v[1]]; };

/** коефіцієнти явного рівняння v(u) за довжиною хорди та нахилами кінців */
function cubicCoeffs(L, kA, kB) {
    return { a3: (kA + kB) / (L * L), a2: -(2 * kA + kB) / L, a1: kA };
}
/** повний опис дуги: локальна система, нахили, коефіцієнти */
function makeArc(A, B, al, be, lam) {
    const F = chordFrame(A, B), kA = lam * Math.tan(rad(al)), kB = lam * Math.tan(rad(be));
    return { F, kA, kB, al, be, ...cubicCoeffs(F.L, kA, kB) };
}
const vAt = (c, u) => ((c.a3 * u + c.a2) * u + c.a1) * u;
const dvAt = (c, u) => (3 * c.a3 * u + 2 * c.a2) * u + c.a1;
const arcPoint = (c, u) => fromLocal(c.F, u, vAt(c, u));
/** реперні точки T_A, T_B — на дотичних над u = L/3 та u = 2L/3 */
const arcHandles = c => [fromLocal(c.F, c.F.L / 3, c.kA * c.F.L / 3), fromLocal(c.F, 2 * c.F.L / 3, -c.kB * c.F.L / 3)];
/** точка перегину: v″ = 6a₃u + 2a₂ = 0 */
function inflection(c) {
    if (Math.abs(c.a3) < 1e-12) return null;
    const u = -c.a2 / (3 * c.a3);
    return u > 1e-6 && u < c.F.L - 1e-6 ? u : null;
}
/** стрілка прогину: max |v| — у коренях v′(u) = 0 */
function sag(c) {
    const A = 3 * c.a3, B = 2 * c.a2, C = c.a1, cand = [];
    if (Math.abs(A) < 1e-12) { if (Math.abs(B) > 1e-12) cand.push(-C / B); }
    else { const D = B * B - 4 * A * C; if (D >= 0) cand.push((-B - Math.sqrt(D)) / (2 * A), (-B + Math.sqrt(D)) / (2 * A)); }
    let best = { u: 0, v: 0 };
    for (const u of cand) if (u > 0 && u < c.F.L && Math.abs(vAt(c, u)) > Math.abs(best.v)) best = { u, v: vAt(c, u) };
    return best;
}
function simpson(f, lo, hi, n = 64) {
    if (n % 2) n++;
    const h = (hi - lo) / n;
    let s = f(lo) + f(hi);
    for (let i = 1; i < n; i++) s += f(lo + i * h) * (i % 2 ? 4 : 2);
    return s * h / 3;
}
/** довжина дуги явно заданої кривої: s = ∫₀ᴸ √(1 + v′²) du */
const arcLength = c => simpson(u => Math.hypot(1, dvAt(c, u)), 0, c.F.L, 96);

/* ------------------------------------- 1a. гладкість G1 у стикових вузлах */
const wrapPI = a => Math.atan2(Math.sin(a), Math.cos(a));
const r3 = v => Math.round(v * 1e3) / 1e3;
const chordAngle = (p, i) => { const A = p.P[i], B = p.P[nextIdx(p, i)]; return Math.atan2(B[1] - A[1], B[0] - A[0]); };
/** кут дотичної відносно хорди g = arctg(λ·tg α) та обернене перетворення */
const slopeOf = a => Math.atan(S.lam * Math.tan(rad(a)));
const angleOf = g => deg(Math.atan(Math.tan(g) / S.lam));
/** стиковий вузол — спільний для двох дуг (у відкритої ділянки кінці не стикові) */
const isJoint = (p, k) => p.closed || (k > 0 && k < p.P.length - 1);
const arcIn = (p, k) => (k - 1 + p.P.length) % p.P.length;
const gammaIn = (p, k) => chordAngle(p, arcIn(p, k)) + slopeOf(p.ang[arcIn(p, k)][1]);
const gammaOut = (p, k) => chordAngle(p, k) + slopeOf(p.ang[k][0]);
/** злам дотичної у вузлі, ° (0 — гладко) */
const kinkAt = (p, k) => deg(wrapPI(gammaOut(p, k) - gammaIn(p, k)));
const isSmooth = (p, k) => isJoint(p, k) && !p.brk[k];

/**
 * Умова G1 у вузлі k:  g_out = g_in + δ,  δ = φ_{k−1} − φ_k  (поворот хорд),
 * |g_in|, |g_out| ≤ G = arctg(λ·tg 75°).  master — сторона, яку змінив користувач:
 * 'in' — реперна точка T_B дуги k−1, 'out' — T_A дуги k, 'mid' — обидві порівну.
 * Якщо потрібний кут виходить за межу, обмежується сама керуюча сторона.
 */
function enforceG1(p, k, master) {
    if (!isSmooth(p, k) || S.lam < 0.05) return;
    const j = arcIn(p, k), G = slopeOf(ALIM), d = wrapPI(chordAngle(p, j) - chordAngle(p, k));
    let gi = slopeOf(p.ang[j][1]), go = slopeOf(p.ang[k][0]);
    const lo = Math.max(-G, -G - d), hi = Math.min(G, G - d);       // допустимий діапазон g_in
    if (master === 'in') gi = clamp(gi, lo, hi);
    else if (master === 'out') gi = clamp(go - d, lo, hi);
    else gi = clamp((gi + go - d) / 2, lo, hi);
    go = gi + d;
    p.ang[j][1] = r3(angleOf(clamp(gi, -G, G)));
    p.ang[k][0] = r3(angleOf(clamp(go, -G, G)));
}
/** задати у гладкому вузлі абсолютний напрям дотичної γ (для обох дуг) */
function setTangent(p, k, gam) {
    const j = arcIn(p, k), G = slopeOf(ALIM);
    p.ang[j][1] = r3(angleOf(clamp(wrapPI(gam - chordAngle(p, j)), -G, G)));
    p.ang[k][0] = r3(angleOf(clamp(wrapPI(gam - chordAngle(p, k)), -G, G)));
}
/** автокласифікація: стик гладкий, якщо злам дотичної менший за поріг tol, ° */
function classify(p, tol) {
    p.brk = p.P.map((_, k) => isJoint(p, k) && Math.abs(kinkAt(p, k)) >= tol);
    p.P.forEach((_, k) => enforceG1(p, k, 'mid'));
}
function g1Report() {
    let smooth = 0, breaks = 0, err = 0;
    for (const p of S.paths) p.P.forEach((_, k) => {
        if (!isJoint(p, k)) return;
        if (p.brk[k]) breaks++; else { smooth++; err = Math.max(err, Math.abs(kinkAt(p, k))); }
    });
    return { smooth, breaks, err };
}

/* ---------------------------------------- 2. матриці зсуву, обертання, симетрії */
const segCount = p => p.closed ? p.P.length : p.P.length - 1;
const nextIdx = (p, i) => (i + 1) % p.P.length;

const I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const mul3 = (A, B) => A.map(r => [0, 1, 2].map(j => r[0] * B[0][j] + r[1] * B[1][j] + r[2] * B[2][j]));
const mShift = (dx, dy) => [[1, 0, 0], [0, 1, 0], [dx, dy, 1]];
const mRot = (d, px, py) => {
    const c = Math.cos(rad(d)), s = Math.sin(rad(d));
    return [[c, s, 0], [-s, c, 0], [-px * (c - 1) + py * s, -px * s - py * (c - 1), 1]];
};
const mMirrorY = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]];
/** toTransform(p) з методички: P′ = P·T (вектор-рядок) */
const toTransform = (p, T) => [p[0] * T[0][0] + p[1] * T[1][0] + T[2][0], p[0] * T[0][1] + p[1] * T[1][1] + T[2][1]];
/** обернена матриця афінного перетворення — щоб перетягувати точки вже перетвореного контуру */
function inv3(T) {
    const [[a, b], [c, d], [e, f]] = T, det = a * d - b * c;
    return [[d / det, -b / det, 0], [-c / det, a / det, 0], [(f * c - e * d) / det, (e * b - f * a) / det, 1]];
}

/* ------------------------------------------------------------ 3. стан */
const S = {
    paths: [],                       // { id, name, closed, P: [[x, y]], ang: [[α, β]] }
    lam: 1,
    sc: 32, ox: 0, oy: 0,
    show: { poly: true, nodes: true, frames: false, infl: false, fill: false, grid: true, tang: true },
    tol: 5,                          // поріг автокласифікації вузлів, °
    sel: { p: 4, i: 3 },
    shift: [0, 0], rot: { x: 0, y: 0, a: 0 }, mirror: false,
    morph: { s: 0, on: false, dir: 1, last: 0, target: null },
    hit: [], curves: [], hover: null
};

function loadContour(src) {
    S.paths = src.map(sp => ({
        id: sp.id, name: sp.name, closed: sp.closed,
        P: sp.nodes.map(r => [r[0], r[1]]),
        ang: sp.nodes.slice(0, sp.closed ? sp.nodes.length : sp.nodes.length - 1).map(r => [r[2] ?? 0, r[3] ?? 0]),
        brk: []
    }));
    // точки зламу: з файлу (поле breaks) або автокласифікацією за кутом
    S.paths.forEach((p, k) => {
        const b = src[k].breaks;
        if (Array.isArray(b)) { p.brk = p.P.map((_, i) => isJoint(p, i) && b.includes(i)); p.P.forEach((_, i) => enforceG1(p, i, 'mid')); }
        else classify(p, S.tol);
    });
    S.morph.target = null;
    S.sel = { p: Math.min(S.sel.p, S.paths.length - 1), i: 0 };
    fillArcSelect();
}
const Tcur = () => mul3(mul3(S.mirror ? mMirrorY : I3, mShift(S.shift[0], S.shift[1])), mRot(S.rot.a, S.rot.x, S.rot.y));

/* --------------------------------- 4. цільова фігура анімації: «Сонце» */
const SUN = { c: [0, 0.6], disk: 3.0, halo: [3.9, 4.8], ray: [5.7, 8.6], rayW: 0.42 };
const signedArea = P => P.reduce((s, p, i) => { const q = P[(i + 1) % P.length]; return s + p[0] * q[1] - q[0] * p[1]; }, 0) / 2;
/** рівномірний розподіл n вузлів уздовж замкненої ламаної (за довжиною) */
function resample(poly, n) {
    const segs = poly.map((p, i) => { const q = poly[(i + 1) % poly.length]; return { p, q, l: Math.hypot(q[0] - p[0], q[1] - p[1]) }; });
    const total = segs.reduce((s, e) => s + e.l, 0), out = [];
    let k = 0, acc = 0;
    for (let i = 0; i < n; i++) {
        const d = total * i / n;
        while (acc + segs[k].l < d) { acc += segs[k].l; k++; }
        const t = (d - acc) / segs[k].l;
        out.push([lerp(segs[k].p[0], segs[k].q[0], t), lerp(segs[k].p[1], segs[k].q[1], t)]);
    }
    return out;
}
/** циклічний зсув цільових вузлів, за якого сумарне переміщення мінімальне */
function bestShift(src, dst) {
    let best = 0, bd = Infinity;
    for (let s = 0; s < dst.length; s++) {
        let d = 0;
        for (let i = 0; i < src.length; i++) { const q = dst[(i + s) % dst.length]; d += (src[i][0] - q[0]) ** 2 + (src[i][1] - q[1]) ** 2; }
        if (d < bd) { bd = d; best = s; }
    }
    return dst.map((_, i) => dst[(i + best) % dst.length]);
}
function buildSunTarget() {
    const rings = { swirl: SUN.disk, curl: SUN.halo[0], swoosh: SUN.halo[1] };
    const rays = S.paths.filter(p => !(p.id in rings));
    return S.paths.map(p => {
        const n = p.P.length, dir = Math.sign(signedArea(p.P)) || 1;
        let poly, ang;
        if (p.id in rings) {
            const R = rings[p.id], a0 = Math.atan2(p.P[0][1] - SUN.c[1], p.P[0][0] - SUN.c[0]);
            poly = Array.from({ length: n }, (_, i) => { const a = a0 + dir * 2 * PI * i / n; return [SUN.c[0] + R * Math.cos(a), SUN.c[1] + R * Math.sin(a)]; });
            const h = deg(PI / n);                       // кут між дотичною та хордою для дуги кола
            ang = poly.map(() => [-dir * h, dir * h]);
        } else {
            const k = rays.indexOf(p), a = rad(90 + k * 360 / rays.length);
            const ca = Math.cos(a), sa = Math.sin(a), [r0, r1] = SUN.ray, w = SUN.rayW, rm = r0 + (r1 - r0) * 0.3;
            const at = (r, t) => [SUN.c[0] + r * ca - t * sa, SUN.c[1] + r * sa + t * ca];
            let shape = [at(r0, 0), at(rm, -w), at(r1, 0), at(rm, w)];
            if (signedArea(shape) * dir < 0) shape = shape.reverse();
            poly = bestShift(p.P, resample(shape, n));
            ang = poly.map(() => [0, 0]);
        }
        return { P: poly, ang };
    });
}
const eased = () => $('mEase').checked ? S.morph.s * S.morph.s * (3 - 2 * S.morph.s) : S.morph.s;
/** поточна геометрія: вихідний контур, змішаний із цільовою фігурою в частці e */
function currentGeometry() {
    const e = eased();
    if (e <= 0) return S.paths;
    if (!S.morph.target) S.morph.target = buildSunTarget();
    return S.paths.map((p, k) => {
        const t = S.morph.target[k];
        return { ...p, P: p.P.map((q, i) => [lerp(q[0], t.P[i][0], e), lerp(q[1], t.P[i][1], e)]), ang: p.ang.map((a, i) => [lerp(a[0], t.ang[i][0], e), lerp(a[1], t.ang[i][1], e)]) };
    });
}

/* --------------------------------------------------------- 5. малювання */
const cv = $('stage'), g = cv.getContext('2d');
let W = 800, H = 600, dpr = 1;
const toScr = p => [S.ox + p[0] * S.sc, S.oy - p[1] * S.sc];
const fromScr = (x, y) => [(x - S.ox) / S.sc, (S.oy - y) / S.sc];
const COL = { curve: '#e8eefc', poly: '#5d6f94', node: '#f8fafc', knot: '#ef4444', tang: 'rgba(248,113,113,.45)', handle: '#4ade80', sel: '#38bdf8', infl: '#f59e0b', frame: '#a78bfa', ghost: '#f59e0b' };

function drawGrid() {
    const st = S.sc >= 24 ? 1 : 2;
    g.lineWidth = 1; g.strokeStyle = '#17233d';
    g.beginPath();
    for (let i = Math.floor(-S.ox / S.sc / st) * st; i <= (W - S.ox) / S.sc; i += st) { g.moveTo(S.ox + i * S.sc, 0); g.lineTo(S.ox + i * S.sc, H); }
    for (let j = Math.floor((S.oy - H) / S.sc / st) * st; j <= S.oy / S.sc; j += st) { g.moveTo(0, S.oy - j * S.sc); g.lineTo(W, S.oy - j * S.sc); }
    g.stroke();
    g.lineWidth = 1.4;
    g.strokeStyle = '#7f2a35'; g.beginPath(); g.moveTo(0, S.oy); g.lineTo(W, S.oy); g.stroke();
    g.strokeStyle = '#1f6b3d'; g.beginPath(); g.moveTo(S.ox, 0); g.lineTo(S.ox, H); g.stroke();
    g.fillStyle = '#4f6390'; g.font = '10.5px Consolas, monospace';
    for (let i = Math.ceil(-S.ox / S.sc); i <= (W - S.ox) / S.sc; i++) if (i && i % 2 === 0) g.fillText(i, S.ox + i * S.sc - 4, S.oy + 14);
    for (let j = Math.ceil((S.oy - H) / S.sc); j <= S.oy / S.sc; j++) if (j && j % 2 === 0) g.fillText(j, S.ox + 6, S.oy - j * S.sc + 4);
}

function arcScreenPts(c, T) {
    const n = clamp(Math.round(c.F.L * S.sc / 5), 10, 70), pts = [];
    for (let i = 0; i <= n; i++) pts.push(toScr(toTransform(arcPoint(c, c.F.L * i / n), T)));
    return pts;
}
function stroke(pts, color, width, dash = []) {
    g.beginPath(); pts.forEach((q, i) => i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]));
    g.strokeStyle = color; g.lineWidth = width; g.setLineDash(dash); g.stroke(); g.setLineDash([]);
}
function dot(q, r, fill, ring = '#0b1220') {
    g.beginPath(); g.arc(q[0], q[1], r, 0, 2 * PI); g.fillStyle = fill; g.fill();
    g.lineWidth = 1.2; g.strokeStyle = ring; g.stroke();
}

/** позначка точки зламу: ромб із косим хрестом */
function breakMark(q) {
    g.save(); g.translate(q[0], q[1]); g.rotate(PI / 4);
    g.fillStyle = '#0b1220'; g.fillRect(-5, -5, 10, 10);
    g.strokeStyle = COL.knot; g.lineWidth = 1.8; g.strokeRect(-5, -5, 10, 10);
    g.beginPath(); g.moveTo(-5, 0); g.lineTo(5, 0); g.moveTo(0, -5); g.lineTo(0, 5); g.lineWidth = 1.3; g.stroke();
    g.restore();
}

/** для крайньої реперної точки біля вузлової точки — протилежна реперна точка сусідньої дуги */
function partnerOf(h) {
    const p = S.paths[h.p];
    if (h.kind === 'hA' && isSmooth(p, h.i)) return { kind: 'hB', p: h.p, i: arcIn(p, h.i) };
    if (h.kind === 'hB' && isSmooth(p, nextIdx(p, h.i))) return { kind: 'hA', p: h.p, i: nextIdx(p, h.i) };
    return null;
}

function render() {
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.fillStyle = '#0b1220'; g.fillRect(0, 0, W, H);
    if (S.show.grid) drawGrid();
    const T = Tcur(), geo = currentGeometry(), editable = eased() === 0;
    S.T = T; S.Ti = inv3(T); S.hit = []; S.curves = []; S.geo = geo;

    // 1) дуги всіх ділянок контуру
    const arcs = geo.map(p => Array.from({ length: segCount(p) }, (_, i) => makeArc(p.P[i], p.P[nextIdx(p, i)], p.ang[i][0], p.ang[i][1], S.lam)));
    geo.forEach((p, pi) => {
        const ring = [];
        arcs[pi].forEach((c, i) => { const pts = arcScreenPts(c, T); S.curves.push({ p: pi, i, pts }); ring.push(...(i ? pts.slice(1) : pts)); });
        if (S.show.fill && p.closed) { g.beginPath(); ring.forEach((q, k) => k ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); g.closePath(); g.fillStyle = 'rgba(56,189,248,.10)'; g.fill(); }
        stroke(ring, COL.curve, 2.1);
    });

    // 2) цільова фігура (пунктир)
    if ($('mGhost').checked) {
        if (!S.morph.target) S.morph.target = buildSunTarget();
        S.morph.target.forEach((t, k) => {
            const p = S.paths[k];
            for (let i = 0; i < segCount(p); i++) stroke(arcScreenPts(makeArc(t.P[i], t.P[nextIdx(p, i)], t.ang[i][0], t.ang[i][1], 1), T), COL.ghost, 1, [4, 4]);
        });
    }

    // 3) локальні осі u (хорди дуг)
    if (S.show.frames) arcs.forEach(list => list.forEach(c => {
        const a = toScr(toTransform(c.F.A, T)), b = toScr(toTransform(fromLocal(c.F, c.F.L, 0), T));
        stroke([a, b], COL.frame, 0.8, [3, 4]);
    }));

    // 4) виділена дуга
    const sc = S.curves.find(r => r.p === S.sel.p && r.i === S.sel.i);
    if (sc) stroke(sc.pts, COL.sel, 3.6);

    // 5) характеристичні багатокутники A → T_A → T_B → B
    arcs.forEach((list, pi) => list.forEach((c, i) => {
        const [hA, hB] = arcHandles(c).map(q => toScr(toTransform(q, T)));
        const a = toScr(toTransform(c.F.A, T)), b = toScr(toTransform(fromLocal(c.F, c.F.L, 0), T));
        if (S.show.poly) stroke([a, hA, hB, b], COL.poly, 1);
        if (S.show.poly && S.show.nodes) {
            const big = pi === S.sel.p && i === S.sel.i;
            dot(hA, big ? 4.2 : 3, COL.handle); dot(hB, big ? 4.2 : 3, COL.handle);
            if (editable && S.lam > 0.05) S.hit.push({ kind: 'hA', p: pi, i, q: hA }, { kind: 'hB', p: pi, i, q: hB });
        }
        if (S.show.infl) { const u = inflection(c); if (u !== null) { const q = toScr(toTransform(arcPoint(c, u), T)); g.save(); g.translate(q[0], q[1]); g.rotate(PI / 4); g.fillStyle = COL.infl; g.fillRect(-3, -3, 6, 6); g.restore(); } }
    }));

    // 6) дотичні у вузлових точках (G1) — пряма T_B(k−1) · вузол · T_A(k)
    if (S.show.tang && S.show.nodes && editable) geo.forEach(p => p.P.forEach((w, k) => {
        if (!isSmooth(p, k)) return;
        const a = gammaIn(p, k), b = gammaOut(p, k), gam = Math.atan2(Math.sin(a) + Math.sin(b), Math.cos(a) + Math.cos(b));
        const q = toScr(toTransform(w, T)), e = toScr(toTransform([w[0] + Math.cos(gam), w[1] + Math.sin(gam)], T));
        const ux = e[0] - q[0], uy = e[1] - q[1], n = Math.hypot(ux, uy) || 1, r = 17;
        stroke([[q[0] - ux / n * r, q[1] - uy / n * r], [q[0] + ux / n * r, q[1] + uy / n * r]], COL.tang, 1.1);
    }));

    // 7) вузли: вузлова точка (G1) — червоний диск, точка зламу — червоний ромб із хрестом,
    //    кінці відкритих ділянок — білі
    if (S.show.nodes) geo.forEach((p, pi) => p.P.forEach((w, i) => {
        const q = toScr(toTransform(w, T));
        if (!isJoint(p, i)) dot(q, 3.6, COL.node);
        else if (!p.brk[i]) dot(q, 4.4, COL.knot, '#2a0a0a');
        else breakMark(q);
        if (editable) S.hit.push({ kind: 'node', p: pi, i, q });
    }));
    const hv = S.hit.find(h => hitKey(h) === S.hover);
    if (hv) {
        g.beginPath(); g.arc(hv.q[0], hv.q[1], 8, 0, 2 * PI); g.strokeStyle = hv.kind === 'node' ? COL.knot : COL.handle; g.lineWidth = 1.2; g.stroke();
        // парна реперна точка сусідньої дуги, яка рухатиметься разом із наведеною
        const pr = partnerOf(hv), ph = pr && S.hit.find(h => hitKey(h) === hitKey(pr));
        if (ph) { g.beginPath(); g.arc(ph.q[0], ph.q[1], 8, 0, 2 * PI); g.setLineDash([3, 3]); g.strokeStyle = COL.knot; g.stroke(); g.setLineDash([]); }
    }

    // 8) центр обертання
    if (S.rot.a !== 0) {
        const c = toScr([S.rot.x, S.rot.y]);
        g.strokeStyle = '#fb7185'; g.lineWidth = 1.2;
        g.beginPath(); g.arc(c[0], c[1], 7, 0, 7); g.moveTo(c[0] - 11, c[1]); g.lineTo(c[0] + 11, c[1]); g.moveTo(c[0], c[1] - 11); g.lineTo(c[0], c[1] + 11); g.stroke();
    }
    updateTexts(arcs);
}

/* ------------------------------------------------------- 6. текстові звіти */
const f3 = v => (Math.round(v * 1e3) / 1e3).toFixed(3);
const f4 = v => (Math.round(v * 1e4) / 1e4).toString();
const pt = p => `(${f3(p[0])}; ${f3(p[1])})`;
const sgn = v => (v < 0 ? '− ' : '+ ') + f4(Math.abs(v));

function jointText(p, k) {
    if (!isJoint(p, k)) return 'кінець відкритої ділянки';
    const kv = kinkAt(p, k), kk = (Math.abs(kv) < 0.005 ? 0 : kv).toFixed(2);
    return p.brk[k] ? `точка зламу, кут зламу ${kk}°` : `вузлова точка G1, γ = ${deg(gammaOut(p, k)).toFixed(2)}° (Δ = ${kk}°)`;
}
function updateTexts(arcs) {
    const all = arcs.flat(), lens = all.map(arcLength);
    const sShaped = all.filter(c => inflection(c) !== null).length;
    const nodes = S.paths.reduce((s, p) => s + p.P.length, 0);
    const longest = lens.indexOf(Math.max(...lens)), g1 = g1Report();
    $('stats').textContent = [
        `Ділянок контуру: ${S.paths.length} (замкнених ${S.paths.filter(p => p.closed).length})`,
        `Вузлів: ${nodes}    дуг: ${all.length}`,
        `Реперних точок: ${2 * all.length}`,
        `S-подібних дуг (є перегин): ${sShaped}`,
        `Вузлових точок (G1): ${g1.smooth}    точок зламу: ${g1.breaks}`,
        `max |γ_out − γ_in| у вузлових точках: ${g1.err.toFixed(3)}°`,
        `Загальна довжина контуру: ${f3(lens.reduce((a, b) => a + b, 0))} см`,
        `Найдовша дуга: ${f3(lens[longest])} см`,
        `λ = ${S.lam.toFixed(2)}`
    ].join('\n');

    const c = arcs[S.sel.p]?.[S.sel.i];
    if (c) {
        const p = S.paths[S.sel.p], u = inflection(c), sg = sag(c), [hA, hB] = arcHandles(c);
        $('al').value = $('alRange').value = p.ang[S.sel.i][0];
        $('be').value = $('beRange').value = p.ang[S.sel.i][1];
        $('arcSel').value = `${S.sel.p}:${S.sel.i}`;
        $('arcInfo').textContent = [
            `${p.name}: дуга ${S.sel.i + 1} з ${segCount(p)}`,
            `A = ${pt(c.F.A)}`,
            `B = ${pt(fromLocal(c.F, c.F.L, 0))}`,
            `Хорда L = ${f4(c.F.L)} см`,
            '',
            `k_A = λ·tg α = ${f4(c.kA)}`,
            `k_B = λ·tg β = ${f4(c.kB)}`,
            'Рівняння в локальній системі хорди:',
            `v(u) = ${f4(c.a3)}·u³ ${sgn(c.a2)}·u² ${sgn(c.a1)}·u`,
            `       u ∈ [0; ${f4(c.F.L)}]`,
            '',
            u !== null ? `Перегин: u* = −a₂/3a₃ = ${f4(u)}\n         точка ${pt(arcPoint(c, u))}` : 'Перегину немає — дуга опукла',
            `Стрілка прогину: |v|max = ${f4(Math.abs(sg.v))} (u = ${f4(sg.u)})`,
            `Довжина дуги s = ∫√(1+v′²)du = ${f4(arcLength(c))}`,
            '',
            `Реперні точки: T_A = ${pt(hA)}`,
            `               T_B = ${pt(hB)}`,
            '',
            `Вузол A: ${jointText(p, S.sel.i)}`,
            `Вузол B: ${jointText(p, nextIdx(p, S.sel.i))}`
        ].join('\n');
    }
    const T = S.T;
    $('mInfo').textContent = 'Матриця T (P′ = P·T):\n' + T.map(r => r.map(v => f3(v).padStart(9)).join('')).join('\n');
    const e = eased();
    $('mixOut').textContent = S.morph.s.toFixed(3);
    $('morphNote').hidden = e === 0;
}

/* ----------------------------------------------- 7. анімація переходу */
function morphTick(now) {
    if (!S.morph.on) return;
    const dt = (now - S.morph.last) / 1000; S.morph.last = now;
    S.morph.s += S.morph.dir * dt * +$('mSpeed').value * 0.07;
    if (S.morph.s >= 1) { S.morph.s = 1; S.morph.dir = -1; }
    if (S.morph.s <= 0) { S.morph.s = 0; S.morph.dir = 1; }
    $('mixRange').value = S.morph.s;
    render();
    requestAnimationFrame(morphTick);
}
function setMorph(on) {
    S.morph.on = on;
    $('btnMorph').innerHTML = on ? '■ Зупинити анімацію <kbd>Space</kbd>' : '▶ Запустити анімацію <kbd>Space</kbd>';
    if (on) { S.morph.last = performance.now(); requestAnimationFrame(morphTick); }
}

/* -------------------------------------------- 8. редагування мишею */
const hitKey = h => h ? `${h.kind}:${h.p}:${h.i}` : null;
function pick(x, y) {
    let best = null, bd = 9;
    for (const h of S.hit) { const d = Math.hypot(h.q[0] - x, h.q[1] - y); if (d < bd) { bd = d; best = h; } }
    return best;
}
function pickCurve(x, y) {
    let best = null, bd = 8;
    for (const c of S.curves) for (const q of c.pts) { const d = Math.hypot(q[0] - x, q[1] - y); if (d < bd) { bd = d; best = c; } }
    return best;
}
/** перетягування: екран → світ → обернене перетворення T⁻¹ → координати моделі */
function dragTo(h, x, y) {
    const m = toTransform(fromScr(x, y), S.Ti), p = S.paths[h.p];
    if (h.kind === 'node') {
        // напрями дотичних у самому вузлі та в сусідніх гладких вузлах фіксуються до руху
        const n = p.P.length, near = [h.i - 1, h.i, h.i + 1].map(k => (k + n) % n).filter((k, i, a) => a.indexOf(k) === i && isSmooth(p, k));
        const keep = near.map(k => [k, gammaOut(p, k)]);
        p.P[h.i] = [+m[0].toFixed(3), +m[1].toFixed(3)];
        keep.forEach(([k, gam]) => setTangent(p, k, gam));
        keep.forEach(([k]) => enforceG1(p, k, 'mid'));
    } else {
        const F = chordFrame(p.P[h.i], p.P[nextIdx(p, h.i)]), [u, v] = toLocal(F, m);
        if (h.kind === 'hA') {
            p.ang[h.i][0] = +clamp(deg(Math.atan(v / Math.max(u, F.L * 0.02) / S.lam)), -ALIM, ALIM).toFixed(2);
            enforceG1(p, h.i, 'out');                          // T_B попередньої дуги повертається навколо вузла
        } else {
            p.ang[h.i][1] = +clamp(deg(Math.atan(-v / Math.max(F.L - u, F.L * 0.02) / S.lam)), -ALIM, ALIM).toFixed(2);
            enforceG1(p, nextIdx(p, h.i), 'in');               // T_A наступної дуги
        }
        S.sel = { p: h.p, i: h.i };
    }
    S.morph.target = null;
}
function statusFor(h, x, y) {
    if (!h) { const w = fromScr(x, y); return `x = ${f3(w[0])}   y = ${f3(w[1])}`; }
    const p = S.paths[h.p];
    if (h.kind === 'node') return `${!isJoint(p, h.i) ? 'кінцева точка' : p.brk[h.i] ? 'точка зламу' : 'вузлова точка (G1)'} ${h.i + 1} · ${p.name} · ${pt(p.P[h.i])}${isJoint(p, h.i) ? ' · подвійний клік або B — змінити тип' : ''}`;
    return `реперна точка T_${h.kind === 'hA' ? 'A' : 'B'} дуги ${h.i + 1} · ${p.name} · ${h.kind === 'hA' ? 'α' : 'β'} = ${p.ang[h.i][h.kind === 'hA' ? 0 : 1]}°`;
}

/* ---------------------------------------------------- 9. інтерфейс */
const num = id => { const v = parseFloat($(id).value); return Number.isFinite(v) ? v : 0; };
function fillArcSelect() {
    $('arcSel').innerHTML = S.paths.map((p, pi) => `<optgroup label="${p.name}">` +
        Array.from({ length: segCount(p) }, (_, i) => `<option value="${pi}:${i}">${p.name} · дуга ${i + 1}</option>`).join('') + '</optgroup>').join('');
}
function stepArc(d) {
    const list = S.paths.flatMap((p, pi) => Array.from({ length: segCount(p) }, (_, i) => [pi, i]));
    let k = list.findIndex(([a, b]) => a === S.sel.p && b === S.sel.i);
    k = (k + d + list.length) % list.length; S.sel = { p: list[k][0], i: list[k][1] }; render();
}
function setAngles(fn) {
    const p = S.paths[S.sel.p], a = p.ang[S.sel.i];
    fn(a); a[0] = clamp(a[0], -ALIM, ALIM); a[1] = clamp(a[1], -ALIM, ALIM);
    enforceG1(p, S.sel.i, 'out'); enforceG1(p, nextIdx(p, S.sel.i), 'in');
    S.morph.target = null; render();
}
/** перемкнути тип стикового вузла: вузлова точка ⇄ точка зламу */
function toggleJoint(pi, k) {
    const p = S.paths[pi];
    if (!isJoint(p, k)) return;
    p.brk[k] = !p.brk[k];
    enforceG1(p, k, 'mid');                                   // новий гладкий вузол одразу вирівнюється
    S.morph.target = null; render();
}
function setAllJoints(fn) {
    S.paths.forEach(p => { p.brk = p.P.map((_, k) => isJoint(p, k) && fn(p, k)); p.P.forEach((_, k) => enforceG1(p, k, 'mid')); });
    S.morph.target = null; render();
}
function fitView() {
    const T = Tcur(), pts = currentGeometry().flatMap(p => p.P.map(q => toTransform(q, T)));
    const xs = pts.map(q => q[0]), ys = pts.map(q => q[1]);
    const x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys);
    S.sc = clamp(Math.min((W - 60) / (x1 - x0 || 1), (H - 60) / (y1 - y0 || 1)), 6, 160);
    S.ox = W / 2 - (x0 + x1) / 2 * S.sc; S.oy = H / 2 + (y0 + y1) / 2 * S.sc;
}
function showTab(name) {
    document.querySelectorAll('#tabs button').forEach(b => b.classList.toggle('on', b.dataset.tab === name));
    document.querySelectorAll('.pane').forEach(p => p.hidden = p.id !== 'pane-' + name);
}
function setLam(v) {
    S.lam = clamp(v, 0, 1.6); $('lam').value = $('lamRange').value = S.lam;
    S.paths.forEach(p => p.P.forEach((_, k) => enforceG1(p, k, 'mid')));   // λ змінює нахили нерівномірно — G1 відновлюється
    render();
}

function bind() {
    document.querySelectorAll('#tabs button').forEach(b => b.onclick = () => showTab(b.dataset.tab));
    for (const [id, key] of [['showPoly', 'poly'], ['showNodes', 'nodes'], ['showTang', 'tang'], ['showFrames', 'frames'], ['showInfl', 'infl'], ['showFill', 'fill'], ['showGrid', 'grid']])
        $(id).onchange = e => { S.show[key] = e.target.checked; render(); };
    $('tolRange').oninput = () => { S.tol = +$('tolRange').value; $('tolOut').textContent = S.tol + '°'; };
    $('btnAuto').onclick = () => { S.paths.forEach(p => classify(p, S.tol)); S.morph.target = null; render(); };
    $('btnAllSmooth').onclick = () => setAllJoints(() => false);
    $('btnAllBreak').onclick = () => setAllJoints(() => true);
    $('lam').oninput = () => setLam(num('lam'));
    $('lamRange').oninput = () => setLam(parseFloat($('lamRange').value));
    $('btnDefault').onclick = () => { S.lam = 1; loadContour(STORM_CONTOUR); setLam(1); };
    $('btnFit').onclick = () => { fitView(); render(); };
    $('btnExport').onclick = () => {
        const data = { method: 'cubic-parabola-arcs', variant: 1, lambda: S.lam, contour: S.paths.map(p => ({ id: p.id, name: p.name, closed: p.closed, nodes: p.P.map((q, i) => p.ang[i] ? [...q, ...p.ang[i]] : q), breaks: p.brk.flatMap((b, i) => b ? [i] : []) })) };
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([JSON.stringify(data, null, 1)], { type: 'application/json' }));
        a.download = 'storm_contour.json'; a.click(); URL.revokeObjectURL(a.href);
    };
    $('fileIn').onchange = async e => {
        const f = e.target.files[0]; if (!f) return;
        try { const d = JSON.parse(await f.text()); S.lam = d.lambda ?? 1; loadContour(d.contour); setLam(S.lam); fitView(); render(); }
        catch (err) { alert('Не вдалося прочитати файл контуру: ' + err.message); }
        e.target.value = '';
    };

    // вибрана дуга
    $('arcSel').onchange = () => { const [a, b] = $('arcSel').value.split(':').map(Number); S.sel = { p: a, i: b }; render(); };
    $('arcPrev').onclick = () => stepArc(-1);
    $('arcNext').onclick = () => stepArc(1);
    $('al').oninput = () => setAngles(a => a[0] = num('al'));
    $('be').oninput = () => setAngles(a => a[1] = num('be'));
    $('alRange').oninput = () => setAngles(a => a[0] = +$('alRange').value);
    $('beRange').oninput = () => setAngles(a => a[1] = +$('beRange').value);
    $('btnFlat').onclick = () => setAngles(a => { a[0] = 0; a[1] = 0; });
    $('btnSym').onclick = () => setAngles(a => { a[1] = -a[0]; });
    $('btnFlip').onclick = () => setAngles(a => { a[0] = -a[0]; a[1] = -a[1]; });

    // анімація
    $('mixRange').oninput = () => { S.morph.s = +$('mixRange').value; render(); };
    $('btnMorph').onclick = () => setMorph(!S.morph.on);
    $('mEase').onchange = $('mGhost').onchange = render;

    // перетворення
    const moveRead = () => {
        S.shift = [num('shx'), num('shy')]; S.rot = { x: num('rx'), y: num('ry'), a: num('ra') };
        S.mirror = $('mirror').checked; $('raRange').value = S.rot.a; render();
    };
    for (const id of ['shx', 'shy', 'rx', 'ry', 'ra']) $(id).oninput = moveRead;
    $('mirror').onchange = moveRead;
    $('raRange').oninput = () => { $('ra').value = $('raRange').value; moveRead(); };
    $('btnMoveReset').onclick = () => { for (const id of ['shx', 'shy', 'rx', 'ry', 'ra']) $(id).value = 0; $('mirror').checked = false; moveRead(); };

    // миша: перетягування точок, панорамування, вибір дуги, масштаб
    let drag = null;
    const pos = e => { const r = cv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
    cv.addEventListener('pointerdown', e => {
        const [x, y] = pos(e);
        if (e.shiftKey) { const w = fromScr(x, y); $('rx').value = +w[0].toFixed(2); $('ry').value = +w[1].toFixed(2); moveRead(); return; }
        const h = pick(x, y);
        drag = h ? { h } : { pan: true, x, y, ox: S.ox, oy: S.oy, moved: 0 };
        cv.setPointerCapture(e.pointerId); cv.classList.add('grab');
    });
    cv.addEventListener('pointermove', e => {
        const [x, y] = pos(e);
        if (!drag) {
            const h = pick(x, y);
            if (hitKey(h) !== S.hover) { S.hover = hitKey(h); render(); }
            cv.classList.toggle('over', !!h);
            $('status').textContent = statusFor(h, x, y);
            return;
        }
        if (drag.h) { S.hover = hitKey(drag.h); dragTo(drag.h, x, y); render(); $('status').textContent = statusFor(drag.h, x, y); }
        else { drag.moved = Math.max(drag.moved, Math.hypot(x - drag.x, y - drag.y)); S.ox = drag.ox + x - drag.x; S.oy = drag.oy + y - drag.y; render(); }
    });
    cv.addEventListener('pointerup', e => {
        const [x, y] = pos(e);
        if (drag && drag.pan && drag.moved < 4) { const c = pickCurve(x, y); if (c) { S.sel = { p: c.p, i: c.i }; showTab('arc'); render(); } }
        drag = null; cv.classList.remove('grab');
    });
    cv.addEventListener('dblclick', e => {
        const [x, y] = pos(e), h = pick(x, y);
        if (h && h.kind === 'node') { toggleJoint(h.p, h.i); $('status').textContent = statusFor(h, x, y); }
    });
    cv.addEventListener('wheel', e => {
        e.preventDefault();
        const [x, y] = pos(e), k = e.deltaY < 0 ? 1.12 : 1 / 1.12, sc = clamp(S.sc * k, 6, 160), r = sc / S.sc;
        S.ox = x - (x - S.ox) * r; S.oy = y - (y - S.oy) * r; S.sc = sc; render();
    }, { passive: false });
    window.addEventListener('keydown', e => {
        if (/INPUT|SELECT/.test(e.target.tagName)) return;
        if (e.key === 'h' || e.key === 'H' || e.key === 'р' || e.key === 'Р') { $('showPoly').checked = S.show.poly = !S.show.poly; render(); }
        if (e.code === 'Space') { e.preventDefault(); setMorph(!S.morph.on); }
        if (/^[bBиИ]$/.test(e.key) && S.hover?.startsWith('node')) { const [, p, i] = S.hover.split(':').map(Number); toggleJoint(p, i); }
        if (e.key === 'ArrowRight') stepArc(1);
        if (e.key === 'ArrowLeft') stepArc(-1);
    });
    window.addEventListener('resize', resize);
}
function resize() {
    const r = $('stageBox').getBoundingClientRect();
    dpr = window.devicePixelRatio || 1; W = r.width; H = r.height;
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    render();
}

/** імітація перетягування точки (для знімків): світові координати → екран → dragTo */
function dragQuery(kind, p, i, x, y) {
    S.T = Tcur(); S.Ti = inv3(S.T);
    const q = toScr(toTransform([x, y], S.T));
    dragTo({ kind, p, i }, q[0], q[1]);
}

/* початковий стан з адресного рядка (?s={json}) — для знімків екрана у звіті */
function applyQuery() {
    const q = new URLSearchParams(location.search).get('s'); if (!q) return;
    try {
        const s = JSON.parse(q);
        if (s.lam !== undefined) { S.lam = s.lam; $('lam').value = $('lamRange').value = s.lam; }
        if (s.show) for (const k in s.show) { S.show[k] = s.show[k]; const id = { tang: 'showTang', poly: 'showPoly', nodes: 'showNodes', frames: 'showFrames', infl: 'showInfl', fill: 'showFill', grid: 'showGrid' }[k]; if (id) $(id).checked = s.show[k]; }
        if (s.sel) S.sel = { p: s.sel[0], i: s.sel[1] };
        if (s.nodes) for (const [p, i, x, y] of s.nodes) S.paths[p].P[i] = [x, y];
        if (s.ang) for (const [p, i, a, b] of s.ang) S.paths[p].ang[i] = [a, b];
        if (s.brk) for (const [p, i] of s.brk) toggleJoint(p, i);
        if (s.drag) for (const [kind, p, i, x, y] of s.drag) dragQuery(kind, p, i, x, y);
        if (s.mix !== undefined) { S.morph.s = s.mix; $('mixRange').value = s.mix; }
        if (s.ghost) $('mGhost').checked = true;
        if (s.shift) { $('shx').value = s.shift[0]; $('shy').value = s.shift[1]; }
        if (s.rot) { $('rx').value = s.rot.x; $('ry').value = s.rot.y; $('ra').value = s.rot.a; }
        if (s.mirror) $('mirror').checked = true;
        S.shift = [num('shx'), num('shy')]; S.rot = { x: num('rx'), y: num('ry'), a: num('ra') }; S.mirror = $('mirror').checked; $('raRange').value = S.rot.a;
        if (s.tab) showTab(s.tab);
        if (s.anim) setTimeout(() => setMorph(true), 0);
        S.refit = s.refit;
    } catch (e) { /* некоректний запит ігноруємо */ }
}

loadContour(STORM_CONTOUR);
bind(); applyQuery();
{ const r = $('stageBox').getBoundingClientRect(); W = r.width; H = r.height; }
fitView(); resize();
if (S.refit) { fitView(); render(); }
