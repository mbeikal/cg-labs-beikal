'use strict';
/* ======================================================================
 *  Лабораторна робота №6 · Геометричне моделювання поверхонь, заданих
 *  у векторно-параметричній формі · Варіант 1 — «Часник».
 *                                                Бейкал Михайло Олександрович
 *
 *  Базова поверхня — сфера радіуса R (u — довгота, v — широта):
 *        x_ш = R·cos v·cos u,   y_ш = R·cos v·sin u,   z_ш = R·sin v,
 *        u ∈ [0°; 360°],  v ∈ [−90°; 90°].
 *  Поверхня «Часник» (за завданням a = 0,5, m = 2, p = 5, h = 1):
 *        x = x_ш·(1 + a·|sin(m·u)|),   y = y_ш·(1 + a·|sin(m·u)|),
 *        z = z_ш + h·R·(v / 90°)^p,  якщо v > 0;   z = z_ш,  якщо v ≤ 0.
 *  Поверхня будується UV-сіткою: лінії u = const та v = const.
 *
 *  На поверхню наноситься контур №30 «Гроза» з лаб. №3 (дуги кубічних
 *  парабол): кожна точка контуру (x, y) повертається на кут θ і
 *  масштабується в σ разів навколо pivot-точки контуру, а потім стає
 *  параметрами поверхні  u = u₀ + Δu + λ(x − x_c),  v = v₀ + Δv + λ(y − y_c).
 *  Тому контур завжди лежить на поверхні — і під час зміни параметрів,
 *  і під час евклідових перетворень (сітка та контур проходять через
 *  одну матрицю моделі). Відображення — диметрія на y = 0 з лаб. №5.
 *  Стиль — функціональний (як у лаб. 1–5): чисті функції + об'єкт стану S.
 * ==================================================================== */

const PI = Math.PI;
const $ = id => document.getElementById(id);
const rad = d => d * PI / 180;
const deg = r => r * 180 / PI;
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const num = (id, def = 0) => { const v = parseFloat($(id).value); return Number.isFinite(v) ? v : def; };
const f3 = v => (Math.abs(v) < 5e-4 ? 0 : v).toFixed(3);

/* ------------------------------------------ 1. матриці 4×4 (P′ = P·M) — з лаб. 5 */
function mul(A, B) {
    const o = new Array(16).fill(0);
    for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) for (let k = 0; k < 4; k++) o[r * 4 + c] += A[r * 4 + k] * B[k * 4 + c];
    return o;
}
const chain = (...Ms) => Ms.reduce(mul);
const apply = (p, M) => [0, 1, 2, 3].map(c => p[0] * M[c] + p[1] * M[4 + c] + p[2] * M[8 + c] + M[12 + c]);
const Tr = (x, y, z) => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, x, y, z, 1];
const Rx = a => { const c = Math.cos(rad(a)), s = Math.sin(rad(a)); return [1, 0, 0, 0, 0, c, s, 0, 0, -s, c, 0, 0, 0, 0, 1]; };
const Ry = a => { const c = Math.cos(rad(a)), s = Math.sin(rad(a)); return [c, 0, -s, 0, 0, 1, 0, 0, s, 0, c, 0, 0, 0, 0, 1]; };
const Rz = a => { const c = Math.cos(rad(a)), s = Math.sin(rad(a)); return [c, s, 0, 0, -s, c, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]; };
const Py0 = () => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const norm = a => { const l = Math.hypot(...a) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };

/* ------------------------------------------ 2. диметрія на y = 0 (лаб. 5) */
function betaFor(alpha, pair, quad) {
    const sa = Math.sin(rad(alpha)), ca = Math.cos(rad(alpha));
    let b0;
    if (pair === 'xz') b0 = deg(Math.asin(clamp(sa / ca, -1, 1)));
    else if (pair === 'yz') b0 = deg(Math.asin(Math.sqrt(clamp(Math.cos(2 * rad(alpha)) / (ca * ca), 0, 1))));
    else b0 = 45;
    return [b0, -b0, 180 - b0, b0 - 180][quad];
}
const viewRot = P => mul(Rz(P.beta), Rx(P.alpha));
const projMatrix = P => mul(viewRot(P), Py0());

/* ------------------------------------------ 3. поверхня «Часник» */
/** точка поверхні в локальній системі; u, v — у градусах */
function garlic(u, v, q) {
    const cu = Math.cos(rad(u)), su = Math.sin(rad(u)), cv = Math.cos(rad(v)), sv = Math.sin(rad(v));
    const k = 1 + q.a * Math.abs(Math.sin(q.m * rad(u)));
    const z = q.R * sv + (v > 0 ? q.h * q.R * Math.pow(v / 90, q.p) : 0);
    return [q.R * cv * cu * k, q.R * cv * su * k, z];
}
/** нормаль — векторний добуток частинних похідних (центральні різниці) */
function garlicNormal(u, v, q) {
    const e = 0.05, vv = clamp(v, -89.9, 89.9);
    const du = garlic(u + e, vv, q).map((c, i) => c - garlic(u - e, vv, q)[i]);
    const dv = garlic(u, Math.min(90, vv + e), q).map((c, i) => c - garlic(u, Math.max(-90, vv - e), q)[i]);
    return norm(cross(du, dv));
}

/* ------------------------------------------ 4. контур «Гроза» з лаб. 3 */
function chordFrame(A, B) {
    const dx = B[0] - A[0], dy = B[1] - A[1], L = Math.hypot(dx, dy) || 1e-9;
    return { A, L, u: [dx / L, dy / L], v: [-dy / L, dx / L] };
}
/** дуга кубічної параболи v(u) = a₃u³ + a₂u² + a₁u у системі хорди */
function cubicArcPoints(A, B, al, be, n) {
    const F = chordFrame(A, B), kA = Math.tan(rad(al)), kB = Math.tan(rad(be));
    const a3 = (kA + kB) / (F.L * F.L), a2 = -(2 * kA + kB) / F.L, a1 = kA;
    return Array.from({ length: n + 1 }, (_, i) => {
        const u = F.L * i / n, v = ((a3 * u + a2) * u + a1) * u;
        return [A[0] + F.u[0] * u + F.v[0] * v, A[1] + F.u[1] * u + F.v[1] * v];
    });
}
/** ламані ділянок контуру (щільна дискретизація дуг) */
const STORM = STORM_CONTOUR.map(sp => {
    const P = sp.nodes.map(r => [r[0], r[1]]), n = sp.closed ? P.length : P.length - 1, pts = [];
    for (let i = 0; i < n; i++) {
        const seg = cubicArcPoints(P[i], P[(i + 1) % P.length], sp.nodes[i][2] ?? 0, sp.nodes[i][3] ?? 0, 10);
        pts.push(...(i ? seg.slice(1) : seg));
    }
    return { id: sp.id, name: sp.name, pts };
});
const allPts = STORM.flatMap(p => p.pts);
const BOX = { x0: Math.min(...allPts.map(p => p[0])), x1: Math.max(...allPts.map(p => p[0])), y0: Math.min(...allPts.map(p => p[1])), y1: Math.max(...allPts.map(p => p[1])) };
const PIVOT = [(BOX.x0 + BOX.x1) / 2, (BOX.y0 + BOX.y1) / 2];

/** точка контуру → параметри (u, v) поверхні (з перетвореннями відносно UV-сітки) */
function toUV(p, T) {
    const c = Math.cos(rad(T.th)), s = Math.sin(rad(T.th)), dx = (p[0] - PIVOT[0]) * T.sg, dy = (p[1] - PIVOT[1]) * T.sg;
    return [T.u0 + T.du + T.lam * (c * dx - s * dy), T.v0 + T.dv + T.lam * (s * dx + c * dy)];
}

/* ------------------------------------------ 5. стан */
const SURF0 = { R: 3, a: 0.5, m: 2, p: 5, h: 1, nu: 48, nv: 28 };
const TEX0 = { u0: 292, v0: 0, du: 0, dv: 0, th: 0, sg: 1, lam: 5.2 };
const PLACE = [0, 0, 0];
const S = {
    q: { ...SURF0 },
    tex: { ...TEX0 },
    model: Tr(...PLACE),
    proj: { alpha: 19.4712, pair: 'xz', quad: 1, beta: 0 },
    show: { fill: false, grid: true, hide: true, axes: true, pivot: true, uv: true },
    view: { sc: 62, ox: 0, oy: 0 },
    anim: { on: false, phase: 0, frames: 0, base: null },
    drag: null
};

/* ------------------------------------------ 6. сцена */
const cv = $('stage'), g = cv.getContext('2d');
let W = 0, H = 0, dpr = 1;
function resize() {
    dpr = window.devicePixelRatio || 1;
    const r = cv.getBoundingClientRect(); W = r.width; H = r.height;
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    if (!S.view.ox) { S.view.ox = W * 0.5; S.view.oy = H * 0.6; }
    draw();
}
const toPx = q => [S.view.ox + q[0] * S.view.sc, S.view.oy - q[2] * S.view.sc];
const COL = { x: '#ef4444', y: '#22c55e', z: '#3b82f6' };
function arrow(a, b, color, width = 1.6, dash = []) {
    g.save(); g.strokeStyle = color; g.fillStyle = color; g.lineWidth = width; g.setLineDash(dash);
    g.beginPath(); g.moveTo(...a); g.lineTo(...b); g.stroke(); g.setLineDash([]);
    const ang = Math.atan2(b[1] - a[1], b[0] - a[0]), L = 9;
    if (!dash.length) { g.beginPath(); g.moveTo(...b); g.lineTo(b[0] - L * Math.cos(ang - 0.35), b[1] - L * Math.sin(ang - 0.35)); g.lineTo(b[0] - L * Math.cos(ang + 0.35), b[1] - L * Math.sin(ang + 0.35)); g.fill(); }
    g.restore();
}

/** вузли UV-сітки у світовій системі */
function buildGrid() {
    const { nu, nv } = S.q, G = [];
    for (let j = 0; j <= nv; j++) {
        const row = [], v = -90 + 180 * j / nv;
        for (let i = 0; i <= nu; i++) row.push(apply([...garlic(360 * i / nu, v, S.q), 1], S.model).slice(0, 3));
        G.push(row);
    }
    return G;
}
/** контур на поверхні: ламані у світовій системі + ознака видимості кожної точки */
function buildContour(toViewer) {
    const lin = S.model, out = [];
    for (const part of STORM) {
        let run = [];
        for (const p of part.pts) {
            const [u, v] = toUV(p, S.tex);
            if (v < -90 || v > 90) { if (run.length > 1) out.push(run); run = []; continue; }
            const w = apply([...garlic(u, v, S.q), 1], S.model).slice(0, 3);
            const nl = garlicNormal(u, v, S.q), n = [0, 1, 2].map(c => nl[0] * lin[c] + nl[1] * lin[4 + c] + nl[2] * lin[8 + c]);
            run.push({ w, vis: dot(n, toViewer) > 0, uv: [u, v] });
        }
        if (run.length > 1) out.push(run);
    }
    return out;
}

function draw() {
    if (!W) return;
    S.proj.beta = betaFor(S.proj.alpha, S.proj.pair, S.proj.quad);
    const M = projMatrix(S.proj), R = viewRot(S.proj);
    const toViewer = norm([-R[1], -R[5], -R[9]]);
    const P = w => toPx(apply([...w, 1], M)), depth = w => apply([...w, 1], R)[1];
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.fillStyle = '#0b1220'; g.fillRect(0, 0, W, H);

    const O = P([0, 0, 0]), AX = 6.5;
    const axisEnd = (k, s) => { const e = [0, 0, 0]; e[k] = s * AX; return P(e); };
    if (S.show.axes) ['x', 'y', 'z'].forEach((n, k) => arrow(O, axisEnd(k, -0.5), COL[n], 1, [4, 4]));

    const G = buildGrid(), Gs = G.map(r => r.map(P)), C = buildContour(toViewer);
    const { nu, nv } = S.q;

    if (S.show.fill) {
        /* алгоритм художника для комірок сітки; контур — поверх, лише лицьова частина
         * (точка контуру видима, якщо нормаль поверхні в ній напрямлена до спостерігача) */
        const items = [];
        const L = norm([toViewer[0] - 0.4, toViewer[1] + 0.2, toViewer[2] + 0.6]);
        for (let j = 0; j < nv; j++) for (let i = 0; i < nu; i++) {
            const q = [G[j][i], G[j][i + 1], G[j + 1][i + 1], G[j + 1][i]];
            const n = norm(cross([0, 1, 2].map(c => q[2][c] - q[0][c]), [0, 1, 2].map(c => q[3][c] - q[1][c])));
            items.push({ d: q.reduce((s, w) => s + depth(w), 0) / 4, cell: [Gs[j][i], Gs[j][i + 1], Gs[j + 1][i + 1], Gs[j + 1][i]], n });
        }
        items.sort((a, b) => b.d - a.d);
        for (const it of items) {
            const front = dot(it.n, toViewer) >= 0, lit = 0.3 + 0.7 * Math.abs(dot(it.n, L));
            const base = front ? [214, 196, 170] : [120, 92, 140];
            g.fillStyle = `rgb(${base.map(c => Math.round(c * lit)).join(',')})`;
            g.beginPath(); it.cell.forEach((p, k) => k ? g.lineTo(...p) : g.moveTo(...p)); g.closePath(); g.fill();
            if (S.show.grid) { g.strokeStyle = 'rgba(30,27,46,.55)'; g.lineWidth = 0.7; g.stroke(); }
        }
        g.strokeStyle = '#c026d3'; g.lineWidth = 2.6; g.lineCap = 'round';
        for (const run of C) for (let k = 1; k < run.length; k++) {
            if (!(run[k - 1].vis && run[k].vis)) continue;
            g.beginPath(); g.moveTo(...P(run[k - 1].w)); g.lineTo(...P(run[k].w)); g.stroke();
        }
    } else {
        if (S.show.grid) {
            g.strokeStyle = 'rgba(203,213,225,.55)'; g.lineWidth = 0.8;
            for (let j = 0; j <= nv; j++) { g.beginPath(); Gs[j].forEach((p, i) => i ? g.lineTo(...p) : g.moveTo(...p)); g.stroke(); }
            for (let i = 0; i <= nu; i++) { g.beginPath(); Gs.forEach((r, j) => j ? g.lineTo(...r[i]) : g.moveTo(...r[i])); g.stroke(); }
        }
        g.lineCap = 'round'; g.lineJoin = 'round';
        for (const run of C) for (let k = 1; k < run.length; k++) {
            const vis = run[k - 1].vis && run[k].vis;
            if (!vis && S.show.hide) { g.setLineDash([3, 4]); g.strokeStyle = 'rgba(232,121,249,.45)'; g.lineWidth = 1.2; }
            else { g.setLineDash([]); g.strokeStyle = '#e879f9'; g.lineWidth = 2.4; }
            g.beginPath(); g.moveTo(...P(run[k - 1].w)); g.lineTo(...P(run[k].w)); g.stroke();
        }
        g.setLineDash([]);
    }

    if (S.show.axes) {
        ['x', 'y', 'z'].forEach((n, k) => { const e = axisEnd(k, 1); arrow(O, e, COL[n], 1.8); g.fillStyle = COL[n]; g.font = 'italic 600 15px Cambria, serif'; g.fillText(n.toUpperCase(), e[0] + 6, e[1] - 6); });
    }
    if (S.show.pivot) {
        const o = apply([0, 0, 0, 1], S.model), c = P(o);
        g.fillStyle = '#fde047'; g.strokeStyle = '#0b1220'; g.lineWidth = 2;
        g.beginPath(); g.arc(c[0], c[1], 4.5, 0, 2 * PI); g.fill(); g.stroke();
        g.font = 'italic 600 14px Cambria, serif'; g.fillText('O′', c[0] + 8, c[1] + 14);
        const [pu, pv] = [S.tex.u0 + S.tex.du, S.tex.v0 + S.tex.dv];
        if (pv >= -90 && pv <= 90) {
            const pp = P(apply([...garlic(pu, pv, S.q), 1], S.model).slice(0, 3));
            g.strokeStyle = '#fde047'; g.lineWidth = 1.6;
            g.beginPath(); g.moveTo(pp[0] - 7, pp[1]); g.lineTo(pp[0] + 7, pp[1]); g.moveTo(pp[0], pp[1] - 7); g.lineTo(pp[0], pp[1] + 7); g.stroke();
        }
    }
    if (S.show.uv) drawUV(C);
    $('insets').hidden = !S.show.uv;
    report(M, C);
}

/* площина параметрів: прямокутник [0; 360] × [−90; 90] і контур у ньому */
function drawUV(C) {
    const c = $('vUV'), x = c.getContext('2d'), w = c.width, h = c.height, m = 8;
    x.fillStyle = '#0b1220'; x.fillRect(0, 0, w, h);
    const X = u => m + (((u % 360) + 360) % 360) / 360 * (w - 2 * m), Y = v => h - m - (v + 90) / 180 * (h - 2 * m);
    x.strokeStyle = '#22304d'; x.lineWidth = 1;
    for (let i = 0; i <= 8; i++) { x.beginPath(); x.moveTo(X(45 * i - (i === 8 ? 1e-6 : 0)), Y(-90)); x.lineTo(X(45 * i - (i === 8 ? 1e-6 : 0)), Y(90)); x.stroke(); }
    for (let j = 0; j <= 4; j++) { x.beginPath(); x.moveTo(m, Y(-90 + 45 * j)); x.lineTo(w - m, Y(-90 + 45 * j)); x.stroke(); }
    x.strokeStyle = '#e879f9'; x.lineWidth = 1.2;
    for (const run of C) for (let k = 1; k < run.length; k++) {
        const a = run[k - 1].uv, b = run[k].uv;
        if (Math.abs(X(a[0]) - X(b[0])) > w / 2) continue;                // розрив на шві u = 0 / 360°
        x.beginPath(); x.moveTo(X(a[0]), Y(a[1])); x.lineTo(X(b[0]), Y(b[1])); x.stroke();
    }
    x.fillStyle = '#8da0c4'; x.font = '10px Consolas, monospace';
    x.fillText('u→', w - 24, h - 12); x.fillText('v↑', 10, 18);
}

/* ------------------------------------------ 7. панелі */
const matStr = M => Array.from({ length: 4 }, (_, r) => '│' + [0, 1, 2, 3].map(c => f3(M[r * 4 + c]).padStart(8)).join('') + ' │').join('\n');
/** довжина контуру на поверхні та в площині (для порівняння) */
function lengths(C) {
    let L3 = 0; for (const run of C) for (let k = 1; k < run.length; k++) L3 += Math.hypot(...[0, 1, 2].map(c => run[k].w[c] - run[k - 1].w[c]));
    let L2 = 0; for (const part of STORM) for (let k = 1; k < part.pts.length; k++) L2 += Math.hypot(part.pts[k][0] - part.pts[k - 1][0], part.pts[k][1] - part.pts[k - 1][1]);
    return [L3, L2];
}
function report(M, C) {
    const q = S.q, [L3, L2] = lengths(C);
    $('stats').textContent = [
        `UV-сітка: ${q.nu} × ${q.nv} комірок, вузлів ${(q.nu + 1) * (q.nv + 1)}`,
        `зубчиків 2m = ${2 * q.m}, висота з хвостиком ${(q.R * (1 + q.h)).toFixed(2)}`,
        `контур: ${STORM.length} ділянок, ${allPts.length} точок`,
        `довжина контуру на площині  ${L2.toFixed(2)}`,
        `довжина контуру на поверхні ${L3.toFixed(2)}`
    ].join('\n');
    const T = S.tex;
    $('tInfo').textContent = `pivot контуру (x_c; y_c) = (${PIVOT[0].toFixed(2)}; ${PIVOT[1].toFixed(2)})\n` +
        `центр на поверхні: u = ${(T.u0 + T.du).toFixed(1)}°, v = ${(T.v0 + T.dv).toFixed(1)}°\n` +
        `габарит у параметрах: ${((BOX.x1 - BOX.x0) * T.lam * T.sg).toFixed(1)}° × ${((BOX.y1 - BOX.y0) * T.lam * T.sg).toFixed(1)}°`;
    $('mInfo').textContent = matStr(S.model);
    $('pInfo').textContent = `${matStr(M)}\n\nα = ${S.proj.alpha.toFixed(2)}°, β = ${S.proj.beta.toFixed(2)}°`;
    $('status').textContent = `a = ${q.a.toFixed(2)}  m = ${q.m}  p = ${q.p.toFixed(1)}  h = ${q.h.toFixed(2)}  R = ${q.R.toFixed(2)} · Δu ${T.du}° Δv ${T.dv}° θ ${T.th}° · α ${S.proj.alpha.toFixed(2)}° β ${S.proj.beta.toFixed(2)}°` + (S.anim.on ? ' · ▶' : '');
    $('aInfo').textContent = `кадр ${S.anim.frames}\n${$('aPar').value} = ${(+q[$('aPar').value]).toFixed(3)}${$('aBoth').checked ? `\nh = ${q.h.toFixed(3)}` : ''}`;
}

/* ------------------------------------------ 8. евклідові перетворення поверхні */
function eucl(t, r) {
    const C = apply([0, 0, 0, 1], S.model);
    return chain(Tr(-C[0], -C[1], -C[2]), Rx(r[0]), Ry(r[1]), Rz(r[2]), Tr(C[0], C[1], C[2]), Tr(...t));
}
const applyOffsets = () => { S.model = mul(S.model, eucl([num('tX'), num('tY'), num('tZ')], [num('rX'), num('rY'), num('rZ')])); draw(); };

/* ------------------------------------------ 9. анімація параметрів рівняння */
function animStep() {
    const A = S.anim, key = $('aPar').value, lo = num('aMin'), hi = num('aMax');
    A.phase += num('aSpeed', 4) * 0.01; A.frames++;
    const s = (1 - Math.cos(A.phase)) / 2;
    S.q[key] = lo + (hi - lo) * s;
    if (key === 'm') S.q.m = Math.round(S.q.m * 2) / 2;
    if ($('aBoth').checked && key !== 'h') S.q.h = 0.4 + 1.2 * (1 - s);
    const spin = num('aSpin');
    if (spin) S.model = mul(S.model, eucl([0, 0, 0], [0, 0, spin]));
    syncAll();
}
function loop() { if (!S.anim.on) return; animStep(); draw(); requestAnimationFrame(loop); }
function toggleAnim(on = !S.anim.on) {
    S.anim.on = on;
    $('btnAnim').innerHTML = on ? '■ Зупинити анімацію <kbd>Space</kbd>' : '▶ Запустити анімацію <kbd>Space</kbd>';
    if (on) requestAnimationFrame(loop); else draw();
}

/* ------------------------------------------ 10. інтерфейс */
const BIND = [
    ['sR', S.q, 'R'], ['sA', S.q, 'a'], ['sM', S.q, 'm'], ['sP', S.q, 'p'], ['sH', S.q, 'h'], ['sNu', S.q, 'nu'], ['sNv', S.q, 'nv'],
    ['cU', S.tex, 'du'], ['cV', S.tex, 'dv'], ['cT', S.tex, 'th'], ['cS', S.tex, 'sg'], ['cL', S.tex, 'lam']
];
function syncAll() {
    for (const [id, o, k] of BIND) { $(id).value = +(+o[k]).toFixed(3); $(id + 'r').value = o[k]; }
    $('al').value = +S.proj.alpha.toFixed(4); $('alR').value = S.proj.alpha; $('pair').value = S.proj.pair; $('quad').value = S.proj.quad;
}
for (const [id, , k] of BIND) {
    const obj = () => (['cU', 'cV', 'cT', 'cS', 'cL'].includes(id) ? S.tex : S.q);
    const set = v => { if (!Number.isFinite(v)) return; obj()[k] = clamp(v, +$(id).min, +$(id).max); syncAll(); draw(); };
    $(id).oninput = () => set(parseFloat($(id).value));
    $(id + 'r').oninput = () => set(+$(id + 'r').value);
}
const setAlpha = v => { S.proj.alpha = clamp(v, -45, 45); syncAll(); draw(); };
$('al').oninput = () => setAlpha(num('al'));
$('alR').oninput = () => setAlpha(+$('alR').value);
$('pair').onchange = () => { S.proj.pair = $('pair').value; draw(); };
$('quad').onchange = () => { S.proj.quad = +$('quad').value; draw(); };
$('btnGost').onclick = () => { S.proj.pair = 'xz'; S.proj.quad = 1; setAlpha(deg(Math.asin(1 / 3))); };
$('btnApply').onclick = applyOffsets;
$('btnDefault').onclick = () => { S.model = Tr(...PLACE); Object.assign(S.q, SURF0); syncAll(); draw(); };
$('btnTexReset').onclick = () => { Object.assign(S.tex, TEX0); syncAll(); draw(); };
$('btnAnim').onclick = () => toggleAnim();
$('aPar').onchange = () => {
    const rng = { a: [0.1, 0.9], h: [0, 2], p: [2, 9], m: [1, 4], R: [2.2, 3.6] }[$('aPar').value];
    $('aMin').value = rng[0]; $('aMax').value = rng[1];
};
const showMap = { vFill: 'fill', vGrid: 'grid', vHide: 'hide', vAxes: 'axes', vPivot: 'pivot', vUVi: 'uv' };
Object.entries(showMap).forEach(([id, k]) => { $(id).onchange = () => { S.show[k] = $(id).checked; draw(); }; });
document.querySelectorAll('#tabs button').forEach(b => b.onclick = () => selectTab(b.dataset.tab));
function selectTab(t) {
    document.querySelectorAll('#tabs button').forEach(x => x.classList.toggle('on', x.dataset.tab === t));
    document.querySelectorAll('.pane').forEach(p => p.hidden = p.id !== 'pane-' + t);
}

cv.addEventListener('contextmenu', e => e.preventDefault());
cv.addEventListener('pointerdown', e => { S.drag = { x: e.clientX, y: e.clientY, pan: e.shiftKey || e.button === 2 }; cv.setPointerCapture(e.pointerId); cv.classList.toggle('pan', S.drag.pan); });
cv.addEventListener('pointermove', e => {
    if (!S.drag) return;
    const dx = e.clientX - S.drag.x, dy = e.clientY - S.drag.y; S.drag.x = e.clientX; S.drag.y = e.clientY;
    if (S.drag.pan) { S.view.ox += dx; S.view.oy += dy; draw(); return; }
    if (dx) S.model = mul(S.model, eucl([0, 0, 0], [0, 0, dx * 0.6]));
    setAlpha(S.proj.alpha + dy * 0.15);
});
cv.addEventListener('pointerup', () => { S.drag = null; cv.classList.remove('pan'); });
cv.addEventListener('wheel', e => {
    e.preventDefault();
    const k = Math.exp(-e.deltaY * 0.0012), r = cv.getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top;
    S.view.ox = mx + (S.view.ox - mx) * k; S.view.oy = my + (S.view.oy - my) * k; S.view.sc *= k; draw();
}, { passive: false });
window.addEventListener('keydown', e => {
    if (e.target.tagName === 'INPUT' && e.key !== 'Enter') return;
    if (e.code === 'Space') { e.preventDefault(); toggleAnim(); }
    if (e.key === 'Enter') applyOffsets();
});
window.addEventListener('resize', resize);

/* ?s={...} — відтворюваний стан для знімків екрана */
function fromQuery() {
    const q = new URLSearchParams(location.search).get('s');
    if (!q) return;
    try {
        const o = JSON.parse(q);
        if (o.q) Object.assign(S.q, o.q);
        if (o.tex) Object.assign(S.tex, o.tex);
        if (o.proj) Object.assign(S.proj, o.proj);
        if (o.show) Object.assign(S.show, o.show);
        if (o.view) Object.assign(S.view, o.view);
        for (const op of o.apply || []) S.model = mul(S.model, eucl(op.slice(0, 3), op.slice(3, 6)));
        if (o.offsets) ['tX', 'tY', 'tZ', 'rX', 'rY', 'rZ'].forEach((id, i) => $(id).value = o.offsets[i]);
        if (o.anim) { for (const [id, v] of Object.entries(o.anim)) if ($(id)) { if ($(id).type === 'checkbox') $(id).checked = v; else $(id).value = v; } for (let i = 0; i < (o.anim.frames || 0); i++) animStep(); }
        if (o.tab) selectTab(o.tab);
        Object.entries(showMap).forEach(([id, k]) => $(id).checked = S.show[k]);
    } catch (err) { console.warn('bad ?s=', err); }
}
syncAll();
fromQuery(); syncAll();
resize();
