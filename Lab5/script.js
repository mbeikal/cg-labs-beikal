'use strict';
/* ======================================================================
 *  Лабораторна робота №5 · Проекціювання · Варіант 1
 *  Метод №5 — ДИМЕТРІЯ НА ПЛОЩИНУ y = 0.        Бейкал Михайло Олександрович
 *
 *  Точки записуються рядками в однорідних координатах P = [x y z 1], а всі
 *  перетворення — матрицями 4×4, що множаться справа:  P′ = P · M.
 *  Аксонометрію на площину y = 0 отримуємо так само, як триметрію на z = 0
 *  (лекція 12), але повертаємо навколо осей, що лежать у картинній площині:
 *  спочатку навколо Oz на кут β, потім навколо Ox на кут α, і проекціюємо
 *  ортогонально на y = 0 (обнуляємо другий стовпець):
 *
 *        M = R_z(β)·R_x(α)·M_орт(y=0) = | cos β    0   sin β·sin α   0 |
 *                                       | −sin β   0   cos β·sin α   0 |
 *                                       |   0      0     cos α       0 |
 *                                       |   0      0       0         1 |
 *
 *  Коефіцієнти спотворення — довжини образів ортів:
 *        kx² = cos²β + sin²β·sin²α,  ky² = sin²β + cos²β·sin²α,  kz² = cos²α.
 *  Диметрія — два коефіцієнти рівні. Для kx = kz:  sin²β = sin²α/(1 − sin²α),
 *  тобто sin β = tg α (|α| ≤ 45°); при sin α = 1/3 маємо стандартну диметрію
 *  kx = kz = 0,943, ky = 0,471 (≈ 1 : ½ : 1).
 *
 *  Тіло — гранована «блискавка»: семикутний переріз (bolt.js), витягнутий
 *  уздовж Oy зі звуженням задньої грані. Евклідові перетворення — зсув і
 *  обертання навколо осей, паралельних X, Y, Z, через внутрішню точку C
 *  (центр мас вершин). Видимість граней — відсікання нелицьових граней та
 *  алгоритм художника за глибиною вздовж напряму проекціювання.
 *  Стиль — функціональний (як у лаб. 1–4): чисті функції + об'єкт стану S.
 * ==================================================================== */

const PI = Math.PI;
const $ = id => document.getElementById(id);
const rad = d => d * PI / 180;
const deg = r => r * 180 / PI;
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const num = (id, def = 0) => { const v = parseFloat($(id).value); return Number.isFinite(v) ? v : def; };
const f3 = v => (Math.abs(v) < 5e-4 ? 0 : v).toFixed(3);

/* ------------------------------------------ 1. матриці 4×4 (рядкова форма) */
const I4 = () => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
function mul(A, B) {
    const o = new Array(16).fill(0);
    for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) for (let k = 0; k < 4; k++) o[r * 4 + c] += A[r * 4 + k] * B[k * 4 + c];
    return o;
}
const chain = (...Ms) => Ms.reduce(mul);
/** P′ = P · M  для P = [x y z 1] */
const apply = (p, M) => [0, 1, 2, 3].map(c => p[0] * M[c] + p[1] * M[4 + c] + p[2] * M[8 + c] + M[12 + c]);
const Tr = (x, y, z) => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, x, y, z, 1];
const Sc = s => [s, 0, 0, 0, 0, s, 0, 0, 0, 0, s, 0, 0, 0, 0, 1];
const Rx = a => { const c = Math.cos(rad(a)), s = Math.sin(rad(a)); return [1, 0, 0, 0, 0, c, s, 0, 0, -s, c, 0, 0, 0, 0, 1]; };
const Ry = a => { const c = Math.cos(rad(a)), s = Math.sin(rad(a)); return [c, 0, -s, 0, 0, 1, 0, 0, s, 0, c, 0, 0, 0, 0, 1]; };
const Rz = a => { const c = Math.cos(rad(a)), s = Math.sin(rad(a)); return [c, s, 0, 0, -s, c, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]; };
/** ортогональне проекціювання на площину y = 0 */
const Py0 = () => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
/** ортогональне проекціювання на площину z = 0 (для мініатюри «вид зверху») */
const Pz0 = () => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

/* ------------------------------------------ 2. вектори */
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const norm = a => { const l = Math.hypot(...a) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };

/* ------------------------------------------ 3. гранована «блискавка» */
/** знакова площа многокутника на площині (формула Гаусса) */
const area2 = poly => poly.reduce((s, p, i) => { const q = poly[(i + 1) % poly.length]; return s + p[0] * q[1] - q[0] * p[1]; }, 0) / 2;

/**
 * Побудова тіла: передня грань (y = −D/2) — переріз розміром W×H,
 * задня (y = +D/2) — той самий переріз, стиснутий у k разів відносно центру.
 * Грані орієнтовані назовні (кожне ребро входить у дві грані з протилежними
 * напрямами обходу). Початок локальної системи — центр мас вершин C.
 */
function buildBolt(par) {
    let sec = BOLT_SECTION.map(p => [...p]);
    if (area2(sec) < 0) sec.reverse();                     // обхід проти годинникової стрілки в (u, w)
    const n = sec.length, hx = par.W / 2, hz = par.H / 2, hy = par.D / 2;
    const V = [
        ...sec.map(([u, w]) => [u * hx, -hy, w * hz]),
        ...sec.map(([u, w]) => [par.k * u * hx, hy, par.k * w * hz])
    ];
    const c = [0, 1, 2].map(j => V.reduce((s, p) => s + p[j], 0) / V.length);
    V.forEach(p => { p[0] -= c[0]; p[1] -= c[1]; p[2] -= c[2]; });
    const F = [], E = [];
    F.push({ idx: sec.map((_, i) => i), kind: 'front' });
    F.push({ idx: sec.map((_, i) => n + (n - 1 - i)), kind: 'back' });
    for (let i = 0; i < n; i++) {
        const j = (i + 1) % n;
        F.push({ idx: [j, i, n + i, n + j], kind: 'side' });
        E.push([i, j], [n + i, n + j], [i, n + i]);
    }
    return { V, F, E };
}
/** об'єм за теоремою Гаусса–Остроградського: сума тетраедрів (0, a, b, c) */
function volume(body) {
    let v = 0;
    for (const f of body.F) for (let i = 1; i + 1 < f.idx.length; i++)
        v += dot(body.V[f.idx[0]], cross(body.V[f.idx[i]], body.V[f.idx[i + 1]])) / 6;
    return v;
}
/** нормаль многокутної грані методом Ньюела (стійкий і для неопуклих граней) */
function newell(pts) {
    const n = [0, 0, 0];
    for (let i = 0; i < pts.length; i++) {
        const a = pts[i], b = pts[(i + 1) % pts.length];
        n[0] += (a[1] - b[1]) * (a[2] + b[2]);
        n[1] += (a[2] - b[2]) * (a[0] + b[0]);
        n[2] += (a[0] - b[0]) * (a[1] + b[1]);
    }
    return n;
}
const surfaceArea = (body, pts) => body.F.reduce((s, f) => s + Math.hypot(...newell(f.idx.map(i => pts[i]))) / 2, 0);

/* ------------------------------------------ 4. диметрія на y = 0 */
/** β за умовою диметрії; null — якщо при такому α умова недосяжна */
function betaFor(alpha, pair, quad) {
    const sa = Math.sin(rad(alpha)), ca = Math.cos(rad(alpha));
    let b0;
    if (pair === 'xz') b0 = deg(Math.asin(clamp(sa / ca, -1, 1)));
    else if (pair === 'yz') b0 = deg(Math.asin(Math.sqrt(clamp(Math.cos(2 * rad(alpha)) / (ca * ca), 0, 1))));
    else b0 = 45;
    return [b0, -b0, 180 - b0, b0 - 180][quad];
}
const viewRot = P => mul(Rz(P.beta), Rx(P.alpha));            // поворот без проекціювання
const projMatrix = P => mul(viewRot(P), Py0());
/** коефіцієнти спотворення: довжини образів ортів на картинній площині */
const distortion = M => [0, 1, 2].map(r => Math.hypot(M[r * 4], M[r * 4 + 2]));

/* ------------------------------------------ 5. стан */
const S = {
    par: { ...BOLT_DEFAULTS },
    model: Tr(...BOLT_PLACE),
    proj: { alpha: 19.4712, pair: 'xz', quad: 1, beta: 0 },
    show: { fill: true, edges: true, axes: true, pivot: true, lbl: false, insets: true },
    view: { sc: 34, ox: 0, oy: 0 },
    anim: { on: false, phase: 0, frames: 0 },
    drag: null
};

/* ------------------------------------------ 6. сцена */
const cv = $('stage'), g = cv.getContext('2d');
let W = 0, H = 0, dpr = 1;
function resize() {
    dpr = window.devicePixelRatio || 1;
    const r = cv.getBoundingClientRect();
    W = r.width; H = r.height;
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    if (!S.view.ox) { S.view.ox = W * 0.40; S.view.oy = H * 0.68; }
    draw();
}
const toPx = q => [S.view.ox + q[0] * S.view.sc, S.view.oy - q[2] * S.view.sc];

/** усі точки тіла у світовій системі та внутрішня точка C */
function worldBody() {
    const body = buildBolt(S.par), M = mul(Sc(S.par.s), S.model);
    return { body, pts: body.V.map(p => apply([...p, 1], M).slice(0, 3)), C: apply([0, 0, 0, 1], S.model).slice(0, 3), M };
}

const COL = { x: '#ef4444', y: '#22c55e', z: '#3b82f6' };
function arrow(ctx, a, b, color, width = 1.6, dash = []) {
    ctx.save(); ctx.strokeStyle = color; ctx.fillStyle = color; ctx.lineWidth = width; ctx.setLineDash(dash);
    ctx.beginPath(); ctx.moveTo(...a); ctx.lineTo(...b); ctx.stroke(); ctx.setLineDash([]);
    const ang = Math.atan2(b[1] - a[1], b[0] - a[0]), L = 9;
    if (Math.hypot(b[0] - a[0], b[1] - a[1]) > 14) {
        ctx.beginPath(); ctx.moveTo(...b);
        ctx.lineTo(b[0] - L * Math.cos(ang - 0.35), b[1] - L * Math.sin(ang - 0.35));
        ctx.lineTo(b[0] - L * Math.cos(ang + 0.35), b[1] - L * Math.sin(ang + 0.35)); ctx.fill();
    }
    ctx.restore();
}

function draw() {
    if (!W) return;
    S.proj.beta = betaFor(S.proj.alpha, S.proj.pair, S.proj.quad);
    const P = S.proj, M = projMatrix(P), R = viewRot(P);
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.fillStyle = '#0b1220'; g.fillRect(0, 0, W, H);

    /* фонова сітка площини y = 0 (картинна площина) */
    g.strokeStyle = '#141f36'; g.lineWidth = 1;
    const step = S.view.sc;
    for (let x = S.view.ox % step; x < W; x += step) { g.beginPath(); g.moveTo(x, 0); g.lineTo(x, H); g.stroke(); }
    for (let y = S.view.oy % step; y < H; y += step) { g.beginPath(); g.moveTo(0, y); g.lineTo(W, y); g.stroke(); }

    const { body, pts, C } = worldBody();
    const scr = pts.map(p => toPx(apply([...p, 1], M)));
    const depth = pts.map(p => apply([...p, 1], R)[1]);           // глибина — координата y після повороту
    const toViewer = norm([-R[1], -R[5], -R[9]]);                  // напрям на спостерігача у світі

    /* осі координат (задня частина — до тіла) */
    const O = toPx(apply([0, 0, 0, 1], M)), AX = 11;
    const axisEnd = (k, s) => { const e = [0, 0, 0, 1]; e[k] = s * AX; return toPx(apply(e, M)); };
    if (S.show.axes) ['x', 'y', 'z'].forEach((n, k) => arrow(g, O, axisEnd(k, -0.35), COL[n], 1, [4, 4]));

    /* грані */
    if (S.show.fill) {
        const L = norm([toViewer[0] - 0.35, toViewer[1] + 0.2, toViewer[2] + 0.55]);
        const faces = body.F.map(f => {
            const fp = f.idx.map(i => pts[i]), n = norm(newell(fp));
            return { f, n, d: f.idx.reduce((s, i) => s + depth[i], 0) / f.idx.length, front: dot(n, toViewer) > 1e-9 };
        }).filter(o => o.front).sort((a, b) => b.d - a.d);
        for (const o of faces) {
            const lit = 0.28 + 0.72 * Math.max(0, dot(o.n, L));
            const base = o.f.kind === 'front' ? [250, 204, 21] : o.f.kind === 'back' ? [234, 179, 8] : [245, 158, 11];
            g.fillStyle = `rgb(${base.map(c => Math.round(c * lit)).join(',')})`;
            g.beginPath(); o.f.idx.forEach((i, k) => k ? g.lineTo(...scr[i]) : g.moveTo(...scr[i])); g.closePath(); g.fill();
            if (S.show.edges) { g.strokeStyle = 'rgba(15,23,42,.85)'; g.lineWidth = 1.3; g.stroke(); }
        }
    } else if (S.show.edges) {
        g.strokeStyle = '#e2e8f0'; g.lineWidth = 1.4;
        for (const [a, b] of body.E) { g.beginPath(); g.moveTo(...scr[a]); g.lineTo(...scr[b]); g.stroke(); }
        g.strokeStyle = '#ef4444'; g.lineWidth = 2;                                    // опорне ребро — як на рис. у завданні
        g.beginPath(); g.moveTo(...scr[0]); g.lineTo(...scr[body.V.length / 2]); g.stroke();
    }

    /* осі (додатна частина) поверх тіла */
    if (S.show.axes) ['x', 'y', 'z'].forEach((n, k) => {
        const e = axisEnd(k, 1);
        arrow(g, O, e, COL[n], 1.8);
        g.fillStyle = COL[n]; g.font = 'italic 600 15px Cambria, serif'; g.fillText(n.toUpperCase(), e[0] + 6, e[1] - 6);
    });
    if (S.show.axes) { g.fillStyle = '#8da0c4'; g.font = 'italic 13px Cambria, serif'; g.fillText('O', O[0] - 14, O[1] + 14); }

    /* внутрішня точка C і власні осі тіла */
    if (S.show.pivot) {
        const c = toPx(apply([...C, 1], M));
        const lin = S.model;                                        // лінійна частина матриці моделі
        ['x', 'y', 'z'].forEach((n, k) => {
            const d = [lin[k * 4], lin[k * 4 + 1], lin[k * 4 + 2]], e = [C[0] + 1.6 * d[0], C[1] + 1.6 * d[1], C[2] + 1.6 * d[2], 1];
            arrow(g, c, toPx(apply(e, M)), COL[n], 1.3);
        });
        g.fillStyle = '#fde047'; g.strokeStyle = '#0b1220'; g.lineWidth = 2;
        g.beginPath(); g.arc(c[0], c[1], 4.5, 0, 2 * PI); g.fill(); g.stroke();
        g.font = 'italic 600 14px Cambria, serif'; g.fillStyle = '#fde047'; g.fillText('C', c[0] + 7, c[1] + 15);
    }
    if (S.show.lbl) {
        g.font = '11px Consolas, monospace'; g.fillStyle = '#93c5fd';
        scr.forEach((p, i) => g.fillText(i, p[0] + 4, p[1] - 4));
    }

    if (S.show.insets) drawInsets(body, pts);
    $('insets').hidden = !S.show.insets;
    report(body, pts, M);
}

/* мініатюри ортогональних видів: спереду (на y = 0 без поворотів) і зверху (на z = 0) */
function drawInsets(body, pts) {
    for (const [id, i, j, ax] of [['vFront', 0, 2, ['x', 'z']], ['vTop', 0, 1, ['x', 'y']]]) {
        const c = $(id), x = c.getContext('2d'), w = c.width, h = c.height;
        x.fillStyle = '#0b1220'; x.fillRect(0, 0, w, h);
        const all = [...pts, [0, 0, 0]];
        const lo = [Math.min(...all.map(p => p[i])), Math.min(...all.map(p => p[j]))], hi = [Math.max(...all.map(p => p[i])), Math.max(...all.map(p => p[j]))];
        const s = Math.min((w - 24) / (hi[0] - lo[0] || 1), (h - 24) / (hi[1] - lo[1] || 1));
        const P = p => [12 + (p[i] - lo[0]) * s, h - 12 - (p[j] - lo[1]) * s];
        const O = P([0, 0, 0]);
        x.lineWidth = 1.2;
        x.strokeStyle = COL[ax[0]]; x.beginPath(); x.moveTo(...O); x.lineTo(w - 4, O[1]); x.stroke();
        x.strokeStyle = COL[ax[1]]; x.beginPath(); x.moveTo(...O); x.lineTo(O[0], 4); x.stroke();
        x.strokeStyle = '#e2e8f0'; x.lineWidth = 1;
        for (const [a, b] of body.E) { x.beginPath(); x.moveTo(...P(pts[a])); x.lineTo(...P(pts[b])); x.stroke(); }
    }
}

/* ------------------------------------------ 7. текстові панелі */
const matStr = (M, rows = 4) => Array.from({ length: rows }, (_, r) => '│' + [0, 1, 2, 3].map(c => f3(M[r * 4 + c]).padStart(8)).join('') + ' │').join('\n');
function report(body, pts, M) {
    const vol = Math.abs(volume(body)) * S.par.s ** 3, area = surfaceArea(body, pts);
    const chi = body.V.length - body.E.length + body.F.length;
    const ext = k => Math.max(...pts.map(p => p[k])) - Math.min(...pts.map(p => p[k]));
    $('stats').textContent = [
        `вершин V = ${body.V.length}, ребер E = ${body.E.length}, граней F = ${body.F.length}`,
        `Ейлер: V − E + F = ${chi}  (тіло без отворів → 2)`,
        `об'єм           ${vol.toFixed(3)} см³`,
        `площа поверхні  ${area.toFixed(3)} см²`,
        `габарити X×Y×Z  ${ext(0).toFixed(2)} × ${ext(1).toFixed(2)} × ${ext(2).toFixed(2)} см`
    ].join('\n');
    const C = apply([0, 0, 0, 1], S.model);
    $('mInfo').textContent = `${matStr(S.model)}\n\nC = (${f3(C[0])}; ${f3(C[1])}; ${f3(C[2])})`;
    const [kx, ky, kz] = distortion(M);
    $('pInfo').textContent = `${matStr(M)}\n\nα = ${S.proj.alpha.toFixed(2)}°   β = ${S.proj.beta.toFixed(2)}°\n` +
        `kx = ${kx.toFixed(4)}  ky = ${ky.toFixed(4)}  kz = ${kz.toFixed(4)}\n` +
        `kx : ky : kz = ${(kx / kz).toFixed(3)} : ${(ky / kz).toFixed(3)} : 1`;
    $('status').textContent = `α = ${S.proj.alpha.toFixed(2)}°, β = ${S.proj.beta.toFixed(2)}° · kx ${kx.toFixed(3)} ky ${ky.toFixed(3)} kz ${kz.toFixed(3)} · ` +
        `H ${S.par.H.toFixed(2)} W ${S.par.W.toFixed(2)} D ${S.par.D.toFixed(2)} k ${S.par.k.toFixed(2)} s ${S.par.s.toFixed(2)}` + (S.anim.on ? ' · ▶ анімація' : '');
    const A = S.anim;
    $('aInfo').textContent = `кадр ${A.frames}\nфаза φ = ${(A.phase % (2 * PI)).toFixed(3)} рад\n${$('aPar').value} = ${S.par[$('aPar').value].toFixed(3)}`;
}

/* ------------------------------------------ 8. евклідові перетворення */
/** зсув на t і обертання на кути r навколо осей, паралельних X, Y, Z, через C */
function eucl(t, r) {
    const C = apply([0, 0, 0, 1], S.model);
    return chain(Tr(-C[0], -C[1], -C[2]), Rx(r[0]), Ry(r[1]), Rz(r[2]), Tr(C[0], C[1], C[2]), Tr(...t));
}
function applyOffsets() {
    S.model = mul(S.model, eucl([num('tX'), num('tY'), num('tZ')], [num('rX'), num('rY'), num('rZ')]));
    draw();
}

/* ------------------------------------------ 9. анімація */
const PAR_IDS = { H: 'pH', W: 'pW', D: 'pD', k: 'pK', s: 'pS' };
function animStep() {
    const A = S.anim, key = $('aPar').value, lo = num('aMin'), hi = num('aMax');
    A.phase += num('aSpeed', 4) * 0.008;
    A.frames++;
    S.par[key] = lo + (hi - lo) * (1 - Math.cos(A.phase)) / 2;
    const sgn = Math.sin(A.phase) >= 0 ? 1 : -1;               // зсув «туди» поки параметр зростає, «назад» — поки спадає
    S.model = mul(S.model, eucl([num('aTX') * sgn, num('aTY') * sgn, num('aTZ') * sgn], [num('aRX'), num('aRY'), num('aRZ')]));
    syncParams();
}
function loop() {
    if (!S.anim.on) return;
    animStep(); draw();
    requestAnimationFrame(loop);
}
function toggleAnim(on = !S.anim.on) {
    S.anim.on = on;
    $('btnAnim').innerHTML = on ? '■ Зупинити анімацію <kbd>Space</kbd>' : '▶ Запустити анімацію <kbd>Space</kbd>';
    if (on) requestAnimationFrame(loop); else draw();
}

/* ------------------------------------------ 10. інтерфейс */
function syncParams() {
    for (const [k, id] of Object.entries(PAR_IDS)) { $(id).value = +S.par[k].toFixed(3); $(id + 'r').value = S.par[k]; }
}
function syncProj() {
    $('al').value = +S.proj.alpha.toFixed(4); $('alR').value = S.proj.alpha;
    $('pair').value = S.proj.pair; $('quad').value = S.proj.quad;
}
function bindPair(id, key) {
    const set = v => { S.par[key] = clamp(v, +$(id).min, +$(id).max); syncParams(); draw(); };
    $(id).oninput = () => set(num(id, S.par[key]));
    $(id + 'r').oninput = () => set(+$(id + 'r').value);
}
Object.entries(PAR_IDS).forEach(([k, id]) => bindPair(id, k));

const setAlpha = v => { S.proj.alpha = clamp(v, -45, 45); syncProj(); draw(); };
$('al').oninput = () => setAlpha(num('al'));
$('alR').oninput = () => setAlpha(+$('alR').value);
$('pair').onchange = () => { S.proj.pair = $('pair').value; draw(); };
$('quad').onchange = () => { S.proj.quad = +$('quad').value; draw(); };
$('btnGost').onclick = () => { S.proj.pair = 'xz'; S.proj.quad = 1; setAlpha(deg(Math.asin(1 / 3))); };
$('btnFront').onclick = () => { S.proj.quad = 0; setAlpha(0); };

$('btnApply').onclick = applyOffsets;
$('btnDefault').onclick = () => { S.model = Tr(...BOLT_PLACE); S.par = { ...BOLT_DEFAULTS }; syncParams(); draw(); };
$('btnDemo').onclick = () => {
    ['tX', 'tY'].forEach(id => $(id).value = 3); ['tZ', 'rX', 'rY'].forEach(id => $(id).value = 0); $('rZ').value = 90;
    applyOffsets();
};
$('btnAnim').onclick = () => toggleAnim();
$('aPar').onchange = () => {
    const k = $('aPar').value, id = PAR_IDS[k];
    $('aMin').value = +(+$(id).min + (+$(id).max - +$(id).min) * 0.25).toFixed(2);
    $('aMax').value = +(+$(id).min + (+$(id).max - +$(id).min) * 0.7).toFixed(2);
};

const showMap = { vFill: 'fill', vEdges: 'edges', vAxes: 'axes', vPivot: 'pivot', vLbl: 'lbl', vInsets: 'insets' };
Object.entries(showMap).forEach(([id, k]) => { $(id).onchange = () => { S.show[k] = $(id).checked; draw(); }; });

document.querySelectorAll('#tabs button').forEach(b => b.onclick = () => selectTab(b.dataset.tab));
function selectTab(t) {
    document.querySelectorAll('#tabs button').forEach(x => x.classList.toggle('on', x.dataset.tab === t));
    document.querySelectorAll('.pane').forEach(p => p.hidden = p.id !== 'pane-' + t);
}

/* миша: вертикальне перетягування — кут α, горизонтальне — обертання тіла
 * навколо власної вертикальної осі; Shift / права кнопка — панорама; колесо — масштаб */
cv.addEventListener('contextmenu', e => e.preventDefault());
cv.addEventListener('pointerdown', e => {
    S.drag = { x: e.clientX, y: e.clientY, pan: e.shiftKey || e.button === 2 };
    cv.setPointerCapture(e.pointerId); cv.classList.toggle('pan', S.drag.pan);
});
cv.addEventListener('pointermove', e => {
    if (!S.drag) return;
    const dx = e.clientX - S.drag.x, dy = e.clientY - S.drag.y;
    S.drag.x = e.clientX; S.drag.y = e.clientY;
    if (S.drag.pan) { S.view.ox += dx; S.view.oy += dy; draw(); return; }
    if (Math.abs(dx) > 0) S.model = mul(S.model, eucl([0, 0, 0], [0, 0, dx * 0.6]));
    setAlpha(S.proj.alpha + dy * 0.15);
});
cv.addEventListener('pointerup', () => { S.drag = null; cv.classList.remove('pan'); });
cv.addEventListener('wheel', e => {
    e.preventDefault();
    const k = Math.exp(-e.deltaY * 0.0012), r = cv.getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top;
    S.view.ox = mx + (S.view.ox - mx) * k; S.view.oy = my + (S.view.oy - my) * k; S.view.sc *= k;
    draw();
}, { passive: false });
window.addEventListener('keydown', e => {
    if (e.target.tagName === 'INPUT' && e.key !== 'Enter') return;
    if (e.code === 'Space') { e.preventDefault(); toggleAnim(); }
    if (e.key === 'Enter') applyOffsets();
});
window.addEventListener('resize', resize);

/* стан зі строки запиту ?s={...} — для відтворюваних знімків екрана */
function fromQuery() {
    const q = new URLSearchParams(location.search).get('s');
    if (!q) return;
    try {
        const o = JSON.parse(q);
        if (o.par) Object.assign(S.par, o.par);
        if (o.proj) Object.assign(S.proj, o.proj);
        if (o.show) Object.assign(S.show, o.show);
        if (o.view) Object.assign(S.view, o.view);
        for (const op of o.apply || []) S.model = mul(S.model, eucl(op.slice(0, 3), op.slice(3, 6)));
        if (o.offsets) ['tX', 'tY', 'tZ', 'rX', 'rY', 'rZ'].forEach((id, i) => $(id).value = o.offsets[i]);
        if (o.anim) {
            const a = o.anim;
            if (a.par) $('aPar').value = a.par;
            ['aMin', 'aMax', 'aTX', 'aTY', 'aTZ', 'aRX', 'aRY', 'aRZ'].forEach(id => { if (a[id] !== undefined) $(id).value = a[id]; });
            for (let i = 0; i < (a.frames || 0); i++) animStep();
        }
        if (o.tab) selectTab(o.tab);
        Object.entries(showMap).forEach(([id, k]) => $(id).checked = S.show[k]);
    } catch (err) { console.warn('bad ?s=', err); }
}
syncParams(); syncProj();
fromQuery(); syncProj();
resize();
