// Спільні правила для сервера й сторінки: стіни, зір, шлях, області заклинань, кубики, типи шкоди.
export const DAY = 24, FT = 5;
export const stopsSight = w => w.k === "w" || (w.k === "d" && !w.o);
// удари й закляття: зачинена шибка теж повне укриття, крізь ґрати б'ють
export const stopsHit = w => stopsSight(w) || (w.k === "n" && !w.o && !w.lk);
// двері й вікна пускають, коли відчинені (o: 1 відчинено, 2 вікно вибито)
export const stopsMove = w => (w.k !== "d" && w.k !== "n") || !w.o;
export const climbs = w => w.k === "n" && !!w.o; // крізь вікно лізуть: ще 5 фт руху
// чи перетинає відрізок a-b стіну c-d (кінці стіни трохи подовжені, щоб у кутах не було щілин)
export function crosses(ax, ay, bx, by, w) {
  const [x1, y1, x2, y2] = w.a, rx = bx - ax, ry = by - ay, sx = x2 - x1, sy = y2 - y1, d = rx * sy - ry * sx;
  if (Math.abs(d) < 1e-9) return false;
  const t = ((x1 - ax) * sy - (y1 - ay) * sx) / d, u = ((x1 - ax) * ry - (y1 - ay) * rx) / d;
  return t > 1e-6 && t < 1 - 1e-6 && u > -.004 && u < 1.004;
}
export const clear = (walls, ax, ay, bx, by) => { for (const w of walls) if (crosses(ax, ay, bx, by, w)) return false; return true; };
const nearW = (walls, x, y, r) => walls.filter(({ a }) => Math.min(a[0], a[2]) <= x + r && Math.max(a[0], a[2]) >= x - r && Math.min(a[1], a[3]) <= y + r && Math.max(a[1], a[3]) >= y - r);

// багатокутник видимості: [кут, відстань, x, y, чи вперся у стіну]
export function sightPoly(x, y, r, walls) {
  const ws = nearW(walls, x, y, r), an = [], N = 72; for (let i = 0; i < N; i++) an.push(-Math.PI + 2 * Math.PI * (i + .5) / N);
  for (const { a } of ws) for (const [px, py] of [[a[0], a[1]], [a[2], a[3]]]) { const q = Math.atan2(py - y, px - x); for (const e of [-1e-4, 0, 1e-4]) { let v = q + e; if (v > Math.PI) v -= 2 * Math.PI; if (v < -Math.PI) v += 2 * Math.PI; an.push(v); } }
  an.sort((a, b) => a - b); const out = [];
  for (const q of an) {
    const dx = Math.cos(q), dy = Math.sin(q); let best = r, hit = 0;
    for (const { a: [x1, y1, x2, y2] } of ws) { const sx = x2 - x1, sy = y2 - y1, d = dx * sy - dy * sx; if (Math.abs(d) < 1e-9) continue; const t = ((x1 - x) * sy - (y1 - y) * sx) / d, u = ((x1 - x) * dy - (y1 - y) * dx) / d; if (t > 1e-5 && t < best && u > -.004 && u < 1.004) { best = t; hit = 1; } }
    out.push([q, best, x + dx * best, y + dy * best, hit]);
  }
  return out;
}
export function inPoly(P, x, y, r, px, py) {
  const dx = px - x, dy = py - y, d = Math.hypot(dx, dy); if (d < .02) return true; if (d > r + .05) return false;
  const q = Math.atan2(dy, dx); let lo = 0, hi = P.length; while (lo < hi) { const m = lo + hi >> 1; if (P[m][0] < q) lo = m + 1; else hi = m; }
  const b = P[lo % P.length], a = P[(lo + P.length - 1) % P.length]; if (!a[4] && !b[4]) return true;
  const sx = b[2] - a[2], sy = b[3] - a[3], k = dx * sy - dy * sx; if (Math.abs(k) < 1e-9) return d <= Math.min(a[1], b[1]) + .01;
  const t = ((a[2] - x) * sy - (a[3] - y) * sx) / k; return t >= 1 - 1e-3 || t < 0;
}
const OFF = [[0, 0], [-.34, -.34], [.34, -.34], [-.34, .34], [.34, .34]];
export const cellIn = (P, x, y, r, cx, cy) => OFF.some(([a, b]) => inPoly(P, x, y, r, cx + .5 + a, cy + .5 + b));

// шлях по клітинках в обхід стін: [[x,y],...] разом зі стартом або null
export function findPath(walls, s, x0, y0, x1, y1, max = 60, on = null, occ = null) {
  const h = s / 2, half = s < 1 ? .5 : 1; x1 = Math.round(x1 / half) * half; y1 = Math.round(y1 / half) * half; let sx = Math.round(x0), sy = Math.round(y0);
  const gx = Math.round(x1), gy = Math.round(y1), key = (x, y) => x * 65536 + y, cost = Math.max(Math.abs(gx - sx), Math.abs(gy - sy)); if (cost > max) return null;
  const ws = nearW(walls, (sx + gx) / 2, (sy + gy) / 2, max + 4), soft = walls.soft || [], G = new Map([[key(sx, sy), 0]]), from = new Map(), Q = [[]], put = (f, v) => { (Q[f] ||= []).push(v); };
  put(cost, [sx, sy]); let n = 0;
  for (let f = 0; f < Q.length && f <= max; f++) while (Q[f] && Q[f].length) {
    const [x, y] = Q[f].pop(), g = G.get(key(x, y)); if (g + Math.max(Math.abs(gx - x), Math.abs(gy - y)) < f) continue; if (++n > 9000) return null;
    if (x === gx && y === gy) { const o = [[x, y]]; let k = key(x, y); while (from.has(k)) { const p = from.get(k); o.push(p); k = key(p[0], p[1]); } o.reverse(); o[0] = [x0, y0]; if (o.length > 1) o[o.length - 1] = [x1, y1]; o.c = g; return o; }
    for (const [dx, dy] of [[1, 1], [1, -1], [-1, 1], [-1, -1], [1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const nx = x + dx, ny = y + dy, k = key(nx, ny), oc = occ ? occ.at(nx, ny) : 0; if (oc < 0) continue; const c = g + 1 + oc + (soft.length && !clear(soft, x + h, y + h, nx + h, ny + h) ? 1 : 0); if (G.has(k) && G.get(k) <= c) continue; if (on && !on(nx, ny)) continue; if (!clear(ws, x + h, y + h, nx + h, ny + h)) continue;
      G.set(k, c); from.set(k, [x, y]); put(c + Math.max(Math.abs(gx - nx), Math.abs(gy - ny)), [nx, ny]);
    }
  }
  return null;
}
// хто кому заважає пройти. L: живі істоти поруч [{t, inc}], inc: недієздатна
const rank = s => s < 1 ? 0 : s >= 4 ? 5 : s >= 3 ? 4 : s >= 2 ? 3 : 2, foeSideOf = t => t.k === "f" && !(t.own || []).length && !t.mine;
const over = (x, y, s, t) => x < t.x + (t.s || 1) - 1e-6 && x + s > t.x + 1e-6 && y < t.y + (t.s || 1) - 1e-6 && y + s > t.y + 1e-6;
export const foeSide = foeSideOf;
export function occOf(m, L) {
  const s = m.s || 1, W = L.filter(q => q.t.id !== m.id && foeSideOf(q.t) !== foeSideOf(m) && !over(m.x, m.y, s, q.t));
  return { // at: -1 не пройти, 1 пройти вдвічі дорожче, 0 вільно або союзник
    at(x, y) { let r = 0; for (const { t, inc } of W) if (over(x, y, s, t)) { if (!inc && Math.abs(rank(s) - rank(t.s || 1)) < 2) return -1; r = 1; } return r; },
    free: (x, y) => !L.some(q => q.t.id !== m.id && over(x, y, s, q.t)), who: (x, y) => (L.find(q => q.t.id !== m.id && over(x, y, s, q.t)) || {}).t };
}
export const helpless = c => (c || []).some(k => FAILS.includes(k) || k === "incapacitated");
export const costOf = (P, s, soft, occ) => { let c = 0; const h = (s || 1) / 2; for (let i = 1; i < P.length; i++) c += 1 + (occ ? Math.max(0, occ.at(P[i][0], P[i][1])) : 0) + (soft && soft.length && !clear(soft, P[i - 1][0] + h, P[i - 1][1] + h, P[i][0] + h, P[i][1] + h) ? 1 : 0); return c; };
export const steps = p => p ? p.c ?? p.length - 1 : 0;
// відстань у клітинках між краями двох фігурок: 1 = поруч
export const gap = (a, b) => { const f = (p, s, q, z) => Math.max(0, Math.ceil(q - (p + Math.max(1, s)) + 1 - 1e-6), Math.ceil(p - (q + Math.max(1, z)) + 1 - 1e-6)); return Math.max(f(a.x, a.s || 1, b.x, b.s || 1), f(a.y, a.s || 1, b.y, b.s || 1)); };
export const mid = t => [t.x + (t.s || 1) / 2, t.y + (t.s || 1) / 2];

// область: k sph|cube|cone|line|wall; o початок, a точка прицілу
export function inShape(sh, o, a, x, y) {
  const dx = x - o[0], dy = y - o[1];
  if (sh.k === "sph") return Math.hypot(dx, dy) <= sh.r + .02;
  if (sh.k === "cube") return Math.abs(dx) <= sh.r / 2 + .02 && Math.abs(dy) <= sh.r / 2 + .02;
  const ax = a[0] - o[0], ay = a[1] - o[1], l = Math.hypot(ax, ay) || 1, u = (dx * ax + dy * ay) / l, v = Math.abs(dx * ay - dy * ax) / l;
  if (sh.k === "cone") return u > 0 && u <= sh.r + .02 && v <= u / 2 + .25;
  if (sh.k === "line") return u > -.02 && u <= sh.r + .02 && v <= (sh.w || 1) / 2 + .02;
  if (sh.k === "wall") return Math.abs(u) <= sh.r / 2 + .02 && v <= .72;
  return false;
}
export const tokCells = t => { const n = Math.max(1, Math.round(t.s || 1)), o = []; for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) o.push([t.x + i + (t.s < 1 ? t.s / 2 : .5), t.y + j + (t.s < 1 ? t.s / 2 : .5)]); return o; };
export const hitBy = (sh, o, a, t, walls) => tokCells(t).some(([x, y]) => inShape(sh, o, a, x, y) && (!walls || clear(walls, o[0], o[1], x, y)));

// типи шкоди
export const DT = { fire: "вогонь", cold: "холод", ltng: "блискавка", acid: "кислота", pois: "отрута", thun: "грім", necr: "некротична", radi: "сяйво", forc: "сила", psyc: "психічна", slas: "рубальна", pier: "пробивна", blud: "дробляча" };
const DS = [["fire", /вогн/i], ["cold", /холод|мороз|льод/i], ["ltng", /електр|блискавк/i], ["acid", /кисл/i], ["pois", /отрут/i], ["thun", /гром|грім|звук/i], ["necr", /некрот/i], ["radi", /сяй|промен|промин/i], ["psyc", /псих/i], ["forc", /силов|чист[аоу]+ю? сил|силою|сил(и|ове)\b/i], ["slas", /розсіч|рубал|рубан|ріж|розруб/i], ["pier", /пробив|прокол|колю/i], ["blud", /дробл|дробил|удар/i]];
export const dtype = s => (DS.find(x => x[1].test(s || "")) || [""])[0];
export const dtypes = s => DS.filter(x => x[1].test(s || "")).map(x => x[0]);
export function adjust(n, ty, t) { // [скільки, пояснення]
  if (!ty || !t) return [n, ""]; const h = k => (t[k] || []).includes(ty);
  if (h("imm")) return [0, "імунітет"]; if (h("res") && h("vul")) return [n, ""]; if (h("res")) return [Math.floor(n / 2), "опір"]; if (h("vul")) return [n * 2, "вразливість"]; return [n, ""];
}
// «2к6+3» -> {d:[[6,2]], b:3}
export function parseDice(s) {
  const d = []; let b = 0; String(s || "").split(" / ")[0].replace(/[−–]/g, "-").replace(/\s+/g, "").replace(/([+-]?)(?:(\d*)[кkdд](\d+)|(\d+))/gi, (_, g, c, f, n) => { if (f) d.push([+f, Math.min(60, +c || 1), g === "-" ? -1 : 1]); else b += (g === "-" ? -1 : 1) * +n; return ""; });
  return { d, b };
}
// типи торговців: номер у списку це біт у prices.js, тому нові дописувати лише в кінець
export const TRADES = ["Коваль", "Зброяр", "Алхімік", "Трактирник", "Крамар", "Маг", "Храм", "Ювелір", "Стайня", "Чорний ринок"];
export const FAILS = ["paralyzed", "petrified", "stunned", "unconscious"];
// укриття цілі: 0 немає, 2 половина, 5 три чверті. W: стіни, що закривають зір; L: істоти, які можуть стояти на дорозі
export function coverOf(W, a, b, L = []) {
  const cor = t => { const s = t.s || 1, i = Math.min(.1, s / 4); return [[t.x + i, t.y + i], [t.x + s - i, t.y + i], [t.x + i, t.y + s - i], [t.x + s - i, t.y + s - i]]; }, B = cor(b);
  const n = Math.min(...[mid(a), ...cor(a)].map(p => B.filter(q => !clear(W, ...p, ...q)).length)); if (n) return n > 2 ? 5 : 2;
  const [x0, y0] = mid(a), [x1, y1] = mid(b), on = z => { const s = z.s || 1; for (let i = 1; i < 40; i++) { const x = x0 + (x1 - x0) * i / 40, y = y0 + (y1 - y0) * i / 40; if (x > z.x + .15 && x < z.x + s - .15 && y > z.y + .15 && y < z.y + s - .15) return true; } return false; };
  return L.some(on) ? 2 : 0;
}
// вплив станів на атаку: [перевага, перешкода]. near: ціль не далі 5 фт, байдуже, якою зброєю б'ють
export function atkMode(A, T, near) {
  const a = A.conds || [], t = T.conds || [], up = [], dn = [], H = (l, k) => l.includes(k);
  if (H(a, "invisible")) up.push("нападник невидимий"); for (const [k, n] of [["blinded", "нападник осліплений"], ["poisoned", "нападник отруєний"], ["prone", "нападник лежить"], ["restrained", "нападник обплутаний"], ["frightened", "нападник наляканий"]]) if (H(a, k)) dn.push(n);
  if (H(a, "grappled") && (A.gb ? A.gb !== T.id : !near)) dn.push("нападник схоплений");
  for (const [k, n] of [["blinded", "ціль осліплена"], ["restrained", "ціль обплутана"], ["paralyzed", "ціль паралізована"], ["stunned", "ціль приголомшена"], ["unconscious", "ціль без тями"], ["petrified", "ціль скам'яніла"]]) if (H(t, k)) up.push(n);
  if (H(t, "invisible")) dn.push("ціль невидима"); if (H(t, "prone") || H(t, "unconscious")) (near ? up : dn).push("ціль лежить"); if (T.dodge && !helpless(t) && !H(t, "grappled") && !H(t, "restrained")) dn.push("ціль ухиляється");
  return [up, dn];
}
