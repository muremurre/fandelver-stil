// Сервер ігрового стола. Один об'єкт Table тримає всі сцени, карти, токени й туман.
// Правила (зір, шлях, влучання, рятунки, черга, права, пауза) рахує цей сервер. Вхід перевіряє Firestore сайту: хто може читати dm/, той майстер; хто має свій запис у keys/, той гравець.
import { DurableObject } from "cloudflare:workers";
import { DAY, FAILS, stopsSight, stopsMove, stopsHit, climbs, steps, occOf, helpless, costOf, clear, sightPoly, cellIn, findPath, gap, mid, hitBy, tokCells, adjust, parseDice, atkMode, coverOf, foeSide, DT, TRADES } from "./common.js";
import { PRICES } from "./prices.js";

const CORS = { "access-control-allow-origin": "*", "access-control-allow-headers": "authorization,content-type", "access-control-allow-methods": "GET,POST,OPTIONS", "access-control-max-age": "86400" };
const json = (o, status = 200) => new Response(JSON.stringify(o), { status, headers: { ...CORS, "content-type": "application/json", "cache-control": "no-store" } });

export default {
  async fetch(req, env) {
    if (req.method === "OPTIONS") return new Response(null, { headers: CORS });
    if (new URL(req.url).pathname === "/") return json({ ok: true, v: 2, name: "Стіл Soulstorm" });
    return env.TABLE.get(env.TABLE.idFromName("main")).fetch(req);
  }
};

const enc = new TextEncoder(), dec = new TextDecoder();
const b64 = u => { let s = ""; for (let i = 0; i < u.length; i += 8192) s += String.fromCharCode(...u.subarray(i, i + 8192)); return btoa(s); };
const url64 = s => s.replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const un64 = s => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), c => c.charCodeAt(0));
const nkey = s => String(s).trim().toLowerCase().replace(/[’']/g, "'"); // так само назву речі зводить сайт (normN)
const rid = () => crypto.randomUUID().replace(/-/g, "").slice(0, 12);
const num = (v, a, b, d) => { v = +v; return Number.isFinite(v) ? Math.min(b, Math.max(a, v)) : d; };
const str = (v, n) => String(v == null ? "" : v).slice(0, n);
const TILE = 512, LIM = 4096;

const OB = { w: 4000, l: 400, z: 300, s: 3000, e: 80 }, RIGHTS = ["move", "dice", "draw", "ping", "act", "loot", "trade", "chat", "pm", "shared"], STOP = new Set(["move", "dice", "draw", "ping", "act", "loot", "trade"]);
const die = n => { const a = new Uint32Array(1); crypto.getRandomValues(a); return 1 + Math.floor(a[0] / 4294967296 * n); };
const K = (x, y) => (x + 8192) * 16384 + y + 8192, UK = k => [Math.floor(k / 16384) - 8192, k % 16384 - 8192];
const FRESH = () => ({ a: 0, b: 0, x: 0, mv: 0, k: 0, d: 0, la: 0, tn: {} }), sign = (u, d) => !!u === !!d ? 0 : u ? 1 : -1;
const wipe = t => { for (const k of ["dodge", "fx", "mark", "gb", "gd", "rcg", "hd", "cb", "kc"]) delete t[k]; return t; }; // бойові позначки фігурки
const ids = (l, n = 40) => Array.isArray(l) ? l.slice(0, n).map(x => str(x, 130)) : [];
const cell = (v, d = 0) => num(v, -LIM, LIM, d), int = (v, a, b, d) => Math.round(num(v, a, b, d));

// тестери: заходять за окремим ключем, мають одного спільного героя й бачать лише полігон
const TS = "tester", isT = a => a.r === "p" && !!a.h && a.h.length > 0 && a.h.every(h => h === TS), MUTE = new Set(["mus", "songs", "note", "noted", "pause", "rest"]), base = a => String(a.uid).split("~")[0];

export class Table extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.sql = ctx.storage.sql;
    this.sql.exec(`CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
      CREATE TABLE IF NOT EXISTS scenes(id TEXT PRIMARY KEY, o INTEGER, json TEXT);
      CREATE TABLE IF NOT EXISTS maps(id TEXT PRIMARY KEY, scene TEXT, json TEXT, fog BLOB);
      CREATE TABLE IF NOT EXISTS tiles(k TEXT PRIMARY KEY, b BLOB) WITHOUT ROWID;
      CREATE TABLE IF NOT EXISTS tokens(id TEXT PRIMARY KEY, scene TEXT, json TEXT);
      CREATE TABLE IF NOT EXISTS imgs(id TEXT PRIMARY KEY, type TEXT, b BLOB);
      CREATE TABLE IF NOT EXISTS objs(id TEXT PRIMARY KEY, scene TEXT, k TEXT, json TEXT);
      CREATE TABLE IF NOT EXISTS msgs(id INTEGER PRIMARY KEY AUTOINCREMENT, json TEXT);
      CREATE TABLE IF NOT EXISTS docs(id TEXT PRIMARY KEY, json TEXT);
      CREATE TABLE IF NOT EXISTS notes(id TEXT PRIMARY KEY, own TEXT, json TEXT);
      CREATE TABLE IF NOT EXISTS songs(id TEXT PRIMARY KEY, o INTEGER, json TEXT);
      CREATE TABLE IF NOT EXISTS aud(id TEXT, n INTEGER, b BLOB, PRIMARY KEY(id,n)) WITHOUT ROWID;`);
    const all = (q, f) => new Map(this.sql.exec(q).toArray().map(r => [r.id, f(r)]));
    this.scenes = all("SELECT * FROM scenes ORDER BY o", r => JSON.parse(r.json));
    this.maps = all("SELECT * FROM maps", r => ({ ...JSON.parse(r.json), id: r.id, scene: r.scene, fog: new Uint8Array(r.fog) }));
    this.toks = all("SELECT * FROM tokens", r => ({ ...JSON.parse(r.json), id: r.id, scene: r.scene }));
    this.objs = all("SELECT * FROM objs", r => ({ ...JSON.parse(r.json), id: r.id, sc: r.scene, k: r.k }));
    this.docs = all("SELECT * FROM docs", r => ({ ...JSON.parse(r.json), id: r.id }));
    this.notes = all("SELECT * FROM notes", r => ({ ...JSON.parse(r.json), id: r.id, own: r.own }));
    this.songs = all("SELECT * FROM songs ORDER BY o", r => ({ ...JSON.parse(r.json), id: r.id }));
    if (!this.scenes.size) this.saveScene("s1", { name: "Світ" });
    if (!this.scenes.has(this.meta("active"))) this.meta("active", [...this.scenes.keys()][0]);
    if (!this.meta("secret")) this.meta("secret", rid() + rid() + rid());
    const js = (k, d) => { try { return JSON.parse(this.meta("j:" + k)) ?? d; } catch (e) { return d; } };
    this.st = { pause: js("pause", 0), fight: js("fight", null), perms: js("perms", {}), ps: js("ps", {}), blocked: js("blocked", {}), people: js("people", {}), mus: js("mus", {}), pend: js("pend", []), jobs: js("jobs", []), hs: js("hs", {}), rest: js("rest", {}), rr: js("rr", {}), tf: js("tf", {}), th: js("th", null), snap: js("snap", null), ask: js("ask", {}), ten: js("ten", null), bp: js("bp", {}) };
    this.vc = new Map(); this.sent = new WeakMap(); this.ver = 0; for (const o of this.objs.values()) if (o.k === "e" && ("te" in o || "rn" in o)) { delete o.te; delete o.rn; delete o.lr; delete o.ini; this.saveObj(o); }
  }
  put(k) { this.meta("j:" + k, JSON.stringify(this.st[k])); }
  meta(k, v) {
    if (v === undefined) { const r = this.sql.exec("SELECT v FROM meta WHERE k=?", k).toArray()[0]; return r && r.v; }
    this.sql.exec("INSERT OR REPLACE INTO meta VALUES(?,?)", k, String(v));
  }
  saveScene(id, s) { const o = [...this.scenes.keys()].indexOf(id); this.scenes.set(id, s); this.sql.exec("INSERT OR REPLACE INTO scenes VALUES(?,?,?)", id, o < 0 ? this.scenes.size : o, JSON.stringify(s)); }
  saveMap(m) { const { id, scene, fog, ...j } = m; this.maps.set(id, m); this.sql.exec("INSERT OR REPLACE INTO maps VALUES(?,?,?,?)", id, scene, JSON.stringify(j), fog); }
  saveTok(t) { const { id, scene, ...j } = t; this.toks.set(id, t); this.sql.exec("INSERT OR REPLACE INTO tokens VALUES(?,?,?)", id, scene, JSON.stringify(j)); }
  saveObj(o) { const { id, sc, k, ...j } = o; this.objs.set(id, o); this.sql.exec("INSERT OR REPLACE INTO objs VALUES(?,?,?,?)", id, sc, k, JSON.stringify(j)); }

  /* ---------- вхід ---------- */
  async key() { return this._k ||= crypto.subtle.importKey("raw", enc.encode(this.meta("secret")), { name: "HMAC", hash: "SHA-256" }, false, ["sign", "verify"]); }
  async seal(o) { const p = url64(b64(enc.encode(JSON.stringify(o)))); return p + "." + url64(b64(new Uint8Array(await crypto.subtle.sign("HMAC", await this.key(), enc.encode(p))))); }
  async open(s) {
    try {
      const [p, g] = String(s || "").split(".");
      if (!g || !await crypto.subtle.verify("HMAC", await this.key(), un64(g), enc.encode(p))) return null;
      const o = JSON.parse(dec.decode(un64(p))); return o.exp > Date.now() && !this.st.blocked[o.uid] ? o : null;
    } catch (e) { return null; }
  }
  async login(token) {
    let uid = ""; try { const p = JSON.parse(dec.decode(un64(token.split(".")[1]))); uid = p.user_id || p.sub || ""; } catch (e) {}
    if (!/^[\w-]{1,128}$/.test(uid)) return null;
    const base = (this.env.FIRESTORE_URL || "https://firestore.googleapis.com") + `/v1/projects/${this.env.FIREBASE_PROJECT}/databases/(default)/documents/`;
    const get = p => fetch(base + p, { headers: { authorization: "Bearer " + token } });
    const [dm, k] = await Promise.all([get("dm/desk"), get("keys/" + uid)]);
    // майстрові правила бази дозволяють читати dm/: 200, або 404, якщо запису ще нема
    if (dm.ok || dm.status === 404) return { r: "dm", uid, n: "Майстер", h: [] };
    if (!k.ok) return null;
    const f = (await k.json()).fields || {}, h = ((f.heroes || {}).arrayValue || {}).values || [];
    return { r: "p", uid, n: str((f.name || {}).stringValue || "Гравець", 60), h: h.map(x => str(x.stringValue, 40)) };
  }

  /* ---------- HTTP ---------- */
  async fetch(req) {
    const u = new URL(req.url), p = u.pathname.split("/").filter(Boolean);
    try {
      if (p[0] === "login" && req.method === "POST") {
        const me = await this.login(str((await req.json()).token, 6000)); if (!me) return json({ error: "Немає доступу" }, 403);
        if (this.st.blocked[me.uid]) return json({ error: "Майстер закрив вам доступ до стола" }, 403);
        if (me.r === "p") { this.st.people[me.uid] = { n: me.n, h: me.h }; this.put("people"); this.dmInfo(); }
        return json({ s: await this.seal({ ...me, exp: Date.now() + 12 * 36e5 }), role: me.r, name: me.n, heroes: me.h });
      }
      const me = await this.open(p[0] === "ws" ? u.searchParams.get("s") : (req.headers.get("authorization") || "").slice(7));
      if (!me) return json({ error: "Увійдіть знову" }, 401);
      const dm = me.r === "dm";
      if (p[0] === "ws") {
        if (req.headers.get("upgrade") !== "websocket") return json({ error: "ws" }, 426);
        const [c, s] = Object.values(new WebSocketPair());
        this.ctx.acceptWebSocket(s);
        const as = dm && u.searchParams.get("as") === "p", a = { r: as ? "p" : me.r, uid: as ? "preview" : me.uid, n: me.n, h: as ? [] : me.h, exp: me.exp, sc: "" };
        if (isT(a)) { const N = new Set(this.ctx.getWebSockets().filter(w => w !== s).map(w => this.at(w).uid)); let n = 1; while (N.has(`${me.uid}~${n}`)) n++; a.uid = `${me.uid}~${n}`; a.n = "Тестер " + n; }
        s.serializeAttachment(a); if (isT(a)) this.testIn(); s.send(JSON.stringify(this.hello(s))); s.send(JSON.stringify(this.book(a))); this.who(); this.runJobs();
        return new Response(null, { status: 101, webSocket: c });
      }
      if (p[0] === "th") { // лист тестового героя, коли його змінюють поза столом
        if (!dm && !isT(me)) return json({ error: "закрито" }, 403);
        if (req.method === "POST") { const t = await req.text(); if (t.length > 55000) return json({ error: "Завеликий лист" }, 413); const d = JSON.parse(t); this.st.th = d && typeof d === "object" ? d : null; this.put("th"); this.each(b => b.r === "dm" || isT(b) ? { t: "th", d: this.st.th } : null); return json({ ok: 1 }); }
        return json({ d: this.st.th });
      }
      if (p[0] === "tile") {
        const m = this.maps.get(p[1]), [z, x, y] = p.slice(2).map(Number);
        if (!m || !(dm || (m.scene === this.sceneOf(me) && this.mayTile(m, z, x, y)))) return json({ error: "закрито" }, 403);
        return this.blob(this.sql.exec("SELECT b FROM tiles WHERE k=?", `${m.id}/${z}/${x}/${y}`).toArray()[0]);
      }
      if (p[0] === "img" && req.method === "GET") {
        if (!dm && ![...this.toks.values()].some(t => t.img === p[1] && this.sees(me, t)) && ![...this.docs.values()].some(d => d.img === p[1] && this.mine(me, d))) return json({ error: "закрито" }, 403);
        return this.blob(this.sql.exec("SELECT b,type FROM imgs WHERE id=?", p[1]).toArray()[0]);
      }
      if (p[0] === "aud" && req.method === "GET") {
        const s = this.songs.get(p[1]); if (!s || s.y) return json({ error: "нема" }, 404); const sql = this.sql, id = s.id, N = s.parts; let n = 0;
        return new Response(new ReadableStream({ pull(c) { if (n >= N) return c.close(); const r = sql.exec("SELECT b FROM aud WHERE id=? AND n=?", id, n++).toArray()[0]; if (r) c.enqueue(new Uint8Array(r.b)); else c.close(); } }), { headers: { ...CORS, "content-type": s.ty || "audio/mpeg", "cache-control": "private, max-age=31536000, immutable" } });
      }
      if (!dm) return json({ error: "Лише для майстра" }, 403);
      if (p[0] === "img" && req.method === "POST") {
        const b = await req.arrayBuffer(); if (b.byteLength > 15e5) return json({ error: "Завелика картинка" }, 413);
        const h = [...new Uint8Array(await crypto.subtle.digest("SHA-256", b))].slice(0, 9).map(v => v.toString(16).padStart(2, "0")).join("");
        const ty = req.headers.get("content-type") || "";
        this.sql.exec("INSERT OR REPLACE INTO imgs VALUES(?,?,?)", h, /^image\/(webp|png|jpeg)$/.test(ty) ? ty : "image/webp", b); return json({ id: h });
      }
      // пачки: [4 байти довжини][JSON-список][байти підряд]
      if ((p[0] === "tiles" || p[0] === "imgs") && req.method === "POST") {
        const im = p[0] === "imgs", id = p[1]; if (!im && (!/^[\w-]{4,24}$/.test(id) || this.maps.has(id))) return json({ error: "Карта вже є" }, 409);
        const b = await req.arrayBuffer(), n = new DataView(b).getUint32(0), l = JSON.parse(dec.decode(new Uint8Array(b, 4, n))); let o = 4 + n;
        if (l.some(t => { const c = t[t.length - 1]; return !(c > 0 && c < 19e5) || (im && !/^[\w-]{4,24}$/.test(t[0])); })) return json({ error: "Завеликий шматок" }, 413);
        for (const t of l) { const c = t[t.length - 1], v = b.slice(o, o + c); if (im) this.sql.exec("INSERT OR REPLACE INTO imgs VALUES(?,?,?)", t[0], "image/webp", v); else this.sql.exec("INSERT OR REPLACE INTO tiles VALUES(?,?)", `${id}/${+t[0]}/${+t[1]}/${+t[2]}`, v); o += c; }
        return json({ ok: l.length, size: this.sql.databaseSize });
      }
      if (p[0] === "lib") {
        if (req.method === "POST") { const t = await req.text(); if (t.length > 9e5) return json({ error: "Завелика бібліотека" }, 413); JSON.parse(t); this.meta("lib", t); return json({ ok: 1 }); }
        return new Response(this.meta("lib") || "[]", { headers: { ...CORS, "content-type": "application/json", "cache-control": "no-store" } });
      }
      if (p[0] === "aud" && req.method === "POST") {
        const id = p[1], n = +p[2]; if (!/^[\w-]{4,24}$/.test(id) || this.songs.has(id) || !(n >= 0 && n < 200)) return json({ error: "?" }, 409);
        const b = await req.arrayBuffer(); if (b.byteLength > 19e5) return json({ error: "Завеликий шматок" }, 413); this.sql.exec("INSERT OR REPLACE INTO aud VALUES(?,?,?)", id, n, b); return json({ ok: 1 });
      }
      if (p[0] === "backup") return json({ scenes: [...this.scenes], maps: [...this.maps.values()].map(m => ({ ...m, fog: b64(m.fog) })), tokens: [...this.toks.values()], objs: [...this.objs.values()], docs: [...this.docs.values()], shared: [...this.notes.values()].filter(n => n.own === "*"), songs: [...this.songs.values()] });
      return json({ error: "?" }, 404);
    } catch (e) { return json({ error: String(e && e.message || e).slice(0, 200) }, 500); }
  }
  blob(r) { return r ? new Response(r.b, { headers: { ...CORS, "content-type": r.type || "image/webp", "cache-control": "private, max-age=31536000, immutable" } }) : json({ error: "нема" }, 404); }

  /* ---------- пам'ять місцевості: біт 1 = загін там уже був (або майстер відкрив) ---------- */
  seen(m, x, y) { if (!m.fg) return true; const i = y * m.w + x; return x >= 0 && y >= 0 && x < m.w && y < m.h && !!(m.fog[i >> 3] & 1 << (i & 7)); }
  // великі шматки віддаємо, лише коли в них відкрито все; найдрібніші, коли відкрита хоч одна клітинка
  mayTile(m, z, x, y) {
    if (!m.fg) return true;
    const c = TILE * 2 ** z * m.w / m.W, e = 1e-6, x0 = Math.floor(x * c + e), y0 = Math.floor(y * c + e), x1 = Math.min(m.w, Math.ceil((x + 1) * c - e)), y1 = Math.min(m.h, Math.ceil((y + 1) * c - e));
    for (let j = y0; j < y1; j++) for (let i = x0; i < x1; i++) if (this.seen(m, i, j) === (z === 0)) return z === 0;
    return z !== 0;
  }
  spot(sc, x, y) { for (const m of this.maps.values()) if (m.scene === sc && x >= m.x && y >= m.y && x < m.x + m.w && y < m.y + m.h) return m; return null; }
  was(sc, x, y) { const m = this.spot(sc, x, y); return !m || this.seen(m, x - m.x, y - m.y); }

  /* ---------- зір загону ---------- */
  live(sc) { const s = this.scenes.get(sc); return s && s.vis !== 0; }
  list(sc, k) { const o = []; for (const q of this.objs.values()) if (q.sc === sc && q.k === k) o.push(q); return o.map(q => k === "w" ? { a: q.a, k: q.w, o: q.o, lk: q.lk, id: q.id } : q); }
  // mv: "" зір і світло, 1 рух, "h" удари й закляття
  walls(sc, mv = "") { const c = this.wc ||= new Map(), k = sc + "|" + mv; if (!c.has(k)) { const l = this.list(sc, "w"), r = l.filter(mv === "h" ? stopsHit : mv ? stopsMove : stopsSight); if (mv === 1) r.soft = l.filter(climbs); c.set(k, r); } return c.get(k); }
  dirty() { this.ver++; this.vc.clear(); this.wc = null; this.lc = null; }
  eyes(t) { const h = t.k === "h" ? this.st.hs[t.ref] || {} : {}, bl = (t.conds || h.conds || []).includes("blinded"); return bl ? [1, 1] : [t.dd ?? h.day ?? DAY, t.dn ?? h.dark ?? 0]; }
  viewers(sc) { return [...this.toks.values()].filter(t => t.scene === sc && (t.k === "h" || (t.own || []).length)); }
  darkAt(sc) { const s = this.scenes.get(sc) || {}, z = this.list(sc, "z").filter(q => q.d); return s.night ? () => true : z.length ? (x, y) => z.some(q => x >= q.x && y >= q.y && x < q.x + q.w && y < q.y + q.h) : () => false; }
  lit(sc) {
    const c = this.lc ||= new Map(); if (c.has(sc)) return c.get(sc); const S = new Set(), W = this.walls(sc), L = this.list(sc, "l").filter(l => !l.off).map(l => [l.x, l.y, l.r + l.m]);
    for (const t of this.toks.values()) if (t.scene === sc && t.lt) L.push([...mid(t), t.lt[0] + t.lt[1]]);
    for (const [x, y, r] of L) { const P = sightPoly(x, y, r, W); for (let j = Math.floor(y - r); j <= y + r; j++) for (let i = Math.floor(x - r); i <= x + r; i++) if (Math.hypot(i + .5 - x, j + .5 - y) <= r && cellIn(P, x, y, r, i, j)) S.add(K(i, j)); }
    c.set(sc, S); return S;
  }
  // клітинки, які видно з точки
  sightFrom(t, x, y) {
    const sc = t.scene, [day, dn] = this.eyes(t), key = `${t.id}|${x}|${y}|${day}|${dn}|${this.ver}`; if (this.vc.has(key)) return this.vc.get(key);
    const S = new Set(), W = this.walls(sc), D = this.darkAt(sc), lit = this.lit(sc), cx = x + (t.s || 1) / 2, cy = y + (t.s || 1) / 2, R = Math.max(day, dn, 1.6), P = sightPoly(cx, cy, R, W);
    for (let j = Math.floor(cy - R); j <= cy + R; j++) for (let i = Math.floor(cx - R); i <= cx + R; i++) {
      const d = Math.hypot(i + .5 - cx, j + .5 - cy); if (d > R) continue;
      if (D(i, j) ? !(d <= Math.max(dn, 1.6) || (d <= Math.max(day, 24) && lit.has(K(i, j)))) : d > Math.max(day, 1.6)) continue;
      if (cellIn(P, cx, cy, R, i, j)) S.add(K(i, j));
    }
    if (this.vc.size > 400) this.vc.clear(); this.vc.set(key, S); return S;
  }
  look(sc) { return this.viewers(sc).map(t => this.sightFrom(t, t.x, t.y)); }
  // запам'ятати побачене; повертає рядки [id карти, x, y, w, 1]
  learn(sc, S) {
    const by = new Map(); for (const k of S) { const [x, y] = UK(k), m = this.spot(sc, x, y); if (!m || !m.fg || this.seen(m, x - m.x, y - m.y)) continue; const i = (y - m.y) * m.w + x - m.x; m.fog[i >> 3] |= 1 << (i & 7); if (!by.has(m)) by.set(m, []); by.get(m).push(i); }
    const o = []; for (const [m, l] of by) { l.sort((a, b) => a - b); let s = l[0], p = s; const cut = () => o.push([m.id, s % m.w, Math.floor(s / m.w), p - s + 1]); for (const i of l.slice(1)) { if (i === p + 1 && i % m.w) { p = i; continue; } cut(); s = p = i; } cut(); this.saveMap(m); }
    return o;
  }
  // усе, що бачить загін, перераховано: гравцям надсилаємо нове
  sight(sc, extra) { const f = this.live(sc) ? this.look(sc).flatMap(S => this.learn(sc, S)) : []; if (extra) f.push(...extra); this.each((a, ws) => this.sceneOf(a) !== sc ? null : a.r === "dm" ? f.length ? { t: "view", f } : null : { t: "view", f, toks: this.view(a), ob: this.news(ws, a) }); if (this.st.fight && this.st.fight.sc === sc) this.fsend(); }
  sees(me, t) {
    if (me.r === "dm") return true;
    if (t.scene !== this.sceneOf(me)) return false;
    if (t.k === "h" && (t.ref === TS) !== isT(me)) return false;
    if (this.owns(me, t)) return true;
    if (t.hid) return false;
    const c = tokCells(t).map(([x, y]) => [Math.floor(x), Math.floor(y)]); if (c.every(([x, y]) => !this.spot(t.scene, x, y))) return true;
    if (this.live(t.scene) && this.viewers(t.scene).length) { const L = this.look(t.scene); return c.some(([x, y]) => { const m = this.spot(t.scene, x, y); return m && (!m.fg || L.some(S => S.has(K(x, y)))); }); }
    return c.some(([x, y]) => this.spot(t.scene, x, y) && this.was(t.scene, x, y));
  }
  // тестовий герой і справжній загін на полігоні одне одного не бачать і не зачіпають
  apart(a, b) { return a.k === "h" && b.k === "h" && (a.ref === TS) !== (b.ref === TS); }
  // чи бачить загін цю фігурку зараз; від цього залежить, чи можна назвати її в спільному повідомленні
  shown(t) { return t.k === "h" || this.sees({ r: "p", uid: "", h: [], at: t.scene }, t); }
  known(t) { return t.k === "h" || (t.nv !== 0 && this.shown(t)); }
  // гравцям не кажемо, що під закляття потрапив хтось невидимий для них
  forP(a, m) { return a.r === "dm" || !m.saves || !m.saves.some(x => x.un) ? m : { ...m, saves: m.saves.filter(x => !x.un), dc: m.saves.every(x => x.un) ? 0 : m.dc }; }
  owns(me, t) { return (t.k === "h" && (me.h.includes("*") || me.h.includes(t.ref))) || (t.own || []).includes(me.uid); }
  hp(t) { if (t.k === "h") { const h = this.st.hs[t.ref]; return h ? [h.hp, h.max] : [1, 1]; } return [t.hp || 0, t.max || 0]; }
  who1(t) { if (t.k !== "h") return t; const h = this.st.hs[t.ref] || {}, c = h.conds || []; return { ...h, dodge: t.dodge, gb: t.gb, conds: h.max > 0 && h.hp <= 0 && !c.includes("unconscious") ? [...c, "unconscious"] : c }; } // герой з 0 хітів без тями
  cs(t) { return this.who1(t).conds || []; }
  // притомний і здатний діяти руками; фігурка без хітів завжди здатна
  fit(t) { const [h, m] = this.hp(t); return (h > 0 || (t.k !== "h" && !m)) && !helpless(this.cs(t)); }
  // те, що дозволено знати гравцеві: стан без цифр, без КБ, фракції та вмісту
  face(me, t) {
    if (me.r === "dm") return t;
    const { ref, hp, max, ac, nv, hid, name, sv, res, imm, vul, ini, fc, it, gold, shop, own, dd, dn, spd, pp, fx, mark, gb, gd, rcg, tg, lm, rch, hd, cb, kc, ...o } = t, mine = this.owns(me, t) && t.k !== "h" ? 1 : 0;
    if (mine) return { ...o, ref, name, hp, max, ac, spd, mine };
    if (t.k === "h") return { ...o, ref, name };
    return { ...o, name: nv === 0 ? "" : name, stt: max > 0 ? hp <= 0 ? 3 : hp <= max / 4 ? 2 : hp < max ? 1 : 0 : undefined, dead: max > 0 && hp <= 0, shop: shop ? 1 : 0, ...(t.vhp ? { hp, max } : {}) };
  }

  /* ---------- розсилка ---------- */
  at(ws) { return ws.deserializeAttachment() || {}; }
  polygon() { for (const [k, s] of this.scenes) if (s.tr) return k; return ""; }
  sceneOf(a) { if (a.at) return a.at; if (isT(a)) return this.polygon(); if (a.r === "dm") return this.scenes.has(a.sc) ? a.sc : this.meta("active"); const s = this.st.ps[a.uid]; return this.scenes.has(s) ? s : this.meta("active"); }
  may(a, k) { if (a.r === "dm") return true; if (a.uid === "preview") return false; const T = isT(a), id = T ? a.uid.split("~")[0] : a.uid; if (this.st.pause && !T && STOP.has(k)) return false; const p = this.st.perms; return ((p[id] || {})[k] ?? (p["*"] || {})[k] ?? 1) !== 0; }
  mine(a, d) { if (isT(a)) return d.to === "*" ? !!d.tr : (d.to || []).includes(base(a)); return a.r === "dm" || d.to === "*" || (d.to || []).includes(a.uid); }
  obSee(a, o) {
    if (a.r === "dm") return true; if (o.k === "l") return true; if (o.k === "s" || o.k === "z" || o.k === "e") return true;
    if (o.k !== "w") return true; const [x1, y1, x2, y2] = o.a, n = Math.max(1, Math.ceil(Math.hypot(x2 - x1, y2 - y1) * 1.5));
    for (let i = 0; i <= n; i++) { const x = x1 + (x2 - x1) * i / n, y = y1 + (y2 - y1) * i / n; for (const [e, f] of [[.4, .4], [-.4, .4], [.4, -.4], [-.4, -.4]]) if (this.was(o.sc, Math.floor(x + e), Math.floor(y + f))) return true; } return false;
  }
  // майстрові: хто з ворогів до 60 футів почув. tot: Непомітність, без неї звук гучний
  heard(o, tot, n) {
    const x = (o.a[0] + o.a[2]) / 2, y = (o.a[1] + o.a[3]) / 2, L = [...this.toks.values()].filter(t => t.scene === o.sc && t.k === "f" && !(t.own || []).length && !(t.max > 0 && t.hp <= 0) && !(t.conds || []).some(c => FAILS.includes(c) || c === "deafened")).map(t => { const [a, b] = mid(t); return { t, d: Math.round(Math.max(Math.abs(a - x), Math.abs(b - y))) * 5, p: t.pp || 10 + ((t.sv || [])[4] || 0) }; }).filter(q => q.d <= 60).sort((a, b) => a.d - b.d);
    const H = tot == null ? L : L.filter(q => q.p > tot), w = H.slice(0, 8).map(q => `${q.t.name || "?"} (${tot == null ? "" : `уважність ${q.p}, `}${q.d} фт)`).join(", ") + (H.length > 8 ? ` і ще ${H.length - 8}` : "");
    this.log({ k: "sys", hid: 1, x: tot == null ? H.length ? `Гуркіт могли почути: ${w}` : "Гуркіт: ворогів у межах 60 футів немає" : `${n}: Непомітність ${tot}. ${H.length ? `Почули: ${w}` : L.length ? "Ніхто не почув" : "Ворогів у межах 60 футів немає"}` });
  }
  shownOb(a, o) { return this.sceneOf(a) === o.sc && this.obSee(a, o); }
  // нові для цього гравця стіни
  news(ws, a) { let S = this.sent.get(ws); if (!S) this.sent.set(ws, S = new Set()); const sc = this.sceneOf(a), o = []; for (const q of this.objs.values()) if (q.sc === sc && q.k === "w" && !S.has(q.id) && this.obSee(a, q)) { S.add(q.id); o.push(q); } return o; }
  hello(ws) {
    const a = this.at(ws), id = this.sceneOf(a), dm = a.r === "dm", s = this.scenes.get(id), T = isT(a); if (T && !s) return { t: "nopol" }; this.sent.set(ws, new Set(dm ? [] : [...this.objs.values()].filter(o => o.sc === id && o.k === "w" && this.obSee(a, o)).map(o => o.id)));
    return { t: "hello", now: Date.now(), me: { r: a.r, n: a.n, h: a.h, uid: a.uid, may: this.rights(a) }, scene: { id, ...s }, active: this.meta("active"), pause: this.st.pause && !T ? 1 : 0, rest: T ? [] : Object.keys(this.st.rest), th: T || dm ? this.st.th : undefined, tf: this.st.tf[a.uid] ? 1 : 0, snap: dm ? (this.st.snap ? 1 : 0) : undefined, need: dm ? this.need() : 0,
      scenes: dm ? [...this.scenes].map(([k, s]) => ({ id: k, name: s.name })) : null, size: dm ? this.sql.databaseSize : 0, lib: dm ? this.meta("lib") ? 1 : 0 : 0,
      maps: [...this.maps.values()].filter(m => m.scene === id).map(({ fog, ...m }) => ({ ...m, name: dm ? m.name : "", fog: b64(fog) })), toks: this.view(a), obs: [...this.objs.values()].filter(o => o.sc === id && this.obSee(a, o)),
      fight: this.fview(a), mus: T ? {} : this.st.mus, songs: T ? [] : [...this.songs.values()], pend: dm ? this.st.pend : null, ten: dm ? this.st.ten : undefined, info: dm ? this.info() : null, hs: T ? { [TS]: this.st.hs[TS] || {} } : this.st.hs };
  }
  rights(a) { const o = {}; for (const k of RIGHTS) o[k] = a.r === "dm" || (a.uid !== "preview" && ((this.st.perms[base(a)] || {})[k] ?? (this.st.perms["*"] || {})[k] ?? 1) !== 0) ? 1 : 0; return o; }
  info() { return { perms: this.st.perms, ps: this.st.ps, blocked: this.st.blocked, people: this.st.people }; }
  dmInfo() { this.each(a => a.r === "dm" ? { t: "info", ...this.info() } : null); }
  book(a) { const m = this.sql.exec("SELECT * FROM msgs ORDER BY id DESC LIMIT 400").toArray().map(r => ({ ...JSON.parse(r.json), id: r.id })).filter(m => this.reads(a, m)).map(m => this.forP(a, m)).slice(0, 200).reverse(); return { t: "book", msgs: m, docs: [...this.docs.values()].filter(d => this.mine(a, d) && a.uid !== "preview"), notes: [...this.notes.values()].filter(n => (n.own === "*" && !isT(a)) || n.own === a.uid), people: isT(a) ? [] : this.folk() }; }
  folk() { return Object.entries(this.st.people).map(([uid, p]) => ({ uid, n: p.n })); }
  reads(a, m) { if (isT(a) && m.to && !m.hid) return m.uid === a.uid || m.to.includes(a.uid) || m.to.includes(base(a)); if (a.r !== "dm" && (isT(a) ? !m.tr : m.tr && !(this.scenes.get(this.sceneOf(a)) || {}).tr)) return false; return m.hid ? a.r === "dm" : !m.to || m.to.includes(a.uid) || m.uid === a.uid || (a.r === "dm" && m.to.includes("dm")); }
  view(a) { const id = this.sceneOf(a); return [...this.toks.values()].filter(t => t.scene === id && this.sees(a, t)).map(t => this.face(a, t)); }
  each(f, not) { for (const ws of this.ctx.getWebSockets()) if (ws !== not) try { const a = this.at(ws), T = isT(a); let m = f(a, ws); if (!m || (T && MUTE.has(m.t))) continue; if (T && m.t === "hs") m = { ...m, hs: { [TS]: m.hs[TS] || {} } }; ws.send(JSON.stringify(m)); } catch (e) {} }
  fresh(sc) { this.dirty(); if (this.ctx.getWebSockets().some(w => isT(this.at(w)))) this.testIn(); this.each((a, ws) => sc && this.sceneOf(a) !== sc ? null : this.hello(ws)); }
  who(not) { const l = []; this.each(a => { l.push([a.uid, a.n, a.r]); }, not); const seen = new Set(), u = l.filter(([u]) => u !== "preview" && !seen.has(u) && seen.add(u)); this.each(() => ({ t: "who", l: u }), not); }
  // токен змінився: хто бачить, отримує його; хто перестав бачити, отримує вказівку прибрати
  tok(t, not, old) { this.each(a => t.scene !== this.sceneOf(a) ? null : this.sees(a, t) ? { t: "tok", o: this.face(a, t) } : old && this.sees(a, old) ? { t: "rm", id: t.id } : null, not); }
  ob(o, op = "add") { this.each((a, ws) => { if (this.sceneOf(a) !== o.sc) return null; if (a.r !== "dm" && o.k === "w") { const S = this.sent.get(ws) || new Set(); if (op !== "del" && !this.obSee(a, o)) return null; op === "del" ? S.delete(o.id) : S.add(o.id); this.sent.set(ws, S); } return op === "del" ? { t: "obd", id: o.id } : { t: "ob", o }; }); }
  log(m) { m.at = Date.now(); if (this.cur) m.tr = 1; this.sql.exec("INSERT INTO msgs(json) VALUES(?)", JSON.stringify(m)); m.id = this.sql.exec("SELECT last_insert_rowid() i").toArray()[0].i; if (m.id % 50 === 0) this.sql.exec("DELETE FROM msgs WHERE id<?", m.id - 2000); this.each(a => this.reads(a, m) ? { t: "msg", m: this.forP(a, m) } : null); return m; }

  /* ---------- доручення браузерам: зміни в листах героїв записує той, хто має на це ключ ---------- */
  job(hero, op, o = {}) { this.st.jobs.push({ id: rid(), hero, op, ...o }); if (this.st.jobs.length > 200) this.st.jobs.shift(); this.put("jobs"); this.runJobs(); }
  runJobs(not) {
    if (!this.st.jobs.length) return; const W = this.ctx.getWebSockets().filter(w => w !== not).map(w => [w, this.at(w)]), now = Date.now(); let ch = 0;
    for (const j of this.st.jobs) { if (now - (j.sa || 0) < 12000) continue; const C = [...W.filter(([, a]) => a.r === "p" && a.uid !== "preview" && (a.h.includes(j.hero) || a.h.includes("*"))), ...W.filter(([, a]) => a.r === "dm")]; if (!C.length) continue; j.tr = (j.tr ?? -1) + 1; j.sa = now; ch = 1; try { C[j.tr % C.length][0].send(JSON.stringify({ t: "job", j, at: now })); } catch (e) { j.sa = 0; } }
    if (ch) this.put("jobs"); // лічильник спроб зберігаємо: після простою об'єкт прокидається з порожньою пам'яттю
  }

  /* ---------- бій ---------- */
  fview(a) { const f = this.st.fight; if (!f || (a.r !== "dm" && f.sc !== this.sceneOf(a))) return null; const l = f.l.map((e, i) => { const t = this.toks.get(e.id); const { um, tn, oa, ...o } = e, hu = tn && tn.hand ? { hu: 1 } : {}, q = um && um[um.length - 1]; return !t || !this.sees(a, t) ? i === f.i && !f.step ? { u: 1 } : null : { ...o, ...hu, ...((t.fx || []).some(z => z.k === "slow") ? { sl: 1 } : {}), un: q ? q[3] ? 2 : 1 : 0, n: a.r === "dm" ? t.name || e.n : this.face(a, t).name || "Невідомий" }; }); return { r: f.r, sc: f.sc, free: f.free ? 1 : 0, ...(f.step ? { step: 1 } : {}), l: l.filter(Boolean), cur: f.step ? "" : f.l[f.i] && l[f.i] && !l[f.i].u ? f.l[f.i].id : "", hid: !f.step && !!(f.l[f.i] && (!l[f.i] || l[f.i].u)) }; }
  async alarm() {} // лишилося від відліку часу: закляття прибирає майстер
  // закляття скінчилося: область зникає, накладені нею стани теж
  fade(o, quiet) {
    if (!this.objs.has(o.id)) return; this.objDel(o); const t = this.toks.get(o.by);
    for (const [id, c] of o.tc || []) { const x = this.toks.get(id); if (!x) continue; if (x.k === "h") this.job(x.ref, "uncond", { c }); else if ((x.conds || []).includes(c)) { x.conds = x.conds.filter(q => q !== c); this.saveTok(x); this.tok(x); } }
    if (!quiet && o.cs && t && t.k === "h" && (this.st.hs[t.ref] || {}).conc === o.cs) this.job(t.ref, "unconc", { c: o.cs });
    if (!quiet) this.log({ k: "sys", x: `Закляття скінчилося: ${o.n}` });
  }
  fsend() { this.put("fight"); this.each(a => ({ t: "fight", f: this.fview(a) })); }
  speed(t) { const h = this.who1(t), c = t.k === "h" ? h.conds || [] : t.conds || []; if (c.some(k => ["restrained", "grappled", ...FAILS].includes(k))) return 0; return Math.max(0, Math.floor((h.spd ?? 30) / 5) - ((t.fx || []).some(q => q.k === "slow") ? 2 : 0)); }
  ent(t) { const f = this.st.fight; if (!f || f.sc !== t.scene) return null; let e = f.l.find(q => q.id === t.id); if (!e && f.step) f.l.push(e = { id: t.id, n: t.name || "?", v: 0, z: 0, ...FRESH() }); return e || null; }
  rounds(sc) { const l = [...this.toks.values()].filter(t => t.scene === sc && t.k === "h"); this.st.fight = { r: 1, i: 0, sc, step: 1, l: [] }; l.forEach(t => this.ent(t)); this.log({ k: "sys", x: "Покроковий режим: кожен ходить у межах своєї швидкості, доки майстер не почне наступний раунд" }); this.fsend(); }
  // ініціатива: перевірка Спритності, тож на неї діють виснаження і стани; sur: застали зненацька
  ini(t, sur) { const h = this.who1(t), c = h.conds || [], b = Math.round(h.ini || 0); return { id: t.id, n: t.name || "?", v: this.d20(b - 2 * (h.exh || 0), sign(c.includes("invisible"), sur || helpless(c) || c.includes("poisoned") || c.includes("frightened"))).tot, z: b + Math.random() / 9, ...FRESH() }; }
  begin(l, sc, sur = []) {
    for (const t of this.toks.values()) if (t.scene === sc && (t.fx || t.rcg || t.dodge)) { delete t.fx; delete t.rcg; delete t.dodge; this.saveTok(t); this.tok(t); }
    const o = [...new Set(l)].map(id => this.toks.get(id)).filter(t => t && ["h", "f", "n"].includes(t.k)).map(t => this.ini(t, sur.includes(t.id))); if (!o.length) return;
    o.sort((a, b) => b.v - a.v || b.z - a.z); this.st.fight = { r: 1, i: 0, sc, l: o }; this.log({ k: "sys", x: "Почався бій. Ініціатива: " + o.filter(e => this.shown(this.toks.get(e.id))).map(e => `${this.known(this.toks.get(e.id)) ? e.n : "Невідомий"} ${e.v}${sur.includes(e.id) ? " (зненацька)" : ""}`).join(", ") }); this.turn();
  }
  turn() {
    const f = this.st.fight, e = f.l[f.i], t = this.toks.get(e.id); if (f.last) this.fxTick(f.last, "e"); f.last = e.id;
    for (const q of f.l) { q.tn = {}; delete q.oa; } Object.assign(e, FRESH()); delete e.um; delete e.rd; delete e.aw; this.fxTick(e.id, "s"); this.letGo(f.sc);
    if (t && (t.dodge || t.rcg)) {
      delete t.dodge; for (const [n, r] of Object.entries(t.rcg || {})) { const v = die(6); if (v >= r) delete t.rcg[n]; this.log({ k: "sys", hid: 1, x: `${t.name || "?"}, «${n}»: на перезарядку випало ${v}, ${v >= r ? "знову готово" : "ще ні"}` }); }
      this.saveTok(t); this.tok(t);
    }
    this.fsend(); if (t && t.k === "h") { const h = this.st.hs[t.ref]; if (h && h.hp <= 0) this.death(t, h); }
  }
  // короткі ефекти на фігурці: {k, by, u: s|e (зникає на початку чи в кінці ходу того, хто наклав), n: скільки разів чекати}
  fxAdd(t, o) { t.fx = [...(t.fx || []).filter(q => !(q.k === o.k && q.by === o.by)).slice(-9), { n: 1, u: "s", ...o }]; this.saveTok(t); this.tok(t); }
  fxTake(t, ok) { const q = (t.fx || []).find(ok); if (!q) return 0; t.fx = t.fx.filter(z => z !== q); if (!t.fx.length) delete t.fx; this.saveTok(t); this.tok(t); return 1; }
  fxTick(by, u) { for (const t of this.toks.values()) if ((t.fx || []).some(q => q.by === by && q.u === u)) { t.fx = t.fx.map(q => q.by === by && q.u === u ? { ...q, n: q.n - 1 } : q).filter(q => q.n > 0); if (!t.fx.length) delete t.fx; this.saveTok(t); this.tok(t); } }
  // захоплення спадає, коли той, хто тримає, далеко або безпорадний. Перевіряємо раз на хід: майстер може перетягнути обох
  letGo(sc) { for (const t of [...this.toks.values()]) if (t.gb && t.scene === sc) { const g = this.toks.get(t.gb); if (!g || g.scene !== sc || gap(g, t) > this.rch(g) || helpless(this.cs(g)) || this.hp(g)[0] <= 0) this.uncond(t, "grappled"); } }
  rch(t) { return Math.max(1, (t.k === "h" ? (this.st.hs[t.ref] || {}).rc : t.rch) || 1); }
  hconds(t, f) { const h = this.st.hs[t.ref]; if (!h) return; h.conds = f(h.conds || []); this.put("hs"); this.each(() => ({ t: "hs", hs: this.st.hs })); }
  uncond(t, c) { if (t.cb) { t.cb = t.cb.filter(q => q[0] !== c); if (!t.cb.length) delete t.cb; } if (c === "grappled") { delete t.gb; delete t.gd; } if (t.k === "h") { this.hconds(t, l => l.filter(q => q !== c)); this.job(t.ref, "uncond", { c }); } else t.conds = (t.conds || []).filter(q => q !== c); this.saveTok(t); this.tok(t); }
  // рятунок: стани, виснаження, опір магії, укриття. o: {mg: від закляття, cv: укриття}
  save(x, i, dc, o = {}) {
    const X = this.who1(x), c = X.conds || [], auto = i < 2 && c.some(k => FAILS.includes(k)), up = (i === 1 && x.dodge && !helpless(c) && this.speed(x) > 0) || (o.mg && (x.tg || []).includes("mr"));
    const r = this.d20(((X.sv || [])[i] || 0) - 2 * (X.exh || 0) + (i === 1 ? o.cv || 0 : 0), sign(up, i === 1 && c.includes("restrained"))); return { r, auto, ok: !auto && r.cr !== 1 && (r.cr === 20 || r.tot >= dc) };
  }
  // концентрація після шкоди: СК 10 або половина шкоди, не більше 30
  conc(t, v) {
    const h = t.k === "h" ? this.st.hs[t.ref] || {} : null, Z = h ? [] : [...this.objs.values()].filter(z => z.k === "e" && z.by === t.id && z.conc); if (h ? !h.conc || h.hp <= 0 : !(Z.length || t.kc) || t.hp <= 0) return;
    const { r, ok } = this.save(t, 2, Math.min(30, Math.max(10, Math.floor(v / 2)))); this.roll({ n: h ? this.hn(t.ref) : t.name, uid: "" }, { ti: "Рятунок: концентрація", res: ok ? "втримано" : "втрачено", act: 1, hid: h || this.known(t) ? 0 : 1 }, r);
    if (!ok) { if (h) this.job(t.ref, "unconc", { c: h.conc }); else this.lost(t); }
  }
  // стани, які тримає концентрація того, хто чаклував: t.cb = [[стан, хто, закляття]], t.kc закляття ворога
  unhold(by, keep = "") { for (const t of [...this.toks.values()]) for (const [c, b, k] of t.cb || []) if (b === by && k !== keep) this.uncond(t, c); }
  lost(t) { if (t.k !== "h" && t.kc) { delete t.kc; this.saveTok(t); this.unhold(t.id); } if (t.k === "h") { const c = (this.st.hs[t.ref] || {}).conc; if (c) this.job(t.ref, "unconc", { c }); } else for (const z of [...this.objs.values()]) if (z.k === "e" && z.by === t.id && z.conc) this.fade(z); }
  anim(t, E) { this.saveTok(t); this.each(b => { if (this.sceneOf(b) !== t.scene) return null; const s = this.sees(b, t), v = E.tg.filter(x => { const y = this.toks.get(x.id); return y && this.sees(b, y); }); return s || v.length || (E.o && this.was(t.scene, Math.floor(E.o[0]), Math.floor(E.o[1]))) ? { ...E, r: t.r, see: s ? 1 : 0, from: s ? E.from : v[0] ? v[0].p : E.o || E.from, tg: v } : null; }); }
  // натхнення: сервер пам'ятає останній кидок героя й дозволяє перекинути його
  offer(h, q, x) {
    if (!(this.st.hs[h] || {}).insp) return; this.st.rr[h] = { ...q, at: Date.now() }; this.put("rr"); const own = a => a.r === "p" && a.uid !== "preview" && (a.h.includes(h) || a.h.includes("*")); let n = 0;
    this.each(a => own(a) ? (n++, { t: "re", h, n: this.hn(h), x }) : null); if (!n) this.each(a => a.r === "dm" ? { t: "re", h, n: this.hn(h), x } : null);
  }
  redo(h, H, a, no) {
    const q = this.st.rr[h]; if (!H.insp) return no("Натхнення немає"); if (!q || Date.now() - q.at > 9e4) return no("Цей кидок уже не перекинути");
    if (this.st.pause && a.r !== "dm" && !isT(a)) return no("Гру зупинено"); const t = this.toks.get(q.tid), x = this.toks.get(q.x), p = this.st.pend.find(y => y.id === q.pid);
    if (q.k === "atk" && (!t || !x)) return no("Цілі вже немає"); if (q.k === "save" && (!p || !p.l.some(y => y.id === q.x))) return no("Майстер уже застосував наслідки");
    delete this.st.rr[h]; this.put("rr"); H.insp = 0; this.put("hs"); this.each(() => ({ t: "hs", hs: this.st.hs })); this.job(h, "insp", { v: 0 });
    const v = q.r.d.map(y => y[1]), n = die(20), k = q.r.adv ? Math.max(...v) : 0, g = q.r.adv > 0 ? Math.max(k, n) : q.r.adv < 0 ? Math.min(k, n) : n, R = { d: q.r.adv ? [[20, k, g === k ? 0 : 1], [20, n, g === k ? 1 : 0]] : [[20, n]], b: q.r.b, tot: g + q.r.b, adv: q.r.adv, cr: g === 20 ? 20 : g === 1 ? 1 : 0 }, who = { n: this.hn(h), uid: a.uid, sk: "" }, why = "натхнення";
    if (q.k === "roll") return this.roll(who, { ti: q.ti, hid: q.hid, why }, R);
    if (q.k === "save") {
      const ok = R.cr !== 1 && (R.cr === 20 || R.tot >= q.dc), e = p.l.find(y => y.id === q.x); if (ok) { const [v2, w, raw] = this.soak(q.half ? q.P || [] : [], H, 1); e.v = v2; e.raw = raw; e.why = w || "врятувався, натхнення"; e.cond = ""; if (!(v2 > 0)) p.l = p.l.filter(y => y !== e); if (!p.l.length) this.st.pend = this.st.pend.filter(y => y !== p); this.put("pend"); this.pend(); }
      return this.roll(who, { ti: `Рятунок: ${q.n}`, res: ok ? "встояв" : "не встояв", why, act: 1 }, R);
    }
    const E = { t: "act", id: t.id, from: mid(t), n: q.c.n, st: q.c.st, own: q.c.own, melee: q.c.melee, sh: null, o: null, dir: null, cnt: 1, k: "atk", ty: q.c.ty, tg: [] };
    this.strike(t, x, q.c, R, { ...q.o, who, E, why, re: 1, a }); this.anim(t, E);
  }
  /* ---------- полігон: без витрат і з поверненням усього на місця ---------- */
  use(a, t, u) { if ((this.scenes.get(t.scene) || {}).tr && !this.st.tf[a.uid]) { if (u.conc) this.job(t.ref, "use", { use: { conc: u.conc } }); if (u.res === "noshield") this.job(t.ref, "use", { use: { res: u.res } }); return; } this.job(t.ref, "use", { use: u }); }
  train(sc, on) {
    const s = { ...this.scenes.get(sc) }; if (on) s.tr = 1; else delete s.tr; this.saveScene(sc, s); if (!on) { this.sql.exec("DELETE FROM meta WHERE k=?", "tb:" + sc); return; }
    const T = [...this.toks.values()].filter(t => t.scene === sc), D = [...this.objs.values()].filter(o => o.sc === sc && o.k === "w" && (o.w === "d" || o.w === "n"));
    this.meta("tb:" + sc, JSON.stringify({ t: T.filter(t => t.k !== "h").map(t => ({ ...t, ...(t.max > 0 ? { hp: t.max } : {}), conds: [], op: 0 })).map(wipe), h: T.filter(t => t.k === "h" && t.ref !== TS).map(t => [t.id, t.x, t.y]), d: D.map(o => [o.id, o.o || 0, o.lk || 0]) }));
  }
  settle(p, d) { for (const x of p.l) { const t = this.toks.get(x.id), q = (d.l || []).find(y => y.id === x.id) || {}; if (t && !q.skip && !q.nc && x.cond && p.z) { const z = this.objs.get(p.z), had = (t.k === "h" ? (this.st.hs[t.ref] || {}).conds || [] : t.conds || []).includes(x.cond); if (z && !had) { z.tc = [...(z.tc || []), [t.id, x.cond]]; this.saveObj(z); } } if (t && !q.skip && !q.nc && x.cond && !p.z && p.h && !this.cs(t).includes(x.cond)) t.cb = [...(t.cb || []), [x.cond, ...p.h]]; if (t && !q.skip) this.hit(t, -int(q.v ?? x.v, 0, 9999, 0), q.nc ? "" : x.cond, x); } }
  // тестовий герой стоїть на полігоні завжди, коли є тестери
  testIn(sc = this.polygon(), again) {
    if (!sc) return; const old = [...this.toks.values()].find(t => t.scene === sc && t.k === "h" && t.ref === TS); if (old && !again) return; let b = {}; try { b = JSON.parse(this.meta("tb:" + sc)) || {}; } catch (e) {}
    const m = [...this.maps.values()].find(q => q.scene === sc), h = (b.h || [])[0] || (m ? [0, m.x + Math.floor(m.w / 2), m.y + Math.floor(m.h / 2)] : [0, 0, 0]), full = new Set([...this.toks.values()].filter(t => t.scene === sc && t !== old).flatMap(t => tokCells(t).map(([x, y]) => Math.floor(x) + "," + Math.floor(y)))), W = this.walls(sc); let at = [h[1], h[2]];
    find: for (let R = 0; R < 9; R++) for (let y = -R; y <= R; y++) for (let x = -R; x <= R; x++) { const X = Math.floor(h[1]) + x, Y = Math.floor(h[2]) + y; if (Math.max(Math.abs(x), Math.abs(y)) !== R || full.has(X + "," + Y) || (m && !this.spot(sc, X, Y)) || !clear(W, h[1] + .5, h[2] + .5, X + .5, Y + .5)) continue; at = [X, Y]; break find; }
    const t = { ...(old || { id: rid(), scene: sc, k: "h", ref: TS, s: 1 }), name: "Ярина", x: at[0], y: at[1] }; delete t.lt; wipe(t); this.saveTok(t); this.dirty(); this.tok(t); this.sight(sc);
  }
  // сцена, на якій зараз герой: гравця майстер може відправити окремо від решти
  sceneH(h) { for (const [u, s] of Object.entries(this.st.ps)) { const p = this.st.people[u]; if (p && this.scenes.has(s) && (p.h.includes(h) || p.h.includes("*"))) return s; } return this.meta("active"); }
  trains(h) { return h !== TS && !!(this.scenes.get(this.sceneH(h)) || {}).tr; }
  need() { const S = this.st.snap || {}, L = Object.keys(this.st.hs); return ((this.scenes.get(this.meta("active")) || {}).tr && !this.st.snap) || L.some(h => this.trains(h) && !S[h]) ? 1 : 0; }
  back(sc) { for (const [h, o] of Object.entries(this.st.snap || {})) if (this.sceneH(h) === sc) this.job(h, "back", { o }); }
  // після зміни сцен: хто пішов з полігону, отримує свій лист назад; для нових просимо знімок
  leave() {
    const S = this.st.snap; if (S) { const L = Object.keys(S).filter(h => !this.trains(h)); for (const h of L) { this.job(h, "back", { o: S[h] }); delete S[h]; delete this.st.rest[h]; } if (!Object.keys(S).length) this.st.snap = null; if (L.length) { this.put("snap"); this.resting(); this.log({ k: "sys", x: "Полігон завершено: героям повернуто хіти, речі й комірки" }); } }
    if (this.need()) this.each(a => a.r === "dm" ? { t: "need" } : null);
  }
  treset(sc) {
    let b; try { b = JSON.parse(this.meta("tb:" + sc)); } catch (e) {} if (!b) return; if (this.st.fight && this.st.fight.sc === sc) this.st.fight = null; const here = new Set([...this.toks.values()].filter(t => t.scene === sc).map(t => t.id));
    for (const t of [...this.toks.values()]) if (t.scene === sc && t.k !== "h") { this.toks.delete(t.id); this.sql.exec("DELETE FROM tokens WHERE id=?", t.id); }
    for (const t of b.t) this.saveTok({ ...t, scene: sc }); for (const [id, x, y] of b.h) { const t = this.toks.get(id); if (t && t.scene === sc) { t.x = x; t.y = y; delete t.lt; wipe(t); this.saveTok(t); } }
    for (const o of [...this.objs.values()]) if (o.sc === sc && (o.k === "e" || o.k === "s")) this.objDel(o); for (const [id, o1, lk] of b.d) { const o = this.objs.get(id); if (o) { o.o = o1; o.lk = lk; this.saveObj(o); } }
    this.st.pend = this.st.pend.filter(p => !p.l.some(x => here.has(x.id))); this.put("pend"); this.st.rr = {}; this.put("rr"); this.put("fight"); for (const m of this.maps.values()) if (m.scene === sc && m.fg) { m.fog.fill(0); this.saveMap(m); }
    this.back(sc); this.st.th = null; this.put("th"); this.dirty(); this.testIn(sc, 1); this.fresh(sc); this.sight(sc);
  }
  /* ---------- відпочинок і нагороди загону ---------- */
  resting(fx) { this.put("rest"); this.each(() => ({ t: "rest", l: Object.keys(this.st.rest), ...(fx || {}) })); }
  camp(d, no) {
    const L = [...new Set(ids(d.h, 20))], hs = this.st.hs, N = l => l.map(h => this.hn(h)).join(", "), v = int(d.v, -999, 999, 0); if (!L.length) return no("Виберіть героїв");
    if (d.w === "short" || d.w === "long") {
      if (this.st.fight) return no("Спершу завершіть бій"); const lg = d.w === "long", up = L.filter(h => !hs[h] || hs[h].hp > 0), dn = L.filter(h => !up.includes(h)); if (!up.length) return no("З 0 хітів відпочити не можна. Спершу героїв треба підлікувати");
      for (const h of up) { this.job(h, lg ? "lrest" : "srest"); if (lg) delete this.st.rest[h]; else this.st.rest[h] = 1; }
      this.resting({ fx: lg ? "l" : "s", n: N(up) }); this.log({ k: "sys", x: `${lg ? "Довгий" : "Короткий"} відпочинок: ${N(up)}${dn.length ? `. Без тями й не відпочивають: ${N(dn)}` : ""}` }); return;
    }
    if (d.w === "stop") { this.st.rest = {}; this.resting(); this.log({ k: "sys", x: "Короткий відпочинок завершено" }); return; }
    if (d.w === "insp") { for (const h of L) { if (hs[h]) hs[h].insp = v ? 1 : 0; this.job(h, "insp", { v: v ? 1 : 0 }); } this.put("hs"); this.each(() => ({ t: "hs", hs })); this.log({ k: "sys", x: `${v ? "Героїчне натхнення отримує" : "Натхнення втрачає"}: ${N(L)}` }); return; }
    if (d.w === "hp" && v) { for (const h of L) { const t = [...this.toks.values()].find(q => q.k === "h" && q.ref === h); if (t) this.hit(t, v); else this.hitH({ k: "h", ref: h }, v); } this.put("hs"); this.log({ k: "sys", x: `${v > 0 ? "Лікування" : "Шкода"} ${Math.abs(v)}: ${N(L)}` }); return; }
    if (d.w === "thp" && v > 0) { for (const h of L) this.job(h, "thp", { v }); this.log({ k: "sys", x: `Тимчасові хіти ${v}: ${N(L)}` }); return; }
    if (d.w === "exh" && v) { for (const h of L) this.job(h, "exh", { v: v > 0 ? 1 : -1 }); this.log({ k: "sys", x: `Виснаження ${v > 0 ? "+1" : "−1"}: ${N(L)}` }); }
  }
  death(t, h) {
    const d = { s: 0, f: 0, st: 0, ...(h.ds || {}) }; if (d.st || d.f >= 3) return; const r = die(20), pen = -2 * (h.exh || 0); let x, op = {};
    if (r === 20) { op = { hp: 1 }; x = "натуральні 20! Приходить до тями з 1 хітом"; h.hp = 1; h.ds = null; }
    else { if (r === 1) d.f = Math.min(3, d.f + 2); else if (r + pen >= 10) d.s++; else d.f++; if (d.s >= 3) { d.s = d.f = 0; d.st = 1; } h.ds = d; op = { ds: d }; x = d.f >= 3 ? "третій провал. Герой гине" : d.st ? "третій успіх. Стан стабільний" : r === 1 ? "натуральна 1, два провали" : r + pen >= 10 ? `успіх (${d.s} з 3)` : `провал (${d.f} з 3)`; }
    this.put("hs"); this.job(t.ref, "ds", op); this.roll({ n: t.name, uid: "", sk: "" }, { ti: "Кидок проти смерті", res: x, death: 1, ref: t.ref }, { d: [[20, r]], b: pen, tot: r + pen, cr: r === 20 ? 20 : r === 1 ? 1 : 0 });
  }
  next() { const f = this.st.fight; if (!f) return; if (f.step) { f.r++; f.l = f.l.filter(e => this.toks.has(e.id)); this.letGo(f.sc); for (const e of f.l) { this.fxTick(e.id, "e"); this.fxTick(e.id, "s"); Object.assign(e, FRESH()); delete e.um; delete e.rd; delete e.aw; const t = this.toks.get(e.id); if (t.dodge) { delete t.dodge; this.saveTok(t); this.tok(t); } } this.log({ k: "sys", x: `Раунд ${f.r}` }); return this.fsend(); } f.l = f.l.filter((e, i) => this.toks.has(e.id) || i === f.i); let n = 0; do { f.i++; if (f.i >= f.l.length) { f.i = 0; f.r++; } n++; const t = this.toks.get(f.l[f.i].id); if (t && (t.k === "h" ? !((this.st.hs[t.ref] || {}).ds?.f >= 3) : !(t.max > 0 && t.hp <= 0))) break; } while (n <= f.l.length); if (!this.toks.has(f.l[f.i].id)) { this.st.fight = null; return this.fsend(); } this.turn(); }
  // чи дозволяє черга; майстра не зупиняємо, але витрачене позначаємо
  spend(a, t, cost, na) {
    const f = this.st.fight, dm = a.r === "dm", h = this.who1(t);
    if (!dm && t.k === "h" && h.hp <= 0) return "Герой без тями"; if (!dm && (h.conds || t.conds || []).some(c => [...FAILS, "incapacitated"].includes(c)) && cost !== "f") return "Герой не може діяти через свій стан";
    if (!f || cost === "f" || f.sc !== t.scene) return ""; const e = this.ent(t); if (!e) return dm || f.free ? "" : "Вас немає в черзі бою"; const mine = f.step || f.l[f.i] === e; delete e.um;
    if (cost === "l") { if ((e.la || 0) >= (t.lm || 3)) return "Легендарні дії скінчилися до наступного ходу цієї істоти"; e.la = (e.la || 0) + 1; }
    else if (cost === "r") { if (e.x && !dm) return "Реакцію вже використано"; e.x = 1; delete e.rd; }
    else { if (!mine && !dm) return "Зараз не ваш хід"; if (cost === "b") { if (e.b && !dm) return "Бонусну дію вже використано"; e.b = 1; } else if (na && e.k > 0) e.k--; else { if (e.a && !dm) return "Дію вже використано"; e.a = 1; e.k = na ? na - 1 : 0; } }
    this.fsend(); return "";
  }
  // двері й вікна в бою: лише у свій хід, перший раз вільно, далі за дію
  hand(a, t) {
    const f = this.st.fight; if (!f || f.sc !== t.scene) return ""; const e = this.ent(t); if (!e) return f.free ? "" : "Вас немає в черзі бою"; if (!f.step && f.l[f.i] !== e) return "Зараз не ваш хід";
    const tn = e.tn ||= {}; if (tn.hand) return this.spend(a, t, "a"); tn.hand = 1; this.fsend(); return "";
  }
  dice(s, dbl) { const { d, b } = parseDice(s), o = []; let tot = b; for (const [f, c, g] of d) for (let i = 0; i < Math.min(60, c * (dbl ? 2 : 1)); i++) { const v = die(f); o.push([f, v]); tot += g * v; } return { d: o, b, tot: Math.max(0, tot) }; }
  d20(b, m) { const x = die(20), y = m ? die(20) : x, r = m > 0 ? Math.max(x, y) : m < 0 ? Math.min(x, y) : x; return { d: m ? [[20, x, x === r ? 0 : 1], [20, y, x !== r && y === r ? 0 : 1]].map((q, i, l) => i && !l[0][2] ? [q[0], q[1], 1] : q) : [[20, x]], b, tot: r + b, r, adv: m, cr: r === 20 ? 20 : r === 1 ? 1 : 0 }; }
  roll(who, o, r) { const { r: _, ...R } = r; this.log({ k: "roll", uid: who.uid, n: who.n, sk: who.sk || "", ...o, R }); }
  // шкода й стани чекають на «Застосувати» майстра; лікування одразу
  hurt(ti, by, l, z = "", h) { l = l.reduce((L, x) => { const y = L.find(q => q.id === x.id); if (y) { y.v += x.v; y.raw += x.raw; } else L.push(x); return L; }, []); for (const x of l) { const t = x.cond && this.toks.get(x.id); if (t && (this.who1(t).imm || []).includes(x.cond)) { x.cond = ""; this.log({ k: "sys", hid: 1, x: `${t.name || "?"}: імунітет до стану від «${ti}»` }); } } l = l.filter(x => x.v > 0 || x.cond || (x.raw > 0 && x.why)); if (!l.length) return ""; const pid = rid(); this.st.pend.push({ id: pid, ti, by, l, ...(z ? { z } : {}), ...(h ? { h } : {}) }); if (this.cur && (this.curT || !this.ctx.getWebSockets().some(w => this.at(w).r === "dm"))) { this.settle(this.st.pend.pop(), {}); return ""; } if (this.st.pend.length > 40) this.st.pend.shift(); this.put("pend"); this.pend(); return pid; }
  pend() { this.each(a => a.r === "dm" ? { t: "pend", l: this.st.pend } : null); }
  // хіти героя: спершу тимчасові, загиблого звичайне лікування не піднімає. o.cr: критичне влучання
  hitH(t, v, o = {}) {
    const h = this.st.hs[t.ref]; if (v > 0 && h && h.hp <= 0 && h.ds && h.ds.f >= 3) { this.log({ k: "sys", x: `${this.hn(t.ref)}: лікування не повертає загиблих. Якщо героя воскресили, впишіть хіти числом у листі` }); return 0; }
    if (h) { let d = v; if (v < 0 && h.thp) { const s = Math.min(h.thp, -v); h.thp -= s; d += s; } h.hp = Math.max(0, Math.min(h.max, h.hp + d)); this.put("hs"); this.each(() => ({ t: "hs", hs: this.st.hs })); }
    this.job(t.ref, "hp", { v: (v > 0 ? "+" : "") + v, ...(o.cr ? { cr: 1 } : {}) }); if (v < 0) this.conc(t, -v); return v;
  }
  hit(t, v, cond, o = {}) {
    if (t.k === "h") { if (v) v = this.hitH(t, v, o); if (cond) { this.hconds(t, l => l.includes(cond) ? l : [...l, cond]); this.job(t.ref, "cond", { c: cond }); } }
    else { if (v) t.hp = Math.max(0, Math.min(t.max || 9999, (t.hp || 0) + v)); if (cond && !(t.conds || []).includes(cond)) t.conds = [...(t.conds || []), cond]; }
    if (cond === "grappled" && o.gb) { t.gb = o.gb; if (o.gd) t.gd = o.gd; } this.saveTok(t); if (t.k !== "h") { this.tok(t); if (v < 0) this.conc(t, -v); if (t.max > 0 && t.hp <= 0) this.lost(t); } if (cond && helpless([cond])) this.lost(t);
    if (v) this.each(a => this.sees(a, t) ? { t: "num", id: t.id, v: a.r === "dm" || t.k === "h" || v > 0 ? v : 0 } : null);
  }
  // частини шкоди [[скільки, тип]] проти опорів цілі: [разом, пояснення, було]
  soak(P, X, half) {
    const by = {}; let v = 0, raw = 0; const w = []; for (const [n, ty] of P) by[ty || ""] = (by[ty || ""] || 0) + n; const K = Object.entries(by);
    for (const [ty, n0] of K) { const n = half ? Math.floor(n0 / 2) : n0, [m, y] = adjust(n, ty, X); v += m; raw += n; if (y) w.push(K.length > 1 ? `${y}: ${DT[ty]}` : y); } return [v, w.join(", "), raw];
  }
  // один кидок атаки: стани, відстань, укриття й короткі ефекти
  swing(t, x, c, o) {
    const g = o.oa ? 1 : gap(t, x), S = [...this.toks.values()].filter(z => z !== t && z.scene === t.scene && z.k !== "c" && this.hp(z)[0] > 0 && !this.apart(t, z)), side = foeSide(t), hf = z => z.k === "h" || z.k === "f", able = z => !helpless(this.cs(z)), ally = S.some(z => z !== x && hf(z) && foeSide(z) === side && gap(z, x) <= 1 && able(z));
    const [up, dn] = atkMode({ ...this.who1(t), id: t.id }, { ...this.who1(x), id: x.id }, g <= 1); if (g > Math.max(1, c.r1)) dn.push("далека дистанція"); if (!c.melee && hf(t) && S.some(z => hf(z) && foeSide(z) !== side && !z.hid && gap(t, z) <= 1 && able(z) && !this.cs(z).includes("blinded"))) dn.push("ворог поруч");
    if (c.hv) dn.push("важка зброя"); if ((t.tg || []).includes("pk") && ally) up.push("тактика зграї"); if (this.fxTake(t, q => q.k === "vex" && q.x === x.id)) up.push("докучання"); if (this.fxTake(x, q => q.k === "help" && q.by !== t.id && q.s === (side ? 1 : 0))) up.push("допомога"); if (this.fxTake(t, q => q.k === "sap")) dn.push("послаблення");
    if (o.adv > 0) up.push("перевага"); if (o.adv < 0) dn.push("перешкода"); const cv = o.oa ? 0 : o.cv ?? coverOf(this.walls(t.scene, "h"), t, x, g > 1 ? S.filter(z => z !== x && !z.hid && this.sees(o.a, z)) : []), m = sign(up.length, dn.length), why = [...up, ...dn, cv ? `укриття +${cv}` : ""].filter(Boolean).join(", ");
    this.strike(t, x, c, this.d20(c.hit - 2 * (this.who1(t).exh || 0), m), { ...o, cv, why, near: g <= 1 && this.cs(x).some(k => ["paralyzed", "unconscious"].includes(k)), sn: c.snk && (c.sf || m > 0 || (ally && m === 0)) ? 1 : 0 });
  }
  // наслідки кидка атаки; те саме для звичайної атаки й для перекинутої за натхнення
  strike(t, x, c, r, o) {
    const X = this.who1(x), h = this.who1(t), ok = r.cr === 20 || (r.cr !== 1 && r.tot >= (X.ac || 10) + (o.cv || 0)), cr = ok && (r.cr === 20 || o.near), f = this.st.fight, e = f && f.l.find(q => q.id === t.id), tn = e ? e.tn ||= {} : {}, L = [];
    if (ok) {
      if (c.dmg) L.push([c.dmg, c.ty]); for (const q of c.x2 || []) L.push([q.d, q.ty]); if (o.sn && !tn.snk) { L.push([c.snk, c.ty]); tn.snk = 1; }
      if (t.mark && t.mark.x === x.id && (t.k !== "h" || h.conc === t.mark.c)) L.push(["1к6", t.mark.ty]); if (c.wp && (t.fx || []).some(q => q.k === "fav")) L.push(["1к4", "radi"]);
    }
    const D = L.map(([s, ty]) => [this.dice(s, cr), ty]), dg = D.length ? { d: D.flatMap(q => q[0].d), b: D.reduce((s, q) => s + q[0].b, 0), tot: D.reduce((s, q) => s + q[0].tot, 0) } : null, [v, sw, raw] = this.soak(D.map(([q, ty]) => [q.tot, ty]), X), more = D.slice(1).map(([q, ty]) => `${q.tot} ${DT[ty] || ""}`.trim()).join(", ");
    o.E.tg.push({ id: x.id, p: mid(x), ok: ok ? cr ? 2 : 1 : r.cr === 1 ? -1 : 0, v: dg ? dg.tot : 0 });
    this.roll(o.who, { ti: c.n + ": атака", tgn: this.known(x) ? x.name : "", res: ok ? cr ? "критичне влучання" : "влучання" : r.cr === 1 ? "критичний промах" : "промах", why: [o.why, more ? "у шкоді ще " + more : ""].filter(Boolean).join(", "), hid: o.hid, act: 1, D: dg, dty: c.ty }, r);
    if (t.k === "h" && !ok && !o.re) this.offer(t.ref, { k: "atk", tid: t.id, x: x.id, c, o: { cv: o.cv, near: o.near, sn: o.sn }, r: { d: r.d, b: r.b, adv: r.adv } }, `${c.n}: промах, ${r.tot}`);
    if (dg || (ok && c.cond)) this.hurt(c.n, o.who.n, [{ id: x.id, n: x.name, v, raw, why: sw, cond: c.cond, ...(cr ? { cr: 1 } : {}), ...(c.cond === "grappled" ? { gb: t.id, gd: c.gd } : {}) }]);
    if (ok && v > 1 && c.sid === "vampiric-touch") this.hit(t, Math.floor(v / 2));
    if (c.ms) this.master(t, x, c, ok, v, o, tn);
  }
  // майстерність зброї 2024
  master(t, x, c, ok, v, o, tn) {
    const f = this.st.fight, on = f && f.sc === t.scene && !f.step, mine = on && (f.l[f.i] || {}).id === t.id, k = c.ms, say = s => this.log({ k: "sys", hid: this.known(x) ? 0 : 1, x: `${c.n}: ${s}` });
    if (k === "graze" && !ok && c.mod > 0) { const [q, w] = adjust(c.mod, c.ty, this.who1(x)); return this.hurt(`${c.n}: зачеплення`, o.who.n, [{ id: x.id, n: x.name, v: q, raw: c.mod, why: w }]); } if (!ok) return;
    if (k === "vex" && v > 0 && on) this.fxAdd(t, { k, by: t.id, x: x.id, u: "e", n: mine ? 2 : 1 }); if (k === "sap" && on) { this.fxAdd(x, { k, by: t.id }); say(`${x.name} послаблено, наступна атака з перешкодою`); } if (k === "slow" && v > 0 && on) { this.fxAdd(x, { k, by: t.id }); this.fsend(); say(`${x.name} повільніше на 10 фт`); }
    if (k === "topple" && !this.cs(x).includes("prone")) { const s = this.save(x, 2, c.mdc); this.roll({ n: x.name || "?", uid: "" }, { ti: "Рятунок: збивання з ніг", res: s.ok ? "встояв" : "падає", act: 1, hid: this.known(x) ? 0 : 1 }, s.r); if (!s.ok) this.hurt(`${c.n}: збивання з ніг`, o.who.n, [{ id: x.id, n: x.name, v: 0, raw: 0, why: "", cond: "prone" }]); }
    if (k === "push" && (x.s || 1) <= 2 && o.ws) this.shove(o.ws, o.a, t, x, 2);
    if (k === "cleave" && !tn.clv) { const y = [...this.toks.values()].find(z => z !== x && z !== t && z.scene === t.scene && foeSide(z) !== foeSide(t) && ["h", "f"].includes(z.k) && this.hp(z)[0] > 0 && !this.apart(t, z) && gap(x, z) <= 1 && gap(t, z) <= Math.max(1, c.r1) && this.sees(o.a || { r: "dm" }, z)); if (y) { tn.clv = 1; this.swing(t, y, { ...c, n: c.n + ", розсікання", ms: "", snk: "", x2: [], dmg: c.mod > 0 ? c.dmg + "-" + c.mod : c.dmg }, { ...o, oa: 0, cv: undefined }); } }
  }
  // відштовхнути x від t на n клітинок; зупиняється перед стіною чи істотою
  shove(ws, a, t, x, n) {
    const [ax, ay] = mid(t), [bx, by] = mid(x), l = Math.hypot(bx - ax, by - ay) || 1, dx = Math.round((bx - ax) / l), dy = Math.round((by - ay) / l), W = this.walls(x.scene, 1), h = (x.s || 1) / 2, [mx, my] = [x.x, x.y], occ = occOf(x, [...this.toks.values()].filter(q => q !== x && q.scene === x.scene && q.k !== "c" && !(this.hp(q)[1] > 0 && this.hp(q)[0] <= 0) && !this.apart(x, q)).map(q => ({ t: q })));
    let X = mx, Y = my; for (let i = 0; i < n; i++) { if (!clear(W, X + h, Y + h, X + dx + h, Y + dy + h) || !occ.free(X + dx, Y + dy)) break; X += dx; Y += dy; } if (X === mx && Y === my) return 0;
    const f = this.st.fight, e = f && f.l.find(q => q.id === x.id), mv = e && e.mv, um = e && e.um; this.move(ws, { ...a, r: "dm" }, { id: x.id, x: X, y: Y, jump: 1 }, () => {}); if (e) { e.mv = mv; if (um) e.um = um; else delete e.um; this.fsend(); } return 1;
  }
  act(ws, a, d, no) {
    const t = this.toks.get(d.id), q = d.a || {}, dm = a.r === "dm"; if (!t || !(dm || (t.scene === this.sceneOf(a) && this.owns(a, t)))) return no("Цей токен не ваш");
    const c = { n: str(q.n, 80), k: ["atk", "save", "heal", "util", "auto", "thp"].includes(q.k) ? q.k : "util", hit: int(q.hit, -10, 30, 0), dmg: str(q.dmg, 40), ty: DT[q.ty] ? q.ty : "", sv: int(q.sv, 0, 5, 1), dc: int(q.dc, 1, 40, 10), half: q.half ? 1 : 0, r1: num(q.r1, 0, 400, 1), r2: num(q.r2, 0, 400, 0), melee: q.melee ? 1 : 0, st: str(q.st, 24), own: q.own ? 1 : 0, cost: ["a", "b", "r", "f", "l"].includes(q.cost) ? q.cost : "a", cnt: int(q.cnt, 1, 12, 1), na: int(q.na, 0, 8, 0), cond: str(q.cond, 24), self: q.self ? 1 : 0, sid: str(q.sid, 60),
      x2: (Array.isArray(q.x2) ? q.x2 : []).slice(0, 4).map(p => ({ d: str(p && p[0], 40), ty: DT[p && p[1]] ? p[1] : "" })).filter(p => p.d), snk: str(q.snk, 10), sf: q.sf ? 1 : 0, mod: int(q.mod, -5, 15, 0), ms: str(q.ms, 10), mdc: int(q.mdc, 1, 40, 10), hv: q.hv ? 1 : 0, ld: q.ld ? 1 : 0, lt: q.lt ? 1 : 0, wp: q.wp ? 1 : 0, off: q.off ? 1 : 0, rcg: int(q.rcg, 0, 6, 0), gd: int(q.gd, 0, 40, 0) };
    const f = this.st.fight && this.st.fight.sc === t.scene ? this.st.fight : null, e = f && this.ent(t), tn = e ? e.tn ||= {} : {}, slot = q.job && t.k === "h" ? int(q.job.slot, 0, 9, 0) : 0, X0 = d.oa ? this.toks.get(ids(d.tg, 1)[0]) : null, oa = !!(X0 && e && e.oa === X0.id && c.k === "atk"); if (d.oa && !oa) return no("Момент для удару навздогін минув"); if (oa) c.cost = "r";
    const sh = q.sh && ["sph", "cube", "cone", "line", "wall"].includes(q.sh.k) ? { k: q.sh.k, r: num(q.sh.r, .5, 60, 1), w: num(q.sh.w, .5, 6, 1) } : null, W = this.walls(t.scene, "h"), pane = (p, q) => clear(this.walls(t.scene), ...p, ...q), from = mid(t), pt = Array.isArray(d.pt) ? [cell(d.pt[0]), cell(d.pt[1])] : null, hid = dm && d.hid ? 1 : 0, sk = str(d.sk, 20);
    let T = oa ? [X0] : ids(d.tg, 12).map(i => this.toks.get(i)).filter(x => x && x.scene === t.scene && this.sees(a, x)); if (!sh && !T.length && c.k !== "util") return no("Оберіть ціль");
    const o = sh ? c.self ? from : pt : null, dp = !sh ? pt : c.self && pt ? pt : Array.isArray(d.dr) ? [cell(d.dr[0]), cell(d.dr[1])] : o ? [o[0], o[1] + 1] : null; if (sh && !o) return no("Вкажіть місце");
    for (const x of T) { if (x === t || oa) continue; const g = gap(t, x); if (g > Math.max(c.r1, c.r2, 1)) return no(`Задалеко: ${g * 5} фт, а дістає на ${Math.max(c.r1, c.r2, 1) * 5} фт`); if (!clear(W, ...from, ...mid(x)) && !dm) return no(pane(from, mid(x)) ? "Між вами зачинене вікно. Його треба відчинити або вибити" : "Між вами стіна"); }
    if (o && !c.self) { if (Math.hypot(o[0] - from[0], o[1] - from[1]) > Math.max(c.r1, 1) + 1) return no("Точка задалеко"); if (!clear(W, ...from, ...o) && !dm) return no(pane(from, o) ? "Заважає зачинене вікно. Його треба відчинити або вибити" : "Туди не видно: заважає стіна"); }
    if (!dm && e) { // обмеження одного ходу
      if (slot && tn.slot) return no("За один хід можна витратити лише одну комірку заклять"); if (c.ld && tn.ld && c.cost === "a") return no("Цю зброю треба перезарядити: один постріл за дію");
      if (c.off && !tn.lt) return no("Спершу вдарте легкою зброєю у другій руці чи першій"); if (c.off && tn.off) return no("Другою рукою за хід б'ють раз");
    }
    const bad = this.spend(a, t, c.cost, c.k === "atk" && !c.sid ? Math.max(1, c.na) : 0); if (bad) return no(bad);
    if (e) { if (slot) tn.slot = 1; if (c.ld && c.cost === "a") tn.ld = 1; if (c.lt && c.cost === "a") tn.lt = 1; if (c.off) tn.off = 1; if (oa) delete e.oa; this.put("fight"); if (c.rcg) { t.rcg = { ...(t.rcg || {}), [c.n]: c.rcg }; this.tok(t); } }
    if (q.job && t.k === "h") this.use(a, t, { slot: int(q.job.slot, 0, 9, 0), conc: str(q.job.conc, 60), take: str(q.job.take, 80), ammo: str(q.job.ammo, 80), res: str(q.job.res, 40) });
    const who = { n: this.known(t) ? t.name : "Невідомий", uid: a.uid, sk }, E = { t: "act", id: t.id, from, n: c.n, st: c.st, own: c.own, melee: c.melee, sh, o, dir: dp, tg: [], cnt: c.cnt, k: c.k, ty: c.ty }, aim = T[0] ? mid(T[0]) : pt; if (aim && (aim[0] !== from[0] || aim[1] !== from[1])) t.r = Math.round(Math.atan2(aim[1] - from[1], aim[0] - from[0]) * 180 / Math.PI - 90);
    const send = () => this.anim(t, E), kc = str(q.job && q.job.conc, 60); if (kc) { if (t.k === "h") this.unhold(t.id); else { this.lost(t); t.kc = kc; } }
    if (c.k === "atk") {
      const cv = [0, 2, 5].includes(d.cv) ? d.cv : undefined; for (const x of T) this.swing(t, x, c, { who, E, hid, a, ws, oa, cv, adv: int(d.adv, -1, 1, 0) });
    } else {
      if (sh) T = [...this.toks.values()].filter(x => x.scene === t.scene && ["h", "f", "n"].includes(x.k) && !(c.self && x === t) && this.hp(x)[1] > 0 && (["heal", "thp"].includes(c.k) ? foeSide(x) === foeSide(t) : x.k === "h" || this.hp(x)[0] > 0) && hitBy(sh, o, dp, x, W) && !this.apart(t, x));
      const PD = c.dmg && c.k !== "util" ? [[c.dmg, c.ty], ...c.x2.map(p => [p.d, p.ty])].map(([s, ty]) => [this.dice(s), ty]) : [], P = PD.map(([q, ty]) => [q.tot, ty]), dg = PD.length ? { d: PD.flatMap(q => q[0].d), b: PD.reduce((s, q) => s + q[0].b, 0), tot: PD.reduce((s, q) => s + q[0].tot, 0) } : null, at = o ? { x: o[0] - .01, y: o[1] - .01, s: .02 } : t, out = [], sv = [], fl = [];
      for (const x of T) {
        const X = this.who1(x), e = { id: x.id, p: mid(x), ok: 1, v: dg ? dg.tot : 0 };
        let half = 0; if (c.k === "save") {
          const cv = c.sv === 1 && c.sid !== "sacred-flame" ? [0, 2, 5].includes(d.cv) ? d.cv : coverOf(W, at, x) : 0, { r, ok, auto } = this.save(x, c.sv, c.dc, { mg: !!c.sid, cv }); e.sv = r.r; e.ok = ok ? 0 : 1; half = ok; e.v = dg ? ok ? c.half ? this.soak(P, {}, 1)[0] : 0 : dg.tot : 0;
          if (!ok && !auto && x.k === "h") fl.push([x, { k: "save", x: x.id, n: c.n, P, half: c.half, dc: c.dc, r: { d: r.d, b: r.b, adv: r.adv } }, `Рятунок від «${c.n}» провалено, ${r.tot}`]); sv.push({ n: x.k === "h" || x.nv !== 0 ? x.name : "Невідомий", ...(this.shown(x) ? {} : { un: 1 }), id: x.id, r: r.r, b: r.b, tot: r.tot, ok: ok ? 1 : 0 });
        }
        E.tg.push(e); if (c.k === "heal") { this.hit(x, dg ? dg.tot : 0); continue; } if (c.k === "thp") { if (x.k === "h" && dg) this.job(x.ref, "thp", { v: dg.tot }); continue; }
        const [v, why, raw] = this.soak(half && !c.half ? [] : P, X, half); if (c.k !== "util" || c.cond) out.push({ id: x.id, n: x.name, v, raw, ...(c.cond === "grappled" ? { gb: t.id, gd: c.gd } : {}), why: why || (c.k === "save" ? e.ok ? "рятунок провалено" : "врятувався" : ""), cond: e.ok ? c.cond : "" });
      }
      if (dg) this.roll(who, { ti: c.n + (c.k === "heal" ? ": лікування" : c.k === "thp" ? ": тимчасові хіти" : ": шкода"), tgn: T.length === 1 && this.known(T[0]) ? T[0].name : "", hid, act: 1, dty: c.k === "heal" || c.k === "thp" ? "" : c.ty, saves: sv, dc: sv.length ? c.dc : 0, svi: c.sv }, { ...dg, cr: 0 });
      else this.log({ k: "act", uid: a.uid, n: who.n, x: c.n, hid, saves: sv, dc: sv.length ? c.dc : 0, svi: c.sv });
      const zi = q.keep && sh ? rid() : "";
      if (q.keep && sh) { if (q.job && q.job.conc) for (const z of [...this.objs.values()]) if (z.k === "e" && z.by === t.id && z.conc) this.fade(z, 1); if (this.list(t.scene, "e").length < OB.e) { const z = { id: zi, sc: t.scene, k: "e", by: t.id, n: c.n, st: c.st, own: c.own, sh, o, a: pt || [o[0], o[1] + 1], fol: c.self && sh.k === "sph" ? 1 : 0, conc: q.job && q.job.conc ? 1 : 0, cs: str(q.job && q.job.conc, 60), tc: [], d: str(q.dur, 60), fr: this.st.fight && this.st.fight.sc === t.scene ? this.st.fight.r : 0, at: Date.now() }; this.saveObj(z); this.ob(z); } }
      if (["hunters-mark", "hex"].includes(c.sid) && T[0]) t.mark = { x: T[0].id, c: c.sid, ty: c.sid === "hex" ? "necr" : "forc" }; if (c.sid === "divine-favor") this.fxAdd(t, { k: "fav", by: t.id, u: "e", n: 99 });
      const pid = this.hurt(c.n, who.n, out, zi, kc && !zi ? [t.id, kc] : null); if (pid) for (const [x, q, s] of fl) this.offer(x.ref, { ...q, pid }, s);
    }
    if (c.k === "atk" || (c.sid && c.sid !== "invisibility")) for (const [n, b, k] of t.cb || []) if (k === "invisibility") { this.uncond(t, n); const by = this.toks.get(b); if (by && ![...this.toks.values()].some(z => (z.cb || []).some(y => y[1] === b))) this.lost(by); } // звичайна невидимість спадає від атаки чи закляття
    if (t.hd && (c.k === "atk" || c.sid)) { delete t.hd; this.uncond(t, "invisible"); } // удар чи закляття видає схованку
    send();
  }
  objDel(o) { this.objs.delete(o.id); this.sql.exec("DELETE FROM objs WHERE id=?", o.id); this.ob(o, "del"); }

  /* ---------- рух ---------- */
  move(ws, a, d, no) {
    const t = this.toks.get(d.id), dm = a.r === "dm", back = e => { if (t && this.sees(a, t)) ws.send(JSON.stringify({ t: "tok", o: this.face(a, t), back: 1 })); if (e) no(e); };
    if (!t || !(dm || (t.scene === this.sceneOf(a) && this.owns(a, t)))) return back("Цей токен не ваш"); if (!this.may(a, "move")) return back(this.st.pause ? "Гру зупинено" : "Майстер вимкнув вам рух");
    const x = cell(d.x, t.x), y = cell(d.y, t.y), sc = t.scene, pr = this.cs(t).includes("prone") ? 2 : 1, f = this.st.fight && this.st.fight.sc === t.scene ? this.st.fight : null, e = f && this.ent(t); if (x === t.x && y === t.y) return back();
    if (t.k === "c") { if (!dm) return back(); t.x = x; t.y = y; this.saveTok(t); return this.tok(t); }
    let max = 60; if (!dm) { const h = this.who1(t); if (t.k === "h" && h.hp <= 0) return back("Герой без тями"); if (!f && t.gb) this.letGo(sc); if (this.cs(t).some(k => ["restrained", "grappled", ...FAILS].includes(k))) return back("Герой не може рухатися через свій стан"); if (f && !e && !f.free) return back("Вас немає в черзі бою. Попросіть майстра додати героя"); if (e) { if (!f.step && f.l[f.i] !== e) return back("Зараз не ваш хід"); max = Math.floor((this.speed(t) * (1 + (e.d || 0)) - e.mv) / pr); if (max <= 0) return back("Рух на цей хід вичерпано"); } }
    // живі істоти в дорозі: тих, кого гравець бачить, обходимо; на невидимого для нього він наштовхується
    const live = dm ? [] : [...this.toks.values()].filter(q => q !== t && q.scene === sc && q.k !== "c" && !(this.hp(q)[1] > 0 && this.hp(q)[0] <= 0) && !this.apart(t, q)).map(q => ({ t: q, inc: helpless(this.cs(q)) })), occ = dm ? null : occOf(t, live.filter(q => this.sees(a, q.t))), dark = dm ? [] : live.filter(q => !this.sees(a, q.t)), W = this.walls(sc, 1);
    if (occ && !occ.free(x, y)) return back("Тут уже хтось стоїть");
    let P = d.jump && dm ? null : findPath(this.walls(sc, 1), t.s || 1, t.x, t.y, x, y, max, this.spot(sc, Math.floor(t.x), Math.floor(t.y)) ? (i, j) => this.spot(sc, i, j) : null, occ); if (!P && !dm) return back(e ? `Не дістатися: лишилося ${max * 5} фт руху` : "Туди немає проходу"); if (!P) P = [[t.x, t.y], [x, y]];
    if (dark.length) { const hid = occOf(t, dark), n = P.findIndex((p, i) => i && !hid.free(p[0], p[1])); if (n > 0) { let j = n - 1; while (j > 0 && !occ.free(P[j][0], P[j][1])) j--; const w = hid.who(P[n][0], P[n][1]); this.log({ k: "sys", hid: 1, x: `${t.name || "Герой"} наштовхується на того, кого не бачить: ${w.name || "?"}. Рух зупинено перед ним.` }); if (!j) return back(); P = P.slice(0, j + 1); P.c = costOf(P, t.s, W.soft, occ); } }
    const seen = dm || !e ? null : new Set(this.view(a).map(q => q.id));
    const old = { ...t }, eye = this.live(sc) && (t.k === "h" || (t.own || []).length), F = []; if (t.lt) this.dirty(); if (e) { e.mv += steps(P) * pr; e.um = [...(e.um || []).slice(-9), [old.x, old.y, steps(P) * pr, dm ? 1 : 0]]; }
    const jump = P.length === 2 && Math.max(Math.abs(P[1][0] - P[0][0]), Math.abs(P[1][1] - P[0][1])) > 1.5; if (eye && !jump) { const n = P.length > 30 ? 2 : 1; for (let i = 1; i < P.length - 1; i += n) for (const r of this.learn(sc, this.sightFrom(t, P[i][0], P[i][1]))) F.push([i, ...r]); }
    [t.x, t.y] = P[P.length - 1]; const L = P[P.length - 2]; if (t.k !== "h" && (L[0] !== t.x || L[1] !== t.y)) t.r = Math.round(Math.atan2(t.y - L[1], t.x - L[0]) * 180 / Math.PI - 90); if (t.lt) this.dirty(); this.saveTok(t);
    if (this.live(sc)) for (const S of eye && !t.lt ? [this.sightFrom(t, t.x, t.y)] : t.lt ? this.look(sc) : []) for (const r of this.learn(sc, S)) F.push([P.length - 1, ...r]);
    if (e) { if (seen && this.view(a).some(q => !seen.has(q.id))) e.um[e.um.length - 1][3] = 1; this.fsend(); }
    this.each((b, w) => { if (this.sceneOf(b) !== sc) return null; const now = this.sees(b, t), was = this.sees(b, old), v = b.r === "dm" ? {} : eye || t.lt ? { toks: this.view(b), ob: this.news(w, b) } : {}; return now || was ? { t: "walk", id: t.id, p: jump || (!was && !now) ? [P[P.length - 1]] : P, r: t.r, f: F, o: now ? this.face(b, t) : null, gone: now ? 0 : 1, ...v } : F.length || v.toks ? { t: "view", f: F.map(r => r.slice(1)), ...v } : null; });
    if (e && !f.step && f.l[f.i] === e && !jump && !d.jump && !e.aw && !this.cs(t).includes("invisible")) this.chase(f, t, old, P);
  }
  // удар навздогін: хто випускає t зі своєї досяжності, може витратити реакцію
  chase(f, t, old, P) {
    for (const z of f.l) {
      const y = this.toks.get(z.id); if (!y || y === t || z.x || z.oa === t.id || foeSide(y) === foeSide(t) || this.hp(y)[0] <= 0 || helpless(this.cs(y)) || this.cs(y).includes("blinded") || this.apart(t, y) || (t.hid && !foeSide(y))) continue;
      const r = this.rch(y), g = p => gap(y, { x: p[0], y: p[1], s: t.s }), i = P.findIndex((p, j) => j && g(P[j - 1]) <= r && g(p) > r); if (i < 0 || !clear(this.walls(t.scene, "h"), ...mid(y), P[i - 1][0] + (t.s || 1) / 2, P[i - 1][1] + (t.s || 1) / 2)) continue;
      z.oa = t.id; const m = n => ({ t: "oa", id: y.id, x: t.id, n: n || "Невідомий", w: y.name || "" }), nm = this.known(t) ? t.name : ""; let k = 0; this.each(a => a.r === "p" && a.uid !== "preview" && this.owns(a, y) && this.sees(a, old) ? (k++, m(nm)) : null); if (!k) this.each(a => a.r === "dm" && this.sceneOf(a) === t.scene ? m(t.name) : null); this.put("fight");
    }
  }
  // перевірка характеристики чи навички: стани, виснаження й допомога союзника. o.up / o.dn: ще переваги й перешкоди
  chk(t, b, o = {}) { const X = this.who1(t), c = X.conds || []; return this.d20((b || 0) - 2 * (X.exh || 0), sign(o.up || this.fxTake(t, q => q.k === "aid"), o.dn || c.includes("poisoned") || c.includes("frightened"))); }
  near(a, x, n = 1) { return [...this.toks.values()].find(t => t.scene === x.scene && ["h", "n", "f"].includes(t.k) && this.owns(a, t) && gap(t, x) <= n && this.fit(t) && clear(this.walls(x.scene), ...mid(t), ...mid(x))); }

  async webSocketMessage(ws, raw) { try { return this.onMsg(ws, raw); } catch (e) { console.error("msg", String(raw).slice(0, 200), e && e.stack); try { ws.send(JSON.stringify({ t: "err", e: "Не вдалося виконати. Спробуйте ще раз" })); } catch (e2) {} } }
  onMsg(ws, raw) {
    if (typeof raw !== "string" || raw.length > 400000) return;
    const a = this.at(ws), dm = a.r === "dm"; let d; try { d = JSON.parse(raw); } catch (e) { return; } if (!d || typeof d !== "object") return;
    this.cur = !!(this.scenes.get(this.sceneOf(a)) || {}).tr; this.curT = isT(a);
    if (a.exp < Date.now() || this.st.blocked[a.uid.split("~")[0]]) { ws.close(4001, "exp"); return; }
    if (!dm && raw.length > 60000) return;
    const no = e => ws.send(JSON.stringify({ t: "err", e })), okk = k => { if (this.may(a, k)) return true; no(this.st.pause && STOP.has(k) ? "Гру зупинено" : "Майстер вимкнув вам цю можливість"); return false; };
    if (dm && this.dmMsg(ws, a, d, no)) return;
    switch (d.t) {
      case "beat": ws.send(JSON.stringify({ t: "beat", now: Date.now(), c: d.c })); this.runJobs(); return;
      case "ping": { if (!okk("ping")) return; const id = this.sceneOf(a), x = cell(d.x), y = cell(d.y); this.each(b => this.sceneOf(b) === id ? { t: "ping", x, y, n: a.n, go: dm && d.go ? 1 : 0 } : null); return; }
      case "move": return this.move(ws, a, d, no);
      case "act": if (okk("act")) this.act(ws, a, d, no); return;
      case "turn": { // фігурка повертається
        const t = this.toks.get(d.id); if (!t || !(dm || (t.scene === this.sceneOf(a) && this.owns(a, t))) || !this.may(a, "move")) return; t.r = int(d.r, -720, 720, 0); this.saveTok(t); this.tok(t, ws); return;
      }
      case "do": { // Ривок, Ухилення, Відхід...
        if (!okk("act")) return; const t = this.toks.get(d.id), w = str(d.w, 8); if (!t || !(dm || (t.scene === this.sceneOf(a) && this.owns(a, t)))) return; const f = this.st.fight && this.st.fight.sc === t.scene ? this.st.fight : null, e = f && this.ent(t), X = this.who1(t), cs = X.conds || [], N = z => this.known(z) ? z.name : "Невідомий", who = { n: N(t), uid: a.uid, sk: str(d.sk, 20) }, hid = t.hid ? 1 : 0, win = (r, dc) => r.cr !== 1 && (r.cr === 20 || r.tot >= dc);
        let x = d.tg ? this.toks.get(str(d.tg, 40)) : null; if (x && (x === t || x.scene !== t.scene || !this.sees(a, x) || x.k === "c")) x = null; const seen = z => clear(this.walls(t.scene, w === "hide" ? "" : "h"), ...mid(t), ...mid(z)), say = (s, h = hid) => this.log({ k: "act", uid: a.uid, n: who.n, x: s, hid: h });
        if (w === "stand") {
          if (!cs.includes("prone")) return; const sp = this.speed(t), need = Math.floor(sp / 2); if (!dm && this.hp(t)[1] > 0 && this.hp(t)[0] <= 0) return no("Герой без тями");
          if (e) { if (!dm && !f.step && f.l[f.i] !== e) return no("Зараз не ваш хід"); if (!sp) return no("Швидкість 0, підвестися не вийде"); if (!dm && sp * (1 + (e.d || 0)) - e.mv < need) return no(`Щоб підвестися, треба ${need * 5} фт руху`); e.mv += need; delete e.um; this.fsend(); }
          this.uncond(t, "prone"); return say("Підводиться");
        }
        if (w === "grap" || w === "shov") { if (!x) return no("Оберіть ціль"); if (gap(t, x) > 1 || !seen(x)) return no("Підійдіть упритул"); if ((x.s || 1) > Math.max(1, t.s || 1) + 1) return no("Ціль завелика"); }
        if (w === "help" && x && (gap(t, x) > (foeSide(x) === foeSide(t) ? 6 : 1))) return no(foeSide(x) === foeSide(t) ? "Союзник задалеко, треба не далі 30 фт" : "Щоб відволікти ворога, підійдіть упритул");
        if (w === "esc" && !cs.includes("grappled")) return no("Героя ніхто не тримає");
        if (w === "hide" && !dm) { const z = [...this.toks.values()].find(z => z !== t && z.scene === t.scene && ["h", "f"].includes(z.k) && foeSide(z) !== foeSide(t) && this.hp(z)[0] > 0 && !helpless(this.cs(z)) && !this.cs(z).includes("blinded") && this.sees(a, z) && !this.apart(t, z) && seen(z) && coverOf(this.walls(t.scene), z, t) < 5); if (z && !this.darkAt(t.scene)(...mid(t))) return no(`Не сховатися: вас бачить ${N(z)}. Зайдіть за стіну чи в темряву`); }
        const bad = this.spend(a, t, ["a", "b", "r", "l"].includes(d.cost) ? d.cost : "a", w === "grap" || w === "shov" ? int(d.na, 0, 8, 0) : 0); if (bad) return no(bad);
        if (w === "dash" && e) { e.d = (e.d || 0) + 1; this.fsend(); } if (w === "away" && e) { e.aw = 1; this.fsend(); } if (w === "ready" && e) { e.rd = 1; this.fsend(); } if (w === "dodge" && e) { t.dodge = 1; this.saveTok(t); this.tok(t); }
        if (w === "hide") { const r = this.chk(t, t.k === "h" ? X.stl : (X.sv || [])[1], { dn: X.std }), ok = win(r, 15); this.roll(who, { ti: "Ховається: Непомітність", res: ok ? `сховано, помітить Уважність ${r.tot}` : "не вдалося", act: 1, hid }, r); if (ok) { t.hd = r.tot; this.hit(t, 0, "invisible"); } return; }
        if (w === "esc") { const g = t.gb && this.toks.get(t.gb), G = g && this.who1(g), dc = t.gd || (G ? 8 + (g.k === "h" ? (G.str || 0) + (G.pb || 2) : (G.sv || [])[0] || 0) : 12), r = this.chk(t, t.k === "h" ? Math.max(X.ath ?? 0, X.acr ?? 0) : Math.max(...((X.sv || [0, 0]).slice(0, 2)))), ok = win(r, dc); this.roll(who, { ti: "Виривається: Атлетика чи Акробатика", res: ok ? "вирвався" : "не вирвався", act: 1, hid }, r); if (ok) this.uncond(t, "grappled"); return; }
        if (w === "grap" || w === "shov") {
          const S = X.sv || [], V = this.who1(x).sv || [], dc = 8 + (t.k === "h" ? (X.str || 0) + (X.pb || 2) : S[0] || 0), { r, ok } = this.save(x, (V[1] || 0) > (V[0] || 0) ? 1 : 0, dc), ti = w === "grap" ? "захоплення" : "поштовх"; this.roll({ n: N(x), uid: "" }, { ti: `Рятунок: ${ti}`, tgn: "", res: ok ? "встояв" : "не встояв", act: 1, hid: this.known(x) ? hid : 1 }, r);
          say(`${w === "grap" ? "Хапає" : "Штовхає"}: ${N(x)}`); if (ok) return; if (w === "shov" && d.m === "push") { this.shove(ws, a, t, x, 1); return; } this.hurt(w === "grap" ? "Захоплення" : "Поштовх", who.n, [{ id: x.id, n: x.name, v: 0, raw: 0, why: "", cond: w === "grap" ? "grappled" : "prone", ...(w === "grap" ? { gb: t.id, gd: dc } : {}) }]); return;
        }
        if (w === "help" && x) { const al = foeSide(x) === foeSide(t); this.fxAdd(x, al ? { k: "aid", by: t.id, n: 2 } : { k: "help", by: t.id, s: foeSide(t) ? 1 : 0 }); return say(al ? `Допомагає: ${N(x)}, наступна перевірка з перевагою` : `Відволікає: ${N(x)}, наступна атака союзника з перевагою`); }
        if (d.rcg && e) { t.rcg = { ...(t.rcg || {}), [str(d.x, 80)]: int(d.rcg, 2, 6, 6) }; this.saveTok(t); this.tok(t); } say({ dash: "Ривок", dodge: "Ухилення", away: "Відхід", help: "Допомога", ready: "Готується", other: str(d.x, 80) }[w] || "Дія"); if (d.res && t.k === "h") this.use(a, t, { res: str(d.res, 40) }); return;
      }
      case "end": { const f = this.st.fight; if (!f) return; if (f.step) { if (dm) this.next(); return; } const t = this.toks.get(f.l[f.i].id); if (!dm && (!t || !this.owns(a, t) || (this.st.pause && !isT(a)))) return no("Зараз не ваш хід"); this.next(); return; }
      case "roll": {
        if (!okk("dice")) return; const s = Array.isArray(d.d) ? d.d.slice(0, 8).map(([f, n]) => [[4, 6, 8, 10, 12, 20, 100].includes(+f) ? +f : 20, int(n, 1, 20, 1)]) : [], b = int(d.b, -30, 60, 0), rq = d.rq && this.st.ask[str(d.rq, 40)], rh = rq && str(d.h, 40); if (!s.length) return; if (d.rq && !(rq && rq.h.includes(rh) && (dm || a.h.includes(rh) || a.h.includes("*")))) return no("Цей кидок уже зроблено");
        const t = d.id && this.toks.get(d.id), aid = d.ch && t && (dm || this.owns(a, t)) && this.fxTake(t, q => q.k === "aid"), m = Math.max(-1, Math.min(1, int(d.adv, -1, 1, 0) + (aid ? 1 : 0))); let R; if (s.length === 1 && s[0][0] === 20 && s[0][1] === 1) R = this.d20(b, m); else { const l = []; let tot = b; for (const [f, n] of s) for (let i = 0; i < n && l.length < 40; i++) { const v = die(f); l.push([f, v]); tot += v; } R = { d: l, b, tot, cr: 0 }; }
        this.roll({ n: rq ? this.hn(rh) : t && (dm || this.owns(a, t)) ? this.known(t) ? t.name : "Невідомий" : a.n, uid: a.uid, sk: str(d.sk, 20) }, { ti: str(d.ti, 80), ...(rq ? { res: R.cr !== 1 && (R.cr === 20 || R.tot >= rq.dc) ? "успіх" : "провал" } : {}), ...(aid ? { why: "допомога" } : {}), hid: dm && d.hid ? 1 : 0 }, R); if (rq) { rq.h = rq.h.filter(q => q !== rh); if (!rq.h.length) delete this.st.ask[d.rq]; this.put("ask"); } if (t && t.k === "h" && (dm || this.owns(a, t)) && R.d[0][0] === 20 && "adv" in R && R.cr !== 20) this.offer(t.ref, { k: "roll", ti: str(d.ti, 80), hid: dm && d.hid ? 1 : 0, r: { d: R.d, b: R.b, adv: R.adv } }, `${str(d.ti, 80)}: ${R.tot}`); return;
      }
      case "th": { if (!(dm || isT(a))) return; const s = JSON.stringify(d.d || null); if (s.length > 55000) return; this.st.th = d.d || null; this.put("th"); this.each(b => b.r === "dm" || isT(b) ? { t: "th", d: this.st.th } : null, ws); return; }
      case "tf": if (a.uid === "preview") return; if (d.v) this.st.tf[a.uid] = 1; else delete this.st.tf[a.uid]; this.put("tf"); this.each(b => b.uid === a.uid ? { t: "tf", v: d.v ? 1 : 0 } : null); return;
      case "treset": {
        const s1 = this.sceneOf(a); if (a.uid === "preview" || !(this.scenes.get(s1) || {}).tr) return no("Це працює лише на полігоні"); if (!dm && this.st.pause && !isT(a)) return no("Гру зупинено"); if (isT(a) && this.ctx.getWebSockets().some(w => { const b = this.at(w); return b.r === "p" && b.uid !== "preview" && !isT(b) && this.sceneOf(b) === s1; })) return no("Зараз на полігоні грає загін. Скинути може він або майстер"); if (Date.now() - (this.trAt || 0) < 4000) return; this.trAt = Date.now();
        this.treset(s1); this.log({ k: "sys", x: `${a.n} повертає полігон до початку` }); return;
      }
      case "re": case "hd": case "hdend": {
        const h = str(d.h, 40), H = this.st.hs[h]; if (!H || !(dm || a.h.includes(h) || a.h.includes("*")) || a.uid === "preview") return;
        if (d.t === "re") return this.redo(h, H, a, no); if (!this.st.rest[h]) return no("Відпочинок уже завершено");
        if (d.t === "hdend") { delete this.st.rest[h]; this.resting(); this.log({ k: "sys", x: `${this.hn(h)}: короткий відпочинок завершено` }); return; }
        const [f, c, n] = H.hd || [8, 0, 0]; if (!n) return no("Кістки хітів скінчилися"); if (H.hp >= H.max) return no("Хіти вже повні"); if (H.hp <= 0) return no("Герой без тями");
        const r = die(f), g = Math.max(1, r + c); H.hp = Math.min(H.max, H.hp + g); H.hd = [f, c, n - 1]; this.put("hs"); this.each(() => ({ t: "hs", hs: this.st.hs })); this.job(h, "hd", { v: g });
        this.roll({ n: this.hn(h), uid: a.uid, sk: str(d.sk, 20) }, { ti: "Кістка хітів", res: `тепер ${H.hp} з ${H.max} хітів` }, { d: [[f, r]], b: c, tot: g, cr: 0 }); return;
      }
      case "draw": { // лінія олівцем
        if (!okk("draw")) return; const sc = this.sceneOf(a), id = str(d.id, 24), p = Array.isArray(d.p) ? d.p.slice(0, 1200).map(v => +cell(v).toFixed(2)) : []; if (!/^[\w-]{6,24}$/.test(id) || p.length < 2) return;
        if (!d.end) { this.each(b => this.sceneOf(b) === sc ? { t: "ink", id, c: int(d.c, 0, 9, 0), p } : null, ws); return; } const o0 = this.objs.get(id); if (o0) return; if (this.list(sc, "s").length > OB.s) return no("Забагато малюнків. Зітріть старі."); const o = { id, sc, k: "s", by: a.uid, c: int(d.c, 0, 9, 0), p }; this.saveObj(o); this.ob(o); return;
      }
      case "rub": { const sc = this.sceneOf(a); if (!okk("draw")) return; for (const o of [...this.objs.values()]) if (o.k === "s" && o.sc === sc && (d.all ? dm || o.by === a.uid : o.id === d.id && (dm || o.by === a.uid))) this.objDel(o); return; }
      case "eoff": { const o = this.objs.get(d.id); if (o && o.k === "e" && dm) this.fade(o); return; }
      case "light": { // запалити або погасити своє світло
        const t = this.toks.get(d.id); if (!t || !okk("act") || !(dm || (t.scene === this.sceneOf(a) && this.owns(a, t)))) return; if (d.lt) t.lt = [num(d.lt[0], 0, 24, 4), num(d.lt[1], 0, 24, 4), str(d.lt[2], 10)]; else delete t.lt; if (d.lt && d.take && t.k === "h") this.use(a, t, { take: str(d.take, 80) }); this.saveTok(t); this.dirty(); this.tok(t); this.sight(t.scene); return;
      }
      case "win": { // вікно або двері: do = open | shut | quiet | climb | break | pick
        const o = this.objs.get(d.id), D = str(d.do, 8); if (!o || o.k !== "w" || !["n", "d"].includes(o.w)) return; const win = o.w === "n", W = win ? "вікно" : "двері", [x1, y1, x2, y2] = o.a, L = Math.hypot(x2 - x1, y2 - y1) || 1;
        const at = t => { const [x, y] = mid(t), u = Math.max(0, Math.min(1, ((x - x1) * (x2 - x1) + (y - y1) * (y2 - y1)) / L / L)), p = [x1 + u * (x2 - x1), y1 + u * (y2 - y1)]; return [Math.hypot(x - p[0], y - p[1]), p]; }, put = v => { o.o = v; this.saveObj(o); this.dirty(); this.ob(o); if (!win) this.sight(o.sc); };
        const boom = n => this.log({ k: "sys", x: win ? `Дзенькіт скла: ${n ? n + " вибиває вікно" : "вікно вибито"}` : `Тріск дерева: ${n ? n + " вибиває двері" : "двері вибито"}` });
        const S = [...this.toks.values()].filter(t => t.scene === o.sc && ["h", "f", "n"].includes(t.k) && this.owns(a, t) && at(t)[0] < .85 + t.s / 2), F1 = S.filter(t => this.fit(t)), fc = this.st.fight, t = F1.find(x => x.id === d.tk) || F1.find(x => fc && !fc.step && fc.l[fc.i].id === x.id) || F1[0];
        if (dm && ["open", "shut", "break"].includes(D)) { if (win && o.lk && D !== "shut") return no("На вікні ґрати"); if (D === "break" && o.o !== 2) { o.lk = 0; boom(""); this.heard(o); } if (D === "open") o.lk = 0; put(D === "shut" ? 0 : D === "break" ? 2 : 1); return; }
        if (dm || !this.shownOb(a, o)) return; if (!t && S.length) return no("Герой не може діяти через свій стан"); if (!t) return no(win ? "Підійдіть до вікна впритул" : "Підійдіть до дверей упритул"); if (win && o.lk) return no("На вікні ґрати: не пролізти й не вибити");
        const nm = this.known(t) ? t.name : "Невідомий", h = this.who1(t), win1 = (r, dc) => r.cr !== 1 && (r.cr === 20 || r.tot >= dc), who = { n: nm, uid: a.uid, sk: str(d.sk, 20) }, dn = () => { const f = this.st.fight, e = f && f.l.find(q => q.id === t.id); if (e && e.um) { delete e.um; this.fsend(); } };
        if (D === "shut" || D === "open") { if (!okk("move")) return; if (o.o === 2) return no(win ? "Вікно вибите" : "Двері вибито"); if (o.lk) return no("Двері замкнено"); if ((D === "open" ? 1 : 0) === (o.o || 0)) return; const er = this.hand(a, t); if (er) return no(er); dn(); put(D === "open" ? 1 : 0); return; }
        if (D === "quiet") {
          if (!okk("act") || o.o) return; if (o.lk) return no("Двері замкнено"); const er = this.spend(a, t, "a"); if (er) return no(er); const r = this.chk(t, t.k === "h" ? h.stl : (h.sv || [])[1], { dn: h.std });
          this.roll(who, { ti: `Тихо відчиняє ${W}: Непомітність`, act: 1 }, r); put(1); this.heard(o, r.tot, nm); return;
        }
        if (D === "pick") {
          if (win || !o.lk || !okk("act")) return; if (t.k !== "h" || h.thf == null) return no("Потрібні злодійські інструменти"); const er = this.spend(a, t, "a"); if (er) return no(er); const r = this.chk(t, h.thf), y = win1(r, o.dc || 15);
          this.roll(who, { ti: "Зламує замок: злодійські інструменти", res: y ? "замок відімкнено" : "не піддався", act: 1 }, r); if (y) { o.lk = 0; put(0); } return;
        }
        if (D === "break") {
          if (!okk("act") || o.o === 2) return; const er = this.spend(a, t, "a"); if (er) return no(er); const r = this.chk(t, t.k === "h" ? h.str : (h.sv || [])[0]), y = win1(r, o.db || (win ? 10 : 15));
          this.roll(who, { ti: `Вибиває ${W}: Сила`, res: y ? "вибито" : win ? "не піддалося" : "не піддалися", act: 1 }, r); if (y) { o.lk = 0; put(2); boom(nm); } this.heard(o); return;
        }
        if (D === "climb" && win) {
          if (!okk("move")) return; if (t.s > 1) return no("Завеликий для цього вікна"); const [c, p] = [mid(t), at(t)[1]]; let nx = -(y2 - y1) / L, ny = (x2 - x1) / L; if (nx * (p[0] - c[0]) + ny * (p[1] - c[1]) < 0) { nx = -nx; ny = -ny; }
          // трохи відступаємо від кута, щоб опинитися саме за вікном, а не за стіною
          const u = Math.max(Math.min(.5, L / 2), Math.min(L - Math.min(.5, L / 2), Math.hypot(p[0] - x1, p[1] - y1))), qx = x1 + (x2 - x1) * u / L, qy = y1 + (y2 - y1) * u / L, was = o.o, X = t.x, Y = t.y; if (!was) put(1);
          this.move(ws, a, { id: t.id, x: Math.floor(qx + nx * .5 + 1e-6) + (t.s < 1 ? .5 - t.s / 2 : 0), y: Math.floor(qy + ny * .5 + 1e-6) + (t.s < 1 ? .5 - t.s / 2 : 0) }, no); const z = this.toks.get(t.id); if (!was && z && z.x === X && z.y === Y) put(0); return;
        }
        return;
      }
      case "undo": { // повернути фігурку туди, звідки вона щойно пішла
        const t = this.toks.get(d.id), f = this.st.fight, e = f && t && f.l.find(q => q.id === t.id), q = e && e.um && e.um[e.um.length - 1]; if (!q || !(dm || (t.scene === this.sceneOf(a) && this.owns(a, t) && okk("move")))) return;
        if (!dm && !f.step && f.l[f.i] !== e) return no("Зараз не ваш хід"); if (!dm && q[3]) return no("Герой уже побачив нове: скасувати цей рух може лише майстер"); if (!dm && [...this.toks.values()].some(y => y !== t && y.scene === t.scene && y.k !== "c" && !(this.hp(y)[1] > 0 && this.hp(y)[0] <= 0) && !this.apart(t, y) && this.sees(a, y) && q[0] < y.x + (y.s || 1) && y.x < q[0] + (t.s || 1) && q[1] < y.y + (y.s || 1) && y.y < q[1] + (t.s || 1))) return no("Там уже хтось стоїть");
        const mv = Math.max(0, e.mv - q[2]), um = e.um.slice(0, -1); this.move(ws, { ...a, r: "dm" }, { id: t.id, x: q[0], y: q[1], jump: 1 }, no); e.mv = mv; e.um = um; for (const z of f.l) if (z.oa === t.id) delete z.oa; this.fsend(); return;
      }
      case "door": {
        const o = this.objs.get(d.id); if (!o || o.k !== "w" || o.w !== "d") return; if (!dm) return this.onMsg(ws, JSON.stringify({ ...d, t: "win", do: o.o ? "shut" : "open" }));
        o.o = o.o ? 0 : 1; if (o.o) o.lk = 0; this.saveObj(o); this.dirty(); this.ob(o); this.sight(o.sc); return;
      }
      case "open": { // скриня або крамниця
        const t = this.toks.get(d.id); if (!t || !this.sees(a, t)) return; if (t.k === "c") { if (!okk("loot")) return; if (!dm && !this.near(a, t)) return no("Підійдіть до скрині впритул"); if (t.lk && !dm) return no("Скриню замкнено"); if (!t.op) { t.op = 1; this.saveTok(t); this.tok(t); } this.loot(t, ws); }
        else if (t.shop) { if (!okk("trade")) return; if (!dm && !this.near(a, t, 2)) return no("Підійдіть до торговця ближче"); if (!dm && !this.fit(t)) return no("Торговець зараз не може торгувати"); this.wares(t, ws); } return;
      }
      case "take": {
        const t = this.toks.get(d.id), h = str(d.h, 40); if (!t || t.k !== "c" || !okk("loot")) return; if (!this.st.hs[h]) return no("Спершу оберіть героя"); if (!dm && (!(a.h.includes(h) || a.h.includes("*")) || !this.near(a, t) || t.lk)) return no("Підійдіть до скрині впритул");
        if (d.gold) { const g = t.gold || 0; if (!g) return; t.gold = 0; this.job(h, "give", { gold: g, src: "Скриня" }); this.log({ k: "sys", x: `${this.hn(h)} забирає монети зі скрині: ${this.cash(g)}` }); }
        else { const i = (t.it || []).findIndex(x => x.i === d.i); if (i < 0) { this.loot(t, ws); return no("Цю річ уже забрали"); } const x = t.it[i], q = int(d.q, 1, x.q, 1); x.q -= q; if (x.q <= 0) t.it.splice(i, 1); this.job(h, "give", { items: [{ n: x.n, q, w: x.w ?? null }], src: "Скриня" }); this.log({ k: "sys", x: `${this.hn(h)} забирає зі скрині: ${x.n}${q > 1 ? " ×" + q : ""}` }); }
        this.saveTok(t); this.tok(t); this.loot(t); return;
      }
      case "buy": {
        const t = this.toks.get(d.id), h = str(d.h, 40), s = t && t.shop; if (!s || !okk("trade")) return; if (!this.st.hs[h]) return no("Спершу оберіть героя"); if (!dm && (!(a.h.includes(h) || a.h.includes("*")) || !this.near(a, t, 2))) return no("Підійдіть до торговця ближче"); if (!dm && !this.fit(t)) return no("Торговець зараз не може торгувати"); const x = s.it.find(y => y.i === d.i), q = int(d.q, 1, 99, 1); if (!x) return no("Цього вже немає"); if (x.q != null && x.q < q) return no("Стільки немає");
        const c = Math.max(0, Math.round(this.price(s, x, h) * q)), H = this.st.hs[h]; if (H && H.cp != null && H.cp < c) return no(`Не вистачає монет: треба ${this.cash(c)}`); if (x.q != null) { x.q -= q; } this.saveTok(t); this.tok(t); this.job(h, "give", { items: [{ n: x.n, q, w: x.w ?? null }], gold: -c, src: t.name, back: { id: t.id, i: x.i, q }, say: `${this.hn(h)} купує: ${x.n}${q > 1 ? " ×" + q : ""} за ${this.cash(c)}` }); this.wares(t); return;
      }
      case "sell": {
        const t = this.toks.get(d.id), h = str(d.h, 40), s = t && t.shop; if (!s || !okk("trade")) return; if (!this.st.hs[h]) return no("Спершу оберіть героя"); if (!dm && (!(a.h.includes(h) || a.h.includes("*")) || !this.near(a, t, 2))) return no("Підійдіть до торговця ближче"); if (!dm && !this.fit(t)) return no("Торговець зараз не може торгувати"); const n = str(d.n, 80), q = int(d.q, 1, 999, 1), g = this.worth(s, n); if (!g) return no("Цей торговець такого не купує"); const c = Math.round(g * (s.by ?? 50) / 100) * q; if (!c) return no("За це нічого не дадуть");
        this.job(h, "give", { drop: { n, q }, gold: c, src: t.name, to: { id: t.id, p: g }, say: `${this.hn(h)} продає: ${n}${q > 1 ? " ×" + q : ""} за ${this.cash(c)}` }); return;
      }
      case "say": {
        const x = str(d.x, 1500).trim(), to = Array.isArray(d.to) && d.to.length ? ids(d.to, 20) : null; if (!x || !okk(to ? "pm" : "chat")) return; this.log({ k: "say", uid: dm ? "dm" : a.uid, n: a.n, x, ...(to ? { to } : {}) }); return;
      }
      case "note": { // особистий або спільний запис
        const own = d.own === "*" ? "*" : a.uid; if (own === "*" && isT(a)) return no("Журнал загону лише для гравців"); if (a.uid === "preview" || (own === "*" && !okk("shared"))) return; const o = d.id && this.notes.get(d.id); if (o && !(o.own === a.uid || (o.own === "*" && (dm || o.uid === a.uid || !d.del)))) return; if (d.del) { if (o) { this.notes.delete(o.id); this.sql.exec("DELETE FROM notes WHERE id=?", o.id); this.each(b => o.own === "*" || o.own === b.uid ? { t: "noted", id: o.id } : null); } return; }
        if (!o && [...this.notes.values()].filter(n => n.own === own).length >= 300) return no("Забагато записів"); const n = { id: o ? o.id : rid(), own: o ? o.own : own, uid: o ? o.uid : a.uid, by: o ? o.by : a.n, ti: str(d.ti, 120), x: str(d.x, 20000), at: Date.now(), ed: o && o.uid !== a.uid ? a.n : "" }; this.notes.set(n.id, n); this.sql.exec("INSERT OR REPLACE INTO notes VALUES(?,?,?)", n.id, n.own, JSON.stringify(n)); this.each(b => n.own === "*" || n.own === b.uid ? { t: "note", o: n } : null); return;
      }
      case "hs": { // короткий лист героя: хіти, КБ, рятунки, зір
        const l = Array.isArray(d.l) ? d.l.slice(0, 20) : []; let ch = 0, eye = 0; for (const q of l) { const id = str(q.id, 40); if (!dm && !(a.h.includes(id) || a.h.includes("*"))) continue; const o = { n: str(q.n, 60), hp: int(q.hp, 0, 9999, 0), max: int(q.max, 0, 9999, 0), ac: int(q.ac, 0, 60, 10), ini: int(q.ini, -20, 40, 0), spd: int(q.spd, 0, 500, 30), sv: ids(q.sv, 6).map(v => int(v, -20, 40, 0)), str: int(q.str, -5, 15, 0), thp: int(q.thp, 0, 999, 0), pb: int(q.pb, 0, 9, 2), ath: int(q.ath, -10, 40, 0), acr: int(q.acr, -10, 40, 0), rc: num(q.rc, 1, 6, 1), std: q.std ? 1 : 0, stl: int(q.stl, -10, 40, 0), thf: q.thf == null ? null : int(q.thf, -10, 40, 0), res: ids(q.res, 13), imm: ids(q.imm, 13), vul: ids(q.vul, 13), day: int(q.day, 1, 60, DAY), dark: int(q.dark, 0, 60, 0), conds: ids(q.conds, 20), conc: str(q.conc, 60), exh: int(q.exh, 0, 6, 0), insp: q.insp ? 1 : 0, hd: Array.isArray(q.hd) ? [int(q.hd[0], 4, 12, 8), int(q.hd[1], -5, 10, 0), int(q.hd[2], 0, 20, 0)] : null, cp: q.cp == null ? null : int(q.cp, 0, 1e9, 0), ds: q.ds ? { s: int(q.ds.s, 0, 3, 0), f: int(q.ds.f, 0, 3, 0), st: q.ds.st ? 1 : 0 } : null }, p = this.st.hs[id]; if (JSON.stringify(o) === JSON.stringify(p)) continue; if (!p || p.day !== o.day || p.dark !== o.dark || p.conds.includes("blinded") !== o.conds.includes("blinded")) eye = 1; if (p && p.conc && p.conc !== o.conc) for (const t of this.toks.values()) if (t.k === "h" && t.ref === id) for (const z of [...this.objs.values()]) if (z.k === "e" && z.by === t.id && z.conc && z.cs !== o.conc) this.fade(z); if (p && p.conc && p.conc !== o.conc) for (const t of [...this.toks.values()]) if (t.k === "h" && t.ref === id) this.unhold(t.id, o.conc); this.st.hs[id] = o; ch = 1; }
        if (ch) { this.put("hs"); this.each(() => ({ t: "hs", hs: this.st.hs })); } if (eye) for (const sc of this.scenes.keys()) if (this.viewers(sc).length) this.sight(sc); return;
      }
      case "jok": { const i = this.st.jobs.findIndex(j => j.id === d.id); if (i < 0) return; const j = this.st.jobs[i]; if (!dm && !(a.h.includes(j.hero) || a.h.includes("*"))) return; this.st.jobs.splice(i, 1); this.put("jobs"); if (d.ok && j.say) this.log({ k: "sys", x: j.say }); if (d.ok && j.to) this.stock(j); if (!d.ok && j.back) { const t = this.toks.get(j.back.id), x = t && t.shop && t.shop.it.find(y => y.i === j.back.i); if (x && x.q != null) { x.q += j.back.q; this.saveTok(t); this.tok(t); this.wares(t); } this.log({ k: "sys", x: `Покупка не відбулася: ${str(d.e, 80) || "не вистачило монет"}` }); } else if (!d.ok && j.drop) this.log({ k: "sys", x: `Продаж не відбувся: ${str(d.e, 80) || j.drop.n}` }); this.runJobs(); return; }
      case "ended": { const m = this.st.mus; if (m.id === d.id && m.on && Date.now() - m.at > 4000) this.song("next", 1); return; }
      default: if (!dm) no("Це може лише майстер");
    }
  }
  hn(h) { return (this.st.hs[h] || {}).n || "Герой"; }
  cash(c) { return [["зм", 100], ["ср", 10], ["мм", 1]].map(([u, k]) => { const n = Math.floor(c / k); c -= n * k; return n ? n + " " + u : ""; }).filter(Boolean).join(" ") || "0 зм"; }
  // скільки мідяків коштує річ для цього торговця. 0: він її не бере. Ціну з браузера гравця не слухаємо
  worth(s, n) {
    const k = nkey(n), r = Object.hasOwn(this.st.bp, k) ? this.st.bp[k] : PRICES.get(k), w = s.it.find(x => nkey(x.n) === k), i = TRADES.indexOf(s.ty);
    return r ? w || i < 0 || r[1] >> i & 1 ? r[0] : 0 : w ? w.p : 0;
  }
  // продане лягає на полицю, щойно лист героя підтвердив продаж
  stock(j) {
    const t = this.toks.get(j.to.id), s = t && t.shop; if (!s) return; const x = s.it.find(y => nkey(y.n) === nkey(j.drop.n));
    if (x) { if (x.q != null) x.q = Math.min(9999, x.q + j.drop.q); } else if (s.it.length < 120) s.it.push({ i: rid().slice(0, 8), n: j.drop.n, q: j.drop.q, w: null, p: j.to.p }); // shortcut: на полиці до 120 різних речей, понад це продане зникає
    this.saveTok(t); this.tok(t); this.wares(t);
  }
  price(s, x, h) { return x.p * (100 + (s.d || 0)) / 100 * (100 + ((s.dh || {})[h] || 0)) / 100; }
  loot(t, only) { const f = a => ({ t: "loot", id: t.id, it: t.it || [], gold: t.gold || 0, n: t.name || "Скриня" }); if (only) return only.send(JSON.stringify(f())); this.each(a => this.sceneOf(a) === t.scene && t.op && (a.r === "dm" || this.near(a, t)) ? { ...f(), soft: 1 } : null); }
  wares(t, only) { const s = t.shop, f = a => ({ t: "wares", id: t.id, n: t.name, ty: s.ty, by: s.by ?? 50, d: s.d || 0, dh: s.dh || {}, it: s.it.map(x => ({ ...x, c: a.r === "dm" ? x.p : Math.round(this.price(s, x, a.h[0] === "*" ? "" : a.h[0])) })) }); if (only) return only.send(JSON.stringify(f(this.at(only)))); this.each(a => this.sceneOf(a) === t.scene && (a.r === "dm" || this.near(a, t, 2)) ? { ...f(a), soft: 1 } : null); }
  song(w, end) {
    const m = this.st.mus, now = Date.now(), cur = this.songs.get(m.id), l = [...this.songs.values()].filter(s => !cur || s.g === cur.g); const go = id => Object.assign(m, { id, on: 1, at: now, pos: 0 });
    if (end && m.loop === "one") go(m.id); else if (w === "next" || w === "prev") { if (!l.length) { m.on = 0; } else { let i = l.findIndex(s => s.id === m.id); if (m.shuf && l.length > 1 && w === "next") { let k; do k = Math.floor(Math.random() * l.length); while (k === i); i = k; } else { i += w === "next" ? 1 : -1; if (end && i >= l.length && m.loop === "off") { m.on = 0; m.pos = 0; this.put("mus"); this.each(() => ({ t: "mus", m, now })); return; } i = (i + l.length) % l.length; } go(l[i].id); } }
    this.put("mus"); this.each(() => ({ t: "mus", m, now }));
  }

  /* ---------- лише майстер ---------- */
  dmMsg(ws, a, d, no) {
    const sc = this.sceneOf(a);
    switch (d.t) {
      case "add": {
        const o = d.o || {}, t = { id: rid(), scene: sc, x: 0, y: 0, k: ["h", "f", "n", "c"].includes(o.k) ? o.k : "n", ref: str(o.ref, 60) }; if (this.toks.size >= 800) return no("Забагато токенів"), 1;
        if (t.k === "h") for (const q of [...this.toks.values()]) if (q.k === "h" && q.ref === t.ref && q.scene === t.scene) this.drop(q); this.patch(t, o); this.saveTok(t); if (t.lt) this.dirty(); this.tok(t); if (t.k === "h" || t.lt) this.sight(sc); return 1;
      }
      case "upd": { const t = this.toks.get(d.id); if (!t) return 1; const old = { ...t }; this.patch(t, d.o || {}); if ("conds" in (d.o || {}) && !t.conds.includes("grappled")) { delete t.gb; delete t.gd; } if ("conds" in (d.o || {}) && t.cb) t.cb = t.cb.filter(q => t.conds.includes(q[0])); this.saveTok(t); if (t.k !== "h") { if (helpless(t.conds) || (t.max > 0 && t.hp <= 0)) this.lost(t); else if (t.hp < old.hp) this.conc(t, old.hp - t.hp); } const eye = ["lt", "own", "dd", "dn", "x"].some(k => k in (d.o || {})); if (eye) this.dirty(); this.tok(t, null, old); const f = this.st.fight; if (f && !eye && f.l.some(e => e.id === t.id)) this.fsend(); if (eye) this.sight(t.scene); if (t.shop && d.o.shop) this.wares(t); if (t.k === "c" && ("it" in d.o || "gold" in d.o)) this.loot(t); return 1; }
      case "del": { const t = this.toks.get(d.id); if (t) { this.drop(t); if (t.k === "h" || t.lt || t.own) { this.dirty(); this.sight(t.scene); } } return 1; }
      case "fog": this.fogOp(d); return 1;
      case "view": if (this.scenes.has(d.id)) { ws.serializeAttachment({ ...a, sc: d.id }); ws.send(JSON.stringify(this.hello(ws))); } return 1;
      case "active": if (this.scenes.has(d.id)) { this.meta("active", d.id); this.leave(); this.fresh(); this.sight(d.id); } return 1;
      case "scene": { const id = d.id && this.scenes.has(d.id) ? d.id : rid(); if (this.scenes.size > 60) return no("Забагато сцен"), 1; this.saveScene(id, { ...this.scenes.get(id), name: str(d.name, 60) || "Сцена" }); if (!d.id) ws.serializeAttachment({ ...a, sc: id }); this.fresh(); return 1; }
      case "sdel": {
        if (!this.scenes.has(d.id) || this.scenes.size < 2) return no("Остання сцена має лишитися"), 1;
        for (const m of [...this.maps.values()]) if (m.scene === d.id) this.dropMap(m);
        this.sql.exec("DELETE FROM tokens WHERE scene=?", d.id); for (const [k, t] of this.toks) if (t.scene === d.id) this.toks.delete(k); this.sql.exec("DELETE FROM objs WHERE scene=?", d.id); for (const [k, o] of this.objs) if (o.sc === d.id) this.objs.delete(k);
        this.scenes.delete(d.id); this.sql.exec("DELETE FROM scenes WHERE id=?", d.id); if (this.st.fight && this.st.fight.sc === d.id) { this.st.fight = null; this.put("fight"); }
        this.sql.exec("DELETE FROM meta WHERE k=?", "tb:" + d.id); if (this.meta("active") === d.id) this.meta("active", [...this.scenes.keys()][0]); this.leave(); this.fresh(); return 1;
      }
      case "map": {
        const o = d.o || {}, w = Math.round(num(o.w, 1, 1000, 0)), h = Math.round(num(o.h, 1, 1000, 0));
        if (!/^[\w-]{4,24}$/.test(o.id || "") || this.maps.has(o.id) || !w || !h) return no("Карту не додано"), 1;
        this.saveMap({ id: o.id, scene: sc, name: str(o.name, 80), x: Math.round(num(o.x, -LIM, LIM, 0)), y: Math.round(num(o.y, -LIM, LIM, 0)), w, h, W: num(o.W, 1, 2e5, 1), H: num(o.H, 1, 2e5, 1), Z: Math.round(num(o.Z, 0, 12, 0)), fg: 1, fog: new Uint8Array(Math.ceil(w * h / 8)) }); this.fresh(sc); this.sight(sc); return 1;
      }
      case "mupd": {
        const m = this.maps.get(d.id); if (!m) return 1; const o = d.o || {};
        if ("x" in o) m.x = Math.round(num(o.x, -LIM, LIM, m.x)); if ("y" in o) m.y = Math.round(num(o.y, -LIM, LIM, m.y)); if ("name" in o) m.name = str(o.name, 80); if ("fg" in o) m.fg = o.fg ? 1 : 0;
        this.saveMap(m); this.fresh(m.scene); return 1;
      }
      case "mdel": { const m = this.maps.get(d.id); if (m) { this.dropMap(m); this.fresh(m.scene); } return 1; }
      case "bp": { // ціни схвалених власних речей
        const o = {}; for (const [k, v] of Object.entries(d.o || {}).slice(0, 1000)) if (Array.isArray(v)) o[nkey(str(k, 80))] = [int(v[0], 0, 1e8, 0), int(v[1], 0, 2 ** TRADES.length - 1, 0)]; this.st.bp = o; this.put("bp"); return 1;
      }
      case "env": { // день і ніч, погода, живий зір
        const s = { ...this.scenes.get(sc) }, o = d.o || {}; if ("night" in o) { s.night = o.night ? 1 : 0; s.nat = Date.now(); } if ("vis" in o) s.vis = o.vis ? 1 : 0;
        if (o.wx) { const w = {}; for (const k of ["rain", "fog", "wind", "sand", "leaf", "snow"]) if (o.wx[k] > 0) w[k] = num(o.wx[k], 0, 1, 0); s.wx = w; } if ("dir" in o) s.dir = num(o.dir, -360, 720, 0); this.saveScene(sc, s); this.dirty(); this.each(b => this.sceneOf(b) === sc ? { t: "env", s: { id: sc, ...s } } : null); if ("night" in o || "vis" in o) this.sight(sc); return 1;
      }
      case "ob": { // стіни, світло, приміщення
        const l = Array.isArray(d.l) ? d.l.slice(0, 300) : [], out = []; for (const q of l) { const k = { w: "w", l: "l", z: "z" }[q.k]; if (!k) continue; const old = q.id && this.objs.get(q.id); if (!old && this.list(sc, k).length >= OB[k]) { no("Забагато позначок"); break; } const o = { id: old ? old.id : rid(), sc, k };
          if (k === "w") { o.a = (q.a || []).slice(0, 4).map(v => +cell(v).toFixed(2)); if (o.a.length < 4 || (o.a[0] === o.a[2] && o.a[1] === o.a[3])) continue; o.w = ["w", "n", "d"].includes(q.w) ? q.w : "w"; o.o = o.w === "w" ? 0 : int(q.o, 0, 2, 0); if (o.w !== "w") for (const k of ["dc", "db"]) if (q[k]) o[k] = int(q[k], 1, 40, 15); o.lk = o.w !== "w" && q.lk ? 1 : 0; if (o.w === "n" && o.lk) o.o = 0; }
          if (k === "l") { o.x = cell(q.x); o.y = cell(q.y); o.r = num(q.r, 0, 60, 4); o.m = num(q.m, 0, 60, 4); o.y2 = ["torch", "lamp", "fire", "magic"].includes(q.y2) ? q.y2 : "torch"; o.off = q.off ? 1 : 0; }
          if (k === "z") { o.x = cell(q.x); o.y = cell(q.y); o.w = num(q.w, 1, 1000, 1); o.h = num(q.h, 1, 1000, 1); o.d = q.d ? 1 : 0; }
          this.saveObj(o); out.push(o); }
        this.dirty(); for (const o of out) this.ob(o); if (out.length) this.sight(sc); if (d.r) ws.send(JSON.stringify({ t: "made", r: d.r, l: out.map(o => o.id) })); return 1;
      }
      case "obd": { const l = d.all ? [...this.objs.values()].filter(o => o.sc === sc && o.k === d.all) : ids(d.l, 400).map(i => this.objs.get(i)).filter(Boolean); for (const o of l) o.k === "e" ? this.fade(o, 1) : this.objDel(o); this.dirty(); this.sight(sc); return 1; }
      case "pause": this.st.pause = d.v ? 1 : 0; this.put("pause"); this.each(() => ({ t: "pause", v: this.st.pause })); return 1;
      case "fight": if (d.step) this.rounds(sc); else if (d.on) this.begin(ids(d.l, 60), sc, ids(d.sur, 60)); else { this.st.fight = null; for (const t of this.toks.values()) if (t.scene === sc && (t.fx || t.rcg || t.dodge)) { delete t.fx; delete t.rcg; delete t.dodge; this.saveTok(t); this.tok(t); } this.fsend(); this.log({ k: "sys", x: "Бій завершено" }); } return 1;
      case "fadd": { const f = this.st.fight, t = this.toks.get(d.id); if (f && t && f.step) { this.ent(t); this.fsend(); return 1; } if (!f || !t || f.l.some(e => e.id === t.id)) return 1; const cur = f.l[f.i]; f.l.push(this.ini(t)); f.l.sort((p, q) => q.v - p.v || q.z - p.z); f.i = f.l.indexOf(cur); this.fsend(); return 1; }
      case "ffree": { const f = this.st.fight; if (f) { f.free = d.v ? 1 : 0; this.fsend(); } return 1; }
      case "fset": { const f = this.st.fight, e = f && f.l.find(q => q.id === d.id); if (!e) return 1; if (f.step && !d.reset) { if (d.rm) { f.l = f.l.filter(q => q !== e); this.fsend(); } return 1; } const cur = f.l[f.i]; if ("v" in d) { e.v = int(d.v, -20, 60, e.v); f.l.sort((p, q) => q.v - p.v || q.z - p.z); f.i = f.l.indexOf(cur); } if (d.reset) { Object.assign(e, FRESH()); delete e.um; const t = this.toks.get(e.id); if (t && t.rcg) { delete t.rcg; this.saveTok(t); this.tok(t); } } if (d.go) { f.i = f.l.indexOf(e); this.turn(); return 1; } if (d.rm && f.l.length > 1) { const i = f.l.indexOf(e); f.l.splice(i, 1); if (i < f.i) f.i--; else if (e === cur) { f.i = i % f.l.length; this.turn(); return 1; } } this.fsend(); return 1; }
      case "apply": { const i = this.st.pend.findIndex(p => p.id === d.id); if (i < 0) return 1; const p = this.st.pend[i]; this.st.pend.splice(i, 1); this.put("pend"); if (!d.no) this.settle(p, d); this.pend(); return 1; }
      case "train": this.train(sc, d.v); this.leave(); if (d.v) this.testIn(sc); this.fresh(); return 1;
      case "snap": if (d.o && JSON.stringify(d.o).length < 9e5) { const S = this.st.snap || {}; for (const [h, o] of Object.entries(d.o)) if (!S[h] && this.trains(h)) S[h] = o; if (Object.keys(S).length) { this.st.snap = S; this.put("snap"); } } return 1;
      case "camp": this.camp(d, no); return 1;
      case "ask": { // майстер просить героїв кинути перевірку; СК бачить лише він
        const h = [...new Set(ids(d.h, 20))].filter(q => this.st.hs[q]), ti = str(d.ti, 60), k = str(d.k, 8); if (!h.length || !ti) return no("Оберіть героїв і перевірку"), 1; const id = rid(), dc = int(d.dc, 1, 40, 10); for (const q of Object.keys(this.st.ask).slice(0, -9)) delete this.st.ask[q]; this.st.ask[id] = { h: [...h], ti, dc }; this.put("ask");
        this.log({ k: "sys", x: `Майстер просить перевірку: ${ti}. ${h.map(q => this.hn(q)).join(", ")}` }); this.log({ k: "sys", hid: 1, x: `СК перевірки «${ti}»: ${dc}` });
        for (const q of h) { let n = 0; const m = { t: "ask", id, h: q, n: this.hn(q), ti, k }; this.each(b => b.r === "p" && b.uid !== "preview" && (b.h.includes(q) || b.h.includes("*")) ? (n++, m) : null); if (!n) ws.send(JSON.stringify(m)); } return 1;
      }
      case "ten": { // лічильник напруги, бачить лише майстер
        const o = this.st.ten; if (d.off) this.st.ten = null; else if (d.m) this.st.ten = { n: str(d.n, 60) || "Напруга", m: int(d.m, 1, 99, 6), v: 0 }; else if (o) { o.v = Math.max(0, Math.min(o.m, o.v + int(d.v, -1, 1, 0))); if (o.v >= o.m && d.v > 0) this.log({ k: "sys", hid: 1, x: `Лічильник «${o.n}» заповнено` }); }
        this.put("ten"); this.each(b => b.r === "dm" ? { t: "ten", d: this.st.ten } : null); return 1;
      }
      case "give": { const gn = (d.items || []).slice(0, 30).map(x => `${str(x.n, 80)}${+x.q > 1 ? " ×" + int(x.q, 1, 9999, 1) : ""}`), gg = int(d.gold, -1e8, 1e8, 0); if (gn.length || gg) this.log({ k: "sys", x: `${ids(d.h, 20).map(h => this.hn(h)).join(", ")}: ${[gn.join(", "), gg ? (gg > 0 ? "+" : "−") + this.cash(Math.abs(gg)) : ""].filter(Boolean).join(", ")}` }); for (const h of ids(d.h, 20)) this.job(h, "give", { items: (d.items || []).slice(0, 30).map(x => ({ n: str(x.n, 80), q: int(x.q, 1, 9999, 1), w: x.w ?? null })), gold: int(d.gold, -1e8, 1e8, 0), src: "Майстер" }); return 1; }
      case "perm": { const u = str(d.uid, 130), o = this.st.perms[u] ||= {}; if (RIGHTS.includes(d.k)) { if (d.v == null) delete o[d.k]; else o[d.k] = d.v ? 1 : 0; } this.put("perms"); this.dmInfo(); this.each(b => b.r === "dm" ? null : { t: "may", may: this.rights(b) }); return 1; }
      case "ps": { const u = str(d.uid, 130); if (d.sc && this.scenes.has(d.sc)) this.st.ps[u] = d.sc; else delete this.st.ps[u]; this.put("ps"); this.leave(); this.dmInfo(); this.each((b, w) => b.uid === u ? this.hello(w) : null); this.sight(d.sc || this.meta("active")); return 1; }
      case "block": { const u = str(d.uid, 130); if (d.v) this.st.blocked[u] = 1; else delete this.st.blocked[u]; this.put("blocked"); this.dmInfo(); if (d.v) for (const w of this.ctx.getWebSockets()) if (base(this.at(w)) === u) w.close(4003, "blocked"); return 1; }
      case "doc": {
        const old = d.id && this.docs.get(d.id); if (d.del) { if (old) { this.docs.delete(old.id); this.sql.exec("DELETE FROM docs WHERE id=?", old.id); this.each(() => ({ t: "docd", id: old.id })); } return 1; }
        const o = { id: old ? old.id : rid(), ti: str(d.ti, 120), x: str(d.x, 20000), img: str(d.img, 40), ...(d.tr || (old && old.tr) ? { tr: 1 } : {}), st: ["letter", "order", "page", "poster", "map", "scrap"].includes(d.st) ? d.st : "letter", to: d.to === "*" ? "*" : ids(d.to, 40), at: Date.now() }; if (this.docs.size > 500 && !old) return no("Забагато документів"), 1; this.docs.set(o.id, o); this.sql.exec("INSERT OR REPLACE INTO docs VALUES(?,?)", o.id, JSON.stringify(o)); this.each(b => b.uid === "preview" ? null : this.mine(b, o) ? { t: "doc", o, pop: b.r !== "dm" && !d.quiet ? 1 : 0 } : old && this.mine(b, old) ? { t: "docd", id: o.id } : null); return 1;
      }
      case "clog": this.sql.exec("DELETE FROM msgs"); this.each(b => this.book(b)); return 1;
      case "sadd": { const s = d.o || {}, o = { id: /^[\w-]{4,24}$/.test(s.id || "") ? s.id : rid(), n: str(s.n, 120), g: s.g === "f" ? "f" : "b", y: str(s.y, 60), yl: str(s.yl, 80), parts: int(s.parts, 0, 200, 0), ty: /^audio\//.test(s.ty) ? str(s.ty, 40) : "audio/mpeg" }; if (this.songs.size > 200 || (!o.y && !o.yl && !o.parts)) return no("Не вдалося додати"), 1; this.songs.set(o.id, o); this.sql.exec("INSERT OR REPLACE INTO songs VALUES(?,?,?)", o.id, Date.now(), JSON.stringify(o)); this.each(() => ({ t: "songs", l: [...this.songs.values()] })); return 1; }
      case "supd": { const s = this.songs.get(d.id); if (!s) return 1; if (d.del) { this.songs.delete(s.id); this.sql.exec("DELETE FROM songs WHERE id=?", s.id); this.sql.exec("DELETE FROM aud WHERE id=?", s.id); if (this.st.mus.id === s.id) { this.st.mus = { ...this.st.mus, id: "", on: 0 }; this.song(""); } } else { if ("n" in d) s.n = str(d.n, 120); if ("g" in d) s.g = d.g === "f" ? "f" : "b"; this.sql.exec("UPDATE songs SET json=? WHERE id=?", JSON.stringify(s), s.id); } this.each(() => ({ t: "songs", l: [...this.songs.values()] })); return 1; }
      case "mus": {
        const m = this.st.mus, now = Date.now(), at = () => m.on ? (now - m.at) / 1000 : m.pos || 0; if (d.w === "play" && this.songs.has(d.id)) Object.assign(m, { id: d.id, on: 1, at: now, pos: 0 }); else if (d.w === "pause") Object.assign(m, { pos: at(), on: 0 }); else if (d.w === "go" && m.id) Object.assign(m, { on: 1, at: now - (m.pos || 0) * 1000 }); else if (d.w === "go" && this.songs.size) Object.assign(m, { id: ([...this.songs.values()].find(x => x.g !== "f") || [...this.songs.values()][0]).id, on: 1, at: now, pos: 0 }); else if (d.w === "seek") { const p = num(d.v, 0, 86400, 0); Object.assign(m, { pos: p, at: now - p * 1000 }); } else if (d.w === "loop") m.loop = ["all", "one", "off"].includes(d.v) ? d.v : "all"; else if (d.w === "shuf") m.shuf = d.v ? 1 : 0; else if (d.w === "next" || d.w === "prev") { this.song(d.w); return 1; } else if (d.w === "auto") m.auto = d.v ? 1 : 0; this.song(""); return 1;
      }
    }
    return 0;
  }
  patch(t, o) {
    if ("x" in o) t.x = cell(o.x); if ("y" in o) t.y = cell(o.y);
    if ("s" in o) t.s = num(o.s, .5, 8, 1); t.s ||= 1; if ("ik" in o) t.ik = num(o.ik, .5, 8, 1); if ("r" in o) t.r = int(o.r, -720, 720, 0);
    for (const k of ["name", "img", "col", "sp", "cl", "ro", "fc", "ck"]) if (k in o) t[k] = str(o[k], 80);
    for (const k of ["hp", "max", "ac"]) if (k in o) t[k] = int(o[k], 0, 9999, 0); if ("ini" in o) t.ini = int(o.ini, -20, 40, 0); if ("pp" in o) t.pp = int(o.pp, 0, 40, 0); if ("spd" in o) t.spd = int(o.spd, 0, 500, 30);
    for (const k of ["hid", "nv", "lk", "op", "vhp"]) if (k in o) t[k] = o[k] ? 1 : 0;
    for (const k of ["dd", "dn"]) if (k in o) { if (o[k] == null || o[k] === "") delete t[k]; else t[k] = int(o[k], 0, 60, 0); }
    if ("sv" in o) t.sv = ids(o.sv, 6).map(v => int(v, -20, 40, 0)); for (const k of ["res", "imm", "vul", "conds"]) if (k in o) t[k] = ids(o[k], 20); if ("own" in o) t.own = ids(o.own, 20); if ("tg" in o) t.tg = ids(o.tg, 8); if ("lm" in o) t.lm = int(o.lm, 0, 9, 0); if ("rch" in o) t.rch = num(o.rch, 1, 6, 1);
    if ("lt" in o) { if (o.lt) t.lt = [num(o.lt[0], 0, 60, 4), num(o.lt[1], 0, 60, 4), str(o.lt[2], 10)]; else delete t.lt; }
    const items = l => (Array.isArray(l) ? l : []).slice(0, 120).map(x => ({ i: str(x.i, 16) || rid().slice(0, 8), n: str(x.n, 80), q: x.q == null ? null : int(x.q, 0, 9999, 1), w: x.w == null ? null : num(x.w, 0, 9999, 0) }));
    if ("it" in o) t.it = items(o.it).map(x => ({ ...x, q: x.q || 1 })); if ("gold" in o) t.gold = int(o.gold, 0, 1e9, 0);
    if ("shop" in o) { if (!o.shop) delete t.shop; else { const s = o.shop, dh = {}; for (const [k, v] of Object.entries(s.dh || {}).slice(0, 20)) if (+v) dh[str(k, 40)] = int(v, -100, 300, 0); t.shop = { ty: str(s.ty, 40), by: int(s.by, 0, 100, 50), d: int(s.d, -100, 300, 0), dh, it: items(s.it).map((x, i) => ({ ...x, p: int(s.it[i].p, 0, 1e8, 0) })) }; } }
  }
  drop(t) { if (t.k !== "h") this.lost(t); const l = []; this.each((a, w) => { if (this.sees(a, t)) l.push(w); }); this.toks.delete(t.id); this.sql.exec("DELETE FROM tokens WHERE id=?", t.id); for (const w of l) try { w.send(JSON.stringify({ t: "rm", id: t.id })); } catch (e) {} const f = this.st.fight; if (f && f.step) { f.l = f.l.filter(e => e.id !== t.id); this.fsend(); } else if (f && f.l.some(e => e.id === t.id)) { const cur = f.l[f.i]; if (cur.id === t.id) { if (f.l.length > 1) this.next(); else this.st.fight = null; } if (this.st.fight) { const c = f.l[f.i]; f.l = f.l.filter(e => e.id !== t.id); f.i = Math.max(0, f.l.indexOf(c)); } this.fsend(); } }
  dropMap(m) { this.maps.delete(m.id); this.sql.exec("DELETE FROM maps WHERE id=?", m.id); this.sql.exec("DELETE FROM tiles WHERE k>=? AND k<?", m.id + "/", m.id + "0"); }
  fogOp(d) {
    const m = this.maps.get(d.id); if (!m || !Array.isArray(d.r)) return; const v = d.v ? 1 : 0, r = [];
    for (const q of d.r.slice(0, 400)) {
      const x0 = Math.max(0, Math.floor(+q[0] || 0)), y0 = Math.max(0, Math.floor(+q[1] || 0)), x1 = Math.min(m.w, x0 + Math.floor(+q[2] || 0)), y1 = Math.min(m.h, y0 + Math.floor(+q[3] || 0));
      if (x1 <= x0 || y1 <= y0) continue; r.push([x0, y0, x1 - x0, y1 - y0]); const R = d.c ? (x1 - x0) / 2 : 0;
      for (let y = y0; y < y1; y++) for (let x = x0; x < x1; x++) { if (R && Math.hypot(x + .5 - x0 - R, y + .5 - y0 - R) > R) continue; const i = y * m.w + x; if (v) m.fog[i >> 3] |= 1 << (i & 7); else m.fog[i >> 3] &= ~(1 << (i & 7)); }
    }
    this.saveMap(m); if (!v && this.live(m.scene)) this.look(m.scene).forEach(S => this.learn(m.scene, S));
    const fog = b64(m.fog); this.each((a, ws) => this.sceneOf(a) !== m.scene ? null : { t: "fogs", id: m.id, fog, ...(a.r === "dm" ? {} : { toks: this.view(a), ob: this.news(ws, a) }) });
  }
  webSocketClose(ws) { try { ws.close(1000); } catch (e) {} this.who(ws); for (const j of this.st.jobs) { j.sa = 0; j.tr = -1; } this.runJobs(ws); }
  webSocketError(ws) { this.who(ws); }
}
