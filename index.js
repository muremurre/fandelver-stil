// Сервер ігрового стола. Один об'єкт Table тримає всі сцени, карти, токени й туман.
// Вхід перевіряє Firestore сайту: хто може читати dm/, той майстер; хто має свій запис у keys/, той гравець.
import { DurableObject } from "cloudflare:workers";

const CORS = { "access-control-allow-origin": "*", "access-control-allow-headers": "authorization,content-type", "access-control-allow-methods": "GET,POST,OPTIONS", "access-control-max-age": "86400" };
const json = (o, status = 200) => new Response(JSON.stringify(o), { status, headers: { ...CORS, "content-type": "application/json", "cache-control": "no-store" } });

export default {
  async fetch(req, env) {
    if (req.method === "OPTIONS") return new Response(null, { headers: CORS });
    if (new URL(req.url).pathname === "/") return json({ ok: true, name: "Стіл «Війна за Фанделвер»" });
    return env.TABLE.get(env.TABLE.idFromName("main")).fetch(req);
  }
};

const enc = new TextEncoder(), dec = new TextDecoder();
const b64 = u => { let s = ""; for (let i = 0; i < u.length; i += 8192) s += String.fromCharCode(...u.subarray(i, i + 8192)); return btoa(s); };
const url64 = s => s.replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const un64 = s => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), c => c.charCodeAt(0));
const rid = () => crypto.randomUUID().replace(/-/g, "").slice(0, 12);
const num = (v, a, b, d) => { v = +v; return Number.isFinite(v) ? Math.min(b, Math.max(a, v)) : d; };
const str = (v, n) => String(v == null ? "" : v).slice(0, n);
const TILE = 512, LIM = 4096;

export class Table extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.sql = ctx.storage.sql;
    this.sql.exec(`CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
      CREATE TABLE IF NOT EXISTS scenes(id TEXT PRIMARY KEY, o INTEGER, json TEXT);
      CREATE TABLE IF NOT EXISTS maps(id TEXT PRIMARY KEY, scene TEXT, json TEXT, fog BLOB);
      CREATE TABLE IF NOT EXISTS tiles(k TEXT PRIMARY KEY, b BLOB) WITHOUT ROWID;
      CREATE TABLE IF NOT EXISTS tokens(id TEXT PRIMARY KEY, scene TEXT, json TEXT);
      CREATE TABLE IF NOT EXISTS imgs(id TEXT PRIMARY KEY, type TEXT, b BLOB);`);
    this.scenes = new Map(this.sql.exec("SELECT * FROM scenes ORDER BY o").toArray().map(r => [r.id, JSON.parse(r.json)]));
    this.maps = new Map(this.sql.exec("SELECT * FROM maps").toArray().map(r => [r.id, { ...JSON.parse(r.json), id: r.id, scene: r.scene, fog: new Uint8Array(r.fog) }]));
    this.toks = new Map(this.sql.exec("SELECT * FROM tokens").toArray().map(r => [r.id, { ...JSON.parse(r.json), id: r.id, scene: r.scene }]));
    if (!this.scenes.size) this.saveScene("s1", { name: "Світ" });
    if (!this.scenes.has(this.meta("active"))) this.meta("active", [...this.scenes.keys()][0]);
    if (!this.meta("secret")) this.meta("secret", rid() + rid() + rid());
  }
  meta(k, v) {
    if (v === undefined) { const r = this.sql.exec("SELECT v FROM meta WHERE k=?", k).toArray()[0]; return r && r.v; }
    this.sql.exec("INSERT OR REPLACE INTO meta VALUES(?,?)", k, String(v));
  }
  saveScene(id, s) { const o = [...this.scenes.keys()].indexOf(id); this.scenes.set(id, s); this.sql.exec("INSERT OR REPLACE INTO scenes VALUES(?,?,?)", id, o < 0 ? this.scenes.size : o, JSON.stringify(s)); }
  saveMap(m) { const { id, scene, fog, ...j } = m; this.maps.set(id, m); this.sql.exec("INSERT OR REPLACE INTO maps VALUES(?,?,?,?)", id, scene, JSON.stringify(j), fog); }
  saveTok(t) { const { id, scene, ...j } = t; this.toks.set(id, t); this.sql.exec("INSERT OR REPLACE INTO tokens VALUES(?,?,?)", id, scene, JSON.stringify(j)); }

  /* ---------- вхід ---------- */
  async key() { return this._k ||= crypto.subtle.importKey("raw", enc.encode(this.meta("secret")), { name: "HMAC", hash: "SHA-256" }, false, ["sign", "verify"]); }
  async seal(o) { const p = url64(b64(enc.encode(JSON.stringify(o)))); return p + "." + url64(b64(new Uint8Array(await crypto.subtle.sign("HMAC", await this.key(), enc.encode(p))))); }
  async open(s) {
    try {
      const [p, g] = String(s || "").split(".");
      if (!g || !await crypto.subtle.verify("HMAC", await this.key(), un64(g), enc.encode(p))) return null;
      const o = JSON.parse(dec.decode(un64(p))); return o.exp > Date.now() ? o : null;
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
        const me = await this.login(str((await req.json()).token, 6000));
        return me ? json({ s: await this.seal({ ...me, exp: Date.now() + 12 * 36e5 }), role: me.r, name: me.n, heroes: me.h }) : json({ error: "Немає доступу" }, 403);
      }
      const me = await this.open(p[0] === "ws" ? u.searchParams.get("s") : (req.headers.get("authorization") || "").slice(7));
      if (!me) return json({ error: "Увійдіть знову" }, 401);
      const dm = me.r === "dm";
      if (p[0] === "ws") {
        if (req.headers.get("upgrade") !== "websocket") return json({ error: "ws" }, 426);
        const [c, s] = Object.values(new WebSocketPair());
        this.ctx.acceptWebSocket(s);
        const as = dm && u.searchParams.get("as") === "p";
        s.serializeAttachment({ r: as ? "p" : me.r, uid: me.uid, n: me.n, h: me.h, exp: me.exp, sc: "" });
        s.send(JSON.stringify(this.hello(s))); this.who();
        return new Response(null, { status: 101, webSocket: c });
      }
      if (p[0] === "tile") {
        const m = this.maps.get(p[1]), [z, x, y] = p.slice(2).map(Number);
        if (!m || !(dm || (m.scene === this.meta("active") && this.mayTile(m, z, x, y)))) return json({ error: "закрито" }, 403);
        return this.blob(this.sql.exec("SELECT b FROM tiles WHERE k=?", `${m.id}/${z}/${x}/${y}`).toArray()[0]);
      }
      if (p[0] === "img" && req.method === "GET") {
        if (!dm && ![...this.toks.values()].some(t => t.img === p[1] && this.sees(me, t))) return json({ error: "закрито" }, 403);
        return this.blob(this.sql.exec("SELECT b,type FROM imgs WHERE id=?", p[1]).toArray()[0]);
      }
      if (!dm) return json({ error: "Лише для майстра" }, 403);
      if (p[0] === "img" && req.method === "POST") {
        const b = await req.arrayBuffer(); if (b.byteLength > 6e5) return json({ error: "Завелика картинка" }, 413);
        const h = [...new Uint8Array(await crypto.subtle.digest("SHA-256", b))].slice(0, 9).map(v => v.toString(16).padStart(2, "0")).join("");
        const ty = req.headers.get("content-type") || "";
        this.sql.exec("INSERT OR REPLACE INTO imgs VALUES(?,?,?)", h, /^image\/(webp|png|jpeg)$/.test(ty) ? ty : "image/webp", b); return json({ id: h });
      }
      // пачка шматків карти: [4 байти довжини][JSON [[z,x,y,довжина],...]][байти підряд]
      if (p[0] === "tiles" && req.method === "POST") {
        const id = p[1]; if (!/^[\w-]{4,24}$/.test(id) || this.maps.has(id)) return json({ error: "Карта вже є" }, 409);
        const b = await req.arrayBuffer(), n = new DataView(b).getUint32(0), l = JSON.parse(dec.decode(new Uint8Array(b, 4, n))); let o = 4 + n;
        if (l.some(t => !(t[3] > 0 && t[3] < 19e5))) return json({ error: "Завеликий шматок" }, 413);
        for (const [z, x, y, c] of l) { this.sql.exec("INSERT OR REPLACE INTO tiles VALUES(?,?)", `${id}/${+z}/${+x}/${+y}`, b.slice(o, o + c)); o += c; }
        return json({ ok: l.length, size: this.sql.databaseSize });
      }
      if (p[0] === "backup") return json({ scenes: [...this.scenes], maps: [...this.maps.values()].map(m => ({ ...m, fog: b64(m.fog) })), tokens: [...this.toks.values()] });
      return json({ error: "?" }, 404);
    } catch (e) { return json({ error: String(e && e.message || e).slice(0, 200) }, 500); }
  }
  blob(r) { return r ? new Response(r.b, { headers: { ...CORS, "content-type": r.type || "image/webp", "cache-control": "private, max-age=31536000, immutable" } }) : json({ error: "нема" }, 404); }

  /* ---------- туман: біт 1 = відкрито ---------- */
  seen(m, x, y) { if (!m.fg) return true; const i = y * m.w + x; return x >= 0 && y >= 0 && x < m.w && y < m.h && !!(m.fog[i >> 3] & 1 << (i & 7)); }
  // великі шматки віддаємо, лише коли в них відкрито все; найдрібніші, коли відкрита хоч одна клітинка
  mayTile(m, z, x, y) {
    if (!m.fg) return true;
    const c = TILE * 2 ** z * m.w / m.W, e = 1e-6, x0 = Math.floor(x * c + e), y0 = Math.floor(y * c + e), x1 = Math.min(m.w, Math.ceil((x + 1) * c - e)), y1 = Math.min(m.h, Math.ceil((y + 1) * c - e));
    for (let j = y0; j < y1; j++) for (let i = x0; i < x1; i++) if (this.seen(m, i, j) === (z === 0)) return z === 0;
    return z !== 0;
  }
  sees(me, t) {
    if (me.r === "dm") return true;
    if (t.scene !== this.meta("active")) return false;
    if (this.owns(me, t)) return true;
    if (t.hid) return false;
    const n = Math.max(1, Math.round(t.s)), ms = [...this.maps.values()].filter(m => m.scene === t.scene);
    let on = false;
    for (const m of ms) for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) {
      const x = Math.floor(t.x + i + .01) - m.x, y = Math.floor(t.y + j + .01) - m.y;
      if (x >= 0 && y >= 0 && x < m.w && y < m.h) { on = true; if (this.seen(m, x, y)) return true; }
    }
    return !on;
  }
  owns(me, t) { return t.k === "h" && (me.h.includes("*") || me.h.includes(t.ref)); }
  // те, що дозволено знати гравцеві
  face(me, t) {
    if (me.r === "dm") return t;
    const { ref, hp, max, ac, nv, hid, name, ...o } = t;
    return t.k === "h" ? { ...o, ref, name } : { ...o, name: nv ? name : "", dead: max > 0 && hp <= 0 };
  }

  /* ---------- розсилка ---------- */
  at(ws) { return ws.deserializeAttachment() || {}; }
  sceneOf(a) { return a.r === "dm" && this.scenes.has(a.sc) ? a.sc : this.meta("active"); }
  hello(ws) {
    const a = this.at(ws), id = this.sceneOf(a), dm = a.r === "dm";
    return { t: "hello", me: { r: a.r, n: a.n, h: a.h }, scene: { id, ...this.scenes.get(id) }, active: this.meta("active"),
      scenes: dm ? [...this.scenes].map(([k, s]) => ({ id: k, name: s.name })) : null, size: dm ? this.sql.databaseSize : 0,
      maps: [...this.maps.values()].filter(m => m.scene === id).map(({ fog, ...m }) => ({ ...m, name: dm ? m.name : "", fog: b64(fog) })), toks: this.view(a) };
  }
  view(a) { const id = this.sceneOf(a); return [...this.toks.values()].filter(t => t.scene === id && this.sees(a, t)).map(t => this.face(a, t)); }
  each(f, not) { for (const ws of this.ctx.getWebSockets()) if (ws !== not) try { const m = f(this.at(ws), ws); if (m) ws.send(JSON.stringify(m)); } catch (e) {} }
  fresh() { this.each((a, ws) => this.hello(ws)); }
  who(not) { const l = []; this.each(a => { l.push(a.n); }, not); this.each(() => ({ t: "who", l: [...new Set(l)] }), not); }
  // токен змінився: хто бачить, отримує його; хто перестав бачити, отримує вказівку прибрати
  tok(t, not, live, old) { this.each(a => t.scene !== this.sceneOf(a) ? null : this.sees(a, t) ? { t: "tok", o: this.face(a, t), l: live ? 1 : 0 } : old && this.sees(a, old) ? { t: "rm", id: t.id } : null, not); }

  async webSocketMessage(ws, raw) {
    if (typeof raw !== "string" || raw.length > 60000) return;
    const a = this.at(ws), dm = a.r === "dm"; let d; try { d = JSON.parse(raw); } catch (e) { return; }
    if (a.exp < Date.now()) { ws.close(4001, "exp"); return; }
    const no = e => ws.send(JSON.stringify({ t: "err", e }));
    if (d.t === "ping") {
      const id = this.sceneOf(a), x = num(d.x, -LIM, LIM, 0), y = num(d.y, -LIM, LIM, 0);
      // позначку майстра з «показати всім» бачать усі, їхній екран переїжджає туди
      this.each(b => this.sceneOf(b) === id ? { t: "ping", x, y, n: a.n, go: dm && d.go ? 1 : 0 } : null); return;
    }
    if (d.t === "move") {
      const t = this.toks.get(d.id); if (!t || !(dm || (t.scene === this.meta("active") && this.owns(a, t)))) return no("Цей токен не ваш");
      const old = { ...t }; t.x = num(d.x, -LIM, LIM, t.x); t.y = num(d.y, -LIM, LIM, t.y);
      if (d.done) this.saveTok(t);
      this.tok(t, d.done ? null : ws, !d.done, old); return;
    }
    if (!dm) return no("Це може лише майстер");
    switch (d.t) {
      case "add": { const o = d.o || {}, t = { id: rid(), scene: this.sceneOf(a), x: 0, y: 0, k: ["h", "f", "n"].includes(o.k) ? o.k : "n", ref: str(o.ref, 60) }; if (this.toks.size >= 600) return no("Забагато токенів"); if (t.k === "h") for (const q of [...this.toks.values()]) if (q.k === "h" && q.ref === t.ref && q.scene === t.scene) this.drop(q); this.patch(t, o); this.saveTok(t); this.tok(t); break; }
      case "upd": { const t = this.toks.get(d.id); if (!t) return; const old = { ...t }; this.patch(t, d.o || {}); this.saveTok(t); this.tok(t, null, 0, old); break; }
      case "del": { const t = this.toks.get(d.id); if (t) this.drop(t); break; }
      case "fog": this.fogOp(d); break;
      case "view": if (this.scenes.has(d.id)) { ws.serializeAttachment({ ...a, sc: d.id }); ws.send(JSON.stringify(this.hello(ws))); } break;
      case "active": if (this.scenes.has(d.id)) { this.meta("active", d.id); this.fresh(); } break;
      case "scene": { const id = d.id && this.scenes.has(d.id) ? d.id : rid(); if (this.scenes.size > 60) return no("Забагато сцен"); this.saveScene(id, { ...this.scenes.get(id), name: str(d.name, 60) || "Сцена" }); if (!d.id) ws.serializeAttachment({ ...a, sc: id }); this.fresh(); break; }
      case "sdel": {
        if (!this.scenes.has(d.id) || this.scenes.size < 2) return no("Остання сцена має лишитися");
        for (const m of [...this.maps.values()]) if (m.scene === d.id) this.dropMap(m);
        this.sql.exec("DELETE FROM tokens WHERE scene=?", d.id); for (const [k, t] of this.toks) if (t.scene === d.id) this.toks.delete(k);
        this.scenes.delete(d.id); this.sql.exec("DELETE FROM scenes WHERE id=?", d.id);
        if (this.meta("active") === d.id) this.meta("active", [...this.scenes.keys()][0]); this.fresh(); break;
      }
      case "map": {
        const o = d.o || {}, w = Math.round(num(o.w, 1, 1000, 0)), h = Math.round(num(o.h, 1, 1000, 0));
        if (!/^[\w-]{4,24}$/.test(o.id || "") || this.maps.has(o.id) || !w || !h) return no("Карту не додано");
        this.saveMap({ id: o.id, scene: this.sceneOf(a), name: str(o.name, 80), x: Math.round(num(o.x, -LIM, LIM, 0)), y: Math.round(num(o.y, -LIM, LIM, 0)), w, h, W: num(o.W, 1, 2e5, 1), H: num(o.H, 1, 2e5, 1), Z: Math.round(num(o.Z, 0, 12, 0)), fg: 1, fog: new Uint8Array(Math.ceil(w * h / 8)) }); this.fresh(); break;
      }
      case "mupd": {
        const m = this.maps.get(d.id); if (!m) return; const o = d.o || {};
        if ("x" in o) m.x = Math.round(num(o.x, -LIM, LIM, m.x)); if ("y" in o) m.y = Math.round(num(o.y, -LIM, LIM, m.y)); if ("name" in o) m.name = str(o.name, 80); if ("fg" in o) m.fg = o.fg ? 1 : 0;
        this.saveMap(m); this.fresh(); break;
      }
      case "mdel": { const m = this.maps.get(d.id); if (m) { this.dropMap(m); this.fresh(); } break; }
    }
  }
  patch(t, o) {
    if ("x" in o) t.x = num(o.x, -LIM, LIM, 0); if ("y" in o) t.y = num(o.y, -LIM, LIM, 0);
    if ("s" in o) t.s = num(o.s, .5, 8, 1); t.s ||= 1;
    for (const k of ["name", "img", "col"]) if (k in o) t[k] = str(o[k], 80);
    for (const k of ["hp", "max", "ac"]) if (k in o) t[k] = Math.round(num(o[k], 0, 9999, 0));
    for (const k of ["hid", "nv"]) if (k in o) t[k] = o[k] ? 1 : 0;
  }
  drop(t) { this.toks.delete(t.id); this.sql.exec("DELETE FROM tokens WHERE id=?", t.id); this.each(a => this.sees(a, t) ? { t: "rm", id: t.id } : null); }
  dropMap(m) { this.maps.delete(m.id); this.sql.exec("DELETE FROM maps WHERE id=?", m.id); this.sql.exec("DELETE FROM tiles WHERE k>=? AND k<?", m.id + "/", m.id + "0"); }
  fogOp(d) {
    const m = this.maps.get(d.id); if (!m || !Array.isArray(d.r)) return; const v = d.v ? 1 : 0, r = [];
    for (const q of d.r.slice(0, 400)) {
      const x0 = Math.max(0, Math.floor(+q[0] || 0)), y0 = Math.max(0, Math.floor(+q[1] || 0)), x1 = Math.min(m.w, x0 + Math.floor(+q[2] || 0)), y1 = Math.min(m.h, y0 + Math.floor(+q[3] || 0));
      if (x1 <= x0 || y1 <= y0) continue; r.push([x0, y0, x1 - x0, y1 - y0]);
      for (let y = y0; y < y1; y++) for (let x = x0; x < x1; x++) { const i = y * m.w + x; if (v) m.fog[i >> 3] |= 1 << (i & 7); else m.fog[i >> 3] &= ~(1 << (i & 7)); }
    }
    this.saveMap(m);
    this.each(a => this.sceneOf(a) !== m.scene ? null : a.r === "dm" ? { t: "fog", id: m.id, v, r } : { t: "fog", id: m.id, v, r, toks: this.view(a) });
  }
  webSocketClose(ws) { this.who(ws); }
  webSocketError(ws) { this.who(ws); }
}
