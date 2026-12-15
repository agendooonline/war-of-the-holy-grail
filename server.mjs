// War of the Holy Grail - servidor de teste multiplayer (sem dependencias).
// Uso: node server.mjs [porta]   (padrao 8765, escuta na rede local)
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import os from 'node:os';
import { fileURLToPath } from 'node:url';

const ROOT = path.dirname(fileURLToPath(import.meta.url));
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.mjs': 'text/javascript; charset=utf-8', '.css': 'text/css', '.png': 'image/png', '.jpg': 'image/jpeg', '.webp': 'image/webp', '.md': 'text/plain; charset=utf-8' };
const clean = (v, max = 40) => String(v ?? '').replace(/[<>\u0000-\u001f]/g, '').trim().slice(0, max);
const num = (v, fallback = 0) => Number.isFinite(+v) ? +v : fallback;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const PET_KEYS = new Set(['forest_goblin','forest_wolf','forest_spider','desert_goblin','desert_cultist','desert_brute','swamp_cultist','swamp_spider','swamp_shaman','snow_wolf','snow_brute','snow_shaman','darkforest_cultist','darkforest_spider','darkforest_brute','bosslands_cultist','bosslands_brute','bosslands_shaman']);
const petState = msg => ({ petType: PET_KEYS.has(msg.petType) ? msg.petType : null, petX: num(msg.petX), petY: num(msg.petY), petFacing: num(msg.petFacing), petMoving: !!msg.petMoving, petAttacking: !!msg.petAttacking });

function encodeFrame(text) {
  const payload = Buffer.from(text);
  let header;
  if (payload.length < 126) { header = Buffer.from([0x81, payload.length]); }
  else if (payload.length < 65536) { header = Buffer.alloc(4); header[0] = 0x81; header[1] = 126; header.writeUInt16BE(payload.length, 2); }
  else { header = Buffer.alloc(10); header[0] = 0x81; header[1] = 127; header.writeBigUInt64BE(BigInt(payload.length), 2); }
  return Buffer.concat([header, payload]);
}
function encodeControl(opcode, payload = Buffer.alloc(0)) {
  return Buffer.concat([Buffer.from([0x80 | opcode, payload.length]), payload]);
}

const emptyProfile = () => ({ characters: [null, null, null], chest: null, market: null, guild: null, account: null, memorial: [] });
function sanitizeProfile(input) {
  if (!input || typeof input !== 'object' || Array.isArray(input)) return null;
  let profile;
  try { profile = JSON.parse(JSON.stringify(input)); } catch { return null; }
  if (JSON.stringify(profile).length > 2_000_000) return null;
  const chars = Array.isArray(profile.characters) ? profile.characters.slice(0, 3) : [];
  while (chars.length < 3) chars.push(null);
  return {
    characters: chars.map(c => (c && typeof c === 'object' && !Array.isArray(c)) ? c : null),
    chest: profile.chest && typeof profile.chest === 'object' ? profile.chest : null,
    market: profile.market && typeof profile.market === 'object' ? profile.market : null,
    guild: profile.guild && typeof profile.guild === 'object' ? profile.guild : null,
    account: profile.account && typeof profile.account === 'object' ? profile.account : null,
    memorial: Array.isArray(profile.memorial) ? profile.memorial.slice(-100) : [],
  };
}
function validateAccountInput(login, password) {
  const cleanLogin = String(login || '').trim();
  if (!/^[A-Za-z0-9_.-]{3,24}$/.test(cleanLogin)) return { ok: false, reason: 'Login precisa ter de 3 a 24 letras, números, ponto, hífen ou underline.' };
  if (String(password || '').length < 6) return { ok: false, reason: 'Senha precisa ter pelo menos 6 caracteres.' };
  return { ok: true, login: cleanLogin, key: cleanLogin.toLowerCase() };
}
function hashServerPassword(password, salt) {
  return crypto.scryptSync(String(password), salt, 64, { N: 16384, r: 8, p: 1 }).toString('hex');
}
function passwordMatches(password, account) {
  const expected = Buffer.from(account.hash, 'hex');
  const actual = Buffer.from(hashServerPassword(password, account.salt), 'hex');
  return expected.length === actual.length && crypto.timingSafeEqual(expected, actual);
}

export function createGameServer(options = {}) {
  const dataFile = options.dataFile || process.env.WOHG_DATA_FILE || path.join(ROOT, 'server-data.json');
  // Banco externo gratuito opcional (Upstash Redis REST). Sem segredo no código:
  // configure UPSTASH_REDIS_REST_URL e UPSTASH_REDIS_REST_TOKEN no host.
  // Sem essas variáveis, usa arquivo local, bom para teste em casa.
  const externalUrl = String(options.upstashUrl || process.env.UPSTASH_REDIS_REST_URL || process.env.KV_REST_API_URL || '').replace(/\/$/, '');
  const externalToken = options.upstashToken || process.env.UPSTASH_REDIS_REST_TOKEN || process.env.KV_REST_API_TOKEN || '';
  const fetchImpl = options.fetchImpl || globalThis.fetch;
  const storageMode = externalUrl && externalToken ? 'external' : 'local';
  const externalKey = encodeURIComponent(options.externalKey || process.env.WOHG_STORE_KEY || 'wohg:store:v1');
  let store = { version: 1, accounts: {} };
  let storageError = null;
  async function externalRequest(route, init = {}) {
    const res = await fetchImpl(externalUrl + route, {
      ...init,
      headers: { authorization: 'Bearer ' + externalToken, ...(init.headers || {}) },
      signal: typeof AbortSignal !== 'undefined' && AbortSignal.timeout ? AbortSignal.timeout(15000) : undefined,
    });
    if (!res.ok) throw new Error('banco externo respondeu ' + res.status);
    return res.json();
  }
  const ready = (async () => {
    try {
      if (storageMode === 'external') {
        const data = await externalRequest('/get/' + externalKey);
        if (data && data.result) {
          const raw = JSON.parse(data.result);
          if (raw && raw.accounts && typeof raw.accounts === 'object') store = { version: 1, accounts: raw.accounts };
        }
      } else {
        try {
          const raw = JSON.parse(fs.readFileSync(dataFile, 'utf8'));
          if (raw && raw.accounts && typeof raw.accounts === 'object') store = { version: 1, accounts: raw.accounts };
        } catch { /* primeira execução: arquivo ainda não existe */ }
      }
    } catch (err) {
      storageError = err;
      console.error('Falha ao carregar contas do banco externo:', err && err.message ? err.message : err);
    }
    return !storageError;
  })();
  let saveQueue = Promise.resolve();
  function saveStore() {
    const run = async () => {
      await ready;
      if (storageError) throw storageError;
      const text = JSON.stringify(store, null, 2);
      if (storageMode === 'external') {
        await externalRequest('/set/' + externalKey, { method: 'POST', headers: { 'content-type': 'text/plain' }, body: text });
      } else {
        fs.mkdirSync(path.dirname(dataFile), { recursive: true });
        const tmp = dataFile + '.tmp-' + process.pid;
        fs.writeFileSync(tmp, text);
        fs.renameSync(tmp, dataFile);
      }
    };
    saveQueue = saveQueue.then(run, run);
    return saveQueue;
  }
  const sessions = new Map(); // hash do token -> { accountKey, createdAt }
  const tokenHash = token => crypto.createHash('sha256').update(String(token || '')).digest('hex');
  function createSession(accountKey) {
    const token = crypto.randomBytes(32).toString('hex');
    sessions.set(tokenHash(token), { accountKey, createdAt: Date.now() });
    return token;
  }
  function accountFromToken(token) {
    const session = sessions.get(tokenHash(token));
    return session ? store.accounts[session.accountKey] || null : null;
  }
  function authPayload(account, token) {
    return { ok: true, token, user: { id: account.id, login: account.login }, profile: account.profile || emptyProfile(), revision: account.revision || 0 };
  }
  const clients = new Map(); // id -> client
  const parties = new Map(); // partyId -> {id, leaderId, members:Set}
  const invites = new Map(); // inviteId -> {id, fromId, toId, expiresAt}
  const monsters = new Map(); // netId -> {hp,maxHp,deadUntil,xp,level,boss,elite,x,y}
  let nextId = 1;

  const publicPlayer = c => c.player ? { id: c.id, ...c.player, partyId: c.partyId || null } : null;
  function send(c, msg) { if (!c.socket.destroyed) c.socket.write(encodeFrame(JSON.stringify(msg))); }
  function broadcast(msg, exceptId = null) { for (const c of clients.values()) if (c.id !== exceptId && c.player) send(c, msg); }
  function partyOf(c) { return c.partyId ? parties.get(c.partyId) : null; }
  function partyPayload(party) {
    if (!party) return null;
    return { id: party.id, leaderId: party.leaderId, target: party.target || null, members: [...party.members].map(id => publicPlayer(clients.get(id))).filter(Boolean) };
  }
  function sendParty(party) {
    const payload = partyPayload(party);
    if (!party) return;
    for (const id of party.members) { const c = clients.get(id); if (c) send(c, { type: 'party', party: payload }); }
  }
  function leaveParty(c, notify = true) {
    const party = partyOf(c); if (!party) return;
    party.members.delete(c.id); c.partyId = null;
    if (party.members.size === 0) { parties.delete(party.id); return; }
    if (party.leaderId === c.id) party.leaderId = [...party.members][0];
    if (party.members.size === 1) {
      const last = clients.get([...party.members][0]);
      if (last) { last.partyId = null; if (notify) send(last, { type: 'party', party: null }); }
      parties.delete(party.id); return;
    }
    if (notify) sendParty(party);
  }
  async function handle(c, msg) {
    await ready;
    if (!msg || typeof msg.type !== 'string') return;
    if (msg.type === 'join') {
      const account = storageError ? null : accountFromToken(msg.token);
      if (!account) {
        send(c, { type: 'authError', message: 'Conta não autenticada no servidor. Saia e entre de novo com login e senha.' });
        c.socket.end();
        return;
      }
      c.accountKey = account.login.toLowerCase();
      c.player = {
        account: account.login, name: clean(msg.name, 24) || 'Sem nome',
        classId: ['warrior', 'archer', 'mage', 'priest'].includes(msg.classId) ? msg.classId : 'warrior',
        level: clamp(Math.round(num(msg.level, 1)), 1, 50),
        x: num(msg.x), y: num(msg.y), hp: num(msg.hp, 1), maxHp: Math.max(1, num(msg.maxHp, 1)),
        facing: num(msg.facing), moveAngle: num(msg.moveAngle, num(msg.facing)), aimAngle: num(msg.aimAngle, num(msg.facing)), moving: false, dashing: false, attacking: false, ...petState(msg),
      };
      send(c, { type: 'welcome', id: c.id, players: [...clients.values()].map(publicPlayer).filter(Boolean),
        monsters: [...monsters.entries()].map(([netId, m]) => ({ netId, hp: m.hp, maxHp: m.maxHp, dead: Date.now() < m.deadUntil })) });
      broadcast({ type: 'playerJoined', player: publicPlayer(c) }, c.id);
      return;
    }
    if (!c.player) return;
    if (msg.type === 'state') {
      Object.assign(c.player, {
        x: num(msg.x, c.player.x), y: num(msg.y, c.player.y),
        hp: num(msg.hp, c.player.hp), maxHp: Math.max(1, num(msg.maxHp, c.player.maxHp)),
        level: clamp(Math.round(num(msg.level, c.player.level)), 1, 50),
        facing: num(msg.facing, c.player.facing), moveAngle: num(msg.moveAngle, c.player.moveAngle ?? c.player.facing), aimAngle: num(msg.aimAngle, c.player.aimAngle ?? c.player.facing), moving: !!msg.moving, dashing: !!msg.dashing, attacking: !!msg.attacking, ...petState(msg),
      });
      broadcast({ type: 'playerState', player: publicPlayer(c) }, c.id);
      const party = partyOf(c); if (party) sendParty(party);
    } else if (msg.type === 'chat') {
      const text = clean(msg.text, 160); if (!text) return;
      broadcast({ type: 'chat', fromId: c.id, name: c.player.name, text, at: Date.now() });
    } else if (msg.type === 'partyInvite') {
      let target = clients.get(String(msg.targetId || ''));
      if (!target && msg.targetName) target = [...clients.values()].find(o => o.player && o.player.name.toLowerCase() === clean(msg.targetName, 24).toLowerCase());
      if (!target || target.id === c.id || !target.player) return send(c, { type: 'error', message: 'Jogador não encontrado online.' });
      if (target.partyId) return send(c, { type: 'error', message: target.player.name + ' já está em uma party.' });
      const mine = partyOf(c);
      if (mine && mine.members.size >= 10) return send(c, { type: 'error', message: 'Party cheia (10).' });
      const invite = { id: 'inv' + (nextId++), fromId: c.id, toId: target.id, expiresAt: Date.now() + 30000 };
      invites.set(invite.id, invite);
      send(target, { type: 'partyInvite', inviteId: invite.id, fromId: c.id, fromName: c.player.name });
      send(c, { type: 'info', message: 'Convite de party enviado para ' + target.player.name + '.' });
    } else if (msg.type === 'partyRespond') {
      const invite = invites.get(String(msg.inviteId || ''));
      if (!invite || invite.toId !== c.id || invite.expiresAt < Date.now()) return send(c, { type: 'error', message: 'Convite expirado.' });
      invites.delete(invite.id);
      const from = clients.get(invite.fromId);
      if (!msg.accept) { if (from) send(from, { type: 'info', message: c.player.name + ' recusou o convite de party.' }); return; }
      if (!from || !from.player) return send(c, { type: 'error', message: 'Quem convidou saiu do jogo.' });
      leaveParty(c);
      let party = partyOf(from);
      if (!party) { party = { id: 'party' + (nextId++), leaderId: from.id, members: new Set([from.id]), target: null }; parties.set(party.id, party); from.partyId = party.id; }
      if (party.members.size >= 10) return send(c, { type: 'error', message: 'Party cheia (10).' });
      party.members.add(c.id); c.partyId = party.id;
      sendParty(party);
      broadcast({ type: 'playerState', player: publicPlayer(c) }, c.id);
      broadcast({ type: 'playerState', player: publicPlayer(from) }, from.id);
    } else if (msg.type === 'partyTarget') {
      const party = partyOf(c); if (!party) return send(c, { type: 'error', message: 'Entre em uma party para marcar alvo.' });
      const netId = clean(msg.netId, 32);
      party.target = netId ? { netId, name: clean(msg.name, 48), level: clamp(Math.round(num(msg.level, 1)), 1, 999), markedBy: c.player.name, at: Date.now() } : null;
      sendParty(party);
    } else if (msg.type === 'partyLeave') {
      leaveParty(c); send(c, { type: 'party', party: null });
      broadcast({ type: 'playerState', player: publicPlayer(c) }, c.id);
    } else if (msg.type === 'monsterHit') {
      const netId = clean(msg.netId, 32); if (!netId) return;
      let m = monsters.get(netId);
      const now = Date.now();
      if (!m || (m.deadUntil && now >= m.deadUntil)) {
        m = { hp: Math.max(1, num(msg.maxHp, 1)), maxHp: Math.max(1, num(msg.maxHp, 1)), deadUntil: 0,
          xp: Math.max(0, num(msg.xp)), level: clamp(Math.round(num(msg.level, 1)), 1, 50),
          boss: !!msg.boss, elite: !!msg.elite, x: num(msg.x), y: num(msg.y) };
        monsters.set(netId, m);
      }
      if (now < m.deadUntil) return send(c, { type: 'monsterDead', netId, killerId: m.killerId || null, alreadyDead: true, xp: m.xp, x: m.x, y: m.y });
      const damage = clamp(num(msg.damage), 0, m.maxHp);
      m.hp = Math.max(0, m.hp - damage); m.x = num(msg.x, m.x); m.y = num(msg.y, m.y);
      if (m.hp > 0) {
        broadcast({ type: 'monsterHp', netId, hp: m.hp, maxHp: m.maxHp, x: m.x, y: m.y, attackerId: c.id });
      } else {
        m.deadUntil = now + (m.boss ? 300000 : m.elite ? 120000 : 20000); m.killerId = c.id;
        const party = partyOf(c);
        const partyXp = party ? [...party.members].filter(id => {
          const o = clients.get(id); return o && o.player && Math.hypot(o.player.x - m.x, o.player.y - m.y) <= 1500;
        }) : [];
        for (const party of parties.values()) if (party.target?.netId === netId) { party.target = null; sendParty(party); }
        broadcast({ type: 'monsterDead', netId, killerId: c.id, xp: m.xp, x: m.x, y: m.y, partyXpIds: partyXp, boss: m.boss, elite: m.elite });
      }
    } else if (msg.type === 'monsterSync') {
      // Movimento aproximado: quem está lutando relata posição; servidor só repassa.
      broadcast({ type: 'monsterSync', netId: clean(msg.netId, 32), x: num(msg.x), y: num(msg.y), state: clean(msg.state, 16) }, c.id);
    } else if (msg.type === 'playerDead') {
      const account = c.accountKey ? store.accounts[c.accountKey] : null;
      if (account && account.profile && Array.isArray(account.profile.characters)) {
        const slot = Number.isInteger(msg.slotIndex) ? msg.slotIndex : -1;
        const deadName = clean(msg.name, 24) || c.player.name;
        let changed = false;
        account.profile.characters = account.profile.characters.map((ch, i) => {
          if (ch && ((i === slot && ch.name === deadName) || (slot < 0 && ch.name === deadName))) { changed = true; return null; }
          return ch;
        });
        if (changed) {
          account.revision = (account.revision || 0) + 1;
          account.updatedAt = Date.now();
          try { await saveStore(); } catch { send(c, { type: 'error', message: 'Falha ao gravar a morte no banco de contas.' }); }
          send(c, { type: 'profileSaved', revision: account.revision, reason: 'death' });
        }
      }
      broadcast({ type: 'chat', fromId: c.id, name: 'Sistema', text: c.player.name + ' morreu. Personagem apagado.', at: Date.now() }, c.id);
      leaveParty(c);
    }
  }

  const server = http.createServer(async (req, res) => {
    const url = new URL(req.url, 'http://localhost');
    const json = (status, payload) => { res.writeHead(status, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' }); res.end(JSON.stringify(payload)); };
    const readBody = () => new Promise((resolve, reject) => {
      const chunks = []; let size = 0;
      req.on('data', chunk => { size += chunk.length; if (size > 3_000_000) { reject(new Error('too-large')); req.destroy(); } else chunks.push(chunk); });
      req.on('end', () => { try { resolve(chunks.length ? JSON.parse(Buffer.concat(chunks).toString('utf8')) : {}); } catch { reject(new Error('bad-json')); } });
      req.on('error', reject);
    });
    const bearer = () => String(req.headers.authorization || '').replace(/^Bearer\s+/i, '');
    if (url.pathname === '/health') return json(200, { ok: true, players: [...clients.values()].filter(c => c.player).length, savedAccounts: Object.keys(store.accounts).length, storage: storageMode, persistent: storageMode === 'external', storageOk: !storageError });
    if (url.pathname.startsWith('/api/')) {
      try {
        await ready;
        if (req.method === 'GET' && url.pathname === '/api/auth/status') return json(storageError ? 503 : 200, { ok: !storageError, serverAccounts: true, storage: storageMode, persistent: storageMode === 'external', reason: storageError ? 'Banco de contas indisponível no momento.' : undefined });
        if (storageError) return json(503, { ok: false, reason: 'Banco de contas indisponível no momento. Tente de novo em instantes.' });
        if (req.method === 'POST' && (url.pathname === '/api/auth/register' || url.pathname === '/api/auth/login')) {
          const body = await readBody();
          const valid = validateAccountInput(body.login, body.password);
          if (!valid.ok) return json(400, { ok: false, reason: valid.reason });
          if (url.pathname.endsWith('/register')) {
            if (body.password !== body.confirmPassword) return json(400, { ok: false, reason: 'As senhas não conferem.' });
            if (store.accounts[valid.key]) return json(409, { ok: false, reason: 'Esse login já existe. Entre com sua senha ou escolha outro login.' });
            const salt = crypto.randomBytes(16).toString('hex');
            const account = {
              id: 'srv-' + crypto.randomBytes(8).toString('hex'), login: valid.login, salt,
              hash: hashServerPassword(body.password, salt), algo: 'scrypt', createdAt: Date.now(),
              profile: emptyProfile(), revision: 0, updatedAt: Date.now(),
            };
            store.accounts[valid.key] = account;
            try { await saveStore(); } catch { delete store.accounts[valid.key]; return json(503, { ok: false, reason: 'Não consegui salvar a conta no banco. Tente de novo.' }); }
            return json(201, authPayload(account, createSession(valid.key)));
          }
          const account = store.accounts[valid.key];
          if (!account || !passwordMatches(body.password, account)) return json(401, { ok: false, reason: 'Login ou senha incorretos.' });
          return json(200, authPayload(account, createSession(valid.key)));
        }
        const account = accountFromToken(bearer());
        if (!account) return json(401, { ok: false, reason: 'Sessão expirada. Entre de novo com login e senha.' });
        if (req.method === 'GET' && url.pathname === '/api/auth/me') return json(200, { ok: true, user: { id: account.id, login: account.login }, profile: account.profile || emptyProfile(), revision: account.revision || 0 });
        if (req.method === 'POST' && url.pathname === '/api/auth/logout') { sessions.delete(tokenHash(bearer())); return json(200, { ok: true }); }
        if (req.method === 'GET' && url.pathname === '/api/profile') return json(200, { ok: true, profile: account.profile || emptyProfile(), revision: account.revision || 0 });
        if (req.method === 'PUT' && url.pathname === '/api/profile') {
          const body = await readBody();
          const profile = sanitizeProfile(body.profile);
          if (!profile) return json(400, { ok: false, reason: 'Perfil inválido ou grande demais.' });
          if (body.baseRevision !== undefined && body.baseRevision !== (account.revision || 0)) {
            return json(409, { ok: false, reason: 'Perfil mudou no servidor. Recarregando a versão salva.', profile: account.profile || emptyProfile(), revision: account.revision || 0 });
          }
          const previous = { profile: account.profile, revision: account.revision || 0, updatedAt: account.updatedAt };
          account.profile = profile;
          account.revision = (account.revision || 0) + 1;
          account.updatedAt = Date.now();
          try { await saveStore(); } catch {
            account.profile = previous.profile; account.revision = previous.revision; account.updatedAt = previous.updatedAt;
            return json(503, { ok: false, reason: 'Não consegui salvar no banco de contas. Tente de novo.' });
          }
          return json(200, { ok: true, revision: account.revision, savedAt: account.updatedAt });
        }
        return json(404, { ok: false, reason: 'Rota não encontrada.' });
      } catch (err) {
        return json(err && err.message === 'too-large' ? 413 : 400, { ok: false, reason: 'Pedido inválido.' });
      }
    }
    let file = url.pathname === '/' ? 'index.html' : decodeURIComponent(url.pathname.slice(1));
    const full = path.normalize(path.join(ROOT, file));
    if (!full.startsWith(ROOT) || full === path.resolve(dataFile) || path.basename(full).startsWith('server-data.json') || !fs.existsSync(full) || fs.statSync(full).isDirectory()) { res.writeHead(404); return res.end('Não encontrado'); }
    res.writeHead(200, { 'content-type': MIME[path.extname(full)] || 'application/octet-stream', 'cache-control': 'no-cache' });
    fs.createReadStream(full).pipe(res);
  });

  server.on('upgrade', (req, socket) => {
    const key = req.headers['sec-websocket-key'];
    if (!key) return socket.destroy();
    const accept = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
    socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
    const client = { id: 'p' + (nextId++), socket, player: null, partyId: null, buffer: Buffer.alloc(0), fragments: [] };
    clients.set(client.id, client);
    socket.on('data', chunk => {
      client.buffer = Buffer.concat([client.buffer, chunk]);
      for (;;) {
        const buf = client.buffer; if (buf.length < 2) break;
        const fin = !!(buf[0] & 0x80), opcode = buf[0] & 0x0f, masked = !!(buf[1] & 0x80);
        let len = buf[1] & 0x7f, offset = 2;
        if (len === 126) { if (buf.length < 4) break; len = buf.readUInt16BE(2); offset = 4; }
        else if (len === 127) { if (buf.length < 10) break; len = Number(buf.readBigUInt64BE(2)); offset = 10; }
        const maskLen = masked ? 4 : 0;
        if (buf.length < offset + maskLen + len) break;
        let payload = buf.subarray(offset + maskLen, offset + maskLen + len);
        if (masked) { const mask = buf.subarray(offset, offset + 4); payload = Buffer.from(payload.map((b, i) => b ^ mask[i % 4])); }
        client.buffer = buf.subarray(offset + maskLen + len);
        if (opcode === 8) { socket.end(encodeControl(8)); return; }
        if (opcode === 9) { socket.write(encodeControl(10, payload)); continue; }
        if (opcode === 10) continue;
        client.fragments.push(payload);
        if (!fin) continue;
        const text = Buffer.concat(client.fragments).toString('utf8'); client.fragments = [];
        try { handle(client, JSON.parse(text)).catch(() => {}); } catch { /* mensagem invalida ignorada */ }
      }
    });
    const cleanup = () => {
      if (!clients.has(client.id)) return;
      leaveParty(client); clients.delete(client.id);
      broadcast({ type: 'playerLeft', id: client.id });
    };
    socket.on('close', cleanup); socket.on('error', cleanup);
  });
  return { server, clients, parties, monsters, dataFile, ready, storageMode };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const port = Number(process.argv[2] || process.env.PORT || 8765);
  const { server, dataFile, storageMode } = createGameServer();
  server.listen(port, '0.0.0.0', () => {
    console.log('War of the Holy Grail - servidor de teste multiplayer');
    console.log(storageMode === 'external' ? 'Contas e personagens salvos no banco externo configurado por variável de ambiente.' : 'Contas e personagens salvos em: ' + dataFile);
    console.log('Neste computador: http://localhost:' + port);
    for (const list of Object.values(os.networkInterfaces())) for (const net of list || []) {
      if (net.family === 'IPv4' && !net.internal) console.log('Na mesma rede Wi-Fi/cabo, amigos abrem: http://' + net.address + ':' + port);
    }
    console.log('Deixe esta janela aberta enquanto jogam. Ctrl+C encerra.');
  });
}
