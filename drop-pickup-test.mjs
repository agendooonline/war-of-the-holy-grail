// Drop/pickup autoritativo: potion HP/mana, equipamento, gema, materiais e
// especiais; E/clique no cliente, stack, slot cheio, dono/party, sync com
// snapshot velho, uso, relog, troca de personagem e restart do servidor.
import { createGameServer } from './server.mjs';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import crypto from 'node:crypto';

let checks = 0;
const assert = (cond, msg) => { if (!cond) throw new Error('FALHOU: ' + msg); checks++; console.log('OK:', msg); };
const wait = ms => new Promise(r => setTimeout(r, ms));
const clone = v => JSON.parse(JSON.stringify(v));
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'wohg-drop-'));
const dataFile = path.join(dir, 'server-data.json');
const attrs = { forca: 5, destreza: 5, inteligencia: 5, fe: 5, devocao: 5, defesa: 5, vitalidade: 5 };
let uid = 0;
const equip = (name = 'Elmo do Drop') => ({ id: 'drop-equip-' + (++uid), kind: 'equipment', slot: 'helmet', classReq: null, rarity: 'rare', perfect: false, level: 5, fortify: 0, locked: false, sockets: [null], name, damage: 0, defense: 8, hp: 20, mana: 0, main: 1, crit: 0, count: 1, stackable: false });
const stack = (kind, name, count, over = {}) => ({ id: 'drop-stack-' + (++uid), kind, name, rarity: 'epic', level: 5, count, stackable: true, locked: false, ...over });
function char(name, slotIndex, over = {}) {
  return { name, classId: 'warrior', level: 1, xp: 0, points: 5, attrs: { ...attrs }, x: 7500, y: 7680, hp: 200, mana: 100, potHp: 0, potMp: 0, inventory: [], equipment: {}, kills: 0, playSeconds: 0, createdAt: 1700000000000 + slotIndex, slotIndex, stats: { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 }, bestiary: {}, ...over };
}
function account(login, characters, chest = { capacity: 20, items: [] }) {
  const salt = crypto.randomBytes(16).toString('hex');
  return { id: 'srv-' + login.toLowerCase(), login, salt, hash: crypto.scryptSync('senha123', salt, 64, { N: 16384, r: 8, p: 1 }).toString('hex'), algo: 'scrypt', createdAt: 1700000000000, revision: 0, updatedAt: Date.now(), server: { deaths: 0, pets: { kills: {}, unlocked: {}, active: null }, bossVisualGranted: false }, profile: { characters, chest, market: { seeded: true, listings: [] }, guild: null, account: { achievements: {}, deaths: 0, pets: { kills: {}, unlocked: {}, active: null } }, memorial: [] } };
}
const now = Date.now();
const drops = {};
function seedDrop(id, type, item, reservedFor, reservedUntil = now - 1000) {
  drops[id] = { id, type, item, label: item?.name || (type === 'potHp' ? 'Poção de HP' : 'Poção de Mana'), x: 7500, y: 7680, ownerAccountKey: reservedFor, reservedFor, reservedUntil, expiresAt: now + 10 * 60 * 1000, bossChest: false };
}
seedDrop('drop-reservado', 'potHp', null, 'loota', now + 60000);
seedDrop('drop-pot-hp', 'potHp', null, 'loota');
seedDrop('drop-pot-mp', 'potMp', null, 'loota');
const dropEquip = equip(); seedDrop('drop-equipamento', 'item', dropEquip, 'loota');
seedDrop('drop-gema', 'item', stack('gem', '💎 Gema de Rubi Nv 1', 5, { gem: 'Rubi', gemLevel: 1, rarity: 'rare' }), 'loota');
seedDrop('drop-lagrima', 'item', stack('material_tear', '💧 Lágrima da Deusa', 5), 'loota');
seedDrop('drop-sol', 'item', stack('material_sun', '☀️ Sol Divino', 2, { rarity: 'legendary' }), 'loota');
seedDrop('drop-reset', 'item', stack('reset', '🔄 Pergaminho de Reset', 1), 'loota');
seedDrop('drop-expansao', 'item', stack('chest_expansion', '📦 Expansão de Baú', 1, { rarity: 'legendary' }), 'loota');
seedDrop('drop-elixir', 'item', stack('elixir_damage', '⚗️ Elixir de Dano', 1, { rarity: 'uncommon' }), 'loota');
seedDrop('drop-comida', 'item', stack('food', '🍖 Banquete de Caçador', 1, { rarity: 'uncommon' }), 'loota');
seedDrop('drop-alicate', 'item', stack('pliers', '🗜️ Alicate Imperfeito', 1, { rarity: 'rare' }), 'loota');
seedDrop('drop-visual', 'item', { id: 'drop-visual-item', kind: 'visual_boss', name: '👑 Coroa Carmesim do Primeiro Abate', rarity: 'mythic', level: 50, count: 1, stackable: false, locked: true }, 'loota');
seedDrop('drop-party', 'potMp', null, 'loota');
seedDrop('drop-full-equip', 'item', equip('Elmo Sem Espaço'), 'fullc');
seedDrop('drop-full-pot', 'potHp', null, 'fullc');
for (let i = 0; i < 60; i++) seedDrop('drop-loop-pot-' + i, i % 2 ? 'potMp' : 'potHp', null, 'loota');
for (let i = 0; i < 30; i++) seedDrop('drop-loop-gem-' + i, 'item', stack('gem', '💎 Gema de Safira Nv 1', 3, { gem: 'Safira', gemLevel: 1, rarity: 'rare' }), 'loota');

const a0 = char('LootA', 0, { inventory: [
  stack('gem', '💎 Gema de Rubi Nv 1', 98, { id: 'stack-rubi-base', gem: 'Rubi', gemLevel: 1, rarity: 'rare' }),
  stack('material_tear', '💧 Lágrima da Deusa', 99, { id: 'stack-lagrima-base' }),
] });
const fullInventory = Array.from({ length: 40 }, (_, i) => equip('Elmo Cheio ' + i));
const fullChest = Array.from({ length: 20 }, (_, i) => equip('Baú Cheio ' + i));
fs.writeFileSync(dataFile, JSON.stringify({ version: 2,
  accounts: {
    loota: account('LootA', [a0, char('LootA2', 1, { potHp: 7, potMp: 8 }), null]),
    lootb: account('LootB', [char('LootB', 0), null, null]),
    fullc: account('FullC', [char('FullC', 0, { inventory: fullInventory }), null, null], { capacity: 20, items: fullChest }),
  },
  guilds: {}, market: { listings: {} }, memorial: [], tombstones: [], items: {}, stackTotals: {}, pendingDrops: drops, boss: { firstKillAt: null, tribute: [] }, world: { unlockedMap: 1 },
}));

let game = null, base = '';
const sockets = new Set();
async function start() {
  game = createGameServer({ dataFile, backupIntervalMs: 0 });
  await new Promise(r => game.server.listen(0, '127.0.0.1', r));
  base = 'http://127.0.0.1:' + game.server.address().port;
}
async function stop() {
  for (const ws of [...sockets]) { try { ws.close(); } catch {} }
  sockets.clear(); await wait(80);
  if (game?.server?.listening) await new Promise(r => game.server.close(r));
  game = null;
}
async function api(route, { method = 'GET', token, body } = {}) {
  const res = await fetch(base + route, { method, headers: { 'content-type': 'application/json', ...(token ? { authorization: 'Bearer ' + token } : {}) }, body: body === undefined ? undefined : JSON.stringify(body) });
  return { status: res.status, data: await res.json().catch(() => ({})) };
}
async function login(name) {
  const r = await api('/api/auth/login', { method: 'POST', body: { login: name, password: 'senha123' } });
  assert(r.status === 200 && r.data.token, 'login ' + name);
  return r.data;
}
function connect(token, slotIndex = 0) {
  return new Promise((resolve, reject) => {
    const ws = new WebSocket(base.replace('http:', 'ws:') + '/ws'); sockets.add(ws);
    const c = { ws, messages: [], waiters: [] };
    ws.onmessage = e => { const m = JSON.parse(e.data); c.messages.push(m); c.waiters = c.waiters.filter(w => !w(m)); };
    ws.onerror = reject;
    ws.onopen = () => { ws.send(JSON.stringify({ type: 'join', token, slotIndex })); resolve(c); };
    ws.onclose = () => sockets.delete(ws);
  });
}
function waitFor(c, pred, label, timeout = 4000) {
  const found = c.messages.find(pred); if (found) return Promise.resolve(found);
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => reject(new Error('timeout ' + label)), timeout);
    c.waiters.push(m => { if (pred(m)) { clearTimeout(timer); resolve(m); return true; } return false; });
  });
}
const send = (c, msg) => c.ws.send(JSON.stringify(msg));
let reqSeq = 0;
async function pickup(c, dropId) {
  const requestId = 'pickup-' + (++reqSeq);
  send(c, { type: 'pickupDrop', requestId, dropId });
  return waitFor(c, m => m.requestId === requestId && (m.type === 'dropClaimed' || m.type === 'dropRejected'), 'pickup ' + dropId);
}
const profileOf = async token => (await api('/api/profile', { token })).data;
const allItems = p => [...(p.characters || []).flatMap(c => c ? [...(c.inventory || []), ...Object.values(c.equipment || {})] : []), ...(p.chest?.items || [])];
const stackTotal = (p, pred) => allItems(p).filter(pred).reduce((n, i) => n + (i.count || 1), 0);

try {
  await start();
  const authA = await login('LootA'), authB = await login('LootB'), authC = await login('FullC');
  const stale = clone(authA.profile);
  const a = await connect(authA.token, 0); const welcomeA = await waitFor(a, m => m.type === 'welcome', 'welcome A');
  const b = await connect(authB.token, 0); await waitFor(b, m => m.type === 'welcome', 'welcome B');
  const cFull = await connect(authC.token, 0); await waitFor(cFull, m => m.type === 'welcome', 'welcome FullC');
  assert(welcomeA.drops?.some(d => d.dropId === 'drop-pot-hp' && d.type === 'potHp'), 'welcome entrega potion pendente ao relogar');

  const reservedTry = await pickup(b, 'drop-reservado');
  assert(reservedTry.type === 'dropRejected', 'outro jogador nao pega drop ainda reservado ao dono');
  const reservedOk = await pickup(a, 'drop-reservado');
  assert(reservedOk.type === 'dropClaimed' && reservedOk.profile?.characters?.[0]?.potHp === 1 && reservedOk.potHp === 1, 'dono pega potion reservada e recebe contador/perfil autoritativo');

  for (const id of ['drop-pot-hp', 'drop-pot-mp', 'drop-equipamento', 'drop-gema', 'drop-lagrima', 'drop-sol', 'drop-reset', 'drop-expansao', 'drop-elixir', 'drop-comida', 'drop-alicate', 'drop-visual']) {
    const got = await pickup(a, id);
    assert(got.type === 'dropClaimed' && got.profile && Number.isInteger(got.revision), 'pickup confirmado com perfil autoritativo: ' + id);
  }
  let prof = await profileOf(authA.token);
  let ch = prof.profile.characters[0];
  assert(ch.potHp === 2 && ch.potMp === 1, 'potion HP e mana entram no contador do inventario/HUD');
  assert(allItems(prof.profile).some(i => i.id === dropEquip.id), 'equipamento entra no inventario');
  assert(stackTotal(prof.profile, i => i.kind === 'gem' && i.gem === 'Rubi') === 103, 'gema stack 98 + 5 = 103 sem sumir nem duplicar');
  assert(stackTotal(prof.profile, i => i.kind === 'material_tear') === 104, 'material stack 99 + 5 = 104 sem sumir nem duplicar');
  for (const kind of ['material_sun', 'reset', 'chest_expansion', 'elixir_damage', 'food', 'pliers', 'visual_boss'])
    assert(allItems(prof.profile).some(i => i.kind === kind), 'especial entra no inventario: ' + kind);

  // Snapshot velho com a revisao nova nao pode apagar pickup ja confirmado.
  const stalePut = await api('/api/profile', { method: 'PUT', token: authA.token, body: { profile: stale, baseRevision: prof.revision } });
  assert(stalePut.status === 200, 'PUT velho responde sem travar a conta');
  prof = await profileOf(authA.token); ch = prof.profile.characters[0];
  assert(ch.potHp === 2 && ch.potMp === 1, 'snapshot velho nao apaga potion coletada');
  assert(stackTotal(prof.profile, i => i.kind === 'gem' && i.gem === 'Rubi') === 103, 'snapshot velho nao reduz stack de gema coletada');
  assert(stackTotal(prof.profile, i => i.kind === 'material_tear') === 104, 'snapshot velho nao reduz stack de material coletado');
  assert(allItems(prof.profile).some(i => i.id === dropEquip.id), 'snapshot velho nao apaga equipamento coletado');

  // Party: convite/aceite reais; reserva vencida permite membro pegar e so ele ganha.
  send(a, { type: 'partyInvite', targetName: 'LootB' });
  const invite = await waitFor(b, m => m.type === 'partyInvite', 'convite party');
  send(b, { type: 'partyRespond', inviteId: invite.inviteId, accept: true });
  await waitFor(a, m => m.type === 'party' && m.party?.members?.length === 2, 'party formada');
  const partyGot = await pickup(b, 'drop-party');
  assert(partyGot.type === 'dropClaimed' && partyGot.potMp === 1, 'membro da party pega apos reserva e recebe a potion');
  prof = await profileOf(authA.token);
  assert(prof.profile.characters[0].potMp === 1, 'potion da party nao duplica para o dono original');

  // Mochila e bau cheios: equipamento continua no chao; potion contador entra.
  const fullTry = await pickup(cFull, 'drop-full-equip');
  assert(fullTry.type === 'dropRejected' && /cheios/i.test(fullTry.message || ''), 'equipamento com mochila e bau cheios e recusado sem sumir');
  const fullTry2 = await pickup(cFull, 'drop-full-equip');
  assert(fullTry2.type === 'dropRejected', 'equipamento recusado continua no chao para tentar de novo');
  const fullPot = await pickup(cFull, 'drop-full-pot');
  assert(fullPot.type === 'dropClaimed' && fullPot.potHp === 1, 'potion entra mesmo com mochila e bau cheios');

  // Loop longo com sync velho intercalado: 60 potions + 30 stacks de gema.
  for (let i = 0; i < 60; i++) {
    const got = await pickup(a, 'drop-loop-pot-' + i);
    assert(got.type === 'dropClaimed', 'loop potion ' + i);
    if (i % 10 === 9) {
      const cur = await profileOf(authA.token);
      await api('/api/profile', { method: 'PUT', token: authA.token, body: { profile: stale, baseRevision: cur.revision } });
    }
  }
  for (let i = 0; i < 30; i++) {
    const got = await pickup(a, 'drop-loop-gem-' + i);
    assert(got.type === 'dropClaimed', 'loop gema ' + i);
  }
  prof = await profileOf(authA.token); ch = prof.profile.characters[0];
  assert(ch.potHp === 32 && ch.potMp === 31, 'loop longo potion HP/mana exato apos sync velho intercalado');
  assert(stackTotal(prof.profile, i => i.kind === 'gem' && i.gem === 'Safira') === 90, 'loop longo stack de gema exato');

  // Uso online decrementa no servidor e devolve contadores autoritativos.
  a.messages.length = 0; send(a, { type: 'usePotion', kind: 'hp' });
  const vitalsHp = await waitFor(a, m => m.type === 'vitals' && m.potHp === 31, 'uso potion HP');
  assert(vitalsHp.potMp === 31, 'uso HP devolve contadores HP/mana');
  a.messages.length = 0; send(a, { type: 'usePotion', kind: 'mp' });
  const vitalsMp = await waitFor(a, m => m.type === 'vitals' && m.potMp === 30, 'uso potion mana');
  assert(vitalsMp.potHp === 31, 'uso mana devolve contadores HP/mana');

  // Troca de personagem e relog mantem cada contador no slot certo.
  const a2 = await connect(authA.token, 1); const welcomeA2 = await waitFor(a2, m => m.type === 'welcome', 'welcome slot 1');
  assert(welcomeA2.profile.characters[1].potHp === 7 && welcomeA2.profile.characters[1].potMp === 8, 'troca de personagem mantem potion do outro slot');
  assert(welcomeA2.profile.characters[0].potHp === 31 && welcomeA2.profile.characters[0].potMp === 30, 'troca de personagem nao mistura potion entre slots');

  // Restart/deploy: tudo persiste e drop recusado continua pendente.
  await game.flushStore(); await stop(); await start();
  const relogA = await login('LootA');
  assert(relogA.profile.characters[0].potHp === 31 && relogA.profile.characters[0].potMp === 30, 'relog apos restart mantem potion coletada e usada');
  assert(stackTotal(relogA.profile, i => i.kind === 'gem' && i.gem === 'Safira') === 90, 'relog apos restart mantem stacks coletados');
  const relogC = await login('FullC');
  const c2 = await connect(relogC.token, 0); const welcomeC2 = await waitFor(c2, m => m.type === 'welcome', 'welcome FullC restart');
  assert(welcomeC2.drops?.some(d => d.dropId === 'drop-full-equip'), 'drop nao coletado por lotacao continua no chao apos restart');

  // Cliente real: clique no drop coleta, vitals aplica contador, inventario
  // aberto atualiza e reward nao depende de save throttled.
  const index = fs.readFileSync(new URL('./index.html', import.meta.url), 'utf8');
  const client = fs.readFileSync(new URL('./multiplayer-client.js', import.meta.url), 'utf8');
  assert(/pickupDrop\(drop\)|pickupDrop\(best\)|pickupDrop\(clickedDrop\)/.test(index), 'clique no drop chama pickup no cliente');
  assert(/msg\.potHp/.test(client) && /msg\.potMp/.test(client), 'cliente aplica contadores autoritativos de potion dos vitals');
  assert(/dropClaimed[\s\S]{0,900}applyAuthoritativeProfile\(msg\.profile\)/.test(client), 'cliente aplica perfil autoritativo do dropClaimed sem duplicar reward');
  assert(/refreshInventoryPanels\(\)/.test(client.slice(client.indexOf('function applyReward'), client.indexOf('function applyReward') + 2200)), 'reward atualiza inventario aberto');
  assert(/saveGame\(true\)/.test(client.slice(client.indexOf('function applyReward'), client.indexOf('function applyReward') + 2200)), 'reward forca save local imediato');

  console.log('\nDROP PICKUP OK', checks, 'checks');
} finally {
  await stop();
  fs.rmSync(dir, { recursive: true, force: true });
}
