// War of the Holy Grail - servidor autoritativo (sem dependencias).
// Uso: node server.mjs [porta]   (padrao 8765, escuta na rede local)
//
// Protocolo v2 (resumo; relatorio completo da frente de sistemas):
// - HTTP: /health, /api/auth/*, /api/profile (compat v1), /api/world/monsters,
//   /api/memorial, /api/guilds, /api/guild/*, /api/market/*.
// - WS cliente->servidor: join{token,slotIndex|name}, move{seq,dx,dy,aimAngle,dash},
//   state (legado, posicao desejada com teto de velocidade), dash, attack, skill,
//   monsterHit (legado, dano ignorado), usePotion, pickupDrop/bossChestClaim, chat,
//   party*, guild* (incl. guildPromote/Demote/Sync), market*/trade* (proposta ->
//   aceite do vendedor -> confirmacao dos dois lados -> transferencia atomica),
//   duel* (incl. duelCancel/duelAttack), syncRequest, playerDamageIntent (amount
//   ignorado), playerDead (legado, so confirma morte do servidor).
// - WS servidor->cliente: welcome{capabilities,accountId}, playerJoined/State/Left,
//   correction, vitals/playerHp, monsterHp/Dead/Sync/Respawn, dropSpawned/Removed/
//   Claimed, xpGain, bossChest/bossChestClaimed, death, party*, guildState/Invite/
//   Error, marketState/Created/Cancelled, tradeProposal/Proposed/Accepted/
//   ConfirmState/Completed/Rejected/Cancelled/Expired, duelInvite/State/Hp/Ended,
//   profileSaved, chat, info, error, authError.
// Regras duras: sem moeda; monstro so da XP/drop raro; permadeath apaga so o
// personagem; bau/anuncios/guild/pets/memorial ficam na conta; 6 biomas (sexto
// e o do Boss); velocidade 340; dash cd 15s; parede de nivel; pets so de mob
// comum (50.000 abates, +1% XP cada); 12 sockets; mochila 40; bau 20+.
//
// Banco (mescla sistemas + banco, envelope unico v2 na mesma chave externa):
// {version:2, schemaVersion:2, storeRevision, updatedAt, lastBackupAt,
//  checksum SHA-256, accounts, guilds, market, memorial, tombstones, items,
//  stackTotals, pendingDrops, boss}. Le e migra sem apagar conta/personagem/
//  bau/trocas/guild/pets/memorial/conquistas: v1 {version:1,accounts}, v2 de
//  sistemas {version:2,accounts,guilds,...} sem checksum e v2 de banco
//  {schemaVersion:2,checksum so de accounts,accounts}. Escrita compare-and-set
//  atomica (Lua no Upstash; leitura+rename atomico+fsync no local), fila de
//  mutacao, retry em rede/429/5xx, backup rotativo 7 slots, restaura backup
//  valido se o principal corromper/sumir e bloqueia 503 sem backup valido.
//  Admin opcional WOHG_ADMIN_TOKEN (sem ele, /api/admin/* responde 403).
//  Detalhes e limites honestos em DATABASE.md.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import os from 'node:os';
import { fileURLToPath } from 'node:url';

const ROOT = path.dirname(fileURLToPath(import.meta.url));
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.mjs': 'text/javascript; charset=utf-8', '.css': 'text/css', '.png': 'image/png', '.jpg': 'image/jpeg', '.webp': 'image/webp', '.md': 'text/plain; charset=utf-8' };
const clone = v => v === undefined ? undefined : JSON.parse(JSON.stringify(v));
const clean = (v, max = 40) => String(v ?? '').replace(/[<>\u0000-\u001f]/g, '').trim().slice(0, max);
const num = (v, fallback = 0) => Number.isFinite(+v) ? +v : fallback;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const int = (v, a, b, fb = a) => clamp(Math.round(num(v, fb)), a, b);
const isObj = v => !!v && typeof v === 'object' && !Array.isArray(v);
const newId = prefix => prefix + '-' + crypto.randomBytes(9).toString('hex');
const angleDiff = (a, b) => Math.abs(((a - b + Math.PI * 3) % (Math.PI * 2)) - Math.PI);

// ---------- Mundo / catalogos (espelho deterministico do cliente) ----------
const WORLD = { w: 15000, h: 15000, city: { x: 6900, y: 6900, w: 1200, h: 1200 } };
const CITY_CENTER = { x: 7500, y: 7500 };
const CENTRAL_ISLAND = { x: 7500, y: 7500, r: 1550 };
const BIOME_ISLAND_RADIUS = 2150, BIOME_CENTER_DISTANCE = 4700;
const PLAYER_SPEED = 340, DASH_SPEED = 980, DASH_MS = 240, DASH_CD_MS = 15000;
const MAX_LEVEL = 50, INVENTORY_CAP = 40, CHEST_BASE_CAP = 20, PARTY_CAP = 10, DOME_CAP = 150;
const PET_KILL_GOAL = 50000, PET_XP_PER = 0.01;
const BIOMES = [
  { id: 'forest', name: 'Floresta Verde', minLevel: 1, maxLevel: 10, angle: -Math.PI / 2, types: ['goblin', 'wolf', 'spider'], names: { goblin: 'Goblin da Floresta', wolf: 'Lobo da Floresta', spider: 'Aranha da Floresta', cultist: 'Cultista da Floresta', brute: 'Brutamontes da Floresta', shaman: 'Xamã da Floresta' } },
  { id: 'desert', name: 'Deserto do Leste', minLevel: 11, maxLevel: 20, angle: -Math.PI / 6, types: ['goblin', 'cultist', 'brute'], names: { goblin: 'Saqueador do Deserto', wolf: 'Lobo do Deserto', spider: 'Escorpião do Deserto', cultist: 'Cultista do Deserto', brute: 'Brutamontes do Deserto', shaman: 'Xamã do Deserto' } },
  { id: 'swamp', name: 'Pântano do Sul', minLevel: 21, maxLevel: 30, angle: Math.PI / 6, types: ['cultist', 'spider', 'shaman'], names: { goblin: 'Goblin do Pântano', wolf: 'Lobo do Pântano', spider: 'Aranha do Pântano', cultist: 'Cultista do Pântano', brute: 'Brutamontes do Pântano', shaman: 'Xamã do Pântano' } },
  { id: 'snow', name: 'Neve e Montanha', minLevel: 31, maxLevel: 40, angle: Math.PI / 2, types: ['wolf', 'brute', 'shaman'], names: { goblin: 'Goblin da Neve', wolf: 'Lobo da Neve', spider: 'Aranha da Neve', cultist: 'Cultista da Neve', brute: 'Ogroides da Montanha', shaman: 'Xamã da Neve' } },
  { id: 'darkforest', name: 'Floresta Sombria', minLevel: 41, maxLevel: 50, angle: Math.PI * 5 / 6, types: ['cultist', 'spider', 'brute'], names: { goblin: 'Goblin Sombrio', wolf: 'Lobo Sombrio', spider: 'Aranha Sombria', cultist: 'Cultista Sombrio', brute: 'Brutamontes Sombrio', shaman: 'Xamã Sombrio' } },
  { id: 'bosslands', name: 'Terras do Cálice Partido', minLevel: 50, maxLevel: 50, angle: Math.PI * 7 / 6, types: ['cultist', 'brute', 'shaman'], names: { goblin: 'Saqueador do Cálice', wolf: 'Lobo do Cálice', spider: 'Aranha Guardiã', cultist: 'Cultista do Cálice', brute: 'Brutamontes Guardião', shaman: 'Xamã do Cálice' }, bossBiome: true, r: 1500 },
];
for (const b of BIOMES) {
  b.x = CITY_CENTER.x + Math.cos(b.angle) * BIOME_CENTER_DISTANCE;
  b.y = CITY_CENTER.y + Math.sin(b.angle) * BIOME_CENTER_DISTANCE;
  b.r = b.r || BIOME_ISLAND_RADIUS; b.ux = Math.cos(b.angle); b.uy = Math.sin(b.angle); b.vx = -b.uy; b.vy = b.ux;
  b.landing = { x: CITY_CENTER.x + b.ux * (BIOME_CENTER_DISTANCE - b.r + 180), y: CITY_CENTER.y + b.uy * (BIOME_CENTER_DISTANCE - b.r + 180) };
}
const BRIDGES = BIOMES.map(b => ({ biomeId: b.id, ux: b.ux, uy: b.uy, vx: b.vx, vy: b.vy, from: 1250, to: BIOME_CENTER_DISTANCE - b.r + 320, halfWidth: 100 }));
const BOSS_BIOME = BIOMES.find(b => b.bossBiome);
const BOSS_HOME = { x: BOSS_BIOME.x + BOSS_BIOME.ux * 620, y: BOSS_BIOME.y + BOSS_BIOME.uy * 620 };
const BOSS_DOME = { x: BOSS_HOME.x, y: BOSS_HOME.y, r: 620, countdownMs: 10000 };
const islandAt = (x, y) => BIOMES.find(b => Math.hypot(x - b.x, y - b.y) <= b.r) || null;
function bridgeAt(x, y) {
  const dx = x - CITY_CENTER.x, dy = y - CITY_CENTER.y;
  for (const br of BRIDGES) { const proj = dx * br.ux + dy * br.uy, perp = dx * br.vx + dy * br.vy; if (proj >= br.from && proj <= br.to && Math.abs(perp) <= br.halfWidth) return br; }
  return null;
}
function isWalkable(x, y, margin = 0) {
  if (x < 30 || y < 30 || x > WORLD.w - 30 || y > WORLD.h - 30) return false;
  if (Math.hypot(x - CENTRAL_ISLAND.x, y - CENTRAL_ISLAND.y) <= CENTRAL_ISLAND.r - margin) return true;
  const isl = islandAt(x, y); if (isl && Math.hypot(x - isl.x, y - isl.y) <= isl.r - margin) return true;
  const br = bridgeAt(x, y);
  if (br) { const dx = x - CITY_CENTER.x, dy = y - CITY_CENTER.y; if (Math.abs(dx * br.vx + dy * br.vy) <= br.halfWidth - margin) return true; }
  return false;
}
const inCity = p => !!p && p.x > WORLD.city.x && p.x < WORLD.city.x + WORLD.city.w && p.y > WORLD.city.y && p.y < WORLD.city.y + WORLD.city.h;
const inDome = p => !!p && Math.hypot(p.x - BOSS_DOME.x, p.y - BOSS_DOME.y) <= BOSS_DOME.r;

const CLASSES = {
  warrior: { name: 'Guerreiro', range: 92, rate: 0.62, damage: 24, main: 'forca', eff: 1.4 },
  archer: { name: 'Arqueira', range: 560, rate: 0.48, damage: 20, main: 'destreza', eff: 1.35 },
  mage: { name: 'Mago', range: 520, rate: 0.72, damage: 27, main: 'inteligencia', eff: 1.45 },
  priest: { name: 'Sacerdote', range: 500, rate: 0.66, damage: 21, main: 'fe', eff: 1.3 },
};
const SKILLS = {
  warrior: [{ name: 'Corte em Arco', mana: 12, cd: 4, mult: 1.9, range: 190, cone: 1.35 }, { name: 'Investida', mana: 16, cd: 8, mult: 1.45, range: 170, radius: 140, charge: 230 }, { name: 'Grito de Provocação', mana: 20, cd: 12, mult: 0.75, range: 340, radius: 340, tank: true }],
  archer: [{ name: 'Flecha Perfurante', mana: 12, cd: 4, mult: 2.1, range: 700 }, { name: 'Tiro em Leque', mana: 18, cd: 7, mult: 0.95, range: 700 }, { name: 'Flecha de Gelo', mana: 16, cd: 8, mult: 1.55, range: 700 }],
  mage: [{ name: 'Bola de Fogo', mana: 18, cd: 5, mult: 2.0, range: 700, explode: 120 }, { name: 'Raio em Cadeia', mana: 22, cd: 8, mult: 1.65, range: 620, chain: 4 }, { name: 'Nova de Gelo', mana: 24, cd: 11, mult: 1.55, range: 260, radius: 220 }],
  priest: [{ name: 'Cura em Área', mana: 22, cd: 9, mult: 1.05, range: 280, radius: 230, heal: 0.34 }, { name: 'Bênção de Dano', mana: 18, cd: 14, mult: 0.9, range: 300, radius: 240, buff: true }, { name: 'Luz Sagrada', mana: 26, cd: 10, mult: 2.25, range: 700, explode: 150 }],
};
const skillUnlock = (i, accelerated) => accelerated ? [1, 3, 6][i] : [1, 20, 40][i];
const MONSTER_TYPES = {
  goblin: { name: 'Goblin Saqueador', hp: 330, damage: 30, speed: 184, range: 62, xp: 30, radius: 22, attackCd: 1.3, windup: 0.5, defense: 4, aggro: 250 },
  wolf: { name: 'Lobo da Floresta', hp: 275, damage: 34, speed: 268, range: 58, xp: 33, radius: 21, attackCd: 1.05, windup: 0.38, defense: 2, aggro: 310 },
  cultist: { name: 'Cultista Sombrio', hp: 300, damage: 38, speed: 138, range: 410, xp: 44, radius: 22, attackCd: 1.9, windup: 0.7, ranged: true, defense: 3, aggro: 275 },
  spider: { name: 'Aranha Venenosa', hp: 260, damage: 32, speed: 248, range: 56, xp: 36, radius: 20, attackCd: 1.0, windup: 0.36, defense: 2, aggro: 275 },
  brute: { name: 'Brutamontes', hp: 470, damage: 40, speed: 126, range: 72, xp: 52, radius: 30, attackCd: 1.65, windup: 0.65, defense: 7, aggro: 265 },
  shaman: { name: 'Xamã Sombrio', hp: 285, damage: 41, speed: 144, range: 430, xp: 50, radius: 22, attackCd: 2.0, windup: 0.75, ranged: true, defense: 3, aggro: 275 },
  ogre: { name: 'Chefe do Mapa: Ogro Rei', hp: 2600, damage: 58, speed: 136, range: 124, xp: 900, radius: 52, attackCd: 2.25, windup: 0.95, boss: true, defense: 18, aggro: 620 },
};
function monsterStats(type, level, elite = false) {
  const base = MONSTER_TYPES[type], l = Math.max(1, level);
  const s = { hp: Math.round(base.hp * (1 + (l - 1) * 0.16)), damage: base.damage * (1 + (l - 1) * 0.135), xp: Math.round(base.xp * (1 + (l - 1) * 0.45)), defense: base.defense + (l - 1) * (base.boss ? 1.1 : 0.9) };
  if (elite) { s.hp = Math.round(s.hp * 2.2); s.damage *= 1.35; s.xp = Math.round(s.xp * 3); s.defense += 4; }
  return s;
}
function levelDiffModifiers(diff) {
  if (diff <= -4) return { damageDealt: 1.35, hitChance: 1, damageTaken: 0.5, xp: 0.03, drop: 0.25 };
  if (diff === -3) return { damageDealt: 1.25, hitChance: 1, damageTaken: 0.58, xp: 0.12, drop: 0.4 };
  if (diff === -2) return { damageDealt: 1.15, hitChance: 1, damageTaken: 0.68, xp: 0.35, drop: 0.55 };
  if (diff === -1) return { damageDealt: 1.05, hitChance: 1, damageTaken: 0.82, xp: 0.65, drop: 0.75 };
  if (diff === 0) return { damageDealt: 1, hitChance: 0.96, damageTaken: 1, xp: 1, drop: 1 };
  if (diff === 1) return { damageDealt: 0.18, hitChance: 0.55, damageTaken: 1.9, xp: 0.55, drop: 0.35 };
  if (diff === 2) return { damageDealt: 0.07, hitChance: 0.35, damageTaken: 2.8, xp: 0.25, drop: 0.18 };
  if (diff === 3) return { damageDealt: 0.025, hitChance: 0.2, damageTaken: 4, xp: 0.1, drop: 0.08 };
  return { damageDealt: 0.01, hitChance: 0.12, damageTaken: 5.5, xp: 0.03, drop: 0.03 };
}
const ATTRS = ['forca', 'destreza', 'inteligencia', 'fe', 'devocao', 'defesa', 'vitalidade'];
const SLOTS = ['weapon', 'offhand', 'helmet', 'armor', 'gloves', 'boots', 'amulet', 'earring', 'ring', 'bracelet'];
const SLOT_SOCKETS = { weapon: 3, offhand: 0, helmet: 1, armor: 2, gloves: 1, boots: 1, amulet: 1, earring: 1, ring: 1, bracelet: 1 }; // total 12
const GEM_DEFS = { Rubi: { stat: 'damage', base: 3 }, Safira: { stat: 'mana', base: 12 }, Esmeralda: { stat: 'hp', base: 28 }, 'Topázio': { stat: 'crit', base: 1.2 }, Ametista: { stat: 'main', base: 2 }, 'Ônix': { stat: 'defense', base: 2.5 }, Diamante: { stat: 'all', base: 1 } };
const GEM_TYPES = Object.keys(GEM_DEFS);
const RARITIES = { common: 1, uncommon: 1.3, rare: 1.75, epic: 2.3, legendary: 3.1, mythic: 4.2 };
const RARITY_ORDER = { common: 0, uncommon: 1, rare: 2, epic: 3, legendary: 4, mythic: 5 };
const ITEM_KINDS = new Set(['equipment', 'material_tear', 'material_sun', 'gem', 'reset', 'chest_expansion', 'elixir_damage', 'food', 'pliers', 'visual_boss', 'potion_hp', 'potion_mp']);
const STACKABLE_KINDS = new Set(['material_tear', 'material_sun', 'gem', 'reset', 'chest_expansion', 'elixir_damage', 'food', 'pliers']);
const PET_KEYS = new Set();
for (const b of BIOMES) for (const t of b.types) PET_KEYS.add(b.id + '_' + t); // 18, so mob comum
const GUILD_EMBLEMS = new Set(['shield', 'sword', 'leaf', 'flame', 'moon', 'crown']);
const TRADE_WANTS = [
  { id: 'potHp', kind: 'potion', value: 'potHp', label: 'Poção de HP', icon: 'potionHp' },
  { id: 'potMp', kind: 'potion', value: 'potMp', label: 'Poção de Mana', icon: 'potionMp' },
  { id: 'equipment', kind: 'category', value: 'equipment', label: 'Qualquer equipamento', icon: 'sword' },
  { id: 'gem', kind: 'category', value: 'gem', label: 'Qualquer gema', icon: 'gem' },
  { id: 'material', kind: 'category', value: 'material', label: 'Qualquer material', icon: 'material' },
  { id: 'consumable', kind: 'category', value: 'consumable', label: 'Qualquer consumível', icon: 'food' },
  { id: 'rare_equipment', kind: 'rarity', value: 'rare', label: 'Equipamento Raro ou melhor', icon: 'sword' },
  { id: 'epic_equipment', kind: 'rarity', value: 'epic', label: 'Equipamento Épico ou melhor', icon: 'sword' },
  { id: 'material_tear', kind: 'specific', value: 'material_tear', label: 'Lágrima da Deusa', icon: 'material' },
  { id: 'material_sun', kind: 'specific', value: 'material_sun', label: 'Sol Divino', icon: 'sun' },
  { id: 'pliers', kind: 'specific', value: 'pliers', label: 'Alicate Imperfeito', icon: 'pliers' },
  { id: 'reset', kind: 'specific', value: 'reset', label: 'Pergaminho de Reset', icon: 'scroll' },
  { id: 'chest_expansion', kind: 'specific', value: 'chest_expansion', label: 'Expansão de Baú', icon: 'chest' },
];
function normalizeWant(want) {
  let def = null, quantity = 1;
  if (isObj(want)) { def = TRADE_WANTS.find(w => w.id === want.id) || TRADE_WANTS.find(w => w.kind === want.kind && w.value === want.value); quantity = want.quantity || 1; }
  else if (typeof want === 'string') def = TRADE_WANTS.find(w => w.id === want);
  if (!def) return null;
  return { id: def.id, kind: def.kind, value: def.value, label: def.label, icon: def.icon, quantity: int(quantity, 1, 100, 1) };
}
const itemCategory = item => item.kind === 'equipment' ? 'equipment' : item.kind === 'gem' ? 'gem' : ['material_tear', 'material_sun', 'pliers'].includes(item.kind) ? 'material' : item.kind === 'visual_boss' ? 'visual' : 'consumable';
function itemMatchesWant(item, want) {
  if (!item || (item.locked && item.kind !== 'visual_boss')) return false;
  if (want.kind === 'category') return itemCategory(item) === want.value;
  if (want.kind === 'rarity') return item.kind === 'equipment' && (RARITY_ORDER[item.rarity] ?? 0) >= (RARITY_ORDER[want.value] ?? 0);
  if (want.kind === 'specific') return item.kind === want.value;
  return false;
}
const xpForLevel = level => Math.round(100 * Math.pow(level, 1.35));
const attrBudget = level => 5 * ATTRS.length + 5 + 5 * (clamp(level, 1, MAX_LEVEL) - 1);

function gemBonus(gem) {
  const out = { damage: 0, defense: 0, hp: 0, mana: 0, main: 0, crit: 0 };
  if (!gem || !GEM_DEFS[gem.gem]) return out;
  const def = GEM_DEFS[gem.gem], value = def.base * Math.pow(2, clamp(gem.gemLevel || 1, 1, 10) - 1);
  if (def.stat === 'all') { out.damage += value; out.defense += value * 0.8; out.hp += value * 10; out.mana += value * 4; out.main += value * 0.7; out.crit += value * 0.4; }
  else out[def.stat] += value;
  return out;
}
function itemEffectiveStats(item) {
  const mult = 1 + (item.fortify || 0) * 0.08, out = {};
  const gems = { damage: 0, defense: 0, hp: 0, mana: 0, main: 0, crit: 0 };
  for (const g of item.sockets || []) { const b = gemBonus(g); for (const k in gems) gems[k] += b[k]; }
  for (const k of ['damage', 'defense', 'hp', 'mana', 'main', 'crit']) out[k] = Math.round(((item[k] || 0) * mult + gems[k]) * 10) / 10;
  return out;
}
function derived(char) {
  const a = char.attrs, cls = CLASSES[char.classId] || CLASSES.warrior;
  const e = { damage: 0, defense: 0, hp: 0, mana: 0, main: 0, crit: 0 };
  for (const item of Object.values(char.equipment || {})) if (item) { const s = itemEffectiveStats(item); for (const k in e) e[k] += s[k] || 0; }
  const mainValue = a[cls.main] + e.main + (char.classId === 'priest' ? a.devocao * 0.45 : 0);
  return {
    maxHp: Math.round(125 + a.vitalidade * 13 + a.defesa * 2 + e.hp),
    maxMana: Math.round(62 + a.inteligencia * 4 + a.fe * 5 + e.mana),
    damage: cls.damage + mainValue * cls.eff + e.damage,
    defense: a.defesa * 0.75 + e.defense,
    crit: clamp(5 + a.destreza * 0.35 + e.crit, 5, 60),
    rate: cls.rate / (1 + Math.max(0, a.destreza - 5) * 0.012),
  };
}

// ---------- Itens: validacao profunda, geracao e drop ----------
const stackKeyOf = item => item.kind === 'gem' ? `gem:${item.gem}:${item.gemLevel}` : `${item.kind}:${item.name}`;
function socketCountFor(slot, rarity, rng) {
  const cap = SLOT_SOCKETS[slot] || 0; if (!cap) return 0;
  if (slot === 'weapon') { if (rarity === 'common') return rng() < 0.45 ? 1 : 0; if (rarity === 'uncommon') return rng() < 0.55 ? 2 : 1; if (rarity === 'rare') return rng() < 0.45 ? 3 : 2; return 3; }
  if (rarity === 'common') return rng() < 0.18 ? 1 : 0;
  if (rarity === 'uncommon') return rng() < 0.45 ? 1 : 0;
  if (rarity === 'rare') return cap > 1 && rng() < 0.35 ? 2 : 1;
  return cap;
}
function normalizeItem(raw) {
  if (!isObj(raw) || !ITEM_KINDS.has(raw.kind)) return null;
  const id = clean(raw.id, 80); if (!id) return null;
  const item = { id, kind: raw.kind, name: clean(raw.name, 80) || raw.kind, level: int(raw.level, 1, MAX_LEVEL, 1), rarity: RARITIES[raw.rarity] ? raw.rarity : 'common', locked: !!raw.locked };
  if (raw.desc) item.desc = clean(raw.desc, 220);
  if (item.kind === 'equipment') {
    if (!SLOTS.includes(raw.slot)) return null;
    item.slot = raw.slot;
    item.classReq = (raw.slot === 'weapon' || raw.slot === 'offhand') && CLASSES[raw.classReq] ? raw.classReq : null;
    item.perfect = !!raw.perfect;
    item.fortify = int(raw.fortify, 0, 15, 0);
    // Tetos de stat compativeis com makeItem do cliente (raridade/perfeito/nivel).
    const mult = RARITIES[item.rarity] * (item.perfect ? 1.18 : 1), lv = item.level;
    const cap = (base, per) => Math.ceil((base + lv * per) * mult) + 2;
    item.damage = item.slot === 'weapon' ? clamp(num(raw.damage), 0, cap(5, 1.7)) : 0;
    item.defense = ['offhand', 'helmet', 'armor', 'gloves', 'boots'].includes(item.slot) ? clamp(num(raw.defense), 0, cap(1.5, 0.75)) : 0;
    item.hp = clamp(num(raw.hp), 0, cap(6, 3));
    item.mana = clamp(num(raw.mana), 0, cap(3, 1.5));
    item.main = clamp(num(raw.main), 0, cap(1, 0.35) + 1);
    item.crit = Math.round(clamp(num(raw.crit), 0, cap(1, 0.12) + 1) * 10) / 10;
    const sockCap = SLOT_SOCKETS[item.slot] || 0;
    const rawSockets = Array.isArray(raw.sockets) ? raw.sockets.slice(0, sockCap) : [];
    item.sockets = rawSockets.map(g => isObj(g) && GEM_DEFS[g.gem] ? { gem: g.gem, gemLevel: int(g.gemLevel, 1, 10, 1) } : null);
    item.stackable = false; item.count = 1;
  } else if (item.kind === 'gem') {
    if (!GEM_DEFS[raw.gem]) return null;
    item.gem = raw.gem; item.gemLevel = int(raw.gemLevel, 1, 10, 1);
    item.name = `💎 Gema de ${item.gem} Nv ${item.gemLevel}`;
    item.rarity = item.gemLevel >= 5 ? 'legendary' : item.gemLevel >= 3 ? 'epic' : 'rare';
    item.stackable = true; item.count = int(raw.count, 1, 100, 1);
  } else if (item.kind === 'potion_hp' || item.kind === 'potion_mp') {
    item.stackable = false; item.count = int(raw.count, 1, 100, 1);
  } else {
    item.stackable = STACKABLE_KINDS.has(item.kind);
    item.count = item.stackable ? int(raw.count, 1, 100, 1) : 1;
    if (item.kind === 'visual_boss') item.rarity = 'mythic';
  }
  return item;
}
const itemCore = item => item.kind === 'equipment'
  ? { kind: item.kind, slot: item.slot, classReq: item.classReq, rarity: item.rarity, perfect: item.perfect, level: item.level, name: item.name, damage: item.damage, defense: item.defense, hp: item.hp, mana: item.mana, main: item.main, crit: item.crit, socketCap: (item.sockets || []).length }
  : { kind: item.kind, rarity: item.rarity, level: item.level, name: item.name, gem: item.gem || null, gemLevel: item.gemLevel || null };
function rollRarity(source, rng) {
  const r = rng();
  if (source === 'boss') { if (r < 0.0001) return 'mythic'; if (r < 0.0501) return 'legendary'; if (r < 0.20) return 'epic'; if (r < 0.55) return 'rare'; if (r < 0.90) return 'uncommon'; return 'common'; }
  if (source === 'elite') { if (r < 0.004) return 'legendary'; if (r < 0.06) return 'epic'; if (r < 0.28) return 'rare'; if (r < 0.68) return 'uncommon'; return 'common'; }
  if (r < 0.015) return 'epic'; if (r < 0.07) return 'rare'; if (r < 0.28) return 'uncommon'; return 'common';
}
function makeItem(level, source, playerClass, rng) {
  const slot = SLOTS[Math.floor(rng() * SLOTS.length)], rarity = rollRarity(source, rng), mult = RARITIES[rarity];
  const classIds = Object.keys(CLASSES);
  const classReq = (slot === 'weapon' || slot === 'offhand') ? (playerClass && rng() < 0.5 ? playerClass : classIds[Math.floor(rng() * classIds.length)]) : null;
  const names = { weapon: { warrior: 'Espada', archer: 'Arco', mage: 'Cajado', priest: 'Cetro' }, offhand: { warrior: 'Escudo', archer: 'Aljava', mage: 'Orbe', priest: 'Relicário' }, helmet: ['Elmo', 'Capuz', 'Tiara'], armor: ['Armadura', 'Manto', 'Couraça'], gloves: ['Luvas', 'Manoplas'], boots: ['Botas', 'Sandálias'], amulet: ['Amuleto'], earring: ['Brinco'], ring: ['Anel'], bracelet: ['Braçadeira'] };
  const suffix = { common: 'do Aprendiz', uncommon: 'da Floresta', rare: 'do Herói', epic: 'do Campeão', legendary: 'da Lenda', mythic: 'do Mito' };
  const baseName = classReq ? names[slot][classReq] : names[slot][Math.floor(rng() * names[slot].length)];
  const perfect = ['rare', 'epic', 'legendary', 'mythic'].includes(rarity) && rng() < 0.02, pm = perfect ? 1.18 : 1;
  const item = { id: newId('item'), kind: 'equipment', slot, classReq, rarity, perfect, level, fortify: 0, locked: false, sockets: [], name: (perfect ? '✦ ' : '') + baseName + ' ' + suffix[rarity], damage: 0, defense: 0, hp: 0, mana: 0, main: 0, crit: 0, stackable: false, count: 1 };
  if (slot === 'weapon') item.damage = Math.round((5 + level * 1.7) * mult * pm);
  else if (['offhand', 'helmet', 'armor', 'gloves', 'boots'].includes(slot)) item.defense = Math.round((1.5 + level * 0.75) * mult * pm);
  if (rng() < 0.8) item.hp = Math.round((6 + level * 3) * mult * pm);
  if (rng() < 0.6) item.mana = Math.round((3 + level * 1.5) * mult * pm);
  if (rng() < 0.7) item.main = Math.max(1, Math.round((1 + level * 0.35) * mult * pm));
  if (rng() < 0.35) item.crit = Math.round((1 + level * 0.12) * mult * pm * 10) / 10;
  item.sockets = Array.from({ length: socketCountFor(slot, rarity, rng) }, () => null);
  return item;
}
function makeSpecialItem(kind, level, rng) {
  const base = { id: newId('item'), kind, level, rarity: 'rare', count: 1, stackable: STACKABLE_KINDS.has(kind), locked: false };
  const defs = {
    material_tear: { name: '💧 Lágrima da Deusa', desc: 'Material de fortificação +1 a +9. Falha perde a Lágrima.', rarity: 'epic' },
    material_sun: { name: '☀️ Sol Divino', desc: 'Material raro de fortificação +10 a +15.', rarity: 'legendary' },
    reset: { name: '🔄 Pergaminho de Reset', desc: 'Redistribui todos os pontos de atributo.', rarity: 'epic' },
    chest_expansion: { name: '📦 Expansão de Baú', desc: '+1 espaço permanente no baú da cidade.', rarity: 'legendary' },
    elixir_damage: { name: '⚗️ Elixir de Dano', desc: '+20% de dano por 60 segundos.', rarity: 'uncommon' },
    food: { name: '🍖 Banquete de Caçador', desc: 'Recupera 55% do HP fora de combate.', rarity: 'uncommon' },
    pliers: { name: '🗜️ Alicate Imperfeito', desc: 'Remove gema de socket com 40% de sucesso.', rarity: 'rare' },
    visual_boss: { name: '👑 Coroa Carmesim do Primeiro Abate', desc: 'Item visual exclusivo da primeira derrota do Chefe do Mapa. Vendável entre jogadores.', rarity: 'mythic', stackable: false, locked: true },
  };
  if (kind === 'gem') {
    const gem = GEM_TYPES[Math.floor(rng() * GEM_TYPES.length)], gemLevel = rng() < 0.92 ? 1 : 2;
    return normalizeItem({ ...base, gem, gemLevel });
  }
  return normalizeItem({ ...base, ...(defs[kind] || { name: 'Item misterioso' }) });
}
function dropRates(diff, elite, boss) {
  const mod = levelDiffModifiers(diff).drop;
  if (boss) return { potHp: 0.25 * mod, potMp: 0.15 * mod, equipment: 0.60 * mod, material_tear: 0.20 * mod, material_sun: 0.08 * mod, gem: 0.25 * mod, reset: 0.03 * mod, chest_expansion: 0.02 * mod, elixir_damage: 0.10 * mod, food: 0.10 * mod, pliers: 0.05 * mod };
  if (elite) return { potHp: 0.09 * mod, potMp: 0.05 * mod, equipment: 0.04 * mod, material_tear: 0.012 * mod, material_sun: 0.004 * mod, gem: 0.018 * mod, reset: 0.002 * mod, chest_expansion: 0.001 * mod, elixir_damage: 0.008 * mod, food: 0.008 * mod, pliers: 0.003 * mod };
  return { potHp: 0.045 * mod, potMp: 0.0217 * mod, equipment: 0.008 * mod, material_tear: 0.0025 * mod, material_sun: 0.0008 * mod, gem: 0.0035 * mod, reset: 0.0005 * mod, chest_expansion: 0.0003 * mod, elixir_damage: 0.002 * mod, food: 0.002 * mod, pliers: 0.0005 * mod };
}
function rollDrop(monsterLevel, diff, elite, boss, playerClass, rng) {
  let roll = rng();
  for (const [kind, rate] of Object.entries(dropRates(diff, elite, boss))) {
    if (roll < rate) {
      if (kind === 'potHp') return { type: 'potHp', label: 'Poção de HP' };
      if (kind === 'potMp') return { type: 'potMp', label: 'Poção de Mana' };
      if (kind === 'equipment') { const item = makeItem(monsterLevel, boss ? 'boss' : elite ? 'elite' : 'common', playerClass, rng); return { type: 'item', item, label: item.name }; }
      const item = makeSpecialItem(kind, monsterLevel, rng);
      return { type: 'item', item, label: item.name };
    }
    roll -= rate;
  }
  return null;
}

// ---------- Perfil: forma canonica e limites ----------
const emptyProfile = () => ({ characters: [null, null, null], chest: { items: [], capacity: CHEST_BASE_CAP }, market: { seeded: true, listings: [] }, guild: null, account: null, memorial: [] });
const profileHasData = p => !!p && ((p.characters || []).some(Boolean) || (p.chest?.items || []).length > 0);
const emptyPets = () => ({ kills: {}, unlocked: {}, active: null, recalled: false });
function normalizePets(raw) {
  const pets = emptyPets();
  if (isObj(raw)) {
    for (const key of PET_KEYS) {
      // formato atual {kills:{},unlocked:{},active} e antigo por pet
      // {forest_wolf:{kills,unlocked}, activePet}: nenhum progresso se perde
      const legacy = isObj(raw[key]) ? raw[key] : null;
      pets.kills[key] = int(raw.kills?.[key] ?? legacy?.kills, 0, 10_000_000, 0);
      pets.unlocked[key] = !!raw.unlocked?.[key] || !!legacy?.unlocked || pets.kills[key] >= PET_KILL_GOAL;
    }
    const activeRaw = raw.active ?? raw.activePet ?? null;
    pets.recalled = activeRaw === null && raw.recalled === true;
    pets.active = PET_KEYS.has(activeRaw) && pets.unlocked[activeRaw] ? activeRaw : (pets.recalled ? null : ([...PET_KEYS].find(k => pets.unlocked[k]) || null));
  }
  return pets;
}
const petUnlockedCount = pets => [...PET_KEYS].filter(k => pets.unlocked[k]).length;
function normalizeCharacter(raw, slotIndex) {
  if (!isObj(raw)) return null;
  const name = clean(raw.name, 24);
  if (name.length < 2 || !CLASSES[raw.classId]) return null;
  const level = int(raw.level, 1, MAX_LEVEL, 1);
  const attrs = {};
  for (const k of ATTRS) attrs[k] = int(raw.attrs?.[k], 5, 100000, 5);
  const inventory = (Array.isArray(raw.inventory) ? raw.inventory : []).slice(0, INVENTORY_CAP).map(normalizeItem).filter(Boolean);
  const equipment = {};
  if (isObj(raw.equipment)) for (const slot of SLOTS) {
    const item = normalizeItem(raw.equipment[slot]);
    if (item && item.kind === 'equipment' && item.slot === slot && (!item.classReq || item.classReq === raw.classId)) equipment[slot] = item;
  }
  const stats = isObj(raw.stats) ? raw.stats : {};
  const bestiary = {};
  if (isObj(raw.bestiary)) for (const [k, v] of Object.entries(raw.bestiary).slice(0, 32)) {
    if (MONSTER_TYPES[k] && isObj(v)) bestiary[k] = { seen: int(v.seen, 0, 10_000_000, 0), kills: int(v.kills, 0, 10_000_000, 0) };
  }
  const char = {
    name, classId: raw.classId, accelerated: !!raw.accelerated, level,
    xp: level >= MAX_LEVEL ? 0 : clamp(num(raw.xp), 0, xpForLevel(level) - 1),
    points: 0, attrs,
    x: clamp(num(raw.x, CITY_CENTER.x), 30, WORLD.w - 30), y: clamp(num(raw.y, CITY_CENTER.y + 180), 30, WORLD.h - 30),
    radius: 23, hp: clamp(num(raw.hp, 1), 0, 10_000_000), mana: clamp(num(raw.mana, 0), 0, 10_000_000),
    potHp: int(raw.potHp, 0, 100000, 0), potMp: int(raw.potMp, 0, 100000, 0),
    inventory, equipment,
    createdAt: int(raw.createdAt, 0, Date.now() + 86400000, 0) || Date.now(),
    kills: int(raw.kills, 0, 100_000_000, 0),
    buffUntil: 0, playSeconds: int(raw.playSeconds, 0, 100_000_000, 0),
    stats: { elites: int(stats.elites, 0, 10_000_000, 0), bossKills: int(stats.bossKills, 0, 100000, 0), bridges: isObj(stats.bridges) ? Object.fromEntries(Object.entries(stats.bridges).slice(0, 16).map(([k, v]) => [clean(k, 24), !!v])) : {}, rareItems: int(stats.rareItems, 0, 10_000_000, 0), deaths: 0 },
    tutorial: isObj(raw.tutorial) ? { step: int(raw.tutorial.step, 0, 99, 0), done: !!raw.tutorial.done, skipped: !!raw.tutorial.skipped } : { step: 0, done: level > 1, skipped: false },
    slotIndex, facing: num(raw.facing, Math.PI / 2), aimAngle: num(raw.aimAngle, Math.PI / 2), moveAngle: num(raw.moveAngle, Math.PI / 2),
    bestiary,
  };
  // Orcamento de atributos: base 5 em cada + 5 livres + 5 por nivel acima do 1.
  let sum = ATTRS.reduce((s, k) => s + attrs[k], 0);
  const budget = attrBudget(level);
  while (sum > budget) { const k = ATTRS.reduce((a, b) => attrs[a] >= attrs[b] ? a : b); if (attrs[k] <= 5) break; attrs[k]--; sum--; }
  char.points = Math.max(0, budget - sum);
  const d = derived(char);
  char.hp = clamp(char.hp || d.maxHp, 0, d.maxHp);
  char.mana = clamp(char.mana, 0, d.maxMana);
  return char;
}
function normalizeChest(raw) {
  if (Array.isArray(raw)) return { items: raw.slice(0, 500).map(normalizeItem).filter(Boolean), capacity: CHEST_BASE_CAP };
  if (isObj(raw)) {
    const capacity = int(raw.capacity, CHEST_BASE_CAP, 10000, CHEST_BASE_CAP);
    return { items: (Array.isArray(raw.items) ? raw.items : []).slice(0, capacity).map(normalizeItem).filter(Boolean), capacity };
  }
  return { items: [], capacity: CHEST_BASE_CAP };
}
const ACHIEVEMENT_IDS = new Set(['first_level', 'level_10', 'level_25', 'level_50', 'first_rare', 'first_elite', 'first_bridge', 'boss_kill', 'first_socket', 'synthesize', 'fortify_5', 'fortify_10', 'play_10m', 'play_1h', 'first_death']);
function normalizeAccountProfile(raw, account) {
  const out = { ownerId: account.id, achievements: {}, deaths: 0, bossFirstKill: null, tribute: [], visualGranted: false, pets: emptyPets() };
  if (isObj(raw)) {
    if (isObj(raw.achievements)) for (const [k, v] of Object.entries(raw.achievements)) if (ACHIEVEMENT_IDS.has(k)) out.achievements[k] = clean(v, 40);
    out.pets = normalizePets(raw.pets);
  }
  return out;
}
function collectItems(profile) {
  const out = [];
  (profile.characters || []).forEach((c, slot) => {
    if (!c) return;
    (c.inventory || []).forEach(item => out.push({ item, where: 'inventory', slot }));
    Object.values(c.equipment || {}).forEach(item => item && out.push({ item, where: 'equipment', slot }));
  });
  (profile.chest?.items || []).forEach(item => out.push({ item, where: 'chest', slot: null }));
  return out;
}
function validateAccountInput(login, password) {
  const cleanLogin = String(login || '').trim();
  if (!/^[A-Za-z0-9_.-]{3,24}$/.test(cleanLogin)) return { ok: false, reason: 'Login precisa ter de 3 a 24 letras, números, ponto, hífen ou underline.' };
  if (String(password || '').length < 6) return { ok: false, reason: 'Senha precisa ter pelo menos 6 caracteres.' };
  return { ok: true, login: cleanLogin, key: cleanLogin.toLowerCase() };
}
function hashServerPassword(password, salt) { return crypto.scryptSync(String(password), salt, 64, { N: 16384, r: 8, p: 1 }).toString('hex'); }
function passwordMatches(password, account) {
  const expected = Buffer.from(account.hash, 'hex');
  const actual = Buffer.from(hashServerPassword(password, account.salt), 'hex');
  return expected.length === actual.length && crypto.timingSafeEqual(expected, actual);
}

// ---------- Envelope de banco v2 (unico) + leitura dos formatos antigos ----
// Checksum cobre schemaVersion + storeRevision + todo o conteudo do jogo
// (accounts/guilds/market/memorial/tombstones/items/stackTotals/
// pendingDrops/boss). updatedAt/lastBackupAt ficam fora, como na frente de
// banco. Checksum detecta corrupcao/adulteracao acidental; nao e MAC (quem
// tem acesso ao banco pode recalcular), por isso o token do banco e segredo.
const STORE_SCHEMA_VERSION = 2;
const BACKUP_SLOTS = 7;
function canonicalJson(value) {
  if (value === null || value === undefined) return 'null';
  if (Array.isArray(value)) return '[' + value.map(v => canonicalJson(v === undefined ? null : v)).join(',') + ']';
  if (isObj(value)) return '{' + Object.keys(value).sort()
    .filter(k => value[k] !== undefined && typeof value[k] !== 'function')
    .map(k => JSON.stringify(k) + ':' + canonicalJson(value[k])).join(',') + '}';
  const text = JSON.stringify(value);
  return text === undefined ? 'null' : text;
}
const storePayloadOf = (src, storeRevision) => clone({
  schemaVersion: STORE_SCHEMA_VERSION, storeRevision,
  accounts: src.accounts, guilds: src.guilds, market: src.market,
  memorial: src.memorial, tombstones: src.tombstones, items: src.items,
  stackTotals: src.stackTotals, pendingDrops: src.pendingDrops, boss: src.boss,
});
const storeChecksum = payload => crypto.createHash('sha256').update(canonicalJson(payload)).digest('hex');
// Formula antiga da frente de banco: checksum so sobre accounts sanitizadas.
const legacyDbChecksum = (storeRevision, accounts) =>
  crypto.createHash('sha256').update(canonicalJson({ schemaVersion: STORE_SCHEMA_VERSION, storeRevision, accounts })).digest('hex');
// Perfil como a frente de banco sanitizava (so p/ conferir checksum antigo).
function sanitizeProfileLegacy(input) {
  if (!isObj(input)) return null;
  let profile;
  try {
    profile = JSON.parse(JSON.stringify(input), (key, value) =>
      (key === '__proto__' || key === 'constructor' || key === 'prototype') ? undefined : value);
  } catch { return null; }
  if (JSON.stringify(profile).length > 2_000_000) return null;
  const chars = Array.isArray(profile.characters) ? profile.characters.slice(0, 3) : [];
  while (chars.length < 3) chars.push(null);
  return {
    characters: chars.map(c => isObj(c) ? c : null),
    chest: isObj(profile.chest) ? profile.chest : null,
    market: isObj(profile.market) ? profile.market : null,
    guild: isObj(profile.guild) ? profile.guild : null,
    account: isObj(profile.account) ? profile.account : null,
    memorial: Array.isArray(profile.memorial) ? profile.memorial.filter(isObj).slice(-100) : [],
  };
}
const legacyEmptyProfile = () => ({ characters: [null, null, null], chest: null, market: null, guild: null, account: null, memorial: [] });
// Validacao de conta na leitura. Salt grandfather: contas reais nascem com
// salt hex de 32, mas save antigo/teste pode ter salt texto nao-vazio; exigir
// hex apagaria conta legitima antiga. Hash scrypt de 64 bytes (128 hex) e
// login/id/algo sao obrigatorios em qualquer formato.
function validateAccountShape(key, account) {
  if (!isObj(account)) return false;
  if (typeof account.login !== 'string' || account.login.toLowerCase() !== key) return false;
  if (!/^[A-Za-z0-9_.-]{3,24}$/.test(account.login)) return false;
  if (typeof account.id !== 'string' || !account.id) return false;
  if (account.algo !== 'scrypt') return false;
  if (typeof account.salt !== 'string' || !account.salt || account.salt.length > 128) return false;
  if (!/^[0-9a-f]{128}$/i.test(String(account.hash || ''))) return false;
  if (account.profile !== undefined && !isObj(account.profile)) return false;
  if (account.server !== undefined && !isObj(account.server)) return false;
  return true;
}
function legacySanitizedAccounts(rawAccounts) {
  const accounts = {};
  for (const [key, account] of Object.entries(rawAccounts)) {
    const profile = sanitizeProfileLegacy(account.profile || legacyEmptyProfile());
    if (!profile) return null;
    accounts[key] = {
      id: account.id, login: account.login, salt: account.salt, hash: account.hash, algo: 'scrypt',
      createdAt: Number.isFinite(account.createdAt) ? account.createdAt : 0,
      profile, revision: Number.isInteger(account.revision) && account.revision >= 0 ? account.revision : 0,
      updatedAt: Number.isFinite(account.updatedAt) ? account.updatedAt : 0,
    };
  }
  return accounts;
}
// Le qualquer formato ja gravado na chave/arquivo e classifica. Nao normaliza
// o jogo aqui: quem adota e normalizeLoadedStore (dentro do servidor).
function parseStoreText(text) {
  const raw = JSON.parse(String(text));
  if (!isObj(raw) || !isObj(raw.accounts)) throw new Error('formato de banco invalido');
  for (const [key, account] of Object.entries(raw.accounts)) {
    if (!validateAccountShape(key, account)) throw new Error('conta invalida no banco: ' + key);
  }
  if (raw.schemaVersion === STORE_SCHEMA_VERSION) {
    const storeRevision = Number.isInteger(raw.storeRevision) && raw.storeRevision >= 0 ? raw.storeRevision : null;
    if (storeRevision === null) throw new Error('revisao do banco invalida');
    if (typeof raw.checksum !== 'string' || !raw.checksum) throw new Error('checksum do banco ausente');
    // Envelope unico sempre grava o estado global; sem ele, o checksum
    // coincide com a formula antiga (so accounts) e o formato e database-v2.
    const hasGlobalState = isObj(raw.guilds) && isObj(raw.market) && Array.isArray(raw.memorial) && isObj(raw.boss);
    if (hasGlobalState && raw.checksum === storeChecksum(storePayloadOf(raw, storeRevision))) {
      return { kind: 'merged', raw, storeRevision, lastBackupAt: Number.isFinite(raw.lastBackupAt) ? raw.lastBackupAt : 0, migrated: false };
    }
    const legacyAccounts = legacySanitizedAccounts(raw.accounts);
    if (legacyAccounts && raw.checksum === legacyDbChecksum(storeRevision, legacyAccounts)) {
      return { kind: 'database-v2', raw, storeRevision, lastBackupAt: Number.isFinite(raw.lastBackupAt) ? raw.lastBackupAt : 0, migrated: true };
    }
    throw new Error('checksum do banco nao confere');
  }
  if (raw.schemaVersion !== undefined && raw.schemaVersion !== 1) throw new Error('versao de banco nao suportada: ' + raw.schemaVersion);
  if (raw.version === 2) {
    return { kind: 'systems-v2', raw, storeRevision: Number.isInteger(raw.storeRevision) && raw.storeRevision >= 0 ? raw.storeRevision : 0, lastBackupAt: Number.isFinite(raw.lastBackupAt) ? raw.lastBackupAt : 0, migrated: true };
  }
  if (raw.version === 1 || raw.schemaVersion === 1 || (raw.version === undefined && raw.schemaVersion === undefined)) {
    return { kind: 'v1', raw, storeRevision: 0, lastBackupAt: 0, migrated: true };
  }
  throw new Error('versao de banco nao suportada: ' + raw.version);
}
function encodeFrame(text) {
  const payload = Buffer.from(text);
  let header;
  if (payload.length < 126) { header = Buffer.from([0x81, payload.length]); }
  else if (payload.length < 65536) { header = Buffer.alloc(4); header[0] = 0x81; header[1] = 126; header.writeUInt16BE(payload.length, 2); }
  else { header = Buffer.alloc(10); header[0] = 0x81; header[1] = 127; header.writeBigUInt64BE(BigInt(payload.length), 2); }
  return Buffer.concat([header, payload]);
}
const encodeControl = (opcode, payload = Buffer.alloc(0)) => Buffer.concat([Buffer.from([0x80 | opcode, payload.length]), payload]);

// Catalogo deterministico de monstros: mesma ordem/posicao do initialMonsters()
// do cliente, entao netId m0..mN aponta para o mesmo monstro nos dois lados.
function buildMonsterCatalog(bossHpMultiplier = 1) {
  const monsters = new Map();
  const list = [];
  const bossPos = BOSS_HOME;
  const push = (type, x, y, level, elite = false) => {
    const biome = islandAt(x, y) || BOSS_BIOME;
    const stats = monsterStats(type, level, elite);
    const base = MONSTER_TYPES[type];
    const m = {
      netId: 'm' + list.length, type, biome: biome.id,
      name: (elite ? '👑 Elite: ' : '') + (base.boss ? base.name : (biome.names[type] || base.name)),
      level, elite, boss: !!base.boss, x, y, homeX: x, homeY: y,
      hp: Math.round(stats.hp * (base.boss ? bossHpMultiplier : 1)), maxHp: Math.round(stats.hp * (base.boss ? bossHpMultiplier : 1)),
      damage: stats.damage, defense: stats.defense, xp: stats.xp,
      speed: base.speed * (elite ? 1.05 : 1), range: base.range, radius: base.radius * (elite ? 1.18 : 1),
      attackCd: base.attackCd, windup: base.windup, ranged: !!base.ranged, aggro: base.aggro + level * 2,
      deadUntil: 0, killerId: null, targetId: null, nextAttackAt: 0, pendingAttack: null,
      contribAccount: new Map(), contribParty: new Map(), participants: new Map(), lastDamageAt: 0, state: 'idle',
    };
    list.push(m); monsters.set(m.netId, m);
    return m;
  };
  let groupIndex = 0;
  for (const biome of BIOMES.filter(b => !b.bossBiome)) {
    for (let lvl = biome.minLevel; lvl <= biome.maxLevel; lvl++) {
      const a = -1650 + (lvl - biome.minLevel) * 390;
      const width = Math.sqrt(Math.max(0, BIOME_ISLAND_RADIUS * BIOME_ISLAND_RADIUS - a * a));
      const fractions = (lvl - biome.minLevel) % 2 === 0 ? [-0.62, 0, 0.62] : [-0.31, 0.31];
      fractions.forEach((frac, fi) => {
        const b = frac * width;
        const x = biome.x + biome.ux * a + biome.vx * b, y = biome.y + biome.uy * a + biome.vy * b;
        if (!isWalkable(x, y, 40)) return;
        if (Math.hypot(x - bossPos.x, y - bossPos.y) < 950) return;
        if (Math.hypot(x - biome.landing.x, y - biome.landing.y) < 430) return;
        const type = biome.types[(lvl + fi + groupIndex) % biome.types.length];
        const elite = groupIndex % 13 === 6;
        push(type, x, y, lvl, elite);
        if (!elite && (lvl + fi) % 6 === 0) {
          const x2 = x + biome.vx * 155, y2 = y + biome.vy * 155;
          if (isWalkable(x2, y2, 40) && Math.hypot(x2 - bossPos.x, y2 - bossPos.y) >= 950 && list.every(o => Math.hypot(o.x - x2, o.y - y2) > 620 || Math.hypot(o.x - x, o.y - y) < 1))
            push(biome.types[(lvl + fi + 1) % biome.types.length], x2, y2, lvl, false);
        }
        groupIndex++;
      });
    }
  }
  [[-950, -620], [-950, 620], [-420, -980], [-420, 980], [180, -1050], [180, 1050]].forEach(([a, b], i) => {
    const x = BOSS_BIOME.x + BOSS_BIOME.ux * a + BOSS_BIOME.vx * b, y = BOSS_BIOME.y + BOSS_BIOME.uy * a + BOSS_BIOME.vy * b;
    if (isWalkable(x, y, 40) && Math.hypot(x - bossPos.x, y - bossPos.y) > 900)
      push(BOSS_BIOME.types[i % BOSS_BIOME.types.length], x, y, 50, i === 2 || i === 3);
  });
  push('ogre', bossPos.x, bossPos.y, 50, false);
  return monsters;
}

export function createGameServer(options = {}) {
  const dataFile = options.dataFile || process.env.WOHG_DATA_FILE || path.join(ROOT, 'server-data.json');
  const externalUrl = String(options.upstashUrl || process.env.UPSTASH_REDIS_REST_URL || process.env.KV_REST_API_URL || '').replace(/\/$/, '');
  const externalToken = options.upstashToken || process.env.UPSTASH_REDIS_REST_TOKEN || process.env.KV_REST_API_TOKEN || '';
  const adminToken = String(options.adminToken || process.env.WOHG_ADMIN_TOKEN || '');
  const fetchImpl = options.fetchImpl || globalThis.fetch;
  const rng = options.random || Math.random;
  const storageMode = externalUrl && externalToken ? 'external' : 'local';
  const externalKeyName = options.externalKey || process.env.WOHG_STORE_KEY || 'wohg:store:v1';
  const backupIntervalMs = Number.isFinite(options.backupIntervalMs) ? options.backupIntervalMs
    : Math.max(0, num(process.env.WOHG_BACKUP_INTERVAL_MS, 6 * 60 * 60 * 1000));
  const retryAttempts = Math.max(1, Math.min(5, Math.round(num(options.retryAttempts, 3))));
  const retryDelayMs = Math.max(0, num(options.retryDelayMs, 250));
  const sessionTtlMs = Number.isFinite(options.sessionTtlMs) ? options.sessionTtlMs : 30 * 24 * 60 * 60 * 1000;
  const bossRespawnMs = options.bossRespawnMs ?? 24 * 60 * 60 * 1000; // regra: Boss volta 24h depois
  const tickMs = options.tickMs ?? 100;

  const emptyStore = () => ({ version: 2, accounts: {}, guilds: {}, market: { listings: {} }, memorial: [], tombstones: [], items: {}, stackTotals: {}, pendingDrops: {}, boss: { firstKillAt: null, tribute: [] } });
  let store = emptyStore();
  let storeRevision = 0;
  let lastBackupAt = 0;
  let lastPersistedText = null; // texto exato gravado; base do compare-and-set
  let storageError = null;
  let storageRecovered = false;
  let storageMigrated = false;
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  const clients = new Map();
  const parties = new Map();
  const partyInvites = new Map();
  const duels = new Map();
  const duelInvites = new Map();
  const monsters = buildMonsterCatalog(options.bossHpMultiplier ?? 1);
  let nextId = 1;
  const bossState = { domeEnteredAt: new Map(), active: false };

  // ----- registro de itens / ledger de stacks -----
  function registerItem(accountKey, item, source = 'server', opts = {}) {
    if (!item) return item;
    const existing = store.items[item.id];
    // transferencia legitima mantem o id e troca o dono; duplicado muda de id
    if (existing && existing.owner !== accountKey && !opts.transfer) item.id = newId('item');
    const prev = store.items[item.id];
    store.items[item.id] = { id: item.id, owner: accountKey, kind: item.kind, stackable: !!item.stackable, stackKey: item.stackable ? stackKeyOf(item) : null, core: itemCore(item), source: prev?.source || source, createdAt: prev?.createdAt || Date.now() };
    return item;
  }
  function escrowItems() {
    const out = [];
    for (const l of Object.values(store.market.listings)) {
      if (l.item) out.push({ item: l.item, owner: l.sellerAccountKey, where: 'listing' });
      for (const offer of Object.values(l.offers || {})) if (offer.status === 'pending') for (const item of offer.paymentItems || []) out.push({ item, owner: offer.buyerAccountKey, where: 'offer' });
    }
    for (const d of Object.values(store.pendingDrops)) if (d.item) out.push({ item: d.item, owner: d.ownerAccountKey, where: 'drop' });
    return out;
  }
  function recomputeLedger() {
    const totals = {};
    const seen = new Set();
    const add = (owner, item) => {
      if (!owner || !item) return;
      seen.add(item.id);
      if (item.stackable) { totals[owner] = totals[owner] || {}; const k = stackKeyOf(item); totals[owner][k] = (totals[owner][k] || 0) + (item.count || 1); }
      if (!store.items[item.id]) registerItem(owner, item, 'recompute');
      else store.items[item.id].owner = owner;
    };
    for (const [key, account] of Object.entries(store.accounts)) for (const { item } of collectItems(account.profile || emptyProfile())) add(key, item);
    for (const { item, owner } of escrowItems()) add(owner, item);
    store.stackTotals = totals;
    for (const id of Object.keys(store.items)) if (!seen.has(id)) delete store.items[id];
  }
  const guildOfAccount = key => Object.values(store.guilds).find(g => g.members[key]) || null;
  const CAPABILITIES = ['authoritative', 'authoritativeMovement', 'authoritativeCombat', 'authoritativeDamage', 'authoritativeMonsters', 'guild', 'market', 'duel', 'party', 'bossChest', 'syncRequest', 'moveIntent', 'attackIntent'];
  function guildSummary(guild) {
    if (!guild) return null;
    const members = Object.values(guild.members).map(m => {
      const onlineClient = [...clients.values()].find(c => c.accountKey === m.accountKey && c.player);
      return { name: m.charName, classId: m.classId, level: m.level, role: m.role === 'leader' ? 'Líder' : m.role === 'officer' ? 'Oficial' : 'Membro', simulated: false, accountId: m.accountId, playerId: onlineClient?.id || null, online: !!onlineClient };
    });
    const leader = guild.members[guild.leaderAccountKey];
    const leaderClient = [...clients.values()].find(c => c.accountKey === guild.leaderAccountKey && c.player);
    return { id: guild.id, name: guild.name, emblem: guild.emblem, leaderName: leader ? leader.charName : '', leaderId: leaderClient?.id || leader?.accountId || null, leaderAccountId: leader?.accountId || null, members, createdAt: guild.createdAt, server: true };
  }
  function guildStateFor(accountKey) {
    const guild = guildOfAccount(accountKey);
    if (!guild) return null;
    const summary = guildSummary(guild);
    const me = guild.members[accountKey];
    summary.myRole = me ? (me.role === 'leader' ? 'Líder' : me.role === 'officer' ? 'Oficial' : 'Membro') : null;
    summary.permissions = {
      canInvite: !!me && me.role !== 'member', canKick: !!me && me.role !== 'member',
      canPromote: me?.role === 'leader', canDemote: me?.role === 'leader',
      canTransfer: me?.role === 'leader', canDissolve: me?.role === 'leader', canLeave: true,
    };
    return summary;
  }
  function listingPublic(l) {
    return { id: l.id, ownerName: l.sellerName, ownerId: l.sellerAccountId, sellerAccountKey: undefined, simulated: false, sourceType: l.sourceType, item: clone(l.item), quantity: l.quantity, want: clone(l.want), createdAt: l.createdAt, status: l.status, offers: Object.values(l.offers || {}).filter(o => ['pending', 'accepted'].includes(o.status)).length };
  }
  const marketListingsPublic = () => Object.values(store.market.listings).filter(l => l.status === 'open').sort((a, b) => b.createdAt - a.createdAt).map(listingPublic);
  const itemLabelOf = (item, quantity) => item ? ((quantity || item.count || 1) > 1 ? (quantity || item.count) + 'x ' : '') + String(item.name || item.kind || 'item') : 'item';
  function bundleOfListing(listing) {
    if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') return { potions: { [listing.sourceType]: listing.quantity } };
    const item = clone(listing.item); item.count = listing.quantity;
    return { items: [item] };
  }
  function bundleOfPayment(offer) {
    const bundle = { items: clone(offer.paymentItems || []) };
    if (offer.paymentPotions && Object.values(offer.paymentPotions).some(q => q > 0)) bundle.potions = { ...offer.paymentPotions };
    return bundle;
  }
  function paymentLabel(offer) {
    const parts = (offer.paymentItems || []).map(i => itemLabelOf(i));
    if (offer.paymentPotions?.potHp) parts.push(offer.paymentPotions.potHp + 'x Poção de HP');
    if (offer.paymentPotions?.potMp) parts.push(offer.paymentPotions.potMp + 'x Poção de Mana');
    return parts.join(', ') || 'item oferecido';
  }
  function duelStateFor(c) {
    const duel = c.duelId ? duels.get(c.duelId) : null;
    if (!duel) return null;
    const opponent = clients.get(duel.a === c.id ? duel.b : duel.a);
    return {
      duelId: duel.id, opponentId: opponent?.id || null, opponentName: opponent?.player?.name || 'Oponente',
      myHp: Math.round(c.player?.hp || 0), myMaxHp: c.player?.maxHp || 1,
      opponentHp: Math.round(opponent?.player?.hp || 0), opponentMaxHp: opponent?.player?.maxHp || 1,
    };
  }
  function syncSummaries(accountKey) {
    const account = store.accounts[accountKey]; if (!account) return;
    if (!isObj(account.profile)) account.profile = emptyProfile();
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false };
    const p = account.profile;
    p.characters = Array.isArray(p.characters) ? [p.characters[0] || null, p.characters[1] || null, p.characters[2] || null] : [null, null, null];
    if (!isObj(p.chest)) p.chest = { items: [], capacity: CHEST_BASE_CAP };
    p.guild = guildSummary(guildOfAccount(accountKey));
    p.market = { seeded: true, listings: Object.values(store.market.listings).filter(l => l.status === 'open').sort((a, b) => b.createdAt - a.createdAt).map(listingPublic) };
    p.memorial = store.memorial.filter(m => m.accountKey === accountKey).slice(-100).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, seconds: m.seconds, at: m.at, reservedUntil: m.reservedUntil, ownerId: m.accountId }));
    const acc = normalizeAccountProfile(p.account, account);
    acc.deaths = account.server.deaths || 0;
    acc.pets = clone(account.server.pets || emptyPets());
    acc.tribute = clone(store.boss.tribute || []);
    const mine = (store.boss.tribute || []).find(t => t.accountKey === accountKey);
    acc.bossFirstKill = mine ? { name: mine.name, classId: mine.classId, level: mine.level, alive: mine.alive, at: mine.at } : null;
    acc.visualGranted = !!account.server.bossVisualGranted;
    p.account = acc;
  }
  const publicProfile = accountKey => { syncSummaries(accountKey); return clone(store.accounts[accountKey].profile); };

  // ----- adocao do banco lido: normaliza sem apagar o que existia ---------
  // merged/systems-v2 ja tem estado global (guilds/market/memorial/itens):
  // mantem e so completa o que faltar. database-v2/v1 so tem accounts com
  // perfil local: grandfather transforma guild/anuncio/memorial locais em
  // estado global, registra itens existentes e preserva pets/conquistas.
  function normalizeLoadedStore(parsed) {
    const raw = parsed.raw;
    if (parsed.kind === 'merged' || parsed.kind === 'systems-v2') {
      const s = emptyStore();
      s.accounts = raw.accounts;
      s.guilds = isObj(raw.guilds)
        ? Object.fromEntries(Object.entries(raw.guilds).filter(([, g]) => isObj(g) && isObj(g.members) && g.leaderAccountKey))
        : {};
      for (const g of Object.values(s.guilds)) if (!isObj(g.invites)) g.invites = {};
      s.market = { listings: isObj(raw.market) && isObj(raw.market.listings)
        ? Object.fromEntries(Object.entries(raw.market.listings).filter(([, l]) => isObj(l) && (l.item || l.sourceType === 'potHp' || l.sourceType === 'potMp')))
        : {} };
      for (const l of Object.values(s.market.listings)) if (!isObj(l.offers)) l.offers = {};
      s.memorial = (Array.isArray(raw.memorial) ? raw.memorial.filter(isObj) : []).slice(-1000);
      s.tombstones = (Array.isArray(raw.tombstones) ? raw.tombstones.filter(isObj) : []).slice(-1000);
      s.items = isObj(raw.items) ? Object.fromEntries(Object.entries(raw.items).filter(([, v]) => isObj(v))) : {};
      s.pendingDrops = isObj(raw.pendingDrops)
        ? Object.fromEntries(Object.entries(raw.pendingDrops).filter(([, d]) => isObj(d) && Number.isFinite(d.expiresAt)))
        : {};
      s.boss = isObj(raw.boss)
        ? { firstKillAt: Number.isFinite(raw.boss.firstKillAt) ? raw.boss.firstKillAt : null, tribute: Array.isArray(raw.boss.tribute) ? raw.boss.tribute.filter(isObj) : [] }
        : { firstKillAt: null, tribute: [] };
      store = s;
      for (const [key, account] of Object.entries(s.accounts)) {
        if (!isObj(account.profile)) account.profile = emptyProfile();
        if (!isObj(account.server)) account.server = { deaths: int(account.profile.account?.deaths, 0, 100000, 0), pets: normalizePets(account.profile.account?.pets), bossVisualGranted: !!account.profile.account?.visualGranted };
        account.server.pets = normalizePets(account.server.pets);
        account.server.deaths = int(account.server.deaths, 0, 100000, 0);
        syncSummaries(key);
      }
      recomputeLedger();
      return s;
    }
    // grandfather v1 / database-v2
    const s = emptyStore();
    store = s;
    for (const [key, rawAccount] of Object.entries(raw.accounts)) {
      const rp = isObj(rawAccount.profile) ? rawAccount.profile : {};
      const account = {
        id: rawAccount.id, login: rawAccount.login, salt: rawAccount.salt, hash: rawAccount.hash, algo: 'scrypt',
        createdAt: Number.isFinite(rawAccount.createdAt) ? rawAccount.createdAt : 0,
        profile: emptyProfile(),
        revision: Number.isInteger(rawAccount.revision) && rawAccount.revision >= 0 ? rawAccount.revision : 0,
        updatedAt: Number.isFinite(rawAccount.updatedAt) ? rawAccount.updatedAt : 0,
        server: { deaths: 0, pets: emptyPets(), bossVisualGranted: false, migratedFrom: parsed.kind },
      };
      s.accounts[key] = account;
      const profile = emptyProfile();
      profile.characters = [0, 1, 2].map(i => normalizeCharacter(Array.isArray(rp.characters) ? rp.characters[i] : null, i));
      profile.chest = normalizeChest(rp.chest);
      profile.account = normalizeAccountProfile(rp.account, account);
      account.server.pets = normalizePets(isObj(rawAccount.server?.pets) ? rawAccount.server.pets : rp.account?.pets);
      account.server.deaths = int(rawAccount.server?.deaths ?? rp.account?.deaths, 0, 100000, 0);
      account.server.bossVisualGranted = !!(rawAccount.server?.bossVisualGranted ?? rp.account?.visualGranted);
      account.profile = profile;
      // itens existentes entram no registro como grandfather
      for (const { item } of collectItems(profile)) registerItem(key, item, 'grandfather-' + parsed.kind);
      // memorial local vira memorial global + tombstone (nome reservado)
      for (const m of Array.isArray(rp.memorial) ? rp.memorial.slice(-100) : []) {
        if (!isObj(m) || !m.name) continue;
        const entry = { id: newId('memorial'), accountKey: key, accountId: account.id, name: clean(m.name, 24), classId: CLASSES[m.classId] ? m.classId : 'warrior', level: int(m.level, 1, MAX_LEVEL, 1), cause: clean(m.cause, 80) || 'morte', seconds: int(m.seconds, 0, 100_000_000, 0), at: clean(m.at, 40) || new Date().toISOString(), reservedUntil: int(m.reservedUntil, 0, Date.now() + 86400000, 0), createdAt: null, slotIndex: null, migrated: true };
        s.memorial.push(entry);
        s.tombstones.push({ ...entry, reason: 'death' });
      }
      // guild local vira guild global se o nome estiver livre e houver personagem
      const rg = rp.guild;
      if (isObj(rg) && clean(rg.name, 24).length >= 3) {
        const nameKey = clean(rg.name, 24).toLowerCase();
        const leaderChar = profile.characters.find(c => c && c.name === rg.leaderName) || profile.characters.find(Boolean);
        if (leaderChar && !Object.values(s.guilds).some(g => g.nameKey === nameKey) && !guildOfAccount(key)) {
          const gid = clean(rg.id, 80) && !s.guilds[rg.id] ? rg.id : newId('guild');
          s.guilds[gid] = { id: gid, name: clean(rg.name, 24), nameKey, emblem: GUILD_EMBLEMS.has(rg.emblem) ? rg.emblem : 'shield', leaderAccountKey: key, createdAt: int(rg.createdAt, 0, Date.now(), Date.now()), members: { [key]: { accountKey: key, accountId: account.id, login: account.login, charName: leaderChar.name, classId: leaderChar.classId, level: leaderChar.level, role: 'leader', joinedAt: Date.now() } }, invites: {} };
        } else if (leaderChar && guildOfAccount(key)) {
          // ja membro de guild global migrada de outra conta: mantem a global
        }
      }
      // anuncios proprios nao simulados viram escrow; simulados nao migram.
      // Anuncio sem item valido/want nao e anuncio do jogo e nao migra.
      const listings = isObj(rp.market) && Array.isArray(rp.market.listings) ? rp.market.listings : [];
      for (const rl of listings) {
        if (!isObj(rl) || rl.simulated || !rl.item) continue;
        const item = normalizeItem(rl.item); const want = normalizeWant(rl.want);
        if (!item || !want) continue;
        if (collectItems(profile).some(({ item: owned }) => owned.id === item.id)) continue; // item ainda na mochila: nao duplica
        registerItem(key, item, 'grandfather-' + parsed.kind);
        const lid = clean(rl.id, 80) && !s.market.listings[rl.id] ? rl.id : newId('listing');
        const sellerChar = profile.characters.find(Boolean);
        s.market.listings[lid] = { id: lid, sellerAccountKey: key, sellerAccountId: account.id, sellerName: clean(rl.ownerName || rl.sellerName, 24) || sellerChar?.name || account.login, sourceType: ['potHp', 'potMp'].includes(rl.sourceType) ? rl.sourceType : 'item', item, quantity: int(rl.quantity || item.count, 1, 100, 1), want, status: 'open', createdAt: int(rl.createdAt, 0, Date.now(), Date.now()), offers: {} };
        item.count = s.market.listings[lid].quantity;
      }
    }
    for (const key of Object.keys(s.accounts)) syncSummaries(key);
    recomputeLedger();
    return s;
  }
  function adoptParsed(parsed, text) {
    store = normalizeLoadedStore(parsed);
    storeRevision = parsed.storeRevision;
    lastBackupAt = parsed.lastBackupAt || 0;
    lastPersistedText = text;
  }

  // ----- banco externo (Upstash Redis REST) com retry ----------------------
  // Sem segredo no codigo: URL/token vem de variavel de ambiente no host.
  // Falha transitoria (rede, 429, 5xx) retenta ate retryAttempts com espera
  // crescente; erro permanente (4xx) falha na hora.
  async function externalCommand(command) {
    let lastErr;
    for (let attempt = 1; attempt <= retryAttempts; attempt++) {
      try {
        const res = await fetchImpl(externalUrl, {
          method: 'POST',
          headers: { authorization: 'Bearer ' + externalToken, 'content-type': 'application/json' },
          body: JSON.stringify(command),
          signal: typeof AbortSignal !== 'undefined' && AbortSignal.timeout ? AbortSignal.timeout(15000) : undefined,
        });
        if (!res.ok) {
          const err = new Error('banco externo respondeu ' + res.status);
          err.status = res.status;
          throw err;
        }
        const data = await res.json();
        if (data && data.error) throw new Error('banco externo recusou o comando');
        return data ? data.result : null;
      } catch (err) {
        lastErr = err;
        const retryable = !err.status || err.status === 429 || err.status >= 500;
        if (!retryable || attempt === retryAttempts) throw err;
        await sleep(retryDelayMs * attempt);
      }
    }
    throw lastErr;
  }
  const externalGet = key => externalCommand(['GET', key]);
  const backupKey = slot => externalKeyName + ':backup:' + slot;
  const localBackupFile = slot => dataFile + '.backup-' + slot + '.json';

  function serializeStore(nextRevision, nextLastBackupAt) {
    const envelope = {
      version: 2, // compat: servidor de sistemas antigo le o mesmo arquivo
      schemaVersion: STORE_SCHEMA_VERSION,
      storeRevision: nextRevision,
      updatedAt: Date.now(),
      lastBackupAt: nextLastBackupAt,
      checksum: storeChecksum(storePayloadOf(store, nextRevision)),
      accounts: store.accounts, guilds: store.guilds, market: store.market,
      memorial: store.memorial, tombstones: store.tombstones, items: store.items,
      stackTotals: store.stackTotals, pendingDrops: store.pendingDrops, boss: store.boss,
    };
    return JSON.stringify(envelope, null, 2);
  }
  function writeLocalAtomic(file, text) {
    fs.mkdirSync(path.dirname(file), { recursive: true });
    const tmp = file + '.tmp-' + process.pid + '-' + crypto.randomBytes(4).toString('hex');
    const fd = fs.openSync(tmp, 'w');
    try { fs.writeFileSync(fd, text); fs.fsyncSync(fd); } finally { fs.closeSync(fd); }
    fs.renameSync(tmp, file);
    try { const dirFd = fs.openSync(path.dirname(file), 'r'); try { fs.fsyncSync(dirFd); } finally { fs.closeSync(dirFd); } } catch { /* fsync de diretorio e melhor esforco */ }
  }
  // Grava com compare-and-set: so substitui se o banco ainda tiver exatamente
  // o texto que esta instancia leu. Outra instancia gravando no meio gera
  // conflito explicito (e adota a versao fresca legivel), nunca sobrescrita
  // silenciosa. Backup rotativo (7 slots) guarda o texto anterior, no mesmo
  // passo atomico no externo; skipBackup evita gravar texto corrompido por
  // cima de backup bom numa restauracao.
  async function persistStore({ forceBackup = false, skipBackup = false } = {}) {
    if (storageError) throw storageError;
    const now = Date.now();
    const backupDue = !skipBackup && !!lastPersistedText && (forceBackup || now - lastBackupAt >= backupIntervalMs);
    const nextRevision = storeRevision + 1;
    const nextLastBackupAt = backupDue ? now : lastBackupAt;
    const text = serializeStore(nextRevision, nextLastBackupAt);
    const slot = (nextRevision % BACKUP_SLOTS) + 1;
    const conflict = currentText => {
      if (currentText) { try { adoptParsed(parseStoreText(currentText), currentText); } catch { /* mantem estado local */ } }
      const err = new Error('banco foi atualizado por outra instancia');
      err.code = 'STORE_CONFLICT';
      return err;
    };
    if (storageMode === 'external') {
      const script = [
        "local current = redis.call('GET', KEYS[1])",
        "if ARGV[1] == '' then if current then return {0, current} end",
        "elseif current ~= ARGV[1] then return {0, current or ''} end",
        "if ARGV[3] ~= '' then redis.call('SET', KEYS[2], ARGV[3]) end",
        "redis.call('SET', KEYS[1], ARGV[2])",
        'return {1, ARGV[2]}',
      ].join('\n');
      const result = await externalCommand(['EVAL', script, '2', externalKeyName, backupKey(slot),
        lastPersistedText || '', text, backupDue ? lastPersistedText : '']);
      if (!Array.isArray(result) || Number(result[0]) !== 1) {
        throw conflict(Array.isArray(result) && result[1] ? String(result[1]) : null);
      }
    } else {
      const currentText = fs.existsSync(dataFile) ? fs.readFileSync(dataFile, 'utf8') : null;
      if ((lastPersistedText === null && currentText !== null) || (lastPersistedText !== null && currentText !== lastPersistedText)) {
        throw conflict(currentText);
      }
      if (backupDue) writeLocalAtomic(localBackupFile(slot), lastPersistedText);
      writeLocalAtomic(dataFile, text);
    }
    storeRevision = nextRevision;
    lastBackupAt = nextLastBackupAt;
    lastPersistedText = text;
    return { storeRevision, savedAt: now, backupWritten: backupDue };
  }
  let saveQueue = Promise.resolve();
  function saveStore(opts) {
    const run = async () => { await ready; return persistStore(opts); };
    saveQueue = saveQueue.then(run, run);
    return saveQueue;
  }
  const saveSoon = () => { saveStore().catch(e => console.error('Falha ao salvar store:', e && e.message ? e.message : e)); };
  // Fila de mutacao: checar + alterar + gravar + desfazer sem corrida dentro
  // desta instancia (registro, perfil, guild, mercado, admin import/backup).
  let mutationQueue = Promise.resolve();
  function withMutation(fn) {
    const run = async () => { await ready; return fn(); };
    mutationQueue = mutationQueue.then(run, run);
    return mutationQueue;
  }
  // Transacao: muta na fila, salva com CAS; recusa/falha volta o snapshot;
  // conflito entre instancias adota a versao fresca e devolve 409 explicito.
  function commit(mutator) {
    return withMutation(async () => {
      const snapshot = clone(store);
      const snapshotText = lastPersistedText;
      let result;
      try { result = mutator(); } catch (err) { store = snapshot; throw err; }
      if (result && result.ok === false) { store = snapshot; return result; }
      try { await saveStore(); } catch (err) {
        if (err && err.code === 'STORE_CONFLICT') {
          if (lastPersistedText === snapshotText) store = snapshot; // fresca ilegivel: nao adota
          return { ok: false, conflict: true, status: 409, reason: 'Banco foi atualizado por outra instancia. Recarregando a versao salva.' };
        }
        store = snapshot;
        return { ok: false, reason: 'Não consegui salvar no banco de contas. Tente de novo.', status: 503 };
      }
      return result;
    });
  }

  async function readBackupCandidates() {
    const candidates = [];
    for (let slot = 1; slot <= BACKUP_SLOTS; slot++) {
      try {
        const text = storageMode === 'external'
          ? await externalGet(backupKey(slot))
          : (fs.existsSync(localBackupFile(slot)) ? fs.readFileSync(localBackupFile(slot), 'utf8') : null);
        if (!text) continue;
        candidates.push({ slot, text: String(text), parsed: parseStoreText(String(text)) });
      } catch { /* backup corrompido e ignorado; os outros slots ainda servem */ }
    }
    return candidates.sort((a, b) =>
      (b.parsed.storeRevision - a.parsed.storeRevision) ||
      ((b.parsed.lastBackupAt || b.parsed.raw.updatedAt || 0) - (a.parsed.lastBackupAt || a.parsed.raw.updatedAt || 0)));
  }
  const ready = (async () => {
    try {
      let mainText = null;
      if (storageMode === 'external') {
        const result = await externalGet(externalKeyName);
        mainText = result === null || result === undefined ? null : String(result);
      } else if (fs.existsSync(dataFile)) {
        mainText = fs.readFileSync(dataFile, 'utf8');
      }
      if (mainText !== null) {
        let parsed = null;
        try {
          parsed = parseStoreText(mainText);
          adoptParsed(parsed, mainText);
        } catch (mainErr) {
          const backups = await readBackupCandidates();
          if (!backups.length) throw mainErr; // sem backup valido: bloqueia 503, nunca base vazia
          adoptParsed(backups[0].parsed, mainText); // CAS espera o texto corrompido atual
          storageRecovered = true;
          storageMigrated = !!backups[0].parsed.migrated;
          console.error('Banco principal ilegivel; restaurando backup valido mais recente.');
          try { await persistStore({ skipBackup: true }); }
          catch (err) { if (!err || err.code !== 'STORE_CONFLICT') throw err; }
          return true;
        }
        if (parsed.migrated) {
          storageMigrated = true;
          try {
            await persistStore({ forceBackup: true }); // backup do texto original antes do envelope novo
            console.log('Banco de contas migrado para o envelope v2 unico, com backup do formato anterior.');
          } catch (err) { if (!err || err.code !== 'STORE_CONFLICT') throw err; }
        }
        return true;
      }
      const backups = await readBackupCandidates();
      if (backups.length) {
        adoptParsed(backups[0].parsed, null);
        storageRecovered = true;
        storageMigrated = !!backups[0].parsed.migrated;
        console.error('Banco principal ausente; restaurando backup valido mais recente.');
        try { await persistStore({ skipBackup: true }); }
        catch (err) { if (!err || err.code !== 'STORE_CONFLICT') throw err; }
      }
      // sem principal e sem backup: base nova legitima (primeira execucao)
    } catch (err) {
      storageError = err;
      console.error('Falha ao carregar contas do banco:', err && err.message ? err.message : 'erro desconhecido');
    }
    return !storageError;
  })();

  const sessions = new Map(); // hash do token -> { accountKey, createdAt, expiresAt }
  const tokenHash = token => crypto.createHash('sha256').update(String(token || '')).digest('hex');
  function createSession(accountKey) {
    const token = crypto.randomBytes(32).toString('hex');
    const now = Date.now();
    if (sessions.size > 10000) for (const [k, s] of sessions) if (s.expiresAt && s.expiresAt < now) sessions.delete(k);
    sessions.set(tokenHash(token), { accountKey, createdAt: now, expiresAt: now + sessionTtlMs });
    return token;
  }
  function accountKeyFromToken(token) {
    const key = tokenHash(token);
    const s = sessions.get(key);
    if (!s) return null;
    if (s.expiresAt && s.expiresAt < Date.now()) { sessions.delete(key); return null; }
    return store.accounts[s.accountKey] ? s.accountKey : null;
  }
  function isAdmin(req) {
    if (adminToken.length < 32) return false; // sem token forte no host, admin nao existe
    const given = String(req.headers['x-admin-token'] || req.headers.authorization || '').replace(/^Bearer\s+/i, '');
    const a = crypto.createHash('sha256').update(given).digest();
    const b = crypto.createHash('sha256').update(adminToken).digest();
    return crypto.timingSafeEqual(a, b);
  }
  function authPayload(accountKey, token) {
    const account = store.accounts[accountKey];
    return { ok: true, token, user: { id: account.id, login: account.login }, profile: publicProfile(accountKey), revision: account.revision || 0, protocol: 2, capabilities: CAPABILITIES };
  }


  function send(c, msg) { if (c && c.socket && !c.socket.destroyed) { try { c.socket.write(encodeFrame(JSON.stringify(msg))); } catch { /* socket morto */ } } }
  function broadcast(msg, exceptId = null) { for (const c of clients.values()) if (c.id !== exceptId && c.player) send(c, msg); }
  function notifyProfile(accountKey, reason) {
    const account = store.accounts[accountKey]; if (!account) return;
    const msg = { type: 'profileSaved', revision: account.revision || 0, reason, profile: publicProfile(accountKey) };
    for (const c of clients.values()) if (c.accountKey === accountKey) send(c, msg);
  }
  function bumpRevision(accountKey, reason, notify = true) {
    const account = store.accounts[accountKey]; if (!account) return;
    account.revision = (account.revision || 0) + 1;
    account.updatedAt = Date.now();
    syncSummaries(accountKey);
    if (notify) notifyProfile(accountKey, reason);
  }

  // ---------- Reconciliacao de perfil (PUT /api/profile) ----------
  // O cliente propoe; o servidor dispoe. Progressao/itens so sobem com credito
  // do servidor (combate, drop, mercado, guild). O resto e corrigido e
  // devolvido em `corrections`, sem apagar salvamento legitimo.
  function aggregateItems(profile) {
    const byStack = {}, byKind = {}, ids = new Map();
    for (const { item } of collectItems(profile)) {
      ids.set(item.id, item);
      byKind[item.kind] = (byKind[item.kind] || 0) + (item.stackable ? item.count || 1 : 1);
      if (item.stackable) { const k = stackKeyOf(item); byStack[k] = (byStack[k] || 0) + (item.count || 1); }
    }
    return { byStack, byKind, ids };
  }
  function nameReservedByOther(name, accountKey) {
    const now = Date.now(), key = name.toLowerCase();
    return store.tombstones.some(t => t.name.toLowerCase() === key && t.reservedUntil > now && t.accountKey !== accountKey);
  }
  function deliverToAccount(accountKey, item, quantity, preferredSlot = null) {
    // Entrega item/poção: mochila do personagem preferido, senao bau. Sem moeda.
    const account = store.accounts[accountKey]; if (!account) return false;
    const profile = account.profile;
    if (item === 'potHp' || item === 'potMp') {
      const char = (preferredSlot !== null && profile.characters[preferredSlot]) || profile.characters.find(Boolean);
      if (!char) return false;
      char[item] = (char[item] || 0) + quantity;
      return true;
    }
    const copy = clone(item); copy.count = quantity;
    const tryList = (list, cap) => {
      if (copy.stackable) {
        let remaining = quantity;
        for (const ex of list) if (stackKeyOf(ex) === stackKeyOf(copy) && (ex.count || 1) < 100) { const add = Math.min(100 - (ex.count || 1), remaining); ex.count = (ex.count || 1) + add; remaining -= add; if (!remaining) return true; }
        while (remaining > 0) { if (list.length >= cap) return false; const chunk = Math.min(100, remaining); list.push({ ...clone(copy), id: remaining === quantity ? copy.id : newId('item'), count: chunk }); remaining -= chunk; }
        return true;
      }
      if (list.length >= cap) return false;
      list.push(copy); return true;
    };
    const char = (preferredSlot !== null && profile.characters[preferredSlot]) || null;
    const snapshot = clone(profile);
    if (char && tryList(char.inventory, INVENTORY_CAP)) { registerItem(accountKey, copy, 'deliver', { transfer: true }); return true; }
    account.profile = snapshot;
    if (tryList(account.profile.chest.items, account.profile.chest.capacity)) { registerItem(accountKey, copy, 'deliver', { transfer: true }); return true; }
    account.profile = snapshot;
    return false;
  }
  function reconcileProfile(accountKey, incomingRaw) {
    const account = store.accounts[accountKey];
    const stored = clone(account.profile);
    const corrections = [];
    const corr = msg => corrections.push(msg);
    const incoming = {
      characters: [0, 1, 2].map(i => normalizeCharacter(Array.isArray(incomingRaw.characters) ? incomingRaw.characters[i] : null, i)),
      chest: normalizeChest(incomingRaw.chest),
    };
    // --- imports do cliente antigo: guild/mercado locais viram estado global ---
    const rawListings = isObj(incomingRaw.market) && Array.isArray(incomingRaw.market.listings) ? incomingRaw.market.listings : null;
    if (rawListings) {
      const incomingIds = new Set(rawListings.map(l => l && l.id));
      const incomingItemIds = new Set(collectItems(incoming).map(({ item }) => item.id));
      // anuncio novo: item saiu da mochila e esta registrado nesta conta
      for (const rl of rawListings) {
        if (!isObj(rl) || rl.simulated || !rl.item || store.market.listings[rl.id]) continue;
        const item = normalizeItem(rl.item), want = normalizeWant(rl.want);
        if (!item || !want || incomingItemIds.has(item.id)) continue;
        const reg = store.items[item.id];
        if (!reg || reg.owner !== accountKey) continue;
        if (Object.values(store.market.listings).some(l => l.item?.id === item.id && l.status === 'open')) continue;
        const sellerChar = stored.characters.find(Boolean);
        const lid = clean(rl.id, 80) || newId('listing');
        store.market.listings[lid] = { id: lid, sellerAccountKey: accountKey, sellerAccountId: account.id, sellerName: sellerChar?.name || account.login, sourceType: ['potHp', 'potMp'].includes(rl.sourceType) ? rl.sourceType : 'item', item, quantity: int(rl.quantity || item.count, 1, 100, 1), want, status: 'open', createdAt: Date.now(), offers: {} };
        item.count = store.market.listings[lid].quantity;
        corr('anuncio local importado para o mercado global: ' + item.name);
      }
      // cancelamento/troca: anuncio sumiu da lista do cliente e o item voltou
      for (const listing of Object.values(store.market.listings)) {
        if (listing.status !== 'open' || incomingIds.has(listing.id)) continue;
        const itemBack = listing.item && incomingItemIds.has(listing.item.id);
        const potionBack = (listing.sourceType === 'potHp' || listing.sourceType === 'potMp');
        if (listing.sellerAccountKey === accountKey && (itemBack || potionBack)) {
          listing.status = 'cancelled'; delete store.market.listings[listing.id];
          corr('anuncio cancelado importado: ' + (listing.item?.name || listing.sourceType));
        } else if (listing.sellerAccountKey !== accountKey && itemBack) {
          // troca aceita no cliente antigo: exige pagamento que sumiu da mochila
          const before = aggregateItems(stored), after = aggregateItems(incoming);
          const want = listing.want;
          let paid = 0; const paymentItems = [];
          if (want.kind === 'potion') {
            const beforePot = stored.characters.reduce((s, c) => s + (c ? c[want.value] || 0 : 0), 0);
            const afterPot = incoming.characters.reduce((s, c) => s + (c ? c[want.value] || 0 : 0), 0);
            paid = beforePot - afterPot;
            if (paid >= want.quantity) deliverToAccount(listing.sellerAccountKey, want.value, want.quantity);
          } else {
            for (const [id, item] of before.ids) {
              if (!itemMatchesWant(item, want)) continue;
              const afterItem = after.ids.get(id);
              const gone = (item.stackable ? item.count || 1 : 1) - (afterItem ? (afterItem.stackable ? afterItem.count || 1 : 1) : 0);
              if (gone > 0) { paid += gone; paymentItems.push({ item, quantity: gone }); }
            }
            if (paid >= want.quantity) for (const p of paymentItems) { const copy = clone(p.item); copy.count = p.quantity; registerItem(listing.sellerAccountKey, copy); deliverToAccount(listing.sellerAccountKey, copy, p.quantity); }
          }
          if (paid >= want.quantity) {
            registerItem(accountKey, listing.item, 'market-trade-import', { transfer: true });
            delete store.market.listings[listing.id];
            corr('troca importada do mercado: ' + listing.item.name);
          }
        }
      }
    }
    const rawGuild = incomingRaw.guild;
    if (isObj(rawGuild) && clean(rawGuild.name, 24).length >= 3 && !guildOfAccount(accountKey)) {
      const result = guildCreate(accountKey, rawGuild.name, rawGuild.emblem, stored.characters.find(c => c && c.name === rawGuild.leaderName)?.slotIndex ?? null, { silent: true });
      if (result.ok) corr('guild local importada para o servidor: ' + result.guild.name);
    } else if (rawGuild === null && guildOfAccount(accountKey) && incomingRaw.__guildIntentional !== false && stored.guild) {
      // cliente antigo saiu/dissolveu localmente; so importa com revisao atual
      // (a checagem de baseRevision ja passou antes de chegar aqui)
      const g = guildOfAccount(accountKey);
      if (g.leaderAccountKey === accountKey && Object.keys(g.members).length > 1) corr('lider nao sai sem transferir: guild mantida no servidor');
      else { guildLeave(accountKey, { silent: true }); corr('saida de guild importada do cliente'); }
    }

    // --- diferencas de consumo (explicam transformacoes legitimas) ---
    const beforeAgg = aggregateItems(stored), afterAgg = aggregateItems(incoming);
    const consumedKind = kind => Math.max(0, (beforeAgg.byKind[kind] || 0) - (afterAgg.byKind[kind] || 0));
    const consumedStack = key => Math.max(0, (beforeAgg.byStack[key] || 0) - (afterAgg.byStack[key] || 0));
    const gainedStack = key => Math.max(0, (afterAgg.byStack[key] || 0) - (beforeAgg.byStack[key] || 0));

    // --- personagens ---
    const elapsedSec = Math.max(0, (Date.now() - (account.updatedAt || Date.now())) / 1000);
    for (let slot = 0; slot < 3; slot++) {
      const old = stored.characters[slot], inc = incoming.characters[slot];
      if (old && !inc) {
        // exclusao voluntaria pelo cliente: tombstone impede ressuscitar igual
        store.tombstones.push({ id: newId('tombstone'), accountKey, accountId: account.id, name: old.name, classId: old.classId, level: old.level, cause: 'excluido pelo jogador', seconds: old.playSeconds || 0, at: new Date().toISOString(), reservedUntil: Date.now() + 2 * 60 * 60 * 1000, createdAt: old.createdAt, slotIndex: slot, reason: 'deleted' });
        corr(`personagem do slot ${slot} excluido; itens dele foram destruidos`);
        continue;
      }
      if (!inc) continue;
      if (!old) {
        const fresh = inc.level === 1 && inc.xp === 0 && inc.kills === 0 && inc.potHp === 0 && inc.potMp === 0 && inc.inventory.length === 0 && Object.keys(inc.equipment).length === 0 && ATTRS.every(k => inc.attrs[k] === 5);
        const tomb = store.tombstones.find(t => t.createdAt && t.createdAt === inc.createdAt && t.accountKey === accountKey);
        if (tomb) { incoming.characters[slot] = null; corr(`personagem morto/excluido nao ressuscita (slot ${slot})`); continue; }
        if (nameReservedByOther(inc.name, accountKey)) { incoming.characters[slot] = null; corr(`nome ${inc.name} reservado por 2h apos morte de outro jogador`); continue; }
        if (!fresh) {
          corr(`personagem novo no slot ${slot} resetado para nivel 1: progressao so com credito do servidor`);
          const d = derived({ ...inc, level: 1, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), equipment: {} });
          incoming.characters[slot] = { ...inc, level: 1, xp: 0, kills: 0, potHp: 0, potMp: 0, inventory: [], equipment: {}, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), points: 5, hp: d.maxHp, mana: d.maxMana, x: CITY_CENTER.x, y: CITY_CENTER.y + 180, bestiary: {}, stats: { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, deaths: 0 } };
        }
        continue;
      }
      // identidade imutavel
      if (inc.name !== old.name || inc.classId !== old.classId || inc.createdAt !== old.createdAt) {
        corr(`identidade do slot ${slot} restaurada (${old.name}/${old.classId})`);
        inc.name = old.name; inc.classId = old.classId; inc.createdAt = old.createdAt; inc.accelerated = old.accelerated;
      }
      // progressao: servidor manda
      if (inc.level !== old.level || inc.xp > old.xp) corr(`nivel/XP do slot ${slot} limitados ao credito do servidor (Nv ${old.level})`);
      inc.level = old.level; inc.xp = Math.min(inc.xp, old.xp);
      if (inc.kills > old.kills) { inc.kills = old.kills; corr(`abates do slot ${slot} limitados ao servidor`); }
      for (const k of ['elites', 'bossKills', 'rareItems']) if (inc.stats[k] > old.stats[k]) inc.stats[k] = old.stats[k];
      for (const [type, b] of Object.entries(inc.bestiary)) {
        const ob = old.bestiary?.[type] || { seen: 0, kills: 0 };
        b.kills = Math.min(b.kills, ob.kills); b.seen = Math.min(b.seen, Math.max(ob.seen, ob.kills));
      }
      // atributos: gastar pontos e livre; diminuir exige pergaminho de reset
      const attrDecreased = ATTRS.some(k => inc.attrs[k] < old.attrs[k]);
      if (attrDecreased && consumedKind('reset') < 1) { inc.attrs = clone(old.attrs); corr(`atributos do slot ${slot} restaurados: redistribuir exige Pergaminho de Reset`); }
      // orcamento pelo nivel do servidor (nao pelo nivel que o cliente alegou)
      let attrSum = ATTRS.reduce((s, k) => s + inc.attrs[k], 0);
      const budget = attrBudget(inc.level);
      if (attrSum > budget) {
        corr(`atributos do slot ${slot} limitados ao orcamento do nivel ${inc.level}`);
        while (attrSum > budget) { const k = ATTRS.reduce((a, b) => inc.attrs[a] >= inc.attrs[b] ? a : b); if (inc.attrs[k] <= 5) break; inc.attrs[k]--; attrSum--; }
      }
      inc.points = Math.max(0, budget - attrSum);
      // pocoes: so diminuem sem credito do servidor
      if (inc.potHp > old.potHp || inc.potMp > old.potMp) corr(`pocoes do slot ${slot} limitadas ao servidor`);
      inc.potHp = Math.min(inc.potHp, old.potHp); inc.potMp = Math.min(inc.potMp, old.potMp);
      // hp/mana/posicao: online manda o servidor; offline, regen plausivel
      const online = [...clients.values()].find(c => c.accountKey === accountKey && c.slotIndex === slot && c.player);
      const d = derived(inc);
      if (online) {
        inc.hp = online.player.hp; inc.mana = online.player.mana; inc.x = online.player.x; inc.y = online.player.y;
      } else {
        const hpCap = Math.min(d.maxHp, old.hp + d.maxHp * 0.007 * 5 * elapsedSec + (old.potHp - inc.potHp) * d.maxHp * 0.32 + (consumedKind('food') > 0 ? d.maxHp * 0.55 : 0));
        const manaCap = Math.min(d.maxMana, old.mana + d.maxMana * 0.018 * 5 * elapsedSec + (old.potMp - inc.potMp) * d.maxMana * 0.4);
        if (inc.hp > hpCap) { inc.hp = Math.max(1, hpCap); corr(`HP do slot ${slot} limitado a regeneracao plausivel`); }
        if (inc.mana > manaCap) inc.mana = manaCap;
        if (!isWalkable(inc.x, inc.y, 12)) { inc.x = CITY_CENTER.x; inc.y = CITY_CENTER.y + 180; }
      }
      inc.hp = clamp(inc.hp, 1, d.maxHp); inc.mana = clamp(inc.mana, 0, d.maxMana);
      if (inc.playSeconds > (old.playSeconds || 0) + elapsedSec + 120) inc.playSeconds = Math.round((old.playSeconds || 0) + elapsedSec + 120);
    }

    // --- bau: capacidade so cresce com expansao consumida ---
    const oldCap = stored.chest.capacity;
    if (incoming.chest.capacity > oldCap + consumedKind('chest_expansion')) {
      incoming.chest.capacity = oldCap + consumedKind('chest_expansion');
      corr('capacidade do bau limitada: expansao exige item de drop consumido');
    }
    if (incoming.chest.items.length > incoming.chest.capacity) { incoming.chest.items = incoming.chest.items.slice(0, incoming.chest.capacity); corr('bau acima da capacidade: excedente removido'); }

    // --- itens: registro, duplicados, nucleo imutavel, stacks ---
    const escrowQtyByStack = {};
    for (const { item, owner } of escrowItems()) if (owner === accountKey && item.stackable) { const k = stackKeyOf(item); escrowQtyByStack[k] = (escrowQtyByStack[k] || 0) + (item.count || 1); }
    const explainedGain = {};
    for (const gem of GEM_TYPES) for (let lv = 2; lv <= 10; lv++) {
      const gain = gainedStack(`gem:${gem}:${lv}`);
      if (gain > 0) explainedGain[`gem:${gem}:${lv}`] = Math.min(gain, Math.floor(consumedStack(`gem:${gem}:${lv - 1}`) / 3));
    }
    const seenIds = new Set();
    const stackUsed = {};
    const validateList = (list, where) => list.filter(item => {
      if (!item.stackable) {
        if (seenIds.has(item.id)) { corr(`item duplicado removido: ${item.name}`); return false; }
        seenIds.add(item.id);
        const reg = store.items[item.id];
        if (!reg || reg.owner !== accountKey) { corr(`item nao registrado pelo servidor removido: ${item.name}`); return false; }
        // nucleo imutavel; fortify/sockets/locked podem mudar com material
        const core = reg.core, oldItem = beforeAgg.ids.get(item.id);
        Object.assign(item, { kind: core.kind, name: core.name, rarity: core.rarity, level: core.level });
        if (item.kind === 'equipment') {
          Object.assign(item, { slot: core.slot, classReq: core.classReq, perfect: core.perfect, damage: core.damage, defense: core.defense, hp: core.hp, mana: core.mana, main: core.main, crit: core.crit });
          const oldFortify = oldItem?.fortify || 0;
          if (item.fortify > oldFortify) {
            const steps = item.fortify - oldFortify;
            const materials = consumedKind('material_tear') + consumedKind('material_sun');
            if (steps > materials) { item.fortify = oldFortify + materials; corr(`fortificacao de ${item.name} limitada ao material consumido`); }
          }
          const sockCap = core.socketCap ?? (item.sockets || []).length;
          item.sockets = (item.sockets || []).slice(0, sockCap);
          while (item.sockets.length < sockCap) item.sockets.push(null);
          item.sockets = item.sockets.map((g, i) => {
            const oldGem = oldItem?.sockets?.[i] || null;
            if (g && (!oldGem || oldGem.gem !== g.gem || oldGem.gemLevel !== g.gemLevel)) {
              if (consumedStack(`gem:${g.gem}:${g.gemLevel}`) < 1) { corr(`gema sem origem removida do socket de ${item.name}`); return oldGem; }
            }
            return g;
          });
        }
        return true;
      }
      // stackavel: teto pelo ledger da conta (perfil + escrow + drops)
      const key = stackKeyOf(item);
      const ledgerTotal = (store.stackTotals[accountKey]?.[key] || 0) + (explainedGain[key] || 0);
      const allowedInProfile = Math.max(0, ledgerTotal - (escrowQtyByStack[key] || 0));
      const used = stackUsed[key] || 0;
      if (used >= allowedInProfile) { corr(`stack acima do registrado removido: ${item.name}`); return false; }
      if (used + (item.count || 1) > allowedInProfile) { item.count = allowedInProfile - used; corr(`stack limitado ao registrado: ${item.name} x${item.count}`); }
      stackUsed[key] = used + (item.count || 1);
      if (!store.items[item.id] || store.items[item.id].owner !== accountKey) registerItem(accountKey, item, 'stack-split');
      return true;
    });
    for (const char of incoming.characters) {
      if (!char) continue;
      char.inventory = validateList(char.inventory, 'inventory').slice(0, INVENTORY_CAP);
      for (const slot of Object.keys(char.equipment)) {
        const kept = validateList([char.equipment[slot]], 'equipment');
        if (!kept.length) delete char.equipment[slot]; else char.equipment[slot] = kept[0];
      }
    }
    incoming.chest.items = validateList(incoming.chest.items, 'chest');

    // --- conta: conquistas cosmeticas entram; pets/mortes sao do servidor ---
    const accProfile = normalizeAccountProfile(incomingRaw.account, account);
    const mergedAchievements = { ...(stored.account?.achievements || {}), ...accProfile.achievements };
    const incomingPets = normalizePets(incomingRaw.account?.pets);
    if (incomingPets.active && account.server.pets.unlocked[incomingPets.active]) { account.server.pets.active = incomingPets.active; account.server.pets.recalled = false; }
    else if (incomingPets.recalled) { account.server.pets.active = null; account.server.pets.recalled = true; }

    account.profile = { characters: incoming.characters, chest: incoming.chest, market: stored.market, guild: stored.guild, account: { ...(stored.account || {}), achievements: mergedAchievements }, memorial: stored.memorial };
    syncSummaries(accountKey);
    recomputeLedger();
    return { profile: publicProfile(accountKey), corrections };
  }

  // ---------- Guild entre contas ----------
  function memberInfo(accountKey, slotIndex = null) {
    const account = store.accounts[accountKey];
    const char = (slotIndex !== null && account.profile.characters[slotIndex]) || account.profile.characters.find(Boolean);
    return char ? { accountKey, accountId: account.id, login: account.login, charName: char.name, classId: char.classId, level: char.level } : null;
  }
  function guildCreate(accountKey, name, emblem, slotIndex = null, opts = {}) {
    if (guildOfAccount(accountKey)) return { ok: false, reason: 'Você já está em uma guild. Saia dela antes de criar outra.' };
    const cleanName = clean(name, 24);
    if (cleanName.length < 3) return { ok: false, reason: 'Nome da guild precisa de 3 a 24 letras.' };
    if (Object.values(store.guilds).some(g => g.nameKey === cleanName.toLowerCase())) return { ok: false, reason: 'Já existe uma guild com esse nome.' };
    const info = memberInfo(accountKey, slotIndex);
    if (!info) return { ok: false, reason: 'Crie um personagem antes de fundar uma guild.' };
    const gid = newId('guild');
    store.guilds[gid] = { id: gid, name: cleanName, nameKey: cleanName.toLowerCase(), emblem: GUILD_EMBLEMS.has(emblem) ? emblem : 'shield', leaderAccountKey: accountKey, createdAt: Date.now(), members: { [accountKey]: { ...info, role: 'leader', joinedAt: Date.now() } }, invites: {} };
    if (!opts.silent) bumpRevision(accountKey, 'guild');
    return { ok: true, guild: guildSummary(store.guilds[gid]), guildId: gid };
  }
  function guildInvite(accountKey, targetAccountKey) {
    const guild = guildOfAccount(accountKey);
    if (!guild) return { ok: false, reason: 'Você não está em uma guild.' };
    const me = guild.members[accountKey];
    if (!['leader', 'officer'].includes(me.role)) return { ok: false, reason: 'Só líder e oficiais convidam.' };
    if (!store.accounts[targetAccountKey]) return { ok: false, reason: 'Conta não encontrada.' };
    if (guildOfAccount(targetAccountKey)) return { ok: false, reason: 'Esse jogador já está em uma guild.' };
    if (Object.values(guild.invites).some(i => i.toAccountKey === targetAccountKey && i.expiresAt > Date.now())) return { ok: false, reason: 'Convite já pendente para esse jogador.' };
    const invite = { id: newId('ginvite'), guildId: guild.id, fromAccountKey: accountKey, toAccountKey: targetAccountKey, createdAt: Date.now(), expiresAt: Date.now() + 7 * 24 * 60 * 60 * 1000 };
    guild.invites[invite.id] = invite;
    return { ok: true, invite: { id: invite.id, guildId: guild.id, guildName: guild.name, fromName: me.charName, expiresAt: invite.expiresAt }, targetAccountKey };
  }
  function guildRespond(accountKey, inviteId, accept, slotIndex = null) {
    const guild = Object.values(store.guilds).find(g => g.invites[inviteId]);
    const invite = guild?.invites[inviteId];
    if (!invite || invite.toAccountKey !== accountKey || invite.expiresAt < Date.now()) return { ok: false, reason: 'Convite de guild expirado ou inválido.' };
    delete guild.invites[inviteId];
    if (!accept) return { ok: true, accepted: false, guild: guildSummary(guild) };
    if (guildOfAccount(accountKey)) return { ok: false, reason: 'Você já está em uma guild.' };
    const info = memberInfo(accountKey, slotIndex);
    if (!info) return { ok: false, reason: 'Crie um personagem antes de entrar na guild.' };
    guild.members[accountKey] = { ...info, role: 'member', joinedAt: Date.now() };
    bumpRevision(accountKey, 'guild');
    for (const key of Object.keys(guild.members)) if (key !== accountKey) bumpRevision(key, 'guild');
    return { ok: true, accepted: true, guild: guildSummary(guild) };
  }
  function guildLeave(accountKey, opts = {}) {
    const guild = guildOfAccount(accountKey);
    if (!guild) return { ok: false, reason: 'Você não está em uma guild.' };
    const members = Object.keys(guild.members);
    if (guild.leaderAccountKey === accountKey && members.length > 1) return { ok: false, reason: 'Líder não sai com membros: transfira a liderança ou dissolva a guild.' };
    delete guild.members[accountKey];
    if (Object.keys(guild.members).length === 0) delete store.guilds[guild.id];
    if (!opts.silent) { bumpRevision(accountKey, 'guild'); for (const key of Object.keys(guild.members)) bumpRevision(key, 'guild'); }
    return { ok: true, dissolved: !store.guilds[guild.id] };
  }
  function guildSetRole(accountKey, targetAccountKey, role) {
    const guild = guildOfAccount(accountKey);
    if (!guild || guild.leaderAccountKey !== accountKey) return { ok: false, reason: 'Só o líder promove e rebaixa.' };
    const target = guild.members[targetAccountKey];
    if (!target || targetAccountKey === accountKey) return { ok: false, reason: 'Membro inválido.' };
    if (!['officer', 'member'].includes(role)) return { ok: false, reason: 'Cargo inválido: officer ou member.' };
    target.role = role;
    for (const key of Object.keys(guild.members)) bumpRevision(key, 'guild');
    return { ok: true, guild: guildSummary(guild) };
  }
  function guildKick(accountKey, targetAccountKey) {
    const guild = guildOfAccount(accountKey);
    if (!guild) return { ok: false, reason: 'Você não está em uma guild.' };
    const me = guild.members[accountKey], target = guild.members[targetAccountKey];
    if (!target || targetAccountKey === accountKey) return { ok: false, reason: 'Membro inválido.' };
    if (me.role === 'member') return { ok: false, reason: 'Membro comum não expulsa.' };
    if (me.role === 'officer' && target.role !== 'member') return { ok: false, reason: 'Oficial só expulsa membro comum.' };
    delete guild.members[targetAccountKey];
    bumpRevision(targetAccountKey, 'guild');
    for (const key of Object.keys(guild.members)) bumpRevision(key, 'guild');
    return { ok: true, guild: guildSummary(guild), kickedAccountKey: targetAccountKey };
  }
  function guildTransfer(accountKey, targetAccountKey) {
    const guild = guildOfAccount(accountKey);
    if (!guild || guild.leaderAccountKey !== accountKey) return { ok: false, reason: 'Só o líder transfere a liderança.' };
    const target = guild.members[targetAccountKey];
    if (!target || targetAccountKey === accountKey) return { ok: false, reason: 'Membro inválido.' };
    guild.members[accountKey].role = 'officer';
    target.role = 'leader';
    guild.leaderAccountKey = targetAccountKey;
    for (const key of Object.keys(guild.members)) bumpRevision(key, 'guild');
    return { ok: true, guild: guildSummary(guild) };
  }
  function guildDissolve(accountKey) {
    const guild = guildOfAccount(accountKey);
    if (!guild || guild.leaderAccountKey !== accountKey) return { ok: false, reason: 'Só o líder dissolve a guild.' };
    const members = Object.keys(guild.members);
    delete store.guilds[guild.id];
    for (const key of members) bumpRevision(key, 'guild');
    return { ok: true, dissolved: true, members };
  }
  function refreshGuildMember(accountKey, slotIndex) {
    const guild = guildOfAccount(accountKey); if (!guild) return;
    const info = memberInfo(accountKey, slotIndex);
    if (info) Object.assign(guild.members[accountKey], info);
  }

  // ---------- Mercado item-por-item com escrow ----------
  function deliverOrOverflow(accountKey, item, quantity, preferredSlot = null) {
    if (deliverToAccount(accountKey, item, quantity, preferredSlot)) return true;
    if (item === 'potHp' || item === 'potMp') return false; // sem personagem: chamador decide
    const account = store.accounts[accountKey];
    const copy = clone(item); copy.count = quantity;
    account.profile.chest.items.push(copy); // overflow do bau: nunca perde item em devolucao
    registerItem(accountKey, copy, 'deliver-overflow', { transfer: true });
    return true;
  }
  function findOwnedItem(accountKey, itemId, slotIndex = null) {
    const profile = store.accounts[accountKey].profile;
    const chars = slotIndex !== null && profile.characters[slotIndex] ? [profile.characters[slotIndex]] : profile.characters.filter(Boolean);
    for (const char of chars) {
      const idx = char.inventory.findIndex(i => i.id === itemId);
      if (idx >= 0) return { list: char.inventory, index: idx, item: char.inventory[idx], char, where: 'inventory' };
    }
    const idx = profile.chest.items.findIndex(i => i.id === itemId);
    if (idx >= 0) return { list: profile.chest.items, index: idx, item: profile.chest.items[idx], char: null, where: 'chest' };
    return null;
  }
  function takeFromList(found, quantity) {
    const item = clone(found.item);
    item.count = quantity;
    if (found.item.stackable && (found.item.count || 1) > quantity) found.item.count -= quantity;
    else found.list.splice(found.index, 1);
    return item;
  }
  function marketCreateListing(accountKey, { slotIndex = null, sourceType = 'item', itemId = null, quantity = 1, want = null } = {}) {
    const account = store.accounts[accountKey];
    const wantNorm = normalizeWant(want);
    if (!wantNorm) return { ok: false, reason: 'Pedido de troca inválido.' };
    quantity = int(quantity, 1, 100, 1);
    if (Object.values(store.market.listings).filter(l => l.sellerAccountKey === accountKey && l.status === 'open').length >= 20)
      return { ok: false, reason: 'Limite de 20 anúncios abertos por conta.' };
    const sellerChar = (slotIndex !== null && account.profile.characters[slotIndex]) || account.profile.characters.find(Boolean);
    let item;
    if (sourceType === 'potHp' || sourceType === 'potMp') {
      if (!sellerChar || (sellerChar[sourceType] || 0) < quantity) return { ok: false, reason: 'Poções insuficientes.' };
      sellerChar[sourceType] -= quantity;
      item = normalizeItem({ id: newId('item'), kind: sourceType === 'potHp' ? 'potion_hp' : 'potion_mp', name: sourceType === 'potHp' ? '🧪 Poção de HP' : '🔵 Poção de Mana', rarity: 'common', level: 1, count: quantity });
      registerItem(accountKey, item, 'market-potion');
    } else {
      const found = findOwnedItem(accountKey, clean(itemId, 80), slotIndex);
      if (!found) return { ok: false, reason: 'Item não encontrado na mochila ou no baú.' };
      if (found.item.locked && found.item.kind !== 'visual_boss') return { ok: false, reason: 'Item travado não pode ser anunciado.' };
      const available = found.item.stackable ? found.item.count || 1 : 1;
      if (quantity > available) return { ok: false, reason: 'Quantidade maior que a disponível.' };
      item = takeFromList(found, quantity);
    }
    const lid = newId('listing');
    store.market.listings[lid] = { id: lid, sellerAccountKey: accountKey, sellerAccountId: account.id, sellerName: sellerChar?.name || account.login, sourceType, item, quantity, want: wantNorm, status: 'open', createdAt: Date.now(), offers: {} };
    bumpRevision(accountKey, 'market');
    recomputeLedger();
    return { ok: true, listing: listingPublic(store.market.listings[lid]) };
  }
  function returnOfferPayment(offer) {
    for (const item of offer.paymentItems || []) deliverOrOverflow(offer.buyerAccountKey, item, item.count || 1, offer.buyerSlotIndex);
    if (offer.paymentPotions) for (const [kind, qty] of Object.entries(offer.paymentPotions)) if (qty > 0) deliverOrOverflow(offer.buyerAccountKey, kind, qty, offer.buyerSlotIndex);
  }
  function marketCancelListing(accountKey, listingId) {
    const listing = store.market.listings[listingId];
    if (!listing || listing.status !== 'open') return { ok: false, reason: 'Anúncio não encontrado.' };
    if (listing.sellerAccountKey !== accountKey) return { ok: false, reason: 'Anúncio de outro jogador.' };
    const cancelledOffers = [];
    for (const offer of Object.values(listing.offers || {})) if (['pending', 'accepted'].includes(offer.status)) { returnOfferPayment(offer); offer.status = 'cancelled'; bumpRevision(offer.buyerAccountKey, 'market'); cancelledOffers.push({ tradeId: offer.id, buyerAccountKey: offer.buyerAccountKey }); }
    if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') {
      if (!deliverOrOverflow(accountKey, listing.sourceType, listing.quantity)) return { ok: false, reason: 'Sem personagem para receber as poções de volta.' };
    } else deliverOrOverflow(accountKey, listing.item, listing.quantity);
    const returned = bundleOfListing(listing);
    delete store.market.listings[listingId];
    bumpRevision(accountKey, 'market');
    recomputeLedger();
    return { ok: true, cancelled: listingId, listingId, returned, cancelledOffers };
  }
  function marketCreateOffer(accountKey, { listingId, slotIndex = null, paymentItemIds = null, paymentPotions = null } = {}) {
    const listing = store.market.listings[listingId];
    if (!listing || listing.status !== 'open') return { ok: false, reason: 'Anúncio não encontrado.' };
    if (listing.sellerAccountKey === accountKey) return { ok: false, reason: 'Seu próprio anúncio.' };
    const pending = Object.values(listing.offers || {}).filter(o => ['pending', 'accepted'].includes(o.status));
    if (pending.length >= 10) return { ok: false, reason: 'Anúncio com propostas demais.' };
    if (pending.some(o => o.buyerAccountKey === accountKey)) return { ok: false, reason: 'Você já tem proposta pendente neste anúncio.' };
    const account = store.accounts[accountKey];
    const buyerChar = (slotIndex !== null && account.profile.characters[slotIndex]) || account.profile.characters.find(Boolean);
    if (!buyerChar) return { ok: false, reason: 'Crie um personagem para propor troca.' };
    const want = listing.want;
    const paymentItems = [], paymentPot = {};
    if (want.kind === 'potion') {
      const qty = int(paymentPotions?.[want.value] ?? want.quantity, 0, 100, 0);
      if (qty < want.quantity) return { ok: false, reason: `A troca pede ${want.quantity}x ${want.label}.` };
      if ((buyerChar[want.value] || 0) < want.quantity) return { ok: false, reason: 'Poções insuficientes para a troca.' };
      buyerChar[want.value] -= want.quantity;
      paymentPot[want.value] = want.quantity;
    } else {
      let chosen = [];
      if (Array.isArray(paymentItemIds) && paymentItemIds.length) {
        chosen = paymentItemIds.map(e => isObj(e) ? { id: clean(e.id, 80), quantity: int(e.quantity, 1, 100, 1) } : { id: clean(e, 80), quantity: 1 });
      } else {
        // selecao automatica dos itens mais fracos que satisfazem o pedido
        let remaining = want.quantity;
        const candidates = [...buyerChar.inventory, ...account.profile.chest.items]
          .filter(i => itemMatchesWant(i, want))
          .sort((a, b) => (RARITY_ORDER[a.rarity] ?? 0) - (RARITY_ORDER[b.rarity] ?? 0) || (a.level || 0) - (b.level || 0));
        for (const item of candidates) {
          if (remaining <= 0) break;
          const take = Math.min(remaining, item.stackable ? item.count || 1 : 1);
          chosen.push({ id: item.id, quantity: take }); remaining -= take;
        }
        if (remaining > 0) return { ok: false, reason: `Você não tem ${want.quantity}x ${want.label} para trocar.` };
      }
      let matched = 0;
      const taken = [];
      for (const choice of chosen) {
        const found = findOwnedItem(accountKey, choice.id, slotIndex);
        if (!found) { for (const t of taken) deliverOrOverflow(accountKey, t, t.count || 1, slotIndex); return { ok: false, reason: 'Item de pagamento não encontrado.' }; }
        if (!itemMatchesWant(found.item, want)) { for (const t of taken) deliverOrOverflow(accountKey, t, t.count || 1, slotIndex); return { ok: false, reason: 'Item de pagamento não combina com o pedido: ' + found.item.name }; }
        const qty = Math.min(choice.quantity, found.item.stackable ? found.item.count || 1 : 1, want.quantity - matched);
        if (qty <= 0) continue;
        taken.push(takeFromList(found, qty));
        matched += qty;
        if (matched >= want.quantity) break;
      }
      if (matched < want.quantity) { for (const t of taken) deliverOrOverflow(accountKey, t, t.count || 1, slotIndex); return { ok: false, reason: `A troca pede ${want.quantity}x ${want.label}.` }; }
      paymentItems.push(...taken);
    }
    const offer = { id: newId('offer'), listingId, buyerAccountKey: accountKey, buyerAccountId: account.id, buyerName: buyerChar.name, buyerSlotIndex: buyerChar.slotIndex, paymentItems, paymentPotions: paymentPot, status: 'pending', createdAt: Date.now(), expiresAt: Date.now() + 48 * 60 * 60 * 1000 };
    listing.offers[offer.id] = offer;
    bumpRevision(accountKey, 'market');
    recomputeLedger();
    return { ok: true, offer: { id: offer.id, listingId, buyerName: offer.buyerName, paymentItems: clone(paymentItems), paymentPotions: paymentPot, expiresAt: offer.expiresAt }, sellerAccountKey: listing.sellerAccountKey };
  }
  function executeMarketTrade(listing, offer) {
    // troca atomica: item do anuncio -> comprador; pagamento -> vendedor
    const sellerAccountKey = listing.sellerAccountKey;
    const buyerReceived = bundleOfListing(listing);
    const sellerReceived = bundleOfPayment(offer);
    if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') {
      if (!deliverToAccount(offer.buyerAccountKey, listing.sourceType, listing.quantity, offer.buyerSlotIndex))
        return { ok: false, reason: 'Comprador sem personagem para receber as poções.' };
    } else {
      registerItem(offer.buyerAccountKey, listing.item, 'market-trade', { transfer: true });
      if (!deliverToAccount(offer.buyerAccountKey, listing.item, listing.quantity, offer.buyerSlotIndex))
        return { ok: false, reason: 'Comprador sem espaço na mochila e no baú.' };
    }
    for (const item of offer.paymentItems || []) { registerItem(sellerAccountKey, item, 'market-trade', { transfer: true }); deliverOrOverflow(sellerAccountKey, item, item.count || 1); }
    if (offer.paymentPotions) for (const [kind, qty] of Object.entries(offer.paymentPotions)) if (qty > 0) deliverOrOverflow(sellerAccountKey, kind, qty);
    const cancelledOffers = [];
    for (const other of Object.values(listing.offers)) if (other.id !== offer.id && ['pending', 'accepted'].includes(other.status)) { returnOfferPayment(other); other.status = 'cancelled'; bumpRevision(other.buyerAccountKey, 'market'); cancelledOffers.push({ tradeId: other.id, buyerAccountKey: other.buyerAccountKey }); }
    offer.status = 'completed';
    delete store.market.listings[listing.id];
    bumpRevision(sellerAccountKey, 'market');
    bumpRevision(offer.buyerAccountKey, 'market');
    recomputeLedger();
    return { ok: true, accepted: true, completed: true, buyerAccountKey: offer.buyerAccountKey, sellerAccountKey, listingId: listing.id, tradeId: offer.id, buyerReceived, sellerReceived, cancelledOffers };
  }
  function marketRespondOffer(accountKey, { listingId, offerId, accept } = {}) {
    const listing = store.market.listings[listingId];
    const offer = listing?.offers?.[offerId];
    if (!listing || !offer || !['pending', 'accepted'].includes(offer.status)) return { ok: false, reason: 'Proposta não encontrada.' };
    if (listing.sellerAccountKey !== accountKey) return { ok: false, reason: 'Só quem anunciou confirma a troca.' };
    if (offer.expiresAt < Date.now()) { returnOfferPayment(offer); offer.status = 'expired'; bumpRevision(offer.buyerAccountKey, 'market'); recomputeLedger(); return { ok: false, reason: 'Proposta expirada; pagamento devolvido.' }; }
    if (!accept) {
      returnOfferPayment(offer);
      offer.status = 'rejected';
      bumpRevision(offer.buyerAccountKey, 'market');
      recomputeLedger();
      return { ok: true, accepted: false, buyerAccountKey: offer.buyerAccountKey, listingId, tradeId: offer.id };
    }
    return executeMarketTrade(listing, offer);
  }
  function findOfferByTradeId(tradeId) {
    for (const listing of Object.values(store.market.listings)) {
      const offer = listing.offers?.[tradeId];
      if (offer) return { listing, offer };
    }
    return { listing: null, offer: null };
  }
  // Fluxo do cliente novo: vendedor aceita a proposta (tradeRespond) e os
  // dois lados confirmam (tradeConfirm) antes da transferencia atomica.
  function marketTradeRespond(accountKey, { tradeId, accept } = {}) {
    const { listing, offer } = findOfferByTradeId(tradeId);
    if (!listing || !offer || offer.status !== 'pending') return { ok: false, reason: 'Proposta não encontrada.' };
    if (listing.sellerAccountKey !== accountKey) return { ok: false, reason: 'Só quem anunciou responde a proposta.' };
    if (offer.expiresAt < Date.now()) { returnOfferPayment(offer); offer.status = 'expired'; bumpRevision(offer.buyerAccountKey, 'market'); recomputeLedger(); return { ok: false, reason: 'Proposta expirada; pagamento devolvido.' }; }
    if (!accept) {
      returnOfferPayment(offer);
      offer.status = 'rejected';
      bumpRevision(offer.buyerAccountKey, 'market');
      recomputeLedger();
      return { ok: true, accepted: false, buyerAccountKey: offer.buyerAccountKey, listingId: listing.id, tradeId: offer.id };
    }
    if (Object.values(listing.offers).some(o => o.id !== offer.id && o.status === 'accepted'))
      return { ok: false, reason: 'Já existe uma proposta aceita aguardando confirmação neste anúncio.' };
    offer.status = 'accepted';
    offer.sellerConfirmed = false;
    offer.buyerConfirmed = false;
    offer.expiresAt = Date.now() + 48 * 60 * 60 * 1000;
    bumpRevision(offer.buyerAccountKey, 'market');
    recomputeLedger();
    return { ok: true, accepted: true, awaitingConfirm: true, buyerAccountKey: offer.buyerAccountKey, listingId: listing.id, tradeId: offer.id, giveLabel: itemLabelOf(listing.item, listing.quantity), receiveLabel: paymentLabel(offer) };
  }
  function marketTradeConfirm(accountKey, { tradeId } = {}) {
    const { listing, offer } = findOfferByTradeId(tradeId);
    if (!listing || !offer || offer.status !== 'accepted') return { ok: false, reason: 'Troca não está aguardando confirmação.' };
    const isSeller = listing.sellerAccountKey === accountKey;
    const isBuyer = offer.buyerAccountKey === accountKey;
    if (!isSeller && !isBuyer) return { ok: false, reason: 'Troca de outros jogadores.' };
    if (offer.expiresAt < Date.now()) { returnOfferPayment(offer); offer.status = 'expired'; bumpRevision(offer.buyerAccountKey, 'market'); recomputeLedger(); return { ok: false, reason: 'Troca expirada; pagamento devolvido.' }; }
    if (isSeller) offer.sellerConfirmed = true;
    if (isBuyer) offer.buyerConfirmed = true;
    if (offer.sellerConfirmed && offer.buyerConfirmed) return executeMarketTrade(listing, offer);
    recomputeLedger();
    return { ok: true, confirmed: true, completed: false, sellerConfirmed: !!offer.sellerConfirmed, buyerConfirmed: !!offer.buyerConfirmed, buyerAccountKey: offer.buyerAccountKey, sellerAccountKey: listing.sellerAccountKey, listingId: listing.id, tradeId: offer.id, giveLabel: itemLabelOf(listing.item, listing.quantity), receiveLabel: paymentLabel(offer) };
  }
  function marketTradeCancel(accountKey, { tradeId } = {}) {
    const { listing, offer } = findOfferByTradeId(tradeId);
    if (!listing || !offer || !['pending', 'accepted'].includes(offer.status)) return { ok: false, reason: 'Proposta não encontrada.' };
    if (listing.sellerAccountKey !== accountKey && offer.buyerAccountKey !== accountKey) return { ok: false, reason: 'Troca de outros jogadores.' };
    returnOfferPayment(offer);
    offer.status = 'cancelled';
    bumpRevision(offer.buyerAccountKey, 'market');
    recomputeLedger();
    return { ok: true, cancelled: tradeId, tradeId: offer.id, listingId: listing.id, buyerAccountKey: offer.buyerAccountKey, sellerAccountKey: listing.sellerAccountKey };
  }
  function marketCancelOffer(accountKey, { listingId, offerId } = {}) {
    const listing = store.market.listings[listingId];
    const offer = listing?.offers?.[offerId];
    if (!offer || !['pending', 'accepted'].includes(offer.status)) return { ok: false, reason: 'Proposta não encontrada.' };
    if (offer.buyerAccountKey !== accountKey) return { ok: false, reason: 'Proposta de outro jogador.' };
    returnOfferPayment(offer);
    offer.status = 'cancelled';
    bumpRevision(accountKey, 'market');
    recomputeLedger();
    return { ok: true, cancelled: offerId, tradeId: offer.id, listingId, sellerAccountKey: listing.sellerAccountKey, buyerAccountKey: offer.buyerAccountKey };
  }

  // ---------- Jogadores online, party, movimento ----------
  function publicPlayer(c) {
    if (!c.player) return null;
    const guild = c.accountKey ? guildOfAccount(c.accountKey) : null;
    return { id: c.id, ...c.player, partyId: c.partyId || null, guildId: guild?.id || null, guildName: guild?.name || null, slotIndex: c.slotIndex };
  }
  const partyOf = c => c.partyId ? parties.get(c.partyId) : null;
  function partyPayload(party) {
    if (!party) return null;
    return { id: party.id, leaderId: party.leaderId, target: party.target || null, members: [...party.members].map(id => publicPlayer(clients.get(id))).filter(Boolean) };
  }
  function sendParty(party) { if (!party) return; const payload = partyPayload(party); for (const id of party.members) send(clients.get(id), { type: 'party', party: payload }); }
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
  function rateAllow(c, key, limit, windowMs) {
    const now = Date.now();
    c.rate = c.rate || {};
    const bucket = c.rate[key];
    if (!bucket || bucket.resetAt <= now) { c.rate[key] = { count: 1, resetAt: now + windowMs }; return true; }
    if (bucket.count >= limit) return false;
    bucket.count++;
    return true;
  }
  function storedChar(c) { return c.accountKey && c.slotIndex !== null ? store.accounts[c.accountKey]?.profile.characters[c.slotIndex] : null; }
  function persistLiveChar(c) {
    const char = storedChar(c); if (!char || !c.player) return;
    char.hp = Math.max(1, Math.round(c.player.hp));
    char.mana = Math.round(c.player.mana);
    char.x = Math.round(c.player.x); char.y = Math.round(c.player.y);
    const now = Date.now();
    if (c.sessionStartedAt) char.playSeconds = (char.playSeconds || 0) + Math.max(0, Math.round((now - c.sessionStartedAt) / 1000));
    c.sessionStartedAt = now;
  }
  function bumpRevisionLight(accountKey, reason) {
    const account = store.accounts[accountKey]; if (!account) return;
    account.revision = (account.revision || 0) + 1;
    account.updatedAt = Date.now();
    syncSummaries(accountKey);
    for (const c of clients.values()) if (c.accountKey === accountKey) send(c, { type: 'profileSaved', revision: account.revision, reason });
  }
  function tryMoveEntity(p, dx, dy) {
    if (isWalkable(p.x + dx, p.y, 12)) p.x += dx;
    if (isWalkable(p.x, p.y + dy, 12)) p.y += dy;
    p.x = clamp(p.x, 30, WORLD.w - 30); p.y = clamp(p.y, 30, WORLD.h - 30);
  }
  function applyPetState(c, msg) {
    const pets = store.accounts[c.accountKey]?.server.pets;
    const active = pets?.active || null;
    if (!active || msg.petType !== active) {
      Object.assign(c.player, { petType: null, petX: c.player.x, petY: c.player.y, petFacing: c.player.facing, petMoving: false, petAttacking: false });
      return;
    }
    let petX = num(msg.petX, c.player.x - 54), petY = num(msg.petY, c.player.y + 34);
    const dist = Math.hypot(petX - c.player.x, petY - c.player.y);
    if (dist > 280) { petX = c.player.x + (petX - c.player.x) / dist * 280; petY = c.player.y + (petY - c.player.y) / dist * 280; }
    Object.assign(c.player, { petType: active, petX, petY, petFacing: num(msg.petFacing, c.player.facing), petMoving: !!msg.petMoving, petAttacking: !!msg.petAttacking });
  }
  function broadcastState(c) {
    broadcast({ type: 'playerState', player: publicPlayer(c) }, c.id);
    const party = partyOf(c);
    if (party && Date.now() - (party.lastVitalsAt || 0) > 500) { party.lastVitalsAt = Date.now(); sendParty(party); }
  }
  function handleMove(c, msg) {
    const now = Date.now();
    if (!rateAllow(c, 'move', 40, 1000)) return;
    const seq = Number.isInteger(msg.seq) ? msg.seq : null;
    if (seq !== null && c.lastSeq !== undefined && seq <= c.lastSeq) return;
    if (seq !== null) c.lastSeq = seq;
    const dt = clamp(now - (c.lastMoveAt || now - 100), 0, 350) / 1000;
    c.lastMoveAt = now;
    let dx = clamp(num(msg.dx ?? msg.move?.x), -1, 1), dy = clamp(num(msg.dy ?? msg.move?.y), -1, 1);
    const len = Math.hypot(dx, dy);
    if (len > 0) {
      // 8 direcoes: quantiza o vetor para multiplos de 45 graus
      const ang = Math.round(Math.atan2(dy, dx) / (Math.PI / 4)) * (Math.PI / 4);
      dx = Math.cos(ang); dy = Math.sin(ang);
      c.player.moveAngle = ang; c.player.facing = ang;
    }
    if (Number.isFinite(+msg.aimAngle)) c.player.aimAngle = +msg.aimAngle;
    const dashWanted = msg.dash === true || msg.dash?.active === true || msg.dashing === true;
    if (dashWanted) startDash(c, Number.isFinite(+msg.dashAngle) ? +msg.dashAngle : Number.isFinite(+msg.dash?.angle) ? +msg.dash.angle : (len > 0 ? Math.atan2(dy, dx) : c.player.aimAngle));
    if (now < c.dashUntil) {
      tryMoveEntity(c.player, Math.cos(c.dashAngle) * DASH_SPEED * dt, Math.sin(c.dashAngle) * DASH_SPEED * dt);
      c.player.dashing = true; c.player.moving = true;
    } else {
      c.player.dashing = false;
      c.player.moving = len > 0;
      if (len > 0) tryMoveEntity(c.player, dx * PLAYER_SPEED * dt, dy * PLAYER_SPEED * dt);
    }
    c.player.attacking = now < (c.attackAnimUntil || 0);
    applyPetState(c, msg);
    send(c, { type: 'correction', seq, ackSeq: seq, x: c.player.x, y: c.player.y, hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, level: c.player.level, dashReadyAt: c.dashReadyAt || 0 });
    broadcastState(c);
  }
  function startDash(c, angle) {
    const now = Date.now();
    if (now < (c.dashReadyAt || 0)) return false;
    c.dashAngle = angle;
    c.dashUntil = now + DASH_MS;
    c.dashReadyAt = now + DASH_CD_MS;
    c.player.dashing = true;
    return true;
  }
  function handleLegacyState(c, msg) {
    // Compatibilidade: x/y sao posicao DESEJADA. Servidor anda no maximo
    // 340 px/s (+ dash com cooldown) na direcao dela. hp/level sao ignorados.
    const now = Date.now();
    if (!rateAllow(c, 'move', 40, 1000)) return;
    const dt = clamp(now - (c.lastMoveAt || now - 100), 0, 350) / 1000;
    c.lastMoveAt = now;
    if (Number.isFinite(+msg.facing)) c.player.facing = +msg.facing;
    if (Number.isFinite(+msg.moveAngle)) c.player.moveAngle = +msg.moveAngle;
    if (Number.isFinite(+msg.aimAngle)) c.player.aimAngle = +msg.aimAngle;
    const desiredX = clamp(num(msg.x, c.player.x), 30, WORLD.w - 30);
    const desiredY = clamp(num(msg.y, c.player.y), 30, WORLD.h - 30);
    const dx = desiredX - c.player.x, dy = desiredY - c.player.y;
    const dist = Math.hypot(dx, dy);
    if (msg.dashing && dist > 10) startDash(c, Math.atan2(dy, dx));
    const speed = now < c.dashUntil ? DASH_SPEED : PLAYER_SPEED;
    const maxDist = speed * dt + 6; // folga de rede pequena
    if (dist > 0.5) {
      const step = Math.min(dist, maxDist);
      tryMoveEntity(c.player, dx / dist * step, dy / dist * step);
      c.player.moving = true;
    } else c.player.moving = !!msg.moving;
    c.player.dashing = now < c.dashUntil;
    c.player.attacking = !!msg.attacking;
    if (msg.attacking) c.attackAnimUntil = now + 340;
    applyPetState(c, msg);
    send(c, { type: 'correction', seq: Number.isInteger(msg.seq) ? msg.seq : null, ackSeq: Number.isInteger(msg.seq) ? msg.seq : null, x: c.player.x, y: c.player.y, hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, level: c.player.level, dashReadyAt: c.dashReadyAt || 0, ...(dist > maxDist + 120 ? { reason: 'teleporte recusado: velocidade maxima 340' } : {}) });
    broadcastState(c);
  }
  const monsterPublic = m => ({ netId: m.netId, type: m.type, name: m.name, biome: m.biome, level: m.level, elite: m.elite, boss: m.boss, x: Math.round(m.x), y: Math.round(m.y), homeX: Math.round(m.homeX), homeY: Math.round(m.homeY), hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, xp: m.xp, dead: Date.now() < m.deadUntil, deadUntil: m.deadUntil || 0 });
  const dropPublic = d => ({ dropId: d.id, type: d.type, label: d.label, item: d.item ? clone(d.item) : null, x: Math.round(d.x), y: Math.round(d.y), reservedUntil: d.reservedUntil, expiresAt: d.expiresAt, bossChest: !!d.bossChest });

  // ---------- Combate, XP, morte, drops, duelo ----------
  function grantXp(c, baseAmount, source) {
    const char = storedChar(c); if (!char || !c.player) return null;
    const pets = store.accounts[c.accountKey].server.pets;
    const bonus = petUnlockedCount(pets) * PET_XP_PER;
    let amount = Math.max(0, baseAmount) * (1 + bonus);
    const biome = BIOMES.find(b => b.id === source?.biome);
    if (biome && char.level > biome.maxLevel + 5) amount = 0;
    if (char.level >= MAX_LEVEL) amount = 0;
    let levelsGained = 0;
    if (amount > 0) {
      char.xp += amount;
      while (char.level < MAX_LEVEL && char.xp >= xpForLevel(char.level)) {
        char.xp -= xpForLevel(char.level);
        char.level++; levelsGained++;
      }
      if (char.level >= MAX_LEVEL) char.xp = 0;
      const d = derived(char);
      c.player.level = char.level; c.player.maxHp = d.maxHp; c.player.maxMana = d.maxMana;
      if (levelsGained > 0) { c.player.hp = d.maxHp; c.player.mana = d.maxMana; refreshGuildMember(c.accountKey, c.slotIndex); }
      char.hp = Math.round(c.player.hp); char.mana = Math.round(c.player.mana);
      bumpRevisionLight(c.accountKey, 'xp');
    }
    send(c, { type: 'xpGain', rewardId: newId('xp'), amount: Math.round(amount * 10) / 10, petBonus: bonus, level: char.level, xp: Math.round(char.xp * 10) / 10, xpNext: char.level >= MAX_LEVEL ? 0 : xpForLevel(char.level), levelsGained, source: source?.netId || null });
    return { amount, levelsGained };
  }
  function endDuel(duel, winnerId, reason) {
    if (!duels.has(duel.id)) return;
    duels.delete(duel.id);
    const winner = clients.get(winnerId);
    for (const id of [duel.a, duel.b]) {
      const c = clients.get(id);
      if (c) {
        c.duelId = null;
        const payload = { duelId: duel.id, winnerId, winnerName: winner?.player?.name || null, reason, permadeath: false, myHp: Math.round(c.player?.hp || 1), myMaxHp: c.player?.maxHp || 1, message: winnerId === id ? 'Você venceu o duelo. Sem permadeath.' : 'Duelo encerrado. Sem permadeath.' };
        send(c, { type: 'duelEnd', ...payload });
        send(c, { type: 'duelEnded', ...payload });
      }
    }
  }
  function finalizeDeath(c, cause) {
    const account = store.accounts[c.accountKey];
    const char = storedChar(c);
    if (!account || !char || !c.player) return;
    const now = Date.now();
    const entry = { id: newId('memorial'), accountKey: c.accountKey, accountId: account.id, name: char.name, classId: char.classId, level: char.level, cause: clean(cause, 80) || 'monstro', seconds: (char.playSeconds || 0) + Math.round((now - (c.sessionStartedAt || now)) / 1000), at: new Date(now).toISOString(), reservedUntil: now + 2 * 60 * 60 * 1000, createdAt: char.createdAt, slotIndex: c.slotIndex };
    store.memorial.push(entry);
    if (store.memorial.length > 1000) store.memorial = store.memorial.slice(-1000);
    store.tombstones.push({ ...entry, reason: 'death' });
    if (store.tombstones.length > 1000) store.tombstones = store.tombstones.slice(-1000);
    account.server.deaths = (account.server.deaths || 0) + 1;
    account.profile.characters[c.slotIndex] = null; // permadeath: so o personagem apaga
    const boss = [...monsters.values()].find(m => m.boss);
    if (boss?.participants.has(c.accountKey)) boss.participants.get(c.accountKey).alive = false;
    const deadName = char.name, deadId = c.id;
    leaveParty(c);
    if (c.duelId) { const duel = duels.get(c.duelId); if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'morte'); }
    c.player = null; c.dead = true; c.ghostUntil = 0;
    bossState.domeEnteredAt.delete(c.accountKey);
    bumpRevision(c.accountKey, 'death');
    recomputeLedger();
    saveSoon();
    send(c, { type: 'death', name: deadName, cause: entry.cause, memorial: entry, revision: account.revision });
    broadcast({ type: 'chat', fromId: deadId, name: 'Sistema', text: deadName + ' morreu para ' + entry.cause + '. Personagem apagado; baú, anúncios, guild e pets permanecem.', at: now });
    broadcast({ type: 'playerLeft', id: deadId, reason: 'death' });
  }
  function damagePlayer(c, rawAmount, source, sourceLevel = null, opts = {}) {
    if (!c.player || c.dead) return false;
    if (inCity(c.player) && !opts.duel) return false;
    const char = storedChar(c); if (!char) return false;
    const d = derived(char);
    let amount = rawAmount;
    if (sourceLevel !== null) amount *= levelDiffModifiers(sourceLevel - char.level).damageTaken;
    amount *= 100 / (100 + d.defense * 2.2);
    const now = Date.now();
    if (now < (c.tankUntil || 0) && char.classId === 'warrior') amount *= 0.62;
    if (now < (c.shieldUntil || 0)) amount *= 0.75;
    if (opts.boss && char.classId !== 'warrior') amount *= 1.15;
    amount = Math.max(1, amount);
    c.lastCombatAt = now;
    if (opts.duel) {
      c.player.hp = Math.max(1, c.player.hp - amount);
      send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, damage: Math.round(amount), source, duelId: c.duelId, permadeath: false });
      const duel = duels.get(c.duelId);
      if (duel) for (const id of [duel.a, duel.b]) {
        const participant = clients.get(id);
        if (participant?.player) send(participant, { type: 'duelHp', duelId: duel.id, ...duelStateFor(participant) });
      }
      broadcastState(c);
      if (c.player.hp <= 1) {
        const duel = duels.get(c.duelId);
        if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'derrota sem permadeath');
      }
      return false;
    }
    c.player.hp -= amount;
    send(c, { type: 'vitals', hp: Math.max(0, Math.round(c.player.hp)), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, damage: Math.round(amount), source });
    if (c.player.hp <= 0) { finalizeDeath(c, source); return true; }
    broadcastState(c);
    return false;
  }
  function spawnDrop({ type, item = null, label, x, y, ownerAccountKey, reservedFor = null, bossChest = false, ttlMs = 120000 }) {
    const drop = { id: newId('drop'), type, item, label, x, y, ownerAccountKey, reservedFor, reservedUntil: Date.now() + (bossChest ? ttlMs : 5000), expiresAt: Date.now() + ttlMs, bossChest };
    if (item) registerItem(ownerAccountKey, item, bossChest ? 'boss-chest' : 'drop');
    store.pendingDrops[drop.id] = drop;
    broadcast({ type: 'dropSpawned', drop: dropPublic(drop) });
    return drop;
  }
  function killMonster(m, killer) {
    const now = Date.now();
    m.hp = 0;
    m.deadUntil = now + (m.boss ? bossRespawnMs : m.elite ? (options.eliteRespawnMs ?? 120000) : (options.monsterRespawnMs ?? 20000));
    m.killerId = killer.id;
    m.targetId = null; m.pendingAttack = null;
    const party = partyOf(killer);
    const mod = levelDiffModifiers(m.level - killer.player.level);
    const baseXp = Math.max(1, Math.round(m.xp * mod.xp));
    // XP: solo 100%; party ativa perto ganha +10% (inclusive quem matou)
    const activeMembers = party ? [...party.members].map(id => clients.get(id)).filter(o => o?.player && !o.dead && Math.hypot(o.player.x - m.x, o.player.y - m.y) <= 1500 && (o.id === killer.id || m.contribAccount.has(o.accountKey) || now - (o.lastAttackAt || 0) < 15000)) : [killer];
    const partyXpIds = party ? activeMembers.map(o => o.id) : [];
    const xpById = {};
    for (const member of activeMembers) {
      const amount = party ? baseXp * 1.1 : baseXp;
      xpById[member.id] = Math.round(amount * 10) / 10;
      grantXp(member, amount, m);
    }
    // registros do matador: abates, bestiario, pet (so mob comum)
    const killerChar = storedChar(killer);
    if (killerChar) {
      killerChar.kills = (killerChar.kills || 0) + 1;
      killerChar.bestiary = killerChar.bestiary || {};
      const b = killerChar.bestiary[m.type] || { seen: 0, kills: 0 };
      b.seen = Math.max(b.seen, b.kills + 1); b.kills++;
      killerChar.bestiary[m.type] = b;
      if (m.elite) killerChar.stats.elites++;
      if (m.boss) killerChar.stats.bossKills++;
      if (!m.elite && !m.boss) {
        const petKey = m.biome + '_' + m.type;
        if (PET_KEYS.has(petKey)) {
          const pets = store.accounts[killer.accountKey].server.pets;
          pets.kills[petKey] = (pets.kills[petKey] || 0) + 1;
          if (!pets.unlocked[petKey] && pets.kills[petKey] >= PET_KILL_GOAL) {
            pets.unlocked[petKey] = true;
            if (!pets.active) pets.active = petKey;
            send(killer, { type: 'petUnlocked', petType: petKey, xpBonus: petUnlockedCount(pets) * PET_XP_PER });
            bumpRevision(killer.accountKey, 'pet');
          }
        }
      }
    }
    // drop raro gerado e registrado pelo servidor
    const drops = [];
    const drop = rollDrop(m.level, m.level - killer.player.level, m.elite, m.boss, killer.player.classId, rng);
    if (drop) drops.push(dropPublic(spawnDrop({ ...drop, x: m.x + (rng() - 0.5) * 50, y: m.y + (rng() - 0.5) * 50, ownerAccountKey: killer.accountKey, reservedFor: killer.accountKey })));
    // bau individual de Boss: party com >=5% de contribuicao, membros vivos
    const bossChestFor = [];
    if (m.boss) {
      const totalDamage = [...m.contribAccount.values()].reduce((s, v) => s + v, 0) || 1;
      const eligibleAccounts = new Map(); // accountKey -> % da party
      const ineligibleParties = []; // party/solo abaixo de 5%: avisa, sem bau
      for (const [partyKey, contrib] of m.contribParty.entries()) {
        const pct = contrib.damage / totalDamage * 100;
        if (contrib.damage / totalDamage < 0.05) { ineligibleParties.push({ partyKey, contrib, pct }); continue; }
        // membros vivos da party qualificada, nao so quem bateu
        const party = parties.get(partyKey);
        if (party) {
          for (const memberId of party.members) {
            const member = clients.get(memberId);
            if (member?.player && !member.dead) {
              eligibleAccounts.set(member.accountKey, Math.max(eligibleAccounts.get(member.accountKey) || 0, pct));
              if (!m.participants.has(member.accountKey)) {
                const mc = storedChar(member);
                if (mc) m.participants.set(member.accountKey, { name: mc.name, classId: mc.classId, level: mc.level, alive: true });
              }
            }
          }
        } else for (const accountKey of contrib.accounts) eligibleAccounts.set(accountKey, Math.max(eligibleAccounts.get(accountKey) || 0, pct));
      }
      for (const [accountKey, partyPct] of eligibleAccounts.entries()) {
        const member = [...clients.values()].find(o => o.accountKey === accountKey && o.player && !o.dead);
        if (!member) continue;
        let chestDrop = null;
        for (let i = 0; i < 12 && !chestDrop; i++) { const r = rollDrop(m.level, 0, false, true, member.player.classId, rng); if (r?.type === 'item') chestDrop = r; }
        if (!chestDrop) { const item = makeItem(m.level, 'boss', member.player.classId, rng); chestDrop = { type: 'item', item, label: item.name }; }
        const chest = spawnDrop({ ...chestDrop, x: member.player.x + (rng() - 0.5) * 60, y: member.player.y + (rng() - 0.5) * 60, ownerAccountKey: accountKey, reservedFor: accountKey, bossChest: true, ttlMs: 600000 });
        drops.push(dropPublic(chest));
        bossChestFor.push(member.id);
        send(member, { type: 'bossChest', bossChest: { chestId: chest.id, eligible: true, claimed: false, contributionPct: Math.round(partyPct * 10) / 10, items: chest.item ? [clone(chest.item)] : [], label: 'Baú do Chefe' } });
      }
      // Quem bateu mas ficou abaixo de 5% recebe aviso claro, sem bau e sem
      // drop reservado. Membro vivo da party ve a % final da party.
      const notifiedIneligible = new Set();
      for (const { partyKey, contrib, pct } of ineligibleParties) {
        const party = parties.get(partyKey);
        const memberIds = party ? [...party.members] : [];
        const targets = memberIds.length
          ? memberIds.map(id => clients.get(id)).filter(o => o?.player && !o.dead)
          : [...contrib.accounts].map(accountKey => [...clients.values()].find(o => o.accountKey === accountKey && o.player && !o.dead)).filter(Boolean);
        for (const member of targets) {
          if (eligibleAccounts.has(member.accountKey) || notifiedIneligible.has(member.accountKey)) continue;
          notifiedIneligible.add(member.accountKey);
          send(member, { type: 'bossChest', bossChest: { chestId: null, eligible: false, claimed: false, contributionPct: Math.round(pct * 10) / 10, requiredPct: 5, items: [], label: 'Baú do Chefe' } });
        }
      }
      // primeira derrota: tributo publico + visual exclusivo para vivos
      if (!store.boss.firstKillAt) {
        store.boss.firstKillAt = now;
        store.boss.tribute = [...m.participants.entries()].map(([accountKey, p]) => ({ accountKey, name: p.name, classId: p.classId, level: p.level, alive: !!p.alive, at: new Date(now).toISOString() }));
        for (const [accountKey, p] of m.participants.entries()) {
          if (!p.alive) continue;
          const visual = makeSpecialItem('visual_boss', 50, rng);
          registerItem(accountKey, visual, 'boss-first-kill');
          deliverOrOverflow(accountKey, visual, 1);
          store.accounts[accountKey].server.bossVisualGranted = true;
          bumpRevision(accountKey, 'boss-first-kill');
          notifyAccount(accountKey, { type: 'reward', reward: { rewardId: 'boss-visual:' + store.accounts[accountKey].id + ':' + now, visualItem: clone(visual) } });
        }
        broadcast({ type: 'bossFirstKill', tribute: store.boss.tribute.map(({ accountKey, ...rest }) => rest), at: now });
      }
    }
    const contributionTotal = [...m.contribAccount.values()].reduce((s, x) => s + x, 0) || 1;
    const contribution = [...m.contribParty.entries()].map(([key, v]) => ({ partyId: key.startsWith('party') ? key : null, damage: Math.round(v.damage), percent: Math.round(v.damage / contributionTotal * 1000) / 10, eligible: v.damage / contributionTotal >= 0.05 }));
    for (const p of parties.values()) if (p.target?.netId === m.netId) { p.target = null; sendParty(p); }
    broadcast({ type: 'monsterDead', netId: m.netId, killerId: killer.id, xp: baseXp, xpById, x: Math.round(m.x), y: Math.round(m.y), partyXpIds, boss: m.boss, elite: m.elite, drops, bossChestFor, contribution, deadUntil: m.deadUntil });
    m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear();
    recomputeLedger();
    saveSoon();
  }
  function applyMonsterDamage(c, m, { mult = 1, pet = false } = {}) {
    const now = Date.now();
    if (Date.now() < m.deadUntil) { send(c, { type: 'monsterDead', netId: m.netId, killerId: m.killerId, alreadyDead: true, xp: m.xp, x: Math.round(m.x), y: Math.round(m.y) }); return; }
    const char = storedChar(c); if (!char) return;
    const d = derived(char);
    const mod = levelDiffModifiers(m.level - char.level);
    c.lastCombatAt = now; c.lastAttackAt = now;
    m.lastDamageAt = now;
    if (!m.targetId) m.targetId = c.id;
    if (rng() > mod.hitChance) {
      broadcast({ type: 'monsterHp', netId: m.netId, hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: 0, miss: true });
      return;
    }
    const crit = !pet && rng() * 100 < d.crit;
    let amount = d.damage * mult * (0.9 + rng() * 0.22) * (crit ? 1.75 : 1);
    if (pet) amount = d.damage * (m.boss ? 0.05 : 0.07) * (0.9 + rng() * 0.22);
    if (!pet && now < (c.buffUntil || 0)) amount *= 1.35;
    amount *= mod.damageDealt * (100 / (100 + m.defense));
    amount = pet ? amount : Math.max(1, amount);
    m.hp -= amount;
    m.contribAccount.set(c.accountKey, (m.contribAccount.get(c.accountKey) || 0) + amount);
    const partyKey = c.partyId || ('solo:' + c.accountKey);
    const contrib = m.contribParty.get(partyKey) || { damage: 0, accounts: new Set() };
    contrib.damage += amount; contrib.accounts.add(c.accountKey);
    m.contribParty.set(partyKey, contrib);
    if (m.boss) m.participants.set(c.accountKey, { name: char.name, classId: char.classId, level: char.level, alive: true });
    if (m.hp > 0) {
      broadcast({ type: 'monsterHp', netId: m.netId, hp: Math.round(m.hp), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: Math.round(amount), crit, pet });
      if (m.boss) {
        const total = [...m.contribAccount.values()].reduce((s, v) => s + v, 0) || 1;
        send(c, { type: 'monsterHp', netId: m.netId, hp: Math.round(m.hp), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: 0, contribution: { minePct: Math.round((m.contribAccount.get(c.accountKey) || 0) / total * 1000) / 10, partyPct: Math.round(contrib.damage / total * 1000) / 10, damage: Math.round(contrib.damage), eligible: contrib.damage / total >= 0.05 } });
      }
    } else killMonster(m, c);
  }
  function domeGate(c, m) {
    if (!m.boss) return null;
    if (!inDome(c.player)) return 'Entre no domo vermelho para lutar com o Chefe do Mapa.';
    const enteredAt = bossState.domeEnteredAt.get(c.accountKey);
    if (!enteredAt || Date.now() - enteredAt < BOSS_DOME.countdownMs) return 'Domo: espere a contagem de 10 segundos.';
    const inside = [...clients.values()].filter(o => o.player && inDome(o.player)).sort((a, b) => (bossState.domeEnteredAt.get(a.accountKey) || 0) - (bossState.domeEnteredAt.get(b.accountKey) || 0));
    if (inside.length > DOME_CAP && inside.indexOf(c) >= DOME_CAP) return 'Domo cheio (150 jogadores).';
    return null;
  }
  function handleAttack(c, msg) {
    const now = Date.now();
    const char = storedChar(c); if (!char) return;
    const skillIndex = Number.isInteger(msg.skillIndex) ? msg.skillIndex : Number.isInteger(msg.index) ? msg.index : msg.kind === 'skill' ? 0 : -1;
    const pet = !!msg.pet || msg.kind === 'pet';
    // cliente novo manda targetId === netId para monstro; jogador so com
    // targetType 'player' ou targetId de cliente online diferente do netId
    const netId = clean(msg.netId || (monsters.has(clean(msg.targetId, 32)) ? msg.targetId : ''), 32);
    const playerTargetId = msg.targetType === 'player' ? String(msg.targetId || '')
      : (msg.targetId && String(msg.targetId) !== netId && clients.has(String(msg.targetId)) ? String(msg.targetId) : null);
    // monstro ja morto responde antes de cooldown/mana: nao duplica drop nem gasta recurso
    if (!playerTargetId && netId) {
      const deadCheck = monsters.get(netId);
      if (deadCheck && Date.now() < deadCheck.deadUntil) { send(c, { type: 'monsterDead', netId: deadCheck.netId, killerId: deadCheck.killerId, alreadyDead: true, xp: deadCheck.xp, x: Math.round(deadCheck.x), y: Math.round(deadCheck.y) }); return; }
    }
    if (pet) {
      if (!store.accounts[c.accountKey].server.pets.active) return send(c, { type: 'error', message: 'Sem pet ativo desbloqueado.' });
      if (now < (c.petReadyAt || 0)) return;
      c.petReadyAt = now + 1250;
    } else if (skillIndex >= 0) {
      if (!useSkillGate(c, skillIndex)) return;
    } else {
      const d = derived(char);
      if (now < (c.attackReadyAt || 0)) return;
      c.attackReadyAt = now + d.rate * 1000 * 0.85;
      c.attackAnimUntil = now + 340;
    }
    c.lastAttackAt = now;
    const mult = skillIndex >= 0 ? SKILLS[char.classId][skillIndex].mult : 1;
    if (playerTargetId) {
      const target = clients.get(playerTargetId);
      if (!target?.player || target.id === c.id) return send(c, { type: 'error', message: 'Alvo não encontrado.' });
      const duel = duels.get(c.duelId);
      if (!duel || (duel.a !== target.id && duel.b !== target.id)) return send(c, { type: 'error', message: 'PvP só em duelo aceito pelos dois lados.' });
      if (inCity(c.player) || inCity(target.player)) return send(c, { type: 'error', message: 'Duelo fora da cidade.' });
      const range = (skillIndex >= 0 ? SKILLS[char.classId][skillIndex].range : CLASSES[char.classId].range) + 90;
      if (Math.hypot(target.player.x - c.player.x, target.player.y - c.player.y) > range) return send(c, { type: 'error', message: 'Alvo fora de alcance.' });
      if (Number.isFinite(+msg.aimAngle) && Math.hypot(target.player.x - c.player.x, target.player.y - c.player.y) > 80 && angleDiff(+msg.aimAngle, Math.atan2(target.player.y - c.player.y, target.player.x - c.player.x)) > 0.8)
        return send(c, { type: 'error', message: 'Mira fora do alvo.' });
      const d = derived(char);
      const crit = rng() * 100 < d.crit;
      const amount = d.damage * mult * (0.9 + rng() * 0.22) * (crit ? 1.75 : 1) * (now < (c.buffUntil || 0) ? 1.35 : 1);
      c.lastCombatAt = now; c.lastAttackAt = now;
      damagePlayer(target, amount, 'duelo com ' + char.name, null, { duel: true });
      return;
    }
    let m = netId ? monsters.get(netId) : null;
    if (!m && !netId && !pet) {
      // ataque basico sem alvo marcado: servidor escolhe o monstro vivo mais
      // perto dentro do alcance e do cone de mira (mira manual pode errar)
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
      const maxRange = (skillIndex >= 0 ? SKILLS[char.classId][skillIndex].range : CLASSES[char.classId].range) + 190;
      const cone = skillIndex >= 0 ? (SKILLS[char.classId][skillIndex].cone || 0.8) : (char.classId === 'warrior' ? 1.2 : 0.65);
      m = [...monsters.values()]
        .filter(o => Date.now() >= o.deadUntil && Math.hypot(o.x - c.player.x, o.y - c.player.y) <= maxRange + o.radius)
        .filter(o => Math.hypot(o.x - c.player.x, o.y - c.player.y) <= 80 || angleDiff(aim, Math.atan2(o.y - c.player.y, o.x - c.player.x)) <= cone)
        .sort((a, b) => Math.hypot(a.x - c.player.x, a.y - c.player.y) - Math.hypot(b.x - c.player.x, b.y - c.player.y))[0] || null;
      if (!m) return; // golpe no ar: sem erro, sem dano
    }
    if (!m) return send(c, { type: 'error', message: 'Monstro não encontrado.' });
    if (Date.now() < m.deadUntil) { send(c, { type: 'monsterDead', netId: m.netId, killerId: m.killerId, alreadyDead: true, xp: m.xp, x: Math.round(m.x), y: Math.round(m.y) }); return; }
    const gate = domeGate(c, m);
    if (gate) return send(c, { type: 'error', message: gate });
    const dist = Math.hypot(m.x - c.player.x, m.y - c.player.y);
    const range = pet ? 640 : (skillIndex >= 0 ? SKILLS[char.classId][skillIndex].range : CLASSES[char.classId].range) + m.radius + (char.classId === 'warrior' && skillIndex < 0 ? 50 : 140);
    if (!pet && Number.isFinite(+msg.aimAngle) && dist > 40) {
      const cone = skillIndex >= 0 ? (SKILLS[char.classId][skillIndex].cone || 0.8) : (char.classId === 'warrior' ? 1.2 : 0.65);
      if (angleDiff(+msg.aimAngle, Math.atan2(m.y - c.player.y, m.x - c.player.x)) > cone) return send(c, { type: 'error', message: 'Mira fora do alvo: ataque pode errar.' });
    }
    if (dist > range) return send(c, { type: 'error', message: 'Monstro fora de alcance.' });
    if (skillIndex >= 0) applySkillEffects(c, skillIndex);
    applyMonsterDamage(c, m, { mult, pet });
  }
  function useSkillGate(c, skillIndex) {
    const char = storedChar(c);
    const skill = SKILLS[char.classId][skillIndex];
    if (!skill) { send(c, { type: 'error', message: 'Skill inválida.' }); return false; }
    if (char.level < skillUnlock(skillIndex, char.accelerated)) { send(c, { type: 'error', message: `${skill.name} libera no nível ${skillUnlock(skillIndex, char.accelerated)}.` }); return false; }
    const now = Date.now();
    c.skillReadyAt = c.skillReadyAt || [0, 0, 0];
    if (now < c.skillReadyAt[skillIndex]) return false;
    if (c.player.mana < skill.mana) { send(c, { type: 'error', message: 'Mana insuficiente.' }); return false; }
    c.player.mana -= skill.mana;
    c.skillReadyAt[skillIndex] = now + skill.cd * 1000;
    c.attackAnimUntil = now + 420;
    send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana });
    return true;
  }
  function applySkillEffects(c, skillIndex) {
    const char = storedChar(c), skill = SKILLS[char.classId][skillIndex], now = Date.now();
    if (skill.tank) c.tankUntil = now + 4500;
    if (skill.buff) c.buffUntil = now + 8000;
    if (skill.heal) {
      const targets = partyOf(c) ? [...partyOf(c).members].map(id => clients.get(id)).filter(o => o?.player && Math.hypot(o.player.x - c.player.x, o.player.y - c.player.y) <= 300) : [c];
      if (!targets.includes(c)) targets.push(c);
      for (const t of targets) {
        t.player.hp = Math.min(t.player.maxHp, t.player.hp + t.player.maxHp * skill.heal);
        send(t, { type: 'vitals', hp: Math.round(t.player.hp), maxHp: t.player.maxHp, mana: Math.round(t.player.mana), maxMana: t.player.maxMana, healed: true });
        broadcastState(t);
      }
      c.shieldUntil = now + 4200;
    }
  }
  function handleSkill(c, msg) {
    const char = storedChar(c); if (!char) return;
    const skillIndex = int(msg.skillIndex ?? msg.index, 0, 2, -1);
    if (skillIndex < 0 || !useSkillGate(c, skillIndex)) return;
    const skill = SKILLS[char.classId][skillIndex];
    const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
    c.player.aimAngle = aim; c.player.facing = aim;
    if (skill.charge) tryMoveEntity(c.player, Math.cos(aim) * skill.charge, Math.sin(aim) * skill.charge);
    applySkillEffects(c, skillIndex);
    const pointX = clamp(num(msg.x, c.player.x + Math.cos(aim) * 300), 30, WORLD.w - 30);
    const pointY = clamp(num(msg.y, c.player.y + Math.sin(aim) * 300), 30, WORLD.h - 30);
    let targets = [...monsters.values()].filter(m => Date.now() >= m.deadUntil);
    if (skill.radius) targets = targets.filter(m => Math.hypot(m.x - c.player.x, m.y - c.player.y) <= skill.radius + m.radius);
    else if (skill.explode) targets = targets.filter(m => Math.hypot(m.x - pointX, m.y - pointY) <= skill.explode + m.radius && Math.hypot(m.x - c.player.x, m.y - c.player.y) <= skill.range + 160);
    else if (skill.chain) targets = targets.filter(m => Math.hypot(m.x - c.player.x, m.y - c.player.y) <= skill.range).sort((a, b) => Math.hypot(a.x - c.player.x, a.y - c.player.y) - Math.hypot(b.x - c.player.x, b.y - c.player.y)).slice(0, skill.chain);
    else targets = targets.filter(m => Math.hypot(m.x - c.player.x, m.y - c.player.y) <= skill.range + m.radius && angleDiff(aim, Math.atan2(m.y - c.player.y, m.x - c.player.x)) <= (skill.cone || 0.8));
    let hit = 0;
    for (const m of targets) {
      if (domeGate(c, m)) continue;
      applyMonsterDamage(c, m, { mult: skill.mult * (skill.chain ? Math.max(0.5, 1 - hit * 0.11) : 1) });
      hit++;
    }
    broadcastState(c);
  }

  // ---------- Join e despacho de mensagens WS ----------
  function handleJoin(c, msg) {
    const accountKey = storageError ? null : accountKeyFromToken(msg.token);
    if (!accountKey) {
      send(c, { type: 'authError', message: 'Conta não autenticada no servidor. Saia e entre de novo com login e senha.' });
      c.socket.end();
      return;
    }
    const account = store.accounts[accountKey];
    syncSummaries(accountKey);
    let slot = Number.isInteger(msg.slotIndex) ? msg.slotIndex : null;
    if (slot === null && msg.name) slot = account.profile.characters.findIndex(ch => ch && ch.name.toLowerCase() === clean(msg.name, 24).toLowerCase());
    if (slot === null || slot < 0 || slot > 2 || !account.profile.characters[slot]) {
      const alive = account.profile.characters.map((ch, i) => ch ? { slotIndex: i, name: ch.name, classId: ch.classId, level: ch.level } : null).filter(Boolean);
      if (alive.length === 1 && slot === null) slot = alive[0].slotIndex;
      else {
        send(c, { type: 'characterRequired', message: 'Escolha um personagem salvo da conta (slotIndex ou nome). O servidor não aceita personagem inventado no join.', characters: alive });
        return;
      }
    }
    const char = account.profile.characters[slot];
    // sessao duplicada do mesmo personagem: substitui, herdando fantasma em combate
    let inherited = null;
    for (const other of [...clients.values()]) {
      if (other !== c && other.accountKey === accountKey && other.slotIndex === slot && other.player) {
        inherited = { x: other.player.x, y: other.player.y, hp: other.player.hp, mana: other.player.mana, lastCombatAt: other.lastCombatAt || 0, partyId: other.partyId };
        leaveParty(other, false);
        clients.delete(other.id);
        try { other.socket.end(); } catch { /* ja fechado */ }
        broadcast({ type: 'playerLeft', id: other.id, reason: 'sessionReplaced' });
      }
    }
    const d = derived(char);
    c.accountKey = accountKey;
    c.slotIndex = slot;
    c.dead = false;
    c.ghostUntil = 0;
    c.sessionStartedAt = Date.now();
    c.lastMoveAt = Date.now();
    c.lastCombatAt = inherited?.lastCombatAt || 0;
    c.player = {
      account: account.login, name: char.name, classId: char.classId, level: char.level,
      x: inherited ? inherited.x : CITY_CENTER.x + (slot - 1) * 70,
      y: inherited ? inherited.y : CITY_CENTER.y + 180,
      hp: clamp(inherited ? inherited.hp : (char.hp || d.maxHp), 1, d.maxHp), maxHp: d.maxHp,
      mana: clamp(inherited ? inherited.mana : char.mana, 0, d.maxMana), maxMana: d.maxMana,
      facing: char.facing || Math.PI / 2, moveAngle: char.moveAngle || Math.PI / 2, aimAngle: char.aimAngle || Math.PI / 2,
      moving: false, dashing: false, attacking: false,
      petType: null, petX: CITY_CENTER.x, petY: CITY_CENTER.y, petFacing: 0, petMoving: false, petAttacking: false,
    };
    applyPetState(c, { petType: account.server.pets.active });
    refreshGuildMember(accountKey, slot);
    send(c, {
      type: 'welcome', protocol: 2, capabilities: CAPABILITIES, id: c.id, accountId: account.id,
      player: publicPlayer(c), self: publicPlayer(c),
      players: [...clients.values()].map(publicPlayer).filter(Boolean),
      monsters: [...monsters.values()].map(monsterPublic),
      drops: Object.values(store.pendingDrops).map(dropPublic),
      party: null, guild: guildStateFor(accountKey), duel: null,
      market: { listings: marketListingsPublic() },
      memorial: store.memorial.slice(-50).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, at: m.at })),
      profile: publicProfile(accountKey), revision: account.revision || 0, serverTime: Date.now(),
    });
    broadcast({ type: 'playerJoined', player: publicPlayer(c) }, c.id);
    // pendencias da conta: convites de guild, propostas nos meus anuncios e
    // bau de Boss ainda nao aberto sobrevivem a reconexao
    for (const guild of Object.values(store.guilds)) for (const invite of Object.values(guild.invites || {})) {
      if (invite.toAccountKey === accountKey && invite.expiresAt > Date.now()) {
        const from = guild.members[invite.fromAccountKey];
        send(c, { type: 'guildInvite', inviteId: invite.id, guildId: guild.id, guildName: guild.name, fromName: from?.charName || 'Player', expiresAt: invite.expiresAt, invite: { id: invite.id, guildId: guild.id, guildName: guild.name, fromName: from?.charName || 'Player', expiresAt: invite.expiresAt } });
      }
    }
    for (const listing of Object.values(store.market.listings)) {
      if (listing.sellerAccountKey !== accountKey || listing.status !== 'open') continue;
      for (const offer of Object.values(listing.offers || {})) {
        if (offer.status === 'pending' && offer.expiresAt > Date.now())
          send(c, { type: 'tradeProposal', tradeId: offer.id, listingId: listing.id, fromName: offer.buyerName, offerLabel: paymentLabel(offer), listingLabel: itemLabelOf(listing.item, listing.quantity), payment: { items: clone(offer.paymentItems || []), potions: offer.paymentPotions || null }, expiresAt: offer.expiresAt });
      }
    }
    for (const drop of Object.values(store.pendingDrops)) {
      if (drop.bossChest && drop.reservedFor === accountKey && drop.expiresAt > Date.now())
        send(c, { type: 'bossChest', bossChest: { chestId: drop.id, eligible: true, claimed: false, items: drop.item ? [clone(drop.item)] : [], label: 'Baú do Chefe' } });
    }
  }
  function resolveTargetAccount(c, msg) {
    if (msg.targetId) { const t = clients.get(String(msg.targetId)); if (t?.accountKey) return t.accountKey; }
    const byAccountId = clean(msg.targetAccountId || msg.targetId || '', 80);
    if (byAccountId) {
      const entry = Object.entries(store.accounts).find(([, a]) => a.id === byAccountId);
      if (entry) return entry[0];
    }
    const name = clean(msg.targetName || msg.login || msg.account || '', 24).toLowerCase();
    if (!name) return null;
    if (store.accounts[name]) return name;
    const online = [...clients.values()].find(o => o.player && o.player.name.toLowerCase() === name);
    if (online) return online.accountKey;
    const entry = Object.entries(store.accounts).find(([, a]) => a.profile.characters.some(ch => ch && ch.name.toLowerCase() === name));
    return entry ? entry[0] : null;
  }
  const notifyAccount = (accountKey, msg) => { for (const o of clients.values()) if (o.accountKey === accountKey) send(o, msg); };

  function handlePartyTarget(c, msg) {
    const party = partyOf(c); if (!party) return send(c, { type: 'error', message: 'Entre em uma party para marcar alvo.' });
    const netId = clean(msg.netId, 32);
    if (!netId) party.target = null;
    else {
      const m = monsters.get(netId);
      if (!m) return send(c, { type: 'error', message: 'Alvo não existe no servidor.' });
      if (Date.now() < m.deadUntil) return send(c, { type: 'error', message: 'Alvo já morreu. Marque outro.' });
      party.target = { netId, name: m.name, level: m.level, markedBy: c.player.name, at: Date.now() };
    }
    sendParty(party);
    return;
  }
  async function handle(c, msg) {
    await ready;
    if (!isObj(msg) || typeof msg.type !== 'string' || msg.type.length > 40) return;
    if (!rateAllow(c, 'all', 90, 1000)) return;
    if (msg.type === 'join') return handleJoin(c, msg);
    if (!c.player) {
      // guild/mercado tambem funcionam sem personagem no mundo, com token
      if (['guildCreate', 'guildInvite', 'guildRespond', 'guildLeave', 'guildRole', 'guildKick', 'guildTransfer', 'guildDissolve', 'guildPromote', 'guildDemote', 'guildSync', 'marketList', 'marketCreate', 'marketCancel', 'marketOffer', 'marketOfferRespond', 'marketOfferCancel', 'marketSync', 'tradePropose', 'tradeRespond', 'tradeConfirm', 'tradeCancel', 'syncRequest'].includes(msg.type)) {
        const accountKey = c.accountKey || accountKeyFromToken(msg.token);
        if (!accountKey) return send(c, { type: 'authError', message: 'Conta não autenticada no servidor.' });
        c.accountKey = accountKey;
      } else return;
    }
    const accountKey = c.accountKey;
    if (msg.type === 'partyTarget') return handlePartyTarget(c, msg);
    const sendSpecificError = (specificType, message) => {
      if (msg.requestId) send(c, { type: specificType, requestId: msg.requestId, message });
      else send(c, { type: 'error', message });
    };
    switch (msg.type) {
      case 'move': return handleMove(c, msg);
      case 'state': return handleLegacyState(c, msg);
      case 'dash': {
        if (startDash(c, Number.isFinite(+msg.angle) ? +msg.angle : c.player.aimAngle)) broadcastState(c);
        else send(c, { type: 'error', message: 'Dash em cooldown (15s).', dashReadyAt: c.dashReadyAt });
        return;
      }
      case 'attack': return handleAttack(c, msg);
      case 'skill': return handleSkill(c, msg);
      case 'monsterHit': {
        // legado: damage/maxHp/xp/level/boss/x/y do cliente sao ignorados
        return handleAttack(c, { netId: msg.netId, skillIndex: Number.isInteger(msg.skillIndex) ? msg.skillIndex : -1, pet: !!msg.pet, aimAngle: msg.aimAngle });
      }
      case 'monsterSync': return; // posicao de monstro e do servidor agora
      case 'syncRequest': case 'guildSync': case 'marketSync': case 'duelSync': {
        const systems = Array.isArray(msg.systems) ? msg.systems : null;
        const want = name => msg.type === 'syncRequest' ? (!systems || systems.includes(name)) : msg.type === name + 'Sync';
        if (want('guild')) send(c, { type: 'guildState', requestId: msg.requestId || null, guild: guildStateFor(accountKey) });
        if (want('market')) send(c, { type: 'marketState', requestId: msg.requestId || null, listings: marketListingsPublic() });
        if (want('duel')) send(c, { type: 'duelState', requestId: msg.requestId || null, duel: c.player ? duelStateFor(c) : null });
        if (msg.type === 'syncRequest' && want('party')) send(c, { type: 'party', party: partyPayload(partyOf(c)) });
        if (msg.type === 'syncRequest' && want('bossChest')) {
          const drop = Object.values(store.pendingDrops).find(d => d.bossChest && d.reservedFor === accountKey && d.expiresAt > Date.now());
          if (drop) send(c, { type: 'bossChest', bossChest: { chestId: drop.id, eligible: true, claimed: false, items: drop.item ? [clone(drop.item)] : [], label: 'Baú do Chefe' } });
        }
        return;
      }
      case 'playerDamageIntent': {
        // amount do cliente NUNCA e aplicado: dano real vem do tick do
        // servidor. Responde o HP autoritativo atual.
        if (c.player) send(c, { type: 'playerHp', seq: msg.seq ?? null, hp: Math.max(0, Math.round(c.player.hp)), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, level: c.player.level });
        return;
      }
      case 'usePotion': {
        const char = storedChar(c); if (!char) return;
        const kind = msg.kind === 'mp' || msg.kind === 'potMp' ? 'potMp' : 'potHp';
        const now = Date.now();
        c.potReadyAt = c.potReadyAt || {};
        if (now < (c.potReadyAt[kind] || 0)) return send(c, { type: 'error', message: 'Poção em cooldown (10s).' });
        if ((char[kind] || 0) < 1) return send(c, { type: 'error', message: 'Sem poção.' });
        char[kind]--;
        c.potReadyAt[kind] = now + 10000;
        if (kind === 'potHp') c.player.hp = Math.min(c.player.maxHp, c.player.hp + c.player.maxHp * 0.32);
        else c.player.mana = Math.min(c.player.maxMana, c.player.mana + c.player.maxMana * 0.4);
        bumpRevisionLight(accountKey, 'potion');
        saveSoon();
        send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, potHp: char.potHp, potMp: char.potMp });
        broadcastState(c);
        return;
      }
      case 'pickupDrop': case 'dropPickup': case 'bossChestClaim': {
        const isChestClaim = msg.type === 'bossChestClaim';
        const drop = store.pendingDrops[clean(msg.dropId || msg.chestId, 80)];
        const fail = message => {
          if (msg.requestId) send(c, { type: isChestClaim ? 'error' : 'dropRejected', requestId: msg.requestId, dropId: msg.dropId || msg.chestId || null, message });
          else send(c, { type: 'error', message });
        };
        if (!drop) return fail(isChestClaim ? 'Baú do Chefe não encontrado ou já aberto.' : 'Drop não encontrado.');
        if (isChestClaim && !drop.bossChest) return fail('Esse drop não é o Baú do Chefe.');
        if (drop.expiresAt < Date.now()) { delete store.pendingDrops[drop.id]; recomputeLedger(); return fail('Drop expirou.'); }
        if (drop.reservedUntil > Date.now() && drop.reservedFor && drop.reservedFor !== accountKey) return fail('Drop reservado para quem matou.');
        if (drop.bossChest && drop.reservedFor !== accountKey) return fail('Baú individual de outro jogador.');
        // bau do Boss abre pelo painel (individual e reservado); drop comum exige proximidade
        if (!isChestClaim && Math.hypot(drop.x - c.player.x, drop.y - c.player.y) > 140) return fail('Longe demais do drop.');
        const char = storedChar(c); if (!char) return;
        let reward;
        if (drop.type === 'potHp' || drop.type === 'potMp') {
          char[drop.type] = (char[drop.type] || 0) + 1;
          reward = { rewardId: 'drop:' + drop.id, potions: { [drop.type]: 1 } };
        } else {
          registerItem(accountKey, drop.item, 'drop-pickup', { transfer: true });
          if (!deliverToAccount(accountKey, drop.item, drop.item.count || 1, c.slotIndex)) return fail('Mochila e baú cheios.');
          if (['rare', 'epic', 'legendary', 'mythic'].includes(drop.item.rarity)) char.stats.rareItems++;
          reward = { rewardId: (isChestClaim ? 'boss-chest:' : 'drop:') + drop.id, items: [clone(drop.item)] };
        }
        delete store.pendingDrops[drop.id];
        bumpRevisionLight(accountKey, 'drop');
        recomputeLedger();
        saveSoon();
        broadcast({ type: 'dropRemoved', dropId: drop.id, pickerId: c.id });
        send(c, { type: 'dropPicked', dropId: drop.id, label: drop.label });
        if (isChestClaim) send(c, { type: 'bossChestClaimed', requestId: msg.requestId || null, chestId: drop.id, reward });
        else send(c, { type: 'dropClaimed', requestId: msg.requestId || null, dropId: drop.id, reward });
        return;
      }
      case 'chat': {
        if (!rateAllow(c, 'chat', 5, 10000)) return send(c, { type: 'error', message: 'Chat muito rápido. Espere um pouco.' });
        const text = clean(msg.text, 160); if (!text) return;
        broadcast({ type: 'chat', fromId: c.id, name: c.player.name, text, at: Date.now() });
        return;
      }
      case 'partyInvite': {
        if (!rateAllow(c, 'partyInvite', 10, 60000)) return send(c, { type: 'error', message: 'Convites demais. Espere um pouco.' });
        let target = clients.get(String(msg.targetId || ''));
        if (!target && msg.targetName) target = [...clients.values()].find(o => o.player && o.player.name.toLowerCase() === clean(msg.targetName, 24).toLowerCase());
        if (!target || target.id === c.id || !target.player) return send(c, { type: 'error', message: 'Jogador não encontrado online.' });
        if (target.partyId) return send(c, { type: 'error', message: target.player.name + ' já está em uma party.' });
        const mine = partyOf(c);
        if (mine && mine.members.size >= PARTY_CAP) return send(c, { type: 'error', message: 'Party cheia (10).' });
        for (const [id, inv] of partyInvites) if (inv.expiresAt < Date.now()) partyInvites.delete(id);
        if ([...partyInvites.values()].some(i => i.fromId === c.id && i.toId === target.id)) return send(c, { type: 'error', message: 'Convite já pendente para esse jogador.' });
        const invite = { id: 'inv' + (nextId++), fromId: c.id, toId: target.id, expiresAt: Date.now() + 30000 };
        partyInvites.set(invite.id, invite);
        send(target, { type: 'partyInvite', inviteId: invite.id, fromId: c.id, fromName: c.player.name, expiresAt: invite.expiresAt });
        send(c, { type: 'info', message: 'Convite de party enviado para ' + target.player.name + '.' });
        return;
      }
      case 'partyRespond': {
        const invite = partyInvites.get(String(msg.inviteId || ''));
        if (!invite || invite.toId !== c.id || invite.expiresAt < Date.now()) { if (invite) partyInvites.delete(invite.id); return send(c, { type: 'error', message: 'Convite expirado.' }); }
        partyInvites.delete(invite.id);
        const from = clients.get(invite.fromId);
        if (!msg.accept) { if (from) send(from, { type: 'info', message: c.player.name + ' recusou o convite de party.' }); return; }
        if (!from || !from.player) return send(c, { type: 'error', message: 'Quem convidou saiu do jogo.' });
        if (c.partyId && c.partyId !== from.partyId) leaveParty(c);
        let party = partyOf(from);
        if (!party) { party = { id: 'party' + (nextId++), leaderId: from.id, members: new Set([from.id]), target: null }; parties.set(party.id, party); from.partyId = party.id; }
        if (party.members.size >= PARTY_CAP && !party.members.has(c.id)) return send(c, { type: 'error', message: 'Party cheia (10).' });
        party.members.add(c.id); c.partyId = party.id;
        sendParty(party);
        broadcast({ type: 'playerState', player: publicPlayer(c) }, c.id);
        broadcast({ type: 'playerState', player: publicPlayer(from) }, from.id);
        return;
      }
      case 'partyLeave': {
        leaveParty(c); send(c, { type: 'party', party: null });
        broadcast({ type: 'playerState', player: publicPlayer(c) }, c.id);
        return;
      }
      case 'duelInvite': {
        if (!rateAllow(c, 'duelInvite', 10, 60000)) return sendSpecificError('duelError', 'Convites de duelo demais.');
        let target = clients.get(String(msg.targetId || ''));
        if (!target && msg.targetName) target = [...clients.values()].find(o => o.player && o.player.name.toLowerCase() === clean(msg.targetName, 24).toLowerCase());
        if (!target || target.id === c.id || !target.player) return sendSpecificError('duelError', 'Jogador não encontrado online.');
        if (inCity(c.player) || inCity(target.player)) return sendSpecificError('duelError', 'Duelo só fora da cidade.');
        if (Math.hypot(target.player.x - c.player.x, target.player.y - c.player.y) > 700) return sendSpecificError('duelError', 'Longe demais para duelar.');
        if (c.duelId || target.duelId) return sendSpecificError('duelError', 'Um dos dois já está em duelo.');
        if ([...duelInvites.values()].some(i => i.fromId === c.id && i.toId === target.id && i.expiresAt > Date.now())) return sendSpecificError('duelError', 'Convite de duelo já pendente.');
        const invite = { id: 'duelinv' + (nextId++), fromId: c.id, toId: target.id, requestId: msg.requestId || null, expiresAt: Date.now() + 30000 };
        duelInvites.set(invite.id, invite);
        send(target, { type: 'duelInvite', inviteId: invite.id, fromId: c.id, fromName: c.player.name, expiresAt: invite.expiresAt });
        send(c, { type: 'info', requestId: msg.requestId || null, message: 'Convite de duelo enviado para ' + target.player.name + '. Sem permadeath: perdedor fica com 1 HP.' });
        return;
      }
      case 'duelRespond': {
        const invite = duelInvites.get(String(msg.inviteId || ''));
        if (!invite || invite.toId !== c.id || invite.expiresAt < Date.now()) { if (invite) duelInvites.delete(invite.id); return sendSpecificError('duelError', 'Convite de duelo expirado.'); }
        duelInvites.delete(invite.id);
        const from = clients.get(invite.fromId);
        if (!msg.accept) {
          if (from) { send(from, { type: 'info', message: c.player.name + ' recusou o duelo.' }); send(from, { type: 'duelEnded', duelId: null, winnerId: null, permadeath: false, message: c.player.name + ' recusou o duelo.' }); }
          return;
        }
        if (!from?.player || inCity(c.player) || inCity(from.player)) return sendSpecificError('duelError', 'Duelo só fora da cidade, com os dois online.');
        if (c.duelId || from.duelId) return sendSpecificError('duelError', 'Um dos dois já está em duelo.');
        const duel = { id: 'duel' + (nextId++), a: from.id, b: c.id, startedAt: Date.now() };
        duels.set(duel.id, duel);
        from.duelId = duel.id; c.duelId = duel.id;
        send(from, { type: 'duelStart', duelId: duel.id, opponentId: c.id, opponentName: c.player.name });
        send(c, { type: 'duelStart', duelId: duel.id, opponentId: from.id, opponentName: from.player.name });
        send(from, { type: 'duelState', duel: duelStateFor(from) });
        send(c, { type: 'duelState', duel: duelStateFor(c) });
        return;
      }
      case 'duelLeave': case 'duelCancel': {
        const duel = duels.get(c.duelId);
        if (duel && (!msg.duelId || msg.duelId === duel.id)) { endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'desistiu'); return; }
        // cancelar convite pendente enviado por mim
        for (const [id, invite] of duelInvites) {
          if (invite.fromId === c.id && (!msg.requestId || invite.requestId === msg.requestId)) {
            duelInvites.delete(id);
            const target = clients.get(invite.toId);
            if (target) send(target, { type: 'info', message: c.player.name + ' cancelou o convite de duelo.' });
          }
        }
        send(c, { type: 'duelEnded', duelId: null, winnerId: null, permadeath: false, message: 'Convite de duelo cancelado.' });
        return;
      }
      case 'duelAttack': {
        const duel = duels.get(c.duelId);
        if (!duel || (msg.duelId && msg.duelId !== duel.id)) return sendSpecificError('duelError', 'Sem duelo ativo.');
        const opponentId = duel.a === c.id ? duel.b : duel.a;
        return handleAttack(c, { targetType: 'player', targetId: opponentId, skillIndex: Number.isInteger(msg.skillIndex) ? msg.skillIndex : Number.isInteger(msg.index) ? msg.index : msg.kind === 'skill' ? 0 : -1, aimAngle: msg.aimAngle });
      }
      case 'playerDead': {
        // legado: cliente nao decreta morte; servidor confirma pelo HP e
        // somente para a identidade autenticada desta conexao. Nome/slot
        // divergentes nunca finalizam a morte de outra conta nem a propria.
        const claimedName = clean(msg.name, 40);
        const claimedSlot = Number.isInteger(msg.slotIndex) ? msg.slotIndex : c.slotIndex;
        if ((claimedName && claimedName !== c.player.name) || claimedSlot !== c.slotIndex) {
          send(c, { type: 'error', message: 'Morte não confirmada pelo servidor: identidade divergente da conexão autenticada.' });
          send(c, { type: 'correction', x: c.player.x, y: c.player.y, hp: c.player.hp, maxHp: c.player.maxHp, mana: c.player.mana, maxMana: c.player.maxMana });
          return;
        }
        if (c.player.hp <= 0) { finalizeDeath(c, clean(msg.cause, 80) || 'monstro'); return; }
        send(c, { type: 'error', message: 'Morte não confirmada pelo servidor: seu HP autoritativo é ' + Math.round(c.player.hp) + '.' });
        send(c, { type: 'correction', x: c.player.x, y: c.player.y, hp: c.player.hp, maxHp: c.player.maxHp, mana: c.player.mana, maxMana: c.player.maxMana });
        return;
      }
      // ----- guild -----
      case 'guildCreate': case 'guildInvite': case 'guildRespond': case 'guildLeave':
      case 'guildRole': case 'guildKick': case 'guildTransfer': case 'guildDissolve':
      case 'guildPromote': case 'guildDemote': {
        if (!rateAllow(c, 'guild', 30, 60000)) return sendSpecificError('guildError', 'Operações de guild demais. Espere um pouco.');
        const membersBefore = guildOfAccount(accountKey) ? Object.keys(guildOfAccount(accountKey).members) : [];
        const result = await commit(() => {
          if (msg.type === 'guildCreate') return guildCreate(accountKey, msg.name, msg.emblem, c.slotIndex ?? (Number.isInteger(msg.slotIndex) ? msg.slotIndex : null));
          if (msg.type === 'guildInvite') { const t = resolveTargetAccount(c, msg); return t ? guildInvite(accountKey, t) : { ok: false, reason: 'Jogador/conta não encontrado.' }; }
          if (msg.type === 'guildRespond') return guildRespond(accountKey, clean(msg.inviteId, 80), !!msg.accept, c.slotIndex ?? null);
          if (msg.type === 'guildLeave') return guildLeave(accountKey);
          if (msg.type === 'guildRole' || msg.type === 'guildPromote' || msg.type === 'guildDemote') {
            const t = resolveTargetAccount(c, msg);
            const role = msg.type === 'guildPromote' ? 'officer' : msg.type === 'guildDemote' ? 'member' : msg.role;
            return t ? guildSetRole(accountKey, t, role) : { ok: false, reason: 'Membro não encontrado.' };
          }
          if (msg.type === 'guildKick') { const t = resolveTargetAccount(c, msg); return t ? guildKick(accountKey, t) : { ok: false, reason: 'Membro não encontrado.' }; }
          if (msg.type === 'guildTransfer') { const t = resolveTargetAccount(c, msg); return t ? guildTransfer(accountKey, t) : { ok: false, reason: 'Membro não encontrado.' }; }
          return guildDissolve(accountKey);
        });
        if (!result.ok) return sendSpecificError('guildError', result.reason);
        send(c, { type: 'guild', guild: guildStateFor(accountKey), result: { ...result, guild: undefined } });
        send(c, { type: 'guildState', requestId: msg.requestId || null, guild: guildStateFor(accountKey) });
        if (msg.type === 'guildInvite' && result.targetAccountKey && result.invite)
          notifyAccount(result.targetAccountKey, { type: 'guildInvite', inviteId: result.invite.id, guildId: result.invite.guildId, guildName: result.invite.guildName, fromName: result.invite.fromName, expiresAt: result.invite.expiresAt, invite: result.invite });
        if (result.kickedAccountKey) {
          notifyAccount(result.kickedAccountKey, { type: 'guild', guild: null, message: 'Você foi expulso da guild.' });
          notifyAccount(result.kickedAccountKey, { type: 'guildState', guild: null, message: 'Você foi expulso da guild.' });
        }
        // membros afetados recebem o resumo novo (entrou/saiu/cargo/lideranca/dissolucao)
        const affected = new Set([...membersBefore, ...(result.members || []), accountKey]);
        const guildNow = guildOfAccount(accountKey);
        if (guildNow) for (const key of Object.keys(guildNow.members)) affected.add(key);
        for (const key of affected) if (key !== accountKey && key !== result.kickedAccountKey)
          notifyAccount(key, { type: 'guildState', guild: guildStateFor(key) });
        return;
      }
      // ----- mercado -----
      case 'marketList': {
        send(c, { type: 'market', listings: marketListingsPublic() });
        return send(c, { type: 'marketState', requestId: msg.requestId || null, listings: marketListingsPublic() });
      }
      case 'marketCreate': case 'marketCancel': case 'marketOffer': case 'marketOfferRespond': case 'marketOfferCancel':
      case 'tradePropose': case 'tradeRespond': case 'tradeConfirm': case 'tradeCancel': case 'tradeReconcile': {
        if (msg.type === 'tradeReconcile') {
          // cliente avisa divergencia local; servidor responde o estado real
          send(c, { type: 'marketState', listings: marketListingsPublic() });
          return send(c, { type: 'info', message: 'Mercado reconciliado com o servidor.' });
        }
        if (!rateAllow(c, 'market', 30, 60000)) return sendSpecificError(msg.type.startsWith('trade') ? 'tradeError' : 'marketError', 'Operações de mercado demais. Espere um pouco.');
        const listingBefore = msg.listingId ? store.market.listings[clean(msg.listingId, 80)] : null;
        const result = await commit(() => {
          if (msg.type === 'marketCreate') return marketCreateListing(accountKey, { slotIndex: c.slotIndex ?? (Number.isInteger(msg.slotIndex) ? msg.slotIndex : null), sourceType: msg.sourceType, itemId: msg.itemId || msg.item?.id, quantity: msg.quantity, want: msg.want });
          if (msg.type === 'marketCancel') return marketCancelListing(accountKey, clean(msg.listingId, 80));
          if (msg.type === 'marketOffer' || msg.type === 'tradePropose') return marketCreateOffer(accountKey, { listingId: clean(msg.listingId, 80), slotIndex: c.slotIndex ?? (Number.isInteger(msg.slotIndex) ? msg.slotIndex : null), paymentItemIds: msg.paymentItemIds, paymentPotions: msg.paymentPotions });
          if (msg.type === 'marketOfferRespond') return marketRespondOffer(accountKey, { listingId: clean(msg.listingId, 80), offerId: clean(msg.offerId, 80), accept: !!msg.accept });
          if (msg.type === 'tradeRespond') return marketTradeRespond(accountKey, { tradeId: clean(msg.tradeId, 80), accept: !!msg.accept });
          if (msg.type === 'tradeConfirm') return marketTradeConfirm(accountKey, { tradeId: clean(msg.tradeId, 80) });
          if (msg.type === 'tradeCancel') return marketTradeCancel(accountKey, { tradeId: clean(msg.tradeId, 80) });
          return marketCancelOffer(accountKey, { listingId: clean(msg.listingId, 80), offerId: clean(msg.offerId, 80) });
        });
        if (!result.ok) return sendSpecificError(msg.type.startsWith('trade') ? 'tradeError' : 'marketError', result.reason);
        const listings = marketListingsPublic();
        send(c, { type: 'market', listings, result });
        // respostas no protocolo do cliente novo
        if (msg.type === 'marketCreate' && result.listing)
          send(c, { type: 'marketCreated', requestId: msg.requestId || null, listing: result.listing });
        if (msg.type === 'marketCancel')
          send(c, { type: 'marketCancelled', requestId: msg.requestId || null, listingId: result.listingId, returned: result.returned || null });
        if ((msg.type === 'marketOffer' || msg.type === 'tradePropose') && result.offer) {
          send(c, { type: 'tradeProposed', requestId: msg.requestId || null, tradeId: result.offer.id, listingId: result.offer.listingId, message: 'Proposta registrada. Aguardando o outro player.' });
          if (result.sellerAccountKey) notifyAccount(result.sellerAccountKey, {
            type: 'tradeProposal', tradeId: result.offer.id, listingId: result.offer.listingId,
            fromName: result.offer.buyerName,
            offerLabel: paymentLabel({ paymentItems: result.offer.paymentItems, paymentPotions: result.offer.paymentPotions }),
            listingLabel: listingBefore ? itemLabelOf(listingBefore.item, listingBefore.quantity) : 'seu anúncio',
            payment: { items: result.offer.paymentItems, potions: result.offer.paymentPotions },
            expiresAt: result.offer.expiresAt,
          });
          if (result.sellerAccountKey) notifyAccount(result.sellerAccountKey, { type: 'marketOffer', offer: result.offer, listingId: result.offer.listingId });
        }
        if (msg.type === 'tradeRespond' && result.accepted && result.awaitingConfirm) {
          send(c, { type: 'tradeConfirmState', tradeId: result.tradeId, listingId: result.listingId, giveLabel: result.giveLabel, receiveLabel: result.receiveLabel, myConfirmed: false, otherConfirmed: false });
          notifyAccount(result.buyerAccountKey, { type: 'tradeAccepted', tradeId: result.tradeId, listingId: result.listingId, requiresConfirm: true, giveLabel: result.receiveLabel, receiveLabel: result.giveLabel, myConfirmed: false, otherConfirmed: false });
        }
        if (result.completed) {
          // os dois lados recebem o que ganharam (espelho local = perfil do servidor)
          const completedFor = (received) => ({ type: 'tradeCompleted', tradeId: result.tradeId, listingId: result.listingId, received });
          if (accountKey === result.sellerAccountKey) send(c, completedFor(result.sellerReceived));
          else if (accountKey === result.buyerAccountKey) send(c, completedFor(result.buyerReceived));
          if (result.buyerAccountKey && result.buyerAccountKey !== accountKey) notifyAccount(result.buyerAccountKey, completedFor(result.buyerReceived));
          if (result.sellerAccountKey && result.sellerAccountKey !== accountKey) notifyAccount(result.sellerAccountKey, completedFor(result.sellerReceived));
          if (result.buyerAccountKey) notifyAccount(result.buyerAccountKey, { type: 'marketTrade', accepted: true, listingId: result.listingId });
        } else if (msg.type === 'tradeConfirm' && result.confirmed) {
          const mine = accountKey === result.sellerAccountKey ? result.sellerConfirmed : result.buyerConfirmed;
          const other = accountKey === result.sellerAccountKey ? result.buyerConfirmed : result.sellerConfirmed;
          send(c, { type: 'tradeConfirmState', tradeId: result.tradeId, listingId: result.listingId, giveLabel: accountKey === result.sellerAccountKey ? result.giveLabel : result.receiveLabel, receiveLabel: accountKey === result.sellerAccountKey ? result.receiveLabel : result.giveLabel, myConfirmed: mine, otherConfirmed: other });
          const otherKey = accountKey === result.sellerAccountKey ? result.buyerAccountKey : result.sellerAccountKey;
          notifyAccount(otherKey, { type: 'tradeConfirmState', tradeId: result.tradeId, listingId: result.listingId, giveLabel: otherKey === result.sellerAccountKey ? result.giveLabel : result.receiveLabel, receiveLabel: otherKey === result.sellerAccountKey ? result.receiveLabel : result.giveLabel, myConfirmed: other, otherConfirmed: mine });
        }
        if (result.accepted === false && result.buyerAccountKey) {
          notifyAccount(result.buyerAccountKey, { type: 'tradeRejected', tradeId: result.tradeId, listingId: result.listingId, message: 'Proposta de troca recusada. Item reservado devolvido.' });
          notifyAccount(result.buyerAccountKey, { type: 'marketTrade', accepted: false, listingId: result.listingId });
        }
        if ((msg.type === 'tradeCancel' || msg.type === 'marketOfferCancel') && result.tradeId) {
          const otherKey = accountKey === result.buyerAccountKey ? result.sellerAccountKey : result.buyerAccountKey;
          if (otherKey) notifyAccount(otherKey, { type: 'tradeCancelled', tradeId: result.tradeId, listingId: result.listingId, message: 'Troca cancelada. Item reservado devolvido.' });
          if (result.buyerAccountKey && result.buyerAccountKey !== accountKey)
            notifyAccount(result.buyerAccountKey, { type: 'tradeCancelled', tradeId: result.tradeId, listingId: result.listingId, message: 'Troca cancelada. Item reservado devolvido.' });
        }
        for (const cancelled of result.cancelledOffers || [])
          notifyAccount(cancelled.buyerAccountKey, { type: 'tradeCancelled', tradeId: cancelled.tradeId, listingId: result.listingId, message: 'Anúncio encerrado. Item reservado devolvido.' });
        broadcast({ type: 'marketChanged' }, c.id);
        broadcast({ type: 'marketState', listings }, c.id);
        send(c, { type: 'marketState', listings });
        return;
      }
      default:
        return send(c, { type: 'error', message: 'Mensagem desconhecida: ' + msg.type });
    }
  }

  // ---------- Tick autoritativo: monstros, regen, expiracoes, fantasma ----------
  let lastTickAt = Date.now(), tickCount = 0;
  function tick() {
    const now = Date.now();
    const dt = clamp((now - lastTickAt) / 1000, 0, 0.5);
    lastTickAt = now;
    tickCount++;
    const players = [...clients.values()].filter(c => c.player && !c.dead);
    // domo do Boss: contagem de 10s por jogador; sair cancela
    for (const c of players) {
      if (inDome(c.player)) { if (!bossState.domeEnteredAt.has(c.accountKey)) { bossState.domeEnteredAt.set(c.accountKey, now); send(c, { type: 'domeCountdown', seconds: 10 }); } }
      else if (bossState.domeEnteredAt.delete(c.accountKey)) send(c, { type: 'domeCountdown', seconds: null });
    }
    // fantasmas de desconexao em combate: vulneraveis por 10s, sem fuga instantanea
    for (const c of [...clients.values()]) {
      if (c.ghostUntil && now >= c.ghostUntil) {
        persistLiveChar(c);
        leaveParty(c);
        clients.delete(c.id);
        broadcast({ type: 'playerLeft', id: c.id, reason: 'disconnect' });
        saveSoon();
      }
    }
    // regen fora de combate (7s) ou na cidade, igual ao cliente
    for (const c of players) {
      if (now - (c.lastCombatAt || 0) > 7000 || inCity(c.player)) {
        const mult = inCity(c.player) ? 5 : 1;
        const hpBefore = c.player.hp, manaBefore = c.player.mana;
        c.player.hp = Math.min(c.player.maxHp, c.player.hp + c.player.maxHp * 0.007 * mult * dt);
        c.player.mana = Math.min(c.player.maxMana, c.player.mana + c.player.maxMana * 0.018 * mult * dt);
        if (tickCount % 10 === 0 && (Math.abs(c.player.hp - hpBefore) > 0.01 || Math.abs(c.player.mana - manaBefore) > 0.01))
          send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana });
      }
    }
    // monstros
    const aggroCount = new Map();
    for (const m of monsters.values()) if (m.targetId && !m.boss && !m.elite) aggroCount.set(m.targetId, (aggroCount.get(m.targetId) || 0) + 1);
    for (const m of monsters.values()) {
      // morte no meio do tick zera player: revalida a lista viva
      for (let i = players.length - 1; i >= 0; i--) if (!players[i].player || players[i].dead) players.splice(i, 1);
      if (m.deadUntil && now >= m.deadUntil) {
        m.deadUntil = 0; m.hp = m.maxHp; m.x = m.homeX; m.y = m.homeY; m.killerId = null; m.targetId = null;
        broadcast({ type: 'monsterRespawn', netId: m.netId, hp: m.hp, maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y) });
      }
      if (now < m.deadUntil) continue;
      let target = m.targetId ? clients.get(m.targetId) : null;
      if (target && (!target.player || target.dead || inCity(target.player) || Math.hypot(target.player.x - m.homeX, target.player.y - m.homeY) > (m.boss ? BOSS_DOME.r + 200 : 1100))) target = null;
      if (m.boss) {
        const inside = players.filter(c => inDome(c.player) && now - (bossState.domeEnteredAt.get(c.accountKey) || now) >= BOSS_DOME.countdownMs);
        if (!inside.length) {
          target = null;
          if (m.hp < m.maxHp && now - m.lastDamageAt > 3000) {
            m.hp = m.maxHp; m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear();
            broadcast({ type: 'monsterHp', netId: m.netId, hp: m.hp, maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), reset: true });
          }
        } else if (!target || !inside.includes(target)) target = inside.sort((a, b) => Math.hypot(a.player.x - m.x, a.player.y - m.y) - Math.hypot(b.player.x - m.x, b.player.y - m.y))[0];
      } else if (!target) {
        const candidates = players.filter(c => !inCity(c.player) && Math.hypot(c.player.x - m.x, c.player.y - m.y) <= m.aggro && (m.elite || (aggroCount.get(c.id) || 0) < 3));
        if (candidates.length) target = candidates.sort((a, b) => Math.hypot(a.player.x - m.x, a.player.y - m.y) - Math.hypot(b.player.x - m.x, b.player.y - m.y))[0];
      }
      m.targetId = target ? target.id : null;
      if (!target) {
        m.state = 'idle'; m.pendingAttack = null;
        const homeDist = Math.hypot(m.homeX - m.x, m.homeY - m.y);
        if (homeDist > 4) {
          const step = Math.min(homeDist, m.speed * dt);
          m.x += (m.homeX - m.x) / homeDist * step;
          m.y += (m.homeY - m.y) / homeDist * step;
          if (homeDist - step <= 4 && m.hp < m.maxHp && !m.boss) { m.hp = m.maxHp; m.contribAccount.clear(); m.contribParty.clear(); }
        }
        continue;
      }
      m.state = 'chase';
      const dist = Math.hypot(target.player.x - m.x, target.player.y - m.y);
      if (m.pendingAttack) {
        if (now >= m.pendingAttack.at) {
          const victim = clients.get(m.pendingAttack.targetId);
          m.pendingAttack = null;
          if (victim?.player && Math.hypot(victim.player.x - m.x, victim.player.y - m.y) <= (m.range + m.radius + 30) * 1.35)
            damagePlayer(victim, m.damage * (0.9 + rng() * 0.2), m.name, m.level, { boss: m.boss });
        }
      } else if (dist <= m.range + m.radius + 10 && now >= m.nextAttackAt) {
        m.nextAttackAt = now + m.attackCd * 1000;
        m.pendingAttack = { targetId: target.id, at: now + m.windup * 1000 };
      } else if (dist > (m.ranged ? m.range * 0.8 : m.range * 0.85)) {
        const step = m.speed * dt;
        const nx = m.x + (target.player.x - m.x) / dist * step;
        const ny = m.y + (target.player.y - m.y) / dist * step;
        if (m.boss) {
          if (Math.hypot(nx - BOSS_DOME.x, m.y - BOSS_DOME.y) <= BOSS_DOME.r - m.radius) m.x = nx;
          if (Math.hypot(m.x - BOSS_DOME.x, ny - BOSS_DOME.y) <= BOSS_DOME.r - m.radius) m.y = ny;
        } else {
          const cityBox = (x, y) => x > WORLD.city.x - 26 && x < WORLD.city.x + WORLD.city.w + 26 && y > WORLD.city.y - 26 && y < WORLD.city.y + WORLD.city.h + 26;
          if (isWalkable(nx, m.y, 10) && !cityBox(nx, m.y)) m.x = nx;
          if (isWalkable(m.x, ny, 10) && !cityBox(m.x, ny)) m.y = ny;
        }
      }
      if (tickCount % 5 === 0) broadcast({ type: 'monsterSync', netId: m.netId, x: Math.round(m.x), y: Math.round(m.y), state: m.state, hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp });
    }
    // expiracoes leves
    if (tickCount % 50 === 0) {
      for (const [id, inv] of partyInvites) if (inv.expiresAt < now) partyInvites.delete(id);
      for (const [id, inv] of duelInvites) if (inv.expiresAt < now) duelInvites.delete(id);
      let dirty = false;
      for (const [id, drop] of Object.entries(store.pendingDrops)) if (drop.expiresAt < now) { delete store.pendingDrops[id]; broadcast({ type: 'dropRemoved', dropId: id, expired: true }); dirty = true; }
      for (const listing of Object.values(store.market.listings)) for (const offer of Object.values(listing.offers || {})) {
        if (['pending', 'accepted'].includes(offer.status) && offer.expiresAt < now) { returnOfferPayment(offer); offer.status = 'expired'; bumpRevision(offer.buyerAccountKey, 'market'); notifyAccount(offer.buyerAccountKey, { type: 'tradeExpired', tradeId: offer.id, listingId: listing.id, message: 'Proposta expirou. Item reservado devolvido.' }); dirty = true; }
      }
      for (const guild of Object.values(store.guilds)) for (const [id, inv] of Object.entries(guild.invites || {})) if (inv.expiresAt < now) { delete guild.invites[id]; dirty = true; }
      if (dirty) { recomputeLedger(); saveSoon(); }
    }
    if (tickCount % 300 === 0) { for (const c of players) persistLiveChar(c); saveSoon(); }
  }
  const tickTimer = setInterval(() => { try { tick(); } catch (err) { console.error('Erro no tick:', err); } }, tickMs);
  if (tickTimer.unref) tickTimer.unref();

  // ---------- HTTP ----------
  const authFailures = new Map();
  const server = http.createServer(async (req, res) => {
    const url = new URL(req.url, 'http://localhost');
    const json = (status, payload) => { res.writeHead(status, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' }); res.end(JSON.stringify(payload)); };
    const readBody = (maxBytes = 3_000_000) => new Promise((resolve, reject) => {
      const chunks = []; let size = 0;
      req.on('data', chunk => { size += chunk.length; if (size > maxBytes) { reject(new Error('too-large')); req.destroy(); } else chunks.push(chunk); });
      req.on('end', () => { try { resolve(chunks.length ? JSON.parse(Buffer.concat(chunks).toString('utf8')) : {}); } catch { reject(new Error('bad-json')); } });
      req.on('error', reject);
    });
    const bearer = () => String(req.headers.authorization || '').replace(/^Bearer\s+/i, '');
    if (url.pathname === '/health') return json(storageError ? 503 : 200, { ok: !storageError, protocol: 2, players: [...clients.values()].filter(c => c.player).length, savedAccounts: Object.keys(store.accounts).length, guilds: Object.keys(store.guilds).length, marketListings: Object.values(store.market.listings).filter(l => l.status === 'open').length, monsters: monsters.size, storage: storageMode, persistent: storageMode === 'external', storageOk: !storageError, schemaVersion: STORE_SCHEMA_VERSION, storeRevision, lastBackupAt: lastBackupAt || null, recovered: storageRecovered, migrated: storageMigrated });
    if (url.pathname.startsWith('/api/')) {
      try {
        await ready;
        if (req.method === 'GET' && url.pathname === '/api/auth/status') return json(storageError ? 503 : 200, { ok: !storageError, serverAccounts: true, protocol: 2, capabilities: CAPABILITIES, storage: storageMode, persistent: storageMode === 'external', reason: storageError ? 'Banco de contas indisponível no momento.' : undefined });
        if (url.pathname.startsWith('/api/admin/')) {
          if (!isAdmin(req)) return json(403, { ok: false, reason: 'Administração do banco não autorizada.' });
          if (storageError) return json(503, { ok: false, reason: 'Banco de contas indisponível no momento.' });
          if (req.method === 'GET' && url.pathname === '/api/admin/status') {
            return json(200, { ok: true, storage: storageMode, persistent: storageMode === 'external', schemaVersion: STORE_SCHEMA_VERSION, storeRevision, savedAccounts: Object.keys(store.accounts).length, guilds: Object.keys(store.guilds).length, marketListings: Object.values(store.market.listings).filter(l => l.status === 'open').length, lastBackupAt: lastBackupAt || null, recovered: storageRecovered, migrated: storageMigrated });
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/export') {
            res.writeHead(200, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store', 'content-disposition': 'attachment; filename="wohg-backup.json"' });
            return res.end(lastPersistedText || serializeStore(storeRevision, lastBackupAt));
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/backup') {
            const result = await withMutation(() => saveStore({ forceBackup: true }));
            return json(200, { ok: true, storeRevision: result.storeRevision, backupWritten: result.backupWritten, lastBackupAt });
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/import') {
            const body = await readBody(12_000_000);
            if (body.confirm !== 'IMPORTAR') return json(400, { ok: false, reason: 'Confirmação de importação ausente.' });
            const text = typeof body.store === 'string' ? body.store : JSON.stringify(body.store || {});
            let parsed;
            try { parsed = parseStoreText(text); } catch { return json(400, { ok: false, reason: 'Arquivo de banco inválido ou checksum não confere.' }); }
            const result = await withMutation(async () => {
              const previous = { store: clone(store), storeRevision, lastBackupAt, lastPersistedText };
              try {
                adoptParsed(parsed, previous.lastPersistedText);
                // revisao continua monotonica a partir do estado atual (o
                // backup do estado anterior nao pode parecer mais novo)
                storeRevision = previous.storeRevision;
                lastBackupAt = previous.lastBackupAt;
                lastPersistedText = previous.lastPersistedText;
                return await saveStore({ forceBackup: true });
              } catch (err) {
                if (!err || err.code !== 'STORE_CONFLICT') {
                  store = previous.store; storeRevision = previous.storeRevision;
                  lastBackupAt = previous.lastBackupAt; lastPersistedText = previous.lastPersistedText;
                }
                throw err;
              }
            });
            if (parsed.migrated) storageMigrated = true;
            sessions.clear();
            for (const client of clients.values()) {
              client.player = null; client.dead = true; // nao grava personagem velho por cima do import
              send(client, { type: 'authError', message: 'Banco restaurado pelo administrador. Entre de novo.' });
              try { client.socket.end(); } catch { /* socket morto */ }
            }
            return json(200, { ok: true, importedAccounts: Object.keys(parsed.raw.accounts).length, storeRevision: result.storeRevision });
          }
          return json(404, { ok: false, reason: 'Rota administrativa não encontrada.' });
        }
        if (storageError) return json(503, { ok: false, reason: 'Banco de contas indisponível no momento. Tente de novo em instantes.' });
        if (req.method === 'GET' && url.pathname === '/api/world/monsters') return json(200, { ok: true, monsters: [...monsters.values()].map(monsterPublic), bossDome: BOSS_DOME, bossFirstKillAt: store.boss.firstKillAt, tribute: store.boss.tribute.map(({ accountKey, ...rest }) => rest) });
        if (req.method === 'GET' && url.pathname === '/api/memorial') return json(200, { ok: true, memorial: store.memorial.slice(-200).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, levelReached: m.level, at: m.at })) });
        if (req.method === 'GET' && url.pathname === '/api/guilds') return json(200, { ok: true, guilds: Object.values(store.guilds).map(guildSummary) });
        if (req.method === 'GET' && url.pathname === '/api/market/listings') return json(200, { ok: true, listings: Object.values(store.market.listings).filter(l => l.status === 'open').sort((a, b) => b.createdAt - a.createdAt).map(listingPublic) });
        if (req.method === 'POST' && (url.pathname === '/api/auth/register' || url.pathname === '/api/auth/login')) {
          const body = await readBody();
          const valid = validateAccountInput(body.login, body.password);
          if (!valid.ok) return json(400, { ok: false, reason: valid.reason });
          const failKey = (req.socket.remoteAddress || '') + ':' + valid.key;
          const failures = authFailures.get(failKey);
          if (failures && failures.count >= 10 && failures.until > Date.now()) return json(429, { ok: false, reason: 'Tentativas demais. Espere alguns minutos.' });
          if (url.pathname.endsWith('/register')) {
            if (body.password !== body.confirmPassword) return json(400, { ok: false, reason: 'As senhas não conferem.' });
            const salt = crypto.randomBytes(16).toString('hex');
            const account = { id: 'srv-' + crypto.randomBytes(8).toString('hex'), login: valid.login, salt, hash: hashServerPassword(body.password, salt), algo: 'scrypt', createdAt: Date.now(), profile: emptyProfile(), revision: 0, updatedAt: Date.now(), server: { deaths: 0, pets: emptyPets(), bossVisualGranted: false } };
            const result = await commit(() => {
              if (store.accounts[valid.key]) return { ok: false, status: 409, reason: 'Esse login já existe. Entre com sua senha ou escolha outro login.' };
              store.accounts[valid.key] = account; syncSummaries(valid.key); return { ok: true };
            });
            if (!result.ok) {
              if (result.conflict && store.accounts[valid.key]) return json(409, { ok: false, reason: 'Esse login já existe. Entre com sua senha ou escolha outro login.' });
              return json(result.status === 409 && !result.conflict ? 409 : 503, { ok: false, reason: result.conflict ? 'Não consegui salvar a conta no banco. Tente de novo.' : result.reason });
            }
            return json(201, authPayload(valid.key, createSession(valid.key)));
          }
          const account = store.accounts[valid.key];
          if (!account) hashServerPassword(body.password, '0'.repeat(32)); // mesmo custo do login errado
          if (!account || !passwordMatches(body.password, account)) {
            const f = authFailures.get(failKey) || { count: 0, until: 0 };
            f.count++; f.until = Date.now() + 5 * 60 * 1000;
            authFailures.set(failKey, f);
            return json(401, { ok: false, reason: 'Login ou senha incorretos.' });
          }
          authFailures.delete(failKey);
          return json(200, authPayload(valid.key, createSession(valid.key)));
        }
        const accountKey = accountKeyFromToken(bearer());
        if (!accountKey) return json(401, { ok: false, reason: 'Sessão expirada. Entre de novo com login e senha.' });
        const account = store.accounts[accountKey];
        if (req.method === 'GET' && url.pathname === '/api/auth/me') return json(200, { ok: true, user: { id: account.id, login: account.login }, profile: publicProfile(accountKey), revision: account.revision || 0, protocol: 2, capabilities: CAPABILITIES });
        if (req.method === 'POST' && url.pathname === '/api/auth/logout') { sessions.delete(tokenHash(bearer())); return json(200, { ok: true }); }
        if (req.method === 'GET' && url.pathname === '/api/profile') return json(200, { ok: true, profile: publicProfile(accountKey), revision: account.revision || 0 });
        if (req.method === 'PUT' && url.pathname === '/api/profile') {
          const body = await readBody();
          if (!isObj(body.profile) || JSON.stringify(body.profile).length > 2_000_000) return json(400, { ok: false, reason: 'Perfil inválido ou grande demais.' });
          // sem baseRevision so vale para conta nova/vazia: sobrescrever perfil
          // existente exige a revisao atual (cliente real sempre envia)
          if ((body.baseRevision === undefined && ((account.revision || 0) > 0 || profileHasData(account.profile))) || (body.baseRevision !== undefined && body.baseRevision !== (account.revision || 0)))
            return json(409, { ok: false, reason: 'Perfil mudou no servidor. Recarregando a versão salva.', profile: publicProfile(accountKey), revision: account.revision || 0 });
          const result = await commit(() => {
            // recheca dentro da fila: dois PUTs simultaneos da mesma revisao,
            // so o primeiro grava; o segundo conflita com a versao fresca
            const fresh = store.accounts[accountKey];
            if (!fresh) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo com login e senha.' };
            if ((body.baseRevision === undefined && ((fresh.revision || 0) > 0 || profileHasData(fresh.profile))) || (body.baseRevision !== undefined && body.baseRevision !== (fresh.revision || 0)))
              return { ok: false, status: 409, profileConflict: true, reason: 'Perfil mudou no servidor. Recarregando a versão salva.' };
            const reconciled = reconcileProfile(accountKey, body.profile);
            fresh.revision = (fresh.revision || 0) + 1;
            fresh.updatedAt = Date.now();
            syncSummaries(accountKey);
            return { ok: true, revision: fresh.revision, savedAt: fresh.updatedAt, profile: publicProfile(accountKey), corrections: reconciled.corrections };
          });
          if (!result.ok) {
            if ((result.profileConflict || result.conflict) && store.accounts[accountKey])
              return json(409, { ok: false, reason: 'Perfil mudou no servidor. Recarregando a versão salva.', profile: publicProfile(accountKey), revision: store.accounts[accountKey].revision || 0 });
            return json(result.status || 503, { ok: false, reason: result.reason });
          }
          return json(200, result);
        }
        if (req.method === 'GET' && url.pathname === '/api/guild') {
          const guild = guildOfAccount(accountKey);
          const invites = Object.values(store.guilds).flatMap(g => Object.values(g.invites || {}).filter(i => i.toAccountKey === accountKey && i.expiresAt > Date.now()).map(i => ({ id: i.id, guildId: g.id, guildName: g.name, expiresAt: i.expiresAt })));
          return json(200, { ok: true, guild: guildSummary(guild), invites });
        }
        if (req.method === 'POST' && url.pathname.startsWith('/api/guild')) {
          const body = await readBody();
          const action = url.pathname.slice('/api/guild'.length);
          const targetKey = () => {
            const name = clean(body.targetName || body.login || body.account || '', 24).toLowerCase();
            if (store.accounts[name]) return name;
            const entry = Object.entries(store.accounts).find(([, a]) => a.profile.characters.some(ch => ch && ch.name.toLowerCase() === name));
            return entry ? entry[0] : null;
          };
          const result = await commit(() => {
            if (action === '' || action === '/create') return guildCreate(accountKey, body.name, body.emblem, Number.isInteger(body.slotIndex) ? body.slotIndex : null);
            if (action === '/invite') { const t = targetKey(); return t ? guildInvite(accountKey, t) : { ok: false, reason: 'Jogador/conta não encontrado.' }; }
            if (action === '/respond') return guildRespond(accountKey, clean(body.inviteId, 80), !!body.accept, Number.isInteger(body.slotIndex) ? body.slotIndex : null);
            if (action === '/leave') return guildLeave(accountKey);
            if (action === '/role') { const t = targetKey(); return t ? guildSetRole(accountKey, t, body.role) : { ok: false, reason: 'Membro não encontrado.' }; }
            if (action === '/kick') { const t = targetKey(); return t ? guildKick(accountKey, t) : { ok: false, reason: 'Membro não encontrado.' }; }
            if (action === '/transfer') { const t = targetKey(); return t ? guildTransfer(accountKey, t) : { ok: false, reason: 'Membro não encontrado.' }; }
            if (action === '/dissolve') return guildDissolve(accountKey);
            return { ok: false, reason: 'Rota não encontrada.', status: 404 };
          });
          if (!result.ok) return json(result.status || 400, { ok: false, reason: result.reason });
          if (result.targetAccountKey && result.invite) notifyAccount(result.targetAccountKey, { type: 'guildInvite', inviteId: result.invite.id, guildId: result.invite.guildId, guildName: result.invite.guildName, fromName: result.invite.fromName, expiresAt: result.invite.expiresAt, invite: result.invite });
          return json(200, { ok: true, guild: guildSummary(guildOfAccount(accountKey)), result: { ...result, guild: undefined } });
        }
        if (req.method === 'GET' && url.pathname === '/api/market/offers') {
          const incoming = [], outgoing = [];
          for (const listing of Object.values(store.market.listings)) for (const offer of Object.values(listing.offers || {})) {
            if (!['pending', 'accepted'].includes(offer.status)) continue;
            const pub = { id: offer.id, listingId: listing.id, buyerName: offer.buyerName, sellerName: listing.sellerName, paymentItems: clone(offer.paymentItems), paymentPotions: offer.paymentPotions, expiresAt: offer.expiresAt };
            if (listing.sellerAccountKey === accountKey) incoming.push(pub);
            if (offer.buyerAccountKey === accountKey) outgoing.push(pub);
          }
          return json(200, { ok: true, incoming, outgoing });
        }
        if ((req.method === 'POST' || req.method === 'DELETE') && url.pathname.startsWith('/api/market')) {
          const body = req.method === 'POST' ? await readBody() : {};
          const parts = url.pathname.split('/').filter(Boolean); // api, market, ...
          const result = await commit(() => {
            if (req.method === 'POST' && url.pathname === '/api/market/listings')
              return marketCreateListing(accountKey, { slotIndex: Number.isInteger(body.slotIndex) ? body.slotIndex : null, sourceType: body.sourceType, itemId: body.itemId, quantity: body.quantity, want: body.want });
            if (parts[2] === 'listings' && parts[3] && (req.method === 'DELETE' || parts[4] === 'cancel'))
              return marketCancelListing(accountKey, clean(parts[3], 80));
            if (parts[2] === 'listings' && parts[3] && parts[4] === 'offers')
              return marketCreateOffer(accountKey, { listingId: clean(parts[3], 80), slotIndex: Number.isInteger(body.slotIndex) ? body.slotIndex : null, paymentItemIds: body.paymentItemIds, paymentPotions: body.paymentPotions });
            if (parts[2] === 'offers' && parts[3] && parts[4] === 'respond') {
              const listing = Object.values(store.market.listings).find(l => l.offers?.[parts[3]]);
              return listing ? marketRespondOffer(accountKey, { listingId: listing.id, offerId: clean(parts[3], 80), accept: !!body.accept }) : { ok: false, reason: 'Proposta não encontrada.' };
            }
            if (parts[2] === 'offers' && parts[3] && parts[4] === 'cancel') {
              const listing = Object.values(store.market.listings).find(l => l.offers?.[parts[3]]);
              return listing ? marketCancelOffer(accountKey, { listingId: listing.id, offerId: clean(parts[3], 80) }) : { ok: false, reason: 'Proposta não encontrada.' };
            }
            return { ok: false, reason: 'Rota não encontrada.', status: 404 };
          });
          if (!result.ok) return json(result.status || 400, { ok: false, reason: result.reason });
          if (result.sellerAccountKey && result.offer) notifyAccount(result.sellerAccountKey, { type: 'marketOffer', offer: result.offer });
          if (result.buyerAccountKey) notifyAccount(result.buyerAccountKey, { type: 'marketTrade', accepted: result.accepted, listingId: result.listingId });
          broadcast({ type: 'marketChanged' });
          return json(200, { ok: true, result, listings: Object.values(store.market.listings).filter(l => l.status === 'open').map(listingPublic), profile: publicProfile(accountKey), revision: account.revision || 0 });
        }
        return json(404, { ok: false, reason: 'Rota não encontrada.' });
      } catch (err) {
        return json(err && err.message === 'too-large' ? 413 : 400, { ok: false, reason: 'Pedido inválido.' });
      }
    }
    let file = url.pathname === '/' ? 'index.html' : decodeURIComponent(url.pathname.slice(1));
    const full = path.normalize(path.join(ROOT, file));
    const baseName = path.basename(full);
    const dataResolved = path.resolve(dataFile);
    if (!(full === ROOT || full.startsWith(ROOT + path.sep)) || full === dataResolved || full.startsWith(dataResolved + '.backup-') || full.startsWith(dataResolved + '.tmp-') || baseName.startsWith('.') || baseName.startsWith('server-data.json') || baseName === 'wohg-backup.json' || !fs.existsSync(full) || fs.statSync(full).isDirectory()) { res.writeHead(404); return res.end('Não encontrado'); }
    res.writeHead(200, { 'content-type': MIME[path.extname(full)] || 'application/octet-stream', 'cache-control': 'no-cache' });
    fs.createReadStream(full).pipe(res);
  });
  server.on('close', () => clearInterval(tickTimer));

  server.on('upgrade', (req, socket) => {
    const key = req.headers['sec-websocket-key'];
    if (!key) return socket.destroy();
    const accept = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
    socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
    const client = { id: 'p' + (nextId++), socket, player: null, partyId: null, accountKey: null, slotIndex: null, buffer: Buffer.alloc(0), fragments: [], fragmentBytes: 0 };
    clients.set(client.id, client);
    socket.on('data', chunk => {
      client.buffer = Buffer.concat([client.buffer, chunk]);
      if (client.buffer.length > 262144) { socket.destroy(); return; }
      for (;;) {
        const buf = client.buffer; if (buf.length < 2) break;
        const fin = !!(buf[0] & 0x80), opcode = buf[0] & 0x0f, masked = !!(buf[1] & 0x80);
        let len = buf[1] & 0x7f, offset = 2;
        if (len === 126) { if (buf.length < 4) break; len = buf.readUInt16BE(2); offset = 4; }
        else if (len === 127) { if (buf.length < 10) break; len = Number(buf.readBigUInt64BE(2)); offset = 10; }
        if (len > 65536) { socket.destroy(); return; }
        const maskLen = masked ? 4 : 0;
        if (buf.length < offset + maskLen + len) break;
        let payload = buf.subarray(offset + maskLen, offset + maskLen + len);
        if (masked) { const mask = buf.subarray(offset, offset + 4); payload = Buffer.from(payload.map((b, i) => b ^ mask[i % 4])); }
        client.buffer = buf.subarray(offset + maskLen + len);
        if (opcode === 8) { socket.end(encodeControl(8)); return; }
        if (opcode === 9) { socket.write(encodeControl(10, payload)); continue; }
        if (opcode === 10) continue;
        client.fragments.push(payload);
        client.fragmentBytes += payload.length;
        if (client.fragmentBytes > 65536) { socket.destroy(); return; }
        if (!fin) continue;
        const text = Buffer.concat(client.fragments).toString('utf8');
        client.fragments = []; client.fragmentBytes = 0;
        try { handle(client, JSON.parse(text)).catch(err => console.error('Erro ao tratar mensagem:', err)); } catch { /* mensagem invalida ignorada */ }
      }
    });
    const cleanup = () => {
      if (!clients.has(client.id)) return;
      const inCombat = client.player && !inCity(client.player) && Date.now() - (client.lastCombatAt || 0) < 10000;
      if (inCombat && !client.ghostUntil) {
        // desconectar em combate nao e fuga: personagem fica vulneravel 10s
        client.ghostUntil = Date.now() + 10000;
        send(client, { type: 'info', message: 'Desconexão em combate: personagem vulnerável por 10 segundos.' });
        return;
      }
      if (client.player) persistLiveChar(client);
      leaveParty(client);
      if (client.duelId) { const duel = duels.get(client.duelId); if (duel) endDuel(duel, duel.a === client.id ? duel.b : duel.a, 'desconectou'); }
      bossState.domeEnteredAt.delete(client.accountKey);
      clients.delete(client.id);
      broadcast({ type: 'playerLeft', id: client.id });
      saveSoon();
    };
    socket.on('close', cleanup);
    socket.on('error', cleanup);
  });

  const snapshotStore = () => {
    const snap = clone(store);
    for (const account of Object.values(snap.accounts)) { delete account.hash; delete account.salt; }
    return snap;
  };
  return {
    server, clients, parties, monsters, dataFile, ready, storageMode,
    get guilds() { return store.guilds; },
    get market() { return store.market; },
    get memorial() { return store.memorial; },
    get tombstones() { return store.tombstones; },
    snapshotStore,
    saveStore,
    getStoreState: () => ({ schemaVersion: STORE_SCHEMA_VERSION, storeRevision, lastBackupAt, recovered: storageRecovered, migrated: storageMigrated, savedAccounts: Object.keys(store.accounts).length, storageOk: !storageError }),
  };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const port = Number(process.argv[2] || process.env.PORT || 8765);
  const { server, dataFile, storageMode } = createGameServer();
  server.listen(port, '0.0.0.0', () => {
    console.log('War of the Holy Grail - servidor autoritativo');
    console.log(storageMode === 'external' ? 'Contas e personagens salvos no banco externo configurado por variável de ambiente.' : 'Contas e personagens salvos em: ' + dataFile);
    console.log('Neste computador: http://localhost:' + port);
    for (const list of Object.values(os.networkInterfaces())) for (const net of list || []) {
      if (net.family === 'IPv4' && !net.internal) console.log('Na mesma rede Wi-Fi/cabo, amigos abrem: http://' + net.address + ':' + port);
    }
    console.log('Deixe esta janela aberta enquanto jogam. Ctrl+C encerra.');
  });
}
