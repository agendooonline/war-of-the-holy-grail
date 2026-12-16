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
// Regras duras: sem moeda; monstro so da XP/drop raro; permadeath TEMPORARIAMENTE
// DESATIVADO (PERMADEATH_ENABLED=false, ordem do Marcelo 2026-12-16): morrer
// para mob volta para a cidade com HP/mana cheios, sem apagar personagem,
// itens, XP, guild ou ranking e sem registrar no memorial. Religar a flag
// restaura o permadeath (apaga so o personagem; bau/anuncios/guild/pets/
// memorial ficam na conta). Duelo nunca teve permadeath. 6 biomas (sexto
// e o do Boss); velocidade base 340 (Destreza ate 408); dash cd 15s; parede de nivel; pets so de mob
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
//  Revive admin por morte injusta: snapshot privado no memorial + backups;
//  endpoint nunca expoe conta/login e recusa parcial sem allowPartial.
//  Detalhes e limites honestos em DATABASE.md.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import os from 'node:os';
import zlib from 'node:zlib';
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
// Permadeath desligado temporariamente (Marcelo, 2026-12-16). Com false,
// morte normal (mob/boss) = respawn na cidade, HP/mana cheios, personagem,
// itens, XP, guild e ranking intactos, sem memorial/tombstone. O caminho de
// permadeath continua inteiro em finalizeDeath: religar e so voltar p/ true
// aqui e nos clientes (index.html e multiplayer-client.js). Duelo e revive
// admin nao dependem desta flag.
const PERMADEATH_ENABLED = false;
const CITY_RESPAWN = { x: CITY_CENTER.x, y: CITY_CENTER.y + 180 };
const CENTRAL_ISLAND = { x: 7500, y: 7500, r: 1550 };
const BIOME_ISLAND_RADIUS = 2150, BIOME_CENTER_DISTANCE = 4700;
const PLAYER_SPEED = 340, DASH_SPEED = 980, DASH_MS = 240, DASH_CD_MS = 15000;
// Mestre Kaito *** (Chefe do Mapa 1, integrado): base 340, estagio final 585 (nem player full Destreza a 408 foge). Sem marca de fase.
const KAITO_BASE_SPEED = 340, KAITO_FINAL_SPEED = 585;
// Destreza acelera o movimento, identico ao cliente: bonus suave, teto +20% (408).
// x = Destreza acima dos 5 iniciais; t=min(x,200)/200; bonus=20%*(2t-t*t). Dex 5=340, 105=391, 205+=408.
function dexMoveBonus(dex) { const t = Math.min(Math.max((dex || 5) - 5, 0), 200) / 200; return .20 * (2 * t - t * t); }
function moveSpeedForDex(dex) { return PLAYER_SPEED * (1 + dexMoveBonus(dex)); }
// Teto de velocidade de ataque do MAPA LIBERADO no servidor (mundo unico):
// mapa N teto 5*N x. Abriu p/ o servidor, libera p/ todos na hora.
function attackSpeedCapForMap(map) { return 5 * Math.max(1, Math.floor(map || 1)); }
function attackSpeedMultiplier(dex, map = 1) { return Math.min(1 + Math.max(0, (dex || 5) - 5) * 0.012, attackSpeedCapForMap(map)); }
// Mesmo modelo de movimento do cliente (index.html): aceleracao, freio, boost
// de curva/reversao e integracao trapezoidal. Servidor autoritativo andando
// instantaneo fazia a correcao puxar o jogador na partida e na parada.
const PLAYER_ACCEL = 5400, PLAYER_BRAKE = 6400, PLAYER_RADIUS = 23;
// Solidos deterministicos da cidade, espelho do cliente: casas e os 4 NPCs.
// (Decor de bioma e aleatorio no cliente e continua so local.)
const CITY_HOUSES = [[-430,-430],[-150,-455],[150,-455],[430,-430],[-455,-150],[455,-150],[-455,150],[455,150],[-430,390],[-150,430],[150,430],[430,390]]
  .map(([dx, dy]) => ({ x: CITY_CENTER.x + dx - 70, y: CITY_CENTER.y + dy - 55, w: 140, h: 110 }));
const CITY_NPCS = [[-260,-120],[260,-120],[-260,150],[260,150]]
  .map(([dx, dy]) => ({ x: CITY_CENTER.x + dx, y: CITY_CENTER.y + dy }));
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
// Decor solido deterministico, espelho exato do makeWorld do cliente
// (hash2, mesma grade/rolls/r/s por hash). Antes o decor era aleatorio por
// cliente e so existia no offline: online atravessava tronco e pedra.
// So os solidos ficam guardados; _i conta todo decor p/ mesma ordem de
// resolucao do cliente.
function hash2(x, y) { const h = Math.sin(x * 127.1 + y * 311.7) * 43758.5453; return h - Math.floor(h); }
const NON_SOLID_DECOR = new Set(['bush', 'grass', 'flowers', 'mushroom', 'bones', 'dune', 'reeds', 'lilypad', 'snowdrift', 'emberrock', 'banner']);
const DECOR_KIND_BY_BIOME = { forest: 'tree', desert: 'cactus', swamp: 'swamp', snow: 'pine', darkforest: 'darktree', bosslands: 'bossrock', central: 'tree' };
const DECOR_GRID = (() => {
  const grid = new Map(); let idx = 0;
  const push = d => { d._i = idx++; if (NON_SOLID_DECOR.has(d.kind)) return;
    const k = Math.floor(d.x / 1000) + ':' + Math.floor(d.y / 1000);
    if (!grid.has(k)) grid.set(k, []); grid.get(k).push(d); };
  const biomeIdAt = (x, y) => {
    if (Math.abs(x - CITY_CENTER.x) <= WORLD.city.w / 2 && Math.abs(y - CITY_CENTER.y) <= WORLD.city.h / 2) return 'city';
    if (bridgeAt(x, y)) return 'bridge';
    const isl = islandAt(x, y); if (isl) return isl.id;
    if (Math.hypot(x - CITY_CENTER.x, y - CITY_CENTER.y) <= CENTRAL_ISLAND.r) return 'central';
    return 'water';
  };
  for (let gx = 220; gx < WORLD.w - 160; gx += 255) for (let gy = 220; gy < WORLD.h - 160; gy += 255) {
    const x = gx + (hash2(gx, gy) - .5) * 190, y = gy + (hash2(gy, gx) - .5) * 190;
    const biomeId = biomeIdAt(x, y);
    const isLand = Math.hypot(x - CENTRAL_ISLAND.x, y - CENTRAL_ISLAND.y) <= CENTRAL_ISLAND.r || !!islandAt(x, y);
    if (!isLand || biomeId === 'city') continue;
    if (BIOMES.some(b => Math.hypot(x - b.landing.x, y - b.landing.y) < 330)) continue;
    if (bridgeAt(x, y)) continue;
    const roll = hash2(gx * 3, gy * 7);
    const secondary = { forest: ['flowers', 'mushroom', 'grass'], desert: ['bones', 'dune', 'ruin'], swamp: ['reeds', 'lilypad', 'mushroom'], snow: ['ice', 'snowdrift', 'crystal'], darkforest: ['crystal', 'deadwood', 'mushroom'], bosslands: ['emberrock', 'obsidian', 'banner'] }[biomeId] || ['grass'];
    const dr = (salt, a, b) => a + hash2(gx + salt * 131.7, gy - salt * 57.3) * (b - a);
    if (roll < .50) push({ x, y, r: dr(1, 28, 52), kind: DECOR_KIND_BY_BIOME[biomeId] });
    else if (roll < .72) push({ x, y, r: dr(3, 18, 40), kind: secondary[Math.floor(hash2(x * 5, y * 3) * secondary.length)] });
    else if (roll < .88) push({ x, y, r: dr(5, 20, 42), kind: 'rock' });
    else push({ x, y, r: dr(7, 18, 34), kind: hash2(x, y) > .5 ? 'bush' : 'grass' });
    if (hash2(gx * 11, gy * 13) < .62) {
      const cx = x + (hash2(gx, gy * 3) - .5) * 230, cy = y + (hash2(gx * 5, gy) - .5) * 230;
      const cLand = Math.hypot(cx - CENTRAL_ISLAND.x, cy - CENTRAL_ISLAND.y) <= CENTRAL_ISLAND.r || !!islandAt(cx, cy);
      if (cLand && !bridgeAt(cx, cy) && !BIOMES.some(b => Math.hypot(cx - b.landing.x, cy - b.landing.y) < 300)) {
        const small = { forest: ['grass', 'flowers', 'mushroom', 'bush'], desert: ['bones', 'grass', 'rock'], swamp: ['reeds', 'mushroom', 'grass'], snow: ['ice', 'grass', 'rock'], darkforest: ['mushroom', 'crystal', 'grass'], bosslands: ['emberrock', 'bones', 'rock'] }[biomeId] || ['grass'];
        push({ x: cx, y: cy, r: 14 + hash2(gx + 1181.3, gy - 515.7) * 16, kind: small[Math.floor(hash2(cx, cy) * small.length)] });
      }
    }
  }
  return grid;
})();
export const DECOR_SOLIDS = [...DECOR_GRID.values()].flat().sort((a, b) => a._i - b._i);
const inDome = p => { if (!p) return false; const dx = p.x - BOSS_DOME.x, dy = p.y - BOSS_DOME.y; return dx * dx + dy * dy <= BOSS_DOME.r * BOSS_DOME.r; };

const CLASSES = {
  warrior: { name: 'Guerreiro', range: 168, rate: 0.62, damage: 24, main: 'forca', eff: 1.4, projectile: 0, projectileR: 0 },
  archer: { name: 'Arqueira', range: 560, rate: 0.48, damage: 20, main: 'destreza', eff: 1.35, projectile: 760, projectileR: 6 },
  mage: { name: 'Mago', range: 520, rate: 0.72, damage: 27, main: 'inteligencia', eff: 1.45, projectile: 620, projectileR: 10 },
  // Marcelo 2026-12-16: Sacerdote melee. Dano vem de Forca (eff 1,45, base 24);
  // Fe nao da dano, so cura, buff e mana (derived). Devoção segue secundaria de dano.
  priest: { name: 'Sacerdote', range: 178, rate: 0.66, damage: 24, main: 'forca', eff: 1.45, projectile: 0, projectileR: 0 },
};
// Combate: mesmos números do cliente (index.html). Básico ranged é projétil
// manual nos dois lados; melee usa o mesmo cone de 1.15 rad.
const MELEE_CONE = 1.15, PROJECTILE_RANGE_BONUS = 140, PROJECTILE_SPAWN_OFFSET = 24, TELEGRAPH_MIN_MS = 550;
// Skills: mesmos numeros do solo (index.html useSkill). Ranged de skill e
// projetil simulado igual ao basico (velocidade/raio/vida do cliente), nao
// cone hitscan: mira manual pode errar online igual ao solo. radiusExact =
// solo mede dist<radius sem somar o raio do mob.
const SKILLS = {
  warrior: [{ name: 'Corte em Arco', mana: 12, cd: 5, mult: 1.65, range: 150, cone: 1.35 }, { name: 'Investida', mana: 16, cd: 8, mult: 1.45, range: 170, radius: 105, charge: 230, slow: 2 }, { name: 'Grito de Provocação', mana: 20, cd: 12, mult: 0.75, range: 340, radius: 340, radiusExact: true, tank: true }],
  archer: [{ name: 'Flecha Perfurante', mana: 12, cd: 5, mult: 1.8, range: 700, projectile: { speed: 980, r: 8, life: 1.2, pierce: true } }, { name: 'Tiro em Leque', mana: 18, cd: 7, mult: 0.95, range: 700, fan: 5, projectile: { speed: 820, r: 7, life: 1.1 } }, { name: 'Flecha de Gelo', mana: 16, cd: 8, mult: 1.55, range: 700, slow: 3.5, projectile: { speed: 900, r: 9, life: 1.1 } }],
  mage: [{ name: 'Bola de Fogo', mana: 18, cd: 6, mult: 1.7, range: 700, explode: 120, projectile: { speed: 650, r: 14, life: 1.4 } }, { name: 'Raio em Cadeia', mana: 22, cd: 8, mult: 1.65, range: 560, chain: 4 }, { name: 'Nova de Gelo', mana: 24, cd: 11, mult: 1.55, range: 260, radius: 220, slow: 3 }],
  priest: [{ name: 'Cura em Área', mana: 22, cd: 9, mult: 1.05, range: 280, radius: 230, radiusExact: true, heal: 0.34 }, { name: 'Bênção de Dano', mana: 18, cd: 14, mult: 0.9, range: 300, radius: 240, radiusExact: true, buff: true }, { name: 'Luz Sagrada', mana: 26, cd: 10, mult: 2.25, range: 700, explode: 150, delayMs: 450 }],
};
const skillUnlock = (i, accelerated) => accelerated ? [1, 3, 6][i] : [1, 20, 40][i];
const MONSTER_TYPES = {
  goblin: { name: 'Goblin Saqueador', hp: 330, damage: 30, speed: 184, range: 62, xp: 30, radius: 22, attackCd: 1.3, windup: 0.5, defense: 4, aggro: 150 },
  wolf: { name: 'Lobo da Floresta', hp: 275, damage: 34, speed: 268, range: 58, xp: 33, radius: 21, attackCd: 1.05, windup: 0.38, defense: 2, aggro: 180 },
  cultist: { name: 'Cultista Sombrio', hp: 300, damage: 38, speed: 138, range: 410, xp: 44, radius: 22, attackCd: 1.9, windup: 0.7, ranged: true, defense: 3, aggro: 160 },
  spider: { name: 'Aranha Venenosa', hp: 260, damage: 32, speed: 248, range: 56, xp: 36, radius: 20, attackCd: 1.0, windup: 0.36, defense: 2, aggro: 160 },
  brute: { name: 'Brutamontes', hp: 470, damage: 40, speed: 126, range: 72, xp: 52, radius: 30, attackCd: 1.65, windup: 0.65, defense: 7, aggro: 140 },
  shaman: { name: 'Xamã Sombrio', hp: 285, damage: 41, speed: 144, range: 430, xp: 50, radius: 22, attackCd: 2.0, windup: 0.75, ranged: true, defense: 3, aggro: 160 },
  ogre: { name: 'Mestre Kaito ***', hp: 2600, damage: 58, speed: 340, range: 150, xp: 900, radius: 58, attackCd: 1.65, windup: 0.82, boss: true, defense: 18, aggro: 620 },
};
// Calor invisivel da batalha do Mestre Kaito, mesma curva do cliente:
// velocidade 340 -> 585 px/s, ataque ate 1,9x, dano ate 1,62x no estagio
// final. Sem marca, nome ou porcentagem de fase na interface.
const BOSS_HEAT_TIERS = [
  { tier: 1, speedMult: 1, attackMult: 1, damageMult: 1, patternMult: 1, telegraphMult: 1 },
  { tier: 2, speedMult: 1.12, attackMult: 1.15, damageMult: 1.08, patternMult: 0.9, telegraphMult: 0.95 },
  { tier: 3, speedMult: 1.28, attackMult: 1.35, damageMult: 1.2, patternMult: 0.8, telegraphMult: 0.9 },
  { tier: 4, speedMult: 1.48, attackMult: 1.6, damageMult: 1.38, patternMult: 0.7, telegraphMult: 0.85 },
  { tier: 5, speedMult: 1.72, attackMult: 1.9, damageMult: 1.62, patternMult: 0.62, telegraphMult: 0.8 },
];
const BOSS_PATTERN_SETS = ['Correção do mestre', 'Duelo em meio à guerra', 'Última lição'];
function bossHeatTier(m) { const h = Math.max(0, Math.min(100, m?.heat || 0)); return BOSS_HEAT_TIERS[h >= 82 ? 4 : h >= 60 ? 3 : h >= 38 ? 2 : h >= 18 ? 1 : 0]; }
function applyBossHeat(m, delta = 0) {
  if (!m?.boss) return null;
  m.heat = Math.max(0, Math.min(100, (m.heat || 0) + delta));
  const info = bossHeatTier(m); m.heatTier = info.tier;
  m.speed = (m.baseSpeed || 340) * info.speedMult;
  m.attackCd = (m.baseAttackCd || 1.65) / info.attackMult;
  m.damage = (m.baseDamage || m.damage) * info.damageMult;
  m.windup = Math.max(0.72, (m.baseWindup || 0.82) * info.telegraphMult);
  return info;
}

const SPAWN_PER_BIOME = 130;
const SPAWN_CATEGORY_QUOTA = { common: 114, elite: 10, mini: 4, boss: 2 };
// Marcelo 2026-12-15: mob comum do mesmo nivel custa 12 a 15 hits basicos
// desde o inicio. HP nasce do dano esperado do jogador (build de referencia
// 60% atributo principal + equipamento normal parcial), nao de um numero solto:
// conforme atributo e item sobem de nivel, o HP do mob sobe junto e o custo
// em hits se mantem. Elite 35 a 40 hits na media (minimo 30), mini 60 a 65
// na media, Boss de bioma e Chefe do Mapa acima disso. Detalhe e
// tabela em BALANCEAMENTO-HITS.md, prova em hits-balance-test.mjs.
// Marcelo 2026-12-15 (depois do teste com skills): +15% de HP em TODOS os
// mobs, porque as pessoas vao usar skill. Dano do mob cai 5% para a luta
// 15% mais longa nao virar morte certa (custo total ainda sobe ~9%).
const MONSTER_HIT_TARGET = { goblin: 13.6, wolf: 12.9, cultist: 13.3, spider: 12.6, brute: 14.6, shaman: 13.1, ogre: 104 };
const MONSTER_HP_MULT = 1.15;
const MONSTER_CATEGORIES = {
  common: { stars: 0, hp: 1, damage: 1, xp: 1, defense: 0, radius: 1, speed: 1, respawn: [15, 35] },
  elite: { stars: 1, hp: 2.78, damage: 1.05, xp: 3, defense: 3, radius: 1.08, speed: 1.05, attackCdMult: 1.4, aggroMult: 0.8, respawn: [120, 240] },
  mini: { stars: 2, hp: 4.76, damage: 1.15, xp: 7, defense: 5, radius: 1.14, speed: 1.02, attackCdMult: 1.7, aggroMult: 0.75, respawn: [480, 900] },
  boss: { stars: 3, hp: 4.95, damage: 0.9, xp: 15, defense: 6, radius: 1.2, speed: 0.98, attackCdMult: 1.55, aggroMult: 0.85, respawn: [1500, 2700] },
  mapBoss: { stars: 3, hp: 1, damage: 1, xp: 1, defense: 0, radius: 1, speed: 1, respawn: [86400, 86400] },
};
// Dano basico medio esperado por hit, media das 4 classes na build de
// referencia, sem equipamento: 34,73 no nivel 1 e +4,125 por nivel.
// Sacerdote melee 2026-12-16 bate acima dessa media de proposito (risco
// melee + cura): HP do mob NAO sobe junto, senao o buff dela punia as
// outras classes (Arqueira Nv1 estourava o teto de hits do teste).
const referenceHitDamage = level => 34.73 + 4.125 * (Math.max(1, level) - 1);
// Equipamento normal parcial (set incompleto, sem arma perfeita): multiplica
// o dano basico esperado. Nivel 1 sem item = 1, nivel 10 = 1,17, nivel 50 =
// 1,47, mapas seguintes sobem devagar com raridade, fortificacao e gemas.
const referenceGearFactor = level => 1 + 0.55 * (1 - Math.exp(-(Math.max(1, level) - 1) / 25)) + 0.08 * Math.log1p(Math.max(0, level - 50) / 50);
// Critico medio esperado das 4 classes na build de referencia (Arqueira sobe
// com Destreza ate o teto de 60, as outras ficam em 6,75).
function referenceCritFactor(level) {
  const mainAttr = 5 + Math.round(0.6 * (5 + 5 * (Math.max(1, level) - 1)));
  const avgCrit = (3 * 6.75 + Math.min(60, 5 + 0.35 * mainAttr)) / 4;
  return 1 + avgCrit / 100 * 0.75;
}
const monsterCategoryOf = (type, category, elite = false) =>
  MONSTER_TYPES[type]?.boss ? 'mapBoss' : (MONSTER_CATEGORIES[category] && category !== 'mapBoss' ? category : elite ? 'elite' : 'common');
const monsterStars = category => MONSTER_CATEGORIES[category]?.stars || 0;
const monsterDisplayName = (baseName, category) => {
  const clean = String(baseName || 'Monstro').replace(/\s*\*+\s*$/, '').replace(/^👑\s*Elite:\s*/i, '');
  const stars = monsterStars(category);
  return clean + (stars ? ' ' + '*'.repeat(stars) : '');
};
const categoryLevelFor = (biome, baseLevel, category) =>
  category === 'boss' ? biome.maxLevel + 10 : category === 'mini' ? biome.maxLevel + 2 : category === 'elite' ? biome.maxLevel + 1 : baseLevel;
function monsterCombatModifiers(monsterOrCategory, monsterLevel, playerLevel) {
  const category = typeof monsterOrCategory === 'string' ? monsterOrCategory : monsterOrCategory?.category;
  const diff = monsterLevel - playerLevel;
  if (category !== 'boss') return levelDiffModifiers(diff);
  // Boss *** de bioma e encontro de party: nivel exibido e teto+10, mas a
  // parede comum nao pode torna-lo imune a party do teto do bioma. Dano
  // causado usa no maximo diff+2; dano recebido usa no maximo diff 0.
  // Mob comum/elite/mini seguem a parede integral, sem afrouxar.
  const dealt = levelDiffModifiers(Math.min(diff, 2));
  const taken = levelDiffModifiers(Math.min(diff, 0));
  return { ...dealt, damageTaken: taken.damageTaken, effectiveDiff: Math.min(diff, 2) };
}
function monsterStats(type, level, categoryOrElite = false) {
  const base = MONSTER_TYPES[type], l = Math.max(1, level);
  const category = monsterCategoryOf(type, typeof categoryOrElite === 'string' ? categoryOrElite : null, categoryOrElite === true);
  const cat = MONSTER_CATEGORIES[category];
  const defense = base.defense + (l - 1) * (base.boss ? 1.1 : 0.9) + cat.defense;
  // HP = hits alvo x dano esperado por hit ja descontando defesa do mob,
  // chance de acerto do mesmo nivel (96%) e critico medio. Assim o custo em
  // hits fica estavel conforme o dano do jogador cresce com nivel e item.
  const expectedHit = referenceHitDamage(l) * referenceGearFactor(l) * referenceCritFactor(l) * 0.96 * (100 / (100 + defense));
  const hp = Math.round((MONSTER_HIT_TARGET[type] || 13.5) * expectedHit * cat.hp * MONSTER_HP_MULT);
  // Dano do mob: escala 16% por nivel acompanhando HP e defesa do jogador,
  // com base 20% menor porque a luta agora dura mais hits. O custo total de
  // HP por abate sobe, sem cada mob comum custar metade da vida jogando bem.
  const damage = base.damage * 0.76 * (1 + (l - 1) * 0.16) * cat.damage;
  const xp = Math.round(base.xp * (1 + (l - 1) * 0.45) * cat.xp);
  return { hp, damage, xp, defense };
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
// Marcelo 2026-12-16: dificuldade x20 para upar (era x12), igual ao cliente.
// Migracao proporcional: personagem antigo mantem level e fracao da barra;
// xp dentro do nivel e total sao convertidos por 20/12 uma unica vez
// (xpCurveVersion=20), sem perder item, kill, ponto ou atributo.
const XP_CURVE_VERSION = 20;
const xpForLevel = level => Math.round(2000 * Math.pow(level, 1.35));
const xpForLevelV12 = level => Math.round(1200 * Math.pow(level, 1.35));
const migrateXpV12toV20 = (level, xp) => level >= MAX_LEVEL ? 0 : Math.min(xpForLevel(level) - 1, Math.round(clamp(num(xp), 0, xpForLevelV12(level) - 1) * XP_CURVE_VERSION / 12));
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
function derived(char, unlockedMap = 1) {
  const a = char.attrs, cls = CLASSES[char.classId] || CLASSES.warrior;
  const e = { damage: 0, defense: 0, hp: 0, mana: 0, main: 0, crit: 0 };
  for (const item of Object.values(char.equipment || {})) if (item) { const s = itemEffectiveStats(item); for (const k in e) e[k] += s[k] || 0; }
  const mainValue = a[cls.main] + e.main + (char.classId === 'priest' ? a.devocao * 0.45 : 0);
  // Fe do Sacerdote: cura e buff com teto, mana em maxMana. Nunca dano.
  // Base igual ao antigo com Fe 5 (cura 34%, buff x1,35); teto cura 50%, buff x1,50.
  const feExtra = Math.max(0, a.fe - 5);
  const healPct = 0.34 + Math.min(0.16, feExtra * 0.0016);
  const buffMult = 1.35 + Math.min(0.15, feExtra * 0.0015);
  return {
    maxHp: Math.round(125 + a.vitalidade * 13 + a.defesa * 2 + e.hp),
    maxMana: Math.round(62 + a.inteligencia * 4 + a.fe * 5 + e.mana),
    damage: cls.damage + mainValue * cls.eff + e.damage, healPct, buffMult,
    defense: a.defesa * 0.75 + e.defense,
    crit: clamp(5 + a.destreza * 0.35 + e.crit, 5, 60),
    rate: cls.rate / attackSpeedMultiplier(a.destreza, unlockedMap),
    attackSpeedMult: attackSpeedMultiplier(a.destreza, unlockedMap), attackSpeedCap: attackSpeedCapForMap(unlockedMap), unlockedMap,
    moveSpeed: moveSpeedForDex(a.destreza), moveBonusPct: dexMoveBonus(a.destreza) * 100,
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
  const names = { weapon: { warrior: 'Espada', archer: 'Arco', mage: 'Cajado', priest: 'Maça Sagrada' }, offhand: { warrior: 'Escudo', archer: 'Aljava', mage: 'Orbe', priest: 'Relicário' }, helmet: ['Elmo', 'Capuz', 'Tiara'], armor: ['Armadura', 'Manto', 'Couraça'], gloves: ['Luvas', 'Manoplas'], boots: ['Botas', 'Sandálias'], amulet: ['Amuleto'], earring: ['Brinco'], ring: ['Anel'], bracelet: ['Braçadeira'] };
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
    visual_guardian: { kind: 'visual_boss', name: 'Manto do Último Guardião', desc: 'Item visual exclusivo do Mestre Kaito. Vendável entre jogadores.', rarity: 'mythic', stackable: false, locked: true },
    visual_boss: { name: '👑 Coroa Carmesim do Primeiro Abate', desc: 'Item visual exclusivo da primeira derrota do Chefe do Mapa. Vendável entre jogadores.', rarity: 'mythic', stackable: false, locked: true },
  };
  if (kind === 'gem') {
    const gem = GEM_TYPES[Math.floor(rng() * GEM_TYPES.length)], gemLevel = rng() < 0.92 ? 1 : 2;
    return normalizeItem({ ...base, gem, gemLevel });
  }
  return normalizeItem({ ...base, ...(defs[kind] || { name: 'Item misterioso' }) });
}
// Marcelo (2026-12-16): drop 3x mais dificil que a tabela anterior,
// EXCETO pocao. Equipamento, gema, material e especial (comum/elite/
// mini/boss de bioma/Chefe do Mapa) sao divididos por 3. Pocao e a
// excecao mantendo a taxa antiga, sem aumentar: comum no mesmo nivel
// tem 6,67% no total (4,5% HP + 2,17% mana, media de 1 a cada 15
// monstros), elite/
// mini/boss de bioma mantem 14% e Chefe do Mapa mantem 40%, taxas de
// pocao anteriores ao x3. E porcentagem pura, sem garantia a cada 15
// monstros e sem garantia por contagem: pode cair duas seguidas ou passar de 15 sem cair.
// Diferenca de nivel continua multiplicando a pocao e o resto.
// Garantias fora desta tabela nao mudam: bau individual do Chefe para
// party qualificada e item visual da primeira morte continuam garantidos.
const DROP_DIFFICULTY = 3;
const POTION_DROP_RATE = 0.0667; // comum, mesmo nivel: 4,5% HP + 2,17% mana
function dropRates(diff, elite, boss) {
  const levelMod = levelDiffModifiers(diff).drop;
  const mod = levelMod / DROP_DIFFICULTY;
  if (boss) return { potHp: 0.25 * levelMod, potMp: 0.15 * levelMod, equipment: 0.60 * mod, material_tear: 0.20 * mod, material_sun: 0.08 * mod, gem: 0.25 * mod, reset: 0.03 * mod, chest_expansion: 0.02 * mod, elixir_damage: 0.10 * mod, food: 0.10 * mod, pliers: 0.05 * mod };
  if (elite) return { potHp: 0.09 * levelMod, potMp: 0.05 * levelMod, equipment: 0.04 * mod, material_tear: 0.012 * mod, material_sun: 0.004 * mod, gem: 0.018 * mod, reset: 0.002 * mod, chest_expansion: 0.001 * mod, elixir_damage: 0.008 * mod, food: 0.008 * mod, pliers: 0.003 * mod };
  return { potHp: 0.045 * levelMod, potMp: 0.0217 * levelMod, equipment: 0.008 * mod, material_tear: 0.0025 * mod, material_sun: 0.0008 * mod, gem: 0.0035 * mod, reset: 0.0005 * mod, chest_expansion: 0.0003 * mod, elixir_damage: 0.002 * mod, food: 0.002 * mod, pliers: 0.0005 * mod };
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
// 3 slots normais de criacao. O indice 3 e slot EXTRA permanente, criado
// somente pelo revive administrativo por bug/lag nosso: nunca libera
// criacao normal de 4o personagem (reconcileProfile rejeita) e so aparece
// no perfil enquanto ocupado.
const NORMAL_CHARACTER_SLOTS = 3;
const REVIVE_EXTRA_SLOT = 3;
const MAX_CHARACTER_SLOTS = 4;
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
  const migratedXp = raw.xpCurveVersion >= XP_CURVE_VERSION ? (level >= MAX_LEVEL ? 0 : clamp(num(raw.xp), 0, xpForLevel(level) - 1)) : migrateXpV12toV20(level, raw.xp);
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
    xp: migratedXp, xpCurveVersion: XP_CURVE_VERSION,
    // Sacerdote antigo (sem priestBuildVersion) ganha 1 redistribuicao gratis:
    // a build de Fe nao quebra, ele escolhe quanto vai para Forca/Fé.
    priestBuildVersion: raw.classId === 'priest' ? 2 : 0,
    priestFreeRespec: raw.classId === 'priest' && (!(raw.priestBuildVersion >= 2) || raw.priestFreeRespec === true),
    points: 0, attrs,
    x: clamp(num(raw.x, CITY_CENTER.x), 30, WORLD.w - 30), y: clamp(num(raw.y, CITY_CENTER.y + 180), 30, WORLD.h - 30),
    radius: 23, hp: clamp(num(raw.hp, 1), 0, 10_000_000), mana: clamp(num(raw.mana, 0), 0, 10_000_000),
    potHp: int(raw.potHp, 0, 100000, 0), potMp: int(raw.potMp, 0, 100000, 0),
    inventory, equipment,
    createdAt: int(raw.createdAt, 0, Date.now() + 86400000, 0) || Date.now(),
    kills: int(raw.kills, 0, 100_000_000, 0),
    buffUntil: 0, playSeconds: int(raw.playSeconds, 0, 100_000_000, 0),
    stats: { elites: int(stats.elites, 0, 10_000_000, 0), bossKills: int(stats.bossKills, 0, 100000, 0), bridges: isObj(stats.bridges) ? Object.fromEntries(Object.entries(stats.bridges).slice(0, 16).map(([k, v]) => [clean(k, 24), !!v])) : {}, rareItems: int(stats.rareItems, 0, 10_000_000, 0), drops: int(stats.drops, 0, 100_000_000, 0), deaths: 0 },
    tutorial: isObj(raw.tutorial) ? { step: int(raw.tutorial.step, 0, 99, 0), done: !!raw.tutorial.done, skipped: !!raw.tutorial.skipped } : { step: 0, done: level > 1, skipped: false },
    slotIndex, reviveExtra: slotIndex === REVIVE_EXTRA_SLOT && raw.reviveExtra === true, facing: num(raw.facing, Math.PI / 2), aimAngle: num(raw.aimAngle, Math.PI / 2), moveAngle: num(raw.moveAngle, Math.PI / 2),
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
    return { items: (Array.isArray(raw.items) ? raw.items : []).slice(0, 10000).map(normalizeItem).filter(Boolean), capacity }; // overflow nunca corta item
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
// Checksum canonico rapido: MESMO texto canonico e MESMO hash de antes
// (chaves ordenadas; store antigo e rollback continuam lendo), sem clonar o
// payload via JSON e sem map/join/JSON.stringify por token. Formato do
// objeto (itens/personagens repetem) cacheia pares chave+prefixo ordenados.
// Medido num store sintetico de 2,9MB: ~123ms -> ~76ms so de checksum, e o
// clone removido economiza outros ~38ms por save.
const canonicalShapeCache = new Map();
function canonicalShape(obj) {
  const keys = Object.keys(obj);
  const sig = keys.length + ':' + keys[0] + ':' + keys[keys.length - 1];
  let list = canonicalShapeCache.get(sig);
  if (list) for (const entry of list)
    if (entry.keys.length === keys.length && entry.keys.every((k, i) => k === keys[i])) return entry;
  const entry = { keys, pairs: [...keys].sort().map(k => [k, JSON.stringify(k) + ':']) };
  if (!list) { list = []; canonicalShapeCache.set(sig, list); }
  if (canonicalShapeCache.size < 512) list.push(entry);
  return entry;
}
const CANONICAL_SAFE_STR = /^[^\u0000-\u001f"\\\ud800-\udfff]*$/;
function canonicalPrimitive(v) {
  const t = typeof v;
  if (t === 'string') return CANONICAL_SAFE_STR.test(v) ? '"' + v + '"' : JSON.stringify(v);
  if (t === 'number') return Number.isFinite(v) ? String(v) : 'null';
  if (t === 'boolean') return v ? 'true' : 'false';
  return 'null';
}
function writeCanonical(parts, value) {
  if (value === null || value === undefined) { parts.push('null'); return; }
  if (Array.isArray(value)) {
    parts.push('[');
    for (let i = 0; i < value.length; i++) {
      if (i) parts.push(',');
      const v = value[i];
      if (v !== null && typeof v === 'object') writeCanonical(parts, v);
      else parts.push(canonicalPrimitive(v));
    }
    parts.push(']');
    return;
  }
  if (isObj(value)) {
    parts.push('{');
    let first = true;
    for (const [k, prefix] of canonicalShape(value).pairs) {
      const v = value[k];
      if (v === undefined || typeof v === 'function') continue; // igual ao JSON gravado
      if (!first) parts.push(',');
      first = false;
      parts.push(prefix);
      if (v !== null && typeof v === 'object') writeCanonical(parts, v);
      else parts.push(canonicalPrimitive(v));
    }
    parts.push('}');
    return;
  }
  parts.push(canonicalPrimitive(value));
}
const canonicalHash = value => {
  const parts = [];
  writeCanonical(parts, value);
  return crypto.createHash('sha256').update(parts.join('')).digest('hex');
};
// Sem clone: o checksum so le o payload, nunca muta.
const storePayloadOf = (src, storeRevision) => ({
  schemaVersion: STORE_SCHEMA_VERSION, storeRevision,
  accounts: src.accounts, guilds: src.guilds, market: src.market,
  memorial: src.memorial, tombstones: src.tombstones, items: src.items,
  stackTotals: src.stackTotals, pendingDrops: src.pendingDrops, boss: src.boss, world: src.world,
});
const storeChecksum = payload => canonicalHash(payload);
// Formula antiga da frente de banco: checksum so sobre accounts sanitizadas.
const legacyDbChecksum = (storeRevision, accounts) =>
  canonicalHash({ schemaVersion: STORE_SCHEMA_VERSION, storeRevision, accounts });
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
  // Um buffer so (sem Buffer.concat de header+payload a cada mensagem).
  const payloadLen = Buffer.byteLength(text);
  const headerLen = payloadLen < 126 ? 2 : payloadLen < 65536 ? 4 : 10;
  const frame = Buffer.allocUnsafe(headerLen + payloadLen);
  frame[0] = 0x81;
  if (headerLen === 2) frame[1] = payloadLen;
  else if (headerLen === 4) { frame[1] = 126; frame.writeUInt16BE(payloadLen, 2); }
  else { frame[1] = 127; frame.writeBigUInt64BE(BigInt(payloadLen), 2); }
  frame.write(text, headerLen);
  return frame;
}
const encodeControl = (opcode, payload = Buffer.alloc(0)) => Buffer.concat([Buffer.from([0x80 | opcode, payload.length]), payload]);


// ---------- Spawn misturado e respawn aleatorio ----------
// Catalogo inicial deterministico (mesmo netId cliente/servidor), mas sem
// faixa de nivel: posicao, nivel, tipo e categoria sao embaralhados.
function spawnSeededRng(seedText) {
  let h = 2166136261;
  for (const ch of String(seedText)) { h ^= ch.codePointAt(0); h = Math.imul(h, 16777619); }
  return () => { h += 0x6D2B79F5; let t = h; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
function spawnShuffle(list, rng) {
  const a = [...list];
  for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(rng() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; }
  return a;
}
function spawnPointValid(biome, x, y) {
  if (!isWalkable(x, y, 45)) return false;
  if (Math.hypot(x - biome.x, y - biome.y) > biome.r - 70) return false;
  if (Math.hypot(x - biome.landing.x, y - biome.landing.y) < 560) return false;
  if (biome.bossBiome && Math.hypot(x - BOSS_HOME.x, y - BOSS_HOME.y) < BOSS_DOME.r + 180) return false;
  if (biome.bossBiome) {
    const ax = biome.landing.x, ay = biome.landing.y, bx = BOSS_HOME.x, by = BOSS_HOME.y;
    const dx = bx - ax, dy = by - ay, t = Math.max(0, Math.min(1, ((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy)));
    if (Math.hypot(x - (ax + dx * t), y - (ay + dy * t)) < 420) return false;
  }
  return true;
}
// Distribuicao de nivel dos comuns (Marcelo 2026-12-15): ~30% do bioma no
// nivel minimo (39 de 130, floresta nivel 1), baixos seguintes fortes
// (20+16) e o resto diminuindo ate o teto. Tabela exata p/ faixa de 10
// niveis e 114 comuns; cliente espelha esta mesma tabela/algoritmo.
const COMMON_LEVEL_COUNTS = [39, 20, 16, 9, 8, 7, 6, 4, 3, 2]; // soma 114
function commonLevelDeck(biome, count) {
  const span = biome.maxLevel - biome.minLevel + 1;
  if (span <= 1) return Array(count).fill(biome.minLevel);
  const counts = [];
  if (span === COMMON_LEVEL_COUNTS.length && count === COMMON_LEVEL_COUNTS.reduce((s, v) => s + v, 0)) {
    counts.push(...COMMON_LEVEL_COUNTS);
  } else {
    // Fallback generico: mesma proporcao, maior resto.
    const weights = Array.from({ length: span }, (_, i) => COMMON_LEVEL_COUNTS[Math.min(i, COMMON_LEVEL_COUNTS.length - 1)]);
    const totalW = weights.reduce((s, v) => s + v, 0);
    const raw = weights.map(w => w / totalW * count);
    counts.push(...raw.map(v => Math.floor(v)));
    let rest = count - counts.reduce((s, v) => s + v, 0);
    const byRemainder = raw.map((v, i) => [v - Math.floor(v), i]).sort((a, b) => b[0] - a[0]);
    for (let k = 0; rest > 0; k = (k + 1) % span) { counts[byRemainder[k][1]]++; rest--; }
  }
  const deck = [];
  counts.forEach((n, offset) => { for (let i = 0; i < n; i++) deck.push(biome.minLevel + offset); });
  return deck; // ordenado crescente: quem ordena por profundidade distribui
}
// Profundidade normalizada a partir do landing (0 = ponte, 1 = fundo).
function biomeDepth(biome, x, y) {
  const maxDist = biome.r * 2 - 180; // landing ate a borda oposta
  return clamp((Math.hypot(x - biome.landing.x, y - biome.landing.y) - 560) / Math.max(1, maxDist - 560), 0, 1);
}
function spawnPlanForBiome(biome) {
  const rng = spawnSeededRng('wohg-spawn-v2:' + biome.id);
  const minSep = Math.sqrt(Math.PI * biome.r * biome.r / SPAWN_PER_BIOME) * 0.70;
  const positions = [];
  for (let i = 0; i < SPAWN_PER_BIOME; i++) {
    const baseAngle = i * 2.399963229728653 + rng() * 0.35;
    const baseRadius = biome.r * 0.94 * Math.sqrt((i + 0.5) / SPAWN_PER_BIOME);
    let best = null;
    for (let attempt = 0; attempt < 110; attempt++) {
      let x, y;
      if (attempt < 64) {
        const jitter = minSep * (attempt < 24 ? 0.34 : 0.72);
        const r = clamp(baseRadius + (rng() - 0.5) * jitter * 2, 0, biome.r * 0.95);
        const a = baseAngle + (rng() - 0.5) * (jitter / Math.max(180, r));
        x = biome.x + Math.cos(a) * r; y = biome.y + Math.sin(a) * r;
      } else {
        const r = biome.r * 0.94 * Math.sqrt(rng()), a = rng() * Math.PI * 2;
        x = biome.x + Math.cos(a) * r; y = biome.y + Math.sin(a) * r;
      }
      if (!spawnPointValid(biome, x, y)) continue;
      const nearest = positions.length ? Math.min(...positions.map(p => Math.hypot(p.x - x, p.y - y))) : 9999;
      const score = nearest + rng() * 28;
      if (!best || score > best.score) best = { x, y, nearest, score };
      if (nearest >= minSep) break;
    }
    if (!best) throw new Error('sem ponto de spawn em ' + biome.id);
    positions.push(best);
  }
  // Shuffles antigos mantidos na mesma ordem p/ a sequencia do rng (e com ela
  // posicoes/tipos por netId) continuar identica a do cliente v2. O que muda
  // e a ATRIBUICAO de nivel/categoria: gradiente por distancia do landing.
  spawnShuffle(Array.from({ length: SPAWN_PER_BIOME }, (_, i) =>
    biome.minLevel + (i % (biome.maxLevel - biome.minLevel + 1))), rng);
  const typeDeck = spawnShuffle(Array.from({ length: SPAWN_PER_BIOME }, (_, i) => biome.types[i % biome.types.length]), rng);
  spawnShuffle([
    ...Array(SPAWN_CATEGORY_QUOTA.common).fill('common'),
    ...Array(SPAWN_CATEGORY_QUOTA.elite).fill('elite'),
    ...Array(SPAWN_CATEGORY_QUOTA.mini).fill('mini'),
    ...Array(SPAWN_CATEGORY_QUOTA.boss).fill('boss'),
  ], rng);
  // Ordem de profundidade com jitter de +-280px: nivel baixo perto da ponte,
  // alto no fundo, mas com mistura no entorno (sem aneis perfeitos).
  const depthOrder = positions
    .map((p, i) => ({ i, eff: Math.hypot(p.x - biome.landing.x, p.y - biome.landing.y) + (rng() - 0.5) * 560 }))
    .sort((a, b) => a.eff - b.eff || a.i - b.i)
    .map(e => e.i);
  // Categorias raras so no fundo (elite a partir do rank 76, mini 108, boss
  // 120/129 de 130): entrada do bioma e so comum de nivel baixo. Quotas iguais.
  const categoryByIndex = Array(SPAWN_PER_BIOME).fill('common');
  const specialSlots = { elite: [76, 82, 88, 94, 99, 104, 109, 114, 119, 124], mini: [108, 115, 122, 127], boss: [120, 129] };
  for (const [category, ranks] of Object.entries(specialSlots))
    for (const rank of ranks) categoryByIndex[depthOrder[rank]] = category;
  const commonOrder = depthOrder.filter(i => categoryByIndex[i] === 'common');
  const levelByIndex = Array(SPAWN_PER_BIOME).fill(biome.minLevel);
  commonLevelDeck(biome, commonOrder.length).forEach((level, k) => { levelByIndex[commonOrder[k]] = level; });
  return positions.map((p, i) => ({ x: p.x, y: p.y, level: categoryLevelFor(biome, levelByIndex[i], categoryByIndex[i]), type: typeDeck[i], category: categoryByIndex[i] }));
}
function rollMonsterCategory(rng, counts = {}) {
  const roll = rng();
  let category = roll < 0.015 ? 'boss' : roll < 0.046 ? 'mini' : roll < 0.123 ? 'elite' : 'common';
  const cap = { elite: SPAWN_CATEGORY_QUOTA.elite, mini: SPAWN_CATEGORY_QUOTA.mini, boss: SPAWN_CATEGORY_QUOTA.boss };
  while (category !== 'common' && (counts[category] || 0) >= cap[category])
    category = category === 'boss' ? 'mini' : category === 'mini' ? 'elite' : 'common';
  return category;
}
function rollRespawnIdentity(biome, siblings, rng, exclude = null) {
  const counts = {};
  for (const m of siblings || []) if (m !== exclude && !m.boss) counts[m.category || 'common'] = (counts[m.category || 'common'] || 0) + 1;
  const category = rollMonsterCategory(rng, counts);
  // Nivel do respawn segue a mesma distribuicao baixo-pesada do spawn inicial
  // (COMMON_LEVEL_COUNTS), nao uniforme: senao o gradiente se desfaz com o tempo.
  const span = biome.maxLevel - biome.minLevel + 1;
  let baseLevel = biome.minLevel;
  if (span > 1) {
    const weights = Array.from({ length: span }, (_, i) => COMMON_LEVEL_COUNTS[Math.min(i, COMMON_LEVEL_COUNTS.length - 1)]);
    let roll = rng() * weights.reduce((s, v) => s + v, 0);
    for (let offset = 0; offset < span; offset++) { roll -= weights[offset]; if (roll < 0) { baseLevel = biome.minLevel + offset; break; } baseLevel = biome.minLevel + offset; }
  }
  return {
    type: biome.types[Math.floor(rng() * biome.types.length)],
    level: categoryLevelFor(biome, baseLevel, category),
    category,
  };
}
function respawnDelayMs(category, rng, options = {}) {
  if (category === 'mapBoss') return options.bossRespawnMs ?? 24 * 60 * 60 * 1000;
  if (category === 'common' && Number.isFinite(options.monsterRespawnMs))
    return Math.round(options.monsterRespawnMs * (0.75 + rng() * 0.5));
  if (category !== 'common' && Number.isFinite(options.eliteRespawnMs))
    return Math.round(options.eliteRespawnMs * (category === 'elite' ? 1 : category === 'mini' ? 4 : 12) * (0.75 + rng() * 0.5));
  const [min, max] = MONSTER_CATEGORIES[category].respawn;
  return Math.round((min + rng() * (max - min)) * 1000);
}
function chooseRespawnPoint(biome, siblings, players, avoid, rng, exclude = null, plan = null) {
  let best = null;
  const others = (siblings || []).filter(m => m !== exclude && !m.boss);
  // Profundidade alvo do plano: comum pelo nivel na faixa, raro no fundo.
  // Mantem o gradiente no respawn sem quebrar anti-camp (termo somado ao score).
  const span = Math.max(1, biome.maxLevel - biome.minLevel);
  const targetDepth = !plan ? null
    : plan.category === 'boss' ? 0.97
    : plan.category === 'mini' ? 0.9
    : plan.category === 'elite' ? 0.82
    : clamp((plan.level - biome.minLevel) / span, 0, 1);
  for (let attempt = 0; attempt < 160; attempt++) {
    const r = biome.r * 0.94 * Math.sqrt(rng()), a = rng() * Math.PI * 2;
    const x = biome.x + Math.cos(a) * r, y = biome.y + Math.sin(a) * r;
    if (!spawnPointValid(biome, x, y)) continue;
    let playerDist = 9999;
    if (players) for (const pl of players) { const d = Math.hypot(pl.x - x, pl.y - y); if (d < playerDist) playerDist = d; }
    const deathDist = avoid ? Math.hypot(avoid.x - x, avoid.y - y) : 9999;
    let nearestMob = 9999, crowded = 0;
    for (const m of others) { const d = Math.hypot(m.x - x, m.y - y); if (d < nearestMob) nearestMob = d; if (d < 450) crowded++; }
    const depth = biomeDepth(biome, x, y);
    const depthPenalty = targetDepth === null ? 0 : Math.abs(depth - targetDepth) * 1600;
    const score = Math.min(playerDist, 1700) * 1.45 + Math.min(deathDist, 1700) * 1.15 +
      Math.min(nearestMob, 520) * 1.25 - crowded * 95 + rng() * 170 - depthPenalty;
    if (!best || score > best.score) best = { x, y, playerDist, deathDist, nearestMob, score, depth };
    if (playerDist >= 950 && deathDist >= 950 && nearestMob >= 210 && (targetDepth === null || Math.abs(depth - targetDepth) <= 0.18)) break;
  }
  return best;
}

// Catalogo deterministico de monstros: mesma ordem/posicao do initialMonsters()
// do cliente, entao netId m0..mN aponta para o mesmo monstro nos dois lados.
function buildMonsterCatalog(bossHpMultiplier = 1) {
  const monsters = new Map();
  const list = [];
  const push = (type, x, y, level, category = 'common', biomeOverride = null) => {
    const biome = biomeOverride || islandAt(x, y) || BOSS_BIOME;
    const cat = monsterCategoryOf(type, category);
    const stats = monsterStats(type, level, cat);
    const base = MONSTER_TYPES[type];
    const baseName = base.boss ? base.name : (biome.names[type] || base.name);
    const m = {
      netId: 'm' + list.length, type, biome: biome.id, baseName,
      name: monsterDisplayName(baseName, cat), category: cat, stars: monsterStars(cat),
      level, elite: cat !== 'common' && cat !== 'mapBoss', boss: !!base.boss, x, y, homeX: x, homeY: y,
      hp: Math.round(stats.hp * (base.boss ? bossHpMultiplier : 1)), maxHp: Math.round(stats.hp * (base.boss ? bossHpMultiplier : 1)),
      damage: stats.damage, defense: stats.defense, xp: stats.xp,
      speed: base.speed * MONSTER_CATEGORIES[cat].speed, range: base.range, radius: base.radius * MONSTER_CATEGORIES[cat].radius,
      attackCd: base.attackCd * (MONSTER_CATEGORIES[cat].attackCdMult || 1), windup: base.windup, ranged: !!base.ranged, aggro: (base.aggro + level * 1.2) * (MONSTER_CATEGORIES[cat].aggroMult || 1),
      deadUntil: 0, killerId: null, targetId: null, nextAttackAt: 0, pendingAttack: null, heat: 0, heatTier: 1, baseSpeed: base.speed, baseAttackCd: base.attackCd, baseDamage: stats.damage, baseWindup: base.windup,
      pendingSpawn: null, deathX: null, deathY: null, respawnRetries: 0, threat: new Map(), tauntUntil: 0, tauntTargetId: null,
      contribAccount: new Map(), contribParty: new Map(), participants: new Map(), lastDamageAt: 0, state: 'idle',
    };
    list.push(m); monsters.set(m.netId, m);
    return m;
  };
  for (const biome of BIOMES)
    for (const plan of spawnPlanForBiome(biome)) push(plan.type, plan.x, plan.y, plan.level, plan.category, biome);
  push('ogre', BOSS_HOME.x, BOSS_HOME.y, 50, 'mapBoss', BOSS_BIOME);
  return monsters;
}

export { PERMADEATH_ENABLED };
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

  const emptyStore = () => ({ version: 2, accounts: {}, guilds: {}, market: { listings: {} }, memorial: [], tombstones: [], items: {}, stackTotals: {}, pendingDrops: {}, boss: { firstKillAt: null, tribute: [] }, world: { unlockedMap: 1 } });
  let store = emptyStore();
  let storeRevision = 0;
  let lastBackupAt = 0;
  let lastPersistedText = null; // texto exato gravado; base do compare-and-set
  let externalCasLegacy = false; // banco sem sha1hex/COPY: script CAS antigo
  let storageError = null;
  let storageRecovered = false;
  let storageMigrated = false;
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  const clients = new Map();
  const CHAT_HISTORY_LIMIT = 50; // historico do chat: ao bater 50, apaga as antigas
  const chatHistory = [];
  const parties = new Map();
  const partyInvites = new Map();
  const duels = new Map();
  const duelInvites = new Map();
  const monsters = buildMonsterCatalog(options.bossHpMultiplier ?? 1);
  // Indices estaticos do catalogo (netId/bioma nunca mudam; respawn troca
  // tipo/nivel/categoria no mesmo objeto): sem filter de 781 por kill/respawn.
  const monstersByBiome = {};
  let bossMonster = null;
  for (const m of monsters.values()) {
    (monstersByBiome[m.biome] ||= []).push(m);
    if (m.boss) bossMonster = m;
  }
  let nextId = 1;
  const bossState = { domeEnteredAt: new Map(), active: false };
  // Mapa liberado do servidor (mundo unico, persistente): teto de ataque
  // 5x*mapa p/ todos. Primeira morte do Map Boss chama unlockNextMap().
  function unlockNextMap() {
    if (!isObj(store.world)) store.world = { unlockedMap: 1 };
    store.world.unlockedMap = Math.max(1, Math.floor(store.world.unlockedMap || 1)) + 1;
    const unlockedMap = store.world.unlockedMap;
    broadcast({ type: 'mapUnlocked', unlockedMap, attackSpeedCap: attackSpeedCapForMap(unlockedMap) });
    saveSoon(true);
    return unlockedMap;
  }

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
      for (const offer of Object.values(l.offers || {})) if (['pending', 'accepted'].includes(offer.status)) for (const item of offer.paymentItems || []) out.push({ item, owner: offer.buyerAccountKey, where: 'offer' });
    }
    for (const d of Object.values(store.pendingDrops)) if (d.item) out.push({ item: d.item, owner: d.ownerAccountKey, where: 'drop' });
    return out;
  }
  function recomputeLedger() {
    // Roda a cada kill/pickup/morte: iteracao direta sem montar lista de
    // {item,where,slot} de todas as contas (collectItems) nem de escrow.
    const totals = {};
    const seen = new Set();
    const add = (owner, item) => {
      if (!owner || !item) return;
      seen.add(item.id);
      if (item.stackable) { const t = totals[owner] || (totals[owner] = {}); const k = stackKeyOf(item); t[k] = (t[k] || 0) + (item.count || 1); }
      if (!store.items[item.id]) registerItem(owner, item, 'recompute');
      else store.items[item.id].owner = owner;
    };
    for (const key in store.accounts) {
      const profile = store.accounts[key].profile;
      if (!profile) continue;
      for (const char of profile.characters || []) {
        if (!char) continue;
        for (const item of char.inventory || []) add(key, item);
        const equipment = char.equipment || {};
        for (const slot in equipment) if (equipment[slot]) add(key, equipment[slot]);
      }
      for (const item of profile.chest?.items || []) add(key, item);
    }
    for (const id in store.market.listings) {
      const l = store.market.listings[id];
      if (l.item) add(l.sellerAccountKey, l.item);
      for (const offerId in l.offers || {}) {
        const offer = l.offers[offerId];
        if (offer.status === 'pending' || offer.status === 'accepted')
          for (const item of offer.paymentItems || []) add(offer.buyerAccountKey, item);
      }
    }
    for (const id in store.pendingDrops) {
      const d = store.pendingDrops[id];
      if (d.item) add(d.ownerAccountKey, d.item);
    }
    store.stackTotals = totals;
    for (const id of Object.keys(store.items)) if (!seen.has(id)) delete store.items[id];
  }
  const guildOfAccount = key => { for (const id in store.guilds) { const g = store.guilds[id]; if (g.members[key]) return g; } return null; };
  const CAPABILITIES = ['authoritative', 'authoritativeMovement', 'authoritativeCombat', 'authoritativeDamage', 'authoritativeMonsters', 'guild', 'market', 'duel', 'party', 'bossChest', 'syncRequest', 'moveIntent', 'attackIntent'];
  // Membro de guild e a CONTA; o personagem exibido resolve ao vivo: o
  // representativo (charName) se vivo, senao o vivo de maior nivel. Snapshot
  // velho (morto/excluido/nivel antigo) nunca aparece em ranking/guild.
  function resolveGuildMemberChar(guild, accountKey) {
    const member = guild?.members?.[accountKey]; if (!member) return null;
    const list = store.accounts[accountKey]?.profile?.characters || [];
    return list.find(c => c && c.name === member.charName)
      || list.filter(Boolean).sort((a, b) => (b.level || 1) - (a.level || 1) || (b.kills || 0) - (a.kills || 0))[0]
      || null;
  }
  function rankingPublic() {
    const chars = [];
    const totalXpOf = char => { let t = Math.floor(char.xp || 0); for (let l = 1; l < (char.level || 1); l++) t += xpForLevel(l); return t; };
    for (const account of Object.values(store.accounts)) for (const char of account.profile?.characters || []) if (char) chars.push({ name: char.name, classId: char.classId, level: char.level || 1, xp: Math.floor(char.xp || 0), xpNext: (char.level || 1) >= MAX_LEVEL ? 0 : xpForLevel(char.level || 1), totalXp: totalXpOf(char), kills: char.kills || 0, drops: char.stats?.drops || 0, rareItems: char.stats?.rareItems || 0 });
    const byLevel = [...chars].sort((a,b)=>b.level-a.level||b.xp-a.xp||b.kills-a.kills||a.name.localeCompare(b.name)).slice(0,50);
    const byKills = [...chars].sort((a,b)=>b.kills-a.kills||b.level-a.level||b.xp-a.xp||a.name.localeCompare(b.name)).slice(0,50);
    const guilds = Object.values(store.guilds).map(guild => {
      const memberKeys = Object.keys(guild.members || {});
      const members = memberKeys.map(key => {
        const char = resolveGuildMemberChar(guild, key);
        return char ? { name: char.name, classId: char.classId, level: char.level||1, xp: Math.floor(char.xp||0), xpNext: (char.level||1) >= MAX_LEVEL ? 0 : xpForLevel(char.level||1), totalXp: totalXpOf(char), kills: char.kills||0, drops: char.stats?.drops||0 } : null;
      }).filter(Boolean);
      const leaderChar = resolveGuildMemberChar(guild, guild.leaderAccountKey);
      return { name: guild.name, leaderName: leaderChar?.name || members[0]?.name || '', emblem: guild.emblem, members: memberKeys.length, level: members.reduce((n,m)=>n+m.level,0), kills: members.reduce((n,m)=>n+m.kills,0), drops: members.reduce((n,m)=>n+m.drops,0), top: members.sort((a,b)=>b.level-a.level||b.kills-a.kills).slice(0,5) };
    }).sort((a,b)=>b.level-a.level||b.kills-a.kills||b.members-a.members||a.name.localeCompare(b.name)).slice(0,50);
    return { guilds, level: byLevel, kills: byKills, updatedAt: Date.now() };
  }
  function guildSummary(guild) {
    if (!guild) return null;
    const onlineByAccount = new Map();
    for (const c of clients.values()) if (c.player && c.accountKey) onlineByAccount.set(c.accountKey, c);
    const members = Object.values(guild.members).map(m => {
      const onlineClient = onlineByAccount.get(m.accountKey);
      const char = resolveGuildMemberChar(guild, m.accountKey);
      return { name: char?.name || m.charName, classId: char?.classId || m.classId, level: char?.level || m.level, role: m.role === 'leader' ? 'Líder' : m.role === 'officer' ? 'Oficial' : 'Membro', simulated: false, accountId: m.accountId, playerId: onlineClient?.id || null, online: !!onlineClient };
    });
    const leader = guild.members[guild.leaderAccountKey];
    const leaderChar = resolveGuildMemberChar(guild, guild.leaderAccountKey);
    const leaderClient = onlineByAccount.get(guild.leaderAccountKey);
    return { id: guild.id, name: guild.name, emblem: guild.emblem, leaderName: leaderChar?.name || leader?.charName || '', leaderId: leaderClient?.id || leader?.accountId || null, leaderAccountId: leader?.accountId || null, members, createdAt: guild.createdAt, server: true };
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
  function syncSummaries(accountKey, light = false) {
    const account = store.accounts[accountKey]; if (!account) return;
    if (!isObj(account.profile)) account.profile = emptyProfile();
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false };
    const p = account.profile;
    p.characters = Array.isArray(p.characters)
      ? [p.characters[0] || null, p.characters[1] || null, p.characters[2] || null, ...(p.characters[REVIVE_EXTRA_SLOT]?.reviveExtra ? [{ ...p.characters[REVIVE_EXTRA_SLOT], slotIndex: REVIVE_EXTRA_SLOT, reviveExtra: true }] : [])]
      : [null, null, null];
    if (!isObj(p.chest)) p.chest = { items: [], capacity: CHEST_BASE_CAP };
    p.guild = guildSummary(guildOfAccount(accountKey));
    // light (XP/pocao a cada kill): mercado/memorial nao mudam nesse caminho
    // e reconstruir listings clonados + filtrar memorial era custo por kill.
    // publicProfile/join/login usam a versao completa e refrescam tudo.
    if (!light || !isObj(p.market))
      p.market = { seeded: true, listings: Object.values(store.market.listings).filter(l => l.status === 'open').sort((a, b) => b.createdAt - a.createdAt).map(listingPublic) };
    if (!light || !Array.isArray(p.memorial))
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
      for (const l of Object.values(s.market.listings)) {
        if (!isObj(l.offers)) l.offers = {};
        const item = l.item ? normalizeItem(l.item) : null;
        if (item) { l.item = item; l.quantity = item.count || 1; }
        else l.quantity = int(l.quantity, 1, 100, 1);
        if (!['item', 'potHp', 'potMp'].includes(l.sourceType)) l.sourceType = 'item';
        l.want = normalizeWant(l.want) || normalizeWant({ id: 'potHp', quantity: 1 });
        if (l.status !== 'open') l.status = 'open';
        for (const [oid, offer] of Object.entries(l.offers)) {
          if (!isObj(offer) || !['pending', 'accepted'].includes(offer.status) || !offer.buyerAccountKey) { delete l.offers[oid]; continue; }
          offer.paymentItems = (Array.isArray(offer.paymentItems) ? offer.paymentItems : []).map(normalizeItem).filter(Boolean);
          if (!isObj(offer.paymentPotions)) offer.paymentPotions = {};
          if (!Number.isFinite(offer.expiresAt)) offer.expiresAt = Date.now() + 48 * 60 * 60 * 1000;
        }
      }
      s.memorial = (Array.isArray(raw.memorial) ? raw.memorial.filter(isObj) : []).slice(-1000);
      for (const m of s.memorial) { const snap = m.snapshot?.character || m.snapshot || m.character; if (snap && !(snap.xpCurveVersion >= XP_CURVE_VERSION)) { snap.xp = migrateXpV12toV20(snap.level || m.level || 1, snap.xp); snap.xpCurveVersion = XP_CURVE_VERSION; } }
      s.tombstones = (Array.isArray(raw.tombstones) ? raw.tombstones.filter(isObj) : []).slice(-1000);
      s.items = isObj(raw.items) ? Object.fromEntries(Object.entries(raw.items).filter(([, v]) => isObj(v))) : {};
      s.pendingDrops = isObj(raw.pendingDrops)
        ? Object.fromEntries(Object.entries(raw.pendingDrops).filter(([, d]) => isObj(d) && Number.isFinite(d.expiresAt)))
        : {};
      s.boss = isObj(raw.boss)
        ? { firstKillAt: Number.isFinite(raw.boss.firstKillAt) ? raw.boss.firstKillAt : null, tribute: Array.isArray(raw.boss.tribute) ? raw.boss.tribute.filter(isObj) : [] }
        : { firstKillAt: null, tribute: [] };
      s.world = { unlockedMap: Math.max(1, Math.floor(isObj(raw.world) ? raw.world.unlockedMap || 1 : 1), s.boss.firstKillAt ? 2 : 1) };
      store = s;
      for (const [key, account] of Object.entries(s.accounts)) {
        if (!isObj(account.profile)) account.profile = emptyProfile();
        if (!isObj(account.server)) account.server = { deaths: int(account.profile.account?.deaths, 0, 100000, 0), pets: normalizePets(account.profile.account?.pets), bossVisualGranted: !!account.profile.account?.visualGranted };
        account.server.pets = normalizePets(account.server.pets);
        account.server.deaths = int(account.server.deaths, 0, 100000, 0);
        // Migracao XP x12->x20 na carga (deploy): proporcional, idempotente
        // pelo marcador; level/item/kills intactos. Snapshot de memorial
        // antigo tambem converte para revive futuro nao voltar na curva velha.
        for (const c of account.profile.characters || []) if (c && !(c.xpCurveVersion >= XP_CURVE_VERSION)) { c.xp = migrateXpV12toV20(c.level || 1, c.xp); c.xpCurveVersion = XP_CURVE_VERSION; }
        // Sacerdote melee na carga: build antiga de Fe ganha 1 redistribuicao gratis.
        for (const c of account.profile.characters || []) if (c && c.classId === 'priest' && !(c.priestBuildVersion >= 2)) { c.priestFreeRespec = true; c.priestBuildVersion = 2; }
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
      profile.characters = [0, 1, 2, REVIVE_EXTRA_SLOT].map(i => normalizeCharacter(Array.isArray(rp.characters) ? rp.characters[i] : null, i));
      if (!(Array.isArray(rp.characters) && rp.characters[REVIVE_EXTRA_SLOT]?.reviveExtra)) profile.characters[REVIVE_EXTRA_SLOT] = null; // extra antigo sem marca de revive nao vira 4o normal
      if (!profile.characters[REVIVE_EXTRA_SLOT]) profile.characters.length = NORMAL_CHARACTER_SLOTS;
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
        s.market.listings[lid] = { id: lid, sellerAccountKey: key, sellerAccountId: account.id, sellerName: clean(rl.ownerName || rl.sellerName, 24) || sellerChar?.name || account.login, sourceType: ['potHp', 'potMp'].includes(rl.sourceType) ? rl.sourceType : 'item', item, quantity: item.count || 1, want, status: 'open', createdAt: int(rl.createdAt, 0, Date.now(), Date.now()), offers: {} };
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
      stackTotals: store.stackTotals, pendingDrops: store.pendingDrops, boss: store.boss, world: store.world,
    };
    // JSON compacto: o envelope e relido por JSON.parse (checksum e sobre o
    // payload, nao sobre o texto) e viaja inteiro p/ o banco externo a cada
    // save; indentacao so inflava escrita/leitura sem nenhum leitor humano.
    return JSON.stringify(envelope);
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
    const slot = (Math.floor(now / Math.max(1, backupIntervalMs || 1)) % BACKUP_SLOTS) + 1; // rotacao por janela de tempo: 7 backups de periodos distintos
    const conflict = currentText => {
      const localBefore = clone(store);
      if (currentText) { try { adoptParsed(parseStoreText(currentText), currentText); mergeProgressionIntoStore(localBefore); } catch { /* mantem estado local */ } }
      const err = new Error('banco foi atualizado por outra instancia');
      err.code = 'STORE_CONFLICT';
      return err;
    };
    if (storageMode === 'external') {
      // CAS por hash + COPY do backup: antes cada save enviava o store
      // inteiro 2-3x no corpo do EVAL (esperado + novo + backup) e recebia
      // o texto novo de volta na resposta. Agora viaja so o texto novo; o
      // esperado vai como SHA-1 (redis.sha1hex no Lua) e o backup e copia
      // server-side da chave principal. Se o banco nao suportar sha1hex/
      // COPY, cai uma vez p/ o script legado de texto inteiro e fica nele.
      const legacyEval = () => {
        const script = [
          "local current = redis.call('GET', KEYS[1])",
          "if ARGV[1] == '' then if current then return {0, current} end",
          "elseif current ~= ARGV[1] then return {0, current or ''} end",
          "if ARGV[3] ~= '' then redis.call('SET', KEYS[2], ARGV[3]) end",
          "redis.call('SET', KEYS[1], ARGV[2])",
          "return {1, ''}",
        ].join('\n');
        return externalCommand(['EVAL', script, '2', externalKeyName, backupKey(slot),
          lastPersistedText || '', text, backupDue ? lastPersistedText : '']);
      };
      let result;
      if (externalCasLegacy) {
        result = await legacyEval();
      } else {
        const script = [
          "local current = redis.call('GET', KEYS[1])",
          "local curHash = current and redis.sha1hex(current) or ''",
          "if curHash ~= ARGV[1] then return {0, current or ''} end",
          "if ARGV[3] == '1' and current then redis.call('COPY', KEYS[1], KEYS[2], 'REPLACE') end",
          "redis.call('SET', KEYS[1], ARGV[2])",
          "return {1, ''}",
        ].join('\n');
        try {
          result = await externalCommand(['EVAL', script, '2', externalKeyName, backupKey(slot),
            lastPersistedText ? crypto.createHash('sha1').update(lastPersistedText).digest('hex') : '',
            text, backupDue ? '1' : '']);
        } catch (err) {
          if (err && err.status) throw err; // rede/429/5xx: retry ja foi feito
          externalCasLegacy = true;
          console.error('Banco externo sem CAS por hash/COPY; usando script legado:', err && err.message ? err.message : err);
          result = await legacyEval();
        }
      }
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
  // Snapshot parcial p/ merge pos-conflito: mergeProgressionIntoStore so le
  // contas (perfil/server/revisao) e world. Clonar o store inteiro a cada
  // saveSoon (guilds/market/memorial/ledger junto) era hitch gratuito.
  function progressionSnapshot() {
    const accounts = {};
    for (const [key, a] of Object.entries(store.accounts))
      accounts[key] = { profile: clone(a.profile), server: clone(a.server), revision: a.revision };
    return { accounts, world: clone(store.world) };
  }
  // saveSoon coalescido com intervalo minimo: rajada de kills/pickups/pocoes
  // vira no maximo 1 gravacao completa a cada 750ms (antes: 1 por evento,
  // cada uma serializando+checksum+REST do store inteiro no meio do combate).
  // A primeira de uma rajada sai na hora; as seguintes esperam a janela e
  // capturam todas as mutacoes do meio. Critico (morte, desconexao, ghost,
  // revive, mapa liberado) fura a janela e grava na hora. saveStore direto
  // (commit/admin/shutdown) continua imediato e sem coalescencia.
  const SAVE_SOON_MIN_MS = 750;
  let saveSoonRunning = false, saveSoonDirty = false, saveSoonCritical = false;
  let saveSoonRetries = 0, saveSoonLastStart = 0, saveSoonTimer = null, saveSoonRetryAt = 0;
  function pumpSaveSoon() {
    if (saveSoonRunning || saveSoonTimer || !saveSoonDirty) return;
    const now = Date.now();
    const waitMs = saveSoonCritical ? Math.max(0, saveSoonRetryAt - now)
      : Math.max(saveSoonRetryAt - now, SAVE_SOON_MIN_MS - (now - saveSoonLastStart), 0);
    if (waitMs > 0) {
      saveSoonTimer = setTimeout(() => { saveSoonTimer = null; pumpSaveSoon(); }, waitMs);
      if (saveSoonTimer.unref) saveSoonTimer.unref();
      return;
    }
    saveSoonDirty = false; saveSoonCritical = false; saveSoonRetryAt = 0;
    saveSoonRunning = true; saveSoonLastStart = now;
    const beforeSave = progressionSnapshot();
    saveStore()
      .then(() => { saveSoonRetries = 0; })
      .catch(e => {
        console.error('Falha ao salvar store:', e && e.message ? e.message : e);
        // Conflito entre instancias (deploy sobreposto): a versao fresca foi
        // adotada; reaplica progressao monotonica local p/ nao perder XP/item.
        if (e && e.code === 'STORE_CONFLICT') {
          try { mergeProgressionIntoStore(beforeSave); } catch {}
          saveSoonDirty = true; saveSoonCritical = true; saveSoonLastStart = 0;
        } else if (saveSoonRetries < 5) {
          saveSoonRetries++; saveSoonDirty = true; saveSoonRetryAt = Date.now() + 1000 * saveSoonRetries;
        }
      })
      .finally(() => { saveSoonRunning = false; pumpSaveSoon(); });
  }
  const saveSoon = (critical = false) => {
    if (critical) {
      saveSoonCritical = true;
      if (saveSoonTimer) { clearTimeout(saveSoonTimer); saveSoonTimer = null; }
    }
    saveSoonDirty = true;
    pumpSaveSoon();
  };
  // Merge monotonico pos-conflito: nunca rebaixa nivel/XP/kills/pocoes, une
  // itens registrados por id no bau, capacidade e pets so crescem.
  function mergeProgressionIntoStore(local) {
    if (!local || !local.accounts) return;
    const totalXp = c => { let t = c.xp || 0; for (let l = 1; l < (c.level || 1); l++) t += xpForLevel(l); return t; };
    for (const [key, la] of Object.entries(local.accounts)) {
      const a = store.accounts[key]; if (!a || !la.profile) continue;
      const lp = la.profile, p = a.profile;
      for (let slot = 0; slot < MAX_CHARACTER_SLOTS; slot++) {
        const lc = lp.characters?.[slot], c = p.characters?.[slot];
        if (lc && !c) {
          if (slot === REVIVE_EXTRA_SLOT && !lc.reviveExtra) continue; // slot extra so nasce no revive admin
          if (store.tombstones.some(t => t.accountKey === key && t.createdAt && t.createdAt === lc.createdAt)) continue; // morto/excluido nao ressuscita
          p.characters[slot] = clone(lc); continue;
        }
        if (!lc || !c || lc.createdAt !== c.createdAt) continue;
        if (totalXp(lc) > totalXp(c)) { c.level = lc.level; c.xp = lc.xp; }
        c.kills = Math.max(c.kills || 0, lc.kills || 0);
        c.potHp = Math.max(c.potHp || 0, lc.potHp || 0);
        c.potMp = Math.max(c.potMp || 0, lc.potMp || 0);
        c.playSeconds = Math.max(c.playSeconds || 0, lc.playSeconds || 0);
        c.stats = c.stats || {};
        for (const k of ['elites', 'bossKills', 'rareItems', 'drops']) c.stats[k] = Math.max(c.stats[k] || 0, lc.stats?.[k] || 0);
      }
      if (lp.chest && p.chest) {
        p.chest.capacity = Math.max(p.chest.capacity || 20, lp.chest.capacity || 20);
        const have = new Set(collectItems(p).map(({ item }) => item.id));
        for (const { item, owner } of escrowItems()) if (owner === key) have.add(item.id);
        for (const { item } of collectItems(lp)) {
          if (item.stackable || have.has(item.id)) continue;
          p.chest.items.push(clone(item)); have.add(item.id); // overflow: item nunca some no merge
        }
        // Stacks: total local maior vence (pickup/troca da instancia que
        // perdeu o CAS nao some); diferenca entra no bau, overflow se preciso.
        const stackTotalsOf = profile => { const t = {}; for (const { item } of collectItems(profile)) if (item.stackable) { const k = stackKeyOf(item); t[k] = (t[k] || 0) + (item.count || 1); } return t; };
        const escrowStacks = {};
        for (const { item, owner } of escrowItems()) if (owner === key && item.stackable) { const k = stackKeyOf(item); escrowStacks[k] = (escrowStacks[k] || 0) + (item.count || 1); }
        const localStacks = stackTotalsOf(lp), freshStacks = stackTotalsOf(p);
        for (const { item } of collectItems(lp)) {
          if (!item.stackable) continue;
          const k = stackKeyOf(item);
          let missing = (localStacks[k] || 0) - (freshStacks[k] || 0) - (escrowStacks[k] || 0);
          if (missing <= 0) continue;
          for (const ex of p.chest.items) {
            if (!missing) break;
            if (ex.stackable && stackKeyOf(ex) === k && (ex.count || 1) < 100) { const add = Math.min(100 - (ex.count || 1), missing); ex.count = (ex.count || 1) + add; missing -= add; freshStacks[k] = (freshStacks[k] || 0) + add; }
          }
          while (missing > 0) { const chunk = Math.min(100, missing); p.chest.items.push({ ...clone(item), id: newId('item'), count: chunk }); missing -= chunk; freshStacks[k] = (freshStacks[k] || 0) + chunk; }
        }
      }
      // Guardas de loot das duas instancias se unem (sem evictar as novas).
      if (Array.isArray(la.server?.lootGuards) && la.server.lootGuards.length) {
        const byId = new Map((Array.isArray(a.server?.lootGuards) ? a.server.lootGuards : []).map(g => [g.id, g]));
        for (const g of la.server.lootGuards) if (!byId.has(g.id)) byId.set(g.id, clone(g));
        a.server.lootGuards = [...byId.values()].slice(-1000);
      }
      if (la.server?.pets && a.server?.pets) {
        for (const [pet, v] of Object.entries(la.server.pets.unlocked || {})) if (v) a.server.pets.unlocked[pet] = true;
        for (const [pet, v] of Object.entries(la.server.pets.kills || {})) a.server.pets.kills[pet] = Math.max(a.server.pets.kills[pet] || 0, v || 0);
      }
      a.revision = Math.max(a.revision || 0, la.revision || 0);
    }
    if (local.world) store.world.unlockedMap = Math.max(store.world?.unlockedMap || 1, local.world.unlockedMap || 1);
    recomputeLedger();
  }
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
        const duringAwait = clone(store); store = snapshot; mergeProgressionIntoStore(duringAwait); saveSoon();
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
  const storeReady = (async () => {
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

  // Lembrar login entre recarregamentos E deploys: sessao persistente em
  // chave/arquivo PROPRIO (fora do banco principal, p/ login nao mexer na
  // revisao do perfil nem gerar conflito CAS). Guarda SO o hash do token;
  // token cru so no aparelho da pessoa, senha nunca e guardada.
  const sessions = new Map(); // hash do token -> { accountKey, createdAt, expiresAt }
  const sessionsFile = dataFile + '.sessions.json';
  const externalSessionsKey = externalKeyName + ':sessions:v1';
  const tokenHash = token => crypto.createHash('sha256').update(String(token || '')).digest('hex');
  let sessionsQueue = Promise.resolve();
  function persistSessions() {
    const text = JSON.stringify({ version: 1, sessions: Object.fromEntries(sessions) });
    const run = async () => {
      if (storageMode === 'external') await externalCommand(['SET', externalSessionsKey, text]);
      else writeLocalAtomic(sessionsFile, text);
    };
    sessionsQueue = sessionsQueue.then(run, run);
    return sessionsQueue.catch(err => console.error('Falha ao salvar sessoes lembradas:', err && err.message ? err.message : err));
  }
  async function loadSessions() {
    try {
      const text = storageMode === 'external'
        ? await externalGet(externalSessionsKey)
        : (fs.existsSync(sessionsFile) ? fs.readFileSync(sessionsFile, 'utf8') : null);
      if (!text) return;
      const raw = JSON.parse(String(text));
      if (!isObj(raw) || !isObj(raw.sessions)) return;
      const now = Date.now();
      const valid = Object.entries(raw.sessions)
        .filter(([hash, sess]) => /^[0-9a-f]{64}$/.test(hash) && isObj(sess) && store.accounts[sess.accountKey] &&
          Number.isFinite(sess.createdAt) && Number.isFinite(sess.expiresAt) && sess.expiresAt > now &&
          sess.expiresAt - sess.createdAt <= 31 * 24 * 60 * 60 * 1000)
        .sort((a, b) => b[1].createdAt - a[1].createdAt);
      const perAccount = {};
      for (const [hash, sess] of valid) {
        perAccount[sess.accountKey] = (perAccount[sess.accountKey] || 0) + 1;
        if (perAccount[sess.accountKey] > 10 || sessions.size >= 10000) continue;
        sessions.set(hash, { accountKey: sess.accountKey, createdAt: sess.createdAt, expiresAt: sess.expiresAt });
      }
    } catch (err) {
      sessions.clear(); // sessao ilegivel nao bloqueia conta: pede login de novo
      console.error('Sessoes lembradas ilegiveis, comecando sem elas:', err && err.message ? err.message : err);
    }
  }
  const ready = (async () => { const ok = await storeReady; if (ok) await loadSessions(); return ok; })();
  function pruneSessions(now = Date.now()) {
    for (const [hash, sess] of sessions) {
      if (!store.accounts[sess.accountKey] || !Number.isFinite(sess.expiresAt) || sess.expiresAt <= now) sessions.delete(hash);
    }
  }
  // Teto de 10 aparelhos por conta: o login mais antigo cai.
  async function createSession(accountKey, remember = true) {
    const now = Date.now();
    pruneSessions(now);
    const mine = [...sessions.entries()]
      .filter(([, sess]) => sess.accountKey === accountKey)
      .sort((a, b) => a[1].createdAt - b[1].createdAt);
    while (mine.length >= 10) sessions.delete(mine.shift()[0]);
    const token = crypto.randomBytes(32).toString('hex');
    sessions.set(tokenHash(token), { accountKey, createdAt: now, expiresAt: now + (remember === false ? 12 * 60 * 60 * 1000 : sessionTtlMs) }); // sem lembrar: token vale 12h, nao 30 dias
    await persistSessions();
    return token;
  }
  function sessionFromToken(token) {
    if (!token) return null;
    const hash = tokenHash(token);
    const sess = sessions.get(hash);
    if (!sess) return null;
    if (!Number.isFinite(sess.expiresAt) || sess.expiresAt <= Date.now() || !store.accounts[sess.accountKey]) {
      sessions.delete(hash); persistSessions(); return null;
    }
    return sess;
  }
  function accountKeyFromToken(token) {
    const sess = sessionFromToken(token);
    return sess ? sess.accountKey : null;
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
    return { ok: true, token, sessionExpiresAt: sessionFromToken(token)?.expiresAt || null, rememberDays: Math.round(sessionTtlMs / 86400000), user: { id: account.id, login: account.login }, profile: publicProfile(accountKey), revision: account.revision || 0, protocol: 2, capabilities: CAPABILITIES };
  }


  function sendFrame(c, frame, droppable = false) {
    if (!c || !c.socket || c.socket.destroyed) return;
    if (droppable && c.socket.writableLength > 65536) return; // estado velho nao enfileira
    if (c.socket.writableLength > 1048576) { try { c.socket.destroy(); } catch {} return; }
    try { c.socket.write(frame); } catch { /* socket morto */ }
  }
  function send(c, msg) { sendFrame(c, encodeFrame(JSON.stringify(msg))); }
  // Broadcast/nearby serializam e montam o frame uma unica vez para todos
  // os destinatarios (antes: JSON.stringify + encodeFrame por jogador).
  function broadcast(msg, exceptId = null) {
    const frame = encodeFrame(JSON.stringify(msg));
    for (const c of clients.values()) if (c.id !== exceptId && c.player && !c.ghostUntil) sendFrame(c, frame);
  }
  const onlineCount = () => { let n = 0; for (const c of clients.values()) if (c.player && !c.ghostUntil) n++; return n; };
  function pushChat(msg) {
    chatHistory.push(msg);
    if (chatHistory.length > CHAT_HISTORY_LIMIT) chatHistory.splice(0, chatHistory.length - CHAT_HISTORY_LIMIT);
    broadcast(msg);
  }
  function sendNearby(x, y, msg, radius = 2600) {
    const frame = encodeFrame(JSON.stringify(msg)), r2 = radius * radius;
    const droppable = msg.type === 'monsterSync';
    for (const c of clients.values()) {
      if (!c.player || c.ghostUntil) continue;
      const dx = c.player.x - x, dy = c.player.y - y;
      if (dx * dx + dy * dy <= r2) sendFrame(c, frame, droppable);
    }
  }
  function notifyProfile(accountKey, reason, exceptClient = null) {
    const account = store.accounts[accountKey]; if (!account) return;
    const msg = { type: 'profileSaved', revision: account.revision || 0, reason, profile: publicProfile(accountKey) };
    for (const c of clients.values()) if (c.accountKey === accountKey && c !== exceptClient) send(c, msg);
  }
  function bumpRevision(accountKey, reason, notify = true) {
    const account = store.accounts[accountKey]; if (!account) return;
    account.revision = (account.revision || 0) + 1;
    account.updatedAt = Date.now();
    syncSummaries(accountKey);
    if (notify) notifyProfile(accountKey, reason);
  }

  // Guarda de loot confirmado: pickup entra no perfil do servidor na hora,
  // mas snapshot local velho (throttle, PUT em voo, beforeunload) nao pode
  // apagar potion/stack/item recem-coletado. A guarda so sai quando o cliente
  // confirma que aplicou aquele drop (__lootAcks) ou quando um snapshot ja
  // traz a quantidade/item. Uso/troca autoritativo no servidor baixa a guarda.
  function lootGuards(account) {
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false };
    if (!Array.isArray(account.server.lootGuards)) account.server.lootGuards = [];
    return account.server.lootGuards;
  }
  function recordLootGuard(accountKey, slotIndex, drop, char) {
    const account = store.accounts[accountKey]; if (!account || !char) return null;
    const guard = { id: 'loot:' + drop.id, revision: account.revision || 0, slotIndex, createdAt: Date.now() };
    if (drop.type === 'potHp' || drop.type === 'potMp') guard[drop.type] = char[drop.type] || 0;
    else if (drop.item?.stackable) {
      guard.stackKey = stackKeyOf(drop.item);
      guard.stackQty = collectItems(account.profile).filter(({ item }) => item.stackable && stackKeyOf(item) === guard.stackKey)
        .reduce((n, { item }) => n + (item.count || 1), 0);
      guard.item = clone(drop.item);
    } else if (drop.item) guard.itemId = drop.item.id;
    const guards = lootGuards(account).filter(g => g.id !== guard.id);
    guards.push(guard);
    // Teto alto: evictar guarda antiga sem ack reabria o furo do snapshot
    // velho apagando loot de horas. Guarda sai por ack/snapshot bom, nao
    // por volume de coleta.
    account.server.lootGuards = guards.slice(-1000);
    return guard;
  }
  // Entrega autoritativa fora do pickup (troca de mercado, devolucao de
  // escrow, visual de Boss): mesma guarda, senao snapshot velho apaga
  // potion/stack/item recebido. Sem ack do cliente: sai quando um snapshot
  // ja traz a quantidade (filtro no reconcile).
  function recordDeliveryGuard(accountKey, slotIndex, delivered) {
    const account = store.accounts[accountKey]; if (!account || !delivered) return null;
    const slot = Number.isInteger(slotIndex) && account.profile.characters[slotIndex]
      ? slotIndex : account.profile.characters.findIndex(Boolean);
    if (slot < 0) return null;
    const char = account.profile.characters[slot];
    if (delivered === 'potHp' || delivered === 'potMp') return recordLootGuard(accountKey, slot, { id: newId('delivery'), type: delivered }, char);
    if (delivered.stackable) return recordLootGuard(accountKey, slot, { id: newId('delivery'), type: 'item', item: delivered }, char);
    return recordLootGuard(accountKey, slot, { id: newId('delivery'), type: 'item', item: delivered }, char);
  }
  function lowerLootGuardsForPotion(accountKey, slotIndex, kind, currentQty) {
    const account = store.accounts[accountKey]; if (!account) return;
    for (const guard of lootGuards(account))
      if (guard.slotIndex === slotIndex && Number.isFinite(guard[kind])) guard[kind] = Math.min(guard[kind], currentQty);
  }
  // Saida autoritativa de stack (venda/troca): baixa a guarda na mesma
  // quantidade, senao snapshot velho ressuscita o que foi vendido.
  function lowerLootGuardsForStack(accountKey, item, quantity) {
    const account = store.accounts[accountKey]; if (!account || !item?.stackable) return;
    const key = stackKeyOf(item);
    for (const guard of lootGuards(account))
      if (guard.stackKey === key && Number.isFinite(guard.stackQty)) guard.stackQty = Math.max(0, guard.stackQty - quantity);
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
    // Viabilidade ANTES de mutar: rollback trocando account.profile por um
    // clone desanexava o personagem vivo (stats do pickup no bau sumiam).
    const roomOf = (list, cap) => {
      if (!copy.stackable) return list.length < cap ? 1 : 0;
      let room = Math.max(0, cap - list.length) * 100;
      for (const ex of list) if (ex.stackable && stackKeyOf(ex) === stackKeyOf(copy)) room += Math.max(0, 100 - (ex.count || 1));
      return room;
    };
    const applyAmount = (list, amount, keepId) => {
      // Chamador ja provou que cabe (roomOf); aqui so muta.
      if (!copy.stackable) { list.push(copy); return; }
      let remaining = amount, firstChunk = keepId;
      for (const ex of list) if (ex.stackable && stackKeyOf(ex) === stackKeyOf(copy) && (ex.count || 1) < 100) { const add = Math.min(100 - (ex.count || 1), remaining); ex.count = (ex.count || 1) + add; remaining -= add; if (!remaining) return; }
      while (remaining > 0) { const chunk = Math.min(100, remaining); list.push({ ...clone(copy), id: firstChunk ? copy.id : newId('item'), count: chunk }); firstChunk = false; remaining -= chunk; }
    };
    const char = (preferredSlot !== null && profile.characters[preferredSlot]) || null;
    const invRoom = char ? roomOf(char.inventory, INVENTORY_CAP) : 0;
    const chestRoom = roomOf(profile.chest.items, profile.chest.capacity);
    if (char && invRoom >= quantity) { applyAmount(char.inventory, quantity, true); registerItem(accountKey, copy, 'deliver', { transfer: true }); return true; }
    if (chestRoom >= quantity) { applyAmount(profile.chest.items, quantity, true); registerItem(accountKey, copy, 'deliver', { transfer: true }); return true; }
    // Stack que nao cabe inteiro em nenhum dos dois mas cabe somando os dois
    // (ex.: mochila stack 98 + bau stack 98, entrega 3): divide em vez de
    // recusar e deixar o item expirar no chao / travar a troca.
    if (copy.stackable && char && invRoom > 0 && chestRoom > 0 && invRoom + chestRoom >= quantity) {
      applyAmount(char.inventory, invRoom, true);
      applyAmount(profile.chest.items, quantity - invRoom, false);
      registerItem(accountKey, copy, 'deliver', { transfer: true });
      return true;
    }
    return false;
  }
  function reconcileProfile(accountKey, incomingRaw) {
    const account = store.accounts[accountKey];
    const stored = clone(account.profile);
    const corrections = [];
    const corr = msg => corrections.push(msg);
    const incoming = {
      characters: [0, 1, 2, REVIVE_EXTRA_SLOT].map(i => normalizeCharacter(Array.isArray(incomingRaw.characters) ? incomingRaw.characters[i] : null, i)),
      chest: normalizeChest(incomingRaw.chest),
    };
    // Slot extra forjado/impostor sai antes de qualquer agregado de itens:
    // criacao normal nunca ocupa o indice 3 e item inventado nele nao
    // explica consumo nem sintese. Extra legitimo e o que ja esta salvo.
    {
      const storedExtra = stored.characters[REVIVE_EXTRA_SLOT];
      const incExtra = incoming.characters[REVIVE_EXTRA_SLOT];
      if (incExtra && !storedExtra?.reviveExtra) {
        incoming.characters[REVIVE_EXTRA_SLOT] = null;
        corr('slot extra de revive nao aceita criacao normal de personagem');
      } else if (incExtra && storedExtra && (incExtra.name !== storedExtra.name || incExtra.classId !== storedExtra.classId || incExtra.createdAt !== storedExtra.createdAt)) {
        incoming.characters[REVIVE_EXTRA_SLOT] = clone(storedExtra);
        corr(`identidade do slot ${REVIVE_EXTRA_SLOT} restaurada (${storedExtra.name}/${storedExtra.classId})`);
      } else if (incExtra && storedExtra) {
        incExtra.reviveExtra = true; // cliente que perde a marca nao apaga o extra
      }
    }
    const lootAcks = new Set(Array.isArray(incomingRaw.__lootAcks) ? incomingRaw.__lootAcks.map(v => clean(v, 100)) : []);
    const guards = lootGuards(account);
    // --- import do cliente antigo: so anuncio NOVO, a partir do item real
    // ja salvo no servidor (stats/quantidade do snapshot nao valem).
    // Snapshot NUNCA cancela anuncio nem executa troca: cancelar/trocar so
    // pelos comandos de mercado com escrow e confirmacao dos dois lados.
    // (Antes, omitir o anuncio do snapshot cancelava escrow de pocao e um
    // comprador executava troca unilateral reusando o mesmo pagamento em
    // varios anuncios.)
    const rawListings = isObj(incomingRaw.market) && Array.isArray(incomingRaw.market.listings) ? incomingRaw.market.listings : null;
    if (rawListings) {
      const incomingById = new Map(collectItems(incoming).map(({ item }) => [item.id, item]));
      for (const rl of rawListings) {
        if (!isObj(rl) || rl.simulated || !isObj(rl.item) || store.market.listings[rl.id]) continue;
        if (rl.sourceType && rl.sourceType !== 'item') continue; // pocao so pelo comando de mercado
        const want = normalizeWant(rl.want); if (!want) continue;
        const itemId = clean(rl.item.id, 80); if (!itemId) continue;
        const storedEntry = collectItems(stored).find(({ item, where }) => item.id === itemId && where !== 'equipment');
        if (!storedEntry) continue;
        const storedItem = storedEntry.item;
        if (storedItem.locked && storedItem.kind !== 'visual_boss') continue;
        if (Object.values(store.market.listings).some(l => l.item?.id === itemId && l.status === 'open')) continue;
        if (Object.values(store.market.listings).filter(l => l.sellerAccountKey === accountKey && l.status === 'open').length >= 20) continue;
        const storedCount = storedItem.stackable || storedItem.kind === 'potion_hp' || storedItem.kind === 'potion_mp' ? (storedItem.count || 1) : 1;
        const quantity = int(rl.quantity, 1, storedCount, 0);
        if (!quantity) continue;
        // O snapshot tem que refletir a saida: item inteiro fora do perfil,
        // ou restante exato no stack parcial. Item ainda presente = sem escrow.
        const remaining = incomingById.get(itemId);
        if (quantity === storedCount && remaining) continue;
        if (quantity < storedCount && (!remaining || (remaining.count || 1) !== storedCount - quantity)) continue;
        const item = clone(storedItem); item.count = quantity;
        if (quantity < storedCount) { item.id = newId('item'); registerItem(accountKey, item, 'market-import-split'); }
        const sellerChar = stored.characters.find(Boolean);
        const lid = clean(rl.id, 80) || newId('listing');
        store.market.listings[lid] = { id: lid, sellerAccountKey: accountKey, sellerAccountId: account.id, sellerName: sellerChar?.name || account.login, sourceType: 'item', item, quantity, want, status: 'open', createdAt: Date.now(), offers: {} };
        corr('anuncio local importado para o mercado global: ' + item.name);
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
    for (let slot = 0; slot < MAX_CHARACTER_SLOTS; slot++) {
      const old = stored.characters[slot], inc = incoming.characters[slot];
      if (old && !inc) {
        const explicitList = Array.isArray(incomingRaw.__deletedCharacters) ? incomingRaw.__deletedCharacters : null;
        const explicit = explicitList ? explicitList.some(d => d && d.slot === slot && d.createdAt === old.createdAt)
          : (Array.isArray(incomingRaw.__deletedSlots) && incomingRaw.__deletedSlots.includes(slot));
        if (!explicit) {
          // Snapshot velho/incompleto NUNCA apaga personagem: so exclusao
          // explicita confirmada pelo jogador apaga. Progresso nao se perde.
          incoming.characters[slot] = clone(old);
          corr(`personagem do slot ${slot} restaurado: exclusao exige confirmacao explicita`);
          continue;
        }
        store.tombstones.push({ id: newId('tombstone'), accountKey, accountId: account.id, name: old.name, classId: old.classId, level: old.level, cause: 'excluido pelo jogador', seconds: old.playSeconds || 0, at: new Date().toISOString(), reservedUntil: Date.now() + 2 * 60 * 60 * 1000, createdAt: old.createdAt, slotIndex: slot, reason: 'deleted' });
        corr(`personagem do slot ${slot} excluido; itens dele foram destruidos`);
        continue;
      }
      if (!inc) continue;
      if (!old) {
        if (slot === REVIVE_EXTRA_SLOT) {
          // Criacao normal NUNCA ocupa o slot extra: ele so nasce no revive
          // administrativo por bug. Cliente inventando 4o personagem perde.
          incoming.characters[slot] = null;
          corr('slot extra de revive nao aceita criacao normal de personagem');
          continue;
        }
        const fresh = inc.level === 1 && inc.xp === 0 && inc.kills === 0 && inc.potHp === 0 && inc.potMp === 0 && inc.inventory.length === 0 && Object.keys(inc.equipment).length === 0 && ATTRS.every(k => inc.attrs[k] === 5);
        const tomb = store.tombstones.find(t => t.createdAt && t.createdAt === inc.createdAt && t.accountKey === accountKey);
        if (tomb) { incoming.characters[slot] = null; corr(`personagem morto/excluido nao ressuscita (slot ${slot})`); continue; }
        if (nameReservedByOther(inc.name, accountKey)) { incoming.characters[slot] = null; corr(`nome ${inc.name} reservado por 2h apos morte de outro jogador`); continue; }
        // Nome vivo e unico no servidor: ranking/guild/revive so mostram o
        // nome do personagem, duplicado entre contas quebra a identidade.
        const nameTaken = Object.entries(store.accounts).some(([k, a]) => (a.profile?.characters || []).some(c => c && c.name.toLowerCase() === inc.name.toLowerCase()))
          || incoming.characters.some((c, i) => c && i !== slot && c.name.toLowerCase() === inc.name.toLowerCase());
        if (nameTaken) { incoming.characters[slot] = null; corr(`nome ${inc.name} ja usado por outro personagem vivo`); continue; }
        // Personagem novo nasce zerado sempre: fresh nao olhava stats/
        // bestiary/playSeconds/bridges e contador forjado ia pro ranking.
        inc.stats = { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 };
        inc.bestiary = {}; inc.playSeconds = 0; inc.x = CITY_CENTER.x; inc.y = CITY_CENTER.y + 180;
        if (!fresh) {
          corr(`personagem novo no slot ${slot} resetado para nivel 1: progressao so com credito do servidor`);
          const d = derived({ ...inc, level: 1, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), equipment: {} });
          incoming.characters[slot] = { ...inc, level: 1, xp: 0, kills: 0, potHp: 0, potMp: 0, inventory: [], equipment: {}, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), points: 5, hp: d.maxHp, mana: d.maxMana, x: CITY_CENTER.x, y: CITY_CENTER.y + 180, bestiary: {}, stats: { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 } };
        }
        continue;
      }
      if (slot === REVIVE_EXTRA_SLOT) inc.reviveExtra = true;
      // identidade imutavel
      if (inc.name !== old.name || inc.classId !== old.classId || inc.createdAt !== old.createdAt) {
        corr(`identidade do slot ${slot} restaurada (${old.name}/${old.classId})`);
        incoming.characters[slot] = clone(old); continue;
      }
      // progressao: servidor manda
      if (inc.level !== old.level || inc.xp !== old.xp) corr(`nivel/XP do slot ${slot} restaurados do credito do servidor (Nv ${old.level}, XP ${old.xp})`);
      inc.level = old.level; inc.xp = old.xp;
      if (inc.kills !== old.kills) { inc.kills = old.kills; corr(`abates do slot ${slot} restaurados do servidor`); }
      for (const k of ['elites', 'bossKills', 'rareItems', 'drops']) inc.stats[k] = old.stats[k] || 0;
      inc.stats.bridges = clone(old.stats.bridges || {}); // servidor manda: cliente nao forja contador, snapshot velho nao rebaixa
      for (const [type, b] of Object.entries(inc.bestiary)) {
        const ob = old.bestiary?.[type] || { seen: 0, kills: 0 };
        b.kills = ob.kills || 0; b.seen = Math.max(ob.seen || 0, b.kills);
      }
      for (const [type, ob] of Object.entries(old.bestiary || {})) if (!inc.bestiary[type]) inc.bestiary[type] = clone(ob);
      // atributos: gastar pontos e livre; diminuir exige pergaminho de reset
      const attrDecreased = ATTRS.some(k => inc.attrs[k] < old.attrs[k]);
      if (attrDecreased && consumedKind('reset') < 1 && !old.priestFreeRespec) { inc.attrs = clone(old.attrs); corr(`atributos do slot ${slot} restaurados: redistribuir exige Pergaminho de Reset`); }
      else if (attrDecreased && old.priestFreeRespec) inc.priestFreeRespec = false; // redistribuicao gratis do Sacerdote consumida uma vez
      // orcamento pelo nivel do servidor (nao pelo nivel que o cliente alegou)
      let attrSum = ATTRS.reduce((s, k) => s + inc.attrs[k], 0);
      const budget = attrBudget(inc.level);
      if (attrSum > budget) {
        corr(`atributos do slot ${slot} limitados ao orcamento do nivel ${inc.level}`);
        while (attrSum > budget) { const k = ATTRS.reduce((a, b) => inc.attrs[a] >= inc.attrs[b] ? a : b); if (inc.attrs[k] <= 5) break; inc.attrs[k]--; attrSum--; }
      }
      inc.points = Math.max(0, budget - attrSum);
      // pocoes: so diminuem sem credito do servidor. Snapshot velho sem ack
      // do pickup nao apaga potion recem-coletada; com ack, consumo vale.
      if (inc.potHp > old.potHp || inc.potMp > old.potMp) corr(`pocoes do slot ${slot} limitadas ao servidor`);
      inc.potHp = Math.min(inc.potHp, old.potHp); inc.potMp = Math.min(inc.potMp, old.potMp);
      for (const guard of guards) {
        if (guard.slotIndex !== slot || lootAcks.has(guard.id)) continue;
        for (const kind of ['potHp', 'potMp']) {
          if (Number.isFinite(guard[kind]) && inc[kind] < guard[kind]) {
            inc[kind] = guard[kind];
            corr(`potion coletada preservada no slot ${slot}: snapshot velho nao apaga drop`);
          }
        }
      }
      // hp/mana/posicao: online manda o servidor; offline, regen plausivel
      const online = [...clients.values()].find(c => c.accountKey === accountKey && c.slotIndex === slot && c.player);
      const d = derived(inc, store.world?.unlockedMap || 1);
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
      inc.playSeconds = Math.max(old.playSeconds || 0, Math.min(inc.playSeconds || 0, Math.round((old.playSeconds || 0) + elapsedSec + 120)));
    }

    // --- bau: capacidade so cresce com expansao consumida ---
    const oldCap = stored.chest.capacity;
    if (incoming.chest.capacity < oldCap) { incoming.chest.capacity = oldCap; corr('capacidade do bau restaurada: nunca encolhe'); }
    if (incoming.chest.capacity > oldCap + consumedKind('chest_expansion')) {
      incoming.chest.capacity = oldCap + consumedKind('chest_expansion');
      corr('capacidade do bau limitada: expansao exige item de drop consumido');
    }
    if (incoming.chest.items.length > incoming.chest.capacity) corr('bau com overflow mantido: item nunca some por capacidade');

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
    const escrowIdSet = new Set(escrowItems().map(({ item }) => item.id));
    const validateList = (list, where) => list.filter(item => {
      if (!item.stackable && escrowIdSet.has(item.id) && !beforeAgg.ids.has(item.id)) { corr(`item em escrow nao volta ao perfil: ${item.name}`); return false; }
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
          if (item.fortify < oldFortify) item.fortify = oldFortify; // snapshot velho nao rebaixa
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
            if (!g && oldGem) return oldGem; // snapshot velho nao tira gema encaixada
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
    // Item registrado sumido do snapshot (velho/incompleto) volta p/ o bau:
    // nao existe descarte de equipamento; sumico legitimo e escrow/mercado.
    {
      const present = new Set(collectItems(incoming).map(({ item }) => item.id));
      const escrowIds = new Set(escrowItems().map(({ item }) => item.id));
      const deletedSlots = new Set(Array.isArray(incomingRaw.__deletedSlots) ? incomingRaw.__deletedSlots : []);
      for (const { item, where, slot } of collectItems(stored)) {
        if (item.stackable || present.has(item.id) || escrowIds.has(item.id)) continue;
        if (slot !== null && deletedSlots.has(slot)) continue;
        const reg = store.items[item.id];
        if (!reg || reg.owner !== accountKey) continue;
        if (incoming.chest.items.length < incoming.chest.capacity) { incoming.chest.items.push(clone(item)); present.add(item.id); corr(`item restaurado ao bau: ${item.name}`); }
        else {
          const char = incoming.characters.find(c => c && c.inventory.length < INVENTORY_CAP);
          if (char) { char.inventory.push(clone(item)); present.add(item.id); corr(`item restaurado a mochila: ${item.name}`); }
          else { incoming.chest.items.push(clone(item)); present.add(item.id); corr(`item restaurado ao bau (overflow): ${item.name}`); } // bau+mochilas cheios: overflow, nunca some
        }
      }
    }

    // Stack/item recem-coletado: snapshot velho sem ack nao reduz nem apaga.
    // Com ack do cliente, consumo/troca posterior e legitimo e a guarda sai.
    {
      const escrowStackQty = {};
      for (const { item, owner } of escrowItems()) if (owner === accountKey && item.stackable) {
        const k = stackKeyOf(item); escrowStackQty[k] = (escrowStackQty[k] || 0) + (item.count || 1);
      }
      for (const guard of guards) {
        if (lootAcks.has(guard.id)) continue;
        if (guard.stackKey && Number.isFinite(guard.stackQty)) {
          const presentQty = collectItems(incoming).filter(({ item }) => item.stackable && stackKeyOf(item) === guard.stackKey)
            .reduce((n, { item }) => n + (item.count || 1), 0) + (escrowStackQty[guard.stackKey] || 0);
          let missing = guard.stackQty - presentQty;
          if (missing > 0 && guard.item) {
            const template = normalizeItem(clone(guard.item));
            if (template) {
              const targetChar = incoming.characters[guard.slotIndex] || incoming.characters.find(Boolean);
              const lists = targetChar ? [targetChar.inventory, incoming.chest.items] : [incoming.chest.items];
              for (const list of lists) {
                for (const ex of list) {
                  if (!missing) break;
                  if (ex.stackable && stackKeyOf(ex) === guard.stackKey && (ex.count || 1) < 100) {
                    const add = Math.min(100 - (ex.count || 1), missing);
                    ex.count = (ex.count || 1) + add; missing -= add;
                  }
                }
              }
              while (missing > 0) {
                const chunk = Math.min(100, missing);
                const restored = { ...clone(template), id: newId('item'), count: chunk };
                if (targetChar && targetChar.inventory.length < INVENTORY_CAP) targetChar.inventory.push(restored);
                else incoming.chest.items.push(restored); // overflow: item nunca some
                registerItem(accountKey, restored, 'loot-guard-restore', { transfer: true });
                missing -= chunk;
              }
              corr(`stack coletado preservado: ${template.name}`);
            }
          }
        }
        if (guard.itemId) {
          const present = collectItems(incoming).some(({ item }) => item.id === guard.itemId);
          const inEscrow = escrowItems().some(({ item, owner }) => owner === accountKey && item.id === guard.itemId);
          if (!present && !inEscrow) {
            const storedItem = collectItems(stored).find(({ item }) => item.id === guard.itemId)?.item;
            if (storedItem) {
              incoming.chest.items.push(clone(storedItem)); // overflow: nunca some
              corr(`item coletado preservado no bau: ${storedItem.name}`);
            }
          }
        }
      }
      // Guarda cumprida ou confirmada pelo cliente nao fica para sempre.
      account.server.lootGuards = guards.filter(guard => {
        if (lootAcks.has(guard.id)) return false;
        if (guard.stackKey && Number.isFinite(guard.stackQty)) {
          const qty = collectItems(incoming).filter(({ item }) => item.stackable && stackKeyOf(item) === guard.stackKey)
            .reduce((n, { item }) => n + (item.count || 1), 0) + (escrowStackQty[guard.stackKey] || 0);
          if (qty >= guard.stackQty && incomingRaw.__lootAcks) return false;
        }
        if ((Number.isFinite(guard.potHp) || Number.isFinite(guard.potMp)) && incomingRaw.__lootAcks) {
          const ch = incoming.characters[guard.slotIndex];
          if (ch && (!Number.isFinite(guard.potHp) || ch.potHp >= guard.potHp) && (!Number.isFinite(guard.potMp) || ch.potMp >= guard.potMp)) return false;
        }
        return true;
      });
    }

    // --- conta: conquistas cosmeticas entram; pets/mortes sao do servidor ---
    const accProfile = normalizeAccountProfile(incomingRaw.account, account);
    const mergedAchievements = { ...(stored.account?.achievements || {}), ...accProfile.achievements };
    const incomingPets = normalizePets(incomingRaw.account?.pets);
    if (incomingPets.active && account.server.pets.unlocked[incomingPets.active]) { account.server.pets.active = incomingPets.active; account.server.pets.recalled = false; }
    else if (incomingPets.recalled) { account.server.pets.active = null; account.server.pets.recalled = true; }

    if (!incoming.characters[REVIVE_EXTRA_SLOT]) incoming.characters.length = NORMAL_CHARACTER_SLOTS;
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
  // Guild apos revive: conta ja membro volta a ser representada pelo
  // revivido; conta fora da guild readmite na guild do snapshot da morte
  // (se ainda existe). Guild dissolvida nao e recriada sozinha.
  function restoreGuildForRevive(accountKey, slotIndex, guildSnapshot = null) {
    const info = memberInfo(accountKey, slotIndex);
    if (!info) return { guild: null, changed: false, restored: false };
    const guild = guildOfAccount(accountKey);
    if (guild?.members[accountKey]) {
      const before = guild.members[accountKey].charName;
      Object.assign(guild.members[accountKey], info);
      return { guild, changed: before !== info.charName, restored: false };
    }
    const target = guildSnapshot?.id ? store.guilds[guildSnapshot.id] : null;
    if (!target) return { guild: null, changed: false, restored: false };
    const wasLeader = guildSnapshot.leader === true || guildSnapshot.role === 'leader';
    const leaderDangling = !target.members[target.leaderAccountKey];
    const role = wasLeader && (target.leaderAccountKey === accountKey || leaderDangling) ? 'leader' : wasLeader ? 'officer' : (guildSnapshot.role === 'officer' ? 'officer' : 'member');
    target.members[accountKey] = { ...info, role, joinedAt: Date.now() };
    if (role === 'leader') target.leaderAccountKey = accountKey;
    return { guild: target, changed: true, restored: true };
  }

  // ---------- Mercado item-por-item com escrow ----------
  function deliverOrOverflow(accountKey, item, quantity, preferredSlot = null) {
    if (deliverToAccount(accountKey, item, quantity, preferredSlot)) { recordDeliveryGuard(accountKey, preferredSlot, item); return true; }
    const account = store.accounts[accountKey];
    if (!account) return false;
    if (item === 'potHp' || item === 'potMp') {
      // Sem personagem o contador nao existe: guarda como item de pocao no
      // bau (usavel depois, volta ao contador). Escrow nunca some.
      const potionItem = normalizeItem({ id: newId('item'), kind: item === 'potHp' ? 'potion_hp' : 'potion_mp', name: item === 'potHp' ? '🧪 Poção de HP' : '🔵 Poção de Mana', rarity: 'common', level: 1, count: quantity });
      account.profile.chest.items.push(potionItem);
      registerItem(accountKey, potionItem, 'deliver-overflow-potion');
      return true;
    }
    const copy = clone(item); copy.count = quantity;
    account.profile.chest.items.push(copy); // overflow do bau: nunca perde item em devolucao
    registerItem(accountKey, copy, 'deliver-overflow', { transfer: true });
    recordDeliveryGuard(accountKey, preferredSlot, copy);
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
  function takeFromList(found, quantity, accountKey = null) {
    const item = clone(found.item);
    item.count = quantity;
    const countable = found.item.stackable || found.item.kind === 'potion_hp' || found.item.kind === 'potion_mp';
    if (countable && (found.item.count || 1) > quantity) {
      found.item.count -= quantity;
      // Parte que entra em escrow e um stack novo: id proprio, senao o
      // restante e o escrow compartilham identidade e o ledger confunde.
      item.id = newId('item');
      if (accountKey) registerItem(accountKey, item, 'market-split');
    } else found.list.splice(found.index, 1);
    return item;
  }
  function marketCreateListing(accountKey, { slotIndex = null, sourceType = 'item', itemId = null, quantity = 1, want = null } = {}) {
    const account = store.accounts[accountKey];
    if (!['item', 'potHp', 'potMp'].includes(sourceType)) return { ok: false, reason: 'Tipo de anúncio inválido.' };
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
      lowerLootGuardsForPotion(accountKey, account.profile.characters.indexOf(sellerChar), sourceType, sellerChar[sourceType]);
      item = normalizeItem({ id: newId('item'), kind: sourceType === 'potHp' ? 'potion_hp' : 'potion_mp', name: sourceType === 'potHp' ? '🧪 Poção de HP' : '🔵 Poção de Mana', rarity: 'common', level: 1, count: quantity });
      registerItem(accountKey, item, 'market-potion');
    } else {
      const found = findOwnedItem(accountKey, clean(itemId, 80), slotIndex);
      if (!found) return { ok: false, reason: 'Item não encontrado na mochila ou no baú.' };
      if (found.item.locked && found.item.kind !== 'visual_boss') return { ok: false, reason: 'Item travado não pode ser anunciado.' };
      const available = found.item.stackable || found.item.kind === 'potion_hp' || found.item.kind === 'potion_mp' ? found.item.count || 1 : 1;
      if (quantity > available) return { ok: false, reason: 'Quantidade maior que a disponível.' };
      item = takeFromList(found, quantity, accountKey);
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
    if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') deliverOrOverflow(accountKey, listing.sourceType, listing.quantity);
    else deliverOrOverflow(accountKey, listing.item, listing.quantity);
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
    if (Array.isArray(paymentItemIds) && paymentItemIds.length > 100) return { ok: false, reason: 'Itens de pagamento demais.' };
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
      lowerLootGuardsForPotion(accountKey, account.profile.characters.indexOf(buyerChar), want.value, buyerChar[want.value]);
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
        const qty = Math.min(choice.quantity, found.item.stackable || found.item.kind === 'potion_hp' || found.item.kind === 'potion_mp' ? found.item.count || 1 : 1, want.quantity - matched);
        if (qty <= 0) continue;
        taken.push(takeFromList(found, qty, accountKey));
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
    if (!store.accounts[sellerAccountKey] || !store.accounts[offer.buyerAccountKey])
      return { ok: false, reason: 'Conta da troca não encontrada; escrow mantido.' };
    const buyerReceived = bundleOfListing(listing);
    const sellerReceived = bundleOfPayment(offer);
    if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') {
      deliverOrOverflow(offer.buyerAccountKey, listing.sourceType, listing.quantity, offer.buyerSlotIndex);
    } else {
      // Entrega primeiro (deliverToAccount registra a transferencia): se
      // nao couber, escrow e dono registrado ficam intactos p/ tentar de novo.
      if (!deliverToAccount(offer.buyerAccountKey, listing.item, listing.quantity, offer.buyerSlotIndex))
        return { ok: false, reason: 'Comprador sem espaço na mochila e no baú.' };
      recordDeliveryGuard(offer.buyerAccountKey, offer.buyerSlotIndex, listing.item);
      lowerLootGuardsForStack(sellerAccountKey, listing.item, listing.quantity);
    }
    for (const item of offer.paymentItems || []) lowerLootGuardsForStack(offer.buyerAccountKey, item, item.count || 1);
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
    // Caminho legado (HTTP/WS antigo): aceitar NAO executa a troca. Vale a
    // mesma regra do cliente novo: proposta aceita aguarda confirmacao dos
    // dois lados (tradeConfirm / POST /api/market/offers/:id/confirm).
    const listing = store.market.listings[listingId];
    const offer = listing?.offers?.[offerId];
    if (!listing || !offer || !['pending', 'accepted'].includes(offer.status)) return { ok: false, reason: 'Proposta não encontrada.' };
    if (listing.sellerAccountKey !== accountKey) return { ok: false, reason: 'Só quem anunciou confirma a troca.' };
    return marketTradeRespond(accountKey, { tradeId: offerId, accept });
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
    if (!listing || !offer || !['pending', 'accepted'].includes(offer.status)) return { ok: false, reason: 'Proposta não encontrada.' };
    if (accept && offer.status !== 'pending') return { ok: false, reason: 'Proposta já aceita, aguardando confirmação dos dois lados.' };
    if (listing.sellerAccountKey !== accountKey) return { ok: false, reason: 'Só quem anunciou responde a proposta.' };
    if (offer.expiresAt < Date.now()) { returnOfferPayment(offer); offer.status = 'expired'; bumpRevision(offer.buyerAccountKey, 'market'); recomputeLedger(); return { ok: true, expired: true, accepted: false, buyerAccountKey: offer.buyerAccountKey, listingId: listing.id, tradeId: offer.id, reason: 'Proposta expirada; pagamento devolvido.' }; }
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
    if (offer.expiresAt < Date.now()) { returnOfferPayment(offer); offer.status = 'expired'; bumpRevision(offer.buyerAccountKey, 'market'); recomputeLedger(); return { ok: true, expired: true, accepted: false, buyerAccountKey: offer.buyerAccountKey, sellerAccountKey: listing.sellerAccountKey, listingId: listing.id, tradeId: offer.id, reason: 'Troca expirada; pagamento devolvido.' }; }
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
  const round3 = v => Math.round((+v || 0) * 1000) / 1000;
  function publicPlayer(c) {
    if (!c.player) return null;
    const guild = c.accountKey ? guildOfAccount(c.accountKey) : null;
    const p = c.player;
    // Campos explicitos e numeros arredondados: playerState e a mensagem mais
    // frequente do servidor; float de 17 digitos e spread do objeto interno
    // so pesavam no JSON de todo mundo. Protocolo (campos) identico.
    return {
      // Presenca publica so com nome do personagem + accountId opaco:
      // login nunca vai no broadcast (ranking/guild idem).
      id: c.id, accountId: store.accounts[c.accountKey]?.id || null, name: p.name, classId: p.classId, level: p.level,
      x: Math.round(p.x), y: Math.round(p.y),
      hp: Math.round(p.hp), maxHp: p.maxHp, mana: Math.round(p.mana), maxMana: p.maxMana,
      facing: round3(p.facing), moveAngle: round3(p.moveAngle), aimAngle: round3(p.aimAngle),
      moving: !!p.moving, dashing: !!p.dashing, attacking: !!p.attacking,
      petType: p.petType || null, petX: Math.round(p.petX ?? p.x), petY: Math.round(p.petY ?? p.y),
      petFacing: round3(p.petFacing), petMoving: !!p.petMoving, petAttacking: !!p.petAttacking,
      partyId: c.partyId || null, guildId: guild?.id || null, guildName: guild?.name || null, slotIndex: c.slotIndex,
      ...(c.ghostUntil ? { ghost: true } : null),
    };
  }
  const partyOf = c => c.partyId ? parties.get(c.partyId) : null;
  function partyPayload(party) {
    if (!party) return null;
    return { id: party.id, leaderId: party.leaderId, target: party.target || null, members: [...party.members].map(id => publicPlayer(clients.get(id))).filter(Boolean) };
  }
  function sendParty(party) { if (!party) return; const frame = encodeFrame(JSON.stringify({ type: 'party', party: partyPayload(party) })); for (const id of party.members) sendFrame(clients.get(id), frame); }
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
    syncSummaries(accountKey, true);
    for (const c of clients.values()) if (c.accountKey === accountKey) send(c, { type: 'profileSaved', revision: account.revision, reason });
  }
  function tryMoveEntity(p, dx, dy) {
    // Mesmo deslize do cliente: eixos separados e, na margem curva, projecao
    // tangente com a normal analitica da forma limitante (ilha ou ponte).
    const sx = p.x, sy = p.y;
    if (isWalkable(p.x + dx, p.y, 12)) p.x += dx;
    if (isWalkable(p.x, p.y + dy, 12)) p.y += dy;
    const want = Math.hypot(dx, dy), got = Math.hypot(p.x - sx, p.y - sy);
    if (want > .01 && got < want * .85) {
      let nx = 0, ny = 0, bestSlack = 1e9;
      for (const isl of [CENTRAL_ISLAND, ...BIOMES]) {
        const ddx = sx - isl.x, ddy = sy - isl.y, d = Math.hypot(ddx, ddy) || 1, slack = isl.r - 12 - d;
        if (slack < bestSlack) { bestSlack = slack; nx = ddx / d; ny = ddy / d; }
      }
      for (const br of BRIDGES) {
        const ddx = sx - CITY_CENTER.x, ddy = sy - CITY_CENTER.y;
        const proj = ddx * br.ux + ddy * br.uy, perp = ddx * br.vx + ddy * br.vy;
        if (proj >= br.from && proj <= br.to) {
          const slack = br.halfWidth - 12 - Math.abs(perp);
          if (slack < bestSlack) { bestSlack = slack; const sgn = perp >= 0 ? 1 : -1; nx = br.vx * sgn; ny = br.vy * sgn; }
        }
      }
      if (bestSlack < 60) {
        const into = dx * nx + dy * ny;
        if (into > 0) {
          const tx = dx - into * nx, ty = dy - into * ny;
          if (Math.hypot(tx, ty) > want * .18) {
            let placed = false;
            for (const sc of [1, .6, .35, .18]) {
              if (isWalkable(sx + tx * sc, sy + ty * sc, 12)) { p.x = sx + tx * sc; p.y = sy + ty * sc; placed = true; break; }
            }
            if (!placed || Math.hypot(p.x - sx, p.y - sy) < got) {
              p.x = sx + (isWalkable(sx + dx, sy, 12) ? dx : 0); p.y = sy;
              if (isWalkable(p.x, sy + dy, 12)) p.y = sy + dy;
            }
          }
        }
      }
    }
    p.x = clamp(p.x, 30, WORLD.w - 30); p.y = clamp(p.y, 30, WORLD.h - 30);
  }
  function collideCitySolids(c) {
    // Casas e NPCs solidos tambem no servidor, com a mesma projecao de
    // velocidade do cliente: desliza em vez de a correcao arrastar p/ dentro.
    const p = c.player;
    if (Math.abs(p.x - CITY_CENTER.x) > 800 || Math.abs(p.y - CITY_CENTER.y) > 800) return;
    const killInto = (nx, ny) => {
      const into = (c.moveVx || 0) * nx + (c.moveVy || 0) * ny;
      if (into < 0) { c.moveVx -= into * nx; c.moveVy -= into * ny; }
    };
    for (const n of CITY_NPCS) {
      const ddx = p.x - n.x, ddy = p.y - n.y, d = Math.hypot(ddx, ddy), min = PLAYER_RADIUS + 21;
      if (d < min) { const nx = d > .01 ? ddx / d : 1, ny = d > .01 ? ddy / d : 0; p.x = n.x + nx * min; p.y = n.y + ny * min; killInto(nx, ny); }
    }
    for (const h of CITY_HOUSES) {
      const cx = clamp(p.x, h.x, h.x + h.w), cy = clamp(p.y, h.y, h.y + h.h);
      const ddx = p.x - cx, ddy = p.y - cy, d = Math.hypot(ddx, ddy);
      if (d >= PLAYER_RADIUS) continue;
      if (d > .01) { p.x = cx + ddx / d * PLAYER_RADIUS; p.y = cy + ddy / d * PLAYER_RADIUS; killInto(ddx / d, ddy / d); }
      else {
        const left = p.x - h.x, right = h.x + h.w - p.x, top = p.y - h.y, bottom = h.y + h.h - p.y;
        const m = Math.min(left, right, top, bottom);
        if (m === left) { p.x = h.x - PLAYER_RADIUS; killInto(-1, 0); }
        else if (m === right) { p.x = h.x + h.w + PLAYER_RADIUS; killInto(1, 0); }
        else if (m === top) { p.y = h.y - PLAYER_RADIUS; killInto(0, -1); }
        else { p.y = h.y + h.h + PLAYER_RADIUS; killInto(0, 1); }
      }
    }
  }
  function collideDecorSolids(c) {
    // Mesmo pushCircle do cliente: raio 23 + r*.55, 3 iteracoes, ordem _i,
    // projecao de velocidade p/ deslizar no tronco em vez de grudar.
    const p = c.player, solids = [];
    const gx0 = Math.floor((p.x - 220) / 1000), gx1 = Math.floor((p.x + 220) / 1000);
    const gy0 = Math.floor((p.y - 220) / 1000), gy1 = Math.floor((p.y + 220) / 1000);
    for (let gx = gx0; gx <= gx1; gx++) for (let gy = gy0; gy <= gy1; gy++) {
      const cell = DECOR_GRID.get(gx + ':' + gy);
      if (cell) for (const d of cell) if (Math.abs(d.x - p.x) < 220 && Math.abs(d.y - p.y) < 220) solids.push(d);
    }
    if (!solids.length) return;
    solids.sort((a, b) => a._i - b._i);
    const killInto = (nx, ny) => { const into = (c.moveVx || 0) * nx + (c.moveVy || 0) * ny; if (into < 0) { c.moveVx -= into * nx; c.moveVy -= into * ny; } };
    for (let iter = 0; iter < 3; iter++) for (const d of solids) {
      const min = PLAYER_RADIUS + d.r * .55, ddx = p.x - d.x, ddy = p.y - d.y, dist = Math.hypot(ddx, ddy);
      if (dist < min) { const nx = dist > .01 ? ddx / dist : 1, ny = dist > .01 ? ddy / dist : 0;
        p.x = d.x + nx * min; p.y = d.y + ny * min; killInto(nx, ny); }
    }
  }
  function collideAllSolids(c) { collideDecorSolids(c); collideCitySolids(c); }
  function stepPlayerMovement(c, dx, dy, dt, now, dashOnlyBefore = 0) {
    // Integra o intervalo entre mensagens em subpassos de ate 1/90s, cortando
    // na fronteira do dash: dash que comeca/termina no meio do intervalo nao
    // vira velocidade errada no intervalo inteiro.
    let remaining = dt, cursor = now - dt * 1000;
    c.moveVx = c.moveVx || 0; c.moveVy = c.moveVy || 0;
    while (remaining > 0) {
      if (!c.player) return; // morte no contato do dash encerra o passo
      let step = Math.min(remaining, 1 / 90);
      const dashing = cursor >= (c.dashStartAt || 0) && cursor < (c.dashUntil || 0);
      if (dashing) step = Math.min(step, Math.max(0, (c.dashUntil - cursor) / 1000));
      else if (cursor < (c.dashStartAt || 0)) step = Math.min(step, Math.max(0, (c.dashStartAt - cursor) / 1000));
      if (step <= 0) { cursor = dashing ? c.dashUntil : c.dashStartAt; continue; }
      if (!dashing && cursor < dashOnlyBefore) {
        // trecho velho do gap: so o dash autorizado integra, andar normal nao
      } else if (dashing) {
        const dexSpeed = moveSpeedForDex(c.player.attrs?.destreza);
        c.moveVx = Math.cos(c.dashAngle) * dexSpeed;
        c.moveVy = Math.sin(c.dashAngle) * dexSpeed;
        tryMoveEntity(c.player, Math.cos(c.dashAngle) * DASH_SPEED * step, Math.sin(c.dashAngle) * DASH_SPEED * step);
        // Contato no dash machuca online igual ao solo (0,75x, trava de
        // 500ms por monstro/jogador): atravessar mob nao e gratis.
        for (const m of monsters.values()) {
          const nowMs = Date.now();
          if (nowMs < m.deadUntil || Math.abs(m.x - c.player.x) > 90 || Math.abs(m.y - c.player.y) > 90) continue;
          if (m.boss && !inDome(c.player)) continue;
          if (!m.boss && inDome(c.player)) continue;
          if (Math.hypot(m.x - c.player.x, m.y - c.player.y) >= m.radius + PLAYER_RADIUS) continue;
          if (m.dashHitBy === c.id && nowMs - (m.dashHitAt || 0) <= 500) continue;
          m.dashHitBy = c.id; m.dashHitAt = nowMs;
          if (damagePlayer(c, m.damage * 0.75, m.name + ' (contato no dash)', m.level, { category: m.category, boss: m.boss })) break;
          if (!c.player || inCity(c.player)) break;
        }
      } else {
        const dexSpeed = moveSpeedForDex(c.player.attrs?.destreza);
        const tx = dx * dexSpeed, ty = dy * dexSpeed;
        const oldVx = c.moveVx, oldVy = c.moveVy, curSpeed = Math.hypot(oldVx, oldVy);
        const accelScale = dexSpeed / PLAYER_SPEED; // tempos de resposta iguais em qualquer Destreza
        let rate = PLAYER_BRAKE * accelScale;
        if (dx || dy) {
          const misalign = curSpeed > 1 ? clamp(1 - (oldVx * tx + oldVy * ty) / (curSpeed * dexSpeed), 0, 2) : 0;
          rate = PLAYER_ACCEL * accelScale * (1 + .45 * misalign);
        }
        const dvx = tx - c.moveVx, dvy = ty - c.moveVy, dv = Math.hypot(dvx, dvy);
        if (dv > 0) { const k = Math.min(1, rate * step / dv); c.moveVx += dvx * k; c.moveVy += dvy * k; }
        const stepVx = (oldVx + c.moveVx) / 2, stepVy = (oldVy + c.moveVy) / 2;
        if (Math.hypot(stepVx, stepVy) > 2) tryMoveEntity(c.player, stepVx * step, stepVy * step);
      }
      collideAllSolids(c);
      remaining -= step; cursor += step * 1000;
    }
    c.player.dashing = now < (c.dashUntil || 0);
    c.player.moving = c.player.dashing || !!(dx || dy) || Math.hypot(c.moveVx, c.moveVy) > 20;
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
  // playerState por interesse: so quem esta perto (mesmo raio do monsterSync),
  // party e oponente de duelo. Antes era global a cada move (20/s por jogador
  // p/ todo o servidor, mesmo parado do outro lado do mapa).
  // Movimento e coalescido a ~11 Hz com flush final garantido (interpolacao
  // do cliente extrapola 90ms); evento importante (dano, dash, skill, pocao,
  // party) chama com force e sai na hora. Estado identico ao ultimo enviado
  // nao reenvia: jogador parado nao gera trafego.
  const PLAYER_SYNC_RADIUS = 2600, PLAYER_STATE_MIN_MS = 90;
  function broadcastState(c, force = false) {
    if (!c.player) return;
    const party = partyOf(c);
    if (party && Date.now() - (party.lastVitalsAt || 0) > 500) { party.lastVitalsAt = Date.now(); sendParty(party); }
    const now = Date.now();
    const since = now - (c.lastStateBroadcastAt || 0);
    if (!force && since < PLAYER_STATE_MIN_MS) {
      if (!c.stateFlushTimer) {
        c.stateFlushTimer = setTimeout(() => { c.stateFlushTimer = null; broadcastState(c, true); }, PLAYER_STATE_MIN_MS - since);
        if (c.stateFlushTimer.unref) c.stateFlushTimer.unref();
      }
      return;
    }
    if (c.stateFlushTimer) { clearTimeout(c.stateFlushTimer); c.stateFlushTimer = null; }
    const pub = publicPlayer(c);
    // Assinatura sem JSON.stringify do objeto inteiro (era 2 stringify por
    // broadcast: assinatura + frame). Estatico muda raro (nivel/guild/party/
    // pet/maxHp); dinamico e posicao/vital/animacao.
    const staticSig = [pub.accountId, pub.name, pub.classId, pub.level, pub.maxHp, pub.maxMana, pub.petType, pub.partyId, pub.guildId, pub.guildName, pub.slotIndex].join(':');
    const sig = staticSig + '|' + [pub.x, pub.y, pub.hp, pub.mana, pub.facing, pub.moveAngle, pub.aimAngle, pub.moving ? 1 : 0, pub.dashing ? 1 : 0, pub.attacking ? 1 : 0, pub.petX, pub.petY, pub.petFacing, pub.petMoving ? 1 : 0, pub.petAttacking ? 1 : 0, pub.ghost ? 1 : 0].join(':');
    const duel = c.duelId ? duels.get(c.duelId) : null;
    const duelOpponentId = duel ? (duel.a === c.id ? duel.b : duel.a) : null;
    const partyIds = party ? party.members : null;
    const nearNow = new Set();
    const recipients = [];
    for (const o of clients.values()) {
      if (o === c || !o.player || o.ghostUntil) continue;
      const dx = o.player.x - c.player.x, dy = o.player.y - c.player.y;
      const near = dx * dx + dy * dy <= PLAYER_SYNC_RADIUS * PLAYER_SYNC_RADIUS;
      if (near) nearNow.add(o.id);
      if (near || (partyIds && partyIds.has(o.id)) || o.id === duelOpponentId) recipients.push(o);
    }
    // Quem acabou de entrar no raio recebe o estado atual de quem ja estava
    // perto (e vice-versa): sem isso, jogador parado fora do raio ficava com
    // posicao velha na tela de quem se aproximou ate ele se mexer de novo.
    const knownNear = c.nearIds || new Set();
    let hasNewNear = false;
    for (const o of recipients) {
      if (nearNow.has(o.id) && !knownNear.has(o.id)) { hasNewNear = true; send(c, { type: 'playerState', player: publicPlayer(o) }); }
    }
    c.nearIds = nearNow;
    if (!force && !hasNewNear && sig === c.lastStateSig) { c.lastStateBroadcastAt = now; return; }
    c.lastStateSig = sig;
    c.lastStateBroadcastAt = now;
    if (!recipients.length) return;
    // Payload enxuto no caminho quente: nome/classe/guild/party/conta ja
    // foram no welcome/playerJoined e o cliente funde no remoto conhecido.
    // Completo quando o estatico muda, alguem entra no raio ou a cada 5s
    // (refresh: quem perdeu um frame droppable se corrige sozinho).
    const full = hasNewNear || staticSig !== c.lastStateStaticSig || now - (c.lastStateFullAt || 0) >= 5000;
    if (full) { c.lastStateStaticSig = staticSig; c.lastStateFullAt = now; }
    const payload = full ? pub : {
      id: pub.id, level: pub.level, x: pub.x, y: pub.y, hp: pub.hp, maxHp: pub.maxHp, mana: pub.mana, maxMana: pub.maxMana,
      facing: pub.facing, moveAngle: pub.moveAngle, aimAngle: pub.aimAngle,
      moving: pub.moving, dashing: pub.dashing, attacking: pub.attacking,
      petType: pub.petType, petX: pub.petX, petY: pub.petY, petFacing: pub.petFacing, petMoving: pub.petMoving, petAttacking: pub.petAttacking,
      ...(pub.ghost ? { ghost: true } : null),
    };
    const frame = encodeFrame(JSON.stringify({ type: 'playerState', player: payload }));
    for (const o of recipients) sendFrame(o, frame, true);
  }
  function handleMove(c, msg) {
    const now = Date.now();
    if (!rateAllow(c, 'move', 60, 1000)) return; // 60/s: flush pos-stall nao descarta move ao vivo
    const seq = Number.isInteger(msg.seq) ? msg.seq : null;
    if (seq !== null && c.lastSeq !== undefined && seq <= c.lastSeq) return;
    if (seq !== null) c.lastSeq = seq;
    const rawDtMs = now - (c.lastMoveAt || now - 50);
    const dt = clamp(rawDtMs, 0, 600) / 1000; // credita gap real ate 600ms: stall nao vira puxao/snap, velocidade media nao passa do teto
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
    // O intervalo que acabou de passar foi vivido com a intencao ANTERIOR.
    // Integrar a intencao nova retroativamente fazia virar/parar andar
    // 50-150ms no passado (ate ~51px por curva): zigzag de WASD virava
    // rubber-band. Agora a posicao do ack descreve o instante do envio,
    // igual a previsao que o cliente guarda por seq.
    const prevDx = c.lastDx || 0, prevDy = c.lastDy || 0;
    // Gap longo com dash no meio: integra a janela inteira do dash (max
    // 235px autorizados) e mantem o teto de 150ms para o andar normal.
    const dashGap = rawDtMs > 600 && c.dashUntil && now - (c.dashStartAt || 0) < 2000;
    if (dashGap) stepPlayerMovement(c, prevDx, prevDy, Math.min(rawDtMs, 1000) / 1000, now, now - 150);
    else stepPlayerMovement(c, prevDx, prevDy, dt, now); // integra intencao anterior no intervalo que passou (ack = instante do envio); gap creditado ate 600ms sem puxao
    const dashWanted = msg.dash === true || msg.dash?.active === true || msg.dashing === true;
    if (dashWanted) startDash(c, Number.isFinite(+msg.dashAngle) ? +msg.dashAngle : Number.isFinite(+msg.dash?.angle) ? +msg.dash.angle : (len > 0 ? Math.atan2(dy, dx) : c.player.aimAngle));
    c.lastDx = len > 0 ? dx : 0; c.lastDy = len > 0 ? dy : 0;
    c.player.dashing = now < (c.dashUntil || 0);
    c.player.moving = c.player.dashing || len > 0 || Math.hypot(c.moveVx || 0, c.moveVy || 0) > 20;
    c.player.attacking = now < (c.attackAnimUntil || 0);
    applyPetState(c, msg);
    // Correction so quando algo mudou (ou heartbeat de 1s): cliente manda move
    // a cada 50ms mesmo parado, e correction identica 20/s era metade do
    // trafego percebido como lag. Movendo/dash/HP/mana mudando sai sempre.
    // HP/mana fora da assinatura: mudanca de vital ja vai em 'vitals' proprio.
    const corrSig = [Math.round(c.player.x), Math.round(c.player.y), c.player.level, c.dashReadyAt || 0].join(':');
    if (len > 0 || c.player.dashing || corrSig !== c.lastCorrectionSig || now - (c.lastCorrectionAt || 0) >= 1000) {
      c.lastCorrectionSig = corrSig; c.lastCorrectionAt = now;
      send(c, { type: 'correction', seq, ackSeq: seq, x: Math.round(c.player.x * 10) / 10, y: Math.round(c.player.y * 10) / 10, hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, level: c.player.level, dashReadyAt: c.dashReadyAt || 0, dashCdRemainingMs: Math.max(0, (c.dashReadyAt || 0) - now) });
    }
    broadcastState(c);
  }
  function startDash(c, angle) {
    const now = Date.now();
    if (now < (c.dashReadyAt || 0)) return false;
    c.dashAngle = angle;
    c.dashStartAt = now;
    c.dashUntil = now + DASH_MS;
    c.dashReadyAt = now + DASH_CD_MS;
    c.player.dashing = true;
    return true;
  }
  function handleLegacyState(c, msg) {
    // Compatibilidade: x/y sao posicao DESEJADA. Servidor anda no maximo
    // velocidade do personagem conforme Destreza, teto 408 (+ dash com cooldown) na direcao dela. hp/level sao ignorados.
    const now = Date.now();
    if (!rateAllow(c, 'move', 60, 1000)) return;
    const dt = clamp(now - (c.lastMoveAt || now - 50), 0, 150) / 1000; // legado: posicao desejada do cliente, teto curto anti-salto
    c.lastMoveAt = now;
    if (Number.isFinite(+msg.facing)) c.player.facing = +msg.facing;
    if (Number.isFinite(+msg.moveAngle)) c.player.moveAngle = +msg.moveAngle;
    if (Number.isFinite(+msg.aimAngle)) c.player.aimAngle = +msg.aimAngle;
    const desiredX = clamp(num(msg.x, c.player.x), 30, WORLD.w - 30);
    const desiredY = clamp(num(msg.y, c.player.y), 30, WORLD.h - 30);
    const dx = desiredX - c.player.x, dy = desiredY - c.player.y;
    const dist = Math.hypot(dx, dy);
    if (msg.dashing && dist > 10) startDash(c, Math.atan2(dy, dx));
    const dexSpeed = moveSpeedForDex(c.player.attrs?.destreza);
    const speed = now < c.dashUntil ? DASH_SPEED : dexSpeed;
    const maxDist = speed * dt + 6; // folga de rede pequena
    if (dist > 0.5) {
      const step = Math.min(dist, maxDist);
      tryMoveEntity(c.player, dx / dist * step, dy / dist * step);
      if (dt > 0) { c.moveVx = clamp(dx / dist * step / dt, -dexSpeed, dexSpeed); c.moveVy = clamp(dy / dist * step / dt, -dexSpeed, dexSpeed); }
      collideAllSolids(c);
      c.player.moving = true;
    } else c.player.moving = !!msg.moving;
    c.player.dashing = now < c.dashUntil;
    c.player.attacking = !!msg.attacking;
    if (msg.attacking) c.attackAnimUntil = now + 340;
    applyPetState(c, msg);
    send(c, { type: 'correction', seq: Number.isInteger(msg.seq) ? msg.seq : null, ackSeq: Number.isInteger(msg.seq) ? msg.seq : null, x: c.player.x, y: c.player.y, hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, level: c.player.level, dashReadyAt: c.dashReadyAt || 0, dashCdRemainingMs: Math.max(0, (c.dashReadyAt || 0) - now), ...(dist > maxDist + 120 ? { reason: 'teleporte recusado: velocidade maxima 340' } : {}) });
    broadcastState(c);
  }
  const monsterPublic = m => ({ netId: m.netId, type: m.type, baseName: m.baseName, name: m.name, biome: m.biome, level: m.level, category: m.category, stars: m.stars, elite: m.elite, boss: m.boss, x: Math.round(m.x), y: Math.round(m.y), homeX: Math.round(m.homeX), homeY: Math.round(m.homeY), hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, damage: Math.round(m.damage), defense: Math.round(m.defense), speed: Math.round(m.speed), range: m.range, radius: Math.round(m.radius), xp: m.xp, dead: Date.now() < m.deadUntil, deadUntil: m.deadUntil || 0, respawnSeconds: m.deadUntil ? Math.max(0, (m.deadUntil - Date.now()) / 1000) : 0 });
  // monsterSync: identidade completa (nome/estrela/Nv/tipo/categoria) no
  // primeiro sync de cada cliente, a cada respawn (syncGen novo) e a cada
  // 10s de refresh; entre isso vai so o delta (posicao/estado/HP), que o
  // cliente funde no mob conhecido sem perder a placa. Antes a identidade
  // inteira (~263B) repetia a 5Hz por mob em chase p/ todo mundo no raio:
  // 40 mobs = ~55KB/s/cliente so de nome repetido. O tipo do mob vai em
  // monsterType: type e o tipo da MENSAGEM (chave duplicada type
  // sobrescrevia 'monsterSync' e o cliente descartava).
  const monsterSyncPublic = m => ({ type: 'monsterSync', netId: m.netId, monsterType: m.type, baseName: m.baseName, name: m.name, biome: m.biome, level: m.level, category: m.category, stars: m.stars, x: Math.round(m.x), y: Math.round(m.y), state: m.state, hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, elite: !!m.elite, boss: !!m.boss });
  const MONSTER_SYNC_FULL_MS = 10000;
  function sendMonsterSync(m) {
    const now = Date.now(), gen = m.syncGen || 0;
    let fullFrame = null, deltaFrame = null;
    for (const c of clients.values()) {
      if (!c.player || c.ghostUntil) continue;
      const dx = c.player.x - m.x, dy = c.player.y - m.y;
      if (dx * dx + dy * dy > 2600 * 2600) continue;
      if (!c.monsterSyncSeen) c.monsterSyncSeen = new Map();
      const seen = c.monsterSyncSeen.get(m.netId);
      if (!seen || seen.gen !== gen || now - seen.at >= MONSTER_SYNC_FULL_MS) {
        c.monsterSyncSeen.set(m.netId, { gen, at: now });
        if (!fullFrame) fullFrame = encodeFrame(JSON.stringify(monsterSyncPublic(m)));
        sendFrame(c, fullFrame, true);
      } else {
        if (!deltaFrame) deltaFrame = encodeFrame(JSON.stringify({ type: 'monsterSync', netId: m.netId, x: Math.round(m.x), y: Math.round(m.y), state: m.state, hp: Math.max(0, Math.round(m.hp)) }));
        sendFrame(c, deltaFrame, true);
      }
    }
  }
  // Welcome enxuto: identidade + posicao + HP dos 781. Stats (dano/defesa/
  // velocidade/raio/xp) o cliente recalcula no spawnMonster pelo tipo/nivel/
  // categoria; nome vai porque a posicao atual pode estar fora do bioma de
  // origem (chase) e o nome derivado de la sairia errado. home so quando o
  // mob esta deslocado; dead/respawn so quando morto; categoria comum e
  // elite/boss falsos sao o padrao do cliente e nao viajam.
  const monsterWelcomePublic = m => {
    const out = { netId: m.netId, type: m.type, name: m.name, level: m.level, x: Math.round(m.x), y: Math.round(m.y), hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp };
    if (m.category && m.category !== 'common' && m.category !== 'mapBoss') out.category = m.category;
    if (m.elite) out.elite = true;
    if (m.boss) { out.boss = true; out.speed = Math.round(m.speed); }
    if (Math.hypot(m.homeX - m.x, m.homeY - m.y) > 4) { out.homeX = Math.round(m.homeX); out.homeY = Math.round(m.homeY); }
    if (Date.now() < m.deadUntil) { out.dead = true; out.respawnSeconds = Math.round(Math.max(0, (m.deadUntil - Date.now()) / 1000)); }
    return out;
  };
  // ownerAccountId e o id opaco da conta (mesmo da presenca, nunca o login):
  // sem ele o cliente nao sabia que o drop reservado era de outro e o E/clique
  // tentava esse drop e ignorava o pegavel do lado.
  const dropPublic = d => ({ dropId: d.id, type: d.type, label: d.label, item: d.item ? clone(d.item) : null, x: Math.round(d.x), y: Math.round(d.y), reservedUntil: d.reservedUntil, expiresAt: d.expiresAt, bossChest: !!d.bossChest, ownerAccountId: store.accounts[d.reservedFor || d.ownerAccountKey]?.id || null });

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
      const d = derived(char, store.world?.unlockedMap || 1);
      c.player.level = char.level; c.player.maxHp = d.maxHp; c.player.maxMana = d.maxMana;
      if (levelsGained > 0) { c.player.hp = d.maxHp; c.player.mana = d.maxMana; refreshGuildMember(c.accountKey, c.slotIndex); }
      char.hp = Math.round(c.player.hp); char.mana = Math.round(c.player.mana);
      bumpRevisionLight(c.accountKey, 'xp');
    }
    char.points = Math.max(0, attrBudget(char.level) - ATTRS.reduce((sum,k)=>sum+(char.attrs[k]||5),0));
    send(c, { type: 'xpGain', slotIndex: c.slotIndex, rewardId: newId('xp'), amount: Math.round(amount * 10) / 10, petBonus: bonus, level: char.level, xp: Math.round(char.xp * 10) / 10, xpNext: char.level >= MAX_LEVEL ? 0 : xpForLevel(char.level), levelsGained, source: source?.netId || null });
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
  function clearPendingCombat(c) {
    if (c.pendingBasic) { clearTimeout(c.pendingBasic.timer); c.pendingBasic = null; }
    if (c.pendingSkills) for (const t of c.pendingSkills) if (t) clearTimeout(t);
    c.pendingSkills = [null, null, null];
    if (c.pendingSkillPoints) for (const t of c.pendingSkillPoints) clearTimeout(t);
    c.pendingSkillPoints = new Set();
  }
  const clearPendingBasic = clearPendingCombat;
  // Morte normal com permadeath DESATIVADO: volta para a Cidade Central com
  // HP/mana cheios. Personagem (slot normal ou extra de revive), itens, XP,
  // kills, guild, party e ranking ficam intactos; memorial/tombstone nao
  // registram e o contador de mortes da conta nao sobe. Sai do domo do Boss
  // (heat +12 igual a morte antiga) e encerra duelo em andamento, se houver.
  function respawnInCity(c, cause) {
    const account = store.accounts[c.accountKey];
    const char = storedChar(c);
    if (!account || !char || !c.player) return false;
    const now = Date.now();
    const d = derived(char, store.world?.unlockedMap || 1);
    const boss = bossMonster;
    if (boss?.participants.has(c.accountKey)) { applyBossHeat(boss, 12); boss.participants.get(c.accountKey).alive = false; }
    bossState.domeEnteredAt.delete(c.accountKey);
    if (c.duelId) { const duel = duels.get(c.duelId); if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'morte'); }
    clearPendingBasic(c);
    c.attackReadyAt = 0; c.skillReadyAt = [0, 0, 0]; c.petReadyAt = 0;
    c.dashReadyAt = 0; c.dashStartAt = 0; c.dashUntil = 0;
    c.lastDx = 0; c.lastDy = 0; c.moveVx = 0; c.moveVy = 0; c.lastMoveAt = now;
    c.buffUntil = 0; c.shieldUntil = 0; c.tankUntil = 0;
    c.dead = false; c.ghostUntil = 0; c.lastCombatAt = 0;
    c.player.x = CITY_RESPAWN.x; c.player.y = CITY_RESPAWN.y;
    c.player.maxHp = d.maxHp; c.player.maxMana = d.maxMana;
    c.player.hp = d.maxHp; c.player.mana = d.maxMana;
    c.player.moving = false; c.player.dashing = false; c.player.attacking = false;
    c.player.petX = CITY_RESPAWN.x; c.player.petY = CITY_RESPAWN.y;
    char.hp = d.maxHp; char.mana = d.maxMana;
    char.x = CITY_RESPAWN.x; char.y = CITY_RESPAWN.y;
    if (c.sessionStartedAt) char.playSeconds = (char.playSeconds || 0) + Math.max(0, Math.round((now - c.sessionStartedAt) / 1000));
    c.sessionStartedAt = now;
    const cleanCause = clean(cause, 80) || 'monstro';
    bumpRevision(c.accountKey, 'respawn');
    saveSoon(true);
    send(c, { type: 'respawn', permadeath: false, permadeathEnabled: false, name: char.name, cause: cleanCause, slotIndex: c.slotIndex, x: CITY_RESPAWN.x, y: CITY_RESPAWN.y, hp: d.maxHp, maxHp: d.maxHp, mana: d.maxMana, maxMana: d.maxMana, level: char.level, xp: Math.round((char.xp || 0) * 10) / 10, teleport: true, revision: account.revision, message: 'Você caiu para ' + cleanCause + ' e voltou para a Cidade Central. Permadeath desativado por enquanto: personagem, itens e XP intactos.' });
    pushChat({ type: 'chat', fromId: c.id, name: 'Sistema', text: char.name + ' caiu para ' + cleanCause + ' e voltou para a Cidade Central (permadeath desativado).', at: now });
    broadcastState(c, true);
    if (c.cleanupDone || c.socket?.destroyed) { // ghost morto por mob: sem isso vira clone imortal online
      leaveParty(c); clients.delete(c.id);
      broadcast({ type: 'playerLeft', id: c.id, reason: 'disconnect', onlineCount: onlineCount() });
    }
    return true;
  }
  function finalizeDeath(c, cause) {
    // Flag desligada: nenhuma morte normal apaga personagem nem entra no
    // memorial, venha ela do dano do mob ou do playerDead legado.
    if (!PERMADEATH_ENABLED) { respawnInCity(c, cause); return; }
    const account = store.accounts[c.accountKey];
    const char = storedChar(c);
    if (!account || !char || !c.player) return;
    const now = Date.now();
    const snapshot = clone(char);
    snapshot.playSeconds = (char.playSeconds || 0) + Math.round((now - (c.sessionStartedAt || now)) / 1000);
    snapshot.hp = Math.max(1, Math.round(c.player.hp || char.hp || 1));
    snapshot.mana = Math.max(0, Math.round(c.player.mana || char.mana || 0));
    snapshot.x = Math.round(c.player.x); snapshot.y = Math.round(c.player.y);
    // Snapshot privado de guild: revive por bug readmite/representa mesmo
    // se a conta saiu/foi expulsa entre a morte e o revive. Nunca vai nas
    // respostas publicas de memorial (campos explicitos la).
    const deathGuild = guildOfAccount(c.accountKey);
    const guildSnapshot = deathGuild ? { id: deathGuild.id, name: deathGuild.name, role: deathGuild.members[c.accountKey]?.role || 'member', leader: deathGuild.leaderAccountKey === c.accountKey } : null;
    const entry = { id: newId('memorial'), accountKey: c.accountKey, accountId: account.id, name: char.name, classId: char.classId, level: char.level, cause: clean(cause, 80) || 'monstro', seconds: snapshot.playSeconds, at: new Date(now).toISOString(), reservedUntil: now + 2 * 60 * 60 * 1000, createdAt: char.createdAt, slotIndex: c.slotIndex, snapshot, guildSnapshot };
    store.memorial.push(entry);
    if (store.memorial.length > 1000) store.memorial = store.memorial.slice(-1000);
    const { snapshot: _privateSnapshot, guildSnapshot: _privateGuild, ...tombstone } = entry;
    store.tombstones.push({ ...tombstone, reason: 'death' });
    if (store.tombstones.length > 1000) store.tombstones = store.tombstones.slice(-1000);
    account.server.deaths = (account.server.deaths || 0) + 1;
    account.profile.characters[c.slotIndex] = null; // permadeath: so o personagem apaga
    const boss = bossMonster;
    if (boss?.participants.has(c.accountKey)) { applyBossHeat(boss, 12); boss.participants.get(c.accountKey).alive = false; }
    const deadName = char.name, deadId = c.id;
    leaveParty(c);
    if (c.duelId) { const duel = duels.get(c.duelId); if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'morte'); }
    clearPendingBasic(c);
    c.attackReadyAt = 0; c.skillReadyAt = [0, 0, 0]; c.petReadyAt = 0;
    c.dashReadyAt = 0; c.dashStartAt = 0; c.dashUntil = 0;
    c.lastDx = 0; c.lastDy = 0; c.moveVx = 0; c.moveVy = 0; c.lastMoveAt = now;
    c.buffUntil = 0; c.shieldUntil = 0; c.tankUntil = 0;
    c.player = null; c.dead = true; c.ghostUntil = 0;
    bossState.domeEnteredAt.delete(c.accountKey);
    bumpRevision(c.accountKey, 'death');
    recomputeLedger();
    saveSoon(true);
    send(c, { type: 'death', name: deadName, cause: entry.cause, memorial: { name: entry.name, classId: entry.classId, level: entry.level, cause: entry.cause, seconds: entry.seconds, at: entry.at, reservedUntil: entry.reservedUntil }, revision: account.revision });
    pushChat({ type: 'chat', fromId: deadId, name: 'Sistema', text: deadName + ' morreu para ' + entry.cause + '. Personagem apagado; baú, anúncios, guild e pets permanecem.', at: now });
    broadcast({ type: 'playerLeft', id: deadId, reason: 'death', onlineCount: onlineCount() });
    if (c.cleanupDone || c.socket?.destroyed) clients.delete(c.id); // ghost morto nao vaza em clients
  }
  function damagePlayer(c, rawAmount, source, sourceLevel = null, opts = {}) {
    if (!c.player || c.dead) return false;
    if (inCity(c.player) && !opts.duel) return false;
    const char = storedChar(c); if (!char) return false;
    const d = derived(char, store.world?.unlockedMap || 1);
    let amount = rawAmount;
    if (sourceLevel !== null) amount *= monsterCombatModifiers(opts.category, sourceLevel, char.level).damageTaken;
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
      broadcastState(c, true);
      if (c.player.hp <= 1) {
        const duel = duels.get(c.duelId);
        if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'derrota sem permadeath');
      }
      return false;
    }
    c.player.hp -= amount;
    send(c, { type: 'vitals', hp: Math.max(0, Math.round(c.player.hp)), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, damage: Math.round(amount), source, permadeathEnabled: PERMADEATH_ENABLED });
    if (c.player.hp <= 0) { finalizeDeath(c, source); return true; }
    broadcastState(c, true);
    return false;
  }
  function spawnDrop({ type, item = null, label, x, y, ownerAccountKey, reservedFor = null, bossChest = false, ttlMs = 120000 }) {
    const drop = { id: newId('drop'), type, item, label, x, y, ownerAccountKey, reservedFor, reservedUntil: Date.now() + (bossChest ? ttlMs : 5000), expiresAt: Date.now() + ttlMs, bossChest };
    if (item) registerItem(ownerAccountKey, item, bossChest ? 'boss-chest' : 'drop');
    store.pendingDrops[drop.id] = drop;
    sendNearby(drop.x, drop.y, { type: 'dropSpawned', drop: dropPublic(drop) }, 2600);
    return drop;
  }
  function killMonster(m, killer) {
    const now = Date.now();
    m.hp = 0;
    m.deathX = m.x; m.deathY = m.y; m.respawnRetries = 0;
    m.pendingSpawn = m.boss ? null : rollRespawnIdentity(BIOMES.find(b => b.id === m.biome) || BOSS_BIOME, monstersByBiome[m.biome] || [], rng, m);
    m.deadUntil = now + respawnDelayMs(m.boss ? 'mapBoss' : m.pendingSpawn.category, rng, { ...options, bossRespawnMs });
    m.killerId = killer.id;
    m.targetId = null; m.pendingAttack = null;
    const party = partyOf(killer);
    const mod = levelDiffModifiers(m.level - killer.player.level);
    const baseXp = Math.max(1, Math.round(m.xp * mod.xp));
    // XP: solo 100%; party ativa perto ganha +10% (inclusive quem matou)
    const activeMembers = party ? [...party.members].map(id => clients.get(id)).filter(o => o?.player && !o.dead && !o.ghostUntil && Math.hypot(o.player.x - m.x, o.player.y - m.y) <= 1500 && (o.id === killer.id || m.contribAccount.has(o.accountKey) || now - (o.lastSupportAt || 0) < 15000)) : [killer]; // sem leech: bater no ar nao conta, ghost nao ganha, healer conta pelo suporte
    const partyXpIds = party ? activeMembers.map(o => o.id) : [];
    const xpById = {};
    for (const member of activeMembers) {
      // Parede de nivel e por membro: XP de party nao usa a diferenca do
      // matador para todo mundo (low level nao farma mob alto sem penalidade,
      // high level nao recebe como se fosse do nivel do matador).
      const memberBaseXp = Math.max(1, Math.round(m.xp * levelDiffModifiers(m.level - member.player.level).xp));
      const amount = (party && activeMembers.length >= 2) ? memberBaseXp * 1.1 : memberBaseXp; // bonus so com 2+ ativos, party fantasma nao rende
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
            if (member?.player && !member.dead && !member.ghostUntil && inDome(member.player)) { // presenca: alt na cidade nao recebe bau
              eligibleAccounts.set(member.accountKey, Math.max(eligibleAccounts.get(member.accountKey) || 0, pct));
              if (!m.participants.has(member.accountKey)) {
                const mc = storedChar(member);
                if (mc) m.participants.set(member.accountKey, { name: mc.name, classId: mc.classId, level: mc.level, alive: true });
              }
            }
          }
        } else for (const accountKey of contrib.accounts) { const solo = [...clients.values()].find(o => o.accountKey === accountKey && o.player && !o.dead && !o.ghostUntil && inDome(o.player)); if (solo) eligibleAccounts.set(accountKey, Math.max(eligibleAccounts.get(accountKey) || 0, pct)); }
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
        store.boss.tribute = [...m.participants.entries()].filter(([accountKey]) => eligibleAccounts.has(accountKey)).map(( // tributo/visual so quem estava no domo na morte
          [accountKey, p]) => ({ accountKey, name: p.name, classId: p.classId, level: p.level, alive: !!p.alive, at: new Date(now).toISOString() }));
        for (const [accountKey, p] of m.participants.entries()) {
          if (!eligibleAccounts.has(accountKey)) continue;
          const present = [...clients.values()].find(o => o.accountKey === accountKey && o.player && !o.dead && inDome(o.player));
          if (!present) continue; // vivo e no domo agora, nao alive gravado
          const visual = makeSpecialItem('visual_guardian', 50, rng);
          registerItem(accountKey, visual, 'boss-first-kill');
          deliverOrOverflow(accountKey, visual, 1);
          store.accounts[accountKey].server.bossVisualGranted = true;
          bumpRevision(accountKey, 'boss-first-kill');
          notifyAccount(accountKey, { type: 'reward', reward: { rewardId: 'boss-visual:' + store.accounts[accountKey].id + ':' + now, visualItem: clone(visual) } });
        }
        const unlockedMap = unlockNextMap(); // abre o proximo mapa p/ o servidor inteiro
        broadcast({ type: 'bossFirstKill', tribute: store.boss.tribute.map(({ accountKey, ...rest }) => rest), at: now, unlockedMap, attackSpeedCap: attackSpeedCapForMap(unlockedMap) });
      }
    }
    const contributionTotal = [...m.contribAccount.values()].reduce((s, x) => s + x, 0) || 1;
    const contribution = [...m.contribParty.entries()].map(([key, v]) => ({ partyId: key.startsWith('party') ? key : null, damage: Math.round(v.damage), percent: Math.round(v.damage / contributionTotal * 1000) / 10, eligible: v.damage / contributionTotal >= 0.05 }));
    for (const p of parties.values()) if (p.target?.netId === m.netId) { p.target = null; sendParty(p); }
    broadcast({ type: 'monsterDead', netId: m.netId, killerId: killer.id, xp: baseXp, xpById, x: Math.round(m.x), y: Math.round(m.y), partyXpIds, boss: m.boss, elite: m.elite, category: m.category, stars: m.stars, drops, bossChestFor, contribution, deadUntil: m.deadUntil, respawnAt: m.deadUntil, respawnSeconds: Math.max(0, (m.deadUntil - now) / 1000) });
    m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear();
    recomputeLedger();
    saveSoon();
  }
  function threatMultiplier(char) {
    if (char.classId !== 'warrior') return 1;
    const tankAttrs = (char.attrs?.defesa || 5) + (char.attrs?.vitalidade || 5);
    return Math.min(5, 1 + Math.max(0, tankAttrs - 10) / 12.5);
  }
  function applyMonsterDamage(c, m, { mult = 1, pet = false } = {}) {
    const now = Date.now();
    if (Date.now() < m.deadUntil) { send(c, { type: 'monsterDead', netId: m.netId, killerId: m.killerId, alreadyDead: true, xp: m.xp, x: Math.round(m.x), y: Math.round(m.y) }); return; }
    const char = storedChar(c); if (!char) return;
    const d = derived(char, store.world?.unlockedMap || 1);
    const mod = monsterCombatModifiers(m, m.level, char.level);
    c.lastCombatAt = now; c.lastAttackAt = now;
    m.lastDamageAt = now;
    if (!m.targetId) m.targetId = c.id;
    if (rng() > mod.hitChance) {
      sendNearby(m.x, m.y, { type: 'monsterHp', netId: m.netId, hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: 0, miss: true }, 2600);
      return;
    }
    const crit = !pet && rng() * 100 < d.crit;
    let amount = d.damage * mult * (0.9 + rng() * 0.22) * (crit ? 1.75 : 1);
    if (pet) amount = d.damage * (m.boss ? 0.05 : 0.07) * (0.9 + rng() * 0.22);
    if (!pet && now < (c.buffUntil || 0)) amount *= (c.buffMult || 1.35);
    amount *= mod.damageDealt * (100 / (100 + m.defense));
    amount = pet ? amount : Math.max(1, amount);
    m.hp -= amount;
    if (m.category === 'boss' || m.boss) m.threat.set(c.id, (m.threat.get(c.id) || 0) + amount * (pet ? 0.2 : threatMultiplier(char)));
    const contribAmount = Math.min(amount, Math.max(0, m.hp + amount)); // overkill nao infla contribuicao alem do HP que restava
    m.contribAccount.set(c.accountKey, (m.contribAccount.get(c.accountKey) || 0) + contribAmount);
    const partyKey = c.partyId || ('solo:' + c.accountKey);
    const contrib = m.contribParty.get(partyKey) || { damage: 0, accounts: new Set() };
    contrib.damage += contribAmount; contrib.accounts.add(c.accountKey);
    m.contribParty.set(partyKey, contrib);
    if (m.boss) m.participants.set(c.accountKey, { name: char.name, classId: char.classId, level: char.level, alive: true });
    if (m.hp > 0) {
      sendNearby(m.x, m.y, { type: 'monsterHp', netId: m.netId, hp: Math.round(m.hp), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: Math.round(amount), crit, pet }, 2600);
      if (m.boss) {
        const total = [...m.contribAccount.values()].reduce((s, v) => s + v, 0) || 1;
        send(c, { type: 'monsterHp', netId: m.netId, hp: Math.round(m.hp), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: 0, contributionOnly: true, contribution: { minePct: Math.round((m.contribAccount.get(c.accountKey) || 0) / total * 1000) / 10, partyPct: Math.round(contrib.damage / total * 1000) / 10, damage: Math.round(contrib.damage), eligible: contrib.damage / total >= 0.05 } });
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
  // Origem compensada por lag: avanca ate 460px rumo a posicao prevista do
  // cliente, parando no ponto caminhavel mais longe do caminho (previsto em
  // agua/arvore nao zera mais a compensacao inteira e o hit melee).
  function predictedOrigin(c, msg) {
    const origin = { x: c.player.x, y: c.player.y };
    if (!Number.isFinite(+msg.predicted?.x) || !Number.isFinite(+msg.predicted?.y)) return origin;
    const px = +msg.predicted.x, py = +msg.predicted.y, pd = Math.hypot(px - origin.x, py - origin.y);
    if (pd <= 1) return origin;
    const maxStep = Math.min(pd, 170), ux = // teto anti-forja 170: 460 era alcance gratis
       (px - origin.x) / pd, uy = (py - origin.y) / pd;
    for (let step = maxStep; step > 0; step -= 20) {
      const x = origin.x + ux * step, y = origin.y + uy * step;
      if (isWalkable(x, y, 8)) return { x, y };
    }
    return origin;
  }
  function handleAttack(c, msg) {
    const now = Date.now();
    const char = storedChar(c); if (!char) return;
    const pet = !!msg.pet || msg.kind === 'pet';
    const skillIndex = pet ? -1 : (Number.isInteger(msg.skillIndex) ? msg.skillIndex : Number.isInteger(msg.index) ? msg.index : msg.kind === 'skill' ? 0 : -1); // pet nunca dispara skill gratis
    // cliente novo manda targetId === netId para monstro; jogador so com
    // targetType 'player' ou targetId de cliente online diferente do netId
    const netId = clean(msg.netId || (monsters.has(clean(msg.targetId, 32)) ? msg.targetId : ''), 32);
    const playerTargetId = pet ? null : msg.targetType === 'player' ? String(msg.targetId || '') // pet nunca mira jogador (duelo era dano cheio gratis)
      : (msg.targetId && String(msg.targetId) !== netId && clients.has(String(msg.targetId)) ? String(msg.targetId) : null);
    // Alvo marcado ja morto (party matou no voo do intent): avisa sem
    // duplicar drop/XP, mas o golpe/tiro de mira manual NAO some: projétil
    // e arco seguem e podem acertar outro mob, igual ao solo. Pet e a
    // excecao: ataque marcado em morto nao gasta o cooldown do pet.
    if (!playerTargetId && netId) {
      const deadCheck = monsters.get(netId);
      if (deadCheck && Date.now() < deadCheck.deadUntil) {
        send(c, { type: 'monsterDead', netId: deadCheck.netId, killerId: deadCheck.killerId, alreadyDead: true, xp: deadCheck.xp, x: Math.round(deadCheck.x), y: Math.round(deadCheck.y) });
        if (pet) return;
      }
    }
    if (pet) {
      if (!store.accounts[c.accountKey].server.pets.active) return send(c, { type: 'error', message: 'Sem pet ativo desbloqueado.' });
      if (now < (c.petReadyAt || 0)) return;
      c.petReadyAt = now + 1250;
    } else if (skillIndex >= 0) {
      if (!useSkillGate(c, skillIndex)) return;
    } else {
      const d = derived(char, store.world?.unlockedMap || 1);
      if (now < (c.attackReadyAt || 0)) {
        // Chegou cedo (jitter/frame/lockout de skill de 180ms, ou rajada de
        // substeps em PC fraco com o clique segurado): enfileira para o
        // instante exato da cadência em vez de aceitar mais rápido ou
        // perder o golpe que o cliente ja consumiu. Teto de 2 extras.
        if ((c.attackReadyAt - now) <= Math.max(200, d.rate * 2000)) {
          if (!c.pendingBasic) {
            const fire = () => {
              const pend = c.pendingBasic; c.pendingBasic = null;
              if (!pend || !c.player) return;
              handleAttack(c, pend.msg);
              if (c.pendingBasic) { c.pendingBasic.count += pend.count; return; } // timer adiantou 1ms e re-enfileirou
              if (pend.count > 0 && c.player) {
                c.pendingBasic = { msg: pend.msg, count: pend.count - 1, timer: null };
                c.pendingBasic.timer = setTimeout(fire, Math.max(0, (c.attackReadyAt || 0) - Date.now()));
                if (c.pendingBasic.timer.unref) c.pendingBasic.timer.unref();
              }
            };
            c.pendingBasic = { msg, count: 0, timer: setTimeout(fire, c.attackReadyAt - now) };
            if (c.pendingBasic.timer.unref) c.pendingBasic.timer.unref();
          } else if (c.pendingBasic.count < 2) {
            c.pendingBasic.count++; c.pendingBasic.msg = msg; // mira mais fresca
          }
        }
        return;
      }
      // Ancora no ready anterior quando o golpe enfileirado sai com atraso
      // pequeno: a cadencia media e a nominal, sem deriva por jitter.
      const prevReady = c.attackReadyAt || 0;
      c.attackReadyAt = (prevReady > now - 100 ? Math.max(now, prevReady) : now) + d.rate * 1000;
      c.attackAnimUntil = now + 340;
      send(c, { type: 'attackAck', seq: msg.seq ?? null, accepted: true, attackReadyAt: c.attackReadyAt });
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
      const d = derived(char, store.world?.unlockedMap || 1);
      const crit = rng() * 100 < d.crit;
      const amount = d.damage * mult * (0.9 + rng() * 0.22) * (crit ? 1.75 : 1) * (now < (c.buffUntil || 0) ? (c.buffMult || 1.35) : 1);
      c.lastCombatAt = now; c.lastAttackAt = now;
      damagePlayer(target, amount, 'duelo com ' + char.name, null, { duel: true });
      return;
    }
    // Compensacao limitada de latencia (predictedOrigin): nao e teleporte,
    // posicao autoritativa continua sendo a base e o teto e 460px.
    const origin = pet ? { x: c.player.petX ?? c.player.x, y: c.player.petY ?? c.player.y } : predictedOrigin(c, msg); // pet bate da posicao dele, nao da prevista forjavel
    if (pet && inCity(c.player)) return send(c, { type: 'error', message: 'Cidade segura.' });
    if (!pet && skillIndex < 0 && char.classId !== 'warrior' && char.classId !== 'priest' && !playerTargetId) {
      // Mira manual de verdade: o servidor simula o mesmo projétil do solo
      // (velocidade, raio, alcance range+140, nasce 24px à frente). Pode
      // errar alvo andando, acertar outro mob no caminho e não é hitscan.
      if (inCity(c.player)) return send(c, { type: 'error', message: 'Cidade segura.' });
      const cls = CLASSES[char.classId];
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : (c.player.aimAngle || 0);
      c.player.aimAngle = aim; c.player.facing = aim;
      spawnServerProjectile({
        kind: 'player', owner: c, r: cls.projectileR,
        x: origin.x + Math.cos(aim) * PROJECTILE_SPAWN_OFFSET,
        y: origin.y + Math.sin(aim) * PROJECTILE_SPAWN_OFFSET,
        vx: Math.cos(aim) * cls.projectile, vy: Math.sin(aim) * cls.projectile,
        life: (cls.range + PROJECTILE_RANGE_BONUS) / cls.projectile,
      });
      return;
    }
    let m = netId ? monsters.get(netId) : null;
    if (!m && !netId && !pet) {
      // ataque basico sem alvo marcado: servidor escolhe o monstro vivo mais
      // perto dentro do alcance e do cone de mira (mira manual pode errar)
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
      const maxRange = (skillIndex >= 0 ? SKILLS[char.classId][skillIndex].range : CLASSES[char.classId].range) + ((char.classId === 'warrior' || char.classId === 'priest') && skillIndex < 0 ? 25 : 190);
      const cone = skillIndex >= 0 ? (SKILLS[char.classId][skillIndex].cone || 0.8) : ((char.classId === 'warrior' || char.classId === 'priest') ? MELEE_CONE : 0.65);
      let bestDist = Infinity;
      for (const o of monsters.values()) {
        if (now < o.deadUntil) continue;
        const dx = o.x - origin.x, dy = o.y - origin.y, lim = maxRange + o.radius;
        if (dx > lim || dx < -lim || dy > lim || dy < -lim) continue;
        const d = Math.hypot(dx, dy);
        if (d > lim || d >= bestDist) continue;
        if (d > 50 && angleDiff(aim, Math.atan2(dy, dx)) > cone) continue;
        m = o; bestDist = d;
      }
      if (!m) return; // golpe no ar: sem erro, sem dano
    }
    if (!m) return send(c, { type: 'error', message: 'Monstro não encontrado.' });
    const warriorBasic = !pet && skillIndex < 0 && (char.classId === 'warrior' || char.classId === 'priest'); // basico melee: Guerreiro e Sacerdote
    if (Date.now() < m.deadUntil && !warriorBasic) { send(c, { type: 'monsterDead', netId: m.netId, killerId: m.killerId, alreadyDead: true, xp: m.xp, x: Math.round(m.x), y: Math.round(m.y) }); return; }
    if (Date.now() >= m.deadUntil) {
      const gate = domeGate(c, m);
      if (gate) return send(c, { type: 'error', message: gate });
      if (inDome(c.player) && !m.boss) return send(c, { type: 'error', message: 'Dentro do domo, lute com o chefe do mapa.' });
      const dist = Math.hypot(m.x - origin.x, m.y - origin.y);
      const range = pet ? 460 : (skillIndex >= 0 ? SKILLS[char.classId][skillIndex].range : CLASSES[char.classId].range) + m.radius + ((char.classId === 'warrior' || char.classId === 'priest') && skillIndex < 0 ? 25 : 140);
      if (!pet && Number.isFinite(+msg.aimAngle) && dist > 50) {
        const cone = skillIndex >= 0 ? (SKILLS[char.classId][skillIndex].cone || 0.8) : ((char.classId === 'warrior' || char.classId === 'priest') ? MELEE_CONE : 0.65);
        if (angleDiff(+msg.aimAngle, Math.atan2(m.y - origin.y, m.x - origin.x)) > cone && !warriorBasic) return send(c, { type: 'error', message: 'Mira fora do alvo: ataque pode errar.' });
      }
      if (dist > range && !warriorBasic) return send(c, { type: 'error', message: 'Monstro fora de alcance.' });
      if (skillIndex >= 0) applySkillEffects(c, skillIndex);
    }
    if (!pet && skillIndex < 0 && char.classId === 'warrior') {
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
      const clientTarget = (Number.isFinite(+msg.target?.x) && Number.isFinite(+msg.target?.y)) ? { x: +msg.target.x, y: +msg.target.y } : null;
      const playerInDome = inDome(c.player);
      const arcTargets = [];
      for (const o of monsters.values()) {
        if (now < o.deadUntil) continue;
        const dx = o.x - origin.x, dy = o.y - origin.y;
        if (dx > 600 || dx < -600 || dy > 600 || dy < -600) continue; // arco 273 + excecao do alvo mirado
        if (domeGate(c, o) || (playerInDome && !o.boss)) continue;
        const d = Math.hypot(dx, dy);
        if ((d <= CLASSES[char.classId].range + o.radius + 25 && (d <= 50 || angleDiff(aim, Math.atan2(dy, dx)) <= MELEE_CONE))
          // Alvo mirado no cliente dentro do arco previsto, com divergencia
          // de sincronizacao limitada: nao zera hit melee por lag de sync.
          || (o.netId === netId && clientTarget && Math.hypot(clientTarget.x - origin.x, clientTarget.y - origin.y) <= CLASSES[char.classId].range + o.radius + 40 && Math.hypot(o.x - clientTarget.x, o.y - clientTarget.y) <= 170 && (Math.hypot(clientTarget.x - origin.x, clientTarget.y - origin.y) <= 50 || angleDiff(aim, Math.atan2(clientTarget.y - origin.y, clientTarget.x - origin.x)) <= MELEE_CONE)))
          arcTargets.push(o);
      }
      if (!arcTargets.length) return send(c, { type: 'error', message: 'Monstro fora de alcance.' });
      for (const target of arcTargets) applyMonsterDamage(c, target, { mult, pet });
      return;
    }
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
    c.lastCombatAt = now;
    c.skillReadyAt[skillIndex] = now + skill.cd * 1000;
    c.attackReadyAt = Math.max(c.attackReadyAt || 0, now + 180); // lockout do basico apos skill, igual ao cliente
    c.attackAnimUntil = now + 420;
    send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana });
    return true;
  }
  function applySkillEffects(c, skillIndex) {
    const char = storedChar(c), skill = SKILLS[char.classId][skillIndex], now = Date.now();
    if (skill.tank) {
      c.tankUntil = now + 4500;
      for (const m of monsters.values()) {
        if (Date.now() < m.deadUntil || Math.hypot(m.x - c.player.x, m.y - c.player.y) > 340) continue;
        m.targetId = c.id; m.tauntTargetId = c.id; m.tauntUntil = now + 6000;
        if (m.category === 'boss' || m.boss) m.threat.set(c.id, (m.threat.get(c.id) || 0) + 250 + (char.attrs?.defesa || 5) * 8);
      }
    }
    c.lastSupportAt = now; // suporte conta p/ XP de party (healer nao bate no mob)
    if (skill.buff) { c.buffUntil = now + 8000; c.buffMult = derived(char, store.world?.unlockedMap || 1).buffMult; }
    if (skill.heal) {
      const targets = partyOf(c) ? [...partyOf(c).members].map(id => clients.get(id)).filter(o => o?.player && Math.hypot(o.player.x - c.player.x, o.player.y - c.player.y) <= 300) : [c];
      if (!targets.includes(c)) targets.push(c);
      for (const t of targets) {
        const healed = Math.min(t.player.maxHp - t.player.hp, t.player.maxHp * derived(char, store.world?.unlockedMap || 1).healPct);
        t.player.hp += healed;
        for (const m of monsters.values())
          if ((m.category === 'boss' || m.boss) && Date.now() >= m.deadUntil && Math.hypot(m.x - c.player.x, m.y - c.player.y) <= 700)
            m.threat.set(c.id, (m.threat.get(c.id) || 0) + healed * 0.22);
        send(t, { type: 'vitals', hp: Math.round(t.player.hp), maxHp: t.player.maxHp, mana: Math.round(t.player.mana), maxMana: t.player.maxMana, healed: true });
        broadcastState(t, true);
      }
      c.shieldUntil = now + 4200;
    }
  }
  function handleSkill(c, msg) {
    const char = storedChar(c); if (!char || !c.player) return;
    const skillIndex = int(msg.skillIndex ?? msg.index, 0, 2, -1);
    if (skillIndex < 0) return;
    const skill = SKILLS[char.classId][skillIndex];
    // Cidade segura igual ao basico: skill de dano nao sai nem gasta
    // mana/cd. Cura e bencao do Sacerdote funcionam (sem dano em mob).
    const citySafe = inCity(c.player);
    if (citySafe && !skill.heal && !skill.buff) return send(c, { type: 'error', message: 'Cidade segura.' });
    // Apertada ate 250ms antes do cd acabar (cliente libera no relogio
    // dele, servidor comecou o cd no recebimento): entra na fila e sai no
    // instante exato, igual ao basico. Antes era descartada em silencio e
    // o cliente ja tinha gasto mana/cd na previsao.
    const readyAt = c.skillReadyAt?.[skillIndex] || 0, nowQueue = Date.now();
    if (nowQueue < readyAt && readyAt - nowQueue <= 250) {
      c.pendingSkills = c.pendingSkills || [null, null, null];
      if (!c.pendingSkills[skillIndex]) {
        c.pendingSkills[skillIndex] = setTimeout(() => {
          c.pendingSkills[skillIndex] = null;
          if (c.player && clients.get(c.id) === c) handleSkill(c, msg);
        }, readyAt - nowQueue);
        if (c.pendingSkills[skillIndex].unref) c.pendingSkills[skillIndex].unref();
      }
      return;
    }
    if (!useSkillGate(c, skillIndex)) return;
    const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
    const origin = predictedOrigin(c, msg);
    c.player.aimAngle = aim; c.player.facing = aim;
    // Investida em 10 passos de 23px: passo unico pulava agua/casa/decor.
    if (skill.charge) { for (let step = 0; step < 10; step++) { tryMoveEntity(c.player, Math.cos(aim) * 23, Math.sin(aim) * 23); collideAllSolids(c); } }
    applySkillEffects(c, skillIndex);
    // Skill ranged = projetil simulado igual ao solo (leque, perfurante,
    // gelo com slow, bola de fogo que explode no impacto). Mira manual
    // erra, acerta outro mob no caminho e respeita o tempo de voo.
    if (skill.projectile) {
      const pr = skill.projectile;
      const angles = skill.fan
        ? Array.from({ length: skill.fan }, (_, k) => aim + (k - (skill.fan - 1) / 2) * 0.16)
        : [aim];
      for (const a of angles) {
        spawnServerProjectile({
          kind: 'player', owner: c, r: pr.r, mult: skill.mult,
          pierce: !!pr.pierce, explode: skill.explode || 0, slow: skill.slow || 0,
          hitNetIds: pr.pierce ? new Set() : null,
          x: origin.x + Math.cos(a) * PROJECTILE_SPAWN_OFFSET,
          y: origin.y + Math.sin(a) * PROJECTILE_SPAWN_OFFSET,
          vx: Math.cos(a) * pr.speed, vy: Math.sin(a) * pr.speed,
          life: pr.life,
        });
      }
      broadcastState(c, true);
      return;
    }
    const marked = msg.netId || msg.targetId ? monsters.get(msg.netId || msg.targetId) : null;
    const fallbackX = marked && Date.now() >= marked.deadUntil ? marked.x : origin.x + Math.cos(aim) * 300;
    const fallbackY = marked && Date.now() >= marked.deadUntil ? marked.y : origin.y + Math.sin(aim) * 300;
    let pointX = clamp(num(msg.x, fallbackX), 30, WORLD.w - 30);
    let pointY = clamp(num(msg.y, fallbackY), 30, WORLD.h - 30);
    const pointDist = Math.hypot(pointX - origin.x, pointY - origin.y), pointMax = skill.range + 160;
    if (pointDist > pointMax) { pointX = origin.x + (pointX - origin.x) / pointDist * pointMax; pointY = origin.y + (pointY - origin.y) / pointDist * pointMax; }
    const applyTargets = () => {
      if (!c.player || clients.get(c.id) !== c) return;
      // Varredura unica com caixa envolvente: sem array de 781 nem hypot
      // repetido por monstro a cada skill. Mesmos criterios de alvo.
      const nowSkill = Date.now();
      const reach = Math.max(skill.range + 160, (skill.radius || 0) + 80, (skill.explode || 0) + 80);
      const targets = [];
      for (const m of monsters.values()) {
        if (nowSkill < m.deadUntil) continue;
        const dx = m.x - origin.x, dy = m.y - origin.y;
        if (dx > reach || dx < -reach || dy > reach || dy < -reach) continue;
        const dist = Math.hypot(dx, dy);
        if (skill.radius) { if (dist <= skill.radius + (skill.radiusExact ? 0 : m.radius)) targets.push(m); }
        else if (skill.explode) { if (Math.hypot(m.x - pointX, m.y - pointY) <= skill.explode + m.radius && dist <= skill.range + 160) targets.push(m); }
        else if (skill.chain) { if (dist <= skill.range) targets.push(m); }
        else if (dist <= skill.range + m.radius && (dist <= 50 || angleDiff(aim, Math.atan2(dy, dx)) <= (skill.cone || 0.8))) targets.push(m);
      }
      if (skill.chain) targets.sort((a, b) => Math.hypot(a.x - c.player.x, a.y - c.player.y) - Math.hypot(b.x - c.player.x, b.y - c.player.y)).splice(skill.chain);
      let hit = 0;
      for (const m of targets) {
        if (domeGate(c, m) || (inDome(c.player) && !m.boss)) continue;
        if (citySafe) continue; // cura/bencao na cidade nao machuca mob
        if (skill.slow) m.slowUntil = Math.max(m.slowUntil || 0, Date.now() + skill.slow * 1000);
        applyMonsterDamage(c, m, { mult: skill.mult * (skill.chain ? Math.max(0.5, 1 - hit * 0.11) : 1) });
        hit++;
      }
      if (!hit && !skill.heal && !skill.buff && !skill.tank) send(c, { type: 'error', message: 'Skill não acertou nenhum alvo.' });
      broadcastState(c, true);
    };
    // Luz Sagrada: telegrafo de 450ms igual ao solo (mob sai da area desvia)
    if (skill.delayMs) {
      c.pendingSkillPoints = c.pendingSkillPoints || new Set();
      const timer = setTimeout(() => { c.pendingSkillPoints.delete(timer); applyTargets(); }, skill.delayMs);
      if (timer.unref) timer.unref();
      c.pendingSkillPoints.add(timer);
      broadcastState(c, true);
      return;
    }
    applyTargets();
  }

  // ---------- Join e despacho de mensagens WS ----------
  function handleJoin(c, msg) {
    if (c.player) return; // join repetido no mesmo socket nao reseta nem duplica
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
    if (slot === null || slot < 0 || slot >= MAX_CHARACTER_SLOTS || !account.profile.characters[slot]) {
      const alive = account.profile.characters.map((ch, i) => ch ? { slotIndex: i, name: ch.name, classId: ch.classId, level: ch.level, reviveExtra: i === REVIVE_EXTRA_SLOT } : null).filter(Boolean);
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
      if (other !== c && other.accountKey === accountKey && other.player) {
        if (other.ghostUntil && other.slotIndex !== slot) continue; // ghost de outro slot continua vulneravel: trocar de personagem nao e fuga
        persistLiveChar(other);
        if (other.slotIndex === slot) inherited = { x: other.player.x, y: other.player.y, hp: other.player.hp, mana: other.player.mana, lastCombatAt: other.lastCombatAt || 0, partyId: other.partyId,
          attackReadyAt: other.attackReadyAt || 0, skillReadyAt: other.skillReadyAt ? [...other.skillReadyAt] : [0, 0, 0],
          dashReadyAt: other.dashReadyAt || 0, dashStartAt: other.dashStartAt || 0, dashUntil: other.dashUntil || 0, dashAngle: other.dashAngle || 0,
          petReadyAt: other.petReadyAt || 0, buffUntil: other.buffUntil || 0, shieldUntil: other.shieldUntil || 0, tankUntil: other.tankUntil || 0 };
        if (other.duelId) { const duel = duels.get(other.duelId); if (duel) endDuel(duel, duel.a === other.id ? duel.b : duel.a, 'desconectou'); }
        const sameSlotParty = other.slotIndex === slot ? partyOf(other) : null;
        if (sameSlotParty) { // reconectar mantem party e lideranca: transfere a vaga pro id novo
          sameSlotParty.members.delete(other.id); sameSlotParty.members.add(c.id);
          if (sameSlotParty.leaderId === other.id) sameSlotParty.leaderId = c.id;
          c.partyId = sameSlotParty.id; other.partyId = null;
        } else leaveParty(other, false);
        clearPendingBasic(other); // golpe enfileirado do socket velho nao dispara no novo
        if (other.stateFlushTimer) { clearTimeout(other.stateFlushTimer); other.stateFlushTimer = null; }
        clients.delete(other.id);
        send(other, { type: 'sessionReplaced', message: 'Personagem aberto em outra aba ou aparelho.' });
        try { other.socket.end(); } catch { /* ja fechado */ }
        broadcast({ type: 'playerLeft', id: other.id, reason: 'sessionReplaced', onlineCount: onlineCount() });
      }
    }
    const d = derived(char, store.world?.unlockedMap || 1);
    c.accountKey = accountKey;
    c.sessionHash = tokenHash(msg.token);
    c.slotIndex = slot;
    c.dead = false;
    c.ghostUntil = 0;
    c.sessionStartedAt = Date.now();
    c.lastMoveAt = Date.now(); c.lastDx = 0; c.lastDy = 0; c.moveVx = 0; c.moveVy = 0;
    c.lastCombatAt = inherited?.lastCombatAt || 0;
    if (inherited) {
      c.attackReadyAt = inherited.attackReadyAt; c.skillReadyAt = inherited.skillReadyAt;
      c.dashReadyAt = inherited.dashReadyAt; c.dashStartAt = inherited.dashStartAt;
      c.dashUntil = inherited.dashUntil; c.dashAngle = inherited.dashAngle;
      c.petReadyAt = inherited.petReadyAt; c.buffUntil = inherited.buffUntil;
      c.shieldUntil = inherited.shieldUntil; c.tankUntil = inherited.tankUntil;
    }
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
      type: 'welcome', protocol: 2, capabilities: CAPABILITIES, id: c.id, accountId: account.id, unlockedMap: store.world?.unlockedMap || 1, attackSpeedCap: attackSpeedCapForMap(store.world?.unlockedMap || 1), permadeathEnabled: PERMADEATH_ENABLED, xpCurveVersion: XP_CURVE_VERSION,
      player: publicPlayer(c),
      players: [...clients.values()].map(publicPlayer).filter(Boolean),
      monsters: [...monsters.values()].map(monsterWelcomePublic),
      drops: Object.values(store.pendingDrops).filter(d => d.expiresAt > Date.now()).map(dropPublic),
      party: partyPayload(partyOf(c)), guild: guildStateFor(accountKey), duel: null, onlineCount: onlineCount(),
      market: { listings: marketListingsPublic() },
      chat: chatHistory.slice(-CHAT_HISTORY_LIMIT),
      memorial: store.memorial.slice(-50).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, at: m.at })),
      profile: publicProfile(accountKey), revision: account.revision || 0, serverTime: Date.now(),
    });
    broadcast({ type: 'playerJoined', player: publicPlayer(c), onlineCount: onlineCount() }, c.id);
    if (partyOf(c)) sendParty(partyOf(c)); // membros veem o id novo/lider de volta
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
    if (['pickupDrop', 'dropPickup', 'bossChestClaim'].includes(msg.type)) {
      // Coleta nao pode sumir em silencio no rate limit de movimento: ou
      // processa, ou responde recusado e o drop continua no chao.
      if (!rateAllow(c, 'pickup', 120, 1000)) {
        if (msg.requestId) send(c, { type: msg.type === 'bossChestClaim' ? 'error' : 'dropRejected', requestId: msg.requestId, dropId: msg.dropId || msg.chestId || null, message: 'Coleta rápida demais. Tente de novo.' });
        return;
      }
    } else if (!rateAllow(c, 'all', 90, 1000)) return;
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
        if (startDash(c, Number.isFinite(+msg.angle) ? +msg.angle : c.player.aimAngle)) broadcastState(c, true);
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
        const vitalsNow = rejected => ({ type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, potHp: char.potHp || 0, potMp: char.potMp || 0, potionKind: kind, potionRejected: !!rejected });
        if (now < (c.potReadyAt[kind] || 0)) { send(c, vitalsNow(true)); return send(c, { type: 'error', message: 'Poção em cooldown (10s).' }); }
        if ((char[kind] || 0) < 1) { send(c, vitalsNow(true)); return send(c, { type: 'error', message: 'Sem poção.' }); }
        char[kind]--;
        lowerLootGuardsForPotion(accountKey, c.slotIndex, kind, char[kind]);
        c.potReadyAt[kind] = now + 10000;
        if (kind === 'potHp') c.player.hp = Math.min(c.player.maxHp, c.player.hp + c.player.maxHp * 0.32);
        else c.player.mana = Math.min(c.player.maxMana, c.player.mana + c.player.maxMana * 0.4);
        bumpRevisionLight(accountKey, 'potion');
        saveSoon();
        send(c, vitalsNow(false));
        broadcastState(c, true);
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
          if (!deliverToAccount(accountKey, drop.item, drop.item.count || 1, c.slotIndex)) return fail('Mochila e baú cheios.');
          char.stats = char.stats || {};
          if (['rare', 'epic', 'legendary', 'mythic'].includes(drop.item.rarity)) char.stats.rareItems = (char.stats.rareItems || 0) + 1;
          reward = { rewardId: (isChestClaim ? 'boss-chest:' : 'drop:') + drop.id, items: [clone(drop.item)] };
        }
        char.stats = char.stats || {}; char.stats.drops = (char.stats.drops || 0) + 1;
        delete store.pendingDrops[drop.id];
        // Revisao avanca junto com o perfil completo no dropClaimed: cliente
        // aplica o estado autoritativo uma vez, sem duplicar reward nem usar
        // snapshot velho com revisao nova para apagar o loot.
        const account = store.accounts[accountKey];
        account.revision = (account.revision || 0) + 1;
        account.updatedAt = Date.now();
        const guard = recordLootGuard(accountKey, c.slotIndex, drop, char);
        syncSummaries(accountKey);
        recomputeLedger();
        saveSoon();
        const claimed = { requestId: msg.requestId || null, dropId: drop.id, label: drop.label, reward,
          profile: publicProfile(accountKey), revision: account.revision, slotIndex: c.slotIndex,
          potHp: char.potHp || 0, potMp: char.potMp || 0, lootGuardId: guard?.id || null };
        broadcast({ type: 'dropRemoved', dropId: drop.id, pickerId: c.id });
        send(c, { type: 'dropPicked', dropId: drop.id, label: drop.label });
        if (isChestClaim) send(c, { type: 'bossChestClaimed', chestId: drop.id, ...claimed });
        else send(c, { type: 'dropClaimed', ...claimed });
        notifyProfile(accountKey, 'drop', c);
        return;
      }
      case 'chat': {
        if (!rateAllow(c, 'chat', 5, 10000)) return send(c, { type: 'error', message: 'Chat muito rápido. Espere um pouco.' });
        const text = clean(msg.text, 160); if (!text) return;
        pushChat({ type: 'chat', fromId: c.id, name: c.player.name, text, at: Date.now() });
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
        broadcastState(c, true);
        broadcastState(from, true);
        return;
      }
      case 'partyLeave': {
        leaveParty(c); send(c, { type: 'party', party: null });
        broadcastState(c, true);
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
        // Com permadeath desativado, playerDead de cliente velho nunca apaga
        // nada: HP autoritativo positivo so recebe correcao (e quem caiu de
        // verdade ja voltou para a cidade pelo respawn do servidor).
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
        if ((msg.type === 'tradeRespond' || msg.type === 'marketOfferRespond') && result.accepted && result.awaitingConfirm) {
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


  function applyMonsterSpawn(m, plan, point) {
    const biome = BIOMES.find(b => b.id === m.biome) || BOSS_BIOME;
    const base = MONSTER_TYPES[plan.type];
    const stats = monsterStats(plan.type, plan.level, plan.category);
    m.type = plan.type; m.level = plan.level; m.category = plan.category; m.stars = monsterStars(plan.category);
    m.elite = plan.category !== 'common'; m.boss = false;
    m.baseName = biome.names[plan.type] || base.name;
    m.name = monsterDisplayName(m.baseName, plan.category);
    m.x = point.x; m.y = point.y; m.homeX = point.x; m.homeY = point.y;
    m.hp = stats.hp; m.maxHp = stats.hp; m.damage = stats.damage; m.defense = stats.defense; m.xp = stats.xp;
    m.speed = base.speed * MONSTER_CATEGORIES[plan.category].speed;
    m.range = base.range; m.radius = base.radius * MONSTER_CATEGORIES[plan.category].radius;
    m.attackCd = base.attackCd * (MONSTER_CATEGORIES[plan.category].attackCdMult || 1); m.windup = base.windup; m.ranged = !!base.ranged;
    m.aggro = (base.aggro + plan.level * 1.2) * (MONSTER_CATEGORIES[plan.category].aggroMult || 1);
    m.deadUntil = 0; m.killerId = null; m.targetId = null; m.pendingAttack = null;
    m.pendingSpawn = null; m.deathX = null; m.deathY = null; m.respawnRetries = 0; m.state = 'idle';
    m.syncGen = (m.syncGen || 0) + 1; // identidade nova: proximo sync vai cheio
    m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear(); m.threat = new Map(); m.tauntUntil = 0; m.tauntTargetId = null; m.slowUntil = 0; m.dashHitAt = 0; m.dashHitBy = null;
  }
  // ---------- Tick autoritativo: monstros, regen, expiracoes, fantasma ----------
  // Projéteis autoritativos: mesmo modelo do solo (segmento do passo, raio,
  // vida = alcance/velocidade). Passo curto de 25ms para o acerto não ficar
  // quantizado no tick de monstros de 100ms.
  const serverProjectiles = [];
  let lastProjectileAt = Date.now();
  function spawnServerProjectile(pr) { serverProjectiles.push(pr); }
  function segmentDist(px, py, x1, y1, x2, y2) {
    const vx = x2 - x1, vy = y2 - y1, len2 = vx * vx + vy * vy || 1;
    const t = clamp(((px - x1) * vx + (py - y1) * vy) / len2, 0, 1);
    return Math.hypot(px - (x1 + vx * t), py - (y1 + vy * t));
  }
  function stepServerProjectiles() {
    const now = Date.now();
    const dt = clamp((now - lastProjectileAt) / 1000, 0, 0.05);
    lastProjectileAt = now;
    if (!serverProjectiles.length) return;
    for (const pr of serverProjectiles) {
      const prevX = pr.x, prevY = pr.y;
      pr.x += pr.vx * dt; pr.y += pr.vy * dt; pr.life -= dt;
      if (pr.kind === 'player') {
        // Caixa do passo expandida pelo maior raio: descarta ~todos os 781
        // sem segmentDist/hypot (passo de 25ms anda ~19px).
        const minX = Math.min(prevX, pr.x) - pr.r - 80, maxX = Math.max(prevX, pr.x) + pr.r + 80;
        const minY = Math.min(prevY, pr.y) - pr.r - 80, maxY = Math.max(prevY, pr.y) + pr.r + 80;
        for (const m of monsters.values()) {
          if (now < m.deadUntil || m.x < minX || m.x > maxX || m.y < minY || m.y > maxY) continue;
          if (pr.hitNetIds?.has(m.netId)) continue;
          if (segmentDist(m.x, m.y, prevX, prevY, pr.x, pr.y) < pr.r + m.radius) {
            const c = pr.owner;
            if (pr.explode) {
              // Bola de Fogo: explode no impacto igual ao solo, area
              // explode+raio do mob, domo respeitado alvo a alvo.
              pr.life = 0;
              if (c?.player) {
                for (const x of monsters.values()) {
                  if (now < x.deadUntil) continue;
                  const edx = x.x - pr.x, edy = x.y - pr.y, er = pr.explode + x.radius;
                  if (edx * edx + edy * edy >= er * er) continue;
                  if (domeGate(c, x) || (inDome(c.player) && !x.boss)) continue;
                  if (pr.slow) x.slowUntil = Math.max(x.slowUntil || 0, now + pr.slow * 1000);
                  applyMonsterDamage(c, x, { mult: pr.mult || 1 });
                }
              }
            } else {
              if (pr.hitNetIds) pr.hitNetIds.add(m.netId);
              if (!pr.pierce) pr.life = 0;
              // Domo igual ao solo: sem dano fora da regra, projétil consome.
              if (c?.player && !domeGate(c, m) && !(inDome(c.player) && !m.boss)) {
                if (pr.slow) m.slowUntil = Math.max(m.slowUntil || 0, now + pr.slow * 1000);
                applyMonsterDamage(c, m, { mult: pr.mult || 1 });
              }
            }
            break;
          }
        }
      } else if (pr.kind === 'enemy') {
        for (const c of clients.values()) {
          if (!c.player || c.dead || inCity(c.player)) continue;
          if (segmentDist(c.player.x, c.player.y, prevX, prevY, pr.x, pr.y) < pr.r + 23) {
            pr.life = 0;
            damagePlayer(c, pr.damage, pr.source, pr.sourceLevel, { boss: pr.boss, category: pr.category });
            break;
          }
        }
      }
    }
    for (let i = serverProjectiles.length - 1; i >= 0; i--) {
      const pr = serverProjectiles[i];
      if (pr.life <= 0 || pr.x < 0 || pr.y < 0 || pr.x > WORLD.w || pr.y > WORLD.h) serverProjectiles.splice(i, 1);
    }
  }
  const projectileTimer = setInterval(() => { try { stepServerProjectiles(); } catch (err) { console.error('Erro em projéteis:', err); } }, 25);
  if (projectileTimer.unref) projectileTimer.unref();
  let lastTickAt = Date.now(), tickCount = 0;
  const aggroCount = new Map(); // reusado por tick, sem alloc novo
  function tick() {
    // Cork: monsterSync/telegraph/vitals do mesmo tick saem em menos
    // pacotes TCP por cliente (protocolo e mensagens identicos).
    const corked = [];
    for (const c of clients.values()) { try { c.socket.cork(); corked.push(c.socket); } catch {} }
    try { tickInner(); } finally { for (const sock of corked) { try { sock.uncork(); } catch {} } }
  }
  function tickInner() {
    const now = Date.now();
    const dt = clamp((now - lastTickAt) / 1000, 0, 0.5);
    lastTickAt = now;
    tickCount++;
    if (tickCount % 200 === 0) {
      const onlineNow = onlineCount();
      for (const c of [...clients.values()]) {
        if (c.ghostUntil) continue;
        if (c.socket?.destroyed) { if (c.player) persistLiveChar(c); leaveParty(c); clients.delete(c.id); broadcast({ type: 'playerLeft', id: c.id, reason: 'disconnect', onlineCount: onlineCount() }); continue; }
        if (c.sessionHash && !sessions.has(c.sessionHash)) { send(c, { type: 'authError', message: 'Sessão encerrada. Entre de novo.' }); try { c.socket.destroy(); } catch {} continue; } // logout/revogacao derruba o clone
        if (!c.player && now - (c.joinedAt || now) > 15000) { try { c.socket.destroy(); } catch {} continue; }
        if (now - (c.lastSeenAt || now) > 70000) { try { c.socket.destroy(); } catch {} continue; }
        try { c.socket.write(encodeControl(9)); } catch {}
        if (c.player) send(c, { type: 'onlineCount', onlineCount: onlineNow });
      }
    }
    const players = [];
    // Caixa envolvente dos jogadores: monstro idle fora dela+2000 nao tem
    // ninguem perto, sem varrer todos os jogadores p/ cada um dos 781.
    let pMinX = Infinity, pMaxX = -Infinity, pMinY = Infinity, pMaxY = -Infinity;
    for (const c of clients.values()) {
      if (!c.player || c.dead) continue;
      players.push(c);
      if (c.player.x < pMinX) pMinX = c.player.x;
      if (c.player.x > pMaxX) pMaxX = c.player.x;
      if (c.player.y < pMinY) pMinY = c.player.y;
      if (c.player.y > pMaxY) pMaxY = c.player.y;
    }
    // domo do Boss: contagem de 10s por jogador; sair cancela
    for (const c of players) {
      if (inDome(c.player)) { if (!bossState.domeEnteredAt.has(c.accountKey)) { bossState.domeEnteredAt.set(c.accountKey, now); send(c, { type: 'domeCountdown', seconds: 10 }); } }
      else if (bossState.domeEnteredAt.delete(c.accountKey)) send(c, { type: 'domeCountdown', seconds: null });
    }
    // fantasmas de desconexao em combate: vulneraveis por 10s, sem fuga instantanea
    for (const c of [...clients.values()]) {
      if (c.ghostUntil && now >= c.ghostUntil) {
        if (c.stateFlushTimer) { clearTimeout(c.stateFlushTimer); c.stateFlushTimer = null; }
        persistLiveChar(c);
        if (c.duelId) { const duel = duels.get(c.duelId); if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'desconectou'); }
        leaveParty(c);
        bossState.domeEnteredAt.delete(c.accountKey);
        clients.delete(c.id);
        broadcast({ type: 'playerLeft', id: c.id, reason: 'disconnect', onlineCount: onlineCount() });
        saveSoon(true);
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
    aggroCount.clear();
    for (const m of monsters.values()) if (m.targetId && !m.boss) aggroCount.set(m.targetId, (aggroCount.get(m.targetId) || 0) + 1);
    for (const m of monsters.values()) {
      // Morte no meio do tick zera player de quem morreu: as varreduras
      // abaixo pulam !c.player (antes: splice da lista inteira por monstro,
      // 781 x jogadores a cada tick de 100ms).
      if (m.deadUntil && now >= m.deadUntil) {
        if (m.boss) {
          m.deadUntil = 0; m.hp = m.maxHp; m.x = BOSS_HOME.x; m.y = BOSS_HOME.y; m.homeX = m.x; m.homeY = m.y; m.heat = 0; applyBossHeat(m, 0); m.threat?.clear(); m.tauntUntil = 0; m.tauntTargetId = null; m.pendingAttack = null;
          m.killerId = null; m.targetId = null; m.state = 'idle';
          broadcast({ type: 'monsterRespawn', netId: m.netId, monster: monsterPublic(m) }); // global igual morte: quem estava longe revive o mob
        } else {
          const biome = BIOMES.find(b => b.id === m.biome) || BOSS_BIOME;
          const siblings = monstersByBiome[m.biome] || [];
          const plan = m.pendingSpawn || rollRespawnIdentity(biome, siblings, rng, m);
          const avoid = { x: m.deathX ?? m.x, y: m.deathY ?? m.y };
          const point = chooseRespawnPoint(biome, siblings, players.filter(c => c.player).map(c => c.player), avoid, rng, m, plan);
          if (!point || (point.playerDist < 650 && (m.respawnRetries || 0) < 6)) {
            m.pendingSpawn = plan; m.respawnRetries = (m.respawnRetries || 0) + 1; m.deadUntil = now + 2500;
            continue;
          }
          applyMonsterSpawn(m, plan, point);
          broadcast({ type: 'monsterRespawn', netId: m.netId, monster: monsterPublic(m) }); // global igual morte: quem estava longe revive o mob
        }
      }
      if (now < m.deadUntil) continue;
      if (!m.boss && !m.targetId) {
        // Sem alvo: so acorda se alguem esta a ate 2000px. Caixa dos
        // jogadores descarta a maioria dos 781 sem varrer a lista.
        let anyPlayerNear = false;
        if (players.length && m.x >= pMinX - 2000 && m.x <= pMaxX + 2000 && m.y >= pMinY - 2000 && m.y <= pMaxY + 2000) {
          for (const c of players) {
            if (!c.player) continue;
            const dx = c.player.x - m.x; if (dx > 2000 || dx < -2000) continue;
            const dy = c.player.y - m.y; if (dy > 2000 || dy < -2000) continue;
            if (dx * dx + dy * dy <= 4000000) { anyPlayerNear = true; break; }
          }
        }
        if (!anyPlayerNear) { m.state = 'idle'; m.pendingAttack = null; continue; }
      }
      let target = m.targetId ? clients.get(m.targetId) : null;
      if (target && (!target.player || target.dead || inCity(target.player) || (!m.boss && inDome(target.player)) || Math.hypot(target.player.x - m.homeX, target.player.y - m.homeY) > (m.boss ? BOSS_DOME.r + 200 : 1100))) target = null;
      if (m.category === 'boss' || m.boss) {
        // Ameaca/provocacao valem para Boss de bioma e para o Chefe do Mapa:
        // sem isso o Kaito rapido persegue quem nao e o tanque e a party
        // melee nao alcanca. No domo, candidato valido e quem esta dentro.
        const domeOk = c => m.boss ? inDome(c.player) : !inDome(c.player);
        const tauntTarget = now < (m.tauntUntil || 0) ? clients.get(m.tauntTargetId) : null;
        if (tauntTarget?.player && !tauntTarget.dead && !inCity(tauntTarget.player) && domeOk(tauntTarget)) target = tauntTarget;
        else if (m.threat?.size) {
          let best = null, bestThreat = -1;
          for (const [id, threat] of m.threat) {
            const cand = clients.get(id);
            if (!cand?.player || cand.dead || inCity(cand.player) || !domeOk(cand) || Math.hypot(cand.player.x - m.homeX, cand.player.y - m.homeY) > 1100) continue;
            if (threat > bestThreat) { best = cand; bestThreat = threat; }
          }
          if (best) target = best;
        }
      }
      if (m.boss) {
        const inside = players.filter(c => c.player && !c.dead && inDome(c.player) && now - (bossState.domeEnteredAt.get(c.accountKey) || now) >= BOSS_DOME.countdownMs);
        if (inside.length) applyBossHeat(m, dt * 0.55);
        if (!inside.length) {
          target = null;
          if (m.hp < m.maxHp && now - m.lastDamageAt > 3000) {
            m.hp = m.maxHp; m.heat = 0; applyBossHeat(m, 0); m.threat?.clear(); m.tauntUntil = 0; m.tauntTargetId = null; m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear();
            broadcast({ type: 'monsterHp', netId: m.netId, hp: m.hp, maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), reset: true });
          }
        } else if (!target || !inside.includes(target)) {
          let bestD2 = Infinity;
          for (const c of inside) { const dx = c.player.x - m.x, dy = c.player.y - m.y, d2 = dx * dx + dy * dy; if (d2 < bestD2) { bestD2 = d2; target = c; } }
        }
      } else if (!target) {
        // Marcelo 2026-12-15: ate nivel 20 nenhum mob agra por proximidade;
        // so persegue quem bateu nele primeiro (targetId por dano/skill/pet/
        // taunt, setado em applyMonsterDamage/applySkillEffects). Acima de
        // 20 mantem o aggro por proximidade com teto de 3.
        if (m.level > 20) {
          let bestD2 = Infinity;
          for (const c of players) {
            if (!c.player || inCity(c.player) || inDome(c.player) || (aggroCount.get(c.id) || 0) >= 3) continue;
            const dx = c.player.x - m.x, dy = c.player.y - m.y, d2 = dx * dx + dy * dy;
            if (d2 <= m.aggro * m.aggro && d2 < bestD2) { bestD2 = d2; target = c; }
          }
        }
      }
      if (target && target.id !== m.targetId) aggroCount.set(target.id, (aggroCount.get(target.id) || 0) + 1);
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
        if (tickCount % 5 === 0 && (homeDist > 4 || m.hp < m.maxHp)) sendMonsterSync(m);
        continue;
      }
      m.state = 'chase';
      const dist = Math.hypot(target.player.x - m.x, target.player.y - m.y);
      if (m.pendingAttack) {
        if (now >= m.pendingAttack.at) {
          const pending = m.pendingAttack;
          const victim = clients.get(pending.targetId);
          m.pendingAttack = null;
          if (m.ranged) {
            // Igual ao solo: linha de aviso, depois projétil desviável a 470px/s.
            const a = Math.atan2(pending.y - m.y, pending.x - m.x);
            const pr = { kind: 'enemy', x: m.x, y: m.y, vx: Math.cos(a) * 470, vy: Math.sin(a) * 470, r: 10, life: 1.6,
              damage: m.damage * (0.9 + rng() * 0.2), source: m.name, sourceLevel: m.level, boss: m.boss, category: m.category };
            spawnServerProjectile(pr);
            sendNearby(m.x, m.y, { type: 'enemyProjectile', x: Math.round(pr.x), y: Math.round(pr.y), vx: Math.round(pr.vx), vy: Math.round(pr.vy), r: pr.r, lifeMs: 1600 }, 2600);
          } else if (victim?.player && Math.hypot(victim.player.x - pending.x, victim.player.y - pending.y) <= (m.boss ? 175 : 88)) {
            // Círculo do telegraph é o snapshot: sair dele desvia, igual ao solo.
            if (m.boss) applyBossHeat(m, 2);
            damagePlayer(victim, m.damage * (0.9 + rng() * 0.2), m.name, m.level, { boss: m.boss, category: m.category });
          }
        }
      } else if (dist <= m.range + m.radius + 10 && now >= m.nextAttackAt) {
        m.nextAttackAt = now + m.attackCd * 1000;
        const durationMs = Math.max(m.boss ? 720 : TELEGRAPH_MIN_MS, m.windup * 1000);
        m.pendingAttack = { targetId: target.id, at: now + durationMs, x: target.player.x, y: target.player.y };
        sendNearby(m.x, m.y, { type: 'monsterTelegraph', netId: m.netId, x: Math.round(target.player.x), y: Math.round(target.player.y),
          mx: Math.round(m.x), my: Math.round(m.y), ranged: !!m.ranged, r: m.boss ? 175 : 88, durationMs }, 2600);
      } else if (dist > (m.ranged ? m.range * 0.8 : m.range * 0.85)) {
        const step = m.speed * (now < (m.slowUntil || 0) ? 0.45 : 1) * dt; // slow de skill igual ao solo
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
      // Chase a 200ms (tick 100ms x2) com payload enxuto: antes 500ms com o
      // monstro inteiro duplicado (monster + spread), o que fazia o mob
      // andar aos saltos e o dano parecer atrasado/zero na tela.
      if (tickCount % 2 === 0 && (m.state === 'chase' || m.state === 'alert' || m.state === 'return' || m.hp < m.maxHp)) {
        sendMonsterSync(m); // chase: delta 5Hz, identidade cheia 1a vez/respawn/10s
      }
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
    if (tickCount % 300 === 0 && players.length) { for (const c of players) persistLiveChar(c); saveSoon(); }
  }
  const tickTimer = setInterval(() => { try { tick(); } catch (err) { console.error('Erro no tick:', err); } }, tickMs);
  if (tickTimer.unref) tickTimer.unref();


  // Revive administrativo (morte por lag/bug nosso): usa snapshot privado do
  // memorial; para mortes antigas sem snapshot, procura o personagem nos
  // backups rotativos. Nunca expoe conta/login. Sem fonte no nivel da morte,
  // recusa salvo allowPartial explicito (compensacao consciente do admin).
  async function reviveCharacterAdmin(body = {}) {
    const name = clean(body.name, 24);
    if (name.length < 2) return { ok: false, status: 400, reason: 'Nome do personagem ausente.' };
    if (body.confirm !== 'REVIVER') return { ok: false, status: 400, reason: 'Confirmação de revive ausente.' };
    const allowPartial = body.allowPartial === true;
    const alive = [];
    for (const [key, account] of Object.entries(store.accounts))
      (account.profile?.characters || []).forEach((char, slot) => { if (char && char.name.toLowerCase() === name.toLowerCase()) alive.push({ key, account, char, slot }); });
    const entries = store.memorial.filter(m => m.name?.toLowerCase() === name.toLowerCase() && (!body.at || m.at === body.at))
      .sort((a, b) => String(b.at).localeCompare(String(a.at)));
    const entry = entries[0] || null;
    if (alive.length && (!entry || alive.some(a => a.key === entry.accountKey && a.char.createdAt === entry.createdAt))) {
      // Idempotente, mas repara a guild: representacao volta pro revivido
      // (alt jogado depois do revive tinha assumido o nome na guild) e
      // conta fora readmite pelo snapshot da morte, se houver.
      const target = (entry && alive.find(a => a.key === entry.accountKey && a.char.createdAt === entry.createdAt)) || alive[0];
      const repaired = await commit(() => {
        const acc = store.accounts[target.key];
        const slot = acc?.profile?.characters?.findIndex(c => c && c.name.toLowerCase() === name.toLowerCase() && c.createdAt === target.char.createdAt);
        if (!acc || slot < 0) return { ok: false, status: 409, reason: 'Personagem mudou durante o revive.' };
        const { guild, changed, restored } = restoreGuildForRevive(target.key, slot, entry?.guildSnapshot || null);
        if (guild && (changed || restored)) for (const k of Object.keys(guild.members)) bumpRevision(k, 'admin-revive-guild');
        const ch = acc.profile.characters[slot];
        return { ok: true, alreadyAlive: true, revived: false, guildPreserved: !!guild, guildRestored: restored, guildName: guild?.name || null, character: { name: ch.name, classId: ch.classId, level: ch.level, xp: Math.floor(ch.xp || 0), kills: ch.kills || 0, drops: ch.stats?.drops || 0 }, slotIndex: slot, reviveExtra: slot === REVIVE_EXTRA_SLOT, extraSlot: slot === REVIVE_EXTRA_SLOT };
      });
      return repaired;
    }
    if (!entry) return { ok: false, status: 404, reason: 'Memorial não encontrado para esse personagem.' };
    if (alive.length) return { ok: false, status: 409, reason: 'Já existe personagem vivo com esse nome; revive não duplica.' };
    const account = store.accounts[entry.accountKey];
    if (!account) return { ok: false, status: 404, reason: 'Conta do memorial não existe mais.' };
    const totalXp = c => { let t = c?.xp || 0; for (let l = 1; l < (c?.level || 1); l++) t += xpForLevel(l); return t; };
    const candidates = [];
    if (isObj(entry.snapshot)) candidates.push({ source: 'memorial-snapshot', char: entry.snapshot, backupSlot: null, storeRevision: null });
    let backups = [];
    try { backups = await readBackupCandidates(); } catch { backups = []; }
    for (const backup of backups) {
      const rawAccounts = backup.parsed.raw.accounts || {};
      const rawAccount = rawAccounts[entry.accountKey] || Object.values(rawAccounts).find(a => a?.id === entry.accountId);
      for (const char of rawAccount?.profile?.characters || []) {
        if (!char) continue;
        const sameIdentity = entry.createdAt && char.createdAt === entry.createdAt;
        const sameNameClass = char.name?.toLowerCase() === name.toLowerCase() && char.classId === entry.classId;
        if (sameIdentity || sameNameClass) candidates.push({ source: 'backup', char, backupSlot: backup.slot, storeRevision: backup.parsed.storeRevision });
      }
    }
    candidates.sort((a, b) => totalXp(b.char) - totalXp(a.char) || (b.char.kills || 0) - (a.char.kills || 0));
    const best = candidates[0] || null;
    const exact = !!best && (best.source === 'memorial-snapshot' || (best.char.level || 1) >= (entry.level || 1));
    if (!exact && !allowPartial) {
      return { ok: false, status: 409, partialAvailable: true, reason: best
        ? 'Fonte encontrada é anterior à morte; revive exato impossível sem snapshot. Use allowPartial para compensar.'
        : 'Sem snapshot nem personagem em backup; revive exato impossível. Use allowPartial para recriar no nível do memorial.',
        death: { name: entry.name, classId: entry.classId, level: entry.level, at: entry.at, cause: entry.cause },
        source: best ? { kind: best.source, level: best.char.level || 1, xp: Math.floor(best.char.xp || 0), kills: best.char.kills || 0, drops: best.char.stats?.drops || 0, backupSlot: best.backupSlot, storeRevision: best.storeRevision } : null };
    }
    const result = await commit(() => {
      // Revalida dentro da fila de mutacao: chamada repetida nao duplica.
      const currentAccount = store.accounts[entry.accountKey];
      if (!currentAccount) return { ok: false, status: 404, reason: 'Conta do memorial não existe mais.' };
      const chars = currentAccount.profile.characters;
      const existingSlot = chars.findIndex(c => c && c.name.toLowerCase() === name.toLowerCase());
      if (existingSlot >= 0) {
        const { guild, changed, restored } = restoreGuildForRevive(entry.accountKey, existingSlot, entry.guildSnapshot || null);
        if (guild && (changed || restored)) for (const k of Object.keys(guild.members)) bumpRevision(k, 'admin-revive-guild');
        return { ok: true, alreadyAlive: true, revived: false, guildPreserved: !!guild, guildRestored: restored, guildName: guild?.name || null, slotIndex: existingSlot, reviveExtra: existingSlot === REVIVE_EXTRA_SLOT, extraSlot: existingSlot === REVIVE_EXTRA_SLOT, character: { name: chars[existingSlot].name, classId: chars[existingSlot].classId, level: chars[existingSlot].level, xp: Math.floor(chars[existingSlot].xp || 0), kills: chars[existingSlot].kills || 0, drops: chars[existingSlot].stats?.drops || 0 } };
      }
      // Slot original livre, senao slot normal livre, senao slot EXTRA
      // (indice 3) so do revive por bug. Ninguem e apagado e criacao
      // normal continua limitada aos 3 slots.
      let slot = Number.isInteger(entry.slotIndex) && entry.slotIndex >= 0 && entry.slotIndex < NORMAL_CHARACTER_SLOTS && !chars[entry.slotIndex] ? entry.slotIndex : -1;
      if (slot < 0) slot = chars.slice(0, NORMAL_CHARACTER_SLOTS).findIndex(c => !c);
      if (slot < 0 && !chars[REVIVE_EXTRA_SLOT]) slot = REVIVE_EXTRA_SLOT; // extra so com os 3 normais cheios
      if (slot < 0) return { ok: false, status: 409, reason: 'Sem slot livre e slot extra de revive ocupado; nenhum personagem foi apagado.' };
      const base = best ? clone(best.char) : {
        name: entry.name, classId: entry.classId, level: entry.level, xp: 0,
        attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), inventory: [], equipment: {},
        potHp: 0, potMp: 0, kills: 0, playSeconds: entry.seconds || 0, createdAt: entry.createdAt || Date.now(),
        stats: { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 }, bestiary: {},
      };
      base.name = entry.name; base.classId = entry.classId;
      if (entry.createdAt) base.createdAt = entry.createdAt;
      if (!exact) {
        base.level = Math.max(base.level || 1, entry.level || 1);
        base.xp = Number.isFinite(body.xp) ? clamp(body.xp, 0, xpForLevel(base.level) - 1) : ((best?.char.level || 1) < (entry.level || 1) ? 0 : base.xp || 0); if (Number.isFinite(body.xp)) base.xpCurveVersion = XP_CURVE_VERSION; // XP informado pelo admin ja e na curva atual
        base.kills = Math.max(base.kills || 0, int(body.kills, 0, 100_000_000, 0));
        base.stats = isObj(base.stats) ? base.stats : {};
        base.stats.drops = Math.max(base.stats.drops || 0, int(body.drops, 0, 100_000_000, 0));
        base.stats.rareItems = Math.max(base.stats.rareItems || 0, int(body.rareItems, 0, 10_000_000, 0));
      }
      base.x = CITY_CENTER.x; base.y = CITY_CENTER.y + 180; base.slotIndex = slot; base.reviveExtra = slot === REVIVE_EXTRA_SLOT;
      let char = normalizeCharacter(base, slot);
      if (!char) return { ok: false, status: 422, reason: 'Snapshot/backup do personagem é inválido.' };
      // Item que ja esta no perfil/escrow/drop pendente nao volta duplicado,
      // nem item cujo registro ja e de outra conta (vendido do bau apos a
      // morte): revive nao clona item de outro jogador.
      const presentIds = new Set(collectItems(currentAccount.profile).map(({ item }) => item.id));
      for (const { item } of escrowItems()) presentIds.add(item.id);
      for (const [k, a] of Object.entries(store.accounts)) if (k !== entry.accountKey) for (const { item } of collectItems(a.profile || emptyProfile())) presentIds.add(item.id);
      for (const item of [...char.inventory, ...Object.values(char.equipment)]) {
        const reg = store.items[item.id];
        if (reg && reg.owner !== entry.accountKey) presentIds.add(item.id);
      }
      let skippedItems = 0;
      char.inventory = char.inventory.filter(item => { const keep = !presentIds.has(item.id); if (!keep) skippedItems++; else presentIds.add(item.id); return keep; });
      for (const equipSlot of Object.keys(char.equipment)) {
        const item = char.equipment[equipSlot];
        if (presentIds.has(item.id)) { delete char.equipment[equipSlot]; skippedItems++; }
        else presentIds.add(item.id);
      }
      const d = derived(char, store.world?.unlockedMap || 1);
      char.hp = d.maxHp; char.mana = d.maxMana;
      char.points = Math.max(0, attrBudget(char.level) - ATTRS.reduce((sum, k) => sum + (char.attrs[k] || 5), 0));
      chars[slot] = char;
      for (const item of [...char.inventory, ...Object.values(char.equipment)]) registerItem(entry.accountKey, item, 'admin-revive', { transfer: true });
      store.memorial = store.memorial.filter(m => m.id !== entry.id);
      store.tombstones = store.tombstones.filter(t => !(t.accountKey === entry.accountKey && ((entry.createdAt && t.createdAt === entry.createdAt) || t.id === entry.id)));
      if (isObj(currentAccount.server)) currentAccount.server.deaths = Math.max(0, (currentAccount.server.deaths || 0) - 1);
      const { guild, changed: guildChanged, restored: guildRestored } = restoreGuildForRevive(entry.accountKey, slot, entry.guildSnapshot || null);
      if (guild && (guildChanged || guildRestored)) for (const k of Object.keys(guild.members)) if (k !== entry.accountKey) bumpRevision(k, 'admin-revive-guild');
      recomputeLedger();
      return { ok: true, revived: true, alreadyAlive: false, partial: !exact, source: best?.source || 'memorial-partial', backupSlot: best?.backupSlot || null, backupStoreRevision: best?.storeRevision || null, skippedItems, guildPreserved: !!guild, guildRestored, guildName: guild?.name || null, partyRestored: false, slotIndex: slot, reviveExtra: slot === REVIVE_EXTRA_SLOT, extraSlot: slot === REVIVE_EXTRA_SLOT,
        character: { name: char.name, classId: char.classId, level: char.level, xp: Math.floor(char.xp || 0), kills: char.kills || 0, drops: char.stats?.drops || 0, rareItems: char.stats?.rareItems || 0, inventoryItems: char.inventory.length, equippedItems: Object.keys(char.equipment).length, potHp: char.potHp, potMp: char.potMp } };
    });
    if (result.ok && result.revived) { bumpRevision(entry.accountKey, 'admin-revive'); saveSoon(true); }
    return result;
  }

  // ---------- HTTP ----------
  const authFailures = new Map();
  // Cache de estatico comprimido: index.html tem ~9,3MB e era servido cru com
  // no-cache sem ETag (download inteiro a cada visita/revalidacao). Gzip e
  // calculado uma vez por versao do arquivo (mtime+tamanho) e reusado; ETag
  // forte por variante permite 304 na revalidacao.
  const staticGzipCache = new Map();
  const COMPRESSIBLE_EXT = new Set(['.html', '.js', '.mjs', '.css', '.md']);
  function gzippedStatic(full, stat) {
    const key = full + ':' + stat.size + ':' + Math.floor(stat.mtimeMs);
    let entry = staticGzipCache.get(key);
    if (!entry) {
      entry = fs.promises.readFile(full).then(buf => new Promise((resolve, reject) =>
        zlib.gzip(buf, { level: 6 }, (err, gz) => err ? reject(err) : resolve(gz))));
      entry.catch(() => staticGzipCache.delete(key));
      for (const k of staticGzipCache.keys()) if (k.startsWith(full + ':')) staticGzipCache.delete(k);
      if (staticGzipCache.size >= 16) staticGzipCache.clear();
      staticGzipCache.set(key, entry);
    }
    return entry;
  }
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
    if (url.pathname === '/health') return json(storageError ? 503 : 200, { ok: !storageError, protocol: 2, players: onlineCount(), savedAccounts: Object.keys(store.accounts).length, guilds: Object.keys(store.guilds).length, marketListings: Object.values(store.market.listings).filter(l => l.status === 'open').length, monsters: monsters.size, unlockedMap: store.world?.unlockedMap || 1, attackSpeedCap: attackSpeedCapForMap(store.world?.unlockedMap || 1), permadeathEnabled: PERMADEATH_ENABLED, xpCurveVersion: XP_CURVE_VERSION, dropDifficulty: DROP_DIFFICULTY, potionDropRate: POTION_DROP_RATE, storage: storageMode, persistent: storageMode === 'external', storageOk: !storageError, schemaVersion: STORE_SCHEMA_VERSION, storeRevision, lastBackupAt: lastBackupAt || null, recovered: storageRecovered, migrated: storageMigrated });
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
          if (req.method === 'POST' && url.pathname === '/api/admin/revive-character') {
            const body = await readBody(100_000);
            const result = await reviveCharacterAdmin(body);
            return json(result.ok ? 200 : (result.status || 400), result);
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
            sessions.clear(); await persistSessions(); // restaurar banco nao ressuscita login lembrado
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
        if (req.method === 'GET' && url.pathname === '/api/world/monsters') return json(200, { ok: true, monsters: [...monsters.values()].map(monsterPublic), bossDome: BOSS_DOME, unlockedMap: store.world?.unlockedMap || 1, attackSpeedCap: attackSpeedCapForMap(store.world?.unlockedMap || 1), bossFirstKillAt: store.boss.firstKillAt, tribute: store.boss.tribute.map(({ accountKey, ...rest }) => rest) });
        if (req.method === 'GET' && url.pathname === '/api/memorial') return json(200, { ok: true, memorial: store.memorial.slice(-200).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, levelReached: m.level, at: m.at })) });
        if (req.method === 'GET' && url.pathname === '/api/ranking') return json(200, { ok: true, ranking: rankingPublic() });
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
            return json(201, authPayload(valid.key, await createSession(valid.key, body.remember)));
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
          return json(200, authPayload(valid.key, await createSession(valid.key, body.remember)));
        }
        const accountKey = accountKeyFromToken(bearer());
        if (!accountKey) return json(401, { ok: false, reason: 'Sessão expirada. Entre de novo com login e senha.' });
        const account = store.accounts[accountKey];
        if (req.method === 'GET' && url.pathname === '/api/auth/me') return json(200, { ok: true, sessionExpiresAt: sessionFromToken(bearer())?.expiresAt || null, rememberDays: Math.round(sessionTtlMs / 86400000), user: { id: account.id, login: account.login }, profile: publicProfile(accountKey), revision: account.revision || 0, protocol: 2, capabilities: CAPABILITIES });
        if (req.method === 'POST' && url.pathname === '/api/auth/logout') {
          const hash = tokenHash(bearer());
          sessions.delete(hash);
          for (const c of [...clients.values()]) if (c.sessionHash === hash) { send(c, { type: 'authError', message: 'Sessão encerrada. Entre de novo.' }); try { c.socket.destroy(); } catch {} }
          await persistSessions();
          return json(200, { ok: true });
        }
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
            if (parts[2] === 'offers' && parts[3] && parts[4] === 'confirm')
              return marketTradeConfirm(accountKey, { tradeId: clean(parts[3], 80) });
            if (parts[2] === 'offers' && parts[3] && parts[4] === 'cancel') {
              const listing = Object.values(store.market.listings).find(l => l.offers?.[parts[3]]);
              return listing ? marketCancelOffer(accountKey, { listingId: listing.id, offerId: clean(parts[3], 80) }) : { ok: false, reason: 'Proposta não encontrada.' };
            }
            return { ok: false, reason: 'Rota não encontrada.', status: 404 };
          });
          if (!result.ok) return json(result.status || 400, { ok: false, reason: result.reason });
          if (result.sellerAccountKey && result.offer) notifyAccount(result.sellerAccountKey, { type: 'marketOffer', offer: result.offer });
          if (result.awaitingConfirm && result.buyerAccountKey) notifyAccount(result.buyerAccountKey, { type: 'tradeAccepted', tradeId: result.tradeId, listingId: result.listingId, requiresConfirm: true, giveLabel: result.receiveLabel, receiveLabel: result.giveLabel, myConfirmed: false, otherConfirmed: false });
          if (result.completed) {
            if (result.buyerAccountKey && result.buyerAccountKey !== accountKey) notifyAccount(result.buyerAccountKey, { type: 'tradeCompleted', tradeId: result.tradeId, listingId: result.listingId, received: result.buyerReceived });
            if (result.sellerAccountKey && result.sellerAccountKey !== accountKey) notifyAccount(result.sellerAccountKey, { type: 'tradeCompleted', tradeId: result.tradeId, listingId: result.listingId, received: result.sellerReceived });
          }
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
    let stat = null;
    try { stat = fs.statSync(full); } catch { stat = null; }
    if (!(full === ROOT || full.startsWith(ROOT + path.sep)) || full === dataResolved || full.startsWith(dataResolved + '.backup-') || full.startsWith(dataResolved + '.tmp-') || baseName.startsWith('.') || baseName.startsWith('server-data.json') || baseName === 'wohg-backup.json' || !['.html','.js','.css','.webp','.png','.jpg','.jpeg','.gif','.svg','.ico','.woff2','.mp3','.ogg','.wav'].includes(path.extname(full).toLowerCase()) || !stat || stat.isDirectory()) { res.writeHead(404); return res.end('Não encontrado'); }
    // Atlas/arte externa em assets/ pode ficar em cache curto; HTML e codigo
    // seguem no-cache (revalida sempre, mas com ETag a revalidacao vira 304
    // sem corpo em vez de baixar 9,3MB de novo).
    const cacheControl = url.pathname.startsWith('/assets/') ? 'public, max-age=86400' : 'no-cache';
    const ext = path.extname(full);
    const acceptsGzip = COMPRESSIBLE_EXT.has(ext) && stat.size > 1024
      && /(?:^|,)\s*gzip\s*(?:;|,|$)/i.test(String(req.headers['accept-encoding'] || ''))
      && !/gzip\s*;\s*q=0/i.test(String(req.headers['accept-encoding'] || ''));
    const etagBase = '"' + stat.size.toString(16) + '-' + Math.floor(stat.mtimeMs).toString(16);
    const etag = etagBase + (acceptsGzip ? '-gz"' : '"');
    const headers = {
      'content-type': MIME[ext] || 'application/octet-stream',
      'cache-control': cacheControl,
      etag,
      'last-modified': stat.mtime.toUTCString(),
    };
    if (COMPRESSIBLE_EXT.has(ext)) headers.vary = 'Accept-Encoding';
    const ifNoneMatch = String(req.headers['if-none-match'] || '');
    if (ifNoneMatch && ifNoneMatch.split(',').some(tag => { const t = tag.trim().replace(/^W\//, ''); return t === '*' || t === etag; })) {
      res.writeHead(304, headers);
      return res.end();
    }
    if (acceptsGzip) {
      try {
        const gz = await gzippedStatic(full, stat);
        headers['content-encoding'] = 'gzip';
        headers['content-length'] = gz.length;
        res.writeHead(200, headers);
        return res.end(req.method === 'HEAD' ? undefined : gz);
      } catch { /* cai p/ identidade abaixo */ }
    }
    headers['content-length'] = stat.size;
    res.writeHead(200, headers);
    if (req.method === 'HEAD') return res.end();
    fs.createReadStream(full).pipe(res);
  });
  server.on('close', () => clearInterval(tickTimer));

  server.on('upgrade', (req, socket) => {
    const key = req.headers['sec-websocket-key'];
    if (!key) return socket.destroy();
    const accept = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
    socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
    try { socket.setNoDelay(true); socket.setKeepAlive(true, 30000); } catch {}
    const client = { id: 'p' + (nextId++), socket, lastSeenAt: Date.now(), joinedAt: Date.now(), player: null, partyId: null, accountKey: null, slotIndex: null, buffer: Buffer.alloc(0), fragments: [], fragmentBytes: 0 };
    clients.set(client.id, client);
    socket.on('data', chunk => { client.lastSeenAt = Date.now();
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
        if (masked) { const mask = buf.subarray(offset, offset + 4); payload = Buffer.from(payload); for (let i = 0; i < payload.length; i++) payload[i] ^= mask[i & 3]; }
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
      if (client.cleanupDone || !clients.has(client.id)) return;
      client.cleanupDone = true;
      clearPendingBasic(client);
      const inCombat = client.player && !inCity(client.player) && Date.now() - (client.lastCombatAt || 0) < 10000;
      if (inCombat && !client.ghostUntil) {
        // desconectar em combate nao e fuga: personagem fica vulneravel 10s
        client.ghostUntil = Date.now() + 10000;
        if (client.stateFlushTimer) { clearTimeout(client.stateFlushTimer); client.stateFlushTimer = null; }
        send(client, { type: 'info', message: 'Desconexão em combate: personagem vulnerável por 10 segundos.' });
        return;
      }
      if (client.stateFlushTimer) { clearTimeout(client.stateFlushTimer); client.stateFlushTimer = null; }
      if (client.player) persistLiveChar(client);
      leaveParty(client);
      if (client.duelId) { const duel = duels.get(client.duelId); if (duel) endDuel(duel, duel.a === client.id ? duel.b : duel.a, 'desconectou'); }
      bossState.domeEnteredAt.delete(client.accountKey);
      clients.delete(client.id);
      broadcast({ type: 'playerLeft', id: client.id, onlineCount: onlineCount() });
      saveSoon(true);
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
    permadeathEnabled: PERMADEATH_ENABLED, xpCurveVersion: XP_CURVE_VERSION, dropDifficulty: DROP_DIFFICULTY, potionDropRate: POTION_DROP_RATE,
    get guilds() { return store.guilds; },
    get market() { return store.market; },
    get memorial() { return store.memorial; },
    get tombstones() { return store.tombstones; },
    snapshotStore,
    saveStore,
    flushStore: async () => { for (const c of clients.values()) if (c.player) persistLiveChar(c); return saveStore(); },
    unlockNextMap,
    getUnlockedMap: () => store.world?.unlockedMap || 1,
    getStoreState: () => ({ schemaVersion: STORE_SCHEMA_VERSION, storeRevision, lastBackupAt, recovered: storageRecovered, migrated: storageMigrated, savedAccounts: Object.keys(store.accounts).length, storageOk: !storageError }),
  };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const port = Number(process.argv[2] || process.env.PORT || 8765);
  const gameServer = createGameServer();
  const { server, dataFile, storageMode } = gameServer;
  // Deploy/restart: grava tudo antes de sair, XP recente nao se perde.
  let shuttingDown = false;
  for (const sig of ['SIGTERM', 'SIGINT']) process.on(sig, async () => {
    if (shuttingDown) return; shuttingDown = true;
    try { await Promise.race([gameServer.flushStore(), new Promise(r => setTimeout(r, 8000))]); } catch {}
    process.exit(0);
  });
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
