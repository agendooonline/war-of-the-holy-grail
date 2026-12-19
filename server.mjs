// War of the Holy Grail - servidor autoritativo (sem dependencias).
// Uso: node server.mjs [porta]   (padrao 8765, escuta na rede local)
//
// Protocolo v2 (resumo; relatorio completo da frente de sistemas):
// - HTTP: /health, /api/auth/*, /api/profile (compat v1), /api/world/monsters,
//   /api/memorial, /api/guilds, /api/guild/*, /api/market/*.
// - WS cliente->servidor: join{token,slotIndex|name}, move{seq,dx,dy,aimAngle,dash},
//   state (legado, posicao desejada com teto de velocidade), dash, attack, skill,
//   monsterHit (legado, dano ignorado), usePotion, pickupDrop/bossChestClaim, chat,
//   party*, guild* (incl. guildPromote/Demote/Sync), marketCreate/marketCancel/
//   marketBuy (venda em Glorys entre jogadores, taxa de 3% do vendedor),
//   duel* (incl. duelCancel/duelAttack), syncRequest, playerDamageIntent (amount
//   ignorado), playerDead (legado, so confirma morte do servidor).
// - WS servidor->cliente: welcome{capabilities,accountId}, playerJoined/State/Left,
//   correction, vitals/playerHp, monsterHp/Dead/Sync/Respawn, dropSpawned/Removed/
//   Claimed, xpGain, bossChest/bossChestClaimed, death, party*, guildState/Invite/
//   Error, marketState/Created/Cancelled/Sold, duelInvite/State/Hp/Ended,
//   profileSaved, chat, info, error, authError.
// Regras duras: Glorys so circula entre jogadores pelo Vendedor (saldo da
// conta comeca 0, sem credito inicial; taxa 3% do vendedor some); monstro
// so da XP/drop raro; permadeath DESATIVADO por enquanto
// (PERMADEATH_ENABLED=false, ordem do Marcelo 2026-12-17, alpha teste pessoal):
// morrer para mob respawna na Cidade Central sem apagar personagem/itens/XP.
// Duelo nunca teve permadeath. 6 biomas (sexto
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
import net from 'node:net';
import zlib from 'node:zlib';
import { fileURLToPath } from 'node:url';

const ROOT = path.dirname(fileURLToPath(import.meta.url));
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.mjs': 'text/javascript; charset=utf-8', '.css': 'text/css', '.png': 'image/png', '.jpg': 'image/jpeg', '.webp': 'image/webp', '.md': 'text/plain; charset=utf-8' };
const clone = v => v === undefined ? undefined : (typeof structuredClone === 'function' ? structuredClone(v) : JSON.parse(JSON.stringify(v)));
const clean = (v, max = 40) => String(v ?? '').replace(/[<>\u0000-\u001f]/g, '').trim().slice(0, max);
const num = (v, fallback = 0) => Number.isFinite(+v) ? +v : fallback;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const int = (v, a, b, fb = a) => clamp(Math.round(num(v, fb)), a, b);
const isObj = v => !!v && typeof v === 'object' && !Array.isArray(v);
const newId = prefix => prefix + '-' + crypto.randomBytes(9).toString('hex');
// Whitelist de ids que voltam ao cliente (atributo/onclick): fora do
// padrao nunca e ecoado. Item vira id deterministico p/ preservar
// identidade entre snapshot e servidor; anuncio ganha id do servidor.
const SAFE_ID_RE = /^[A-Za-z0-9][A-Za-z0-9._:-]{0,79}$/;
const isSafeId = v => typeof v === 'string' && SAFE_ID_RE.test(v);
const sanitizedItemId = raw => { const text = String(raw ?? ''); if (isSafeId(text)) return text; let h1 = 0x811c9dc5n, h2 = 0x1000193n; for (let i = 0; i < text.length; i++) { const c = BigInt(text.charCodeAt(i)); h1 = ((h1 ^ c) * 0x01000193n) & 0xffffffffffffffffn; h2 = ((h2 + c) * 0x85ebca6bn) & 0xffffffffffffffffn; } return 'item-' + h1.toString(16).padStart(16, '0') + h2.toString(16).slice(0, 8); };
const safeListingId = (raw, taken) => isSafeId(raw) && !(taken && taken[raw]) ? raw : newId('listing');
const angleDiff = (a, b) => Math.abs(((a - b + Math.PI * 3) % (Math.PI * 2)) - Math.PI);

// ---------- Mundo / catalogos (espelho deterministico do cliente) ----------
// Marcelo 2026-12-16: bioma 1,70x linear (area 2,89x, densidade ~35%),
// mesma quantidade de mobs; mundo/centros acompanham sem sobrepor.
const WORLD_SCALE = 1.7;
// Marcelo 16:58: Cidade Central 2x por lado (1200 -> 2400, area 4x)
// p/ caber mais players e NPCs espacados. Ilha central, biomas, pontes
// e portais no fim de cada ponte ficam onde estavam (sem sobrepor bioma).
const CITY_SCALE = 2;
const WORLD = { w: 25500, h: 25500, city: { x: 11550, y: 11550, w: 2400, h: 2400 } };
const CITY_CENTER = { x: 12750, y: 12750 };
// Permadeath DESATIVADO por enquanto (Marcelo, 2026-12-17, alpha teste
// pessoal). Morte normal (mob/boss) respawna na Cidade Central com HP/mana
// cheios, sem apagar personagem/itens/XP e sem registrar memorial/tombstone.
// Clientes index.html e multiplayer-client.js usam a mesma flag false.
// O caminho de finalizeDeath/memorial fica preservado para religar depois.
// Duelo e revive admin nao dependem desta flag.
const PERMADEATH_ENABLED = false;
const CITY_RESPAWN = { x: CITY_CENTER.x, y: CITY_CENTER.y + 360 };
const CENTRAL_ISLAND = { x: 12750, y: 12750, r: 2635 };
const BIOME_ISLAND_RADIUS = 3655, BIOME_CENTER_DISTANCE = 7990;
const PLAYER_SPEED = 340, DASH_SPEED = 980, DASH_MS = 240, DASH_CD_MS = 15000;
// Mestre Kaito *** (Chefe do Mapa 1, integrado): base 340, estagio final 585 (nem player full Destreza a 408 foge). Sem marca de fase.
const KAITO_BASE_SPEED = 340, KAITO_FINAL_SPEED = 585;
// Destreza acelera o movimento, identico ao cliente: bonus suave, teto +20% (408).
// x = Destreza acima dos 5 iniciais; t=min(x,200)/200; bonus=20%*(2t-t*t). Dex 5=340, 105=391, 205+=408.
function dexMoveBonus(dex) { const t = Math.min(Math.max((dex || 5) - 5, 0), 200) / 200; return .20 * (2 * t - t * t); }
function moveSpeedForDex(dex) { return PLAYER_SPEED * (1 + dexMoveBonus(dex)); }
// Teto de velocidade de ataque do MAPA LIBERADO no servidor (mundo unico):
// Marcelo 2026-12-19: mapa 1 teto 3x com 200 Destreza, mapa 2 teto 6x
// com 400, mapa 3 teto 9x com 600 e para ai. Abriu p/ o servidor, libera p/ todos.
const DUALBLADE_PASSIVE_ATTACK_SPEED_MULT = 1.25;
const DUALBLADE_STRENGTH_DAMAGE_PER_POINT = 1; // Marcelo 2026-12-19: Espadachim ganha +1 de dano por ponto de Forca, alem da Destreza x1,18 (depois do teto de Destreza, Forca vira dano) // Marcelo 2026-12-17: 3a skill Espadachim passiva nv20 (nao Guerreiro)
const dualbladePassiveActive = (classId, level, accelerated) => classId === 'dualblade' && (level || 1) >= (accelerated ? 3 : 20);
const ATTACK_SPEED_CAP_PER_MAP = 3, ATTACK_SPEED_MAX_MAP = 3, ATTACK_SPEED_MAX = 9, ATTACK_SPEED_DEX_CAPS = [200, 400, 600];
function attackSpeedCapForMap(map, dualbladePassive = false) { return ATTACK_SPEED_CAP_PER_MAP * Math.min(ATTACK_SPEED_MAX_MAP, Math.max(1, Math.floor(map || 1))) * (dualbladePassive ? DUALBLADE_PASSIVE_ATTACK_SPEED_MULT : 1); }
// Destreza por mapa liberado (Marcelo 2026-12-19):
// 5 = 1x; 200 = 3x no mapa 1; mapa 2 abre o cadeado e 400 = 6x;
// mapa 3 abre o cadeado e 600 = 9x, teto maximo. Mapa 4+ nao sobe.
// Entre os marcos a curva interpola linearmente em cada trecho.
const ATTACK_SPEED_VERSION = 6, ATTACK_SPEED_DEX_FOR_CAP = 600;
function rawAttackSpeedFromDex(dex, map = 1) { const d = Math.max(5, dex || 5); const raw = d <= 200 ? 1 + (d - 5) * (2 / 195) : d <= 400 ? 3 + (d - 200) * (3 / 200) : d <= 600 ? 6 + (d - 400) * (3 / 200) : ATTACK_SPEED_MAX; return Math.min(raw, attackSpeedCapForMap(map)); }
function attackSpeedMultiplier(dex, map = 1, dualbladePassive = false) { const raw = rawAttackSpeedFromDex(dex, map); return Math.min(raw * (dualbladePassive ? DUALBLADE_PASSIVE_ATTACK_SPEED_MULT : 1), attackSpeedCapForMap(map, dualbladePassive)); } // Ritmo +25% e teto +25%: 200=3,75x mapa1, 400=7,5x mapa2, 600=11,25x mapa3; pet +0,5 entra depois, acima do teto
// Mesmo modelo de movimento do cliente (index.html): aceleracao, freio, boost
// de curva/reversao e integracao trapezoidal. Servidor autoritativo andando
// instantaneo fazia a correcao puxar o jogador na partida e na parada.
const PLAYER_ACCEL = 5400, PLAYER_BRAKE = 6400, PLAYER_RADIUS = 23;
// Solidos deterministicos da cidade, espelho do cliente: casas e os 4 NPCs.
// (Decor de bioma e aleatorio no cliente e continua so local.)
const CITY_HOUSES = [[-860,-860],[-300,-910],[300,-910],[860,-860],[-910,-300],[910,-300],[-910,300],[910,300],[-860,780],[-300,860],[300,860],[860,780]]
  .map(([dx, dy]) => ({ x: CITY_CENTER.x + dx - 70, y: CITY_CENTER.y + dy - 55, w: 140, h: 110 }));
const CITY_NPCS = [[-520,-240],[520,-240],[-520,300],[520,300]]
  .map(([dx, dy]) => ({ x: CITY_CENTER.x + dx, y: CITY_CENTER.y + dy }));
const MAX_LEVEL = 50, INVENTORY_CAP = 40, CHEST_BASE_CAP = 20, PARTY_CAP = 10, DOME_CAP = 150;
const PET_KILL_GOAL = 50000, PET_XP_PER = 0.01;
const PET_MAX_LEVEL = 50, PET_INVENTORY_BASE_CAP = 3, PET_INVENTORY_MAX_CAP = 20;
const PET_MODES = ['attack', 'protect', 'passive'], PET_SKILL_DAMAGE_RATIO = 0.70, PET_SKILL_MANA = 30, PET_SKILL_COOLDOWN_MS = 12000, PET_ATTACK_RANGE = 620, PET_PROTECT_RANGE = 620, PET_DOWN_MS = 300000, PET_DOWN_CITY_MS = 60000, PET_BASE_HP = 100, PET_BASE_MANA = 50, PET_HP_PER_VITALITY = 5, PET_HP_PER_LEVEL = 5, PET_MANA_PER_LEVEL = 1, PET_MANA_GROWTH_PER_LEVEL = 2, PET_DEFENSE_BASE = 0, PET_DEFENSE_PER_VITALITY = 1, PET_DEFENSE_PER_LEVEL = 0, PET_DEFENSE_MAX_REDUCTION = .5, PET_ATTACK_SPEED_CAP_PER_MAP = 2, PET_AGILITY_FOR_CAP = 100;
const normalizePetMode = mode => PET_MODES.includes(mode) ? mode : 'attack';
const PET_SKILLS = {
  forest_goblin: { kind: 'damage', name: 'Adaga do Goblin', value: .70, cooldownMs: 5000, manaCost: 10, desc: 'Dano considerável: 70% do dano base do dono.' },
  forest_wolf: { kind: 'speed', name: 'Passo da Matilha', value: .5, permanent: true, durationMs: 0, cooldownMs: 0, desc: '+0,5 de velocidade de ataque ao dono, permanente enquanto o Lobo da Floresta estiver ativo, acima do teto.' },
  forest_spider: { kind: 'root', name: 'Teia Paralisante', value: 1.2, durationMs: 1200, cooldownMs: 16000, desc: 'Prende o mob por 1,2 segundo. Boss de bioma fica preso por 0,6 segundo; Chefe do Mapa é imune.' },
  desert_goblin: { kind: 'drop', name: 'Olho do Saqueador', value: .01, durationMs: 10000, cooldownMs: 18000, desc: '+1% de chance de drop total por 10s.' },
  desert_cultist: { kind: 'dodge', name: 'Miragem', value: .20, durationMs: 5000, cooldownMs: 16000, desc: 'Dono ganha 20% de esquiva por 5 segundos.' },
  desert_brute: { kind: 'shield', name: 'Pele de Pedra', value: .10, durationMs: 6000, cooldownMs: 18000, desc: 'Escudo de 10% do HP máximo do dono por 6 segundos.' },
  swamp_cultist: { kind: 'mark', name: 'Marca da Podridão', value: .15, durationMs: 6000, cooldownMs: 18000, desc: 'Mob marcado recebe +15% de dano por 6 segundos. Não acumula com outra Marca da Podridão.' },
  swamp_spider: { kind: 'venom', name: 'Veneno Lento', value: .30, durationMs: 4000, cooldownMs: 16000, desc: 'Movimento e velocidade de ataque do mob 30% mais lentos por 4 segundos. Boss de bioma resiste metade do tempo; Chefe do Mapa é imune.' },
  swamp_shaman: { kind: 'hp', name: 'Bênção do Brejo', value: .10, cooldownMs: 20000, desc: 'Cura 10% do HP máximo do dono a cada 20 segundos.' },
  snow_wolf: { kind: 'crit', name: 'Faro da Nevasca', value: .10, durationMs: 6000, cooldownMs: 18000, desc: '+10% de chance de crítico para o dono por 6 segundos.' },
  snow_brute: { kind: 'taunt', name: 'Rugido Provocador', value: 3, durationMs: 3000, cooldownMs: 18000, desc: 'Puxa o aggro dos mobs próximos para o pet por 3 segundos. Boss de bioma resiste metade do tempo; Chefe do Mapa é imune.' },
  snow_shaman: { kind: 'mana', name: 'Fonte Glacial', value: .10, cooldownMs: 15000, desc: 'Recupera 10% da mana máxima do dono a cada 15 segundos.' },
  darkforest_cultist: { kind: 'freeSkill', name: 'Rito do Vazio', value: 1, cooldownMs: 20000, desc: 'A próxima skill do dono não gasta mana.' },
  darkforest_spider: { kind: 'cleanse', name: 'Passo Sombrio', value: 1, durationMs: 5000, cooldownMs: 18000, desc: 'Remove lentidão do dono e dá imunidade a lentidão por 5 segundos.' },
  darkforest_brute: { kind: 'reflect', name: 'Espinhos Sombrios', value: .25, durationMs: 5000, cooldownMs: 18000, desc: 'Reflete 25% do dano recebido pelo dono por 5 segundos.' },
};
const petSkillFor = key => PET_SKILLS[key] || PET_SKILLS.forest_goblin;
const petSkillManaCost = skill => Number.isFinite(skill?.manaCost) ? skill.manaCost : PET_SKILL_MANA;
const petDropBonusActive = (player, now = Date.now()) => player?.petType === 'desert_goblin'
  && player.petMode !== 'passive' && !player.petDown && (player.petDropUntil || 0) > now
  ? PET_SKILLS.desert_goblin.value : 0;
// Skills aprovadas por Marcelo em 2026-12-19. Marca e estado unico no mob:
// dois Cultistas do Pantano na PT renovam o prazo, mas o dano e sempre
// x1,15 uma vez, nunca x1,15 x1,15.
const petSpeedBonusActive = player => player?.petType === 'forest_wolf' && player.petMode !== 'passive' && !player.petDown ? PET_SKILLS.forest_wolf.value : 0;
const petMarkDamageMult = (monster, now = Date.now()) => now < (monster?.petMarkUntil || 0) ? 1 + PET_SKILLS.swamp_cultist.value : 1;
const applyPetMark = (monster, now = Date.now(), durationMs = PET_SKILLS.swamp_cultist.durationMs) => {
  if (!monster || now < (monster.deadUntil || 0) || monster.state === 'return') return 0;
  monster.petMarkUntil = Math.max(monster.petMarkUntil || 0, now + durationMs);
  return Math.max(0, monster.petMarkUntil - now);
};
const applyPetRoot = (monster, now = Date.now(), durationMs = PET_SKILLS.forest_spider.durationMs) => {
  if (!monster || monster.boss || now < (monster.deadUntil || 0) || monster.state === 'return') return 0;
  if (now < (monster.petRootUntil || 0)) return 0; // ja preso: outra teia nao estende nem acumula
  const effectiveMs = monster.category === 'boss' ? Math.round(durationMs / 2) : durationMs;
  monster.petRootUntil = now + effectiveMs;
  return effectiveMs;
};
const applyPetVenom = (monster, now = Date.now(), durationMs = PET_SKILLS.swamp_spider.durationMs) => {
  if (!monster || monster.boss || now < (monster.deadUntil || 0) || monster.state === 'return') return 0;
  const effectiveMs = monster.category === 'boss' ? Math.round(durationMs / 2) : durationMs;
  monster.petVenomUntil = Math.max(monster.petVenomUntil || 0, now + effectiveMs);
  return Math.max(0, monster.petVenomUntil - now);
};
const petVenomMoveMult = (monster, now = Date.now()) => now < (monster?.petVenomUntil || 0) ? 1 - PET_SKILLS.swamp_spider.value : 1;
const petVenomAttackCooldownMult = (monster, now = Date.now()) => now < (monster?.petVenomUntil || 0) ? 1 / (1 - PET_SKILLS.swamp_spider.value) : 1;
const petCritBonus = (owner, now = Date.now()) => now < (owner?.petCritUntil || 0) ? PET_SKILLS.snow_wolf.value * 100 : 0;
const petReflectAmount = (owner, amount, now = Date.now()) => now < (owner?.petReflectUntil || 0) ? Math.max(0, amount || 0) * PET_SKILLS.darkforest_brute.value : 0;
const consumePetFreeSkill = owner => { if (!owner?.petFreeSkill) return false; owner.petFreeSkill = false; return true; };
const absorbPetShield = (client, amount, now = Date.now()) => {
  if (!client || !(amount > 0)) return { amount: Math.max(0, amount || 0), absorbed: 0 };
  if (now >= (client.petShieldUntil || 0) || !(client.petShieldAmount > 0)) {
    client.petShieldUntil = 0; client.petShieldAmount = 0;
    return { amount, absorbed: 0 };
  }
  const absorbed = Math.min(amount, client.petShieldAmount);
  client.petShieldAmount = Math.max(0, client.petShieldAmount - absorbed);
  if (client.petShieldAmount <= 0) client.petShieldUntil = 0;
  return { amount: amount - absorbed, absorbed };
};

// Marcelo 2026-12-19: player comeca em 0 e sobe 1% a cada 10 de Defesa,
// teto de 50% com 500. Guerreiro segue a mesma proporcao, teto de 70%
// com 700. Pet: teto de 50% com 90 de Vitalidade total.
const PLAYER_DEFENSE_MAX_REDUCTION = .5, WARRIOR_DEFENSE_MAX_REDUCTION = .7;
const DEFENSE_REDUCTION_PER_POINT = .001; // 10 Defesa = 1% de reducao
const PLAYER_DEFENSE_FOR_CAP = 500, WARRIOR_DEFENSE_FOR_CAP = 700, PET_VITALITY_FOR_CAP = 90, PET_DEFENSE_FOR_CAP = PET_VITALITY_FOR_CAP;
const PET_DEFENSE_REDUCTION_PER_POINT = PET_DEFENSE_MAX_REDUCTION / PET_VITALITY_FOR_CAP; // Defesa do pet = Vitalidade total; 90 = 50%
const defenseReductionCapForClass = classId => classId === 'warrior' ? WARRIOR_DEFENSE_MAX_REDUCTION : PLAYER_DEFENSE_MAX_REDUCTION;
const defenseDamageMultFor = (defense, classId = null) => 1 - Math.min(defenseReductionCapForClass(classId), Math.max(0, defense || 0) * DEFENSE_REDUCTION_PER_POINT);
const petIsRanged = key => ['cultist', 'shaman'].includes(petSpeciesOf(key));
const PET_ATTR_KEYS = ['forca', 'agilidade', 'vitalidade', 'sorte'];
const PET_SPECIES_ATTRS = {
  goblin: { base: { forca: 6, agilidade: 9, vitalidade: 5, sorte: 8 }, growth: { forca: .32, agilidade: .48, vitalidade: .24, sorte: .40 } },
  wolf: { base: { forca: 8, agilidade: 10, vitalidade: 6, sorte: 6 }, growth: { forca: .42, agilidade: .55, vitalidade: .30, sorte: .28 } },
  cultist: { base: { forca: 9, agilidade: 6, vitalidade: 5, sorte: 7 }, growth: { forca: .52, agilidade: .28, vitalidade: .24, sorte: .36 } },
  spider: { base: { forca: 7, agilidade: 10, vitalidade: 5, sorte: 9 }, growth: { forca: .36, agilidade: .54, vitalidade: .22, sorte: .46 } },
  brute: { base: { forca: 11, agilidade: 4, vitalidade: 11, sorte: 4 }, growth: { forca: .62, agilidade: .18, vitalidade: .62, sorte: .18 } },
  shaman: { base: { forca: 9, agilidade: 6, vitalidade: 7, sorte: 8 }, growth: { forca: .50, agilidade: .30, vitalidade: .36, sorte: .42 } },
};
const petSpeciesOf = key => String(key || '').split('_').pop();
// Marcelo 2026-12-18: dificuldade do pet e o dobro do personagem em todos
// os niveis (nivel 1: personagem 50, pet 100). Ganho: metade do XP
// normal do mob (debuff/trava pelo nivel do pet), bonus por cima.
const PET_XP_GAIN_RATIO = 0.5;
// Marcelo 2026-12-18: sem climas. Todo dia, em horario aleatorio de
// America/Sao_Paulo, bonus de XP +25% por 1 hora para personagem e pet.
// O primeiro bonus comeca na publicacao (primeira subida com esta regra),
// dura 1 hora e depois o aviso sai. Horario fica persistido no mundo.
const DAILY_XP_BONUS_MULT = 1.25, DAILY_XP_BONUS_DURATION_MS = 60 * 60 * 1000;
const DAILY_XP_BONUS_TIME_ZONE = 'America/Sao_Paulo';
const dailyXpBonusFormatter = new Intl.DateTimeFormat('en-CA', { timeZone: DAILY_XP_BONUS_TIME_ZONE, year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit', hourCycle: 'h23' });
function dailyXpBonusParts(at) {
  const out = {};
  for (const part of dailyXpBonusFormatter.formatToParts(new Date(at))) if (part.type !== 'literal') out[part.type] = Number(part.value);
  return out;
}
function dailyXpBonusDayKey(at = Date.now()) {
  const p = dailyXpBonusParts(at);
  return String(p.year).padStart(4, '0') + '-' + String(p.month).padStart(2, '0') + '-' + String(p.day).padStart(2, '0');
}
function dailyXpBonusAddDays(dayKey, days) {
  const [y, m, d] = String(dayKey).split('-').map(Number);
  return new Date(Date.UTC(y, m - 1, d + days)).toISOString().slice(0, 10);
}
function dailyXpBonusDayStartMs(dayKey) {
  const [y, m, d] = String(dayKey).split('-').map(Number);
  const guess = Date.UTC(y, m - 1, d);
  const offsetAt = at => {
    const p = dailyXpBonusParts(at);
    return Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute, p.second) - Math.floor(at / 1000) * 1000;
  };
  let start = guess - offsetAt(guess);
  start = guess - offsetAt(start);
  return start;
}
function normalizeDailyXpBonus(raw) {
  if (!isObj(raw) || !/^\d{4}-\d{2}-\d{2}$/.test(String(raw.day || ''))) return null;
  const startsAt = Number(raw.startsAt);
  if (!Number.isFinite(startsAt) || startsAt <= 0) return null;
  const dayStart = dailyXpBonusDayStartMs(raw.day), nextDayStart = dailyXpBonusDayStartMs(dailyXpBonusAddDays(raw.day, 1));
  // Horario sorteado cabe no dia; primeiro/remarcado pode comecar no fim
  // do dia e atravessar a meia-noite, mas nunca nasce em outro dia.
  if (startsAt < dayStart || startsAt >= nextDayStart) return null;
  return { day: raw.day, startsAt: Math.round(startsAt), endsAt: Math.round(startsAt) + DAILY_XP_BONUS_DURATION_MS,
    source: ['first', 'random', 'rescheduled'].includes(raw.source) ? raw.source : 'random',
    createdAt: Number.isFinite(raw.createdAt) ? raw.createdAt : Math.round(startsAt),
    observedActiveAt: Number.isFinite(raw.observedActiveAt) ? raw.observedActiveAt : null,
    completedAt: Number.isFinite(raw.completedAt) ? raw.completedAt : null };
}
function rollDailyXpBonus(dayKey, rng = Math.random, notBefore = 0) {
  const dayStart = dailyXpBonusDayStartMs(dayKey);
  const latestStart = dailyXpBonusDayStartMs(dailyXpBonusAddDays(dayKey, 1)) - DAILY_XP_BONUS_DURATION_MS;
  const earliest = Math.max(dayStart, Math.min(notBefore || dayStart, latestStart));
  const roll = clamp(Number(rng()) || 0, 0, 0.999999999);
  // Remarcacao no fim do dia comeca na hora e atravessa a meia-noite,
  // em vez de nascer ja vencida.
  const startsAt = notBefore > latestStart ? Math.round(notBefore)
    : Math.round(earliest + roll * Math.max(0, latestStart - earliest));
  return { day: dayKey, startsAt, endsAt: startsAt + DAILY_XP_BONUS_DURATION_MS,
    source: notBefore > dayStart ? 'rescheduled' : 'random', createdAt: Date.now(), observedActiveAt: null, completedAt: null };
}
function dailyXpBonusPublicState(schedule, now = Date.now()) {
  const clean = normalizeDailyXpBonus(schedule);
  if (!clean) return { day: dailyXpBonusDayKey(now), startsAt: null, endsAt: null, source: null, phase: 'none',
    active: false, upcoming: false, visible: false, mult: 1, bonusPct: 25, durationMs: DAILY_XP_BONUS_DURATION_MS,
    serverTime: now, timeZone: DAILY_XP_BONUS_TIME_ZONE };
  const phase = now < clean.startsAt ? 'upcoming' : now < clean.endsAt ? 'active' : 'ended';
  // Sem aviso antecipado: visivel somente enquanto o bonus estiver ativo.
  const visible = phase === 'active';
  return { ...clean, phase, active: phase === 'active', upcoming: phase === 'upcoming', visible,
    mult: phase === 'active' ? DAILY_XP_BONUS_MULT : 1, bonusPct: 25,
    durationMs: DAILY_XP_BONUS_DURATION_MS, serverTime: now, timeZone: DAILY_XP_BONUS_TIME_ZONE,
    startsInMs: Math.max(0, clean.startsAt - now), endsInMs: Math.max(0, clean.endsAt - now) };
}
const petXpForLevel = level => 2 * Math.round(50 * Math.pow(Math.max(1, Math.min(PET_MAX_LEVEL, level || 1)), 1.35));
const petTotalXpOf = prog => { let total = Math.max(0, Number(prog?.xp) || 0); for (let l = 1; l < Math.min(PET_MAX_LEVEL, prog?.level || 1); l++) total += petXpForLevel(l); return total; };
// Marcelo 2026-12-18: velocidade de ataque do pet tem teto de 2x por
// mapa liberado (mapa 1: 2x, mapa 2: 4x, mapa 3: 6x). Agilidade TOTAL
// 100 bate o teto de qualquer mapa liberado.
const petAttackSpeedCapForMap = map => PET_ATTACK_SPEED_CAP_PER_MAP * Math.max(1, Math.floor(map || 1));
const petAttackSpeedMult = (agility, map = 1) => 1 + Math.min(Math.max(agility || 0, 0), PET_AGILITY_FOR_CAP) / PET_AGILITY_FOR_CAP * (petAttackSpeedCapForMap(map) - 1);
function petDerivedAttrs(key, prog, map = 1) {
  const def = PET_SPECIES_ATTRS[petSpeciesOf(key)] || PET_SPECIES_ATTRS.wolf;
  const level = Math.max(1, Math.min(PET_MAX_LEVEL, Math.floor(prog?.level || 1)));
  const attrs = {};
  for (const k of PET_ATTR_KEYS) attrs[k] = Math.round((def.base[k] + def.growth[k] * (level - 1) + Math.max(0, Math.floor(prog?.attrs?.[k] || 0))) * 10) / 10;
  const allocated = PET_ATTR_KEYS.reduce((n, k) => n + Math.max(0, Math.floor(prog?.attrs?.[k] || 0)), 0);
  // Marcelo 2026-12-18: Vitalidade do pet tambem da Defesa. Formula que
  // ja existia escondida no dano recebido vira derivada unica e exibida;
  // reducao pela defesa tem teto de 50% (Marcelo 2026-12-19).
  const defense = Math.round((PET_DEFENSE_BASE + attrs.vitalidade * PET_DEFENSE_PER_VITALITY + (level - 1) * PET_DEFENSE_PER_LEVEL) * 10) / 10;
  const defenseDamageMult = 1 - Math.min(PET_DEFENSE_MAX_REDUCTION, Math.max(0, defense || 0) * PET_DEFENSE_REDUCTION_PER_POINT);
  return { level, xp: Math.max(0, Number(prog?.xp) || 0), xpNext: level >= PET_MAX_LEVEL ? 0 : petXpForLevel(level), totalXp: petTotalXpOf(prog),
    points: Math.max(0, (level - 1) * 3 - allocated), attrs,
    damageMult: Math.min(1.6, 1 + Math.max(0, attrs.forca - 5) * .008 + (level - 1) * .003),
    critChance: Math.min(10, Math.max(0, attrs.sorte - 5) * .2), defense, defenseDamageMult, defenseReductionPct: (1 - defenseDamageMult) * 100,
    attackSpeedMult: petAttackSpeedMult(attrs.agilidade, map),
    attackSpeedCap: petAttackSpeedCapForMap(map),
    attacksPerSecond: petAttackSpeedMult(attrs.agilidade, map) / 1.25, // VDA real exibida na aba Pets
    attackCooldown: 1.25 / petAttackSpeedMult(attrs.agilidade, map),
    moveMult: Math.min(1.35, 1 + Math.max(0, attrs.agilidade - 5) * .004),
    xpGainMult: 1 };
}
function petDamageAfterDefense(amount, derivedPet, levelDamageTaken = 1) { return Math.max(1, Math.max(0, amount || 0) * Math.max(0, levelDamageTaken || 0) * (derivedPet?.defenseDamageMult ?? 1)); }
function petVitalsDerived(key, prog, ownerMaxHp = 500, ownerMaxMana = 100) {
  // Marcelo 2026-12-18: pet comeca com 100 HP e 50 mana, sem escalar com
  // o dono. Cada ponto de Vitalidade acima da base da especie (alocado
  // ou ganho por nivel) da +5 HP: nivel 1 = 100, +1 ponto alocado = 105.
  // Marcelo 2026-12-19: ao upar ganha +5 HP maximo e +1 mana maxima
  // permanentes, derivados do nivel (retroativo, sobrevive a reset de
  // pontos e nunca conta duas vezes). Mana soma ao crescimento de
  // +2/nivel que ja existia: total +3 de mana maxima por nivel ganho.
  const d = petDerivedAttrs(key, prog);
  const baseVit = (PET_SPECIES_ATTRS[petSpeciesOf(key)] || PET_SPECIES_ATTRS.wolf).base.vitalidade;
  return { maxHp: Math.round(PET_BASE_HP + Math.max(0, d.attrs.vitalidade - baseVit) * PET_HP_PER_VITALITY + (d.level - 1) * PET_HP_PER_LEVEL),
    maxMana: Math.round(PET_BASE_MANA + (d.level - 1) * (PET_MANA_GROWTH_PER_LEVEL + PET_MANA_PER_LEVEL)),
    skill: petSkillFor(key), skillDamageRatio: petSkillFor(key).kind === 'damage' ? petSkillFor(key).value : PET_SKILL_DAMAGE_RATIO, skillMana: petSkillManaCost(petSkillFor(key)), skillCooldownMs: petSkillFor(key).cooldownMs };
}
// Marcelo 2026-12-18: pet parado de verdade e sem rollback. Destino de
// follow NAO gira com a mira do dono; dono parado e pet perto = destino e
// a propria posicao do pet. Histerese (comeca longe, para perto e exato)
// + velocidade proporcional a distancia: sem orbita, sem passar do ponto.
const PET_FOLLOW_START = 30, PET_TARGET_START = 20, PET_STOP_DIST = 2;
function petFollowDest(owner, pet, target = null, ranged = false) {
  if (target) {
    const away = Math.atan2(owner.y - target.y, owner.x - target.x);
    const stand = ranged ? 250 : (target.radius || 22) + 42;
    const destX = target.x + Math.cos(away) * stand, destY = target.y + Math.sin(away) * stand * .72;
    const range = ranged ? 340 : 96;
    // Ja no alcance e perto do ponto: fica onde esta batendo, nao orbita
    // o mob conforme o dono/mira se mexem atras.
    if (Math.hypot(target.x - pet.x, target.y - pet.y) <= range + (target.radius || 0)
      && Math.hypot(destX - pet.x, destY - pet.y) <= 34) return { x: pet.x, y: pet.y, stay: true };
    return { x: destX, y: destY, stay: false };
  }
  const distOwner = Math.hypot(pet.x - owner.x, pet.y - owner.y);
  const ownerMoving = !!(owner.moving || owner.dashing);
  if (!ownerMoving && distOwner >= 24 && distOwner <= 128) return { x: pet.x, y: pet.y, stay: true };
  const ang = ownerMoving ? (owner.moveAngle || 0) + Math.PI
    : Math.atan2(pet.y - owner.y, pet.x - owner.x);
  return { x: owner.x + Math.cos(ang) * 64, y: owner.y + Math.sin(ang) * 46, stay: false };
}
function petMovementStep(pet, dest, dt, { target = false, settled = false, maxSpeed = 470 } = {}) {
  const dx = dest.x - pet.x, dy = dest.y - pet.y, dist = Math.hypot(dx, dy);
  const start = target ? PET_TARGET_START : PET_FOLLOW_START;
  if (dest.stay || dist <= PET_STOP_DIST || (settled && dist <= start))
    return { x: dist <= PET_STOP_DIST ? dest.x : pet.x, y: dist <= PET_STOP_DIST ? dest.y : pet.y,
      moving: false, settled: true, vx: 0, vy: 0 };
  const speed = Math.min(maxSpeed, Math.max(80, dist * 5));
  const step = Math.min(dist, speed * Math.max(0, dt));
  const x = pet.x + dx / dist * step, y = pet.y + dy / dist * step;
  const arrived = step >= dist - PET_STOP_DIST;
  return { x: arrived ? dest.x : x, y: arrived ? dest.y : y, moving: !arrived,
    settled: arrived, vx: dt > 0 ? (x - pet.x) / dt : 0, vy: dt > 0 ? (y - pet.y) / dt : 0 };
}
const BIOMES = [
  { id: 'forest', name: 'Floresta Verde', minLevel: 1, maxLevel: 10, angle: -Math.PI / 2, types: ['goblin', 'wolf', 'spider'], names: { goblin: 'Goblin da Floresta', wolf: 'Lobo da Floresta', spider: 'Aranha da Floresta', cultist: 'Cultista da Floresta', brute: 'Brutamontes da Floresta', shaman: 'Xamã da Floresta' } },
  { id: 'desert', name: 'Deserto do Leste', minLevel: 11, maxLevel: 20, angle: -Math.PI / 6, types: ['goblin', 'cultist', 'brute'], names: { goblin: 'Saqueador do Deserto', wolf: 'Lobo do Deserto', spider: 'Escorpião do Deserto', cultist: 'Cultista do Deserto', brute: 'Brutamontes do Deserto', shaman: 'Xamã do Deserto' } },
  { id: 'swamp', name: 'Pântano do Sul', minLevel: 21, maxLevel: 30, angle: Math.PI / 6, types: ['cultist', 'spider', 'shaman'], names: { goblin: 'Goblin do Pântano', wolf: 'Lobo do Pântano', spider: 'Aranha do Pântano', cultist: 'Cultista do Pântano', brute: 'Brutamontes do Pântano', shaman: 'Xamã do Pântano' } },
  { id: 'snow', name: 'Neve e Montanha', minLevel: 31, maxLevel: 40, angle: Math.PI / 2, types: ['wolf', 'brute', 'shaman'], names: { goblin: 'Goblin da Neve', wolf: 'Lobo da Neve', spider: 'Aranha da Neve', cultist: 'Cultista da Neve', brute: 'Ogroides da Montanha', shaman: 'Xamã da Neve' } },
  { id: 'darkforest', name: 'Floresta Sombria', minLevel: 41, maxLevel: 50, angle: Math.PI * 5 / 6, types: ['cultist', 'spider', 'brute'], names: { goblin: 'Goblin Sombrio', wolf: 'Lobo Sombrio', spider: 'Aranha Sombria', cultist: 'Cultista Sombrio', brute: 'Brutamontes Sombrio', shaman: 'Xamã Sombrio' } },
  { id: 'bosslands', name: 'Terras do Cálice Partido', minLevel: 50, maxLevel: 50, angle: Math.PI * 7 / 6, types: ['cultist', 'brute', 'shaman'], names: { goblin: 'Saqueador do Cálice', wolf: 'Lobo do Cálice', spider: 'Aranha Guardiã', cultist: 'Cultista do Cálice', brute: 'Brutamontes Guardião', shaman: 'Xamã do Cálice' }, bossBiome: true, r: 2550 },
];
for (const b of BIOMES) {
  b.x = CITY_CENTER.x + Math.cos(b.angle) * BIOME_CENTER_DISTANCE;
  b.y = CITY_CENTER.y + Math.sin(b.angle) * BIOME_CENTER_DISTANCE;
  b.r = b.r || BIOME_ISLAND_RADIUS; b.ux = Math.cos(b.angle); b.uy = Math.sin(b.angle); b.vx = -b.uy; b.vy = b.ux;
  b.portalProj = BIOME_CENTER_DISTANCE - b.r; b.landing = { x: CITY_CENTER.x + b.ux * (b.portalProj + 420), y: CITY_CENTER.y + b.uy * (b.portalProj + 420) }; // portal no fim da ponte, spawn a frente
}
const BRIDGES = BIOMES.map(b => ({ biomeId: b.id, ux: b.ux, uy: b.uy, vx: b.vx, vy: b.vy, from: 2125, to: b.portalProj, halfWidth: 100 })); // ponte termina no portal
const BOSS_BIOME = BIOMES.find(b => b.bossBiome);
const BOSS_HOME = { x: BOSS_BIOME.x + BOSS_BIOME.ux * 1054, y: BOSS_BIOME.y + BOSS_BIOME.uy * 1054 };
// Marcelo 2026-12-16: mapa do Kaito sem outros mobs e area de combate
// (domo) 30% maior no raio/diametro: 1054 -> 1370.
const BOSS_DOME_BASE_R = 1054, BOSS_ARENA_SCALE = 1.3;
const BOSS_DOME = { x: BOSS_HOME.x, y: BOSS_HOME.y, r: Math.round(BOSS_DOME_BASE_R * BOSS_ARENA_SCALE), countdownMs: 10000 };
const islandAt = (x, y) => BIOMES.find(b => Math.hypot(x - b.x, y - b.y) <= b.r) || null;
function mapIdAt(x, y) {
  const island = islandAt(x, y);
  if (island) return island.id;
  if (Math.hypot(x - CITY_CENTER.x, y - CITY_CENTER.y) <= CENTRAL_ISLAND.r) return 'city';
  const bridge = bridgeAt(x, y);
  return bridge ? 'bridge:' + bridge.biomeId : 'water';
}
// Espelho cliente: corredor caminho cidade->ponte livre de decor solido.
const CITY_PATH_WIDTH = 140, CITY_PATH_END = 2125 + 160;
function onCityPath(x, y, pad = 0) { const dx = x - CITY_CENTER.x, dy = y - CITY_CENTER.y;
  for (const br of BRIDGES) { const proj = dx * br.ux + dy * br.uy, perp = dx * br.vx + dy * br.vy;
    if (proj >= -pad && proj <= CITY_PATH_END + pad && Math.abs(perp) <= CITY_PATH_WIDTH / 2 + pad) return true; }
  return false; }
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
  for (let gx = 374; gx < WORLD.w - 272; gx += 434) for (let gy = 374; gy < WORLD.h - 272; gy += 434) {
    const x = gx + (hash2(gx, gy) - .5) * 323, y = gy + (hash2(gy, gx) - .5) * 323;
    const biomeId = biomeIdAt(x, y);
    const isLand = Math.hypot(x - CENTRAL_ISLAND.x, y - CENTRAL_ISLAND.y) <= CENTRAL_ISLAND.r || !!islandAt(x, y);
    if (!isLand || biomeId === 'city' || onCityPath(x, y, 80)) continue;
    if (BIOMES.some(b => Math.hypot(x - b.landing.x, y - b.landing.y) < 561)) continue;
    if (bridgeAt(x, y)) continue;
    const roll = hash2(gx * 3, gy * 7);
    const secondary = { forest: ['flowers', 'mushroom', 'grass'], desert: ['bones', 'dune', 'ruin'], swamp: ['reeds', 'lilypad', 'mushroom'], snow: ['ice', 'snowdrift', 'crystal'], darkforest: ['crystal', 'deadwood', 'mushroom'], bosslands: ['emberrock', 'obsidian', 'banner'] }[biomeId] || ['grass'];
    const dr = (salt, a, b) => a + hash2(gx + salt * 131.7, gy - salt * 57.3) * (b - a);
    let main = null;
    if (roll < .50) main = { x, y, r: dr(1, 28, 52), kind: DECOR_KIND_BY_BIOME[biomeId] };
    else if (roll < .72) main = { x, y, r: dr(3, 18, 40), kind: secondary[Math.floor(hash2(x * 5, y * 3) * secondary.length)] };
    else if (roll < .88) main = { x, y, r: dr(5, 20, 42), kind: 'rock' };
    else main = { x, y, r: dr(7, 18, 34), kind: hash2(x, y) > .5 ? 'bush' : 'grass' };
    // Espelho do cliente: solido a 64px da agua/ponte, push nao joga na agua.
    if (NON_SOLID_DECOR.has(main.kind) || isWalkable(x, y, 64)) push(main);
    if (hash2(gx * 11, gy * 13) < .62) {
      const cx = x + (hash2(gx, gy * 3) - .5) * 391, cy = y + (hash2(gx * 5, gy) - .5) * 391;
      const cLand = Math.hypot(cx - CENTRAL_ISLAND.x, cy - CENTRAL_ISLAND.y) <= CENTRAL_ISLAND.r || !!islandAt(cx, cy);
      const cbId = biomeIdAt(cx, cy); // kind pelo bioma real da posicao (espelho cliente)
      if (cLand && cbId !== 'city' && cbId !== 'bridge' && cbId !== 'water' && !bridgeAt(cx, cy) && !onCityPath(cx, cy, 70) && !BIOMES.some(b => Math.hypot(cx - b.landing.x, cy - b.landing.y) < 510)) {
        const small = { forest: ['grass', 'flowers', 'mushroom', 'bush'], desert: ['bones', 'grass', 'rock'], swamp: ['reeds', 'mushroom', 'grass'], snow: ['ice', 'grass', 'rock'], darkforest: ['mushroom', 'crystal', 'grass'], bosslands: ['emberrock', 'bones', 'rock'] }[cbId] || ['grass'];
        const kind = small[Math.floor(hash2(cx, cy) * small.length)];
        if (NON_SOLID_DECOR.has(kind) || isWalkable(cx, cy, 64))
          push({ x: cx, y: cy, r: 14 + hash2(gx + 1181.3, gy - 515.7) * 16, kind });
      }
    }
  }
  return grid;
})();
export const DECOR_SOLIDS = [...DECOR_GRID.values()].flat().sort((a, b) => a._i - b._i);
const inDome = p => { if (!p) return false; const dx = p.x - BOSS_DOME.x, dy = p.y - BOSS_DOME.y; return dx * dx + dy * dy <= BOSS_DOME.r * BOSS_DOME.r; };
// Item 7 (mob vagando): decor solido vale p/ mob igual ao jogador
// (min = raio do mob + r*.55 do tronco/pedra). Grade de 1000px: so as
// celulas vizinhas, ordem _i igual ao cliente.
function decorSolidsNear(x, y, r = 160) {
  const out = [], gx0 = Math.floor((x - r) / 1000), gx1 = Math.floor((x + r) / 1000);
  const gy0 = Math.floor((y - r) / 1000), gy1 = Math.floor((y + r) / 1000);
  for (let gx = gx0; gx <= gx1; gx++) for (let gy = gy0; gy <= gy1; gy++) {
    const cell = DECOR_GRID.get(gx + ':' + gy); if (cell) out.push(...cell);
  }
  return out.sort((a, b) => a._i - b._i);
}
function pointInDecorSolid(x, y, pad = 0) {
  for (const d of decorSolidsNear(x, y, 160)) {
    const min = d.r * .55 + pad, dx = x - d.x, dy = y - d.y;
    if (dx * dx + dy * dy < min * min) return d;
  }
  return null;
}
const monsterCityBox = (x, y) => x > WORLD.city.x - 26 && x < WORLD.city.x + WORLD.city.w + 26 && y > WORLD.city.y - 26 && y < WORLD.city.y + WORLD.city.h + 26;
// Domo por projecao: ponto fora cai no circulo (desliza na borda) e boss
// que acordou fora do domo se autorrecupera em vez de travar eixo a eixo.
function clampBossDomePoint(x, y, radius = 0) {
  const dx = x - BOSS_DOME.x, dy = y - BOSS_DOME.y, d = Math.hypot(dx, dy), max = BOSS_DOME.r - radius;
  if (d <= max) return { x, y };
  if (d < .01) return { x: BOSS_DOME.x + max, y: BOSS_DOME.y };
  return { x: BOSS_DOME.x + dx / d * max, y: BOSS_DOME.y + dy / d * max };
}
function pushOutDecorSolids(m) {
  const startX = m.x, startY = m.y;
  for (let iter = 0; iter < 3; iter++) {
    for (const d of decorSolidsNear(m.x, m.y, 160)) {
      const min = (m.radius || 22) + d.r * .55, dx = m.x - d.x, dy = m.y - d.y, dist = Math.hypot(dx, dy);
      if (dist >= min) continue;
      const nx = dist > .01 ? dx / dist : 1, ny = dist > .01 ? dy / dist : 0;
      m.x = d.x + nx * min; m.y = d.y + ny * min;
    }
  }
  // Push nao joga na agua/cidade: volta eixo a eixo, senao fica no inicio.
  if (!isWalkable(m.x, m.y, 8) || monsterCityBox(m.x, m.y)) {
    if (isWalkable(m.x, startY, 8) && !monsterCityBox(m.x, startY)) m.y = startY;
    else if (isWalkable(startX, m.y, 8) && !monsterCityBox(startX, m.y)) m.x = startX;
    else { m.x = startX; m.y = startY; }
  }
}
// Movimento de mob unico (wander/retorno/chase): eixo a eixo na cidade e
// na agua, push-out de decor e deslize tangente anti-trava. Retorna a
// distancia REAL andada (moved so quando mudou de verdade).
function moveMonsterEntity(m, dx, dy) {
  const startX = m.x, startY = m.y, want = Math.hypot(dx, dy);
  if (want < .001) { if (!m.boss) pushOutDecorSolids(m); else { const c = clampBossDomePoint(m.x, m.y, m.radius); m.x = c.x; m.y = c.y; } return Math.hypot(m.x - startX, m.y - startY); }
  m.moveAngle = Math.atan2(dy, dx); m.faceAngle = m.moveAngle;
  if (m.boss) {
    const c = clampBossDomePoint(m.x + dx, m.y + dy, m.radius);
    m.x = c.x; m.y = c.y; pushOutDecorSolids(m);
    const c2 = clampBossDomePoint(m.x, m.y, m.radius); m.x = c2.x; m.y = c2.y;
    return Math.hypot(m.x - startX, m.y - startY);
  }
  const stepAxis = (sx, sy) => {
    if (isWalkable(m.x + sx, m.y, 10) && !monsterCityBox(m.x + sx, m.y)) m.x += sx;
    if (isWalkable(m.x, m.y + sy, 10) && !monsterCityBox(m.x, m.y + sy)) m.y += sy;
    pushOutDecorSolids(m);
  };
  stepAxis(dx, dy);
  let got = Math.hypot(m.x - startX, m.y - startY);
  if (got < want * .35) {
    // Anti-trava: tangente ao solido mais perto (ou perpendicular ao rumo),
    // lado que avanca rumo ao destino; de frente p/ o obstaculo (borda da
    // cidade, tronco), lado FIXO do mob: alternar a cada tick fazia o mob
    // oscilar na borda sem sair do lugar e sem nunca contar como travado.
    const near = decorSolidsNear(m.x, m.y, 200)
      .map(d => ({ d, dist: Math.hypot(m.x - d.x, m.y - d.y) }))
      .filter(e => e.dist < (m.radius || 22) + e.d.r * .55 + 26)
      .sort((a, b) => a.dist - b.dist)[0];
    let tx, ty;
    if (near && near.dist > .01) { tx = -(m.y - near.d.y) / near.dist; ty = (m.x - near.d.x) / near.dist; }
    else { tx = -dy / want; ty = dx / want; }
    const dot = (tx * dx + ty * dy) / want;
    if (Math.abs(dot) < .25) { const side = m.stuckSide || 1; tx *= side; ty *= side; } // lado fixo, sem oscilar
    else if (dot < 0) { tx = -tx; ty = -ty; }
    const beforeX = m.x, beforeY = m.y;
    stepAxis(tx * want, ty * want);
    const slid = Math.hypot(m.x - beforeX, m.y - beforeY);
    if (slid < want * .15) { m.x = beforeX; m.y = beforeY; } // tangente tambem travada: nao piora
    got = Math.hypot(m.x - startX, m.y - startY);
  }
  return got;
}
// Pausa natural: mistura (curta na maioria, as vezes longa olhando em
// volta), nunca o mesmo relogio p/ todos os mobs.
function wanderPauseMs(rng) {
  const roll = rng();
  if (roll < .6) return 800 + rng() * 1400;
  if (roll < .9) return 2500 + rng() * 2500;
  return 6000 + rng() * 4000;
}

const CLASSES = {
  warrior: { name: 'Guerreiro', range: 168, rate: 0.62, damage: 24, main: 'forca', eff: 1.4, projectile: 0, projectileR: 0 },
  archer: { name: 'Arqueira', range: 560, rate: 0.48, damage: 20, main: 'destreza', eff: 1.35, projectile: 760, projectileR: 6 },
  mage: { name: 'Mago', range: 520, rate: 0.72, damage: 27, main: 'inteligencia', eff: 1.45, projectile: 620, projectileR: 10 },
  // Marcelo 2026-12-18: Sacerdote ranged, raio sagrado instantaneo. Alcance 420 = 2,5x Guerreiro (168).
  // Vertente escolhida na criacao: Healer principal Fe, Buffer principal
  // Devocao; dano do raio/skills segue a vertente. Cura sempre Fe,
  // buff de dano/XP sempre Devocao. main:'fe' e so o padrao pre-escolha.
  priest: { name: 'Sacerdote', range: 420, rate: 0.66, damage: 24, main: 'fe', eff: 1.45, projectile: 0, projectileR: 0, holyBolt: true },
  // Marcelo 2026-12-17: classe exclusiva da conta dele. Melee rapido de
  // duas espadas, Destreza principal com eficiencia menor que a Arqueira
  // para nao somar dano, velocidade, critico e movimento sem teto.
  dualblade: { name: 'Espadachim', range: 178, rate: 0.50, damage: 19, main: 'destreza', eff: 1.18, projectile: 0, projectileR: 0 },
};
const EXCLUSIVE_DUALBLADE_CLASS = 'dualblade';
const EXCLUSIVE_DUALBLADE_CHARACTER_NAME = 'Espadachim';
const PUBLIC_CLASS_IDS = ['warrior', 'archer', 'mage', 'priest'];
const PRIEST_BRANCHES = { healer: { name: 'Healer', main: 'fe' }, buffer: { name: 'Buffer', main: 'devocao' } };
const normalizePriestBranch = v => (v === 'healer' || v === 'buffer' ? v : null);
const priestBranchOf = char => char?.classId === 'priest' ? normalizePriestBranch(char.priestBranch) : null;
const mainAttrFor = char => char?.classId === 'priest' ? (PRIEST_BRANCHES[priestBranchOf(char)]?.main || 'fe') : (CLASSES[char?.classId]?.main || 'forca');
const exclusiveDualbladeLogin = () => String(process.env.WOHG_EXCLUSIVE_DUALBLADE_LOGIN || 'freitas.dollar').trim().toLowerCase();
const accountCanUseDualblade = account => !!account && String(account.login || '').trim().toLowerCase() === exclusiveDualbladeLogin();
const classAllowedForAccount = (account, classId) => classId !== EXCLUSIVE_DUALBLADE_CLASS || accountCanUseDualblade(account);
// Combate: mesmos números do cliente (index.html). Básico ranged é projétil
// manual nos dois lados; melee usa o mesmo cone de 1.15 rad.
const MELEE_CONE = 1.15, PROJECTILE_RANGE_BONUS = 140, PROJECTILE_SPAWN_OFFSET = 24, TELEGRAPH_MIN_MS = 750;
// Marcelo 2026-12-16: autoataque de mob carrega antes de bater e o ciclo
// inteiro e de 2s. Correcao 2026-12-17: elite, mini-boss e boss de bioma
// batem instantaneo, sem carregamento, com cooldown de 1,75s. Depois,
// Marcelo mandou todo mob ranged sem cast no autoataque: comum ranged
// dispara na hora mantendo cooldown de 2s; especial ranged mantem 1,75s.
// Melee comum e Chefe do Mapa seguem carga + 2s.
const MONSTER_AUTO_ATTACK_COOLDOWN_MS = 2000;
const SPECIAL_AUTO_ATTACK_COOLDOWN_MS = 1750;
const SPECIAL_AUTO_ATTACK_CATEGORIES = new Set(['elite', 'mini', 'boss']);
const monsterAutoAttackCooldownMs = m => Number.isFinite(m?.attackCooldownMs) ? m.attackCooldownMs : (m?.type && MONSTER_TYPES[m.type] ? monsterAgilityDerived(m.type, m.level || 1, m.category || 'common').attackCooldownMs : (SPECIAL_AUTO_ATTACK_CATEGORIES.has(m?.category) ? SPECIAL_AUTO_ATTACK_COOLDOWN_MS : MONSTER_AUTO_ATTACK_COOLDOWN_MS));
const MONSTER_AUTO_ATTACK_CANCEL_GRACE = { melee: 58, ranged: 95 };
const MONSTER_AUTO_ATTACK_CANCEL_DELAY_MS = 450;
const monsterAutoAttackChargeMs = m => m?.ranged || SPECIAL_AUTO_ATTACK_CATEGORIES.has(m?.category) ? 0 : Math.round(Math.max(TELEGRAPH_MIN_MS, (m.windup || 0.9) * 1000));
const monsterAutoAttackHitRange = m => m.range + m.radius + 10;
// Skills: mesmos numeros do solo (index.html useSkill). Ranged de skill e
// projetil simulado igual ao basico (velocidade/raio/vida do cliente), nao
// cone hitscan: mira manual pode errar online igual ao solo. radiusExact =
// solo mede dist<radius sem somar o raio do mob.
const SKILLS = {
  warrior: [{ name: 'Corte em Arco', mana: 12, cd: 5, mult: 1.65, range: 150, cone: 1.35 }, { name: 'Égide Solar', mana: 80, cd: 240, mult: 0, range: 0, egide: true }, { name: 'Investida', mana: 16, cd: 8, mult: 1.45, range: 170, radius: 105, charge: 230, slow: 2 }, { name: 'Grito de Provocação', mana: 20, cd: 12, mult: 0.75, range: 340, radius: 340, radiusExact: true, tank: true }],
  archer: [{ name: 'Flecha Poderosa', mana: 12, cd: 5, mult: 1.8, range: 700, projectile: { speed: 980, r: 8, life: 1.2 } }, { name: 'Chuva de Flechas', mana: 34, cd: 18, mult: 1.7, range: 800, rain: { hits: 5, intervalMs: 750, telegraphMs: 450, radius: 170, kind: 'arrows' } }, { name: 'Tiro em Leque', mana: 18, cd: 7, mult: 0.95, range: 700, fan: 5, projectile: { speed: 820, r: 7, life: 1.1 } }, { name: 'Flecha de Gelo', mana: 16, cd: 8, mult: 4.65, range: 700, slow: 3.5, projectile: { speed: 900, r: 9, life: 1.1 } }],
  mage: [{ name: 'Bola de Fogo', mana: 18, cd: 6, mult: 1.7, range: 700, explode: 120, projectile: { speed: 650, r: 14, life: 1.4 } }, { name: 'Fúria Arcana', mana: 38, cd: 18, mult: 1.7, range: 800, rain: { hits: 5, intervalMs: 750, telegraphMs: 450, radius: 170, kind: 'arcane' } }, { name: 'Raio em Cadeia', mana: 22, cd: 8, mult: 1.65, range: 560, chain: 4 }, { name: 'Nova de Gelo', mana: 24, cd: 11, mult: 4.65, range: 260, radius: 220, slow: 3 }],
  priest: [{ name: 'Manto da Graça', mana: 22, cd: 9, mult: 1.05, range: 280, radius: 230, radiusExact: true, heal: 0.15 }, { name: 'Louvor Divino', mana: 30, cd: 60, mult: 0, range: 0, louvor: true }, { name: 'Bênção de Dano', mana: 18, cd: 14, mult: 0.9, range: 300, radius: 240, radiusExact: true, buff: true }, { name: 'Coração Sagrado', mana: 36, cd: 60, mult: 0, range: 0, heart: true }],
  dualblade: [{ name: 'Corte Cruzado', mana: 12, cd: 5, mult: 1.55, range: 165, cone: 1.5 }, { name: 'Dança das Lâminas', mana: 30, cd: 16, mult: 3.2, range: 356, slow: 2, rect: { length: 356, width: 190 } }, { name: 'Ritmo de Batalha', mana: 0, cd: 0, mult: 0, range: 0, passive: true, attackSpeedMult: DUALBLADE_PASSIVE_ATTACK_SPEED_MULT }, { name: 'Juramento do Cálice', mana: 42, cd: 24, mult: 2.1, range: 260, radius: 260, slow: 2.5 }],
};
// Dança das Lâminas: retângulo orientado a partir do conjurador, centro do
// alvo dentro da área desenhada (356 = 2x o alcance 178 do autoataque).
const pointInSkillRect = (origin, point, angle, rect) => {
  const dx = point.x - origin.x, dy = point.y - origin.y;
  const forward = dx * Math.cos(angle) + dy * Math.sin(angle);
  const lateral = -dx * Math.sin(angle) + dy * Math.cos(angle);
  return forward >= -1e-6 && forward <= rect.length + 1e-6 && Math.abs(lateral) <= rect.width / 2 + 1e-6;
};
// Marcelo 2026-12-18: nenhum projetil atravessa corpo. t = entrada no
// circulo do corpo dentro do segmento do passo; menor t e o primeiro
// corpo, independente da ordem de iteracao de mobs/clientes.
function projectileSegmentHitT(px, py, x1, y1, x2, y2, radius) {
  const vx = x2 - x1, vy = y2 - y1, len2 = vx * vx + vy * vy;
  if (!len2) return Math.hypot(px - x1, py - y1) < radius ? 0 : null;
  const fx = x1 - px, fy = y1 - py;
  if (fx * fx + fy * fy < radius * radius) return 0;
  const b = 2 * (fx * vx + fy * vy), c = fx * fx + fy * fy - radius * radius;
  const disc = b * b - 4 * len2 * c;
  if (disc < 0) return null;
  const t = (-b - Math.sqrt(disc)) / (2 * len2);
  return t >= 0 && t <= 1 ? t : null;
}
// Marcelo 2026-12-16: skill nova de cada classe (Egide/Chuva/Furia/Louvor)
// e nivel 10 e fica na tecla 2: barra em ordem 1/10/20/40.
const skillUnlock = (i, accelerated) => accelerated ? [1, 10, 3, 6][i] : [1, 10, 20, 40][i]; // ordem da barra 1/10/20/40; acelerado preserva o nivel de cada skill
const EGIDE_MS = 5 * 60 * 1000, EGIDE_DEF_MULT = 1.10, EGIDE_HP_MULT = 1.15;
const LOUVOR_MS = 10 * 60 * 1000, LOUVOR_XP_BASE_MULT = 1.15; // Marcelo 18/12: cada skill do Sacerdote parte de 15%, adicional de atributo por cima
const PARTY_XP_ACTIVITY_MS = 10000; // Marcelo 2026-12-17: 10s sem bater, para o XP da PT
const PARTY_XP_LEVEL_RANGE = 5; // Marcelo 2026-12-18: divisao igual so entre lider-5 e lider+5; fora da faixa nao entra na divisao nem ganha XP da PT
const LOW_MOB_XP_MULT = 0.05; // mob 5+ niveis abaixo: XP cai 95%, drop nao muda
const partyXpInLeaderRange = (memberLevel, leaderLevel) => Math.abs((memberLevel || 1) - (leaderLevel || 1)) <= PARTY_XP_LEVEL_RANGE;
// Marcelo 2026-12-16: mob persegue o dobro da area de antes (leash do
// servidor 1100 -> 2200 do home; retarget da party 1050 -> 2100).
const MONSTER_CHASE_HOME_RANGE = 2200, MONSTER_RETARGET_RANGE = 2100;
const MONSTER_TYPES = {
  goblin: { name: 'Goblin Saqueador', hp: 330, damage: 30, speed: 184, range: 62, xp: 30, radius: 22, attackCd: 2, windup: 0.9, defense: 4, aggro: 150, agility: 12, agilityGrowth: 0.35 },
  wolf: { name: 'Lobo da Floresta', hp: 275, damage: 34, speed: 268, range: 58, xp: 33, radius: 21, attackCd: 2, windup: 0.8, defense: 2, aggro: 180, agility: 18, agilityGrowth: 0.55 },
  cultist: { name: 'Cultista Sombrio', hp: 300, damage: 38, speed: 138, range: 410, xp: 44, radius: 22, attackCd: 2, windup: 1, ranged: true, defense: 3, aggro: 160, agility: 7, agilityGrowth: 0.22 },
  spider: { name: 'Aranha Venenosa', hp: 260, damage: 32, speed: 248, range: 56, xp: 36, radius: 20, attackCd: 2, windup: 0.75, defense: 2, aggro: 160, agility: 17, agilityGrowth: 0.5 },
  brute: { name: 'Brutamontes', hp: 470, damage: 40, speed: 126, range: 72, xp: 52, radius: 30, attackCd: 2, windup: 1.15, defense: 7, aggro: 140, agility: 5, agilityGrowth: 0.15 },
  shaman: { name: 'Xamã Sombrio', hp: 285, damage: 41, speed: 144, range: 430, xp: 50, radius: 22, attackCd: 2, windup: 1.1, ranged: true, defense: 3, aggro: 160, agility: 8, agilityGrowth: 0.25 },
  ogre: { name: 'Mestre Kaito ***', hp: 2600, damage: 58, speed: 340, range: 150, xp: 900, radius: 58, attackCd: 2, windup: 1, boss: true, defense: 18, aggro: 620, agility: 30, agilityGrowth: 0 },
};
// Marcelo 2026-12-18: mob usa Agilidade (nao Destreza). A especie define
// base/crescimento; nivel e categoria aumentam o atributo. Agilidade acelera
// movimento (teto 1,32x) e autoataque (teto 1,35x), sem mexer no telegraph.
// Kaito preservado fora da formula: 340 -> 585 px/s pelo calor e cd de 2s.
const MONSTER_AGILITY_CATEGORY_BONUS = { common: 0, elite: 2, mini: 3, boss: 4, mapBoss: 0 };
function monsterAgilityDerived(type, level = 1, category = 'common') {
  const base = MONSTER_TYPES[type] || {};
  const cat = MONSTER_TYPES[type]?.boss ? 'mapBoss' : (MONSTER_AGILITY_CATEGORY_BONUS[category] == null ? 'common' : category);
  const agility = (base.agility || 10) + (base.agilityGrowth || 0) * Math.max(0, Math.floor(level || 1) - 1) + (MONSTER_AGILITY_CATEGORY_BONUS[cat] || 0);
  if (cat === 'mapBoss') return { agility, moveMult: 1, attackMult: 1, attackCooldownMs: MONSTER_AUTO_ATTACK_COOLDOWN_MS };
  const moveMult = Math.min(1.32, Math.max(.84, .84 + agility * .011));
  const attackMult = Math.min(1.35, Math.max(.86, .86 + agility * .012));
  const baseCooldownMs = SPECIAL_AUTO_ATTACK_CATEGORIES.has(cat) ? SPECIAL_AUTO_ATTACK_COOLDOWN_MS : MONSTER_AUTO_ATTACK_COOLDOWN_MS;
  return { agility, moveMult, attackMult, attackCooldownMs: Math.round(baseCooldownMs / attackMult) };
}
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
  m.attackCd = MONSTER_AUTO_ATTACK_COOLDOWN_MS / 1000;
  m.damage = (m.baseDamage || m.damage) * info.damageMult;
  m.windup = Math.max(0.8, (m.baseWindup || 1) * info.telegraphMult);
  return info;
}

const SPAWN_PER_BIOME = 130;
const SPAWN_CATEGORY_QUOTA = { common: 120, elite: 6, mini: 3, boss: 1 }; // Marcelo 2026-12-17: incomuns 16 -> 10 por mapa
// Marcelo 2026-12-15: mob comum do mesmo nivel custa 12 a 15 hits basicos
// desde o inicio. HP nasce do dano esperado do jogador (build de referencia
// 60% atributo principal + equipamento normal parcial), nao de um numero solto:
// conforme atributo e item sobem de nivel, o HP do mob sobe junto e o custo
// em hits se mantem. Elite/mini/boss com HP +35% e depois +100% sobre o
// atual em 2026-12-17: elite ~114 hits basicos na media das classes, mini
// ~194 (mesmo nivel). Boss de bioma depois ganhou HP +500% (6x) e defesa
// +50%: luta de PT, mais de mil hits basicos solo na referencia. Detalhe e
// tabela em BALANCEAMENTO-HITS.md, prova em hits-balance-test.mjs.
// Marcelo 2026-12-15 (depois do teste com skills): +15% de HP em TODOS os
// mobs, porque as pessoas vao usar skill. Dano do mob cai 5% para a luta
// 15% mais longa nao virar morte certa (custo total ainda sobe ~9%).
const MONSTER_HIT_TARGET = { goblin: 13.6, wolf: 12.9, cultist: 13.3, spider: 12.6, brute: 14.6, shaman: 13.1, ogre: 104 };
const MONSTER_HP_MULT = 1.15;
const MONSTER_CATEGORIES = {
  common: { stars: 0, hp: 1, damage: 1, xp: 1, defense: 0, radius: 1, speed: 1, respawn: [15, 35] },
  elite: { stars: 1, hp: 2.78, damage: 1.05, xp: 3, defense: 3, radius: 1.08, speed: 1.05, attackCdMult: 1.4, aggroMult: 0.8, respawn: [900, 900] },
  mini: { stars: 2, hp: 4.76, damage: 1.15, xp: 7, defense: 5, radius: 1.14, speed: 1.02, attackCdMult: 1.7, aggroMult: 0.75, respawn: [2700, 2700] },
  boss: { stars: 3, hp: 4.95, damage: 0.9, xp: 15, defense: 6, radius: 1.2, speed: 0.98, attackCdMult: 1.55, aggroMult: 0.85, respawn: [7200, 7200] },
  mapBoss: { stars: 3, hp: 1, damage: 1, xp: 1, defense: 0, radius: 1, speed: 1, respawn: [60, 60] }, // Marcelo 2026-12-18: Kaito volta em 1min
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
// Marcelo 2026-12-17: elite, mini-boss e boss de bioma nao tem restricao
// de nivel no combate, porque sempre nascem acima dos mobs normais do mapa
// (elite teto+1, mini teto+2, boss teto+10). Acima do jogador valem os
// modificadores de mesmo nivel: dano causado integral, acerto 96% e dano
// recebido sem multiplicador de parede. Compensacao: HP maximo +35% e
// dano +25% nessas categorias (monsterStats). Mob comum e Chefe do Mapa
// seguem a parede integral. XP e drop nao mudam: killMonster e dropRates
// continuam usando levelDiffModifiers direto.
const SPECIAL_CATEGORIES = new Set(['elite', 'mini', 'boss']);
const SPECIAL_HP_MULT = 1.35;
const SPECIAL_EXTRA_HP_MULT = 2; // Marcelo 2026-12-17: +100% sobre o HP atual
const SPECIAL_DAMAGE_MULT = 1.25;
// Marcelo 2026-12-17: so o boss de bioma ganha HP +500% sobre o atual ja
// dobrado (6x o HP que ele tinha) e defesa +50%, depois +10% sobre o total
// dessa defesa (1,5 x 1,1 = 1,65). Elite, mini e Kaito nao.
const BIOME_BOSS_HP_MULT = 6;
const BIOME_BOSS_DEFENSE_MULT = 1.65;
// Marcelo 2026-12-18: Kaito nivel 50 com HP exato 750000 e defesa exata 100; XP normal, dano intacto, respawn 1min.
const KAITO_HP = 750000, KAITO_DEFENSE = 100, KAITO_RESPAWN_MS = 60 * 1000;
function monsterCombatModifiers(monsterOrCategory, monsterLevel, playerLevel) {
  const category = typeof monsterOrCategory === 'string' ? monsterOrCategory : monsterOrCategory?.category;
  const diff = monsterLevel - playerLevel;
  if (!SPECIAL_CATEGORIES.has(category)) return levelDiffModifiers(diff);
  const effectiveDiff = Math.min(diff, 0);
  return { ...levelDiffModifiers(effectiveDiff), effectiveDiff };
}
function monsterStats(type, level, categoryOrElite = false) {
  const base = MONSTER_TYPES[type], l = Math.max(1, level);
  const category = monsterCategoryOf(type, typeof categoryOrElite === 'string' ? categoryOrElite : null, categoryOrElite === true);
  const cat = MONSTER_CATEGORIES[category];
  const baseDefense = base.defense + (l - 1) * (base.boss ? 1.1 : 0.9) + cat.defense;
  const defense = category === 'boss' ? baseDefense * BIOME_BOSS_DEFENSE_MULT : category === 'mapBoss' ? KAITO_DEFENSE : baseDefense;
  // HP = hits alvo x dano esperado por hit ja descontando defesa do mob,
  // chance de acerto do mesmo nivel (96%) e critico medio. Assim o custo em
  // hits fica estavel conforme o dano do jogador cresce com nivel e item.
  // No boss de bioma o expectedHit usa a defesa anterior de proposito: o HP
  // final e exatamente 6x o atual, e a defesa nova reduz o dano por cima.
  const expectedHit = referenceHitDamage(l) * referenceGearFactor(l) * referenceCritFactor(l) * 0.96 * (100 / (100 + baseDefense));
  const baseHp = Math.round((MONSTER_HIT_TARGET[type] || 13.5) * expectedHit * cat.hp * MONSTER_HP_MULT * (SPECIAL_CATEGORIES.has(category) ? SPECIAL_HP_MULT * SPECIAL_EXTRA_HP_MULT : 1) * (category === 'boss' ? BIOME_BOSS_HP_MULT : 1));
  const hp = category === 'mapBoss' ? KAITO_HP : baseHp;
  // Dano do mob: escala 16% por nivel acompanhando HP e defesa do jogador,
  // com base 20% menor porque a luta agora dura mais hits. O custo total de
  // HP por abate sobe, sem cada mob comum custar metade da vida jogando bem.
  const damage = base.damage * 0.76 * (1 + (l - 1) * 0.16) * cat.damage * (SPECIAL_CATEGORIES.has(category) ? SPECIAL_DAMAGE_MULT : 1);
  const xp = Math.round(base.xp * (1 + (l - 1) * 0.45) * cat.xp);
  return { hp, damage, xp, defense };
}
function levelDiffModifiers(diff) {
  // Marcelo 2026-12-17/18: mob 3 ou 4 niveis abaixo rende 20% do XP;
  // mob 5 ou mais abaixo rende so 5% (queda de 95%). Drop continua o
  // mesmo de antes (0.25), sem reducao nova.
  if (diff <= -5) return { damageDealt: 1.35, hitChance: 1, damageTaken: 0.5, xp: 0.05, drop: 0.25 };
  if (diff === -4) return { damageDealt: 1.35, hitChance: 1, damageTaken: 0.5, xp: 0.20, drop: 0.25 };
  if (diff === -3) return { damageDealt: 1.25, hitChance: 1, damageTaken: 0.58, xp: 0.20, drop: 0.4 };
  if (diff === -2) return { damageDealt: 1.15, hitChance: 1, damageTaken: 0.68, xp: 0.35, drop: 0.55 };
  if (diff === -1) return { damageDealt: 1.05, hitChance: 1, damageTaken: 0.82, xp: 0.65, drop: 0.75 };
  if (diff === 0) return { damageDealt: 1, hitChance: 0.96, damageTaken: 1, xp: 1, drop: 1 };
  // Marcelo 2026-12-16: mob acima do nivel da XP integral (diff >= 0).
  // A parede de dano/acerto e a reducao de drop continuam; abaixo do
  // nivel a reducao de XP continua.
  if (diff === 1) return { damageDealt: 0.18, hitChance: 0.55, damageTaken: 1.9, xp: 1, drop: 0.35 };
  if (diff === 2) return { damageDealt: 0.07, hitChance: 0.35, damageTaken: 2.8, xp: 1, drop: 0.18 };
  if (diff === 3) return { damageDealt: 0.025, hitChance: 0.2, damageTaken: 4, xp: 1, drop: 0.08 };
  return { damageDealt: 0.01, hitChance: 0.12, damageTaken: 5.5, xp: 1, drop: 0.03 };
}
const ATTRS = ['forca', 'destreza', 'inteligencia', 'fe', 'devocao', 'defesa', 'vitalidade'];
const SLOTS = ['weapon', 'offhand', 'helmet', 'armor', 'gloves', 'boots', 'amulet', 'earring', 'ring', 'bracelet'];
// Slot visual separado dos 10 de combate: manto/coroa equipam e aparecem
// no personagem, mas nunca geram equipamento aleatorio nem dao status.
const VISUAL_SLOT = 'visual';
const EQUIPMENT_SLOTS = [...SLOTS, VISUAL_SLOT];
// visualType NUNCA vem do snapshot: campo forjado nao transforma coroa em
// manto. Deriva so do nome canonico (no reconcile, do nome do core registrado).
const visualTypeOf = item => /Manto do Último Guardião/.test(String(item?.name || '')) ? 'guardianMantle' : 'crown';
const isVisualItem = item => item?.kind === 'visual_boss';
const isGuardianMantle = item => isVisualItem(item) && visualTypeOf(item) === 'guardianMantle';
// Marcelo 2026-12-19: matar o Kaito conquista a fase, mas ela so abre
// quando ele liberar. earned (world.unlockedMap) e releasedCap sao
// separados: efetivo = min(conquistado, liberado). Padrao liberado = 1,
// entao producao com mapa 2 conquistado volta a travar sem apagar
// firstKill, tributo nem Mantos de outros jogadores.
const normalizeMapRelease = raw => ({
  cap: raw?.cap === 2 ? 2 : 1,
  epoch: Number.isInteger(raw?.epoch) && raw.epoch > 0 ? raw.epoch : 0,
  at: Number.isFinite(raw?.at) && raw.at > 0 ? raw.at : null,
  audit: (Array.isArray(raw?.audit) ? raw.audit : []).filter(e => e && typeof e === 'object')
    .slice(-50).map(e => ({ at: Number.isFinite(e.at) ? e.at : null, before: e.before === 2 ? 2 : 1,
      after: e.after === 2 ? 2 : 1, adminLogin: typeof e.adminLogin === 'string' ? e.adminLogin.slice(0, 80) : null,
      reason: typeof e.reason === 'string' ? e.reason.slice(0, 240) : null })),
});
const normalizeGuardianMantleRemoval = raw => raw && typeof raw === 'object' ? {
  login: typeof raw.login === 'string' ? raw.login.trim().toLowerCase().slice(0, 80) : null,
  at: Number.isFinite(raw.at) && raw.at > 0 ? raw.at : null,
  removedItemIds: [...new Set((Array.isArray(raw.removedItemIds) ? raw.removedItemIds : [])
    .filter(id => typeof id === 'string' && id.length <= 120))].slice(-100),
  removedCount: Number.isInteger(raw.removedCount) && raw.removedCount >= 0 ? raw.removedCount : 0,
} : null;
// Cosmetico desequipado nao ocupa capacidade fisica (mochila nem bau):
// toda conta de espaco usa linhas fisicas, sem visual.
const physicalCount = list => (list || []).filter(i => i && !isVisualItem(i)).length;
const SLOT_SOCKETS = { weapon: 3, offhand: 0, helmet: 1, armor: 2, gloves: 1, boots: 1, amulet: 1, earring: 1, ring: 1, bracelet: 1 }; // total 12
const GEM_DEFS = { Rubi: { stat: 'damage', base: 3 }, Safira: { stat: 'mana', base: 12 }, Esmeralda: { stat: 'hp', base: 28 }, 'Topázio': { stat: 'crit', base: 1.2 }, Ametista: { stat: 'main', base: 2 }, 'Ônix': { stat: 'defense', base: 2.5 }, Diamante: { stat: 'all', base: 1 } };
const GEM_TYPES = Object.keys(GEM_DEFS);
const RARITIES = { common: 1, uncommon: 1.3, rare: 1.75, epic: 2.3, legendary: 3.1, mythic: 4.2 };
const RARITY_ORDER = { common: 0, uncommon: 1, rare: 2, epic: 3, legendary: 4, mythic: 5 };
// Marcelo 2026-12-17 (correcao): XP so anel/amuleto/capa (slot bracelet);
// Vida so armadura/elmo/escudo (offhand); Defesa so armadura/escudo/botas/
// luvas; Todos os atributos so anel/amuleto lendario+. Chance/linhas por
// raridade; perfeito sempre 5 linhas do melhor status do slot. Linhas podem
// repetir o mesmo status e somam. Gema encaixada fortalece cada linha em
// 10% relativo. Tetos do personagem: XP/Vida/Defesa 15%, Todos atributos 10%.
const EXTRA_STAT_DEFS = { xp:{label:'XP',cap:15}, hp:{label:'Vida máxima',cap:15}, defense:{label:'Defesa',cap:15}, allAttrs:{label:'Todos os atributos',cap:10} };
const EXTRA_STAT_RARITY = { common:{chance:.10,lines:1,min:.5,max:1}, uncommon:{chance:.15,lines:1,min:1,max:2}, rare:{chance:.25,lines:2,min:1.5,max:3}, epic:{chance:.50,lines:3,min:2,max:4}, legendary:{chance:.75,lines:4,min:3,max:5}, mythic:{chance:1,lines:5,min:4,max:5} };
function extraStatPool(slot, rarity){
 const legendaryPlus = rarity === 'legendary' || rarity === 'mythic';
 return { weapon:[], offhand:['hp','defense'], helmet:['hp'], armor:['hp','defense'], gloves:['defense'], boots:['defense'], amulet:legendaryPlus?['xp','allAttrs']:['xp'], earring:[], ring:legendaryPlus?['xp','allAttrs']:['xp'], bracelet:['xp'] }[slot] || [];
}
function extraStatBestForSlot(slot, rarity){
 const pool = extraStatPool(slot, rarity); if (!pool.length) return null;
 return { offhand:'defense', helmet:'hp', armor:'hp', gloves:'defense', boots:'defense', amulet:pool.includes('allAttrs')?'allAttrs':'xp', ring:pool.includes('allAttrs')?'allAttrs':'xp', bracelet:'xp' }[slot] || pool[0];
}
function normalizeExtraStats(raw, rarity, perfect=false, slot=null){
 const rule=EXTRA_STAT_RARITY[rarity]||EXTRA_STAT_RARITY.common, pool=extraStatPool(slot,rarity), maxLines=perfect?5:rule.lines, out=[];
 for(const e of Array.isArray(raw)?raw:[]){ if(!isObj(e)||!pool.includes(e.stat))continue; const pct=Math.round(clamp(num(e.pct),0,Math.min(5,rule.max))*10)/10; if(pct<=0)continue; out.push({stat:e.stat,pct}); if(out.length>=maxLines)break; }
 return out;
}
function rollExtraStats(slot,rarity,perfect,rng){
 const rule=EXTRA_STAT_RARITY[rarity]||EXTRA_STAT_RARITY.common, pool=extraStatPool(slot,rarity);
 if(!pool.length)return [];
 if(!perfect&&rng()>=rule.chance)return [];
 const lines=perfect?5:rule.lines, best=perfect?extraStatBestForSlot(slot,rarity):null, out=[];
 for(let i=0;i<lines;i++){ const stat=best||pool[Math.floor(rng()*pool.length)]; out.push({stat,pct:Math.round((rule.min+rng()*(rule.max-rule.min))*10)/10}); }
 return out;
}
const itemExtraStats=item=>{ const filled=(item.sockets||[]).filter(Boolean).length, mult=1+filled*.10, out={xp:0,hp:0,defense:0,allAttrs:0}; for(const e of normalizeExtraStats(item.extraStats,item.rarity,item.perfect,item.slot))out[e.stat]+=e.pct*mult; return out; };
function characterExtraStats(char){ const raw={xp:0,hp:0,defense:0,allAttrs:0}; for(const [slot,item] of Object.entries(char.equipment||{})) if(item&&slot!==VISUAL_SLOT&&!isVisualItem(item)){const e=itemExtraStats({...item,slot:item.slot||slot}); for(const k in raw)raw[k]+=e[k];} const out={}; for(const k in raw)out[k]=Math.min(EXTRA_STAT_DEFS[k].cap,Math.round(raw[k]*10)/10); out.raw=Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,Math.round(v*10)/10])); return out; }
const ITEM_KINDS = new Set(['equipment', 'material_tear', 'material_sun', 'gem', 'reset', 'chest_expansion', 'pet_inventory_expansion', 'character_slot', 'elixir_damage', 'food', 'pliers', 'visual_boss', 'potion_hp', 'potion_mp']);
const STACKABLE_KINDS = new Set(['material_tear', 'material_sun', 'gem', 'reset', 'chest_expansion', 'pet_inventory_expansion', 'character_slot', 'elixir_damage', 'food', 'pliers', 'potion_hp', 'potion_mp']);
const PET_KEYS = new Set();
for (const b of BIOMES) if (!b.bossBiome) for (const t of b.types) PET_KEYS.add(b.id + '_' + t); // 15, so mob comum; Terras do Calice so tem Kaito, sem pet
const PET_CATALOG = BIOMES.filter(b => !b.bossBiome).flatMap(b => b.types.map(mobType => ({
  key: b.id + '_' + mobType, name: b.names?.[mobType] || mobType,
  biomeId: b.id, biomeName: b.name, mobType,
})));
const PET_CATALOG_BY_KEY = new Map(PET_CATALOG.map(pet => [pet.key, pet]));
const GUILD_EMBLEMS = new Set(['shield', 'sword', 'leaf', 'flame', 'moon', 'crown']);
// Vendedor em Glorys (Marcelo, 2026-12-16): NAO ha troca item por item.
// Quem anuncia escolhe o preco em Glorys (inteiro positivo). Na venda o
// comprador paga o preco cheio e o vendedor recebe o preco menos a taxa de
// 3%, que some. Arredondamento: taxa = max(1, floor(preco * 3 / 100)), liquido =
// preco - taxa. Ex.: 10 -> taxa 1, recebe 9; 100 -> taxa 3, recebe 97;
// 34 -> taxa 1, recebe 33; 1 -> taxa 1, recebe 0 (minimo de 1 Glory).
const MARKET_FEE_PERCENT = 3;
const MARKET_MAX_PRICE_GLORYS = 1_000_000_000;
const validGlorysPrice = v => Number.isInteger(v) && v > 0 && v <= MARKET_MAX_PRICE_GLORYS;
const marketFeeGlorys = price => Math.max(1, Math.floor(price * MARKET_FEE_PERCENT / 100));
const marketSellerNetGlorys = price => price - marketFeeGlorys(price);
// Saldo Glorys autoritativo fica em account.server.glorys (fora do perfil
// que o cliente sincroniza: snapshot nunca forja saldo). Conta nova e conta
// antiga sem o campo comecam em 0; nenhum credito inicial e criado aqui.
// glorys e o disponivel (compra no Vendedor e novo pedido usam so ele).
// glorysHeld e a reserva de retirada pendente/aprovada: continua sendo do
// jogador, mas nao compra nem entra em outro pedido ate a resolucao.
const normalizeGlorysBalance = v => Number.isInteger(v) && v > 0 ? Math.min(v, Number.MAX_SAFE_INTEGER) : 0;
function gloryBalanceOf(account) {
  if (!account) return 0;
  if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, glorysHeld: 0 };
  account.server.glorys = normalizeGlorysBalance(account.server.glorys);
  account.server.glorysHeld = normalizeGlorysBalance(account.server.glorysHeld);
  return account.server.glorys;
}
function gloryHeldOf(account) {
  if (!account) return 0;
  gloryBalanceOf(account);
  return account.server.glorysHeld;
}
// Compra de Glorys (Marcelo, 2026-12-16): taxa fixa US$ 1 = 500 Glorys,
// sem pacotes, sem promocao, sem desconto. Jogador digita o valor em
// dolar; o servidor valida em centavos inteiros (minimo US$ 1,00, teto
// provisorio antiabuso de US$ 1.000 por pedido, pendente de confirmacao
// do Marcelo) e Glorys = centavos x 5, sempre inteiro. Preco em BRL =
// USD x PTAX de venda do Banco Central + spread de 2,5%, cotacao travada
// no pedido por 10 minutos. Neste item NAO ha gateway nem creditacao:
// pedido nasce pending_payment e nenhum saldo muda. Pix via Mercado
// Pago Checkout Transparente (so Pix, sem cartao) e creditacao apos
// pagamento confirmado por webhook validado sao o item seguinte: sem
// as variaveis de ambiente do servidor o Pix fica desligado com aviso
// honesto e o jogo continua igual. Segredo nunca vai para cliente,
// log, documento ou resposta.
const GLORYS_PER_USD = 500;
const GLORYS_BUY_MIN_USD_CENTS = 100;
const GLORYS_BUY_MAX_USD_CENTS = 100_000; // US$ 1.000: trava provisoria
const GLORYS_BUY_SPREAD_PERCENT = 2.5;
const GLORYS_ORDER_TTL_MS = 10 * 60 * 1000;
const PTAX_CACHE_MS = 5 * 60 * 1000;
const PTAX_FALLBACK_MAX_MS = 24 * 60 * 60 * 1000;
const PTAX_SOURCE = 'Banco Central do Brasil, PTAX (Olinda), cotacao de venda';
const glorysForUsdCents = usdCents => usdCents * (GLORYS_PER_USD / 100); // centavos x 5
// BRL em centavos com aritmetica inteira (BigInt): usdCents x PTAX x
// 1,025, arredondado meio para cima. PTAX entra em micro (6 casas).
function brlCentsForGlorysOrder(usdCents, ptaxSellRate) {
  const ptaxMicro = BigInt(Math.round(ptaxSellRate * 1_000_000));
  const num = BigInt(usdCents) * ptaxMicro * 1025n;
  const den = 1_000_000_000n;
  return Number((num + den / 2n) / den);
}
const glorysFinalRate = ptaxSellRate => Math.round(ptaxSellRate * (1 + GLORYS_BUY_SPREAD_PERCENT / 100) * 1_000_000) / 1_000_000;
function validateGlorysBuyUsdCents(v) {
  if (!Number.isInteger(v))
    return { ok: false, status: 400, code: 'invalid_usd_amount', reason: 'Informe o valor em dólar com até duas casas, por exemplo US$ 1,50.' };
  if (v < GLORYS_BUY_MIN_USD_CENTS)
    return { ok: false, status: 400, code: 'usd_below_minimum', reason: 'Valor mínimo de compra: US$ 1,00 (500 Glorys).' };
  if (v > GLORYS_BUY_MAX_USD_CENTS)
    return { ok: false, status: 400, code: 'usd_above_maximum', reason: 'Valor máximo por pedido: US$ 1.000,00. Faça pedidos separados se precisar de mais.' };
  return { ok: true, usdCents: v };
}
const validGlorysIdempotencyKey = v => typeof v === 'string' && /^[A-Za-z0-9][A-Za-z0-9._:-]{7,79}$/.test(v);
const GLORYS_ORDER_STATUSES = new Set(['pending_payment', 'expired', 'paid', 'manual_review']);
const MP_PAYMENT_STATUSES = new Set(['pending', 'approved', 'authorized', 'in_process', 'in_mediation',
  'rejected', 'cancelled', 'refunded', 'charged_back']);
const MP_TERMINAL_PAYMENT_STATUSES = new Set(['rejected', 'cancelled']);
const cleanPaymentId = v => {
  const text = typeof v === 'number' && Number.isFinite(v) ? String(Math.trunc(v)) : String(v ?? '').trim();
  return /^[A-Za-z0-9][A-Za-z0-9._:-]{0,79}$/.test(text) ? text : null;
};
const cleanPixQrCode = v => typeof v === 'string' && v.length >= 20 && v.length <= 2000 &&
  !/[<>\u0000-\u001f]/.test(v) ? v.trim() : null;
const cleanPixQrBase64 = v => typeof v === 'string' && v.length >= 100 && v.length <= 200000 &&
  /^[A-Za-z0-9+/=\s]+$/.test(v) ? v.replace(/\s/g, '') : null;
function normalizeManualReview(raw) {
  if (!isObj(raw)) return null;
  const reason = clean(raw.reason, 60);
  if (!reason) return null;
  return { reason, at: Number.isFinite(raw.at) ? raw.at : null,
    paymentId: cleanPaymentId(raw.paymentId),
    paymentStatus: MP_PAYMENT_STATUSES.has(raw.paymentStatus) ? raw.paymentStatus : null,
    amountBrlCents: Number.isInteger(raw.amountBrlCents) ? raw.amountBrlCents : null,
    expectedBrlCents: Number.isInteger(raw.expectedBrlCents) ? raw.expectedBrlCents : null,
    approvedAt: Number.isFinite(raw.approvedAt) ? raw.approvedAt : null };
}
// Normalize tolerante do pedido gravado (mesmo cuidado do eligibility):
// pedido invalido sai sem derrubar o store; campo conhecido sobrevive,
// nenhum dado pessoal entra (sem CPF, email nem login no pedido).
function normalizeGlorysOrder(raw, key) {
  if (!isObj(raw)) return null;
  const id = isSafeId(raw.id) ? raw.id : (isSafeId(key) ? key : null);
  if (!id) return null;
  if (typeof raw.accountKey !== 'string' || !raw.accountKey) return null;
  const usd = validateGlorysBuyUsdCents(raw.usdCents);
  if (!usd.ok) return null;
  const ptaxSellRate = Number(raw.ptaxSellRate);
  if (!Number.isFinite(ptaxSellRate) || ptaxSellRate <= 0.1 || ptaxSellRate > 100) return null;
  const createdAt = Number.isFinite(raw.createdAt) ? raw.createdAt : null;
  const expiresAt = Number.isFinite(raw.expiresAt) ? raw.expiresAt : null;
  if (!createdAt || !expiresAt || expiresAt <= createdAt) return null;
  const brlCents = Number.isInteger(raw.brlCents) && raw.brlCents > 0
    ? raw.brlCents : brlCentsForGlorysOrder(usd.usdCents, ptaxSellRate);
  return {
    id, accountKey: raw.accountKey,
    accountId: typeof raw.accountId === 'string' ? raw.accountId : null,
    idempotencyKey: validGlorysIdempotencyKey(raw.idempotencyKey) ? raw.idempotencyKey : null,
    status: GLORYS_ORDER_STATUSES.has(raw.status) ? raw.status : 'pending_payment',
    usdCents: usd.usdCents, glorys: glorysForUsdCents(usd.usdCents), brlCents,
    ptaxSellRate, spreadPercent: GLORYS_BUY_SPREAD_PERCENT,
    finalRate: Number.isFinite(raw.finalRate) && raw.finalRate > 0 ? raw.finalRate : glorysFinalRate(ptaxSellRate),
    quoteSource: typeof raw.quoteSource === 'string' && raw.quoteSource ? clean(raw.quoteSource, 120) : PTAX_SOURCE,
    quoteAt: typeof raw.quoteAt === 'string' ? clean(raw.quoteAt, 40) : null,
    quoteFetchedAt: typeof raw.quoteFetchedAt === 'string' ? clean(raw.quoteFetchedAt, 40) : null,
    quoteStaleFallback: raw.quoteStaleFallback === true,
    createdAt, expiresAt,
    updatedAt: Number.isFinite(raw.updatedAt) ? raw.updatedAt : createdAt,
    paymentProvider: raw.paymentProvider === 'mercado_pago' ? 'mercado_pago' : null,
    paymentId: cleanPaymentId(raw.paymentId),
    previousPaymentIds: Array.isArray(raw.previousPaymentIds)
      ? [...new Set(raw.previousPaymentIds.map(cleanPaymentId).filter(Boolean))].slice(-5) : [],
    paymentStatus: MP_PAYMENT_STATUSES.has(raw.paymentStatus) ? raw.paymentStatus : null,
    paymentStatusDetail: typeof raw.paymentStatusDetail === 'string' ? clean(raw.paymentStatusDetail, 80) : null,
    paymentAttempt: Number.isInteger(raw.paymentAttempt) && raw.paymentAttempt >= 1 && raw.paymentAttempt <= 20
      ? raw.paymentAttempt : 1,
    pixQrCode: cleanPixQrCode(raw.pixQrCode),
    pixQrCodeBase64: cleanPixQrBase64(raw.pixQrCodeBase64),
    pixError: typeof raw.pixError === 'string' && raw.pixError ? clean(raw.pixError, 200) : null,
    pixErrorAt: Number.isFinite(raw.pixErrorAt) ? raw.pixErrorAt : null,
    paidAt: Number.isFinite(raw.paidAt) ? raw.paidAt : null,
    manualReview: normalizeManualReview(raw.manualReview),
  };
}
const normalizeGlorysOrders = raw => {
  const out = {};
  if (!isObj(raw)) return out;
  for (const [key, value] of Object.entries(raw)) {
    const order = normalizeGlorysOrder(value, key);
    if (order && !out[order.id]) out[order.id] = order;
  }
  return out;
};
// Estado efetivo: pendente vencido e expirado, nao credita, nao reserva
// saldo e nao vira compra.
const glorysOrderStatusAt = (order, now = Date.now()) =>
  order.status === 'pending_payment' && order.expiresAt <= now ? 'expired' : order.status;
// Visao do dono: sem accountKey, accountId nem chave de idempotencia.
// QR e copia e cola so para o dono e so enquanto o pedido esta pendente
// e dentro da validade: pedido pago, expirado ou em revisao nao mostra
// Pix pagavel de novo.
const glorysOrderPublic = (order, now = Date.now()) => {
  const status = glorysOrderStatusAt(order, now);
  const pixAvailable = status === 'pending_payment' && !!order.pixQrCode &&
    !MP_TERMINAL_PAYMENT_STATUSES.has(order.paymentStatus);
  return {
    id: order.id, status,
    usdCents: order.usdCents, glorys: order.glorys, brlCents: order.brlCents,
    ptaxSellRate: order.ptaxSellRate, spreadPercent: order.spreadPercent,
    finalRate: order.finalRate, quoteSource: order.quoteSource,
    quoteAt: order.quoteAt, quoteFetchedAt: order.quoteFetchedAt,
    quoteStaleFallback: !!order.quoteStaleFallback,
    createdAt: order.createdAt, expiresAt: order.expiresAt,
    pixAvailable,
    paymentStatus: order.paymentStatus || null,
    pixError: status === 'pending_payment' ? (order.pixError || null) : null,
    paidAt: order.paidAt || null,
    manualReview: status === 'manual_review' || order.manualReview
      ? { reason: order.manualReview?.reason || 'manual_review' } : null,
    ...(pixAvailable ? { pix: { qrCode: order.pixQrCode,
      qrCodeBase64: order.pixQrCodeBase64 || null,
      paymentStatus: order.paymentStatus || 'pending' } } : {}),
  };
};
// Retirada de Glorys (Marcelo, 2026-12-16): minimo 10.000, SEM TAXA,
// pedido registrado para pagamento manual posterior via Pix, sem
// pagamento automatico. Conversao corrigida por Marcelo em 2026-12-16:
// 500 Glorys = US$ 1, a mesma da compra, sem spread. O valor em BRL usa
// a PTAX de venda do momento do pedido e fica FIXADO no pedido e no
// dashboard para o Pix manual; cotacao posterior nao muda o pedido.
// Minimo de 10.000 Glorys = US$ 20,00 x PTAX do pedido.
// Expiracao de 7 dias e proposta registrada para confirmacao. Destino Pix
// usa o CPF ja salvo na conta (o pedido guarda so a mascara da epoca e o
// dashboard confere a mascara contra a conta antes de pagar). Conta
// bancaria guarda banco/agencia/conta completos so no store, para o
// pagamento manual; resposta ao dono e a qualquer jogador so mascarado.
const GLORYS_WITHDRAWAL_MIN = 10_000;
const GLORYS_WITHDRAWAL_PER_USD = GLORYS_PER_USD; // 500, sem taxa
const GLORYS_WITHDRAWAL_FEE_PERCENT = 0;
const glorysWithdrawalUsdCents = glorys => Math.floor(glorys * 100 / GLORYS_WITHDRAWAL_PER_USD);
// BRL fixo em centavos, aritmetica inteira: glorys / 500 x PTAX x 100
// = glorys x PTAX / 5, meio para cima. Sem spread e sem taxa.
function brlCentsForWithdrawal(glorys, ptaxSellRate) {
  const ptaxMicro = BigInt(Math.round(ptaxSellRate * 1_000_000));
  const num = BigInt(glorys) * ptaxMicro;
  const den = 5_000_000n;
  return Number((num + den / 2n) / den);
}
const validPtaxRate = v => Number.isFinite(v) && v > 0.1 && v <= 100;
// Conversao gravada no pedido. Com cotacao: valor BRL fixado. Sem
// cotacao (pedido antigo, anterior a esta regra): brlCents null e
// status quote_pending, nunca um valor inventado ou recalculado depois.
function glorysWithdrawalConversion(glorys, quote = null, fixedAtMs = null) {
  const base = { glorysPerUsd: GLORYS_WITHDRAWAL_PER_USD,
    feePercent: GLORYS_WITHDRAWAL_FEE_PERCENT,
    usdCents: glorysWithdrawalUsdCents(glorys) };
  if (!quote || !validPtaxRate(Number(quote.sellRate)))
    return { status: 'quote_pending', ...base, brlCents: null,
      ptaxSellRate: null, quoteSource: null, quoteAt: null,
      quoteFetchedAt: null, quoteStaleFallback: false, fixedAt: null };
  return { status: 'decided', ...base,
    brlCents: brlCentsForWithdrawal(glorys, Number(quote.sellRate)),
    ptaxSellRate: Number(quote.sellRate),
    quoteSource: typeof quote.source === 'string' && quote.source ? clean(quote.source, 120) : PTAX_SOURCE,
    quoteAt: typeof quote.quotedAt === 'string' ? clean(quote.quotedAt, 40) : null,
    quoteFetchedAt: Number.isFinite(quote.fetchedAtMs) ? new Date(quote.fetchedAtMs).toISOString() : null,
    quoteStaleFallback: !!quote.staleFallback,
    fixedAt: Number.isFinite(fixedAtMs) ? new Date(fixedAtMs).toISOString() : null };
}
// Normaliza a conversao ja gravada sem recalcular: BRL fixado no pedido
// sobrevive a restart, merge e mudanca posterior da PTAX.
function normalizeWithdrawalConversion(raw, glorys) {
  const base = glorysWithdrawalConversion(glorys);
  if (!isObj(raw) || !Number.isInteger(raw.brlCents) || raw.brlCents < 0) return base;
  return { ...base, status: 'decided', brlCents: raw.brlCents,
    ptaxSellRate: validPtaxRate(Number(raw.ptaxSellRate)) ? Number(raw.ptaxSellRate) : null,
    quoteSource: typeof raw.quoteSource === 'string' && raw.quoteSource ? clean(raw.quoteSource, 120) : null,
    quoteAt: typeof raw.quoteAt === 'string' && raw.quoteAt ? clean(raw.quoteAt, 40) : null,
    quoteFetchedAt: typeof raw.quoteFetchedAt === 'string' && raw.quoteFetchedAt ? clean(raw.quoteFetchedAt, 40) : null,
    quoteStaleFallback: !!raw.quoteStaleFallback,
    fixedAt: typeof raw.fixedAt === 'string' && raw.fixedAt ? clean(raw.fixedAt, 40) : null };
}
const formatBrlCents = cents => 'R$ ' + (cents / 100).toFixed(2).replace('.', ',');
const GLORYS_WITHDRAWAL_TTL_MS = 7 * 24 * 60 * 60 * 1000; // proposta
const GLORYS_WITHDRAWAL_STATUSES = new Set(['pending', 'approved', 'paid', 'rejected', 'cancelled', 'expired']);
const maskBankPart = v => '***' + String(v || '').replace(/[^0-9A-Za-z]/g, '').slice(-2);
const validBankPart = (v, max) => typeof v === 'string' && new RegExp('^[0-9][0-9-]{0,' + (max - 1) + '}$').test(v.trim());
function withdrawalDestinationMasked(priv) {
  if (!isObj(priv)) return null;
  if (priv.type === 'pix_cpf' && typeof priv.cpfMasked === 'string' && CPF_MASK_RE.test(priv.cpfMasked))
    return { type: 'pix_cpf', cpfMasked: priv.cpfMasked };
  if (priv.type === 'bank' && typeof priv.bank === 'string' && priv.bank &&
      typeof priv.agency === 'string' && typeof priv.account === 'string' &&
      typeof priv.holderCpfMasked === 'string' && CPF_MASK_RE.test(priv.holderCpfMasked))
    return { type: 'bank', bank: clean(priv.bank, 80),
      accountType: priv.accountType === 'savings' ? 'savings' : 'checking',
      agencyMasked: maskBankPart(priv.agency), accountMasked: maskBankPart(priv.account),
      holderCpfMasked: priv.holderCpfMasked };
  return null;
}
function normalizeWithdrawalDestinationPrivate(raw) {
  if (!isObj(raw)) return null;
  if (raw.type === 'pix_cpf')
    return typeof raw.cpfMasked === 'string' && CPF_MASK_RE.test(raw.cpfMasked)
      ? { type: 'pix_cpf', cpfMasked: raw.cpfMasked } : null;
  if (raw.type === 'bank') {
    const bank = clean(raw.bank, 80);
    if (bank.length < 2 || !validBankPart(raw.agency, 20) || !validBankPart(raw.account, 30) ||
        typeof raw.holderCpfMasked !== 'string' || !CPF_MASK_RE.test(raw.holderCpfMasked)) return null;
    return { type: 'bank', bank, agency: raw.agency.trim(), account: raw.account.trim(),
      accountType: raw.accountType === 'savings' ? 'savings' : 'checking',
      holderCpfMasked: raw.holderCpfMasked };
  }
  return null;
}
function normalizeWithdrawalDestinationMasked(raw, priv) {
  const derived = withdrawalDestinationMasked(priv);
  if (derived) return derived;
  if (!isObj(raw)) return null;
  const maskRe = /^\*\*\*[0-9A-Za-z]{0,2}$/;
  if (raw.type === 'pix_cpf' && typeof raw.cpfMasked === 'string' && CPF_MASK_RE.test(raw.cpfMasked))
    return { type: 'pix_cpf', cpfMasked: raw.cpfMasked };
  if (raw.type === 'bank' && typeof raw.bank === 'string' && clean(raw.bank, 80).length >= 2 &&
      maskRe.test(raw.agencyMasked || '') && maskRe.test(raw.accountMasked || '') &&
      typeof raw.holderCpfMasked === 'string' && CPF_MASK_RE.test(raw.holderCpfMasked))
    return { type: 'bank', bank: clean(raw.bank, 80),
      accountType: raw.accountType === 'savings' ? 'savings' : 'checking',
      agencyMasked: raw.agencyMasked, accountMasked: raw.accountMasked,
      holderCpfMasked: raw.holderCpfMasked };
  return null;
}
function normalizeGlorysWithdrawal(raw, key) {
  if (!isObj(raw)) return null;
  const id = isSafeId(raw.id) ? raw.id : (isSafeId(key) ? key : null);
  if (!id || typeof raw.accountKey !== 'string' || !raw.accountKey) return null;
  if (!Number.isInteger(raw.glorys) || raw.glorys < GLORYS_WITHDRAWAL_MIN ||
      raw.glorys > Number.MAX_SAFE_INTEGER) return null;
  const createdAt = Number.isFinite(raw.createdAt) ? raw.createdAt : null;
  const expiresAt = Number.isFinite(raw.expiresAt) ? raw.expiresAt : null;
  if (!createdAt || !expiresAt || expiresAt <= createdAt) return null;
  const status = GLORYS_WITHDRAWAL_STATUSES.has(raw.status) ? raw.status : 'pending';
  const destinationPrivate = normalizeWithdrawalDestinationPrivate(raw.destinationPrivate);
  const destinationMasked = normalizeWithdrawalDestinationMasked(raw.destinationMasked, destinationPrivate);
  if (!destinationMasked) return null;
  const conversion = normalizeWithdrawalConversion(raw.conversion, raw.glorys);
  const history = (Array.isArray(raw.history) ? raw.history : []).filter(isObj).slice(-20).map(e => ({
    at: Number.isFinite(e.at) ? e.at : createdAt,
    status: GLORYS_WITHDRAWAL_STATUSES.has(e.status) ? e.status : status,
    reason: typeof e.reason === 'string' ? clean(e.reason, 60) : null,
    ...(typeof e.cpfMaskedBefore === 'string' && CPF_MASK_RE.test(e.cpfMaskedBefore) ? { cpfMaskedBefore: e.cpfMaskedBefore } : {}),
    ...(typeof e.cpfMaskedAfter === 'string' && CPF_MASK_RE.test(e.cpfMaskedAfter) ? { cpfMaskedAfter: e.cpfMaskedAfter } : {}),
  }));
  return {
    id, accountKey: raw.accountKey,
    accountId: typeof raw.accountId === 'string' ? raw.accountId : null,
    idempotencyKey: validGlorysIdempotencyKey(raw.idempotencyKey) ? raw.idempotencyKey : null,
    status, glorys: raw.glorys,
    destinationPrivate, destinationMasked, conversion,
    holdState: ['held', 'released', 'paid'].includes(raw.holdState) ? raw.holdState
      : status === 'paid' ? 'paid'
      : ['rejected', 'cancelled', 'expired'].includes(status) ? 'released' : 'held',
    createdAt, expiresAt,
    updatedAt: Number.isFinite(raw.updatedAt) ? raw.updatedAt : createdAt,
    settledAt: Number.isFinite(raw.settledAt) ? raw.settledAt : null,
    paymentReference: typeof raw.paymentReference === 'string' && raw.paymentReference
      ? clean(raw.paymentReference, 120) : null,
    history,
  };
}
const normalizeGlorysWithdrawals = raw => {
  const out = {};
  if (!isObj(raw)) return out;
  for (const [key, value] of Object.entries(raw)) {
    const order = normalizeGlorysWithdrawal(value, key);
    if (order && !out[order.id]) out[order.id] = order;
  }
  return out;
};
// Visao do dono: destino so mascarado, sem accountKey/accountId, sem chave
// de idempotencia. Conversao gravada no pedido: 500 Glorys = US$ 1, sem
// taxa, BRL fixado pela PTAX do momento do pedido.
const glorysWithdrawalPublic = order => ({
  id: order.id, status: order.status, glorys: order.glorys,
  destination: clone(order.destinationMasked),
  conversion: normalizeWithdrawalConversion(order.conversion, order.glorys),
  manualPayment: true, finalAmountConfirmedBeforePayment: false,
  createdAt: order.createdAt, expiresAt: order.expiresAt,
  updatedAt: order.updatedAt, settledAt: order.settledAt || null,
});
function validateGlorysWithdrawalAmount(v) {
  if (!Number.isInteger(v))
    return { ok: false, status: 400, code: 'invalid_withdrawal_amount', reason: 'Informe a quantidade de Glorys em número inteiro.' };
  if (v < GLORYS_WITHDRAWAL_MIN)
    return { ok: false, status: 400, code: 'withdrawal_below_minimum', reason: 'Retirada mínima: 10.000 Glorys.' };
  return { ok: true, glorys: v };
}
// Destino sempre do mesmo CPF do cadastro. Pix nao pede CPF de novo: usa o
// salvo e so confirma a mascara. Se o cliente mandar outro CPF, recusa.
// Banco pede o CPF do titular so para conferir; o completo nao fica no
// pedido, fica so a mascara. Agencia/conta completas ficam no store para
// o pagamento manual do dashboard, nunca em resposta.
function validateWithdrawalDestination(account, raw) {
  const cpf = storedCpfOf(account);
  if (!cpf) return { ok: false, status: 403, code: 'account_completion_required', reason: 'Complete seu cadastro para pedir retirada.' };
  if (!isObj(raw)) return { ok: false, status: 400, code: 'invalid_destination', reason: 'Escolha Pix pelo CPF cadastrado ou conta bancária do mesmo CPF.' };
  const sentCpf = raw.cpf ?? raw.holderCpf ?? raw.pixKey;
  if (raw.type === 'pix_cpf') {
    if (sentCpf !== undefined && sentCpf !== null && String(sentCpf).trim() !== '') {
      const v = validateCpf(sentCpf);
      if (!v.ok || v.cpf !== cpf)
        return { ok: false, status: 400, code: 'destination_cpf_mismatch', reason: 'O Pix da retirada usa o CPF do cadastro. Destino de outro CPF não é aceito.' };
    }
    const destinationPrivate = { type: 'pix_cpf', cpfMasked: maskCpf(cpf) };
    return { ok: true, destinationPrivate, destinationMasked: withdrawalDestinationMasked(destinationPrivate) };
  }
  if (raw.type === 'bank') {
    const bank = clean(raw.bank, 80);
    if (bank.length < 2 || !validBankPart(raw.agency, 20) || !validBankPart(raw.account, 30))
      return { ok: false, status: 400, code: 'invalid_destination', reason: 'Informe banco, agência e conta com números e hífen.' };
    const holder = validateCpf(sentCpf);
    if (!holder.ok || holder.cpf !== cpf)
      return { ok: false, status: 400, code: 'destination_cpf_mismatch', reason: 'A conta precisa ser do mesmo CPF do cadastro. Confira o CPF do titular.' };
    const destinationPrivate = { type: 'bank', bank, agency: raw.agency.trim(), account: raw.account.trim(),
      accountType: raw.accountType === 'savings' ? 'savings' : 'checking', holderCpfMasked: maskCpf(cpf) };
    return { ok: true, destinationPrivate, destinationMasked: withdrawalDestinationMasked(destinationPrivate) };
  }
  return { ok: false, status: 400, code: 'invalid_destination', reason: 'Escolha Pix pelo CPF cadastrado ou conta bancária do mesmo CPF.' };
}
// Invariante da reserva na carga e no merge: glorysHeld de cada conta e a
// soma dos pedidos ativos dela. Excesso volta ao disponivel (pedido sumiu
// num rollback, reserva nao fica presa), falta debita do disponivel (pedido
// existe, reserva nao some). Pendente vencido expira devolvendo uma vez so.
function reconcileGlorysWithdrawalReserves(s, now = Date.now()) {
  if (!isObj(s.glorysWithdrawals)) s.glorysWithdrawals = {};
  const expiredNow = [];
  for (const order of Object.values(s.glorysWithdrawals)) {
    if (order.status === 'pending' && order.expiresAt <= now) {
      order.status = 'expired'; order.holdState = 'released';
      order.updatedAt = now; order.settledAt = now;
      order.history = [...(order.history || []), { at: now, status: 'expired', reason: 'expired' }].slice(-20);
      expiredNow.push(order);
    }
  }
  for (const [accountKey, account] of Object.entries(s.accounts || {})) {
    const active = Object.values(s.glorysWithdrawals)
      .filter(o => o.accountKey === accountKey && (o.status === 'pending' || o.status === 'approved'))
      .reduce((sum, o) => sum + o.glorys, 0);
    const held = gloryHeldOf(account);
    if (held > active) account.server.glorys = gloryBalanceOf(account) + (held - active);
    else if (held < active) account.server.glorys = Math.max(0, gloryBalanceOf(account) - (active - held));
    account.server.glorysHeld = active;
  }
  // Expiracao na carga/merge tambem entra na trilha, uma vez so pelo id
  // deterministico. Sem livro ainda (base antiga), a baseline nasce depois
  // ja com a circulacao certa e nada do passado e inventado.
  if (isObj(s.glorysLedger) && s.glorysLedger.baseline) {
    for (const order of expiredNow) {
      const account = s.accounts?.[order.accountKey];
      if (!account) continue;
      recordGlorysMovement(s, { id: order.id + ':release', type: 'withdrawal_release',
        accountKey: order.accountKey, account, amount: 0,
        availableDelta: order.glorys, heldDelta: -order.glorys,
        reason: 'expired', reference: order.id, source: 'withdrawal', at: now });
    }
  }
}
// ---------- Livro razao de Glorys e reconciliacao (dashboard) ----------
// Contadores acumulados e movimentos nunca sao cortados (as listas de
// transacoes/creditos do mercado tem teto de 10.000 e nao servem para
// reconciliar). Circulacao = disponivel + reservado de todas as contas.
// Esperado = baseline + creditado manual + comprado creditado - taxas
// queimadas - retiradas pagas. Diferenca diferente de zero e alerta de
// duplicacao ou sumico. Reserva e devolucao nao mudam a circulacao.
// Baseline honesta: ao ligar numa base existente, grava a circulacao de
// abertura e o total por conta naquele momento, sem inventar origem do
// passado. A divergencia por conta compara o total atual com baseline da
// conta mais os movimentos dela, entao o alerta aponta conta, dia e trilha.
const GLORYS_LEDGER_TYPES = new Set(['manual_credit', 'purchase_credit', 'market_purchase',
  'market_sale', 'market_fee', 'npc_potion_sale', 'withdrawal_hold', 'withdrawal_release', 'withdrawal_paid', 'account_deleted']);
const glorysLedgerDay = at => new Date(at).toLocaleDateString('en-CA', { timeZone: 'America/Sao_Paulo' });
const emptyGlorysCounters = () => ({ manualCredited: 0, purchasedCredited: 0, feesBurned: 0, systemRevenue: 0, withdrawalsPaid: 0, accountDeletedBurned: 0 });
// Marcelo 17:03: Vendedor NPC vende pocao do estoque do sistema p/ inicio
// de jogo. HP 3 Glorys, mana 4. Receita do sistema separada da taxa player.
const NPC_POTION_PRICES = { potHp: 3, potMp: 4 };
function glorysCirculationOf(s) {
  let available = 0, held = 0;
  for (const account of Object.values(s.accounts || {})) {
    available += gloryBalanceOf(account); held += gloryHeldOf(account);
  }
  return { available, held, circulation: available + held };
}
function recomputeGlorysCounters(ledger) {
  const counters = emptyGlorysCounters();
  for (const m of ledger.movements || []) {
    if (m.type === 'manual_credit') counters.manualCredited += m.amount;
    else if (m.type === 'purchase_credit') counters.purchasedCredited += m.amount;
    else if (m.type === 'market_fee') counters.feesBurned += Math.abs(m.amount);
    else if (m.type === 'npc_potion_sale') counters.systemRevenue += Math.abs(m.amount);
    else if (m.type === 'withdrawal_paid') counters.withdrawalsPaid += Math.abs(m.amount);
    else if (m.type === 'account_deleted') counters.accountDeletedBurned += Math.abs(m.amount);
  }
  ledger.counters = counters;
  return counters;
}
function normalizeGlorysMovement(raw) {
  if (!isObj(raw) || !isSafeId(raw.id) || !GLORYS_LEDGER_TYPES.has(raw.type)) return null;
  if (typeof raw.accountKey !== 'string' || !raw.accountKey) return null;
  if (!Number.isInteger(raw.amount) || !Number.isFinite(raw.at)) return null;
  const intOr0 = v => Number.isInteger(v) ? v : 0;
  return {
    id: raw.id, type: raw.type, accountKey: raw.accountKey,
    accountId: typeof raw.accountId === 'string' ? raw.accountId : null,
    login: typeof raw.login === 'string' ? clean(raw.login, 40) : null,
    amount: raw.amount, availableDelta: intOr0(raw.availableDelta), heldDelta: intOr0(raw.heldDelta),
    availableAfter: intOr0(raw.availableAfter), heldAfter: intOr0(raw.heldAfter),
    balanceAfter: Number.isInteger(raw.balanceAfter) ? raw.balanceAfter : intOr0(raw.availableAfter) + intOr0(raw.heldAfter),
    at: raw.at, day: typeof raw.day === 'string' && /^\d{4}-\d{2}-\d{2}$/.test(raw.day) ? raw.day : glorysLedgerDay(raw.at),
    reason: typeof raw.reason === 'string' ? clean(raw.reason, 240) : null,
    reference: typeof raw.reference === 'string' ? clean(raw.reference, 120) : null,
    source: typeof raw.source === 'string' ? clean(raw.source, 60) : null,
    counterpartyLogin: typeof raw.counterpartyLogin === 'string' ? clean(raw.counterpartyLogin, 40) : null,
    itemName: typeof raw.itemName === 'string' ? clean(raw.itemName, 80) : null,
    priceGlorys: Number.isInteger(raw.priceGlorys) ? raw.priceGlorys : null,
    feeGlorys: Number.isInteger(raw.feeGlorys) ? raw.feeGlorys : null,
  };
}
function normalizeGlorysLedger(raw) {
  if (!isObj(raw)) return null;
  const seen = new Set(), movements = [];
  for (const item of Array.isArray(raw.movements) ? raw.movements : []) {
    const m = normalizeGlorysMovement(item);
    if (m && !seen.has(m.id)) { seen.add(m.id); movements.push(m); }
  }
  movements.sort((a, b) => a.at - b.at);
  const creditRequests = {};
  if (isObj(raw.creditRequests)) {
    for (const [key, value] of Object.entries(raw.creditRequests)) {
      if (!validGlorysIdempotencyKey(key) || !isObj(value)) continue;
      if (typeof value.accountKey !== 'string' || !Number.isInteger(value.amount) || value.amount <= 0) continue;
      creditRequests[key] = { movementId: typeof value.movementId === 'string' ? value.movementId : null,
        accountKey: value.accountKey, amount: value.amount,
        reason: typeof value.reason === 'string' ? clean(value.reason, 240) : null,
        glorysAfter: Number.isInteger(value.glorysAfter) ? value.glorysAfter : null,
        at: Number.isFinite(value.at) ? value.at : null };
    }
  }
  let baseline = null;
  if (isObj(raw.baseline) && Number.isInteger(raw.baseline.circulation) && raw.baseline.circulation >= 0 &&
      Number.isFinite(raw.baseline.at)) {
    const accounts = {};
    if (isObj(raw.baseline.accounts)) {
      for (const [key, value] of Object.entries(raw.baseline.accounts))
        if (Number.isInteger(value) && value >= 0) accounts[key] = value;
    }
    baseline = { circulation: raw.baseline.circulation, at: raw.baseline.at, accounts };
  }
  const ledger = { baseline, counters: emptyGlorysCounters(), movements, creditRequests };
  recomputeGlorysCounters(ledger);
  // Contador gravado maior que a soma dos movimentos nunca rebaixa: ele e
  // o acumulado que sobrevive a qualquer corte futuro de trilha.
  if (isObj(raw.counters)) {
    for (const key of Object.keys(ledger.counters)) {
      const stored = raw.counters[key];
      if (Number.isInteger(stored) && stored > ledger.counters[key]) ledger.counters[key] = stored;
    }
  }
  return ledger;
}
// Garante livro e baseline. Baseline nova usa a circulacao atual menos o
// efeito liquido dos movimentos ja gravados, entao ligar o livro numa
// base com saldo nao cria diferenca falsa nem esconde movimento futuro.
// Retorna true se a baseline nasceu agora.
function ensureGlorysLedger(s, now = Date.now()) {
  if (!isObj(s.glorysLedger)) s.glorysLedger = { baseline: null, counters: emptyGlorysCounters(), movements: [], creditRequests: {} };
  const ledger = s.glorysLedger;
  if (!Array.isArray(ledger.movements)) ledger.movements = [];
  if (!isObj(ledger.creditRequests)) ledger.creditRequests = {};
  if (!isObj(ledger.counters)) recomputeGlorysCounters(ledger);
  if (ledger.baseline) return false;
  recomputeGlorysCounters(ledger);
  const netByAccount = {};
  for (const m of ledger.movements) netByAccount[m.accountKey] = (netByAccount[m.accountKey] || 0) + m.amount;
  const accounts = {};
  let circulation = 0;
  for (const [key, account] of Object.entries(s.accounts || {})) {
    const total = gloryBalanceOf(account) + gloryHeldOf(account);
    accounts[key] = Math.max(0, total - (netByAccount[key] || 0));
    circulation += accounts[key];
  }
  ledger.baseline = { circulation, at: now, accounts };
  return true;
}
// Grava movimento uma vez so pelo id. Quem chama ja mexeu no saldo (ou
// informa os saldos depois, caso da venda com taxa separada).
function recordGlorysMovement(s, { id, type, accountKey, account, amount, availableDelta = amount,
  heldDelta = 0, availableAfter = null, heldAfter = null, reason = null, reference = null,
  source = null, counterpartyLogin = null, itemName = null, priceGlorys = null, feeGlorys = null,
  at = Date.now() }) {
  ensureGlorysLedger(s, at);
  const ledger = s.glorysLedger;
  const existing = ledger.movements.find(m => m.id === id);
  if (existing) return { movement: existing, existing: true };
  const avail = availableAfter === null ? gloryBalanceOf(account) : availableAfter;
  const held = heldAfter === null ? gloryHeldOf(account) : heldAfter;
  const movement = {
    id, type, accountKey, accountId: account?.id || null, login: account?.login || null,
    amount, availableDelta, heldDelta, availableAfter: avail, heldAfter: held,
    balanceAfter: avail + held, at, day: glorysLedgerDay(at),
    reason: reason ? clean(reason, 240) : null,
    reference: reference ? clean(reference, 120) : null,
    source: source ? clean(source, 60) : null,
    counterpartyLogin: counterpartyLogin ? clean(counterpartyLogin, 40) : null,
    itemName: itemName ? clean(itemName, 80) : null,
    priceGlorys: Number.isInteger(priceGlorys) ? priceGlorys : null,
    feeGlorys: Number.isInteger(feeGlorys) ? feeGlorys : null,
  };
  ledger.movements.push(movement);
  if (type === 'manual_credit') ledger.counters.manualCredited += amount;
  else if (type === 'purchase_credit') ledger.counters.purchasedCredited += amount;
  else if (type === 'market_fee') ledger.counters.feesBurned += Math.abs(amount);
  else if (type === 'npc_potion_sale') ledger.counters.systemRevenue = (ledger.counters.systemRevenue || 0) + Math.abs(amount);
  else if (type === 'withdrawal_paid') ledger.counters.withdrawalsPaid += Math.abs(amount);
  else if (type === 'account_deleted') ledger.counters.accountDeletedBurned = (ledger.counters.accountDeletedBurned || 0) + Math.abs(amount);
  return { movement, existing: false };
}
function glorysReconciliationOf(s) {
  ensureGlorysLedger(s);
  const ledger = s.glorysLedger;
  const { available, held, circulation } = glorysCirculationOf(s);
  const counters = { ...ledger.counters };
  const expected = ledger.baseline.circulation + counters.manualCredited + counters.purchasedCredited -
    counters.feesBurned - (counters.systemRevenue || 0) - counters.withdrawalsPaid - (counters.accountDeletedBurned || 0);
  const netByAccount = {};
  for (const m of ledger.movements) netByAccount[m.accountKey] = (netByAccount[m.accountKey] || 0) + m.amount;
  const discrepancies = [];
  for (const [key, account] of Object.entries(s.accounts || {})) {
    const total = gloryBalanceOf(account) + gloryHeldOf(account);
    const accountExpected = (ledger.baseline.accounts?.[key] || 0) + (netByAccount[key] || 0);
    const discrepancy = total - accountExpected;
    if (discrepancy !== 0) discrepancies.push({ accountKey: key, login: account.login,
      characters: (account.profile?.characters || []).filter(Boolean).map(c => c.name),
      discrepancy, total, expected: accountExpected });
  }
  discrepancies.sort((a, b) => Math.abs(b.discrepancy) - Math.abs(a.discrepancy));
  return { baseline: { circulation: ledger.baseline.circulation, at: ledger.baseline.at },
    available, held, circulation, expected, difference: circulation - expected,
    alert: circulation !== expected, counters, discrepancies };
}
const itemCategory = item => item.kind === 'equipment' ? 'equipment' : item.kind === 'gem' ? 'gem' : ['material_tear', 'material_sun', 'pliers'].includes(item.kind) ? 'material' : item.kind === 'visual_boss' ? 'visual' : 'consumable';
// Marcelo 2026-12-17: XP facil, nivel 50 em cerca de 1 hora. Coeficiente
// 500 (x5 temporario) -> 50: nivel 1 pede 50 XP, nivel 10 pede 1119,
// nivel 49 pede 9566. Solo em mob comum do mesmo nivel sao ~366 kills
// ate o 50 (1,2 no nivel 1; 5,4 no 10; 10,4 no 49); a ~10s por kill
// contando combate, andar e loot, ~61 min. XP_CURVE_VERSION e marcador
// monotonico de migracao (22), nao a dificuldade. Migracao proporcional:
// personagem mantem level e fracao da barra, sem downgrade nem level
// gratis; xp dentro do nivel e total convertem pelo coeficiente da
// curva de origem (x12=1200, x20=2000, x5=500) para 50 uma unica vez,
// sem perder item, kill, ponto ou atributo. Como todo mundo escala pelo
// mesmo fator, a ordem do ranking por XP total nao muda.
const XP_DIFFICULTY = 0.5;
const XP_CURVE_VERSION = 22;
const xpForLevel = level => Math.round(50 * Math.pow(level, 1.35));
// Marcelo 2026-12-18: no nivel maximo o XP continua acumulando, sem
// subir de nivel. char.xp vira o excedente pos-50 (na travessia 49->50
// a sobra tambem fica); totalXp = curva 1..49 + excedente. Teto tecnico
// alto o bastante para nunca alcancar jogando, baixo o bastante para o
// numero continuar exato em decimos no JSON.
const MAX_XP_ACCUMULATED = 900_000_000_000_000;
const clampXp = (level, xp) => clamp(num(xp), 0, level >= MAX_LEVEL ? MAX_XP_ACCUMULATED : xpForLevel(level) - 1);
const xpCoeffForVersion = version => version >= XP_CURVE_VERSION ? 50 : version >= 21 ? 500 : version >= 20 ? 2000 : 1200;
const migrateXpToCurrent = (level, xp, version) => {
  const coeff = xpCoeffForVersion(version);
  if (coeff === 50) return clampXp(level, xp);
  // Curva antiga no 50: excedente acumulado converte proporcional, sem
  // teto de barra e sem zerar; abaixo do 50 mantem fracao da barra.
  if (level >= MAX_LEVEL) return Math.min(MAX_XP_ACCUMULATED, Math.round(Math.max(0, num(xp)) * 50 / coeff));
  const oldNeed = Math.round(coeff * Math.pow(level, 1.35));
  return Math.min(xpForLevel(level) - 1, Math.round(clamp(num(xp), 0, oldNeed - 1) * 50 / coeff));
};
// Total comparavel entre curvas: converte o xp parcial p/ escala atual.
const totalXpCurrent = c => { let t = migrateXpToCurrent(c?.level || 1, c?.xp || 0, c?.xpCurveVersion); for (let l = 1; l < Math.min(c?.level || 1, MAX_LEVEL); l++) t += xpForLevel(l); return Math.min(MAX_XP_ACCUMULATED, t); };
const attrBudget = level => 5 * ATTRS.length + 5 + 5 * (clamp(level, 1, MAX_LEVEL) - 1);
// Migracao da contagem de pontos: quem ja distribuiu nao
// perde ponto nem nivel. Atributos distribuidos ficam como estao e os
// pontos livres sao recalculados do orcamento do nivel (5 iniciais +
// 5 por nivel acima do 1), ignorando o campo points velho/errado.
// Excesso acima do orcamento (forjado/corrompido) corta do maior atributo,
// igual ao normalizeCharacter de sempre. Idempotente pelo marcador.
function recalcCharacterPoints(c) {
  if (!isObj(c)) return c;
  c.level = int(c.level, 1, MAX_LEVEL, 1);
  if (!isObj(c.attrs)) c.attrs = {};
  for (const k of ATTRS) c.attrs[k] = int(c.attrs[k], 5, 100000, 5);
  let sum = ATTRS.reduce((s, k) => s + c.attrs[k], 0);
  const budget = attrBudget(c.level);
  while (sum > budget) { const k = ATTRS.reduce((a, b) => c.attrs[a] >= c.attrs[b] ? a : b); if (c.attrs[k] <= 5) break; c.attrs[k]--; sum--; }
  c.points = Math.max(0, budget - sum);
  c.attackSpeedVersion = ATTACK_SPEED_VERSION;
  return c;
}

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
function derived(char, unlockedMap = 1, petSpeedBonus = 0) {
  const extra = characterExtraStats(char), attrMult = 1 + extra.allAttrs / 100;
  const a = Object.fromEntries(ATTRS.map(k => [k, ((char.attrs || {})[k] || 5) * attrMult])), cls = CLASSES[char.classId] || CLASSES.warrior;
  const e = { damage: 0, defense: 0, hp: 0, mana: 0, main: 0, crit: 0 };
  for (const [slot,item] of Object.entries(char.equipment || {})) if (item && slot !== VISUAL_SLOT && !isVisualItem(item)) { const s = itemEffectiveStats(item); for (const k in e) e[k] += s[k] || 0; }
  const mainKey = mainAttrFor(char), mainValue = a[mainKey] + e.main; // Sacerdote: Healer dano com Fe, Buffer dano com Devocao
  // Marcelo 16/12: Fe +1 de cura por ponto (+5 a cada 5); Devocao
  // +0,05% por ponto no buff de dano e no XP (+0,25% a cada 5), fracao exata.
  const healPct = 0.15;
  const healFlatBonus = Math.max(0, a.fe) * 1;
  const buffMult = 1.15 + Math.max(0, a.devocao) * 0.0005;
  const heartMult = 1.15 + Math.max(0, a.fe) * 0.0005; // Coração Sagrado: +15% HP maximo +0,05%/ponto de Fe
  const louvorMult = LOUVOR_XP_BASE_MULT + Math.max(0, a.devocao) * 0.0005;
  const dualbladePassive = dualbladePassiveActive(char.classId, char.level, char.accelerated);
  return {
    maxHp: Math.round((125 + a.vitalidade * 13 + a.defesa * 2 + e.hp) * (1 + extra.hp / 100)), extraStats: extra,
    maxMana: Math.round(62 + a.inteligencia * 4 + a.fe * 5 + e.mana),
    damage: cls.damage + mainValue * cls.eff + (char.classId === 'dualblade' ? a.forca * DUALBLADE_STRENGTH_DAMAGE_PER_POINT : 0) + e.damage, mainKey, priestBranch: priestBranchOf(char), healPct, healFlatBonus, buffMult, heartMult, louvorMult,
    defense: (a.defesa * 0.75 + e.defense) * (1 + extra.defense / 100),
    crit: clamp(5 + a.destreza * 0.35 + e.crit, 5, 60),
    rate: cls.rate / (attackSpeedMultiplier(a.destreza, unlockedMap, dualbladePassive) + petSpeedBonus),
    attackSpeedMult: attackSpeedMultiplier(a.destreza, unlockedMap, dualbladePassive) + petSpeedBonus, petSpeedBonus, attackSpeedCap: attackSpeedCapForMap(unlockedMap, dualbladePassive), dualbladePassive, unlockedMap,
    moveSpeed: moveSpeedForDex(a.destreza), moveBonusPct: dexMoveBonus(a.destreza) * 100,
  };
}

// ---------- Itens: validacao profunda, geracao e drop ----------
// Nome/descricao/raridade canonicos dos especiais: o servidor manda, o
// cliente nao forja nome para quebrar stack, busca ou tooltip. A chave
// de stack e o kind (gema separa por tipo e nivel), nunca o nome livre.
const SPECIAL_ITEM_DEFS = {
  material_tear: { name: '💧 Lágrima da Deusa', desc: 'Material de fortificação +1 a +9. Falha perde a Lágrima.', rarity: 'epic' },
  material_sun: { name: '☀️ Sol Divino', desc: 'Material raro de fortificação +10 a +15.', rarity: 'legendary' },
  reset: { name: '🔄 Pergaminho de Reset', desc: 'Redistribui todos os pontos de atributo.', rarity: 'epic' },
  chest_expansion: { name: '📦 Expansão de Baú', desc: '+1 espaço permanente no baú da cidade.', rarity: 'legendary' },
  pet_inventory_expansion: { name: '🎒 Mochila do Companheiro', desc: 'Use para liberar +1 espaço permanente no inventário seguro do pet, até 20 espaços. O item é consumido e também pode ser vendido no Vendedor em Glorys.', rarity: 'legendary' },
  character_slot: { name: '🗝️ Chave do Novo Herói', desc: 'Use no inventário para liberar +1 slot de personagem permanente na conta, até o limite de 5 slots. O item é consumido. Também pode ser vendido no Vendedor em Glorys.', rarity: 'legendary' },
  elixir_damage: { name: '⚗️ Elixir de Dano', desc: 'Aumenta o dano de todas as fontes em 30% por 30 minutos. Usar de novo renova o prazo, não acumula.', rarity: 'uncommon' },
  food: { name: '🍖 Banquete de Caçador', desc: 'Recupera 55% do HP fora de combate.', rarity: 'uncommon' },
  pliers: { name: '🗜️ Alicate Imperfeito', desc: 'Remove gema de socket com 40% de sucesso.', rarity: 'rare' },
  potion_hp: { name: '🧪 Poção de HP', desc: 'Poção de HP de drop. Use para guardar no contador e beber com Q.', rarity: 'common' },
  potion_mp: { name: '🔵 Poção de Mana', desc: 'Poção de Mana de drop. Use para guardar no contador e beber com R.', rarity: 'common' },
};
// Marcelo 2026-12-19: sem selo PT e sem regra de transferencia da PT.
// Item e normal: vendavel no mercado e transferivel p/ aliado da PT
// atual, tenha dropado onde for. Nenhuma marca de origem no item.
const MATERIAL_KINDS = new Set(['material_tear', 'material_sun']);
const isMaterialKind = item => MATERIAL_KINDS.has(typeof item === 'string' ? item : item?.kind);
const stackCapOf = item => isMaterialKind(item) ? 50 : 100; // Marcelo 2026-12-17: Lagrima/Sol em pack de 50
const stackKeyOf = item => item.kind === 'gem' ? `gem:${item.gem}:${item.gemLevel}` : item.kind;
const canonicalStackKey = key => {
  if (typeof key !== 'string') return key;
  if (key.includes('@pt:')) key = key.split('@pt:')[0]; // chave antiga marcada volta ao pack comum
  if (key.startsWith('gem:')) return key;
  const kind = key.split(':')[0];
  return STACKABLE_KINDS.has(kind) ? kind : key;
};
function socketCountFor(slot, rarity, rng) {
  const cap = SLOT_SOCKETS[slot] || 0; if (!cap) return 0;
  if (slot === 'weapon') { if (rarity === 'common') return rng() < 0.45 ? 1 : 0; if (rarity === 'uncommon') return rng() < 0.55 ? 2 : 1; if (rarity === 'rare') return rng() < 0.45 ? 3 : 2; return 3; }
  if (rarity === 'common') return rng() < 0.18 ? 1 : 0;
  if (rarity === 'uncommon') return rng() < 0.45 ? 1 : 0;
  if (rarity === 'rare') return cap > 1 && rng() < 0.35 ? 2 : 1;
  return cap;
}
// Marcelo 2026-12-18: item nao tem restricao de nivel. Classe so nas armas
// (primaria e secundaria); classReq fora disso e dado antigo e cai.
const itemClassRequirement = item => item && item.kind === 'equipment' && (item.slot === 'weapon' || item.slot === 'offhand') && CLASSES[item.classReq] ? item.classReq : null;
const canEquipItem = (char, item) => { const req = itemClassRequirement(item); return !!char && !!item && item.kind === 'equipment' && (!req || req === char.classId); };
function normalizeItem(raw) {
  if (!isObj(raw) || !ITEM_KINDS.has(raw.kind)) return null;
  if (!raw.id) return null;
  const id = sanitizedItemId(raw.id);
  const item = { id, kind: raw.kind, name: clean(raw.name, 80) || raw.kind, level: int(raw.level, 1, MAX_LEVEL, 1), rarity: RARITIES[raw.rarity] ? raw.rarity : 'common', locked: !!raw.locked };
  if (raw.desc) item.desc = clean(raw.desc, 220);
  if (item.kind === 'equipment') {
    if (!SLOTS.includes(raw.slot)) return null;
    item.slot = raw.slot;
    item.classReq = itemClassRequirement({ kind: 'equipment', slot: raw.slot, classReq: raw.classReq });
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
    item.extraStats = normalizeExtraStats(raw.extraStats, item.rarity, item.perfect, item.slot);
    item.stackable = false; item.count = 1;
  } else if (item.kind === 'gem') {
    if (!GEM_DEFS[raw.gem]) return null;
    item.gem = raw.gem; item.gemLevel = int(raw.gemLevel, 1, 10, 1);
    item.name = `💎 Gema de ${item.gem} Nv ${item.gemLevel}`;
    item.rarity = item.gemLevel >= 5 ? 'legendary' : item.gemLevel >= 3 ? 'epic' : 'rare';
    item.stackable = true; item.count = int(raw.count, 1, 100, 1);
  } else if (item.kind === 'potion_hp' || item.kind === 'potion_mp') {
    item.stackable = true; item.count = int(raw.count, 1, 100, 1);
    const def = SPECIAL_ITEM_DEFS[item.kind];
    item.name = def.name; item.desc = def.desc; item.rarity = def.rarity;
  } else {
    item.stackable = STACKABLE_KINDS.has(item.kind);
    item.count = item.stackable ? int(raw.count, 1, 100, 1) : 1;
    const def = SPECIAL_ITEM_DEFS[item.kind];
    if (def) { item.name = def.name; item.desc = def.desc; item.rarity = def.rarity; }
    if (isMaterialKind(item)) item.level = 1; // qualidade/nivel de drop nao separa material
    if (item.kind === 'visual_boss') {
      item.rarity = 'mythic';
      item.slot = VISUAL_SLOT;
      item.visualType = visualTypeOf(item); // nome, nunca raw.visualType forjado
      item.classReq = null; item.perfect = false; item.fortify = 0;
      item.damage = 0; item.defense = 0; item.hp = 0; item.mana = 0; item.main = 0; item.crit = 0;
      item.sockets = []; item.extraStats = []; item.stackable = false; item.count = 1;
      if (item.visualType === 'guardianMantle') { item.name = 'Manto do Último Guardião'; item.desc = 'Item visual exclusivo do Mestre Kaito. Equipa no slot visual, sem atributo de combate. Vendável entre jogadores.'; }
      else { item.name = '👑 Coroa Carmesim do Primeiro Abate'; item.desc = 'Item visual exclusivo da primeira derrota do Chefe do Mapa. Equipa no slot visual, sem atributo de combate. Vendável entre jogadores.'; }
    }
  }
  return item;
}
// Pack de material (50) e demais stacks (100): funde pilhas pequenas do
// mesmo tipo/marca/trava e divide pilha acima do teto, sem perder unidade.
// Id do excedente e deterministico p/ reload nao trocar identidade.
function normalizeStackList(items) {
  const groups = new Map(), order = [], seenUniqueIds = new Set();
  for (const rawItem of items || []) {
    if (!rawItem) continue;
    const item = isMaterialKind(rawItem) ? normalizeItem(rawItem) : rawItem;
    if (!item) continue;
    if (!item.stackable) {
      // Fantasma de merge com mesmo id nao ocupa espaco nem duplica:
      // item unico existe uma vez. A linha visivel e a capacidade
      // passam a contar a mesma coisa (sem falso "mochila cheia").
      if (item.id && seenUniqueIds.has(item.id)) continue;
      if (item.id) seenUniqueIds.add(item.id);
      delete item.ptDrop;
      order.push({ item }); continue;
    }
    const material = isMaterialKind(item);
    // Material: trava nao separa (pack fica travado).
    const key = material ? stackKeyOf(item) : stackKeyOf(item) + '|' + (item.locked ? 'locked' : 'open');
    if (!groups.has(key)) {
      const g = { template: item, total: 0, material, locked: false };
      groups.set(key, g); order.push({ group: g });
    }
    const g = groups.get(key);
    g.total += Math.max(1, Math.floor(item.count || 1));
    if (material) g.locked = g.locked || !!item.locked; // trava de qualquer unidade protege o pack
  }
  const usedIds = new Set(order.filter(e => e.item).map(e => e.item.id));
  const out = [];
  for (const entry of order) {
    if (entry.item) { out.push(entry.item); continue; }
    const g = entry.group, { template, total } = g, cap = stackCapOf(template);
    let remaining = total, chunkIndex = 0;
    while (remaining > 0) {
      const chunk = Math.min(cap, remaining);
      let id = chunkIndex === 0 ? template.id : `${template.id}:pack${chunkIndex + 1}`;
      while (usedIds.has(id)) id += ':pack';
      usedIds.add(id);
      const item = { ...clone(template), id, count: chunk };
      delete item.ptDrop; // marca antiga some na normalizacao
      if (g.material) item.locked = g.locked;
      out.push(item);
      remaining -= chunk; chunkIndex++;
    }
  }
  return out;
}
function canonicalizeEquipment(char) {
  if (!char || !isObj(char.equipment)) return char;
  if (!Array.isArray(char.inventory)) char.inventory = [];
  const equipment = {};
  for (const [slot, raw] of Object.entries(char.equipment)) {
    const item = raw ? normalizeItem(raw) : null;
    if (!item) continue;
    if (isVisualItem(item)) {
      if (!equipment[VISUAL_SLOT]) equipment[VISUAL_SLOT] = item;
      else if (!char.inventory.some(i => i?.id === item.id)) char.inventory.push(item);
      continue;
    }
    if (slot !== VISUAL_SLOT && item.kind === 'equipment' && item.slot === slot && canEquipItem(char, item) && !equipment[slot]) equipment[slot] = item;
    else if (!char.inventory.some(i => i?.id === item.id)) char.inventory.push(item); // fora do slot/classe volta p/ mochila, nunca some
  }
  char.equipment = equipment;
  const equippedIds = new Set(Object.values(equipment).map(i => i.id));
  char.inventory = char.inventory.filter(i => !i || i.stackable || !equippedIds.has(i.id));
  return char;
}
function normalizeProfileStacks(profile) {
  if (!profile) return profile;
  for (const c of profile.characters || []) if (c) canonicalizeEquipment(c);
  for (const c of profile.characters || []) if (c && Array.isArray(c.inventory))
    c.inventory = normalizeStackList(c.inventory.map(normalizeItem).filter(Boolean));
  if (profile.chest && Array.isArray(profile.chest.items))
    profile.chest.items = normalizeStackList(profile.chest.items.map(normalizeItem).filter(Boolean));
  return profile;
}
const itemCore = item => item.kind === 'equipment'
  ? { kind: item.kind, slot: item.slot, classReq: itemClassRequirement(item), rarity: item.rarity, perfect: item.perfect, level: item.level, name: item.name, desc: item.desc || null, damage: item.damage, defense: item.defense, hp: item.hp, mana: item.mana, main: item.main, crit: item.crit, extraStats: clone(item.extraStats || []), socketCap: (item.sockets || []).length }
  : { kind: item.kind, slot: item.slot || null, visualType: item.kind === 'visual_boss' ? visualTypeOf(item) : null, rarity: item.rarity, level: item.level, name: item.name, desc: item.desc || null, gem: item.gem || null, gemLevel: item.gemLevel || null };
// Marcelo 2026-12-18: teto de raridade de equipamento por bioma, em toda
// fonte (comum, elite, mini, boss do bioma e Chefe). Bioma 1 so comum,
// 2 ate incomum, 3 ate raro, 4 ate epico, 5 ate lendario, 6 em diante mitico.
// Cosmetico especial nao passa por aqui e continua excecao.
const BIOME_RARITY_CAPS = ['common', 'uncommon', 'rare', 'epic', 'legendary', 'mythic'];
function biomeRarityCap(biome) {
  const idx = typeof biome === 'number' ? biome - 1 : BIOMES.findIndex(b => b.id === (biome?.id || biome));
  return idx < 0 ? 'mythic' : BIOME_RARITY_CAPS[Math.min(idx, BIOME_RARITY_CAPS.length - 1)];
}
function capRarityForBiome(rarity, biome) {
  const cap = biomeRarityCap(biome);
  return BIOME_RARITY_CAPS[Math.min(RARITY_ORDER[rarity] ?? 0, RARITY_ORDER[cap] ?? 0)] || 'common';
}
function rollRarity(source, rng, biome = null) {
  const r = rng(); let rarity;
  if (source === 'boss') rarity = r < 0.0001 ? 'mythic' : r < 0.0501 ? 'legendary' : r < 0.20 ? 'epic' : r < 0.55 ? 'rare' : r < 0.90 ? 'uncommon' : 'common';
  else if (source === 'elite') rarity = r < 0.004 ? 'legendary' : r < 0.06 ? 'epic' : r < 0.28 ? 'rare' : r < 0.68 ? 'uncommon' : 'common';
  else rarity = r < 0.015 ? 'epic' : r < 0.07 ? 'rare' : r < 0.28 ? 'uncommon' : 'common';
  if (source === 'boss') rarity = BIOME_RARITY_CAPS[Math.max(RARITY_ORDER[rarity] ?? 0, RARITY_ORDER.rare)]; // Kaito: raro para cima, excecao ao teto do bioma
  if (biome == null) return rarity;
  const capped = capRarityForBiome(rarity, biome);
  return source === 'boss' && RARITY_ORDER[capped] < RARITY_ORDER.rare ? 'rare' : capped;
}
function makeItem(level, source, playerClass, rng, biome = null) {
  const slot = SLOTS[Math.floor(rng() * SLOTS.length)], rarity = rollRarity(source, rng, biome), mult = RARITIES[rarity];
  const classIds = PUBLIC_CLASS_IDS; // item exclusivo so nasce para quem joga de Espadachim
  const classReq = (slot === 'weapon' || slot === 'offhand') ? (playerClass && rng() < 0.5 ? playerClass : classIds[Math.floor(rng() * classIds.length)]) : null;
  const names = { weapon: { warrior: 'Espada', archer: 'Arco', mage: 'Cajado', priest: 'Maça Sagrada', dualblade: 'Espada Gêmea' }, offhand: { warrior: 'Escudo', archer: 'Aljava', mage: 'Orbe', priest: 'Relicário', dualblade: 'Segunda Espada' }, helmet: ['Elmo', 'Capuz', 'Tiara'], armor: ['Armadura', 'Manto', 'Couraça'], gloves: ['Luvas', 'Manoplas'], boots: ['Botas', 'Sandálias'], amulet: ['Amuleto'], earring: ['Brinco'], ring: ['Anel'], bracelet: ['Braçadeira'] };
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
  item.extraStats = rollExtraStats(slot, rarity, perfect, rng);
  return item;
}
function makeSpecialItem(kind, level, rng) {
  const base = { id: newId('item'), kind, level, rarity: 'rare', count: 1, stackable: STACKABLE_KINDS.has(kind), locked: false };
  const defs = { ...SPECIAL_ITEM_DEFS,
    visual_guardian: { kind: 'visual_boss', name: 'Manto do Último Guardião', desc: 'Item visual exclusivo do Mestre Kaito. Vendável entre jogadores.', rarity: 'mythic', stackable: false, locked: false },
    visual_boss: { name: '👑 Coroa Carmesim do Primeiro Abate', desc: 'Item visual exclusivo da primeira derrota do Chefe do Mapa. Vendável entre jogadores.', rarity: 'mythic', stackable: false, locked: false },
  };
  if (kind === 'gem') {
    const gem = GEM_TYPES[Math.floor(rng() * GEM_TYPES.length)], gemLevel = rng() < 0.92 ? 1 : 2;
    return normalizeItem({ ...base, gem, gemLevel });
  }
  return normalizeItem({ ...base, ...(defs[kind] || { name: 'Item misterioso' }) });
}
// Marcelo (2026-12-17): drop 200% mais facil, taxas x3 no total
// sobre a tabela anterior, inclusive pocao, teto de 100% por taxa.
// Comum no mesmo nivel: pocao 20,01% no total (13,5% HP + 6,51%
// mana, media de 1 a cada 5 monstros, sem garantia por contagem),
// equipamento 3/475, cerca de 1 em 158.
// Elite/mini/boss de bioma: pocao 42%, equipamento 15/475 = 1/31,7.
// Chefe do Mapa: pocao HP 75% + mana 45% (cada taxa abaixo de 100%),
// equipamento 225/475 = 47,37%.
// Gema/material/especial: a base antiga dividida por 3 voltou a ser
// a base cheia (exatamente x3). Diferenca de nivel continua multiplicando
// tudo. Garantias fora desta tabela nao mudam: bau individual do
// Chefe para party qualificada e item visual da primeira morte.
const DROP_DIFFICULTY = 1; // efetivo: base antiga /3, agora x3 = base cheia
const DROP_RATE_MULT = 3;
const POTION_DROP_RATE = 0.2001; // comum, mesmo nivel: 13,5% HP + 6,51% mana
const EQUIPMENT_DROP_RATE = 3 / 475; // comum mesmo nivel: cerca de 1/158
// Chave do Novo Heroi no comum mesmo nivel: 0,00015 = 0,015%
// = 1 em 6.667, ja com o x3 atual.
const capDropRate = rate => Math.min(1, Math.max(0, rate));
function dropRates(diff, elite, boss) {
  const levelMod = levelDiffModifiers(diff).drop;
  const mod = levelMod / DROP_DIFFICULTY;
  const rates = boss
    ? { potHp: 0.75 * levelMod, potMp: 0.45 * levelMod, equipment: 75 * EQUIPMENT_DROP_RATE * levelMod, material_tear: 0.20 * mod, material_sun: 0.08 * mod, gem: 0.25 * mod, reset: 0.03 * mod, chest_expansion: 0.02 * mod, pet_inventory_expansion: 0.02 * mod, character_slot: 0.02 * mod, elixir_damage: 0.10 * mod, food: 0.10 * mod, pliers: 0.05 * mod }
    : elite
      ? { potHp: 0.27 * levelMod, potMp: 0.15 * levelMod, equipment: 5 * EQUIPMENT_DROP_RATE * levelMod, material_tear: 0.012 * mod, material_sun: 0.004 * mod, gem: 0.018 * mod, reset: 0.002 * mod, chest_expansion: 0.001 * mod, pet_inventory_expansion: 0.001 * mod, character_slot: 0.001 * mod, elixir_damage: 0.008 * mod, food: 0.008 * mod, pliers: 0.003 * mod }
      : { potHp: 0.135 * levelMod, potMp: 0.0651 * levelMod, equipment: EQUIPMENT_DROP_RATE * levelMod, material_tear: 0.0025 * mod, material_sun: 0.0008 * mod, gem: 0.0035 * mod, reset: 0.0005 * mod, chest_expansion: 0.0003 * mod, pet_inventory_expansion: 0.0003 * mod, character_slot: 0.00015 * mod, elixir_damage: 0.002 * mod, food: 0.002 * mod, pliers: 0.0005 * mod };
  for (const kind in rates) rates[kind] = capDropRate(rates[kind]);
  return rates;
}
function materializeDrop(kind, monsterLevel, elite, boss, playerClass, rng, biome = null) {
  if (kind === 'potHp') return { type: 'potHp', label: 'Poção de HP' };
  if (kind === 'potMp') return { type: 'potMp', label: 'Poção de Mana' };
  if (kind === 'equipment') { const item = makeItem(monsterLevel, boss ? 'boss' : elite ? 'elite' : 'common', playerClass, rng, biome); return { type: 'item', item, label: item.name }; }
  const item = makeSpecialItem(kind, monsterLevel, rng);
  return { type: 'item', item, label: item.name };
}
// Rolagem unica categorica antiga: continua so no bau garantido do Chefe,
// que nao faz parte desta regra e nao muda.
function rollDrop(monsterLevel, diff, elite, boss, playerClass, rng, biome = null) {
  // Um item so (bau do Chefe): rola cada tipo independente na taxa
  // atual e, se mais de um acertar, escolhe um ponderado pela taxa.
  // Com o x3 a soma do Chefe passa de 100%; sorteio categorico
  // truncaria os tipos do fim da tabela.
  const hits = Object.entries(dropRates(diff, elite, boss)).filter(([, rate]) => rng() < rate);
  if (!hits.length) return null;
  let roll = rng() * hits.reduce((sum, [, rate]) => sum + rate, 0);
  for (const [kind, rate] of hits) { if (roll < rate) return materializeDrop(kind, monsterLevel, elite, boss, playerClass, rng, biome); roll -= rate; }
  return materializeDrop(hits[hits.length - 1][0], monsterLevel, elite, boss, playerClass, rng, biome);
}
// Marcelo (2026-12-17): ate 3 itens por jogador no mesmo mob, com
// rolagens independentes e a MESMA tabela, sem inflar taxa. Cada tipo
// da tabela rola sozinho contra a propria taxa atual (Bernoulli
// independente): a chance marginal de cada tipo e exatamente a taxa de
// dropRates, e o esperado por mob e a soma das taxas, igual ao sorteio
// unico antigo. Nao e rolar a tabela inteira 3 vezes (isso triplicaria
// o esperado). Como as taxas sao baixas, 2+ no mesmo mob e raro e 3 e
// rarissimo no comum/elite. Se mais de 3 tipos acertarem (so plausivel
// no Chefe), ficam os 3 mais raros: o teto nunca corta o drop raro e
// so reduz, um pouco, o esperado dos tipos comuns nesse evento raro.
const MAX_DROPS_PER_PLAYER_PER_MOB = 3;
function dropChanceAtLeastOne(diff, elite, boss) {
  return 1 - Object.values(dropRates(diff, elite, boss)).reduce((none, rate) => none * (1 - rate), 1);
}
function rollDrops(monsterLevel, diff, elite, boss, playerClass, rng, biome = null, dropBonus = 0) {
  const rates = dropRates(diff, elite, boss), hits = [];
  for (const [kind, rate] of Object.entries(rates))
    if (rng() < rate) hits.push([kind, rate]);
  // Saqueador do Deserto (Marcelo 2026-12-19): +1 ponto percentual na
  // chance TOTAL de cair pelo menos 1 item, nao +1% em cada taxa e nao
  // 1% relativo. Se a tabela normal nao dropar nada, a rolagem extra tem
  // chance bonus/(1-P), de modo que P final = min(100%, P + 1%). O item
  // extra segue o peso das taxas da tabela daquele mob.
  if (!hits.length && dropBonus > 0) {
    const noneChance = Object.values(rates).reduce((none, rate) => none * (1 - rate), 1);
    const totalRate = Object.values(rates).reduce((sum, rate) => sum + rate, 0);
    if (noneChance > 0 && totalRate > 0 && rng() < Math.min(1, dropBonus / noneChance)) {
      let pick = rng() * totalRate;
      for (const [kind, rate] of Object.entries(rates)) {
        if (pick < rate) { hits.push([kind, rate]); break; }
        pick -= rate;
      }
      if (!hits.length) hits.push(Object.entries(rates).at(-1));
    }
  }
  hits.sort((a, b) => a[1] - b[1]); // mais raro primeiro; empate mantem ordem da tabela
  return hits.slice(0, MAX_DROPS_PER_PLAYER_PER_MOB)
    .map(([kind]) => materializeDrop(kind, monsterLevel, elite, boss, playerClass, rng, biome));
}

// ---------- Perfil: forma canonica e limites ----------
// Marcelo 2026-12-16: conta nova tem 1 slot normal. A Chave do Novo
// Heroi (drop raro de mob, vendavel em Glorys) libera +1 slot permanente
// por uso, ate o teto tecnico abaixo. Conta antiga com mais personagens
// nao perde nenhum: na migracao o limite nasce pelo menos na quantidade
// normal ja existente. O personagem de revive por bug e marcado com
// reviveExtra, nao conta no limite normal e nunca e criado pelo jogador;
// em contas antigas ele fica no indice 3.
const BASE_CHARACTER_SLOTS = 1;
const MAX_NORMAL_CHARACTER_SLOTS = 5; // Marcelo: teto de 5 slots normais por conta
const NORMAL_CHARACTER_SLOTS = MAX_NORMAL_CHARACTER_SLOTS; // compat: teto, nao limite inicial
const REVIVE_EXTRA_SLOT = 3; // indice historico do extra de revive
const MAX_CHARACTER_SLOTS = 13; // capacidade do array: preserva existentes acima do teto e revive extra
// Corte da migracao legacy: so conta criada antes do sistema de slots
// pode importar personagens locais antigos acima do limite. Conta nova
// nao nasce com migracao pendente e login nao rearma a migracao, senao
// conta nova ou esvaziada forjava 5 slots com snapshot inventado.
const LEGACY_MIGRATION_CUTOFF_MS = Date.parse('2026-12-16T12:12:00-03:00');
const legacyMigrationEligible = account => !!account && Number.isFinite(account.createdAt) && account.createdAt > 0
  && account.createdAt < LEGACY_MIGRATION_CUTOFF_MS && !account.server?.legacyMigrationDone;
const PROTECTED_DROP_EXPIRES_AT = Date.parse('2100-01-01T00:00:00Z'); // chave no chao: dono protegido, sem expiracao pratica
const normalCharacterCount = characters => (Array.isArray(characters) ? characters : []).filter(c => c && !c.reviveExtra).length;
function normalizeCharacterSlotsUnlocked(value, characters) {
  const existing = normalCharacterCount(characters);
  const raw = Number.isInteger(value) ? value : BASE_CHARACTER_SLOTS;
  return Math.max(BASE_CHARACTER_SLOTS, Math.min(MAX_NORMAL_CHARACTER_SLOTS, Math.max(raw, existing)));
}
function characterSlotsUnlockedOf(account) {
  if (!account) return BASE_CHARACTER_SLOTS;
  if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
  account.server.characterSlotsUnlocked = normalizeCharacterSlotsUnlocked(account.server.characterSlotsUnlocked, account.profile?.characters);
  return account.server.characterSlotsUnlocked;
}
// Auditoria do ajuste manual de slots pelo dashboard (Marcelo 2026-12-17).
// Fica em account.server (fora do perfil sincronizavel): snapshot de
// jogador nunca forja nem apaga. So metadados do ajuste, sem segredo.
const SLOT_ADMIN_AUDIT_LIMIT = 50;
function normalizeSlotAdminAudit(raw) {
  if (!Array.isArray(raw)) return [];
  const seen = new Set(), out = [];
  for (const e of raw) {
    if (!isObj(e)) continue;
    const id = typeof e.id === 'string' && /^[A-Za-z0-9_.:-]{1,80}$/.test(e.id) ? e.id : null;
    const at = Number.isFinite(e.at) && e.at > 0 ? Math.floor(e.at) : null;
    const before = Number.isInteger(e.before) && e.before >= BASE_CHARACTER_SLOTS && e.before <= MAX_NORMAL_CHARACTER_SLOTS ? e.before : null;
    const after = Number.isInteger(e.after) && e.after >= BASE_CHARACTER_SLOTS && e.after <= MAX_NORMAL_CHARACTER_SLOTS ? e.after : null;
    if (!id || !at || before === null || after === null || seen.has(id)) continue;
    seen.add(id);
    out.push({ id, at, action: 'admin-character-slots', before, after,
      source: clean(e.source, 40) || 'admin-dashboard',
      adminLogin: clean(e.adminLogin, 80) || null,
      reason: clean(e.reason, 240) || null });
  }
  return out.sort((a, b) => (a.at - b.at) || a.id.localeCompare(b.id)).slice(-SLOT_ADMIN_AUDIT_LIMIT);
}
function slotAdminAuditOf(account) {
  if (!account) return [];
  if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
  account.server.slotAdminAudit = normalizeSlotAdminAudit(account.server.slotAdminAudit);
  return account.server.slotAdminAudit;
}
// Auditoria da liberacao manual de pet pelo dashboard. Tambem fica em
// account.server: snapshot do jogador nao forja nem apaga a concessao.
const PET_ADMIN_AUDIT_LIMIT = 50;
function normalizePetAdminAudit(raw) {
  if (!Array.isArray(raw)) return [];
  const seen = new Set(), out = [];
  for (const e of raw) {
    if (!isObj(e)) continue;
    const id = typeof e.id === 'string' && /^[A-Za-z0-9_.:-]{1,80}$/.test(e.id) ? e.id : null;
    const at = Number.isFinite(e.at) && e.at > 0 ? Math.floor(e.at) : null;
    const pet = PET_CATALOG_BY_KEY.get(clean(e.petType, 48));
    if (!id || !at || !pet || seen.has(id)) continue;
    seen.add(id);
    const character = isObj(e.character) && clean(e.character.name, 24).length >= 2 ? {
      name: clean(e.character.name, 24),
      slotIndex: Number.isInteger(e.character.slotIndex) ? e.character.slotIndex : null,
      createdAt: Number.isFinite(e.character.createdAt) && e.character.createdAt > 0 ? e.character.createdAt : null,
    } : null;
    out.push({ id, at, action: 'admin-grant-pet', petType: pet.key, petName: pet.name,
      biomeId: pet.biomeId, biomeName: pet.biomeName,
      beforeUnlocked: e.beforeUnlocked === true, afterUnlocked: true,
      activeBefore: PET_KEYS.has(e.activeBefore) ? e.activeBefore : null,
      activeAfter: PET_KEYS.has(e.activeAfter) ? e.activeAfter : null,
      activated: e.activated === true, character,
      source: clean(e.source, 40) || 'admin-dashboard',
      adminLogin: clean(e.adminLogin, 80) || null,
      reason: clean(e.reason, 240) || null });
  }
  return out.sort((a, b) => (a.at - b.at) || a.id.localeCompare(b.id)).slice(-PET_ADMIN_AUDIT_LIMIT);
}
function petAdminAuditOf(account) {
  if (!account) return [];
  if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
  account.server.petAdminAudit = normalizePetAdminAudit(account.server.petAdminAudit);
  return account.server.petAdminAudit;
}
function normalizeLegacyMigrationState(account) {
  if (!account) return false;
  if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
  if (!legacyMigrationEligible(account)) {
    delete account.server.legacyMigrationPending;
    if (Number.isFinite(account.createdAt) && account.createdAt >= LEGACY_MIGRATION_CUTOFF_MS) account.server.legacyMigrationDone = true;
    return false;
  }
  if (profileHasData(account.profile)) {
    // Conta pre-corte que ja tem personagem no servidor nao precisa de
    // migracao. Esvaziar depois nao reabre a porta.
    delete account.server.legacyMigrationPending;
    account.server.legacyMigrationDone = true;
    return false;
  }
  account.server.legacyMigrationPending = true;
  return true;
}
const emptyProfile = () => ({ characters: [null, null, null], chest: { items: [], capacity: CHEST_BASE_CAP }, market: { seeded: true, listings: [], glorys: 0, feePercent: MARKET_FEE_PERCENT }, guild: null, account: null, memorial: [] });
const profileHasData = p => !!p && ((p.characters || []).some(Boolean) || (p.chest?.items || []).length > 0);
const emptyPets = () => ({ kills: {}, unlocked: {}, progress: {}, attrResetSeq: {}, down: {}, vitals: {}, skillReadyAt: 0, active: null, recalled: false, mode: 'attack', inventory: { items: [], capacity: PET_INVENTORY_BASE_CAP } });
function normalizePetProgressEntry(raw) {
  const level = int(raw?.level, 1, PET_MAX_LEVEL, 1);
  let xp = Math.max(0, Math.min(900_000_000_000_000, Number(raw?.xp) || 0));
  let lv = level;
  while (lv < PET_MAX_LEVEL && xp >= petXpForLevel(lv)) { xp -= petXpForLevel(lv); lv++; }
  const budget = (lv - 1) * 3, attrs = {};
  let spent = 0;
  for (const k of PET_ATTR_KEYS) {
    attrs[k] = Math.min(Math.max(0, budget - spent), int(raw?.attrs?.[k], 0, budget, 0));
    spent += attrs[k];
  }
  return { level: lv, xp: Math.round(xp * 10) / 10, attrs };
}
function normalizePetInventory(raw) {
  const items = normalizeStackList((Array.isArray(raw?.items) ? raw.items : []).slice(0, 1000).map(normalizeItem).filter(Boolean));
  const capacity = Math.max(PET_INVENTORY_BASE_CAP, Math.min(PET_INVENTORY_MAX_CAP, int(raw?.capacity, PET_INVENTORY_BASE_CAP, PET_INVENTORY_MAX_CAP, PET_INVENTORY_BASE_CAP)));
  // Overflow legado nunca apaga item nem vira expansao gratis: usado pode
  // passar da capacidade comprada, deposito novo so entra abaixo dela.
  return { items, capacity };
}
function normalizePets(raw) {
  const pets = emptyPets();
  if (isObj(raw)) {
    for (const key of PET_KEYS) {
      // formato atual {kills:{},unlocked:{},active} e antigo por pet
      // {forest_wolf:{kills,unlocked}, activePet}: nenhum progresso se perde
      const legacy = isObj(raw[key]) ? raw[key] : null;
      pets.kills[key] = int(raw.kills?.[key] ?? legacy?.kills, 0, 10_000_000, 0);
      pets.unlocked[key] = !!raw.unlocked?.[key] || !!legacy?.unlocked || pets.kills[key] >= PET_KILL_GOAL;
      pets.progress[key] = normalizePetProgressEntry(raw.progress?.[key] || legacy?.progress || legacy);
      const resetSeq = int(raw.attrResetSeq?.[key], 0, 1_000_000_000, 0);
      if (resetSeq > 0) pets.attrResetSeq[key] = resetSeq;
    }
    const activeRaw = raw.active ?? raw.activePet ?? null;
    pets.recalled = activeRaw === null && raw.recalled === true;
    pets.active = PET_KEYS.has(activeRaw) && pets.unlocked[activeRaw] ? activeRaw : (pets.recalled ? null : ([...PET_KEYS].find(k => pets.unlocked[k]) || null));
    pets.down = {};
    for (const key of PET_KEYS) { const d = raw.down?.[key]; if (isObj(d) && Number(d.until) > Date.now()) pets.down[key] = { at: Math.min(Number(d.at) || Date.now(), Date.now()), until: Math.min(Number(d.until), Date.now() + PET_DOWN_MS) }; }
    pets.mode = normalizePetMode(raw.mode);
    // STI skills pets 2026-12-19: cooldown global e vitais por pet persistem.
    // Trocar, recolher ou relogar nao zera cooldown nem enche HP/mana.
    pets.skillReadyAt = Math.min(Math.max(0, Number(raw.skillReadyAt) || 0), Date.now() + 25000);
    pets.vitals = {};
    for (const key of PET_KEYS) {
      const v = raw.vitals?.[key];
      if (isObj(v)) pets.vitals[key] = { hp: Math.max(0, Number(v.hp) || 0), mana: Math.max(0, Number(v.mana) || 0), at: Math.min(Math.max(0, Number(v.at) || 0), Date.now()) };
    }
    pets.inventory = normalizePetInventory(raw.inventory);
  }
  return pets;
}
// Marcelo 2026-12-18: pet morto/caido nao ganha XP. Revive vencido
// volta a ganhar (ensurePetRuntime revive antes da conta no grantXp).
function petAliveForXp(player, downUntil = 0, now = Date.now()) {
  if (!player?.petType) return false;
  if (player.petDown && downUntil > 0 && now >= downUntil) return true; // revive vencido: ensurePetRuntime ja restaurou HP
  if (!(player.petHp > 0)) return false;
  if (player.petDown && now < (downUntil || 0)) return false;
  if (player.petDown && !(downUntil > 0)) return false;
  return true;
}
function grantPetXp(pets, amount) {
  const key = pets?.active;
  if (!key || !pets.unlocked?.[key] || !(amount > 0)) return null;
  if (!isObj(pets.progress)) pets.progress = {};
  const before = normalizePetProgressEntry(pets.progress[key]);
  const derivedBefore = petDerivedAttrs(key, before);
  const gained = Math.round(amount * 10) / 10;
  const after = normalizePetProgressEntry({ ...before, xp: before.xp + gained });
  pets.progress[key] = after;
  return { petType: key, amount: gained, level: after.level, xp: after.xp, xpNext: after.level >= PET_MAX_LEVEL ? 0 : petXpForLevel(after.level),
    levelsGained: after.level - before.level, points: petDerivedAttrs(key, after).points, attrs: petDerivedAttrs(key, after).attrs };
}
const petUnlockedCount = pets => [...PET_KEYS].filter(k => pets.unlocked[k]).length;
function normalizeCharacter(raw, slotIndex) {
  if (!isObj(raw)) return null;
  const name = clean(raw.name, 24);
  if (name.length < 2 || !CLASSES[raw.classId]) return null;
  const level = int(raw.level, 1, MAX_LEVEL, 1);
  const migratedXp = migrateXpToCurrent(level, raw.xp, raw.xpCurveVersion);
  const attrs = {};
  for (const k of ATTRS) attrs[k] = int(raw.attrs?.[k], 5, 100000, 5);
  const inventory = normalizeStackList((Array.isArray(raw.inventory) ? raw.inventory : []).slice(0, 1000).map(normalizeItem).filter(Boolean)); // corte de 40 nunca apaga item: excedente vai ao bau no reconcile
  const equipment = {};
  if (isObj(raw.equipment)) for (const slot of EQUIPMENT_SLOTS) {
    const item = normalizeItem(raw.equipment[slot]);
    if (slot === VISUAL_SLOT) { if (item && isVisualItem(item)) equipment[slot] = item; continue; }
    if (item && item.kind === 'equipment' && item.slot === slot && canEquipItem(raw, item)) equipment[slot] = item;
    else if (item && isVisualItem(item) && !equipment[VISUAL_SLOT]) equipment[VISUAL_SLOT] = item; // visual em slot de combate migra, nao some
    else if (item && isVisualItem(item)) inventory.push(item);
  }
  // Visual equipado duplicado na mochila (fantasma de merge) nao conta
  // capacidade nem duplica: o equipado manda.
  if (equipment[VISUAL_SLOT]) {
    const vid = equipment[VISUAL_SLOT].id;
    for (let i = inventory.length - 1; i >= 0; i--) if (inventory[i]?.id === vid) inventory.splice(i, 1);
  }
  const stats = isObj(raw.stats) ? raw.stats : {};
  const bestiary = {};
  if (isObj(raw.bestiary)) for (const [k, v] of Object.entries(raw.bestiary).slice(0, 32)) {
    if (MONSTER_TYPES[k] && isObj(v)) bestiary[k] = { seen: int(v.seen, 0, 10_000_000, 0), kills: int(v.kills, 0, 10_000_000, 0) };
  }
  const char = {
    name, classId: raw.classId, accelerated: false, level, // accelerated e so simulacao local: navegador nao libera skill cedo
    xp: migratedXp, xpCurveVersion: XP_CURVE_VERSION,
    // Sacerdote antigo (sem priestBuildVersion) ganha 1 redistribuicao gratis:
    // a build de Fe nao quebra, ele escolhe quanto vai para Forca/Fé.
    priestBuildVersion: raw.classId === 'priest' ? 4 : 0,
    priestBranch: raw.classId === 'priest' ? normalizePriestBranch(raw.priestBranch) : null,
    priestFreeRespec: raw.classId === 'priest' && (!(raw.priestBuildVersion >= 4) || raw.priestFreeRespec === true),
    points: 0, attrs, attackSpeedVersion: ATTACK_SPEED_VERSION,
    // Marcador do reset de atributos pelo dashboard: snapshot velho sem
    // este id nao redistribui de volta; quem ja viu o reset (id igual)
    // gasta os pontos normalmente, inclusive igual a build antiga.
    attrResetId: /^attrreset-[A-Za-z0-9-]{8,60}$/.test(String(raw.attrResetId || '')) ? String(raw.attrResetId) : null,
    x: clamp(num(raw.x, CITY_CENTER.x), 30, WORLD.w - 30), y: clamp(num(raw.y, CITY_CENTER.y + 360), 30, WORLD.h - 30),
    radius: 23, hp: clamp(num(raw.hp, 1), 0, 10_000_000), mana: clamp(num(raw.mana, 0), 0, 10_000_000),
    potHp: int(raw.potHp, 0, 100000, 0), potMp: int(raw.potMp, 0, 100000, 0),
    skillReadyAt: Array.from({ length: 4 }, (_, i) => { const v = Array.isArray(raw.skillReadyAt) ? +raw.skillReadyAt[i] : 0; return Number.isFinite(v) && v > 0 ? Math.min(v, Date.now() + 240000) : 0; }),
    potReadyAt: isObj(raw.potReadyAt) ? { potHp: Math.min(Math.max(0, +raw.potReadyAt.potHp || 0), Date.now() + 10000), potMp: Math.min(Math.max(0, +raw.potReadyAt.potMp || 0), Date.now() + 10000) } : {},
    inventory, equipment,
    createdAt: int(raw.createdAt, 0, Date.now() + 86400000, 0) || Date.now(),
    kills: int(raw.kills, 0, 100_000_000, 0),
    buffUntil: 0, playSeconds: int(raw.playSeconds, 0, 100_000_000, 0),
    stats: { elites: int(stats.elites, 0, 10_000_000, 0), bossKills: int(stats.bossKills, 0, 100000, 0), bridges: isObj(stats.bridges) ? Object.fromEntries(Object.entries(stats.bridges).slice(0, 16).map(([k, v]) => [clean(k, 24), !!v])) : {}, rareItems: int(stats.rareItems, 0, 10_000_000, 0), drops: int(stats.drops, 0, 100_000_000, 0), deaths: 0 },
    tutorial: isObj(raw.tutorial) ? { step: int(raw.tutorial.step, 0, 99, 0), done: !!raw.tutorial.done, skipped: !!raw.tutorial.skipped } : { step: 0, done: level > 1, skipped: false },
    slotIndex, friendCode: /^\d{7}$/.test(String(raw.friendCode||'')) ? String(raw.friendCode) : null, friends: (Array.isArray(raw.friends)?raw.friends:[]).filter(f=>isObj(f)&&typeof f.accountKey==='string'&&Number.isInteger(f.slotIndex)).slice(0,200).map(f=>({accountKey:clean(f.accountKey,80),slotIndex:int(f.slotIndex,0,12,0),code:/^\d{7}$/.test(String(f.code||''))?String(f.code):null,addedAt:int(f.addedAt,0,Date.now()+86400000,0)||Date.now()})), worldScale170: raw.worldScale170 === true, cityScale2: raw.cityScale2 === true, reviveExtra: raw.reviveExtra === true, facing: num(raw.facing, Math.PI / 2), aimAngle: num(raw.aimAngle, Math.PI / 2), moveAngle: num(raw.moveAngle, Math.PI / 2),
    bestiary,
  };
  // Orcamento de atributos: base 5 em cada + 5 livres + 5 por nivel
  // acima do 1. Recalcula pontos livres sem tocar no distribuido.
  recalcCharacterPoints(char);
  const d = derived(char);
  char.hp = clamp(char.hp || d.maxHp, 0, d.maxHp);
  char.mana = clamp(char.mana, 0, d.maxMana);
  return char;
}
function normalizeChest(raw) {
  if (Array.isArray(raw)) return { items: normalizeStackList(raw.slice(0, 500).map(normalizeItem).filter(Boolean)), capacity: CHEST_BASE_CAP };
  if (isObj(raw)) {
    const capacity = int(raw.capacity, CHEST_BASE_CAP, 10000, CHEST_BASE_CAP);
    return { items: normalizeStackList((Array.isArray(raw.items) ? raw.items : []).slice(0, 10000).map(normalizeItem).filter(Boolean)), capacity }; // overflow nunca corta item
  }
  return { items: [], capacity: CHEST_BASE_CAP };
}
const ACHIEVEMENT_IDS = new Set(['first_level', 'level_10', 'level_25', 'level_50', 'first_rare', 'first_elite', 'first_bridge', 'boss_kill', 'first_socket', 'synthesize', 'fortify_5', 'fortify_10', 'play_10m', 'play_1h', 'first_death']);
function normalizeAccountProfile(raw, account) {
  const out = { ownerId: account.id, achievements: {}, deaths: 0, bossFirstKill: null, tribute: [], visualGranted: false, pets: emptyPets(), glorys: 0, glorysHeld: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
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
    Object.entries(c.equipment || {}).forEach(([equipSlot, item]) => item && out.push({ item, where: 'equipment', slot, equipSlot }));
  });
  (profile.chest?.items || []).forEach(item => out.push({ item, where: 'chest', slot: null }));
  (profile.account?.pets?.inventory?.items || []).forEach(item => out.push({ item, where: 'petInventory', slot: null }));
  return out;
}
// Senha NOVA (cadastro): string de 6 a 128, nao pode ser so espacos.
// Login de conta antiga NAO passa por esta regra (senha antiga pode ser
// maior ou so espacos; quebrar o login dela seria perder a conta).
function validateNewPassword(password) {
  if (typeof password !== 'string' || password.length < 6 || password.length > 128 || password.trim() === '')
    return { ok: false, field: 'password', code: 'invalid_password', reason: 'Senha precisa ter de 6 a 128 caracteres e não pode ser só espaços.' };
  return { ok: true };
}
function validateAccountInput(login, password) {
  const cleanLogin = typeof login === 'string' ? login.trim() : '';
  if (!/^[A-Za-z0-9_.-]{3,24}$/.test(cleanLogin)) return { ok: false, field: 'login', code: 'invalid_login', reason: 'Login precisa ter de 3 a 24 letras, números, ponto, hífen ou underline.' };
  const pw = validateNewPassword(password); if (!pw.ok) return pw;
  return { ok: true, login: cleanLogin, key: cleanLogin.toLowerCase() };
}
// Cadastro novo (Marcelo, 2026-12-16): Nome, Email, CPF obrigatorio,
// data de nascimento de maior de 18, declaracao de maioridade, Senha e
// Confirmacao. Conta existente incompleta completa no login antes de
// entrar no mundo, sem apagar progresso. Nome/email/CPF ficam em
// account.private (fora do perfil publico/sincronizado): nunca vao para
// ranking, health, broadcast nem log, e o CPF so sai mascarado para o
// dono. A data de nascimento NAO fica guardada: o servidor valida e
// guarda so a confirmacao em account.eligibility (nivel da conta, p/
// sobreviver a rollback de codigo antigo, que descarta campo desconhecido
// dentro de private mas preserva campo desconhecido no nivel da conta).
function validatePersonName(name) {
  if (typeof name !== 'string') return { ok: false, field: 'name', code: 'invalid_name', reason: 'Informe seu nome.' };
  // clean() remove <> e controles: nome nunca vira HTML em toast/painel.
  const cleanName = clean(name, 80).replace(/\s+/g, ' ');
  if (cleanName.length < 2 || !/[A-Za-zÀ-ÖØ-öø-ÿ]/.test(cleanName)) return { ok: false, field: 'name', code: 'invalid_name', reason: 'Informe seu nome.' };
  return { ok: true, name: cleanName };
}
// Email por allowlist: sem < > " ' espacos nem controles, tipo string,
// formato razoavel (local sem ponto nas pontas nem ponto duplo, dominio
// com rotulos validos e TLD de letras). Nao e verificacao de entrega:
// sem provedor de email, posse do email NAO e comprovada (lacuna aberta,
// ver AUTH-CADASTRO.md).
const EMAIL_RE = /^[a-z0-9.!#$%&*+\/=?^_`{|}~-]+@[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?(?:\.[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?)*\.[a-z]{2,63}$/;
function validateEmail(email) {
  if (typeof email !== 'string') return { ok: false, field: 'email', code: 'invalid_email', reason: 'Informe um email válido.' };
  const cleanEmail = email.trim().toLowerCase();
  const local = cleanEmail.split('@')[0] || '';
  if (cleanEmail.length < 6 || cleanEmail.length > 254 || local.length > 64 ||
      local.startsWith('.') || local.endsWith('.') || cleanEmail.includes('..') || !EMAIL_RE.test(cleanEmail))
    return { ok: false, field: 'email', code: 'invalid_email', reason: 'Informe um email válido.' };
  return { ok: true, email: cleanEmail };
}
// CPF obrigatorio no cadastro e na completacao. Formato estrito: string,
// so 11 digitos ou 000.000.000-00. Letra/simbolo no meio nao e "limpo"
// em silencio, e numero JSON nao vira CPF.
function validateCpf(cpf) {
  if (cpf === undefined || cpf === null || (typeof cpf === 'string' && cpf.trim() === ''))
    return { ok: false, field: 'cpf', code: 'cpf_required', reason: 'Informe seu CPF.' };
  if (typeof cpf !== 'string' || !/^(?:\d{11}|\d{3}\.\d{3}\.\d{3}-\d{2})$/.test(cpf.trim()))
    return { ok: false, field: 'cpf', code: 'invalid_cpf', reason: 'CPF inválido. Confira os números.' };
  const digits = cpf.trim().replace(/\D/g, '');
  if (digits.length !== 11 || /^(\d)\1{10}$/.test(digits))
    return { ok: false, field: 'cpf', code: 'invalid_cpf', reason: 'CPF inválido. Confira os números.' };
  const checkDigit = len => {
    let sum = 0;
    for (let i = 0; i < len; i++) sum += Number(digits[i]) * (len + 1 - i);
    const rest = (sum * 10) % 11;
    return rest === 10 ? 0 : rest;
  };
  if (checkDigit(9) !== Number(digits[9]) || checkDigit(10) !== Number(digits[10]))
    return { ok: false, field: 'cpf', code: 'invalid_cpf', reason: 'CPF inválido. Confira os números.' };
  return { ok: true, cpf: digits };
}
// Leitura tolerante do CPF ja gravado: invalido/ausente vira pendente,
// nunca derruba a conta nem o banco.
const storedCpfOf = account => {
  const v = validateCpf(account?.private?.cpf);
  return v.ok ? v.cpf : null;
};
const maskCpf = cpf => cpf ? '***.***.***-' + String(cpf).slice(-2) : null;
// Idade pela data civil de America/Sao_Paulo, so com inteiros (sem
// Date.parse solto): quem faz 18 hoje entra, quem faz amanha nao.
// Nascido em 29 de fevereiro completa ano em 1 de marco em ano nao
// bissexto. Data futura, inexistente, fora de AAAA-MM-DD estrito ou
// idade acima de 120 sao invalidas. A data nunca e gravada.
const isLeapYear = y => (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
function saoPauloToday(now = Date.now()) {
  const parts = new Intl.DateTimeFormat('en-US', { timeZone: 'America/Sao_Paulo', year: 'numeric', month: '2-digit', day: '2-digit' }).formatToParts(now);
  const get = type => Number(parts.find(part => part.type === type)?.value);
  return { year: get('year'), month: get('month'), day: get('day') };
}
const compareCivilDate = (a, b) => (a.year - b.year) || (a.month - b.month) || (a.day - b.day);
function anniversaryDate(birth, years) {
  const year = birth.year + years;
  if (birth.month === 2 && birth.day === 29 && !isLeapYear(year)) return { year, month: 3, day: 1 };
  return { year, month: birth.month, day: birth.day };
}
function validateBirthDate(value, now = Date.now()) {
  if (value === undefined || value === null || (typeof value === 'string' && value.trim() === ''))
    return { ok: false, field: 'birthDate', code: 'birth_date_required', reason: 'Informe sua data de nascimento.' };
  const invalid = { ok: false, field: 'birthDate', code: 'invalid_birth_date', reason: 'Data de nascimento inválida. Confira a data.' };
  if (typeof value !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(value)) return invalid;
  const birth = { year: Number(value.slice(0, 4)), month: Number(value.slice(5, 7)), day: Number(value.slice(8, 10)) };
  const daysInMonth = [31, isLeapYear(birth.year) ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
  if (birth.month < 1 || birth.month > 12 || birth.day < 1 || birth.day > daysInMonth[birth.month - 1]) return invalid;
  const today = saoPauloToday(now);
  if (compareCivilDate(birth, today) > 0) return invalid; // futura
  if (compareCivilDate(anniversaryDate(birth, 121), today) <= 0) return invalid; // idade acima de 120
  if (compareCivilDate(anniversaryDate(birth, 18), today) > 0)
    return { ok: false, field: 'birthDate', code: 'underage', reason: 'Você precisa ter 18 anos ou mais para jogar.' };
  return { ok: true };
}
function validateAdultDeclaration(value) {
  if (value !== true)
    return { ok: false, field: 'adultDeclaration', code: 'adult_declaration_required', reason: 'Confirme a declaração de maioridade para continuar.' };
  return { ok: true };
}
const ADULT_RULE_VERSION = 1;
function makeEligibility(source) {
  return { adultDeclaredAt: new Date().toISOString(), adultRuleVersion: ADULT_RULE_VERSION, source };
}
// Normalize tolerante: eligibility invalida vira pendente, nunca conta
// invalida. So os tres campos conhecidos sobrevivem.
function normalizeEligibility(raw) {
  if (!isObj(raw)) return null;
  if (raw.adultRuleVersion !== ADULT_RULE_VERSION) return null;
  if (raw.source !== 'register' && raw.source !== 'completion') return null;
  if (typeof raw.adultDeclaredAt !== 'string' ||
      !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,3})?(Z|[+-]\d{2}:\d{2})$/.test(raw.adultDeclaredAt) ||
      !Number.isFinite(Date.parse(raw.adultDeclaredAt))) return null;
  return { adultDeclaredAt: raw.adultDeclaredAt, adultRuleVersion: ADULT_RULE_VERSION, source: raw.source };
}
function accountMissingFields(account) {
  const missing = [];
  if (!storedCpfOf(account)) missing.push('cpf');
  if (!normalizeEligibility(account?.eligibility)) missing.push('birthDate');
  return missing;
}
const accountProfileComplete = account => accountMissingFields(account).length === 0;
// Visao do dono da conta (auth/me): nome/email proprios, CPF so
// mascarado, nunca CPF completo nem data de nascimento.
function accountPrivatePublic(account) {
  const priv = isObj(account?.private) ? account.private : {};
  const cpf = storedCpfOf(account);
  const missingFields = accountMissingFields(account);
  return { name: priv.name || null, email: priv.email || null, exclusiveDualblade: accountCanUseDualblade(account), hasCpf: !!cpf, cpfMasked: maskCpf(cpf),
    adultDeclared: !!normalizeEligibility(account?.eligibility),
    mustChangePassword: account?.mustChangePassword === true,
    profileComplete: missingFields.length === 0, missingFields };
}
const CPF_MASK_RE = /^\*\*\*\.\*\*\*\.\*\*\*-\d{2}$/;
function normalizePrivateDetails(raw) {
  if (!isObj(raw)) return null;
  const name = validatePersonName(raw.name), email = validateEmail(raw.email), cpf = validateCpf(raw.cpf);
  const out = { name: name.ok ? name.name : null, email: email.ok ? email.email : null, cpf: cpf.ok ? cpf.cpf : null };
  // Auditoria de troca de CPF sobrevive a reload/migracao (so mascarado,
  // formato exato de mascara: CPF completo adulterado na carga nao fica).
  if (Array.isArray(raw.cpfAudit)) {
    const exactMask = v => typeof v === 'string' && CPF_MASK_RE.test(v) ? v : null;
    out.cpfAudit = raw.cpfAudit.filter(isObj).slice(-20).map(e => ({
      at: clean(e.at, 40), action: 'cpf-change',
      previousMasked: exactMask(e.previousMasked), newMasked: exactMask(e.newMasked),
    })).filter(e => e.at && (e.previousMasked || e.newMasked));
    if (!out.cpfAudit.length) delete out.cpfAudit;
  }
  // Auditoria de senha do dashboard sobrevive a reload/migracao. So
  // metadados: senha temporaria/definitiva nunca entra aqui nem em log.
  if (Array.isArray(raw.passwordAudit)) {
    out.passwordAudit = raw.passwordAudit.filter(isObj).slice(-20).map(e => ({
      at: clean(e.at, 40),
      action: ['admin-temporary-password', 'password-changed'].includes(e.action) ? e.action : null,
      source: clean(e.source, 40) || null,
      adminLogin: clean(e.adminLogin, 80) || null,
    })).filter(e => e.at && e.action);
    if (!out.passwordAudit.length) delete out.passwordAudit;
  }
  return (out.name || out.email || out.cpf) ? out : null;
}
const emailKeyOf = account => typeof account?.private?.email === 'string' ? account.private.email.trim().toLowerCase() : null;
// Login aceita email, login interno, nome de personagem vivo ou morto
// (memorial/tombstone, para permadeath nao trancar a conta) ou nome da
// conta (Marcelo 2026-12-16). Nome de personagem e unico entre vivos;
// nome da conta NAO e unico, entao pode gerar varios candidatos: quem
// decide e a senha (scrypt igual). Login/email exato tem prioridade sobre
// personagem/nome repetido: candidato secundario com a mesma senha nao pode
// trancar a conta exata. Ambiguidade so recusa dentro da mesma prioridade.
// Teto de candidatos limita custo de scrypt por tentativa (rate limit
// de falha continua valendo por identificador e por IP).
const normalizeLoginName = value => String(value || '').normalize('NFD')
  .replace(/[\u0300-\u036f]/g, '').trim().toLowerCase().replace(/\s+/g, ' ');
// Identidade de personagem p/ exclusao/tombstone (Marcelo, 2026-12-17:
// Kazuto Kirigaya voltava apos apagar). createdAt e a identidade forte,
// mas personagem antigo pode nao ter createdAt no espelho local e o
// servidor atribuia um novo ao normalizar: exigir igualdade exata fazia
// a exclusao explicita ser recusada e o merge restaurar o personagem.
// Nome+classe conferem a identidade quando um dos lados nao tem
// createdAt; com os dois presentes, createdAt diferente e outro
// personagem (recriar o mesmo nome depois nao e bloqueado).
const characterIdentityMatches = (a, b) => !!a && !!b &&
  normalizeLoginName(a.name) === normalizeLoginName(b.name) &&
  (!a.classId || !b.classId || a.classId === b.classId) &&
  !(Number.isFinite(a.createdAt) && a.createdAt > 0 &&
    Number.isFinite(b.createdAt) && b.createdAt > 0 && a.createdAt !== b.createdAt);
const tombstoneMatchesCharacter = (t, accountKey, char, slot = null) => !!t && !!char &&
  t.accountKey === accountKey && characterIdentityMatches(t, char) &&
  // Personagem recriado depois da morte/exclusao e outra identidade,
  // mesmo se a lapide antiga nao guardou createdAt (SECUPRETO vivo no
  // ranking, mas tela de criar): lapide anterior ao nascimento nao
  // esconde, nao bloqueia e nao apaga o personagem atual.
  !(Number.isFinite(char.createdAt) && char.createdAt > 0 &&
    Number.isFinite(Date.parse(t.at)) && char.createdAt > Date.parse(t.at)) &&
  (Number.isFinite(t.createdAt) && t.createdAt > 0 && Number.isFinite(char.createdAt) && char.createdAt > 0
    ? t.createdAt === char.createdAt
    : slot === null || !Number.isInteger(t.slotIndex) || t.slotIndex === slot);
const deletionEntryAt = entry => Number.isFinite(entry?.at) ? entry.at
  : (Number.isFinite(Date.parse(entry?.at)) ? Date.parse(entry.at) : null);
// Marca antiga nao apaga personagem recriado depois dela, mesmo nome/
// classe/slot e mesmo sem createdAt na marca: `at` anterior ao
// nascimento do vivo prova que a marca e de outra identidade.
const explicitDeletionMatches = (entry, old, slot) => !!entry && !!old &&
  (entry.slot === slot || entry.slotIndex === slot) &&
  !(Number.isFinite(old.createdAt) && old.createdAt > 0 &&
    Number.isFinite(deletionEntryAt(entry)) && old.createdAt > deletionEntryAt(entry)) &&
  ((Number.isFinite(entry.createdAt) && entry.createdAt > 0 && entry.createdAt === old.createdAt) ||
    characterIdentityMatches(entry, old));
const LOGIN_CANDIDATE_LIMIT = 8;
function loginCandidateTiers(accounts, identifier, memorial = [], tombstones = []) {
  const raw = String(identifier || '').trim();
  if (!raw || raw.length > 254) return [];
  const tiers = [[], [], []], seen = new Set();
  let total = 0;
  const push = (tier, key) => {
    if (key && accounts[key] && !seen.has(key) && total < LOGIN_CANDIDATE_LIMIT) {
      seen.add(key); tiers[tier].push(key); total++;
    }
  };
  if (raw.includes('@')) {
    const email = raw.toLowerCase();
    for (const [key, account] of Object.entries(accounts)) if (emailKeyOf(account) === email) push(0, key);
    return tiers.filter(tier => tier.length);
  }
  const lower = raw.toLowerCase();
  if (/^[A-Za-z0-9_.-]{3,24}$/.test(raw)) push(0, lower);
  for (const [key, account] of Object.entries(accounts))
    if (typeof account?.login === 'string' && account.login.toLowerCase() === lower) push(0, key);
  const wanted = normalizeLoginName(raw);
  if (wanted.length >= 2) {
    for (const [key, account] of Object.entries(accounts))
      if ((account?.profile?.characters || []).some(c => c && normalizeLoginName(c.name) === wanted)) push(1, key);
    // Personagem morto some dos slots: sem isto, quem entrava pelo nome
    // dele fica trancado fora da propria conta apos o permadeath.
    for (const [key, account] of Object.entries(accounts))
      if ((account?.profile?.memorial || []).some(m => m && normalizeLoginName(m.name) === wanted)) push(1, key);
    for (const entry of [...(Array.isArray(memorial) ? memorial : []), ...(Array.isArray(tombstones) ? tombstones : [])]) {
      if (!entry || normalizeLoginName(entry.name) !== wanted) continue;
      if (entry.accountKey && accounts[entry.accountKey]) push(1, entry.accountKey);
      else if (entry.accountId) {
        const found = Object.entries(accounts).find(([, account]) => account?.id === entry.accountId);
        if (found) push(1, found[0]);
      }
    }
    for (const [key, account] of Object.entries(accounts))
      if (normalizeLoginName(account?.private?.name) === wanted) push(2, key);
  }
  return tiers.filter(tier => tier.length);
}
function loginCandidateKeys(accounts, identifier, memorial = [], tombstones = []) {
  return loginCandidateTiers(accounts, identifier, memorial, tombstones).flat();
}
function hashServerPassword(password, salt) { return crypto.scryptSync(String(password), salt, 64, { N: 16384, r: 8, p: 1 }).toString('hex'); }
// Login/cadastro usam scrypt assincrono: a versao sincrona bloqueava o
// event loop inteiro (tick, health e outros logins) por tentativa.
function hashServerPasswordAsync(password, salt) {
  return new Promise((resolve, reject) => crypto.scrypt(String(password), salt, 64,
    { N: 16384, r: 8, p: 1 }, (err, key) => err ? reject(err) : resolve(key.toString('hex'))));
}
function passwordMatches(password, account) {
  const expected = Buffer.from(account.hash, 'hex');
  const actual = Buffer.from(hashServerPassword(password, account.salt), 'hex');
  return expected.length === actual.length && crypto.timingSafeEqual(expected, actual);
}
async function passwordMatchesAsync(password, account) {
  const expected = Buffer.from(account.hash, 'hex');
  const actual = Buffer.from(await hashServerPasswordAsync(password, account.salt), 'hex');
  return expected.length === actual.length && crypto.timingSafeEqual(expected, actual);
}
// Recuperacao de senha: token aleatorio so vai no email; banco guarda
// apenas sha256(token), validade curta e uso unico (campo apagado no uso).
function normalizePasswordReset(raw) {
  if (!isObj(raw) || !/^[0-9a-f]{64}$/.test(String(raw.tokenHash || '')) ||
      !Number.isFinite(raw.expiresAt) || !Number.isFinite(raw.createdAt)) return null;
  return { tokenHash: raw.tokenHash, createdAt: raw.createdAt, expiresAt: raw.expiresAt };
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
  ...(isObj(src.glorysOrders) && Object.keys(src.glorysOrders).length ? { glorysOrders: src.glorysOrders } : {}),
  ...(isObj(src.glorysWithdrawals) && Object.keys(src.glorysWithdrawals).length ? { glorysWithdrawals: src.glorysWithdrawals } : {}),
  ...(isObj(src.glorysLedger) ? { glorysLedger: src.glorysLedger } : {}),
  ...(Array.isArray(src.deathLogs) && src.deathLogs.length ? { deathLogs: src.deathLogs } : {}),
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
  if (account.private !== undefined && account.private !== null && !isObj(account.private)) return false;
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
      profile, ...(normalizePrivateDetails(account.private) ? { private: normalizePrivateDetails(account.private) } : {}),
      // eligibility valida entra no checksum legado: store antigo sem o
      // campo mantem o checksum de sempre, e rollback nao perde a
      // confirmacao de maioridade gravada no nivel da conta.
      ...(normalizeEligibility(account.eligibility) ? { eligibility: normalizeEligibility(account.eligibility) } : {}), revision: Number.isInteger(account.revision) && account.revision >= 0 ? account.revision : 0,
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
  if (pointInDecorSolid(x, y, 30)) return false; // home/spawn fora de tronco/pedra (espelho no cliente, paridade do plano)
  if (Math.hypot(x - biome.x, y - biome.y) > biome.r - 70) return false;
  if (Math.hypot(x - biome.landing.x, y - biome.landing.y) < 578) return false; // igual cliente v3
  if (biome.bossBiome && Math.hypot(x - BOSS_HOME.x, y - BOSS_HOME.y) < BOSS_DOME.r + 306) return false;
  if (biome.bossBiome) {
    const ax = biome.landing.x, ay = biome.landing.y, bx = BOSS_HOME.x, by = BOSS_HOME.y;
    const dx = bx - ax, dy = by - ay, t = Math.max(0, Math.min(1, ((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy)));
    if (Math.hypot(x - (ax + dx * t), y - (ay + dy * t)) < 714) return false;
  }
  return true;
}
// Distribuicao de nivel dos comuns (Marcelo 2026-12-17, correcao): bem
// equilibrada, leve peso na entrada: minimo/+1/+2 = 14/15/15 e o resto
// caindo devagar ate 7 no teto. Tabela exata p/ faixa de 10 niveis e 120
// comuns; cliente espelha esta mesma tabela/algoritmo.
const COMMON_LEVEL_COUNTS = [14, 15, 15, 14, 13, 12, 11, 10, 9, 7]; // soma 120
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
  // Igual spawnDepthNorm do cliente: projecao no eixo landing->fundo / 2r.
  return clamp(((x - biome.landing.x) * biome.ux + (y - biome.landing.y) * biome.uy) / (2 * biome.r), 0, 1);
}
function spawnPlanForBiome(biome) {
  if (biome.bossBiome) return []; // Terras do Calice: so o Mestre Kaito, nenhum mob de spawn.
  // Algoritmo v3 IDENTICO ao cliente (seed, entrada perto do landing com
  // nivel minimo, guardas 2040/2550, deck preservado): mesmo netId aponta
  // para o mesmo mob (posicao/tipo/nivel/categoria) nos dois lados.
  const rng = spawnSeededRng('wohg-spawn-v3:' + biome.id);
  const minSep = Math.sqrt(Math.PI * biome.r * biome.r / SPAWN_PER_BIOME) * .70, positions = [];
  for (let i = 0; i < SPAWN_PER_BIOME; i++) {
    const baseAngle = i * 2.399963229728653 + rng() * .35;
    const baseRadius = biome.r * .94 * Math.sqrt((i + .5) / SPAWN_PER_BIOME);
    let best = null;
    for (let attempt = 0; attempt < 110; attempt++) {
      let x, y;
      if (i < 8 && attempt < 64) {
        const dist = 612 + i * 94 + (rng() - .5) * 272, lat = (rng() - .5) * 1292;
        x = biome.landing.x + biome.ux * dist + biome.vx * lat; y = biome.landing.y + biome.uy * dist + biome.vy * lat;
      } else if (attempt < 64) {
        const jitter = minSep * (attempt < 24 ? .34 : .72);
        const r = clamp(baseRadius + (rng() - .5) * jitter * 2, 0, biome.r * .95);
        const a = baseAngle + (rng() - .5) * (jitter / Math.max(180, r));
        x = biome.x + Math.cos(a) * r; y = biome.y + Math.sin(a) * r;
      } else {
        const r = biome.r * .94 * Math.sqrt(rng()), a = rng() * Math.PI * 2;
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
  const depthOf = p => biomeDepth(biome, p.x, p.y);
  const byDepth = positions.map((p, i) => ({ i, depth: depthOf(p), key: depthOf(p) + (rng() - .5) * .44 })).sort((a, b) => a.key - b.key);
  const categoryOf = new Array(SPAWN_PER_BIOME).fill('common');
  const deepPool = byDepth.filter(e => e.depth >= .35);
  const specialCount = SPAWN_CATEGORY_QUOTA.elite + SPAWN_CATEGORY_QUOTA.mini + SPAWN_CATEGORY_QUOTA.boss;
  const specialPicks = [];
  for (let k = 0; k < specialCount && deepPool.length; k++) specialPicks.push(deepPool[Math.min(deepPool.length - 1, Math.floor((k + .5) * deepPool.length / specialCount))]);
  const specialCats = spawnShuffle([...Array(SPAWN_CATEGORY_QUOTA.elite).fill('elite'), ...Array(SPAWN_CATEGORY_QUOTA.mini).fill('mini')], rng);
  specialPicks.forEach((e, k) => { categoryOf[e.i] = k >= specialPicks.length - SPAWN_CATEGORY_QUOTA.boss ? 'boss' : specialCats[k]; });
  const commonOrder = byDepth.filter(e => categoryOf[e.i] === 'common');
  const commonLevels = [];
  COMMON_LEVEL_COUNTS.forEach((count, offset) => { const lvl = Math.min(biome.maxLevel, biome.minLevel + offset); for (let k = 0; k < count; k++) commonLevels.push(lvl); });
  while (commonLevels.length < commonOrder.length) commonLevels.push(biome.maxLevel);
  commonLevels.length = commonOrder.length; commonLevels.sort((a, b) => a - b);
  const levelOf = new Array(SPAWN_PER_BIOME);
  commonOrder.forEach((e, rank) => { levelOf[e.i] = commonLevels[rank]; });
  const landingDist = positions.map(p => Math.hypot(p.x - biome.landing.x, p.y - biome.landing.y));
  for (let i = 0; i < SPAWN_PER_BIOME; i++) {
    if (landingDist[i] <= 2550 && categoryOf[i] !== 'common') {
      let j = -1; for (let k = 0; k < SPAWN_PER_BIOME; k++) if (landingDist[k] > 2550 && categoryOf[k] === 'common' && (j < 0 || landingDist[k] > landingDist[j])) j = k;
      if (j >= 0) { categoryOf[j] = categoryOf[i]; categoryOf[i] = 'common'; levelOf[i] = levelOf[j]; }
    }
  }
  for (let i = 0; i < SPAWN_PER_BIOME; i++) {
    // Entrada (<=2040 do landing) so comum minimo/+1: com deck equilibrado
    // o minimo sozinho (14) nao cobre as ~22 posicoes da entrada.
    if (landingDist[i] <= 2040 && categoryOf[i] === 'common' && levelOf[i] > biome.minLevel + 1) {
      let j = -1; for (let k = 0; k < SPAWN_PER_BIOME; k++) if (landingDist[k] > 2040 && categoryOf[k] === 'common' && levelOf[k] <= biome.minLevel + 1 && (j < 0 || landingDist[k] > landingDist[j])) j = k;
      if (j >= 0) { const tmp = levelOf[i]; levelOf[i] = levelOf[j]; levelOf[j] = tmp; }
    }
  }
  const typeDeck = spawnShuffle(Array.from({ length: SPAWN_PER_BIOME }, (_, i) => biome.types[i % biome.types.length]), rng);
  return positions.map((p, i) => ({ x: p.x, y: p.y, level: categoryLevelFor(biome, levelOf[i] ?? biome.minLevel, categoryOf[i]), type: typeDeck[i], category: categoryOf[i] }));
}
function rollMonsterCategory(rng, counts = {}) {
  const roll = rng();
  let category = roll < 1 / 130 ? 'boss' : roll < 4 / 130 ? 'mini' : roll < 10 / 130 ? 'elite' : 'common'; // quotas 1/3/6 de 130
  const cap = { elite: SPAWN_CATEGORY_QUOTA.elite, mini: SPAWN_CATEGORY_QUOTA.mini, boss: SPAWN_CATEGORY_QUOTA.boss };
  while (category !== 'common' && (counts[category] || 0) >= cap[category])
    category = category === 'boss' ? 'mini' : category === 'mini' ? 'elite' : 'common';
  return category;
}
function rollRespawnIdentity(biome, siblings, rng, exclude = null, depth = null, deadCategory = null) {
  // Deficit de quota/deck igual cliente: vivos + mortos com pendingSpawn.
  const counts = { common: 0, elite: 0, mini: 0, boss: 0 }, levelCounts = {};
  for (const m of siblings || []) {
    if (m === exclude || m.boss) continue;
    const cat = (m.deadUntil > Date.now() && m.pendingSpawn?.category) || m.category || 'common';
    if (counts[cat] !== undefined) counts[cat]++;
    if (cat === 'common') { const lvl = (m.deadUntil > Date.now() && m.pendingSpawn?.level) || m.level; levelCounts[lvl] = (levelCounts[lvl] || 0) + 1; }
  }
  const deficits = Object.keys(counts).map(cat => [cat, Math.max(0, (SPAWN_CATEGORY_QUOTA[cat] || 0) - counts[cat])]).filter(([, d]) => d > 0);
  let category;
  if (deadCategory && deficits.some(([cat]) => cat === deadCategory)) category = deadCategory;
  else if (deficits.length) {
    let roll = rng() * deficits.reduce((sum, [, d]) => sum + d, 0); category = deficits[deficits.length - 1][0];
    for (const [cat, d] of deficits) { roll -= d; if (roll < 0) { category = cat; break; } }
  } else category = 'common';
  if (depth !== null && depth < .35) category = 'common';
  let baseLevel = biome.minLevel;
  if (category === 'common' && biome.maxLevel > biome.minLevel) {
    const weights = COMMON_LEVEL_COUNTS.map((deck, offset) => {
      const lvl = biome.minLevel + offset, deficit = Math.max(0, deck - (levelCounts[lvl] || 0));
      const depthBias = depth === null ? 1 : Math.max(.08, 1 - Math.abs(depth - (offset + .5) / COMMON_LEVEL_COUNTS.length) * 1.6);
      return deficit * depthBias;
    });
    const total = weights.reduce((a, b) => a + b, 0);
    if (total > 0) { let roll = rng() * total; for (let offset = 0; offset < weights.length; offset++) { roll -= weights[offset]; if (roll < 0) { baseLevel = biome.minLevel + offset; break; } baseLevel = biome.minLevel + offset; } }
    else baseLevel = biome.minLevel + Math.floor(rng() * (biome.maxLevel - biome.minLevel + 1));
  }
  return { type: biome.types[Math.floor(rng() * biome.types.length)], level: categoryLevelFor(biome, baseLevel, category), category };
}
function respawnDelayMs(category, rng, options = {}) {
  if (category === 'mapBoss') return options.bossRespawnMs ?? KAITO_RESPAWN_MS;
  if (category === 'common' && Number.isFinite(options.monsterRespawnMs))
    return Math.round(options.monsterRespawnMs * (0.75 + rng() * 0.5));
  if (category !== 'common' && Number.isFinite(options.eliteRespawnMs))
    return Math.round(options.eliteRespawnMs * (category === 'elite' ? 1 : category === 'mini' ? 3 : 8) * (0.75 + rng() * 0.5));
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
    const landingDist = Math.hypot(x - biome.landing.x, y - biome.landing.y);
    if (plan && plan.category !== 'common' && landingDist <= 2550) continue;
    if (plan && plan.category === 'common' && plan.level > biome.minLevel + 1 && landingDist <= 2040) continue; // entrada so minimo/+1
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
    const agility = monsterAgilityDerived(type, level, cat);
    const baseName = base.boss ? base.name : (biome.names[type] || base.name);
    const m = {
      netId: 'm' + list.length, type, biome: biome.id, baseName,
      name: monsterDisplayName(baseName, cat), category: cat, stars: monsterStars(cat),
      level, elite: cat !== 'common' && cat !== 'mapBoss', boss: !!base.boss, x, y, homeX: x, homeY: y,
      hp: Math.round(stats.hp * (base.boss ? bossHpMultiplier : 1)), maxHp: Math.round(stats.hp * (base.boss ? bossHpMultiplier : 1)),
      damage: stats.damage, defense: stats.defense, xp: stats.xp,
      speed: base.speed * MONSTER_CATEGORIES[cat].speed * agility.moveMult, range: base.range, radius: base.radius * MONSTER_CATEGORIES[cat].radius,
      agility: agility.agility, agilityMoveMult: agility.moveMult, agilityAttackMult: agility.attackMult, attackCooldownMs: agility.attackCooldownMs,
      attackCd: agility.attackCooldownMs / 1000, windup: base.windup, ranged: !!base.ranged, aggro: (base.aggro + level * 1.2) * (MONSTER_CATEGORIES[cat].aggroMult || 1),
      deadUntil: 0, killerId: null, targetId: null, nextAttackAt: 0, pendingAttack: null, heat: 0, heatTier: 1, baseSpeed: base.speed, baseAttackCd: base.attackCd, baseDamage: stats.damage, baseWindup: base.windup,
      pendingSpawn: null, deathX: null, deathY: null, respawnRetries: 0, threat: new Map(), tauntUntil: 0, tauntTargetId: null,
      contribAccount: new Map(), contribParty: new Map(), participants: new Map(), lastDamageAt: 0, state: 'idle',
      wanderTarget: null, wanderTargetAt: 0, wanderMoving: false, faceAngle: 0, moveAngle: 0,
      wanderPauseUntil: Date.now() + (list.length * 733) % 4000, // spawn dessincronizado, sem pulso coletivo
      lastMonsterSyncAt: 0, returnStuckMs: 0, stuckSide: 1,
    };
    list.push(m); monsters.set(m.netId, m);
    return m;
  };
  for (const biome of BIOMES)
    for (const plan of spawnPlanForBiome(biome)) push(plan.type, plan.x, plan.y, plan.level, plan.category, biome);
  push('ogre', BOSS_HOME.x, BOSS_HOME.y, 50, 'mapBoss', BOSS_BIOME);
  return monsters;
}

export { PERMADEATH_ENABLED, PARTY_XP_LEVEL_RANGE, LOW_MOB_XP_MULT, partyXpInLeaderRange, levelDiffModifiers, validateBirthDate, validateCpf, normalizeEligibility, accountMissingFields, DROP_DIFFICULTY, DROP_RATE_MULT, POTION_DROP_RATE, EQUIPMENT_DROP_RATE, dropRates, dropChanceAtLeastOne, rollDrop, rollDrops, rollRarity, RARITY_ORDER, BIOME_RARITY_CAPS, biomeRarityCap, capRarityForBiome, makeItem, makeSpecialItem, MAX_DROPS_PER_PLAYER_PER_MOB, MONSTER_CATEGORIES, MONSTER_TYPES, monsterAgilityDerived, monsterAutoAttackCooldownMs, respawnDelayMs, PET_MODES, PET_SKILLS, petSkillFor, petSkillManaCost, petDropBonusActive, petSpeedBonusActive, petMarkDamageMult, applyPetMark, applyPetRoot, applyPetVenom, petVenomMoveMult, petVenomAttackCooldownMult, petCritBonus, petReflectAmount, consumePetFreeSkill, absorbPetShield, PET_SKILL_DAMAGE_RATIO, PET_SKILL_MANA, PET_SKILL_COOLDOWN_MS, PET_ATTACK_RANGE, normalizePetMode, petVitalsDerived, petDerivedAttrs, petAttackSpeedMult, petAttackSpeedCapForMap, PET_BASE_HP, PET_BASE_MANA, PET_HP_PER_VITALITY, PET_HP_PER_LEVEL, PET_MANA_PER_LEVEL, PET_MANA_GROWTH_PER_LEVEL, PET_DEFENSE_PER_VITALITY, PET_DEFENSE_MAX_REDUCTION, PLAYER_DEFENSE_MAX_REDUCTION, WARRIOR_DEFENSE_MAX_REDUCTION, DEFENSE_REDUCTION_PER_POINT, PLAYER_DEFENSE_FOR_CAP, WARRIOR_DEFENSE_FOR_CAP, PET_VITALITY_FOR_CAP, PET_DEFENSE_FOR_CAP, PET_DEFENSE_REDUCTION_PER_POINT, defenseReductionCapForClass, defenseDamageMultFor, petDamageAfterDefense, DUALBLADE_STRENGTH_DAMAGE_PER_POINT, ATTACK_SPEED_VERSION, ATTACK_SPEED_CAP_PER_MAP, ATTACK_SPEED_MAX_MAP, ATTACK_SPEED_MAX, ATTACK_SPEED_DEX_CAPS, ATTACK_SPEED_DEX_FOR_CAP, attackSpeedCapForMap, rawAttackSpeedFromDex, attackSpeedMultiplier, derived, PET_DOWN_MS, PET_DOWN_CITY_MS, PET_AGILITY_FOR_CAP, petFollowDest, petMovementStep, petXpForLevel, petAliveForXp, grantPetXp, emptyPets, normalizePets, projectileSegmentHitT, DAILY_XP_BONUS_MULT, DAILY_XP_BONUS_DURATION_MS, DAILY_XP_BONUS_TIME_ZONE, dailyXpBonusDayKey, dailyXpBonusAddDays, dailyXpBonusDayStartMs, normalizeDailyXpBonus, rollDailyXpBonus, dailyXpBonusPublicState };
export function createGameServer(options = {}) {
  const dataFile = options.dataFile || process.env.WOHG_DATA_FILE || path.join(ROOT, 'server-data.json');
  const externalUrl = String(options.upstashUrl || process.env.UPSTASH_REDIS_REST_URL || process.env.KV_REST_API_URL || '').replace(/\/$/, '');
  const externalToken = options.upstashToken || process.env.UPSTASH_REDIS_REST_TOKEN || process.env.KV_REST_API_TOKEN || '';
  const adminToken = String(options.adminToken || process.env.WOHG_ADMIN_TOKEN || '');
  // Force wipe unico (Marcelo 2026-12-16): so roda se WOHG_FORCE_WIPE_ID
  // estiver definido e diferente do marcador gravado em world.wipeId.
  // Depois do wipe o marcador fica no store vazio, entao reboot/deploy com
  // a mesma variavel NAO apaga contas novas. Trocar o id = novo wipe.
  const forceWipeId = String(options.forceWipeId || process.env.WOHG_FORCE_WIPE_ID || '').trim();
  const validWipeId = v => /^[A-Za-z0-9][A-Za-z0-9._:-]{2,79}$/.test(String(v || ''));
  // Dashboard admin com login/senha (Marcelo 2026-12-16): credencial so
  // de variavel do servidor/cofre, nunca no cliente. Senha pode vir como
  // hash scrypt (WOHG_ADMIN_PASSWORD_HASH=scrypt:saltHex:hashHex) ou
  // senha de servidor (WOHG_ADMIN_PASSWORD) comparada em tempo constante.
  const adminLogin = String(options.adminLogin || process.env.WOHG_ADMIN_LOGIN || '').trim();
  const adminPassword = String(options.adminPassword || process.env.WOHG_ADMIN_PASSWORD || '');
  const adminPasswordHash = String(options.adminPasswordHash || process.env.WOHG_ADMIN_PASSWORD_HASH || '').trim();
  const adminLoginConfigured = !!adminLogin && (!!adminPassword || /^scrypt:[0-9a-f]+:[0-9a-f]+$/i.test(adminPasswordHash));
  const adminSessions = new Map(); // sha256(sessao) -> expiresAt (memoria, 8h)
  const fetchImpl = options.fetchImpl || globalThis.fetch;
  const rng = options.random || Math.random;
  const storageMode = externalUrl && externalToken ? 'external' : 'local';
  const externalKeyName = options.externalKey || process.env.WOHG_STORE_KEY || 'wohg:store:v1';
  const backupIntervalMs = Number.isFinite(options.backupIntervalMs) ? options.backupIntervalMs
    : Math.max(0, num(process.env.WOHG_BACKUP_INTERVAL_MS, 6 * 60 * 60 * 1000));
  const retryAttempts = Math.max(1, Math.min(5, Math.round(num(options.retryAttempts, 3))));
  const retryDelayMs = Math.max(0, num(options.retryDelayMs, 250));
  const sessionTtlMs = Number.isFinite(options.sessionTtlMs) ? options.sessionTtlMs : 30 * 24 * 60 * 60 * 1000;
  // Login nunca fica refem da persistencia da sessao (Marcelo,
  // 2026-12-17: senha certa em "Entrando..." infinito p/ todo mundo).
  // Passou disso, a sessao vale em memoria e a gravacao segue atras.
  const sessionPersistTimeoutMs = Number.isFinite(options.sessionPersistTimeoutMs)
    ? Math.max(0, options.sessionPersistTimeoutMs) : 500;
  // Tetos das rotas de auth (auditoria 15 frentes, 2026-12-17): nenhuma
  // espera externa (boot/ready, email, persistencia de sessao, corpo)
  // pode segurar a resposta ate estourar o timeout do cliente.
  const authReadyTimeoutMs = Number.isFinite(options.authReadyTimeoutMs)
    ? Math.max(0, options.authReadyTimeoutMs) : 5000;
  const authPersistTimeoutMs = Number.isFinite(options.authPersistTimeoutMs)
    ? Math.max(0, options.authPersistTimeoutMs) : 1500;
  const passwordResetEmailTimeoutMs = Number.isFinite(options.passwordResetEmailTimeoutMs)
    ? Math.max(0, options.passwordResetEmailTimeoutMs) : 5000;
  const readBodyTimeoutMs = Number.isFinite(options.readBodyTimeoutMs)
    ? Math.max(0, options.readBodyTimeoutMs) : 10000;
  // Handshake de build: cliente velho em cache detecta servidor novo no
  // status e recarrega uma vez; index sai no-store (ver estatico).
  const BUILD_ID = String(options.buildId || process.env.WOHG_BUILD_ID || '20261219-canal-unico');
  const INSTANCE_ID = (process.env.RENDER_INSTANCE_ID || '').slice(-8) || Math.random().toString(36).slice(2,10);
  const BOOT_AT = Date.now();
  let instanceSuperseded = false;
  const instanceDiag = () => ({ instanceId: INSTANCE_ID, bootAt: BOOT_AT, uptimeSec: Math.floor((Date.now()-BOOT_AT)/1000), singleChannel: true, instanceSuperseded });
  // Semaforo de scrypt: no maximo N derivacoes ao mesmo tempo (CPU
  // pequena do Render), fila com teto e prazo. Estourou: 503 tratado,
  // nunca fila infinita segurando login/cadastro/troca/exclusao.
  const scryptConcurrency = Math.max(1, Math.min(16, Math.round(num(options.scryptConcurrency, 4))));
  const scryptQueueLimit = Math.max(0, Math.min(512, Math.round(num(options.scryptQueueLimit, 64))));
  const scryptQueueTimeoutMs = Number.isFinite(options.scryptQueueTimeoutMs)
    ? Math.max(0, options.scryptQueueTimeoutMs) : 8000;
  let scryptActive = 0; const scryptQueue = [];
  function runScrypt(task) {
    return new Promise((resolve, reject) => {
      const entry = { task, resolve, reject, timer: null };
      const start = () => {
        scryptActive++;
        Promise.resolve().then(task).then(resolve, reject).finally(() => {
          scryptActive--;
          const next = scryptQueue.shift();
          if (next) { clearTimeout(next.timer); next.start(); }
        });
      };
      entry.start = start;
      if (scryptActive < scryptConcurrency) return start();
      if (scryptQueue.length >= scryptQueueLimit) {
        const err = new Error('auth ocupado'); err.code = 'AUTH_BUSY'; return reject(err);
      }
      if (scryptQueueTimeoutMs > 0) entry.timer = setTimeout(() => {
        const i = scryptQueue.indexOf(entry);
        if (i >= 0) { scryptQueue.splice(i, 1);
          const err = new Error('auth ocupado'); err.code = 'AUTH_BUSY'; reject(err); }
      }, scryptQueueTimeoutMs);
      if (entry.timer?.unref) entry.timer.unref();
      scryptQueue.push(entry);
    });
  }
  const gatedHashPassword = (password, salt) => runScrypt(() => hashServerPasswordAsync(password, salt));
  const gatedPasswordMatches = (password, account) => runScrypt(() => passwordMatchesAsync(password, account));
  // Headers de proxy so sao confiaveis atras de proxy conhecido: sem
  // WOHG_TRUST_PROXY=1 o IP e o remoteAddress do socket e cf-connecting-ip/
  // X-Forwarded-For sao ignorados (cliente direto nao forja IP p/ fugir
  // de rate limit). No Render (borda Cloudflare + ingress da plataforma)
  // render.yaml liga WOHG_TRUST_PROXY=1 e o cliente real vem de
  // cf-connecting-ip. IP serve p/ rate limit, nunca p/ limitar contas.
  const trustProxy = options.trustProxy !== undefined ? !!options.trustProxy
    : ['1', 'true', 'yes'].includes(String(process.env.WOHG_TRUST_PROXY || '').trim().toLowerCase());
  // Borda do Render = Cloudflare + ingress da plataforma: a cadeia
  // X-Forwarded-For termina no IP COMPARTILHADO do edge, e o cliente
  // real e o penultimo endereco (trust proxy 1). Isso importa p/ rate
  // limit nao agrupar jogadores de redes diferentes no mesmo balde.
  const renderEdge = options.renderEdge !== undefined ? !!options.renderEdge
    : process.env.RENDER === 'true' || !!process.env.RENDER_SERVICE_ID;
  const bossRespawnMs = options.bossRespawnMs ?? KAITO_RESPAWN_MS; // Marcelo 2026-12-18: Kaito volta em 1min
  // Duracao dos buffs: 5 min dano, 10 min XP, 30 min elixir (+30%). Override so
  // por options do processo ou env com trava de teste explicita, para
  // provar expiracao sem esperar minutos. Jogador nao alcanca isso.
  const testBuffMs = process.env.WOHG_ALLOW_TEST_HOOKS === '1' ? num(process.env.WOHG_TEST_BUFF_MS, 0) : 0;
  const PRIEST_DAMAGE_BUFF_MS = options.priestDamageBuffMs ?? (testBuffMs > 0 ? testBuffMs : 5 * 60 * 1000);
  const PRIEST_HEART_BUFF_MS = options.priestHeartBuffMs ?? (testBuffMs > 0 ? testBuffMs : 5 * 60 * 1000);
  const ELIXIR_MS = options.elixirMs ?? (testBuffMs > 0 ? testBuffMs : 30 * 60 * 1000);
  const ELIXIR_MULT = 1.3;
  const tickMs = options.tickMs ?? 100;
  const dailyXpBonusEnabled = options.dailyXpBonusEnabled !== false; // testes exatos de XP podem desligar; producao sempre ligado
  // Compra de Glorys: overrides so por options do processo (teste injeta
  // cotacao falsa sem rede). Jogador e variavel de ambiente nao alcancam.
  const glorysOrderTtlMs = Number.isFinite(options.glorysOrderTtlMs) && options.glorysOrderTtlMs > 0
    ? options.glorysOrderTtlMs : GLORYS_ORDER_TTL_MS;
  const ptaxCacheMs = Number.isFinite(options.ptaxCacheMs) && options.ptaxCacheMs >= 0
    ? options.ptaxCacheMs : PTAX_CACHE_MS;
  const ptaxFallbackMaxMs = Number.isFinite(options.ptaxFallbackMaxMs) && options.ptaxFallbackMaxMs >= 0
    ? options.ptaxFallbackMaxMs : PTAX_FALLBACK_MAX_MS;
  const ptaxProvider = typeof options.ptaxProvider === 'function' ? options.ptaxProvider : null;
  // Mercado Pago Checkout Transparente so Pix: segredo so de variavel de
  // ambiente do servidor (options do processo so injeta API falsa em
  // teste, sem rede e sem credencial real). Sem os dois segredos o Pix
  // fica desligado e nenhum pagamento e criado. Valor nunca e logado,
  // devolvido ao cliente ou gravado no store.
  const mpOptions = isObj(options.mercadoPago) ? options.mercadoPago : {};
  const mercadoPagoAccessToken = String(mpOptions.accessToken ?? process.env.MERCADO_PAGO_ACCESS_TOKEN ?? '').trim();
  const mercadoPagoWebhookSecret = String(mpOptions.webhookSecret ?? process.env.MERCADO_PAGO_WEBHOOK_SECRET ?? '').trim();
  const mercadoPagoPixEnabled = !!mercadoPagoAccessToken && !!mercadoPagoWebhookSecret;
  const mercadoPagoFetch = typeof mpOptions.fetchImpl === 'function' ? mpOptions.fetchImpl
    : (typeof options.mercadoPagoFetch === 'function' ? options.mercadoPagoFetch : globalThis.fetch);
  const mercadoPagoApiBase = String(mpOptions.apiBaseUrl || 'https://api.mercadopago.com').replace(/\/$/, '');
  const publicBaseUrl = String(options.publicBaseUrl || process.env.WOHG_PUBLIC_URL || '').replace(/\/$/, '');
  // Email de recuperacao: Resend (RESEND_API_KEY + WOHG_EMAIL_FROM) ou
  // webhook proprio (WOHG_PASSWORD_RESET_WEBHOOK_URL + segredo opcional).
  // Sem provedor, a rota responde indisponivel em vez de fingir envio.
  const passwordResetMailer = typeof options.passwordResetMailer === 'function' ? options.passwordResetMailer : null;
  const resendApiKey = String(options.resendApiKey ?? process.env.RESEND_API_KEY ?? '').trim();
  const emailFrom = String(options.emailFrom ?? process.env.WOHG_EMAIL_FROM ?? '').trim();
  const passwordResetWebhookUrl = String(options.passwordResetWebhookUrl ?? process.env.WOHG_PASSWORD_RESET_WEBHOOK_URL ?? '').trim();
  const passwordResetWebhookSecret = String(options.passwordResetWebhookSecret ?? process.env.WOHG_PASSWORD_RESET_WEBHOOK_SECRET ?? '').trim();
  const passwordResetEmailConfigured = !!passwordResetMailer || (!!resendApiKey && !!emailFrom) || !!passwordResetWebhookUrl;
  const passwordResetTtlMs = Number.isFinite(options.passwordResetTtlMs) && options.passwordResetTtlMs > 0
    ? options.passwordResetTtlMs : 30 * 60 * 1000;
  async function sendPasswordResetEmail(args) {
    // Teto no provedor de email: webhook/Resend pendurado nao segura a
    // rota de recuperacao (cliente tambem tem timeout proprio).
    const send = (async () => {
    const { to, name, resetUrl, expiresAt } = args;
    if (passwordResetMailer) return passwordResetMailer({ to, name, resetUrl, expiresAt });
    const subject = 'Recuperação de senha - War of the Holy Grail';
    const text = 'Olá' + (name ? ', ' + name : '') + '.\n\nRecebemos um pedido para trocar a senha da sua conta no War of the Holy Grail.\n\nAbra este link em até 30 minutos para criar uma senha nova:\n' + resetUrl + '\n\nSe não foi você, ignore este email. Sua senha atual continua valendo.';
    if (passwordResetWebhookUrl) {
      const res = await fetchImpl(passwordResetWebhookUrl, { method: 'POST',
        signal: typeof AbortSignal !== 'undefined' && AbortSignal.timeout && passwordResetEmailTimeoutMs > 0 ? AbortSignal.timeout(passwordResetEmailTimeoutMs) : undefined,
        headers: { 'content-type': 'application/json', ...(passwordResetWebhookSecret ? { authorization: 'Bearer ' + passwordResetWebhookSecret } : {}) },
        body: JSON.stringify({ to, name, subject, text, resetUrl, expiresAt }) });
      if (!res.ok) throw new Error('password-reset-webhook-' + res.status);
      return true;
    }
    const res = await fetchImpl('https://api.resend.com/emails', { method: 'POST',
      signal: typeof AbortSignal !== 'undefined' && AbortSignal.timeout && passwordResetEmailTimeoutMs > 0 ? AbortSignal.timeout(passwordResetEmailTimeoutMs) : undefined,
      headers: { 'content-type': 'application/json', authorization: 'Bearer ' + resendApiKey },
      body: JSON.stringify({ from: emailFrom, to: [to], subject, text }) });
    if (!res.ok) throw new Error('password-reset-resend-' + res.status);
    return true;
    })();
    if (!(passwordResetEmailTimeoutMs > 0)) return send;
    return Promise.race([send, new Promise((_, reject) => {
      const t = setTimeout(() => { const e = new Error('password-reset-email-timeout'); e.code = 'EMAIL_TIMEOUT'; reject(e); }, passwordResetEmailTimeoutMs);
      if (t.unref) t.unref();
    })]);
  }
  const mercadoPagoNotificationUrl = String(mpOptions.notificationUrl ||
    process.env.MERCADO_PAGO_NOTIFICATION_URL || '').trim();
  // Retirada: TTL so por options do processo (teste prova expiracao sem
  // esperar 7 dias). Jogador nao alcanca isso.
  const glorysWithdrawalTtlMs = Number.isFinite(options.glorysWithdrawalTtlMs) && options.glorysWithdrawalTtlMs > 0
    ? options.glorysWithdrawalTtlMs : GLORYS_WITHDRAWAL_TTL_MS;

  const emptyStore = () => ({ version: 2, accounts: {}, guilds: {}, market: { listings: {}, transactions: [], glorysCredits: [] }, glorysOrders: {}, glorysWithdrawals: {}, glorysLedger: null, memorial: [], tombstones: [], deathLogs: [], items: {}, stackTotals: {}, pendingDrops: {}, boss: { firstKillAt: null, tribute: [], deadUntil: 0 }, world: { unlockedMap: 1, mapRelease: normalizeMapRelease(null), guardianMantleRemoval: null, scaleVersion: 170, wipeId: null, monsterRespawns: {}, dailyXpBonus: null } });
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
  // Pico de online do dia: so contagem agregada + horario, em memoria.
  // Sem serie por jogador; reinicia na virada do dia (America/Sao_Paulo).
  let onlinePeak = { day: null, count: 0, at: null };
  const CHAT_HISTORY_LIMIT = 50; // historico do chat: ao bater 50, apaga as antigas
  const chatHistory = [];
  const parties = new Map();
  const partyInvites = new Map();
  const partyItemOffers = new Map(); // envio de item p/ aliado da PT (pendente de confirmacao)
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
  // Respawn autoritativo persistente (Marcelo 2026-12-17): elite 15min,
  // mini 45min, boss de bioma 2h nao podem voltar porque o jogador morreu,
  // saiu do mapa, relogou ou o servidor reiniciou/deployou. Antes so o
  // Kaito tinha deadUntil gravado; o catalogo recriado no boot nascia vivo.
  // Guarda por netId o prazo + identidade pendente (quota/deck intactos).
  const normalizeMonsterRespawns = raw => {
    const out = {};
    if (!isObj(raw)) return out;
    for (const [netId, e] of Object.entries(raw)) {
      const m = monsters.get(netId);
      if (!m || m.boss || !isObj(e)) continue;
      const deadUntil = Number.isFinite(e.deadUntil) ? e.deadUntil : 0;
      if (!(deadUntil > Date.now())) continue;
      const biome = BIOMES.find(b => b.id === m.biome);
      const plan = isObj(e.pendingSpawn) ? e.pendingSpawn : null;
      const validPlan = plan && biome?.types.includes(plan.type) &&
        ['common','elite','mini','boss'].includes(plan.category) &&
        Number.isInteger(plan.level) && plan.level >= 1 && plan.level <= 60;
      out[netId] = { deadUntil, biome: m.biome, category: ['common','elite','mini','boss'].includes(e.category) ? e.category : m.category,
        deathX: Number.isFinite(e.deathX) ? e.deathX : m.x, deathY: Number.isFinite(e.deathY) ? e.deathY : m.y,
        pendingSpawn: validPlan ? { type: plan.type, level: plan.level, category: plan.category } : null };
    }
    return out;
  };
  const monsterRespawnsOf = () => {
    if (!isObj(store.world)) store.world = { unlockedMap: 1, monsterRespawns: {} };
    if (!isObj(store.world.monsterRespawns)) store.world.monsterRespawns = {};
    return store.world.monsterRespawns;
  };
  const recordMonsterRespawn = m => {
    if (m.boss) return;
    monsterRespawnsOf()[m.netId] = { deadUntil: m.deadUntil, biome: m.biome, category: m.category,
      deathX: m.deathX ?? m.x, deathY: m.deathY ?? m.y,
      pendingSpawn: m.pendingSpawn ? { type: m.pendingSpawn.type, level: m.pendingSpawn.level, category: m.pendingSpawn.category } : null };
  };
  const clearMonsterRespawn = m => { if (!m.boss) delete monsterRespawnsOf()[m.netId]; };
  function applyPersistedMonsterRespawns() {
    const saved = normalizeMonsterRespawns(store.world?.monsterRespawns);
    if (isObj(store.world)) store.world.monsterRespawns = saved;
    for (const [netId, e] of Object.entries(saved)) {
      const m = monsters.get(netId); if (!m) continue;
      m.deadUntil = e.deadUntil; m.hp = 0; m.deathX = e.deathX; m.deathY = e.deathY;
      m.pendingSpawn = e.pendingSpawn; m.targetId = null; m.pendingAttack = null; m.state = 'idle';
      m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear();
      m.threat?.clear(); m.tauntUntil = 0; m.tauntTargetId = null;
    }
  }
  let nextId = 1;
  const bossState = { domeEnteredAt: new Map(), active: false };
  // Fase conquistada x fase liberada pelo Marcelo. unlockedMap gravado
  // e o conquistado (primeira morte do Kaito leva a 2); mapRelease.cap
  // e o que ele liberou (padrao 1). Todo calculo/exibicao usa o efetivo.
  const earnedUnlockedMap = () => Math.max(1, Math.min(3, Math.floor(store.world?.unlockedMap || 1)));
  const releasedMapCap = () => normalizeMapRelease(store.world?.mapRelease).cap;
  const effectiveUnlockedMap = () => Math.min(earnedUnlockedMap(), releasedMapCap());
  const mapReleaseState = () => ({ unlockedMap: effectiveUnlockedMap(), earnedUnlockedMap: earnedUnlockedMap(),
    releasedMapCap: releasedMapCap(), map2Locked: effectiveUnlockedMap() < 2,
    attackSpeedCap: attackSpeedCapForMap(effectiveUnlockedMap()),
    bossFirstKillAt: store.boss?.firstKillAt || null });
  function unlockNextMap() {
    if (!isObj(store.world)) store.world = { unlockedMap: 1, mapRelease: normalizeMapRelease(null) };
    const before = effectiveUnlockedMap();
    store.world.unlockedMap = Math.max(earnedUnlockedMap(), 2); // conquista idempotente, nunca pula p/ 3
    const unlockedMap = effectiveUnlockedMap();
    if (unlockedMap > before)
      broadcast({ type: 'mapUnlocked', unlockedMap, earnedUnlockedMap: earnedUnlockedMap(), releasedMapCap: releasedMapCap(), map2Locked: unlockedMap < 2, attackSpeedCap: attackSpeedCapForMap(unlockedMap) });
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
    delete item.ptDrop; // sem marca de PT (Marcelo 2026-12-19)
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
      else { store.items[item.id].owner = owner; delete store.items[item.id].ptDrop; delete item.ptDrop; }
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
      for (const item of store.accounts[key].server?.pets?.inventory?.items || []) add(key, item);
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
  const CAPABILITIES = ['authoritative', 'authoritativeMovement', 'authoritativeCombat', 'authoritativeDamage', 'authoritativeMonsters', 'guild', 'market', 'duel', 'party', 'partyItemSend', 'friends', 'inspectPlayer', 'visualSlot', 'bossChest', 'syncRequest', 'moveIntent', 'attackIntent'];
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
    const totalXpOf = char => Math.floor(totalXpCurrent(char));
    for (const account of Object.values(store.accounts)) for (const char of account.profile?.characters || []) if (char) chars.push({ name: char.name, classId: char.classId, level: char.level || 1, xp: Math.floor(clampXp(char.level || 1, char.xp)), xpNext: (char.level || 1) >= MAX_LEVEL ? 0 : xpForLevel(char.level || 1), totalXp: totalXpOf(char), xpAccumulated: totalXpOf(char), kills: char.kills || 0, drops: char.stats?.drops || 0, rareItems: char.stats?.rareItems || 0, visualType: isVisualItem(char.equipment?.[VISUAL_SLOT]) ? visualTypeOf(char.equipment[VISUAL_SLOT]) : null });
    const byLevel = [...chars].sort((a,b)=>b.level-a.level||b.totalXp-a.totalXp||b.kills-a.kills||a.name.localeCompare(b.name)).slice(0,50);
    const byKills = [...chars].sort((a,b)=>b.kills-a.kills||b.level-a.level||b.totalXp-a.totalXp||a.name.localeCompare(b.name)).slice(0,50);
    const guilds = Object.values(store.guilds).map(guild => {
      const memberKeys = Object.keys(guild.members || {});
      const members = memberKeys.map(key => {
        const char = resolveGuildMemberChar(guild, key);
        return char ? { name: char.name, classId: char.classId, level: char.level||1, xp: Math.floor(clampXp(char.level||1, char.xp)), xpNext: (char.level||1) >= MAX_LEVEL ? 0 : xpForLevel(char.level||1), totalXp: totalXpOf(char), xpAccumulated: totalXpOf(char), kills: char.kills||0, drops: char.stats?.drops||0, visualType: isVisualItem(char.equipment?.[VISUAL_SLOT]) ? visualTypeOf(char.equipment[VISUAL_SLOT]) : null } : null;
      }).filter(Boolean);
      const leaderChar = resolveGuildMemberChar(guild, guild.leaderAccountKey);
      return { name: guild.name, leaderName: leaderChar?.name || members[0]?.name || '', emblem: guild.emblem, members: memberKeys.length, level: members.reduce((n,m)=>n+m.level,0), kills: members.reduce((n,m)=>n+m.kills,0), drops: members.reduce((n,m)=>n+m.drops,0), top: members.sort((a,b)=>b.level-a.level||b.kills-a.kills).slice(0,5) };
    }).sort((a,b)=>b.level-a.level||b.kills-a.kills||b.members-a.members||a.name.localeCompare(b.name)).slice(0,50);
    return { guilds, level: byLevel, kills: byKills, updatedAt: Date.now() };
  }
  function guildSummary(guild) {
    if (!guild) return null;
    const onlineByAccount = new Map();
    for (const c of clients.values()) if (c.player && c.accountKey && !c.ghostUntil && !c.superseded) onlineByAccount.set(c.accountKey, c);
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
  const validClassId = classId => Object.prototype.hasOwnProperty.call(CLASSES, classId) ? classId : null;
  function sellerClassOfListing(l) {
    if (validClassId(l.sellerClassId)) return l.sellerClassId;
    const account = store.accounts[l.sellerAccountKey];
    const chars = account?.profile?.characters || [];
    const byName = chars.find(ch => ch && l.sellerName && ch.name === l.sellerName);
    return validClassId(byName?.classId) || null;
  }
  function listingPublic(l) {
    const priceGlorys = validGlorysPrice(l.priceGlorys) ? l.priceGlorys : null;
    const item = l.item ? (normalizeItem(clone(l.item)) || clone(l.item)) : normalizeItem({ id: 'listing-' + l.id, kind: l.sourceType === 'potMp' ? 'potion_mp' : 'potion_hp', name: l.sourceType === 'potMp' ? '🔵 Poção de Mana' : '🧪 Poção de HP', rarity: 'common', level: 1, count: l.quantity || 1 });
    // Anuncio e venda normal, sem selo PT na vitrine.
    if (item) { delete item.ptDrop; item.count = int(l.quantity, 1, 100, item.count || 1); }
    const sellerClassId = sellerClassOfListing(l);
    return { id: l.id, ownerName: l.sellerName, ownerId: l.sellerAccountId, sellerName: l.sellerName, sellerClassId, ownerClassId: sellerClassId, sellerAccountKey: undefined, simulated: false, sourceType: l.sourceType, item, quantity: l.quantity, priceGlorys, feeGlorys: priceGlorys ? marketFeeGlorys(priceGlorys) : null, sellerNetGlorys: priceGlorys ? marketSellerNetGlorys(priceGlorys) : null, feePercent: MARKET_FEE_PERCENT, createdAt: l.createdAt, status: l.status };
  }
  const marketStateFor = accountKey => ({ listings: marketListingsPublic(), glorys: gloryBalanceOf(store.accounts[accountKey]), feePercent: MARKET_FEE_PERCENT });
  const marketListingsPublic = () => Object.values(store.market.listings).filter(l => l.status === 'open').sort((a, b) => b.createdAt - a.createdAt).map(listingPublic);
  const itemLabelOf = (item, quantity) => item ? ((quantity || item.count || 1) > 1 ? (quantity || item.count) + 'x ' : '') + String(item.name || item.kind || 'item') : 'item';
  function bundleOfListing(listing) {
    if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') return { potions: { [listing.sourceType]: listing.quantity } };
    const item = clone(listing.item); delete item.ptDrop; item.count = listing.quantity;
    return { items: [item] };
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
  // Constantes do deathLog antes da carga do store: syncSummaries roda no
  // adoptParsed e sanitizeDeathLog usa as duas; declaradas depois, a TDZ
  // derrubava a carga inteira quando havia memorial com deathLog e o
  // servidor restaurava backup sem a morte (Marcelo, 2026-12-17).
  const DEATH_LOG_LIMIT = 10;
  const round1 = v => Math.round((Number(v) || 0) * 10) / 10;
  // Cache em memoria dos resumos caros do login/perfil: listings publicas
  // (clone+normalize de cada anuncio) e memorial da conta. Assinatura
  // barata invalida quando anuncio/morte muda; login nao reconstrói tudo.
  let publicListingsCache = { signature: '', listings: [] };
  const memorialSummaryCache = new Map();
  function cachedPublicListings() {
    const open = Object.values(store.market.listings).filter(l => l.status === 'open');
    const signature = open.map(l => [l.id, l.quantity, l.priceGlorys, l.createdAt, l.sellerName, l.sellerClassId].join(':')).join('|');
    if (signature !== publicListingsCache.signature)
      publicListingsCache = { signature, listings: open.sort((a, b) => b.createdAt - a.createdAt).map(listingPublic) };
    return clone(publicListingsCache.listings);
  }
  function cachedMemorialSummary(accountKey) {
    const last = store.memorial[store.memorial.length - 1];
    const signature = store.memorial.length + ':' + (last?.id || '') + ':' + (last?.at || '');
    const cached = memorialSummaryCache.get(accountKey);
    if (cached && cached.signature === signature) return clone(cached.entries);
    const entries = store.memorial.filter(m => m.accountKey === accountKey).slice(-100)
      .map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, seconds: m.seconds, at: m.at, reservedUntil: m.reservedUntil, ownerId: m.accountId })); // deathLog: so admin (dashboard), nunca no perfil do jogador
    memorialSummaryCache.set(accountKey, { signature, entries });
    return clone(entries);
  }
  function syncSummaries(accountKey, light = false) {
    const account = store.accounts[accountKey]; if (!account) return;
    if (ensureFriendCodes()) saveSoon();
    if (!isObj(account.profile)) account.profile = emptyProfile();
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
    const glorys = gloryBalanceOf(account);
    const glorysHeld = gloryHeldOf(account);
    const characterSlotsUnlocked = characterSlotsUnlockedOf(account);
    const p = account.profile;
    {
      const rawCharacters = Array.isArray(p.characters) ? p.characters.slice(0, MAX_CHARACTER_SLOTS) : [];
      let lastOccupied = -1;
      rawCharacters.forEach((c, i) => { if (c) lastOccupied = i; });
      const length = Math.min(MAX_CHARACTER_SLOTS, Math.max(3, characterSlotsUnlocked, lastOccupied + 1));
      p.characters = Array.from({ length }, (_, i) => rawCharacters[i] ? { ...rawCharacters[i], slotIndex: i, reviveExtra: !!rawCharacters[i].reviveExtra } : null);
    }
    if (!isObj(p.chest)) p.chest = { items: [], capacity: CHEST_BASE_CAP };
    p.guild = guildSummary(guildOfAccount(accountKey));
    // light (XP/pocao a cada kill): mercado/memorial nao mudam nesse caminho
    // e reconstruir listings clonados + filtrar memorial era custo por kill.
    // publicProfile/join/login usam a versao completa e refrescam tudo.
    if (!light || !isObj(p.market))
      p.market = { seeded: true, listings: cachedPublicListings(), glorys, glorysHeld, feePercent: MARKET_FEE_PERCENT };
    if (!light || !Array.isArray(p.memorial))
      p.memorial = cachedMemorialSummary(accountKey);
    // Lapides de exclusao da propria conta vao no perfil: aparelho com
    // espelho velho (outro navegador, aba antiga) nao ressuscita no
    // merge personagem apagado pelo jogador ou pelo dashboard.
    p.deletedCharacters = (store.tombstones || [])
      .filter(t => t.reason === 'deleted' && t.accountKey === accountKey &&
        // Lapide superada por personagem vivo no mesmo slot nunca vai
        // no perfil: ela so serve p/ barrar espelho velho quando o
        // slot esta vazio no servidor. Vivo no servidor manda.
        !(Number.isInteger(t.slotIndex) && p.characters[t.slotIndex] &&
          (characterIdentityMatches(t, p.characters[t.slotIndex]) ||
            (Number.isFinite(p.characters[t.slotIndex].createdAt) &&
              Number.isFinite(Date.parse(t.at)) &&
              p.characters[t.slotIndex].createdAt > Date.parse(t.at)))))
      .slice(-100)
      .map(t => ({ name: t.name, classId: t.classId, level: t.level,
        createdAt: t.createdAt || null, slotIndex: Number.isInteger(t.slotIndex) ? t.slotIndex : null,
        at: t.at || null }));
    const acc = normalizeAccountProfile(p.account, account);
    acc.deaths = account.server.deaths || 0;
    account.server.pets = normalizePets(account.server.pets);
    acc.pets = clone(account.server.pets);
    acc.tribute = clone(store.boss.tribute || []);
    const mine = (store.boss.tribute || []).find(t => t.accountKey === accountKey);
    acc.bossFirstKill = mine ? { name: mine.name, classId: mine.classId, level: mine.level, alive: mine.alive, at: mine.at } : null;
    acc.visualGranted = !!account.server.bossVisualGranted;
    acc.guardianMantleRemoved = !!account.server.guardianMantleRemovedAt;
    acc.removedGuardianMantleItemIds = [...new Set([
      ...(Array.isArray(account.server.removedGuardianMantleItemIds) ? account.server.removedGuardianMantleItemIds : []),
      ...(accountCanUseDualblade(account) ? (normalizeGuardianMantleRemoval(store.world?.guardianMantleRemoval)?.removedItemIds || []) : []),
    ])];
    acc.glorys = glorys; // espelho de leitura; a fonte e account.server.glorys
    acc.glorysHeld = glorysHeld; // reserva de retirada, espelho de account.server.glorysHeld
    acc.characterSlotsUnlocked = characterSlotsUnlocked; // espelho; fonte: account.server.characterSlotsUnlocked
    acc.characterSlotsMax = MAX_NORMAL_CHARACTER_SLOTS;
    acc.exclusiveDualblade = accountCanUseDualblade(account);
    acc.legacyMigrationPending = legacyMigrationEligible(account) && account.server.legacyMigrationPending === true && !profileHasData(p);
    p.account = acc;
  }
  const publicProfile = accountKey => { normalizeProfileStacks(store.accounts[accountKey].profile); syncSummaries(accountKey); return clone(store.accounts[accountKey].profile); };

  // ----- adocao do banco lido: normaliza sem apagar o que existia ---------
  // merged/systems-v2 ja tem estado global (guilds/market/memorial/itens):
  // mantem e so completa o que faltar. database-v2/v1 so tem accounts com
  // perfil local: grandfather transforma guild/anuncio/memorial locais em
  // estado global, registra itens existentes e preserva pets/conquistas.
  // Migracao Vendedor Glorys: anuncio antigo de troca (want, sem preco
  // valido) e encerrado SEM creditar nada: pagamento em escrow de propostas
  // volta ao comprador e o item anunciado volta ao dono (mochila/bau, com
  // overflow no bau). Se a conta do dono sumiu, o anuncio fica fechado
  // (closed-legacy) com o item recuperavel, nunca some nem vira venda.
  // Anuncio ja com preco em Glorys segue aberto, sem want/offers.
  function migrateLegacyMarketListings() {
    for (const listing of Object.values(store.market.listings)) {
      const offers = Object.values(listing.offers || {}).filter(o => isObj(o) && ['pending', 'accepted'].includes(o.status));
      if (validGlorysPrice(listing.priceGlorys) && listing.status === 'open') {
        for (const offer of offers) returnOfferPayment(offer);
        delete listing.want; delete listing.offers;
        continue;
      }
      if (!store.accounts[listing.sellerAccountKey]) {
        listing.status = 'closed-legacy'; delete listing.want; delete listing.offers; delete listing.priceGlorys;
        continue;
      }
      for (const offer of offers) returnOfferPayment(offer);
      if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') deliverOrOverflow(listing.sellerAccountKey, listing.sourceType, listing.quantity || 1);
      else if (listing.item) deliverOrOverflow(listing.sellerAccountKey, listing.item, listing.quantity || listing.item.count || 1);
      delete store.market.listings[listing.id];
    }
  }
  function migrateWorldScalePoint(obj) {
    // Marcador por personagem/objeto (igual cliente). Grandfather: cidade
    // nao cresceu (offset preservado), ponte so alongou (radial escala,
    // transversal preservada), ponto ja no mundo novo so ganha marcador.
    // Sem trava global: objeto legado importado migra mesmo com
    // scaleVersion 170, e quem ja migrou nunca escala de novo.
    if (!obj || obj.worldScale170 || !Number.isFinite(obj.x) || !Number.isFinite(obj.y)) return false;
    const inNewCity = obj.x >= WORLD.city.x && obj.x <= WORLD.city.x + WORLD.city.w && obj.y >= WORLD.city.y && obj.y <= WORLD.city.y + WORLD.city.h;
    if (!inNewCity && obj.x >= 0 && obj.y >= 0 && obj.x <= 15000 && obj.y <= 15000) {
      const dx = obj.x - 7500, dy = obj.y - 7500;
      if (Math.abs(dx) <= 600 && Math.abs(dy) <= 600) { obj.x = CITY_CENTER.x + dx; obj.y = CITY_CENTER.y + dy; }
      else {
        let bridged = false;
        for (const b of BIOMES) {
          const proj = dx * b.ux + dy * b.uy, perp = dx * b.vx + dy * b.vy, oldTo = 4700 - b.r / WORLD_SCALE + 320;
          if (proj >= 1250 && proj <= oldTo && Math.abs(perp) <= 100) {
            const np = proj * WORLD_SCALE;
            obj.x = CITY_CENTER.x + b.ux * np + b.vx * perp; obj.y = CITY_CENTER.y + b.uy * np + b.vy * perp; bridged = true; break;
          }
        }
        if (!bridged) { obj.x = CITY_CENTER.x + dx * WORLD_SCALE; obj.y = CITY_CENTER.y + dy * WORLD_SCALE; }
      }
    }
    obj.worldScale170 = true; return true;
  }
  function migrateCityScalePoint(obj) {
    // Cidade 2x: quem estava na cidade antiga (caixa de 1200) dobra o
    // deslocamento do centro, acompanhando NPCs/casas. Fora dela nao mexe.
    if (!obj || obj.cityScale2 || !Number.isFinite(obj.x) || !Number.isFinite(obj.y)) return false;
    const dx = obj.x - CITY_CENTER.x, dy = obj.y - CITY_CENTER.y;
    if (Math.abs(dx) <= 600 && Math.abs(dy) <= 600) { obj.x = CITY_CENTER.x + dx * CITY_SCALE; obj.y = CITY_CENTER.y + dy * CITY_SCALE; }
    obj.cityScale2 = true; return true;
  }
  function migrateCityScale(storeToMigrate) {
    for (const account of Object.values(storeToMigrate.accounts || {}))
      for (const c of account.profile?.characters || []) migrateCityScalePoint(c);
    for (const m of storeToMigrate.memorial || []) { migrateCityScalePoint(m.snapshot); migrateCityScalePoint(m.snapshot?.character); }
    for (const d of storeToMigrate.drops || []) migrateCityScalePoint(d);
  }
  function migrateWorldScale(storeToMigrate) {
    for (const account of Object.values(storeToMigrate.accounts || {}))
      for (const c of account.profile?.characters || []) migrateWorldScalePoint(c);
    for (const m of storeToMigrate.memorial || []) { migrateWorldScalePoint(m.snapshot); migrateWorldScalePoint(m.snapshot?.character); }
    for (const d of Object.values(storeToMigrate.pendingDrops || {})) {
      migrateWorldScalePoint(d);
      // Drop protegido (ex.: Chave do Novo Heroi) nunca fica na agua/
      // inalcancavel por causa da migracao: vai p/ respawn seguro da cidade.
      if ((d.protectedOwner || d.item?.kind === 'character_slot') && !isWalkable(d.x, d.y, 12)) {
        d.x = CITY_CENTER.x; d.y = CITY_CENTER.y + 360;
      }
    }
    if (!isObj(storeToMigrate.world)) storeToMigrate.world = { unlockedMap: 1 };
    storeToMigrate.world.scaleVersion = 170;
  }
  // Migracao do slot visual (2026-12-18): visual antigo nascia e era
  // forcado travado pelo servidor, entao a trava existente nao foi
  // escolha do jogador. Destrava uma vez por conta (perfil + anuncio);
  // depois disso travar/destravar e escolha dele e persiste.
  function migrateVisualSlotUnlock(storeToMigrate) {
    for (const [key, account] of Object.entries(storeToMigrate.accounts || {})) {
      if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
      if (account.server.visualSlotMigrated === true) continue;
      if (account.profile) {
        for (const c of account.profile.characters || []) if (c) canonicalizeEquipment(c);
        for (const { item } of collectItems(account.profile)) if (isVisualItem(item)) item.locked = false;
      }
      for (const listing of Object.values(storeToMigrate.market?.listings || {}))
        if (listing.sellerAccountKey === key && isVisualItem(listing.item)) listing.item.locked = false;
      account.server.visualSlotMigrated = true;
    }
  }
  function guardianMantleMarceloCount(storeToCount = store) {
    const entry = Object.entries(storeToCount.accounts || {}).find(([, account]) => accountCanUseDualblade(account));
    if (!entry) return 0;
    const [accountKey, account] = entry;
    const ids = new Set();
    const add = item => { if (isGuardianMantle(item)) ids.add(item.id); };
    if (account.profile) for (const { item } of collectItems(account.profile)) add(item);
    for (const item of account.server?.pets?.inventory?.items || []) add(item);
    for (const listing of Object.values(storeToCount.market?.listings || {})) {
      if (listing.sellerAccountKey === accountKey) add(listing.item);
      for (const offer of Object.values(listing.offers || {}))
        if (offer.buyerAccountKey === accountKey) for (const item of offer.paymentItems || []) add(item);
    }
    for (const drop of Object.values(storeToCount.pendingDrops || {}))
      if (drop.ownerAccountKey === accountKey || drop.reservedFor === accountKey) add(drop.item);
    return ids.size;
  }
  // Marcelo 2026-12-19: tirar o Manto do Ultimo Guardiao da conta dele,
  // uma vez so. Nao toca Manto de outro jogador nem a Coroa Carmesim.
  // Apaga registro e guardas junto, senao reconcile/merge ressuscita.
  function removeGuardianMantleFromMarcelo(storeToMigrate) {
    if (!isObj(storeToMigrate.world)) storeToMigrate.world = { unlockedMap: 1 };
    if (normalizeGuardianMantleRemoval(storeToMigrate.world.guardianMantleRemoval)) return false;
    const entries = Object.entries(storeToMigrate.accounts || {})
      .filter(([, account]) => accountCanUseDualblade(account));
    if (entries.length !== 1) return false;
    const [accountKey, account] = entries[0];
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
    const removedIds = new Set(Array.isArray(account.server.removedGuardianMantleItemIds)
      ? account.server.removedGuardianMantleItemIds.filter(id => typeof id === 'string') : []);
    let removedCount = 0;
    const stripList = list => Array.isArray(list) ? list.filter(item => {
      if (!isGuardianMantle(item)) return true;
      removedIds.add(item.id); removedCount++; return false;
    }) : list;
    const stripCharacter = char => {
      if (!isObj(char)) return;
      char.inventory = stripList(char.inventory || []);
      for (const slot of Object.keys(char.equipment || {}))
        if (isGuardianMantle(char.equipment[slot])) {
          removedIds.add(char.equipment[slot].id); removedCount++; delete char.equipment[slot];
        }
    };
    for (const char of account.profile?.characters || []) stripCharacter(char);
    if (account.profile?.chest) account.profile.chest.items = stripList(account.profile.chest.items || []);
    if (account.server.pets?.inventory) account.server.pets.inventory.items = stripList(account.server.pets.inventory.items || []);
    if (account.profile?.account?.pets?.inventory)
      account.profile.account.pets.inventory.items = stripList(account.profile.account.pets.inventory.items || []);
    for (const [listingId, listing] of Object.entries(storeToMigrate.market?.listings || {})) {
      if (listing.sellerAccountKey === accountKey && isGuardianMantle(listing.item)) {
        removedIds.add(listing.item.id); removedCount++;
        for (const offer of Object.values(listing.offers || {}))
          if (['pending', 'accepted'].includes(offer.status)) returnOfferPayment(offer);
        delete storeToMigrate.market.listings[listingId];
        continue;
      }
      for (const [offerId, offer] of Object.entries(listing.offers || {})) {
        if (offer.buyerAccountKey !== accountKey || !(offer.paymentItems || []).some(isGuardianMantle)) continue;
        const rest = (offer.paymentItems || []).filter(item => {
          if (!isGuardianMantle(item)) return true;
          removedIds.add(item.id); removedCount++; return false;
        });
        for (const item of rest) deliverOrOverflow(accountKey, item, item.count || 1, offer.buyerSlotIndex);
        if (offer.paymentPotions) for (const [kind, qty] of Object.entries(offer.paymentPotions))
          if (qty > 0) deliverOrOverflow(accountKey, kind, qty, offer.buyerSlotIndex);
        delete listing.offers[offerId];
      }
    }
    for (const [dropId, drop] of Object.entries(storeToMigrate.pendingDrops || {}))
      if ((drop.ownerAccountKey === accountKey || drop.reservedFor === accountKey) && isGuardianMantle(drop.item)) {
        removedIds.add(drop.item.id); removedCount++; delete storeToMigrate.pendingDrops[dropId];
      }
    const stripMemorial = entriesList => {
      for (const entry of entriesList || []) {
        if (entry.accountKey !== accountKey) continue;
        stripCharacter(entry.snapshot?.character || entry.snapshot);
      }
    };
    stripMemorial(storeToMigrate.memorial);
    stripMemorial(account.profile?.memorial);
    if (Array.isArray(account.server.lootGuards))
      account.server.lootGuards = account.server.lootGuards.filter(guard =>
        !(guard && (removedIds.has(guard.itemId) || isGuardianMantle(guard.item))));
    for (const id of removedIds) delete storeToMigrate.items?.[id];
    const at = Date.now();
    account.server.guardianMantleRemovedAt = at;
    account.server.removedGuardianMantleItemIds = [...removedIds].slice(-100);
    if (removedCount > 0) account.server.bossVisualGranted = true;
    account.server.guardianMantleRemovalAudit = [
      ...(Array.isArray(account.server.guardianMantleRemovalAudit) ? account.server.guardianMantleRemovalAudit : []),
      { at, action: 'remove-guardian-mantle-marcelo', removedCount, removedItemIds: [...removedIds] },
    ].slice(-20);
    storeToMigrate.world.guardianMantleRemoval = {
      login: String(account.login || '').trim().toLowerCase(), at,
      removedItemIds: [...removedIds].slice(-100), removedCount,
    };
    return true;
  }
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
        : {},
        transactions: isObj(raw.market) && Array.isArray(raw.market.transactions) ? raw.market.transactions.filter(isObj).slice(-10000) : [],
        glorysCredits: isObj(raw.market) && Array.isArray(raw.market.glorysCredits) ? raw.market.glorysCredits.filter(isObj).slice(-10000) : [] };
      {
        const rekeyed = {};
        for (const [key, l] of Object.entries(s.market.listings)) {
          const lid = isSafeId(l.id) && !rekeyed[l.id] ? l.id : safeListingId(key, rekeyed);
          l.id = lid; rekeyed[lid] = l;
          if (typeof l.sellerName === 'string') l.sellerName = clean(l.sellerName, 24);
          l.sellerClassId = validClassId(l.sellerClassId) || validClassId(l.ownerClassId) || null;
        }
        s.market.listings = rekeyed;
      }
      for (const l of Object.values(s.market.listings)) {
        if (!isObj(l.offers)) l.offers = {};
        const rawCount = l.item && Number.isFinite(+l.item.count) ? int(l.item.count, 1, 100000, 1) : null;
        const item = l.item ? normalizeItem(l.item) : null;
        if (item) {
          l.item = item;
          const countable = item.stackable || item.kind === 'potion_hp' || item.kind === 'potion_mp';
          l.quantity = !countable ? 1 : Number.isFinite(+l.quantity) ? Math.min(int(l.quantity, 1, 100, 1), rawCount ?? 100) : Math.min(rawCount ?? 1, 100);
          item.count = l.quantity;
        } else l.quantity = int(l.quantity, 1, 100, 1);
        if (!['item', 'potHp', 'potMp'].includes(l.sourceType)) l.sourceType = 'item';
        if (!validGlorysPrice(l.priceGlorys)) delete l.priceGlorys; // antigo de troca: migra abaixo
        if (l.status !== 'open' && l.status !== 'closed-legacy') l.status = 'open';
        for (const [oid, offer] of Object.entries(l.offers)) {
          if (!isObj(offer) || !['pending', 'accepted'].includes(offer.status) || !offer.buyerAccountKey) { delete l.offers[oid]; continue; }
          offer.paymentItems = (Array.isArray(offer.paymentItems) ? offer.paymentItems : []).map(normalizeItem).filter(Boolean);
          if (!isObj(offer.paymentPotions)) offer.paymentPotions = {};
          if (!Number.isFinite(offer.expiresAt)) offer.expiresAt = Date.now() + 48 * 60 * 60 * 1000;
        }
      }
      s.glorysOrders = normalizeGlorysOrders(raw.glorysOrders);
      s.glorysWithdrawals = normalizeGlorysWithdrawals(raw.glorysWithdrawals);
      s.glorysLedger = normalizeGlorysLedger(raw.glorysLedger);
      s.memorial = (Array.isArray(raw.memorial) ? raw.memorial.filter(isObj) : []).slice(-1000);
      for (const m of s.memorial) { const snap = m.snapshot?.character || m.snapshot || m.character; if (snap && !(snap.xpCurveVersion >= XP_CURVE_VERSION)) { snap.xp = migrateXpToCurrent(snap.level || m.level || 1, snap.xp, snap.xpCurveVersion); snap.xpCurveVersion = XP_CURVE_VERSION; } if (snap && snap.attrs && !(snap.attackSpeedVersion >= ATTACK_SPEED_VERSION)) recalcCharacterPoints(snap); }
      s.tombstones = (Array.isArray(raw.tombstones) ? raw.tombstones.filter(isObj) : []).slice(-1000);
      s.deathLogs = (Array.isArray(raw.deathLogs) ? raw.deathLogs.filter(isObj) : []).slice(-300);
      s.items = isObj(raw.items) ? Object.fromEntries(Object.entries(raw.items).filter(([, v]) => isObj(v))) : {};
      s.pendingDrops = {};
      if (isObj(raw.pendingDrops)) for (const [dropId, d] of Object.entries(raw.pendingDrops)) {
        if (!isObj(d)) continue;
        const item = d.item ? normalizeItem(d.item) : null;
        if (d.item && !item) continue;
        const protectedKey = item?.kind === 'character_slot';
        if (!protectedKey && !Number.isFinite(d.expiresAt)) continue;
        s.pendingDrops[dropId] = { ...d, item,
          ...(protectedKey ? { protectedOwner: true, reservedFor: d.reservedFor || d.ownerAccountKey, reservedUntil: PROTECTED_DROP_EXPIRES_AT, expiresAt: PROTECTED_DROP_EXPIRES_AT } : {}) };
      }
      s.boss = isObj(raw.boss)
        ? { firstKillAt: Number.isFinite(raw.boss.firstKillAt) ? raw.boss.firstKillAt : null, tribute: Array.isArray(raw.boss.tribute) ? raw.boss.tribute.filter(isObj) : [], deadUntil: Number.isFinite(raw.boss.deadUntil) && raw.boss.deadUntil > 0 ? raw.boss.deadUntil : 0 }
        : { firstKillAt: null, tribute: [], deadUntil: 0 };
      s.world = { unlockedMap: Math.max(1, Math.floor(isObj(raw.world) ? raw.world.unlockedMap || 1 : 1), s.boss.firstKillAt ? 2 : 1), mapRelease: normalizeMapRelease(isObj(raw.world) ? raw.world.mapRelease : null), guardianMantleRemoval: normalizeGuardianMantleRemoval(isObj(raw.world) ? raw.world.guardianMantleRemoval : null), scaleVersion: isObj(raw.world) ? raw.world.scaleVersion : undefined, wipeId: isObj(raw.world) && validWipeId(raw.world.wipeId) ? raw.world.wipeId : null,
        // Auditoria de exclusao: so id aleatorio, horario e contagens.
        // Nunca login, nome, email, CPF, personagem ou senha.
        monsterRespawns: normalizeMonsterRespawns(isObj(raw.world) ? raw.world.monsterRespawns : null),
        dailyXpBonus: normalizeDailyXpBonus(isObj(raw.world) ? raw.world.dailyXpBonus : null),
        accountDeletionAudit: (isObj(raw.world) && Array.isArray(raw.world.accountDeletionAudit) ? raw.world.accountDeletionAudit : [])
          .filter(e => isObj(e) && isSafeId(e.id) && Number.isFinite(e.at)).slice(-200).map(e => ({
            id: e.id, at: e.at, action: 'account-deleted', source: 'self-service',
            characters: int(e.characters, 0, 100, 0), listings: int(e.listings, 0, 100000, 0),
            glorysBurned: int(e.glorysBurned, 0, 1000000000, 0),
            guildDissolved: e.guildDissolved === true, guildTransferred: e.guildTransferred === true })) };
      store = s;
      for (const [key, account] of Object.entries(s.accounts)) {
        if (!isObj(account.profile)) account.profile = emptyProfile();
        if (!isObj(account.server)) account.server = { deaths: int(account.profile.account?.deaths, 0, 100000, 0), pets: normalizePets(account.profile.account?.pets), bossVisualGranted: !!account.profile.account?.visualGranted, glorys: 0 };
        account.private = normalizePrivateDetails(account.private);
        const eligibility = normalizeEligibility(account.eligibility);
        if (eligibility) account.eligibility = eligibility; else delete account.eligibility;
        const passwordReset = normalizePasswordReset(account.passwordReset);
        if (passwordReset && passwordReset.expiresAt > Date.now()) account.passwordReset = passwordReset; else delete account.passwordReset;
        if (account.mustChangePassword !== true) delete account.mustChangePassword;
        // Item antigo armazenado canoniza nome, descricao e raridade na carga.
        for (const c of account.profile.characters || []) {
          if (!c) continue;
          if (Array.isArray(c.inventory)) c.inventory = normalizeStackList(c.inventory.map(normalizeItem).filter(Boolean));
          canonicalizeEquipment(c); // visual antigo/fora do slot migra p/ slot visual ou mochila
        }
        if (isObj(account.profile.chest) && Array.isArray(account.profile.chest.items))
          account.profile.chest.items = normalizeStackList(account.profile.chest.items.map(normalizeItem).filter(Boolean));
        gloryBalanceOf(account); // conta antiga sem campo: saldo 0, sem credito
        // Indice 3 sem marca de revive e personagem normal existente:
        // preservar sempre, nunca anular na carga.
        characterSlotsUnlockedOf(account); // existente >1 preserva todos, limite nasce na quantidade existente
        slotAdminAuditOf(account); // auditoria de slots do dashboard sobrevive a carga
        petAdminAuditOf(account); // auditoria de pet do dashboard sobrevive a carga
        normalizeLegacyMigrationState(account);
        account.server.pets = normalizePets(account.server.pets);
        account.server.deaths = int(account.server.deaths, 0, 100000, 0);
        // Migracao XP p/ curva facil (50) na carga (deploy): proporcional,
        // idempotente pelo marcador; level/item/kills intactos. Snapshot
        // de memorial antigo tambem converte p/ revive nao voltar velho.
        for (const c of account.profile.characters || []) if (c && !(c.xpCurveVersion >= XP_CURVE_VERSION)) { c.xp = migrateXpToCurrent(c.level || 1, c.xp, c.xpCurveVersion); c.xpCurveVersion = XP_CURVE_VERSION; }
        // Contagem de pontos na carga: recalcula
        // pontos livres de quem ja distribuiu, sem perder ponto nem nivel.
        for (const c of account.profile.characters || []) if (c && !(c.attackSpeedVersion >= ATTACK_SPEED_VERSION)) recalcCharacterPoints(c);
        // Sacerdote ranged na carga: build antiga de Forca ganha 1 redistribuicao gratis.
        for (const c of account.profile.characters || []) if (c && c.classId === 'priest' && !(c.priestBuildVersion >= 4)) { c.priestFreeRespec = true; c.priestBuildVersion = 4; }
        syncSummaries(key);
      }
      reconcileGlorysWithdrawalReserves(s);
      ensureGlorysLedger(s); // baseline honesta na primeira carga com o livro
      migrateWorldScale(s); migrateCityScale(s);
      migrateLegacyMarketListings();
      migrateVisualSlotUnlock(s); removeGuardianMantleFromMarcelo(s);
      for (const key of Object.keys(s.accounts)) syncSummaries(key);
      recomputeLedger();
      return s;
    }
    // grandfather v1 / database-v2
    const s = emptyStore();
    if (isObj(raw.world)) s.world = { ...s.world,
      unlockedMap: Math.max(1, Math.floor(raw.world.unlockedMap || 1)),
      mapRelease: normalizeMapRelease(raw.world.mapRelease),
      guardianMantleRemoval: normalizeGuardianMantleRemoval(raw.world.guardianMantleRemoval),
      scaleVersion: raw.world.scaleVersion,
      wipeId: validWipeId(raw.world.wipeId) ? raw.world.wipeId : null,
      monsterRespawns: normalizeMonsterRespawns(raw.world.monsterRespawns),
      dailyXpBonus: normalizeDailyXpBonus(raw.world.dailyXpBonus) };
    store = s;
    const pendingGrandfatherListings = [];
    for (const [key, rawAccount] of Object.entries(raw.accounts)) {
      const rp = isObj(rawAccount.profile) ? rawAccount.profile : {};
      const account = {
        id: rawAccount.id, login: rawAccount.login, salt: rawAccount.salt, hash: rawAccount.hash, algo: 'scrypt',
        createdAt: Number.isFinite(rawAccount.createdAt) ? rawAccount.createdAt : 0,
        profile: emptyProfile(),
        revision: Number.isInteger(rawAccount.revision) && rawAccount.revision >= 0 ? rawAccount.revision : 0,
        updatedAt: Number.isFinite(rawAccount.updatedAt) ? rawAccount.updatedAt : 0,
        private: normalizePrivateDetails(rawAccount.private),
        ...(normalizeEligibility(rawAccount.eligibility) ? { eligibility: normalizeEligibility(rawAccount.eligibility) } : {}),
        ...(normalizePasswordReset(rawAccount.passwordReset) ? { passwordReset: normalizePasswordReset(rawAccount.passwordReset) } : {}),
        ...(rawAccount.mustChangePassword === true ? { mustChangePassword: true } : {}),
        server: { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: normalizeGlorysBalance(rawAccount.server?.glorys), glorysHeld: normalizeGlorysBalance(rawAccount.server?.glorysHeld), characterSlotsUnlocked: rawAccount.server?.characterSlotsUnlocked, slotAdminAudit: normalizeSlotAdminAudit(rawAccount.server?.slotAdminAudit), petAdminAudit: normalizePetAdminAudit(rawAccount.server?.petAdminAudit), legacyMigrationDone: rawAccount.server?.legacyMigrationDone === true, migratedFrom: parsed.kind },
      };
      s.accounts[key] = account;
      const profile = emptyProfile();
      profile.characters = Array.from({ length: MAX_CHARACTER_SLOTS }, (_, i) => normalizeCharacter(Array.isArray(rp.characters) ? rp.characters[i] : null, i));
      // Indice 3 sem marca preservado como personagem normal existente.
      account.profile = profile;
      characterSlotsUnlockedOf(account); // conta antiga com 1, 2 ou mais personagens mantem todos jogaveis
      normalizeLegacyMigrationState(account);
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
          const gid = isSafeId(rg.id) && !s.guilds[rg.id] ? rg.id : newId('guild');
          s.guilds[gid] = { id: gid, name: clean(rg.name, 24), nameKey, emblem: GUILD_EMBLEMS.has(rg.emblem) ? rg.emblem : 'shield', leaderAccountKey: key, createdAt: int(rg.createdAt, 0, Date.now(), Date.now()), members: { [key]: { accountKey: key, accountId: account.id, login: account.login, charName: leaderChar.name, classId: leaderChar.classId, level: leaderChar.level, role: 'leader', joinedAt: Date.now() } }, invites: {} };
        } else if (leaderChar && guildOfAccount(key)) {
          // ja membro de guild global migrada de outra conta: mantem a global
        }
      }
      // Anuncios sao processados depois de todas as contas existirem:
      // copia cacheada no perfil de outro jogador devolve/vende para o
      // dono identificado (ownerId), nunca para quem tinha a copia.
      const listings = isObj(rp.market) && Array.isArray(rp.market.listings) ? rp.market.listings : [];
      for (const rl of listings) if (isObj(rl) && !rl.simulated) pendingGrandfatherListings.push({ holderKey: key, rl });
    }
    const processedGrandfatherListings = new Set();
    for (const { holderKey, rl } of pendingGrandfatherListings) {
      // Copia cacheada do mesmo anuncio em outro perfil nao duplica.
      // Anuncios parciais distintos do mesmo stack (ids de anuncio
      // diferentes, mesmo item) acumulam em escrow, cada um com sua qtd.
      const listingKey = isSafeId(rl.id) ? 'id:' + rl.id : null;
      if (listingKey && processedGrandfatherListings.has(listingKey)) continue;
      if (listingKey) processedGrandfatherListings.add(listingKey);
      const ownerEntry = rl.ownerId
        ? Object.entries(s.accounts).find(([, a]) => a.id === rl.ownerId)
        : null;
      const key = ownerEntry ? ownerEntry[0] : holderKey;
      const account = s.accounts[key];
      if (!account) continue;
      const profile = account.profile;
      if (!rl.item && (rl.sourceType === 'potHp' || rl.sourceType === 'potMp')) {
        const quantity = int(rl.quantity, 1, 100, 1);
        if (!validGlorysPrice(rl.priceGlorys)) { deliverOrOverflow(key, rl.sourceType, quantity); continue; }
        const lid = safeListingId(rl.id, s.market.listings);
        const sellerChar = profile.characters.find(Boolean);
        const item = normalizeItem({ id: 'listing-' + lid, kind: rl.sourceType === 'potMp' ? 'potion_mp' : 'potion_hp', name: rl.sourceType === 'potMp' ? '🔵 Poção de Mana' : '🧪 Poção de HP', rarity: 'common', level: 1, count: quantity });
        s.market.listings[lid] = { id: lid, sellerAccountKey: key, sellerAccountId: account.id, sellerName: clean(rl.ownerName || rl.sellerName, 24) || sellerChar?.name || account.login, sellerClassId: validClassId(rl.sellerClassId) || validClassId(rl.ownerClassId) || validClassId(sellerChar?.classId), sourceType: rl.sourceType, item, quantity, priceGlorys: rl.priceGlorys, status: 'open', createdAt: int(rl.createdAt, 0, Date.now(), Date.now()) };
        continue;
      }
      if (!rl.item) continue;
      const item = normalizeItem(rl.item);
      if (!item) continue;
      // Quantidade do anuncio manda no stack: item.count pode ser a pilha
      // inteira antiga e rl.quantity a parte anunciada. Nunca cunhar alem
      // do count bruto gravado no item do anuncio.
      const rawItemCount = int(rl.item.count, 1, 100000, 1);
      const listingQuantity = item.stackable || item.kind === 'potion_hp' || item.kind === 'potion_mp'
        ? Math.min(int(rl.quantity, 1, 100000, rawItemCount), rawItemCount) : 1;
      item.count = Math.min(100, listingQuantity);
      // Item unico ja em escrow (copia repetida): nao duplica. Stack
      // parcial distinto do mesmo id acumula com id proprio abaixo.
      if (!item.stackable && Object.values(s.market.listings).some(l => l.item?.id === item.id)) continue;
      const ownerHasItem = collectItems(profile).some(({ item: owned }) => owned.id === item.id);
      if (ownerHasItem && !item.stackable) continue; // ja esta com o dono
      if (!item.stackable) {
        // Copia do mesmo item em perfil alheio sai: identidade e unica e
        // o item volta/vende pelo dono, sem duplicar.
        for (const [otherKey, other] of Object.entries(s.accounts)) {
          if (otherKey === key) continue;
          for (const c of other.profile.characters || []) {
            if (!c) continue;
            c.inventory = (c.inventory || []).filter(i => i.id !== item.id);
            for (const slot of Object.keys(c.equipment || {})) if (c.equipment[slot]?.id === item.id) delete c.equipment[slot];
          }
          if (other.profile.chest) other.profile.chest.items = other.profile.chest.items.filter(i => i.id !== item.id);
        }
      }
      registerItem(key, item, 'grandfather-' + parsed.kind);
      if (!validGlorysPrice(rl.priceGlorys)) { deliverOrOverflow(key, item, listingQuantity); continue; }
      // Stack parcial: restante na mochila ou escrow anterior compartilha
      // o id antigo; cada parte em escrow ganha id proprio.
      const sellerChar = profile.characters.find(Boolean);
      let remainingQuantity = listingQuantity, firstChunk = true;
      while (remainingQuantity > 0) {
        const chunk = Math.min(stackCapOf(item), remainingQuantity);
        const chunkItem = firstChunk ? item : { ...clone(item), id: newId('item') };
        chunkItem.count = chunk;
        if (item.stackable && (ownerHasItem || Object.values(s.market.listings).some(l => l.item?.id === chunkItem.id))) {
          chunkItem.id = newId('item'); registerItem(key, chunkItem, 'grandfather-split');
        }
        const lid = firstChunk ? safeListingId(rl.id, s.market.listings) : newId('listing');
        s.market.listings[lid] = { id: lid, sellerAccountKey: key, sellerAccountId: account.id, sellerName: clean(rl.ownerName || rl.sellerName, 24) || sellerChar?.name || account.login, sellerClassId: validClassId(rl.sellerClassId) || validClassId(rl.ownerClassId) || validClassId(sellerChar?.classId), sourceType: ['potHp', 'potMp'].includes(rl.sourceType) ? rl.sourceType : 'item', item: chunkItem, quantity: chunk, priceGlorys: rl.priceGlorys, status: 'open', createdAt: int(rl.createdAt, 0, Date.now(), Date.now()) };
        remainingQuantity -= chunk; firstChunk = false;
      }
    }
    s.glorysWithdrawals = normalizeGlorysWithdrawals(raw.glorysWithdrawals);
    s.glorysLedger = normalizeGlorysLedger(raw.glorysLedger);
    reconcileGlorysWithdrawalReserves(s);
    ensureGlorysLedger(s);
    migrateWorldScale(s); migrateCityScale(s);
    migrateVisualSlotUnlock(s); removeGuardianMantleFromMarcelo(s);
    for (const key of Object.keys(s.accounts)) syncSummaries(key);
    recomputeLedger();
    return s;
  }
  function applyPersistedBossDeadUntil() {
    if (!bossMonster) return;
    // Prazo antigo de 24h nao vale mais: teto de 1min a partir do boot.
    const deadUntil = Math.min(Number.isFinite(store.boss?.deadUntil) ? store.boss.deadUntil : 0, Date.now() + bossRespawnMs);
    if (deadUntil > Date.now()) {
      bossMonster.deadUntil = deadUntil; if (store.boss) store.boss.deadUntil = deadUntil;
      bossMonster.hp = 0;
      bossMonster.x = BOSS_HOME.x; bossMonster.y = BOSS_HOME.y;
      bossMonster.homeX = BOSS_HOME.x; bossMonster.homeY = BOSS_HOME.y;
      bossMonster.targetId = null; bossMonster.pendingAttack = null; bossMonster.state = 'idle';
      bossMonster.contribAccount.clear(); bossMonster.contribParty.clear(); bossMonster.participants.clear();
      bossMonster.threat?.clear(); bossMonster.tauntUntil = 0; bossMonster.tauntTargetId = null;
    } else if (store.boss) store.boss.deadUntil = 0;
  }
  function adoptParsed(parsed, text) {
    store = normalizeLoadedStore(parsed);
    applyPersistedBossDeadUntil();
    applyPersistedMonsterRespawns();
    storeRevision = parsed.storeRevision;
    lastBackupAt = parsed.lastBackupAt || 0;
    lastPersistedText = text;
  }

  // ----- banco externo (Upstash Redis REST) com retry ----------------------
  // Sem segredo no codigo: URL/token vem de variavel de ambiente no host.
  // Falha transitoria (rede, 429, 5xx) retenta ate retryAttempts com espera
  // crescente; erro permanente (4xx) falha na hora.
  async function externalCommand(command, { timeoutMs = 8000, attempts = retryAttempts } = {}) {
    let lastErr;
    for (let attempt = 1; attempt <= attempts; attempt++) {
      try {
        const res = await fetchImpl(externalUrl, {
          method: 'POST',
          headers: { authorization: 'Bearer ' + externalToken, 'content-type': 'application/json' },
          body: JSON.stringify(command),
          signal: typeof AbortSignal !== 'undefined' && AbortSignal.timeout ? AbortSignal.timeout(timeoutMs) : undefined,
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
        if (!retryable || attempt === attempts) throw err;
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
      ...(isObj(store.glorysOrders) && Object.keys(store.glorysOrders).length ? { glorysOrders: store.glorysOrders } : {}),
      ...(isObj(store.glorysWithdrawals) && Object.keys(store.glorysWithdrawals).length ? { glorysWithdrawals: store.glorysWithdrawals } : {}),
      ...(isObj(store.glorysLedger) ? { glorysLedger: store.glorysLedger } : {}),
      ...(Array.isArray(store.deathLogs) && store.deathLogs.length ? { deathLogs: store.deathLogs } : {}),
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
  async function persistStore({ forceBackup = false, skipBackup = false, mergeExclusion = null } = {}) {
    if (storageError) throw storageError;
    const now = Date.now();
    const backupDue = !skipBackup && !!lastPersistedText && (forceBackup || now - lastBackupAt >= backupIntervalMs);
    const nextRevision = storeRevision + 1;
    const nextLastBackupAt = backupDue ? now : lastBackupAt;
    const text = serializeStore(nextRevision, nextLastBackupAt);
    const slot = (Math.floor(now / Math.max(1, backupIntervalMs || 1)) % BACKUP_SLOTS) + 1; // rotacao por janela de tempo: 7 backups de periodos distintos
    const conflict = currentText => {
      const localBefore = clone(store);
      if (currentText) { try { adoptParsed(parseStoreText(currentText), currentText); mergeProgressionIntoStore(localBefore, mergeExclusion); } catch { /* mantem estado local */ } }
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
          lastPersistedText || '', text, backupDue ? lastPersistedText : ''], { timeoutMs: 3000, attempts: 2 });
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
            text, backupDue ? '1' : ''], { timeoutMs: 3000, attempts: 2 });
        } catch (err) {
          if (err && (err.status || err.name === 'AbortError' || err.name === 'TimeoutError')) throw err; // rede/timeout nao e falta de sha1hex: legado so dobraria a espera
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
      accounts[key] = { profile: clone(a.profile), server: clone(a.server), revision: a.revision,
        eligibility: normalizeEligibility(a.eligibility) };
    return { accounts, world: clone(store.world), pendingDrops: clone(store.pendingDrops || {}), glorysWithdrawals: clone(store.glorysWithdrawals || {}), glorysLedger: clone(store.glorysLedger || null),
      memorial: clone(store.memorial || []), tombstones: clone(store.tombstones || []) };
  }
  // saveSoon coalescido com intervalo minimo: rajada de kills/pickups/pocoes
  // vira no maximo 1 gravacao completa a cada 750ms (antes: 1 por evento,
  // cada uma serializando+checksum+REST do store inteiro no meio do combate).
  // A primeira de uma rajada sai na hora; as seguintes esperam a janela e
  // capturam todas as mutacoes do meio. Critico (morte, desconexao, ghost,
  // revive, mapa liberado) fura a janela e grava na hora. saveStore direto
  // (commit/admin/shutdown) continua imediato e sem coalescencia.
  const SAVE_SOON_MIN_MS = 3000;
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
    // Snapshot/serializacao do store inteiro fora do caminho da resposta
    // HTTP que disparou o save (login/perfil): primeiro flush, depois grava.
    const runSave = () => {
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
    };
    if (typeof setImmediate === 'function') setImmediate(runSave);
    else setTimeout(runSave, 0);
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
  // Exclusao de mercado: transacao que falhou ao salvar/CAS volta pura
  // (anuncio e saldos do estado fresco/snapshot mandam); o merge de
  // progressao nao pode entregar o item ao comprador/dono por fora nem
  // duplicar stack/pocao da transacao, senao o anuncio reabre vendido.
  function mergeProgressionIntoStore(local, exclusion = null) {
    if (!local || !local.accounts) return;
    // Memorial/tombstones da instancia que perdeu o CAS nao somem no merge
    // (Marcelo, 2026-12-17: morreu com dashboard fechado e o revive nao
    // aparecia). Morte registrada localmente vence personagem vivo na
    // versao fresca; entrada ja revivida (marcada na conta) nao volta.
    {
      const revivedIds = new Set();
      for (const a of Object.values(store.accounts))
        for (const id of (Array.isArray(a.server?.revivedMemorialIds) ? a.server.revivedMemorialIds : [])) revivedIds.add(id);
      for (const la of Object.values(local.accounts))
        for (const id of (Array.isArray(la.server?.revivedMemorialIds) ? la.server.revivedMemorialIds : [])) revivedIds.add(id);
      const freshMemorialIds = new Set((store.memorial || []).map(m => m.id));
      for (const m of (Array.isArray(local.memorial) ? local.memorial : [])) {
        if (!m || !m.id || freshMemorialIds.has(m.id) || revivedIds.has(m.id)) continue;
        const acc = store.accounts[m.accountKey];
        if (!acc) continue;
        const aliveSlot = (acc.profile?.characters || []).findIndex(c => c && m.createdAt && c.createdAt === m.createdAt);
        if (aliveSlot >= 0) {
          const localAcc = local.accounts[m.accountKey];
          const localStillAlive = (localAcc?.profile?.characters || []).some(c => c && c.createdAt === m.createdAt);
          if (localStillAlive) continue; // entrada velha, revive aconteceu na fresca
          acc.profile.characters[aliveSlot] = null; // morte local autoritativa
        }
        store.memorial.push(clone(m)); freshMemorialIds.add(m.id);
      }
      if (store.memorial.length > 1000) store.memorial = store.memorial.slice(-1000);
      const freshTombIds = new Set((store.tombstones || []).map(t => t.id));
      for (const t of (Array.isArray(local.tombstones) ? local.tombstones : [])) {
        if (!t || !t.id || freshTombIds.has(t.id)) continue;
        store.tombstones.push(clone(t)); freshTombIds.add(t.id);
      }
      if (store.tombstones.length > 1000) store.tombstones = store.tombstones.slice(-1000);
      // Marcas de revive das duas instancias se unem.
      for (const [key, la] of Object.entries(local.accounts)) {
        const a = store.accounts[key]; if (!a || !isObj(a.server)) continue;
        const ids = new Set([...(Array.isArray(a.server.revivedMemorialIds) ? a.server.revivedMemorialIds : []),
          ...(Array.isArray(la.server?.revivedMemorialIds) ? la.server.revivedMemorialIds : [])]);
        if (ids.size) a.server.revivedMemorialIds = [...ids].slice(-100);
      }
    }
    const totalXp = totalXpCurrent;
    const excludedIds = new Set(exclusion?.itemIds || []);
    // Manto removido da conta do Marcelo nao volta por merge CAS.
    for (const id of normalizeGuardianMantleRemoval(store.world?.guardianMantleRemoval)?.removedItemIds || []) excludedIds.add(id);
    for (const id of normalizeGuardianMantleRemoval(local.world?.guardianMantleRemoval)?.removedItemIds || []) excludedIds.add(id);
    for (const a of [...Object.values(store.accounts), ...Object.values(local.accounts)])
      for (const id of (Array.isArray(a.server?.removedGuardianMantleItemIds) ? a.server.removedGuardianMantleItemIds : [])) excludedIds.add(id);
    const escrowById = new Map(escrowItems().map(({ item, owner }) => [item.id, { item, owner }]));
    const freshItemIds = new Set(escrowById.keys());
    for (const a of Object.values(store.accounts)) for (const { item } of collectItems(a.profile)) freshItemIds.add(item.id);
    for (const d of Object.values(store.pendingDrops || {})) if (d.item) freshItemIds.add(d.item.id);
    for (const [key, la] of Object.entries(local.accounts)) {
      const a = store.accounts[key]; if (!a || !la.profile) continue;
      const lp = la.profile, p = a.profile;
      // Anti-dupe CAS: stack/pocao/item so sobem com PROVENIENCIA (guarda
      // de loot/entrega nova da instancia que perdeu o CAS). Total local
      // maior sem guarda e snapshot velho de item vendido/consumido na
      // instancia fresca: nao ressuscita.
      const freshGuardIds = new Set((Array.isArray(a.server?.lootGuards) ? a.server.lootGuards : []).map(g => g.id));
      const newGuards = (Array.isArray(la.server?.lootGuards) ? la.server.lootGuards : []).filter(g => g && !freshGuardIds.has(g.id));
      const provenItemIds = new Set(newGuards.map(g => g.itemId).filter(Boolean));
      const provenStackQty = {}, provenPotionQty = {};
      for (const g of newGuards) {
        if (g.stackKey && Number.isFinite(g.stackQty)) { const k = canonicalStackKey(g.stackKey); provenStackQty[k] = Math.max(provenStackQty[k] || 0, g.stackQty); }
        for (const kind of ['potHp', 'potMp']) if (Number.isFinite(g[kind])) { const k = g.slotIndex + ':' + kind; provenPotionQty[k] = Math.max(provenPotionQty[k] || 0, g[kind]); }
        if (typeof g.id === 'string' && g.id.startsWith('loot:')) delete store.pendingDrops[g.id.slice(5)];
      }
      const localEligibility = normalizeEligibility(la.eligibility);
      if (localEligibility && !normalizeEligibility(a.eligibility)) a.eligibility = localEligibility;
      if (!isObj(a.server)) a.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
      const freshUnlockedBefore = characterSlotsUnlockedOf(a);
      const localUnlocked = isObj(la.server) && Number.isInteger(la.server.characterSlotsUnlocked)
        ? normalizeCharacterSlotsUnlocked(la.server.characterSlotsUnlocked, lp.characters) : freshUnlockedBefore;
      // Chave consumida na instancia fresca nao ressuscita pelo snapshot
      // velho local: a diferenca de slots liberados abate do stack.
      let slotKeysConsumedInFresh = Math.max(0, freshUnlockedBefore - localUnlocked);
      if (localUnlocked > freshUnlockedBefore) {
        // Uso na instancia que perdeu o CAS: so libera slot removendo a
        // chave do perfil fresco. Se a chave ja saiu (venda), nao cunha.
        let need = localUnlocked - freshUnlockedBefore;
        const lists = [p.chest?.items || [], ...(p.characters || []).filter(Boolean).map(c => c.inventory || [])];
        for (const list of lists) {
          for (let i = list.length - 1; i >= 0 && need > 0; i--) {
            const item = list[i];
            if (item?.kind !== 'character_slot') continue;
            const take = Math.min(need, item.count || 1);
            item.count = (item.count || 1) - take; need -= take;
            if (item.count <= 0) list.splice(i, 1);
          }
        }
        const removed = (localUnlocked - freshUnlockedBefore) - need;
        a.server.characterSlotsUnlocked = freshUnlockedBefore + removed;
        slotKeysConsumedInFresh = 0;
      }
      // Ajuste manual de slots (dashboard) na instancia que perdeu o CAS:
      // a auditoria e a prova. Une as duas trilhas e, se o ajuste local e
      // o mais novo e nenhuma Chave foi usada na fresca depois dele, o
      // total definido pelo admin vale sem consumir Chave nenhuma. Sem
      // auditoria nova, vale a regra antiga acima (Chave consumida).
      {
        const freshAudit = slotAdminAuditOf(a);
        const localAudit = normalizeSlotAdminAudit(la.server?.slotAdminAudit);
        const freshIds = new Set(freshAudit.map(e => e.id));
        const localOnly = localAudit.filter(e => !freshIds.has(e.id));
        if (localOnly.length) {
          const merged = normalizeSlotAdminAudit([...freshAudit, ...localOnly]);
          a.server.slotAdminAudit = merged;
          const latestLocal = localOnly[localOnly.length - 1];
          const latestFresh = freshAudit[freshAudit.length - 1] || null;
          const freshKeyUseAfter = Object.values(isObj(a.server.slotUseRequests) ? a.server.slotUseRequests : {})
            .some(rec => Number.isFinite(rec?.at) && rec.at > latestLocal.at);
          if ((!latestFresh || latestLocal.at > latestFresh.at) && !freshKeyUseAfter) {
            const existingNormal = normalCharacterCount(p.characters);
            a.server.characterSlotsUnlocked = Math.max(existingNormal,
              Math.min(MAX_NORMAL_CHARACTER_SLOTS, latestLocal.after));
            slotKeysConsumedInFresh = 0;
          }
        }
      }
      // Idempotencia do uso autoritativo tambem mescla, sem repetir.
      if (isObj(la.server?.slotUseRequests)) {
        if (!isObj(a.server.slotUseRequests)) a.server.slotUseRequests = {};
        for (const [rid, rec] of Object.entries(la.server.slotUseRequests))
          if (!a.server.slotUseRequests[rid]) a.server.slotUseRequests[rid] = clone(rec);
      }
      for (let slot = 0; slot < MAX_CHARACTER_SLOTS; slot++) {
        const lc = lp.characters?.[slot], c = p.characters?.[slot];
        if (lc && !c) {
          if (lc.reviveExtra) continue; // extra so nasce no revive admin, merge nao cria
          if (store.tombstones.some(t => tombstoneMatchesCharacter(t, key, lc, slot))) continue; // morto/excluido nao ressuscita
          const mergedChar = clone(lc); mergedChar.xp = migrateXpToCurrent(mergedChar.level || 1, mergedChar.xp, mergedChar.xpCurveVersion); mergedChar.xpCurveVersion = XP_CURVE_VERSION;
          // Item em escrow/excluido nao entra junto com o personagem.
          mergedChar.inventory = (mergedChar.inventory || []).filter(i => provenItemIds.has(i.id) && !excludedIds.has(i.id) && !escrowById.has(i.id) && !freshItemIds.has(i.id));
          for (const equipSlot of Object.keys(mergedChar.equipment || {}))
            if (mergedChar.equipment[equipSlot] && (!provenItemIds.has(mergedChar.equipment[equipSlot].id) || excludedIds.has(mergedChar.equipment[equipSlot].id) || escrowById.has(mergedChar.equipment[equipSlot].id) || freshItemIds.has(mergedChar.equipment[equipSlot].id)))
              delete mergedChar.equipment[equipSlot];
          p.characters[slot] = mergedChar; continue;
        }
        if (!lc || !c || lc.createdAt !== c.createdAt) continue;
        if (totalXp(lc) > totalXp(c)) { c.level = lc.level; c.xp = migrateXpToCurrent(lc.level || 1, lc.xp, lc.xpCurveVersion); c.xpCurveVersion = XP_CURVE_VERSION; }
        c.kills = Math.max(c.kills || 0, lc.kills || 0);
        const excludedPots = exclusion?.potions?.[key] || {};
        c.potHp = Math.max(c.potHp || 0, Math.min((lc.potHp || 0) - (excludedPots.potHp || 0), provenPotionQty[slot + ':potHp'] || 0));
        c.potMp = Math.max(c.potMp || 0, Math.min((lc.potMp || 0) - (excludedPots.potMp || 0), provenPotionQty[slot + ':potMp'] || 0));
        c.playSeconds = Math.max(c.playSeconds || 0, lc.playSeconds || 0);
        c.skillReadyAt = [0, 1, 2, 3].map(i => Math.max(c.skillReadyAt?.[i] || 0, lc.skillReadyAt?.[i] || 0)); // cooldown nao zera no merge CAS
        c.stats = c.stats || {};
        for (const k of ['elites', 'bossKills', 'rareItems', 'drops']) c.stats[k] = Math.max(c.stats[k] || 0, lc.stats?.[k] || 0);
      }
      if (lp.chest && p.chest) {
        p.chest.capacity = Math.max(p.chest.capacity || 20, lp.chest.capacity || 20);
        // Identidade global: item que ja existe em qualquer perfil, em
        // escrow ou drop pendente nao entra de novo em outra conta.
        const have = freshItemIds;
        for (const { item } of collectItems(lp)) {
          if (item.stackable || !provenItemIds.has(item.id) || have.has(item.id) || excludedIds.has(item.id)) continue;
          p.chest.items.push(clone(item)); have.add(item.id); // overflow: item nunca some no merge
        }
        // Stacks: total local maior vence (pickup/troca da instancia que
        // perdeu o CAS nao some); diferenca entra no bau, overflow se preciso.
        // Escrow proprio e quantidade da transacao excluida nao contam.
        const stackTotalsOf = profile => { const t = {}; for (const { item } of collectItems(profile)) if (item.stackable) { const k = stackKeyOf(item); t[k] = (t[k] || 0) + (item.count || 1); } return t; };
        const escrowStacks = {};
        for (const { item, owner } of escrowItems()) if (owner === key && item.stackable) { const k = stackKeyOf(item); escrowStacks[k] = (escrowStacks[k] || 0) + (item.count || 1); }
        const otherEscrowStacks = {}, seenEscrowIds = new Set();
        for (const { item } of collectItems(lp)) {
          if (!item.stackable || seenEscrowIds.has(item.id)) continue;
          const escrow = escrowById.get(item.id);
          if (escrow && escrow.owner !== key) {
            seenEscrowIds.add(item.id);
            const k = stackKeyOf(item);
            otherEscrowStacks[k] = (otherEscrowStacks[k] || 0) + (escrow.item.count || 1);
          }
        }
        const excludedStacks = {};
        for (const [k, v] of Object.entries(exclusion?.stacks?.[key] || {})) excludedStacks[canonicalStackKey(k)] = (excludedStacks[canonicalStackKey(k)] || 0) + v;
        const localStacks = stackTotalsOf(lp), freshStacks = stackTotalsOf(p);
        for (const { item } of collectItems(lp)) {
          if (!item.stackable) continue;
          const k = stackKeyOf(item);
          let missing = Math.min(localStacks[k] || 0, provenStackQty[k] || 0) - (freshStacks[k] || 0) - (escrowStacks[k] || 0) - (otherEscrowStacks[k] || 0) - (excludedStacks[k] || 0)
            - (k === 'character_slot' ? slotKeysConsumedInFresh : 0);
          if (missing <= 0) continue;
          for (const ex of p.chest.items) {
            if (!missing) break;
            if (ex.stackable && stackKeyOf(ex) === k && (ex.count || 1) < stackCapOf(ex)) { const add = Math.min(stackCapOf(ex) - (ex.count || 1), missing); ex.count = (ex.count || 1) + add; missing -= add; freshStacks[k] = (freshStacks[k] || 0) + add; }
          }
          while (missing > 0) { const chunk = Math.min(stackCapOf(item), missing); p.chest.items.push({ ...clone(item), id: newId('item'), count: chunk }); missing -= chunk; freshStacks[k] = (freshStacks[k] || 0) + chunk; }
        }
      }
      // Buffs por slot no merge CAS: prazo mais tarde vence por tipo,
      // so com a mesma identidade (createdAt) viva dos dois lados.
      // Personagem apagado/morto ou slot reusado nao herda buff.
      if (isObj(la.server?.buffsBySlot)) {
        if (!isObj(a.server.buffsBySlot)) a.server.buffsBySlot = {};
        for (const [slotKey, localBuff] of Object.entries(la.server.buffsBySlot)) {
          const slot = Number(slotKey);
          const freshChar = p.characters?.[slot], localChar = lp.characters?.[slot];
          if (!freshChar || !localChar || freshChar.createdAt !== localChar.createdAt) continue;
          if (localBuff?.charCreatedAt != null && localBuff.charCreatedAt !== freshChar.createdAt) continue;
          const cur = isObj(a.server.buffsBySlot[slot]) ? a.server.buffsBySlot[slot] : {};
          if (cur.charCreatedAt != null && cur.charCreatedAt !== freshChar.createdAt) continue;
          const mergedBuff = { ...cur, charCreatedAt: freshChar.createdAt ?? null };
          for (const [untilKey, multKey] of [['buffUntil', 'buffMult'], ['heartUntil', 'heartMult'], ['louvorUntil', 'louvorMult']]) {
            if ((localBuff[untilKey] || 0) > (mergedBuff[untilKey] || 0)) {
              mergedBuff[untilKey] = localBuff[untilKey]; mergedBuff[multKey] = localBuff[multKey] || 1;
            }
          }
          for (const untilKey of ['elixirUntil', 'shieldUntil', 'tankUntil', 'egideUntil'])
            mergedBuff[untilKey] = Math.max(mergedBuff[untilKey] || 0, localBuff[untilKey] || 0);
          a.server.buffsBySlot[slot] = mergedBuff;
        }
      }
      // Guardas de loot das duas instancias se unem (sem evictar as novas).
      if (Array.isArray(la.server?.lootGuards) && la.server.lootGuards.length) {
        const byId = new Map((Array.isArray(a.server?.lootGuards) ? a.server.lootGuards : []).map(g => [g.id, g]));
        for (const g of la.server.lootGuards) if (!byId.has(g.id) && !excludedIds.has(g.itemId)) byId.set(g.id, clone(g));
        a.server.lootGuards = [...byId.values()].filter(g => !excludedIds.has(g.itemId)); // guarda nao evicta: evictar reabria sumico de loot
        for (const g of a.server.lootGuards) if (g.stackKey) g.stackKey = canonicalStackKey(g.stackKey);
      }
      if (la.server?.pets && a.server?.pets) {
        a.server.pets = normalizePets(a.server.pets);
        const localPets = normalizePets(la.server.pets);
        a.server.pets.skillReadyAt = Math.max(a.server.pets.skillReadyAt || 0, localPets.skillReadyAt || 0); // cooldown global nao zera no merge CAS
        if (!isObj(a.server.pets.vitals)) a.server.pets.vitals = {};
        for (const [pet, v] of Object.entries(localPets.vitals || {})) if (PET_KEYS.has(pet) && isObj(v) && (v.at || 0) > (a.server.pets.vitals[pet]?.at || 0)) a.server.pets.vitals[pet] = clone(v);
        if (!isObj(a.server.pets.down)) a.server.pets.down = {};
        for (const [pet, v] of Object.entries(localPets.down || {})) if (PET_KEYS.has(pet) && isObj(v) && (v.until || 0) > (a.server.pets.down[pet]?.until || 0)) a.server.pets.down[pet] = clone(v);
        for (const [pet, v] of Object.entries(localPets.unlocked || {})) if (v && PET_KEYS.has(pet)) a.server.pets.unlocked[pet] = true;
        for (const [pet, v] of Object.entries(localPets.kills || {})) if (PET_KEYS.has(pet)) a.server.pets.kills[pet] = Math.max(a.server.pets.kills[pet] || 0, v || 0);
        for (const pet of PET_KEYS) {
          const freshProg = a.server.pets.progress[pet], localProg = localPets.progress[pet];
          const freshResetSeq = a.server.pets.attrResetSeq?.[pet] || 0;
          const localResetSeq = localPets.attrResetSeq?.[pet] || 0;
          const progressBase = petTotalXpOf(localProg) > petTotalXpOf(freshProg) ? localProg : freshProg;
          if (freshResetSeq !== localResetSeq) {
            // Reset e a unica operacao que diminui gasto. A sequencia maior
            // vence os attrs mesmo se a outra instancia ganhou XP depois;
            // nivel/XP continuam pelo maior progresso.
            const attrsWinner = freshResetSeq > localResetSeq ? freshProg : localProg;
            a.server.pets.progress[pet] = normalizePetProgressEntry({ level: progressBase.level, xp: progressBase.xp, attrs: clone(attrsWinner.attrs) });
          } else if (petTotalXpOf(localProg) > petTotalXpOf(freshProg)) a.server.pets.progress[pet] = clone(localProg);
          else {
            const freshSpent = PET_ATTR_KEYS.reduce((n, k) => n + (freshProg.attrs[k] || 0), 0);
            const localSpent = PET_ATTR_KEYS.reduce((n, k) => n + (localProg.attrs[k] || 0), 0);
            if (localSpent > freshSpent && localProg.level === freshProg.level) a.server.pets.progress[pet].attrs = clone(localProg.attrs);
          }
          const mergedResetSeq = Math.max(freshResetSeq, localResetSeq);
          if (!isObj(a.server.pets.attrResetSeq)) a.server.pets.attrResetSeq = {};
          if (mergedResetSeq > 0) a.server.pets.attrResetSeq[pet] = mergedResetSeq;
        }
        // Inventario seguro: itens da instancia fresca mandam (transferencia
        // local nao duplica); capacidade maior so entra se o item de expansao
        // nao estiver mais presente no perfil local, provando o consumo.
        const localExpansionQty = collectItems(lp).filter(({ item }) => item.kind === 'pet_inventory_expansion').reduce((n, { item }) => n + (item.count || 1), 0);
        const freshExpansionQty = collectItems(p).filter(({ item }) => item.kind === 'pet_inventory_expansion').reduce((n, { item }) => n + (item.count || 1), 0);
        if (localPets.inventory.capacity > a.server.pets.inventory.capacity && localExpansionQty < freshExpansionQty)
          a.server.pets.inventory.capacity = Math.min(localPets.inventory.capacity, a.server.pets.inventory.capacity + (freshExpansionQty - localExpansionQty));
        // Liberacao manual na instancia que perdeu o CAS: auditoria e a
        // prova. Une as trilhas e, se a concessao local ativou o primeiro
        // pet e nao ha concessao fresca mais nova, o ativo acompanha.
        const freshPetAudit = petAdminAuditOf(a);
        const localPetAudit = normalizePetAdminAudit(la.server?.petAdminAudit);
        const freshPetAuditIds = new Set(freshPetAudit.map(e => e.id));
        const localOnlyPetAudit = localPetAudit.filter(e => !freshPetAuditIds.has(e.id));
        if (localOnlyPetAudit.length) {
          a.server.petAdminAudit = normalizePetAdminAudit([...freshPetAudit, ...localOnlyPetAudit]);
          const latestLocalGrant = localOnlyPetAudit[localOnlyPetAudit.length - 1];
          const latestFreshGrant = freshPetAudit[freshPetAudit.length - 1] || null;
          if (latestLocalGrant.activated && a.server.pets.unlocked[latestLocalGrant.petType] &&
              (!latestFreshGrant || latestLocalGrant.at > latestFreshGrant.at) &&
              (!a.server.pets.active || a.server.pets.active === latestLocalGrant.activeBefore)) {
            a.server.pets.active = latestLocalGrant.petType;
            a.server.pets.recalled = false;
          }
        }
      }
      a.revision = Math.max(a.revision || 0, la.revision || 0);
    }
    // Drops pendentes mesclam por id sem ressuscitar coleta: item que ja
    // esta em perfil fresco ou escrow nao volta ao chao, e drop coletado
    // na instancia local sai do chao fresco.
    if (isObj(local.pendingDrops)) {
      const localProfileItemIds = new Set();
      for (const la of Object.values(local.accounts)) if (la.profile) for (const { item } of collectItems(la.profile)) localProfileItemIds.add(item.id);
      const collectedDropIds = new Set();
      for (const la of Object.values(local.accounts)) for (const g of la.server?.lootGuards || [])
        if (typeof g.id === 'string' && g.id.startsWith('loot:')) collectedDropIds.add(g.id.slice(5));
      for (const [dropId, drop] of Object.entries(store.pendingDrops || {}))
        if (collectedDropIds.has(dropId) || (drop.item && localProfileItemIds.has(drop.item.id))) delete store.pendingDrops[dropId];
      const freshIdsNow = new Set(escrowById.keys());
      for (const a of Object.values(store.accounts)) for (const { item } of collectItems(a.profile)) freshIdsNow.add(item.id);
      for (const drop of Object.values(local.pendingDrops)) {
        if (!isObj(drop) || !drop.id || collectedDropIds.has(drop.id) || store.pendingDrops[drop.id] || !drop.item) continue;
        if (freshIdsNow.has(drop.item.id) || excludedIds.has(drop.item.id)) continue;
        const protectedKey = drop.item.kind === 'character_slot';
        if (!protectedKey && !(drop.expiresAt > Date.now())) continue;
        const copy = clone(drop);
        if (protectedKey) { copy.protectedOwner = true; copy.reservedFor = copy.reservedFor || copy.ownerAccountKey; copy.reservedUntil = PROTECTED_DROP_EXPIRES_AT; copy.expiresAt = PROTECTED_DROP_EXPIRES_AT; }
        store.pendingDrops[copy.id] = copy;
      }
    }
    if (local.world) {
      store.world.unlockedMap = Math.max(store.world?.unlockedMap || 1, local.world.unlockedMap || 1);
      const freshRelease = normalizeMapRelease(store.world.mapRelease);
      const localRelease = normalizeMapRelease(local.world.mapRelease);
      store.world.mapRelease = localRelease.epoch > freshRelease.epoch ? localRelease
        : freshRelease.epoch > localRelease.epoch ? freshRelease
        : { ...freshRelease, cap: Math.min(freshRelease.cap, localRelease.cap) }; // empate: fail closed
      const freshRemoval = normalizeGuardianMantleRemoval(store.world.guardianMantleRemoval);
      const localRemoval = normalizeGuardianMantleRemoval(local.world.guardianMantleRemoval);
      if (freshRemoval || localRemoval) {
        const ids = [...new Set([...(freshRemoval?.removedItemIds || []), ...(localRemoval?.removedItemIds || [])])].slice(-100);
        store.world.guardianMantleRemoval = { ...(freshRemoval || localRemoval), removedItemIds: ids,
          removedCount: Math.max(freshRemoval?.removedCount || 0, localRemoval?.removedCount || 0) };
        for (const id of ids) delete store.items?.[id];
      }
      // Timer de respawn das duas instancias: o prazo mais tarde vence,
      // nunca ressuscita elite/mini/boss por conflito de save/deploy.
      const mergedRespawns = normalizeMonsterRespawns(store.world.monsterRespawns);
      for (const [netId, e] of Object.entries(normalizeMonsterRespawns(local.world.monsterRespawns)))
        if (!mergedRespawns[netId] || e.deadUntil > mergedRespawns[netId].deadUntil) mergedRespawns[netId] = e;
      store.world.monsterRespawns = mergedRespawns;
      const freshBonus = normalizeDailyXpBonus(store.world.dailyXpBonus);
      const localBonus = normalizeDailyXpBonus(local.world.dailyXpBonus);
      if (localBonus && (!freshBonus || localBonus.day > freshBonus.day)) store.world.dailyXpBonus = localBonus;
      else if (localBonus && freshBonus && localBonus.day === freshBonus.day) {
        // Mesmo dia, horarios diferentes (2 processos): desempate fixo,
        // janela ja observada/concluida vence; senao menor startsAt.
        const score = b => (b.completedAt ? 2 : b.observedActiveAt ? 1 : 0);
        store.world.dailyXpBonus = score(localBonus) > score(freshBonus) || (score(localBonus) === score(freshBonus) && localBonus.startsAt < freshBonus.startsAt) ? localBonus : freshBonus;
      } else store.world.dailyXpBonus = freshBonus;
      applyPersistedMonsterRespawns();
    }
    const freshWithdrawalIdsBeforeMerge = new Set(Object.keys(store.glorysWithdrawals || {}));
    // Retirada no merge pos-conflito: pedido local que a versao fresca nao
    // tem entra uma vez so; estado mais avancado vence (terminal nunca
    // volta a pendente). A reserva e refeita pela soma dos ativos sobre o
    // saldo fresco, entao nao duplica nem some: excesso volta ao
    // disponivel e falta debita dele.
    if (isObj(local.glorysWithdrawals)) {
      if (!isObj(store.glorysWithdrawals)) store.glorysWithdrawals = {};
      const rank = o => o.status === 'pending' ? 0 : o.status === 'approved' ? 1 : 2;
      for (const raw of Object.values(local.glorysWithdrawals)) {
        const order = normalizeGlorysWithdrawal(raw, raw?.id);
        if (!order) continue;
        const fresh = store.glorysWithdrawals[order.id];
        if (!fresh || rank(order) > rank(fresh) ||
            (rank(order) === rank(fresh) && (order.updatedAt || 0) > (fresh.updatedAt || 0)))
          store.glorysWithdrawals[order.id] = order;
      }
      reconcileGlorysWithdrawalReserves(store);
      for (const key of Object.keys(store.accounts)) syncSummaries(key);
    }
    // Livro razao no merge: movimento de retirada da instancia que perdeu
    // o CAS entra uma vez so pelo id, porque o pedido e a reserva dela
    // tambem mesclam. Credito manual, compra e venda locais nao mesclam:
    // a transacao deles voltou atras (409/rollback) e o saldo fresco nao
    // tem o efeito, entao contar o movimento criaria diferenca falsa.
    // Retirada paga so mescla se o pedido ja existia ativo na versao
    // fresca, que e quando a reserva realmente baixa na reconciliacao.
    if (isObj(local.glorysLedger) && store.glorysLedger?.baseline) {
      const localLedger = normalizeGlorysLedger(local.glorysLedger);
      if (localLedger) {
        const have = new Set(store.glorysLedger.movements.map(m => m.id));
        for (const movement of localLedger.movements) {
          if (have.has(movement.id)) continue;
          if (!movement.type.startsWith('withdrawal_')) continue;
          if (movement.type === 'withdrawal_paid') {
            const freshOrder = (store.glorysWithdrawals || {})[movement.reference];
            const localOrder = isObj(local.glorysWithdrawals) ? local.glorysWithdrawals[movement.reference] : null;
            if (!freshOrder || !localOrder || !freshWithdrawalIdsBeforeMerge.has(movement.reference)) continue;
          }
          store.glorysLedger.movements.push(movement);
          have.add(movement.id);
        }
        store.glorysLedger.movements.sort((a, b) => a.at - b.at);
        const stored = { ...store.glorysLedger.counters };
        recomputeGlorysCounters(store.glorysLedger);
        for (const key of Object.keys(stored))
          if (stored[key] > store.glorysLedger.counters[key]) store.glorysLedger.counters[key] = stored[key];
        // Pedido de credito manual ja gravado na versao fresca nao some;
        // o local que perdeu o CAS nao entra, o admin tenta de novo.
      }
    }
    recomputeLedger();
  }
  // Fila de mutacao: checar + alterar + gravar + desfazer sem corrida dentro
  // desta instancia (registro, perfil, guild, mercado, admin import/backup).
  // Fila serial com prioridade p/ auth: cadastro/recuperacao/troca nao
  // ficam atras de uma rajada de saves de perfil ja enfileirados (a
  // mutacao em andamento nunca e interrompida). Sem isso, CAS lento +
  // fila estourava o timeout do cliente no cadastro.
  let mutationRunning = false;
  const mutationQueues = { high: [], normal: [] };
  function withMutation(fn, { priority = 'normal' } = {}) {
    return new Promise((resolve, reject) => {
      mutationQueues[priority === 'high' ? 'high' : 'normal'].push({ fn, resolve, reject });
      pumpMutations();
    });
  }
  async function pumpMutations() {
    if (mutationRunning) return;
    mutationRunning = true;
    try {
      for (;;) {
        const job = mutationQueues.high.shift() || mutationQueues.normal.shift();
        if (!job) break;
        try { await ready; job.resolve(await job.fn()); }
        catch (err) { job.reject(err); }
      }
    } finally { mutationRunning = false; }
  }
  // O que a transacao de mercado entregou: fora do merge pos-falha/CAS.
  function marketMergeExclusion(result, accountKey) {
    const exclusion = { itemIds: [], stacks: {}, potions: {} };
    const addBundle = (key, bundle) => {
      if (!key || !bundle) return;
      for (const item of bundle.items || []) {
        if (!item) continue;
        exclusion.itemIds.push(item.id);
        if (item.stackable) {
          const byKey = exclusion.stacks[key] || (exclusion.stacks[key] = {});
          const k = stackKeyOf(item);
          byKey[k] = (byKey[k] || 0) + (item.count || 1);
        }
      }
      if (bundle.potions) {
        const pots = exclusion.potions[key] || (exclusion.potions[key] = {});
        for (const kind of ['potHp', 'potMp'])
          if (bundle.potions[kind]) pots[kind] = (pots[kind] || 0) + bundle.potions[kind];
      }
    };
    if (result?.listing?.item) exclusion.itemIds.push(result.listing.item.id);
    if (result?.returned) addBundle(accountKey, result.returned);
    if (result?.buyerReceived) addBundle(result.buyerAccountKey || accountKey, result.buyerReceived);
    return exclusion;
  }
  // Transacao: muta na fila, salva com CAS; recusa/falha volta o snapshot;
  // conflito entre instancias adota a versao fresca e devolve 409 explicito.
  // Mercado: rollback puro do item/saldo/anuncio; progressao concorrente
  // mescla com exclusao da entrega, sem duplicar nem reabrir vendido.
  function commit(mutator, opts = {}) {
    return withMutation(async () => {
      const snapshot = clone(store);
      const snapshotText = lastPersistedText;
      let result;
      try { result = mutator(); } catch (err) { store = snapshot; throw err; }
      if (result && result.ok === false) { store = snapshot; return result; }
      if (result && result.__noSave) { delete result.__noSave; return result; } // idempotente sem mudanca: nao serializa/CAS o store inteiro
      const mergeExclusion = opts.marketTransaction ? marketMergeExclusion(result, opts.accountKey) : null;
      try { await saveStore({ mergeExclusion }); } catch (err) {
        if (err && err.code === 'STORE_CONFLICT') {
          if (lastPersistedText === snapshotText) store = snapshot; // fresca ilegivel: nao adota
          return { ok: false, conflict: true, status: 409, reason: 'Banco foi atualizado por outra instancia. Recarregando a versao salva.' };
        }
        const duringAwait = clone(store); store = snapshot; mergeProgressionIntoStore(duringAwait, mergeExclusion); saveSoon();
        return { ok: false, reason: 'Não consegui salvar no banco de contas. Tente de novo.', status: 503 };
      }
      return result;
    }, { priority: opts.priority });
  }

  async function readBackupCandidates({ allowRawFallback = false } = {}) {
    const candidates = [];
    for (let slot = 1; slot <= BACKUP_SLOTS; slot++) {
      let text = null;
      try {
        text = storageMode === 'external'
          ? await externalGet(backupKey(slot))
          : (fs.existsSync(localBackupFile(slot)) ? fs.readFileSync(localBackupFile(slot), 'utf8') : null);
        if (!text) continue;
        candidates.push({ slot, text: String(text), parsed: parseStoreText(String(text)) });
      } catch {
        // Backup antigo pode falhar no checksum/validacao depois de mudanca
        // de formato no mesmo dia (Marcelo, 2026-12-17: memorial vazio com
        // personagem no backup). Para LISTAR recuperavel no dashboard e
        // procurar snapshot de revive, o JSON cru ainda serve; para
        // restaurar o banco principal, nao: la o checksum continua exigido.
        if (!allowRawFallback || !text) continue;
        try {
          const raw = JSON.parse(String(text));
          if (!isObj(raw) || !isObj(raw.accounts)) continue;
          candidates.push({ slot, text: String(text), rawFallback: true,
            parsed: { kind: 'raw-fallback', raw,
              storeRevision: Number.isInteger(raw.storeRevision) ? raw.storeRevision : 0,
              lastBackupAt: Number.isFinite(raw.lastBackupAt) ? raw.lastBackupAt : 0, migrated: true } });
        } catch { /* nem JSON e: ignora este slot */ }
      }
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
  // revisao do perfil nem gerar conflito CAS). Guarda SO hash do token;
  // token cru so no aparelho da pessoa, senha nunca e guardada.
  //
  // Marcelo 2026-12-16 (urgente): sessao unica POR CONTA, independente de
  // aba, navegador, aparelho ou rede. Login/cadastro novo derruba apenas
  // sessao antiga da MESMA conta. Contas diferentes no mesmo IP/rede (dois
  // PCs na mesma casa, amigos juntos) jogam ao mesmo tempo, sem derrubar
  // ninguem. IP nao entra na sessao nem em conflito de sessao.
  const sessions = new Map(); // hash do token -> { accountKey, createdAt, expiresAt, lastSeenAt }
  const revokedSessions = new Map(); // hash -> { reason, reasonCode, message, at, expiresAt } (tombstone)
  const sessionsFile = dataFile + '.sessions.json';
  const externalSessionsKey = externalKeyName + ':sessions:v1';
  const tokenHash = token => crypto.createHash('sha256').update(String(token || '')).digest('hex');
  // IP canonico p/ rate limit: valida com net.isIP (999.x, lixo e texto
  // nao viram IP), IPv6 expandido/comprimido sempre na mesma forma e
  // IPv4-mapeado (::ffff:1.2.3.4) vira o IPv4. Sem isso o mesmo cliente
  // escapava do rate limit so mudando a grafia do endereco.
  const normalizeIp = value => {
    let ip = String(value || '').trim().toLowerCase();
    if (!ip || ip.length > 64 || /\s/.test(ip)) return '';
    if (ip.startsWith('[')) {
      const close = ip.indexOf(']');
      if (close < 0) return '';
      const rest = ip.slice(close + 1);
      if (rest && !/^:\d{1,5}$/.test(rest)) return '';
      ip = ip.slice(1, close);
    }
    ip = ip.split('%')[0]; // zone id (fe80::1%eth0) nao muda a rede
    const kind = net.isIP(ip);
    if (kind === 4) return ip.split('.').map(part => String(Number(part))).join('.');
    if (kind !== 6) return '';
    let tail = [];
    let body = ip;
    if (body.includes('.')) { // cauda IPv4 embutida: ::ffff:1.2.3.4
      const idx = body.lastIndexOf(':');
      const v4 = body.slice(idx + 1);
      if (net.isIP(v4) !== 4) return '';
      const parts = v4.split('.').map(Number);
      tail = [(parts[0] << 8) | parts[1], (parts[2] << 8) | parts[3]];
      body = body.slice(0, idx + 1) + '0:0';
    }
    const halves = body.split('::');
    if (halves.length > 2) return '';
    const parseGroups = text => text === '' ? [] : text.split(':').map(g => parseInt(g, 16));
    let groups;
    if (halves.length === 2) {
      const left = parseGroups(halves[0]), right = parseGroups(halves[1]);
      if (left.length + right.length > 8) return '';
      groups = [...left, ...Array(8 - left.length - right.length).fill(0), ...right];
    } else {
      groups = parseGroups(body);
      if (groups.length !== 8) return '';
    }
    if (tail.length) { groups[6] = tail[0]; groups[7] = tail[1]; }
    if (groups.some(g => !Number.isInteger(g) || g < 0 || g > 0xffff)) return '';
    // IPv4-mapeado e compativel antigo: mesmo cliente que o IPv4 puro.
    if (groups.slice(0, 5).every(g => g === 0) && (groups[5] === 0xffff || groups[5] === 0) && (groups[6] || groups[7]))
      return [groups[6] >> 8, groups[6] & 255, groups[7] >> 8, groups[7] & 255].join('.');
    let bestStart = -1, bestLen = 0, runStart = -1, runLen = 0;
    for (let i = 0; i <= 8; i++) {
      if (i < 8 && groups[i] === 0) { if (runStart < 0) { runStart = i; runLen = 1; } else runLen++; }
      else { if (runLen > bestLen) { bestStart = runStart; bestLen = runLen; } runStart = -1; runLen = 0; }
    }
    const hex = groups.map(g => g.toString(16));
    if (bestLen < 2) return hex.join(':');
    return hex.slice(0, bestStart).join(':') + '::' + hex.slice(bestStart + bestLen).join(':');
  };
  function clientIpFromRequest(req) {
    if (trustProxy) {
      // Render atras de Cloudflare: cf-connecting-ip e o cliente real que
      // a borda viu (true-client-ip tambem e sobrescrito pela borda).
      // X-Forwarded-For o cliente pode forjar no comeco da lista e a
      // cadeia termina no IP compartilhado do edge: no Render vale o
      // PENULTIMO endereco (o cliente que a borda acrescentou), nunca
      // o primeiro (forjavel) nem o ultimo (edge de todo mundo).
      // Fora do Render (proxy unico local/teste) vale o ultimo.
      const cfRaw = req?.headers?.['cf-connecting-ip'];
      const cf = normalizeIp(Array.isArray(cfRaw) ? cfRaw[0] : cfRaw);
      if (cf) return cf;
      const trueRaw = req?.headers?.['true-client-ip'];
      const trueClient = normalizeIp(Array.isArray(trueRaw) ? trueRaw[0] : trueRaw);
      if (trueClient) return trueClient;
      const parts = String(req?.headers?.['x-forwarded-for'] || '').split(',');
      const forwarded = renderEdge
        ? (parts.length >= 2 ? normalizeIp(parts[parts.length - 2]) : '')
        : normalizeIp(parts[parts.length - 1]);
      if (forwarded) return forwarded;
      // Atras de proxy sem header valido, o remoteAddress e o PROXY
      // (compartilhado por todo mundo), nao o cliente: vira 'unknown'
      // p/ rate limit nao agrupar todo mundo no mesmo balde.
      return 'unknown';
    }
    return normalizeIp(req?.socket?.remoteAddress) || 'unknown';
  }
  // Textos p/ jogador falam de conta, sem jargao. reasonCode e o codigo
  // estavel p/ o cliente; reason mantem o nome antigo. Motivos legados
  // same-ip/same-network (regra por rede desativada) viram session-ended:
  // token ja revogado nao mostra mais falso aviso de rede.
  const SESSION_REASONS = {
    'same-account': 'Você foi desconectado porque esta conta entrou em outro lugar. Só uma sessão pode ficar aberta por conta.',
    'session-expired': 'Sua sessão expirou. Entre de novo para continuar.',
    'session-ended': 'Sessão encerrada. Entre de novo para continuar.',
    'auth-required': 'Conta não autenticada no servidor. Entre de novo para continuar.',
  };
  const sessionReasonCode = reason => (reason === 'same-ip' || reason === 'same-network') ? 'session-ended'
    : SESSION_REASONS[reason] ? reason : 'same-account';
  const sessionReplacedMessage = reason => SESSION_REASONS[sessionReasonCode(reason)] || SESSION_REASONS['same-account'];
  const sessionNotice = reason => ({ reason, reasonCode: sessionReasonCode(reason), message: sessionReplacedMessage(reason) });
  let sessionsLoadError = null;
  let lastPersistedSessionsText = null; // base do CAS das sessoes
  let sessionsCasLegacy = false;
  const serializeSessions = () => JSON.stringify({ version: 2, sessions: Object.fromEntries(sessions), revoked: Object.fromEntries(revokedSessions) });
  const validSessionEntry = (hash, sess, now) => /^[0-9a-f]{64}$/.test(hash) && isObj(sess) && store.accounts[sess.accountKey] &&
    Number.isFinite(sess.createdAt) && Number.isFinite(sess.expiresAt) && sess.expiresAt > now &&
    sess.expiresAt - sess.createdAt <= 31 * 24 * 60 * 60 * 1000;
  // ipHash legado e descartado na carga/merge: sessao nao amarra em rede.
  const cleanSessionEntry = sess => ({ accountKey: sess.accountKey,
    createdAt: sess.createdAt, expiresAt: sess.expiresAt,
    lastSeenAt: Number.isFinite(sess.lastSeenAt) ? sess.lastSeenAt : sess.createdAt });
  const cleanRevokedEntry = (revoked, now) => {
    const reason = sessionReasonCode(revoked.reason);
    return { reason, reasonCode: sessionReasonCode(reason), message: sessionReplacedMessage(reason),
      at: Number.isFinite(revoked.at) ? revoked.at : now, expiresAt: revoked.expiresAt };
  };
  // Une duas copias das sessoes (conflito CAS entre instancias/deploy
  // sobreposto): tombstone de revogacao/logout vence sessao do mesmo
  // hash e sessao expirada nao ressuscita. Conflito de sessao NAO revoga
  // aqui: lastSeen gravado pode estar velho (quem esta jogando nao regrava
  // a cada segundo). Quem impoe sessao unica por conta e login novo e
  // entrada no jogo (join/pre-join), nao a reconciliacao no deploy.
  function mergeSessionsText(remoteText) {
    let raw;
    try { raw = JSON.parse(String(remoteText)); } catch { return false; }
    if (!isObj(raw) || !isObj(raw.sessions)) return false;
    const now = Date.now();
    const mergedRevoked = new Map(revokedSessions);
    if (isObj(raw.revoked)) for (const [hash, revoked] of Object.entries(raw.revoked)) {
      if (!/^[0-9a-f]{64}$/.test(hash) || !isObj(revoked) || !Number.isFinite(revoked.expiresAt) || revoked.expiresAt <= now) continue;
      const entry = cleanRevokedEntry(revoked, now);
      const prev = mergedRevoked.get(hash);
      if (!prev || entry.at >= (prev.at || 0)) mergedRevoked.set(hash, entry);
    }
    const candidates = new Map();
    const offer = (hash, sess) => {
      if (!validSessionEntry(hash, sess, now) || mergedRevoked.has(hash)) return;
      const entry = cleanSessionEntry(sess);
      const prev = candidates.get(hash);
      if (!prev || entry.lastSeenAt >= prev.lastSeenAt) candidates.set(hash, entry);
    };
    for (const [hash, sess] of Object.entries(raw.sessions)) offer(hash, sess);
    for (const [hash, sess] of sessions) offer(hash, sess);
    const ordered = [...candidates.entries()].sort((a, b) =>
      (b[1].lastSeenAt - a[1].lastSeenAt) || (b[1].createdAt - a[1].createdAt) || (a[0] < b[0] ? -1 : 1));
    const kept = new Map(); const keptAccounts = new Set();
    for (const [hash, sess] of ordered) {
      if (sess.accountKey && keptAccounts.has(sess.accountKey)) {
        if (!mergedRevoked.has(hash)) mergedRevoked.set(hash, { reason: 'session-ended',
          reasonCode: sessionReasonCode('session-ended'), message: sessionReplacedMessage('session-ended'),
          at: now, expiresAt: now + 30 * 24 * 60 * 60 * 1000 });
        continue;
      }
      if (kept.size >= 10000) {
        if (!mergedRevoked.has(hash)) mergedRevoked.set(hash, { reason: 'session-ended',
          reasonCode: sessionReasonCode('session-ended'), message: sessionReplacedMessage('session-ended'),
          at: now, expiresAt: now + 30 * 24 * 60 * 60 * 1000 });
        continue;
      }
      kept.set(hash, sess); if (sess.accountKey) keptAccounts.add(sess.accountKey);
    }
    while (mergedRevoked.size > 1000) mergedRevoked.delete(mergedRevoked.keys().next().value);
    const dropped = [...sessions.keys()].filter(hash => !kept.has(hash));
    sessions.clear(); for (const [hash, sess] of kept) sessions.set(hash, sess);
    revokedSessions.clear(); for (const [hash, revoked] of mergedRevoked) revokedSessions.set(hash, revoked);
    for (const hash of dropped) {
      const revoked = revokedSessions.get(hash);
      if (revoked) notifySessionRevoked(hash, revoked.reason);
    }
    return true;
  }
  // Persiste com CAS (hash no Redis, texto no arquivo local) e merge em
  // conflito, igual ao banco principal. Erro PROPAGA: quem chama decide
  // (login/logout viram 503; ativacao em segundo plano so registra).
  // Limite multi-instancia: CAS/merge protege o registro de sessoes,
  // mas clone WS aberto em OUTRA instancia so cai no proximo comando/
  // tick dela depois que ela gravar/ler sessoes; sem pub/sub nao ha
  // derrubada instantanea entre instancias. Producao = 1 instancia.
  async function persistSessionsOnce() {
    for (let attempt = 0; attempt < 3; attempt++) {
      const text = serializeSessions();
      if (storageMode === 'external') {
        let result;
        if (sessionsCasLegacy) {
          const script = [
            "local current = redis.call('GET', KEYS[1])",
            "if ARGV[1] == '' then if current then return {0, current} end",
            "elseif current ~= ARGV[1] then return {0, current or ''} end",
            "redis.call('SET', KEYS[1], ARGV[2])",
            "return {1, ''}",
          ].join('\n');
          result = await externalCommand(['EVAL', script, '1', externalSessionsKey, lastPersistedSessionsText || '', text], { timeoutMs: 1500, attempts: 1 });
        } else {
          const script = [
            "local current = redis.call('GET', KEYS[1])",
            "local curHash = current and redis.sha1hex(current) or ''",
            "if curHash ~= ARGV[1] then return {0, current or ''} end",
            "redis.call('SET', KEYS[1], ARGV[2])",
            "return {1, ''}",
          ].join('\n');
          try {
            result = await externalCommand(['EVAL', script, '1', externalSessionsKey,
              lastPersistedSessionsText ? crypto.createHash('sha1').update(lastPersistedSessionsText).digest('hex') : '', text], { timeoutMs: 1500, attempts: 1 });
          } catch (err) {
            if (err && (err.status || err.name === 'AbortError' || err.name === 'TimeoutError')) throw err;
            sessionsCasLegacy = true;
            console.error('Banco externo sem CAS por hash p/ sessoes; usando script legado:', err && err.message ? err.message : err);
            continue;
          }
        }
        if (Array.isArray(result) && Number(result[0]) === 1) { lastPersistedSessionsText = text; return; }
        const current = Array.isArray(result) && result[1] ? String(result[1]) : null;
        if (!current || !mergeSessionsText(current)) {
          const err = new Error('sessoes atualizadas por outra instancia');
          err.code = 'SESSIONS_CONFLICT';
          throw err;
        }
        lastPersistedSessionsText = current;
      } else {
        const current = fs.existsSync(sessionsFile) ? fs.readFileSync(sessionsFile, 'utf8') : null;
        if (current !== lastPersistedSessionsText) {
          if (current && mergeSessionsText(current)) { lastPersistedSessionsText = current; continue; }
          if (current) { const err = new Error('arquivo de sessoes ilegivel'); err.code = 'SESSIONS_CONFLICT'; throw err; }
        }
        writeLocalAtomic(sessionsFile, text);
        lastPersistedSessionsText = text;
        return;
      }
    }
    const err = new Error('conflito repetido ao salvar sessoes');
    err.code = 'SESSIONS_CONFLICT';
    throw err;
  }
  // Fila coalescida: quem pede enquanto uma gravacao esta na fila entra
  // nela (a serializacao acontece ao rodar e ja inclui a sessao nova);
  // quem pede durante a gravacao espera so a proxima. Antes cada clique
  // enfileirava um EVAL atras do anterior e um banco lento travava o
  // login de todo mundo em fila (Marcelo, 2026-12-17).
  let sessionsPersistRunning = false, sessionsPersistDirty = false;
  let sessionsPersistWaiters = [];
  function persistSessions() {
    return new Promise((resolve, reject) => {
      sessionsPersistWaiters.push({ resolve, reject });
      sessionsPersistDirty = true;
      pumpSessionsPersist();
    });
  }
  async function pumpSessionsPersist() {
    if (sessionsPersistRunning) return;
    sessionsPersistRunning = true;
    try {
      while (sessionsPersistDirty) {
        sessionsPersistDirty = false;
        const waiters = sessionsPersistWaiters; sessionsPersistWaiters = [];
        try { await persistSessionsOnce(); for (const w of waiters) w.resolve(); }
        catch (err) { for (const w of waiters) w.reject(err); }
      }
    } finally { sessionsPersistRunning = false; }
  }
  const persistSessionsQuiet = () => persistSessions().catch(err =>
    console.error('Falha ao salvar sessoes lembradas:', err && err.message ? err.message : err));
  // Teto p/ logout/troca/exclusao/reset: revogacao em memoria ja vale;
  // banco de sessoes lento nao segura a resposta. Erro rapido propaga
  // (logout responde 503 e restaura); timeout libera e a gravacao segue
  // em segundo plano com repeticao em caso de falha tardia.
  async function persistSessionsCapped(ms = authPersistTimeoutMs) {
    const persist = persistSessions();
    let settled = false;
    const tracked = persist.then(() => { settled = true; return true; }, err => {
      settled = true;
      const retryTimer = setTimeout(() => persistSessionsQuiet(), 2000);
      if (retryTimer.unref) retryTimer.unref();
      throw err;
    });
    if (!(ms > 0)) return tracked;
    const winner = await Promise.race([tracked.then(() => 'done', err => ({ err })),
      sleep(ms).then(() => 'timeout')]);
    if (winner === 'timeout') {
      console.error('Persistencia de sessao lenta; resposta liberada, gravacao segue em segundo plano.');
      tracked.catch(() => {}); // falha tardia ja agenda repeticao acima
      return false;
    }
    if (winner && winner.err) throw winner.err;
    return true;
  }
  // Clone substituido: flag gateia handle/tick/projetil/persist mesmo se
  // comando ja estava na fila; aviso sai e o socket e destruido logo
  // depois da escrita (nao fica meio-aberto recebendo comando).
  function supersedeClient(c, reason, { notify = true, remove = true, suppressLeft = false, persist = true } = {}) {
    if (!c || c.superseded) return false;
    const wasGhost = !!c.ghostUntil;
    if (c.player && !wasGhost && persist) persistLiveChar(c); // grava antes da flag
    c.superseded = true;
    c.supersededReason = sessionReasonCode(reason);
    try { clearPendingBasic(c); } catch { /* timers ja limpos */ }
    if (c.stateFlushTimer) { clearTimeout(c.stateFlushTimer); c.stateFlushTimer = null; }
    if (wasGhost) return true; // fantasma em combate continua vulneravel ate expirar; comandos/persist ja gateados
    const hadPlayer = !!c.player;
    if (c.duelId) { const duel = duels.get(c.duelId); if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'desconectou'); }
    leaveParty(c, false);
    bossState.domeEnteredAt.delete(c.accountKey);
    if (remove) clients.delete(c.id);
    if (notify) {
      const notice = sessionNotice(reason);
      const frame = encodeFrame(JSON.stringify({ type: 'sessionReplaced', ...notice }));
      let destroyed = false;
      const destroy = () => { if (!destroyed) { destroyed = true; try { c.socket.destroy(); } catch { /* ja fechado */ } } };
      try { c.socket.write(frame, destroy); } catch { destroy(); }
      const timer = setTimeout(destroy, 300);
      if (timer.unref) timer.unref();
    } else {
      try { c.socket.destroy(); } catch { /* ja fechado */ }
    }
    if (hadPlayer && !suppressLeft) broadcastMap(clientMapId(c), { type: 'playerLeft', id: c.id, reason: 'sessionReplaced', onlineCount: onlineCount() });
    return true;
  }
  function notifySessionRevoked(hash, reason, exceptClient = null) {
    for (const c of [...clients.values()]) {
      if (c === exceptClient || c.sessionHash !== hash) continue;
      supersedeClient(c, reason);
    }
  }
  function revokeSession(hash, reason, exceptClient = null, { notify = true } = {}) {
    if (!sessions.has(hash)) return false;
    sessions.delete(hash);
    revokedSessions.set(hash, { reason, reasonCode: sessionReasonCode(reason), message: sessionReplacedMessage(reason), at: Date.now(), expiresAt: Date.now() + 30 * 24 * 60 * 60 * 1000 });
    if (notify) notifySessionRevoked(hash, reason, exceptClient);
    return true;
  }
  // So a MESMA conta conflita. Conta diferente nunca cai por IP/rede.
  function revokeConflictingSessions({ accountKey, keepHash = null, exceptClient = null, notify = true }) {
    let changed = false;
    for (const [hash, sess] of [...sessions.entries()]) {
      if (hash === keepHash) continue;
      if (sess.accountKey === accountKey) changed = revokeSession(hash, 'same-account', exceptClient, { notify }) || changed;
    }
    return changed;
  }
  async function loadSessions() {
    // Falha de leitura/parse BLOQUEIA (503): comecar sem sessoes
    // ressuscitaria login revogado e furaria sessao unica por conta.
    const text = storageMode === 'external'
      ? await externalGet(externalSessionsKey)
      : (fs.existsSync(sessionsFile) ? fs.readFileSync(sessionsFile, 'utf8') : null);
    lastPersistedSessionsText = text === null || text === undefined ? null : String(text);
    if (!text) return;
    const raw = JSON.parse(String(text));
    if (!isObj(raw) || !isObj(raw.sessions)) throw new Error('registro de sessoes invalido');
    const now = Date.now();
    const valid = Object.entries(raw.sessions)
      .filter(([hash, sess]) => validSessionEntry(hash, sess, now))
      .sort((a, b) => (b[1].lastSeenAt || b[1].createdAt) - (a[1].lastSeenAt || a[1].createdAt));
    // Carregar (boot/deploy) nao revoga por conflito: sessao lembrada
    // antiga nao derruba quem vai reconectar. Sessao unica por conta e
    // imposta no login novo e na entrada no jogo, nao no boot.
    for (const [hash, sess] of valid) {
      if (sessions.size >= 10000) {
        revokedSessions.set(hash, { reason: 'session-ended', reasonCode: sessionReasonCode('session-ended'), message: sessionReplacedMessage('session-ended'), at: now, expiresAt: now + 30 * 24 * 60 * 60 * 1000 });
        continue;
      }
      sessions.set(hash, cleanSessionEntry(sess));
    }
    if (isObj(raw.revoked)) {
      for (const [hash, revoked] of Object.entries(raw.revoked)) {
        if (!/^[0-9a-f]{64}$/.test(hash) || !isObj(revoked) || !Number.isFinite(revoked.expiresAt) || revoked.expiresAt <= now || sessions.has(hash)) continue;
        revokedSessions.set(hash, cleanRevokedEntry(revoked, now));
        if (revokedSessions.size >= 1000) break;
      }
    }
  }

  // Force wipe completo e idempotente. Backup forcado do estado anterior
  // entra no slot rotativo no mesmo CAS que grava o store vazio (e um save
  // forcado antes garante texto principal mesmo se a carga veio de backup).
  // Apaga contas/personagens/itens/bau/anuncios/guildas/Glorys/pedidos/
  // retiradas/ledger/memorial/tombstones/drops/boss/mapa liberado/sessoes.
  // Codigo, assets e variaveis de configuracao nao sao tocados.
  async function performForceWipe(wipeId, { persist = persistStore } = {}) {
    if (!validWipeId(wipeId)) return { ok: false, status: 400, reason: 'Identificador de wipe invalido.' };
    if (store.world?.wipeId === wipeId)
      return { ok: true, existing: true, wipeId, savedAccounts: Object.keys(store.accounts).length };
    const before = {
      savedAccounts: Object.keys(store.accounts).length,
      guilds: Object.keys(store.guilds).length,
      marketListings: Object.keys(store.market.listings).length,
      memorial: store.memorial.length,
      sessions: sessions.size,
    };
    let lastErr = null;
    for (let attempt = 1; attempt <= 3; attempt++) {
      try {
        // Garante principal gravado; o save do vazio copia esse texto p/ backup.
        await persist({ forceBackup: true });
        if (store.world?.wipeId === wipeId)
          return { ok: true, existing: true, wipeId, savedAccounts: Object.keys(store.accounts).length, before };
        const fresh = emptyStore();
        fresh.world.wipeId = wipeId;
        ensureGlorysLedger(fresh);
        store = fresh;
        const result = await persist({ forceBackup: true });
        // Estado vivo tambem zera: ninguem continua jogando conta apagada.
        for (const client of [...clients.values()]) supersedeClient(client, 'session-ended', { notify: true });
        clients.clear(); parties.clear(); partyInvites.clear(); partyItemOffers.clear(); duels.clear(); duelInvites.clear();
        chatHistory.length = 0;
        onlinePeak.day = null; onlinePeak.count = 0; onlinePeak.at = null;
        bossState.domeEnteredAt.clear(); bossState.active = false;
        if (bossMonster) { bossMonster.deadUntil = 0; bossMonster.hp = bossMonster.maxHp; }
        for (const m of monsters.values()) { m.deadUntil = 0; m.pendingSpawn = null; m.hp = m.maxHp; }
        sessions.clear(); revokedSessions.clear(); adminSessions.clear();
        await persistSessions();
        console.log('Force wipe concluido (' + wipeId + '): contas zeradas, backup forcado gravado.');
        return { ok: true, existing: false, wipeId, before, savedAccounts: 0,
          guilds: 0, marketListings: 0, memorial: 0, sessions: 0,
          storeRevision: result.storeRevision, backupWritten: result.backupWritten, lastBackupAt };
      } catch (err) {
        lastErr = err;
        if (!err || err.code !== 'STORE_CONFLICT' || attempt === 3) throw err;
        // Outra instancia gravou no meio e a versao fresca foi adotada:
        // confere o marcador e tenta de novo sem ressuscitar conta apagada.
        if (store.world?.wipeId === wipeId)
          return { ok: true, existing: true, wipeId, savedAccounts: Object.keys(store.accounts).length, before };
      }
    }
    throw lastErr;
  }

  let readyState = false;
  const ready = (async () => {
    const ok = await storeReady;
    if (!ok) { readyState = true; return false; }
    try { await loadSessions(); }
    catch (err) {
      sessionsLoadError = err;
      console.error('Falha ao carregar sessoes; login bloqueado ate corrigir:', err && err.message ? err.message : err);
    }
    if (!sessionsLoadError && forceWipeId) {
      try { await performForceWipe(forceWipeId); }
      catch (err) {
        storageError = err;
        console.error('Force wipe falhou; servidor bloqueado sem apagar pela metade:', err && err.message ? err.message : err);
      }
    }
    readyState = true;
    await claimInstanceEpoch();
    // Publicacao desta regra: sem horario gravado, o primeiro bonus
    // comeca nesta subida e fica persistido por 1 hora.
    if (!storageError) ensureDailyXpBonus(Date.now());
    return !sessionsLoadError;
  })();
  function pruneSessions(now = Date.now()) {
    let changed = 0;
    for (const [hash, sess] of [...sessions]) {
      if (!store.accounts[sess.accountKey] || !Number.isFinite(sess.expiresAt) || sess.expiresAt <= now) {
        sessions.delete(hash);
        if (Number.isFinite(sess.expiresAt) && sess.expiresAt <= now && store.accounts[sess.accountKey])
          revokedSessions.set(hash, { reason: 'session-expired', reasonCode: 'session-expired', message: sessionReplacedMessage('session-expired'), at: now, expiresAt: now + 30 * 24 * 60 * 60 * 1000 });
        notifySessionRevoked(hash, 'session-expired');
        changed++;
      }
    }
    for (const [hash, revoked] of revokedSessions) if (!Number.isFinite(revoked.expiresAt) || revoked.expiresAt <= now) revokedSessions.delete(hash);
    while (revokedSessions.size > 1000) revokedSessions.delete(revokedSessions.keys().next().value);
    return changed;
  }
  const snapshotSessions = () => ({ sessions: new Map([...sessions].map(([h, s]) => [h, { ...s }])),
    revoked: new Map([...revokedSessions].map(([h, r]) => [h, { ...r }])) });
  const restoreSessions = snap => {
    sessions.clear(); for (const [h, s] of snap.sessions) sessions.set(h, s);
    revokedSessions.clear(); for (const [h, r] of snap.revoked) revokedSessions.set(h, r);
  };
  async function createSession(accountKey, remember = true) {
    if (sessionsLoadError) { const err = new Error('sessoes indisponiveis'); err.code = 'SESSIONS_UNAVAILABLE'; throw err; }
    const before = snapshotSessions();
    const now = Date.now();
    pruneSessions(now);
    // Revoga sem avisar ainda: se gravar falhar, ninguem foi derrubado
    // por um login que nao vingou (503) e o estado volta ao anterior.
    const revokedHashes = [];
    for (const [hash, sess] of [...sessions]) {
      if (sess.accountKey === accountKey) revokedHashes.push([hash, 'same-account']);
    }
    for (const [hash, reason] of revokedHashes) revokeSession(hash, reason, null, { notify: false });
    const token = crypto.randomBytes(32).toString('hex');
    const hash = tokenHash(token);
    sessions.set(hash, { accountKey, createdAt: now, expiresAt: now + (remember === false ? 12 * 60 * 60 * 1000 : sessionTtlMs), lastSeenAt: now }); // sem lembrar: token vale 12h, nao 30 dias
    const persist = persistSessions();
    // Sessao em memoria manda no login (producao = 1 instancia). Banco
    // externo lento/falhando nao segura nem derruba quem ja provou a
    // senha: espera no maximo sessionPersistTimeoutMs (500ms) e a
    // gravacao segue/repete em segundo plano ate entrar.
    let persistSettled = false;
    const persistTracked = persist.then(() => { persistSettled = true; }, err => {
      persistSettled = true;
      console.error('Persistencia de sessao falhou; repetindo em segundo plano:',
        err && err.message ? err.message : err);
      const retryTimer = setTimeout(() => persistSessionsQuiet(), 2000);
      if (retryTimer.unref) retryTimer.unref();
    });
    if (sessionPersistTimeoutMs > 0)
      await Promise.race([persistTracked, sleep(sessionPersistTimeoutMs)]);
    if (!persistSettled)
      console.error('Persistencia de sessao lenta; login liberado com sessao em memoria.');
    if (!sessions.has(hash)) { // merge de outra instancia manteve outra sessao
      const err = new Error('sessao substituida');
      err.code = 'SESSION_REPLACED';
      err.revoked = revokedSessions.get(hash) || null;
      throw err;
    }
    for (const [oldHash, reason] of revokedHashes) notifySessionRevoked(oldHash, reason);
    return token;
  }
  function sessionFromToken(token, { notifyExpired = true } = {}) {
    if (!token || sessionsLoadError) return null;
    const hash = tokenHash(token);
    const sess = sessions.get(hash);
    if (!sess) return null;
    if (!Number.isFinite(sess.expiresAt) || sess.expiresAt <= Date.now() || !store.accounts[sess.accountKey]) {
      const expired = Number.isFinite(sess.expiresAt) && sess.expiresAt <= Date.now() && !!store.accounts[sess.accountKey];
      sessions.delete(hash);
      if (expired) revokedSessions.set(hash, { reason: 'session-expired', reasonCode: 'session-expired', message: sessionReplacedMessage('session-expired'), at: Date.now(), expiresAt: Date.now() + 30 * 24 * 60 * 60 * 1000 });
      persistSessionsQuiet();
      if (notifyExpired) notifySessionRevoked(hash, expired ? 'session-expired' : 'session-ended');
      return null;
    }
    return sess;
  }
  function revokedSessionForToken(token) {
    if (!token) return null;
    const revoked = revokedSessions.get(tokenHash(token));
    return revoked && revoked.expiresAt > Date.now() ? revoked : null;
  }
  // Sessao continua valida p/ este cliente/conta? (revalidacao apos
  // readBody/commit e gate de comando WS). Nao ativa sessao nova.
  function sessionStillValid(hash, accountKey = null) {
    if (!hash || sessionsLoadError) return false;
    const sess = sessions.get(hash);
    if (!sess || !Number.isFinite(sess.expiresAt) || sess.expiresAt <= Date.now() || !store.accounts[sess.accountKey]) return false;
    return !accountKey || sess.accountKey === accountKey;
  }
  function activateSession(token, exceptClient = null, { supersedeSameTokenClients = false, enforceConflicts = true } = {}) {
    const sess = sessionFromToken(token);
    if (!sess) return null;
    const hash = tokenHash(token);
    const now = Date.now();
    let changed = false;
    // Uso passivo do token (HTTP /me, perfil) so valida. Entrada de
    // verdade (join/pre-join WS) derruba clone antigo do MESMO token e
    // sessao antiga da MESMA conta. Conta diferente nunca cai, esteja
    // no mesmo IP/rede ou nao: dois PCs na mesma casa jogam juntos.
    if (enforceConflicts && supersedeSameTokenClients) {
      notifySessionRevoked(hash, 'same-account', exceptClient);
    }
    if (!Number.isFinite(sess.lastSeenAt) || now - sess.lastSeenAt > 60 * 1000) changed = true; // lastSeen gravado nao fica velho
    sess.lastSeenAt = now;
    if (enforceConflicts)
      changed = revokeConflictingSessions({ accountKey: sess.accountKey, keepHash: hash, exceptClient }) || changed;
    if (changed) persistSessionsQuiet();
    return { accountKey: sess.accountKey, session: sess, hash };
  }
  function accountKeyFromToken(token, exceptClient = null) {
    // HTTP autenticado e passivo: valida sem derrubar quem esta jogando.
    return activateSession(token, exceptClient, { enforceConflicts: false })?.accountKey || null;
  }
  function accountKeyFromTokenForWs(token, exceptClient = null, opts = {}) {
    // WS ativa a sessao da conta e derruba clone antigo do mesmo token,
    // sem derrubar a reconexao legitima que esta entrando agora e sem
    // tocar em conta diferente na mesma rede.
    return activateSession(token, exceptClient, opts)?.accountKey || null;
  }
  const sha256buf = v => crypto.createHash('sha256').update(String(v)).digest();
  function adminCookieSession(req) {
    const cookie = String(req.headers.cookie || '');
    const match = cookie.match(/(?:^|;\s*)wohg_admin_session=([A-Za-z0-9_-]{32,128})/);
    if (!match) return null;
    const hash = sha256buf(match[1]).toString('hex');
    const expiresAt = adminSessions.get(hash);
    if (!expiresAt || expiresAt <= Date.now()) { adminSessions.delete(hash); return null; }
    return { hash, expiresAt };
  }
  function isAdmin(req) {
    if (adminCookieSession(req)) return true;
    if (adminToken.length < 32) return false; // sem token forte no host, token nao existe
    const given = String(req.headers['x-admin-token'] || req.headers.authorization || '').replace(/^Bearer\s+/i, '');
    return crypto.timingSafeEqual(sha256buf(given), sha256buf(adminToken));
  }
  async function verifyAdminPassword(password) {
    if (!adminLoginConfigured || typeof password !== 'string' || !password || password.length > 256) return false;
    if (/^scrypt:[0-9a-f]+:[0-9a-f]+$/i.test(adminPasswordHash)) {
      const [, saltHex, hashHex] = adminPasswordHash.split(':');
      try {
        const expected = Buffer.from(hashHex, 'hex');
        const derived = await runScrypt(() => new Promise((resolve, reject) =>
          crypto.scrypt(password, Buffer.from(saltHex, 'hex'), expected.length,
            (err, key) => err ? reject(err) : resolve(key))));
        return derived.length === expected.length && crypto.timingSafeEqual(derived, expected);
      } catch { return false; }
    }
    return crypto.timingSafeEqual(sha256buf(password), sha256buf(adminPassword));
  }
  // Sessao restrita: conta incompleta (sem CPF e/ou sem confirmacao de
  // maioridade) loga normal, mas nao entra no mundo nem atua em
  // guild/mercado/sync/slot ate completar. A recusa no WS acontece ANTES
  // de ativar a sessao: nao derruba clone, nao revoga token e nao limpa
  // login lembrado. Completar libera a mesma sessao na hora.
  function completionGateForToken(token) {
    if (!token || sessionsLoadError) return null;
    const sess = sessions.get(tokenHash(token));
    if (!sess || !Number.isFinite(sess.expiresAt) || sess.expiresAt <= Date.now()) return null;
    const account = store.accounts[sess.accountKey];
    if (!account) return null;
    const missingFields = accountMissingFields(account);
    return missingFields.length ? { accountKey: sess.accountKey, missingFields } : null;
  }
  const completionRequiredMsg = (missingFields, requestId = null) => ({
    type: 'accountCompletionRequired', code: 'account_completion_required', missingFields,
    ...(requestId ? { requestId } : {}),
    message: 'Complete seu cadastro para jogar.',
  });
  function authPayload(accountKey, token) {
    const account = store.accounts[accountKey];
    const priv = accountPrivatePublic(account);
    return { ok: true, buildId: BUILD_ID, token, sessionExpiresAt: sessionFromToken(token)?.expiresAt || null, rememberDays: Math.round(sessionTtlMs / 86400000), user: { id: account.id, login: account.login, ...priv }, profileComplete: priv.profileComplete, missingFields: priv.missingFields, profile: publicProfile(accountKey), revision: account.revision || 0, protocol: 2, capabilities: CAPABILITIES };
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
    for (const c of clients.values()) if (c.id !== exceptId && c.player && !c.ghostUntil && !c.superseded) sendFrame(c, frame);
  }
  // Canal unico: a instancia mais nova grava epoch no Redis; a antiga
  // ve em ate 3s, avisa, fecha os WS (cliente reconecta na nova) e sai
  // do balanceador (health 503). Sem isso deploy = 2 mundos por 60s.
  const instanceEpochKey = externalKeyName + ':instance-epoch';
  async function claimInstanceEpoch() {
    if (storageMode !== 'external' || options.instanceEpochEnabled === false) return;
    try { await externalCommand(['SET', instanceEpochKey, JSON.stringify({ instanceId: INSTANCE_ID, bootAt: BOOT_AT, buildId: BUILD_ID })]); } catch {}
  }
  async function checkInstanceEpoch() {
    if (storageMode !== 'external' || options.instanceEpochEnabled === false || instanceSuperseded) return;
    try {
      const raw = await externalGet(instanceEpochKey);
      const epoch = raw ? JSON.parse(raw) : null;
      if (epoch && epoch.instanceId !== INSTANCE_ID && Number(epoch.bootAt) > BOOT_AT) {
        instanceSuperseded = true;
        console.log('Instancia substituida por ' + epoch.instanceId + '; fechando canal antigo.');
        broadcast({ type: 'serverRestart', reason: 'canal-unico', instanceId: epoch.instanceId });
        for (const c of [...clients.values()]) { try { c.socket.destroy(); } catch {} }
        clients.clear();
      }
    } catch {}
  }
  const instanceEpochTimer = setInterval(checkInstanceEpoch, 3000);
  if (instanceEpochTimer.unref) instanceEpochTimer.unref();
  // Marcelo 16:46: mapas separados carregaveis. Cidade sozinha, cada
  // bioma sozinho, ponte so quem esta nela. Entidade/trafego de outro
  // mapa nao vai para o cliente (chat/mercado/guild seguem globais).
  const clientMapId = c => c?.player ? mapIdAt(c.player.x, c.player.y) : null;
  const monsterMapId = m => m?.biome || mapIdAt(m.x, m.y);
  function broadcastMap(mapId, msg, exceptId = null) {
    if (!mapId) return;
    const frame = encodeFrame(JSON.stringify(msg));
    for (const c of clients.values()) if (c.id !== exceptId && c.player && !c.ghostUntil && !c.superseded && clientMapId(c) === mapId) sendFrame(c, frame);
  }
  const onlineCount = () => {
    let n = 0; for (const c of clients.values()) if (c.player && !c.ghostUntil && !c.superseded) n++;
    const day = new Date().toLocaleDateString('en-CA', { timeZone: 'America/Sao_Paulo' });
    if (onlinePeak.day !== day) onlinePeak = { day, count: n, at: n > 0 ? Date.now() : null };
    else if (n > onlinePeak.count) onlinePeak = { day, count: n, at: Date.now() };
    return n;
  };
  function pushChat(msg) {
    chatHistory.push(msg);
    if (chatHistory.length > CHAT_HISTORY_LIMIT) chatHistory.splice(0, chatHistory.length - CHAT_HISTORY_LIMIT);
    broadcast(msg);
  }
  // Bonus diario autoritativo: horario gravado em store.world. Sem
  // registro (publicacao desta regra) comeca agora por 1 hora. Nos dias
  // seguintes o tick da meia-noite sorteia um horario dentro do dia.
  // Restart/deploy le o mesmo horario e nao reinicia nem duplica.
  let lastDailyXpBonusBroadcastSignature = null;
  function ensureDailyXpBonus(now = Date.now(), { announce = false } = {}) {
    if (!dailyXpBonusEnabled) return dailyXpBonusPublicState(null, now);
    if (!readyState || storageError) return dailyXpBonusPublicState(store.world?.dailyXpBonus, now);
    if (!isObj(store.world)) store.world = { unlockedMap: 1 };
    let schedule = normalizeDailyXpBonus(store.world.dailyXpBonus);
    let changed = false;
    const today = dailyXpBonusDayKey(now);
    if (!schedule) {
      schedule = { day: today, startsAt: now, endsAt: now + DAILY_XP_BONUS_DURATION_MS,
        source: 'first', createdAt: now, observedActiveAt: now, completedAt: null };
      changed = true;
    } else if (schedule.day < today && now >= schedule.endsAt) {
      schedule = rollDailyXpBonus(today, rng, now);
      changed = true;
    } else if (schedule.day === today && now >= schedule.endsAt && !schedule.observedActiveAt && !schedule.completedAt) {
      // Servidor fora durante a janela inteira: remarca no resto do dia
      // para o bonus daquele dia nao sumir.
      schedule = rollDailyXpBonus(today, rng, now);
      changed = true;
    } else if (schedule.day > dailyXpBonusAddDays(today, 1)) {
      schedule = rollDailyXpBonus(today, rng, now);
      changed = true;
    }
    if (schedule && now >= schedule.startsAt && now < schedule.endsAt && !schedule.observedActiveAt) {
      schedule.observedActiveAt = now; changed = true;
    }
    if (schedule && now >= schedule.endsAt && schedule.observedActiveAt && !schedule.completedAt) {
      schedule.completedAt = now; changed = true;
    }
    if (changed) { store.world.dailyXpBonus = schedule; saveSoon(true); }
    const state = dailyXpBonusPublicState(schedule, now);
    const signature = [state.day, state.startsAt, state.phase].join('|');
    if (announce && signature !== lastDailyXpBonusBroadcastSignature) {
      lastDailyXpBonusBroadcastSignature = signature;
      broadcast({ type: 'dailyXpBonus', dailyXpBonus: state, serverTime: now, announce: true });
    }
    return state;
  }
  function sendNearby(x, y, msg, radius = 2600) {
    const frame = encodeFrame(JSON.stringify(msg)), r2 = radius * radius;
    const droppable = msg.type === 'monsterSync';
    for (const c of clients.values()) {
      if (!c.player || c.ghostUntil || c.superseded) continue;
      if (clientMapId(c) !== mapIdAt(x, y)) continue; // mapa separado: nada de outro mapa
      const dx = c.player.x - x, dy = c.player.y - y;
      if (dx * dx + dy * dy <= r2) sendFrame(c, frame, droppable);
    }
  }
  function notifyProfile(accountKey, reason, exceptClient = null) {
    const account = store.accounts[accountKey]; if (!account) return;
    const msg = { type: 'profileSaved', buildId: BUILD_ID, revision: account.revision || 0, reason, profile: publicProfile(accountKey) };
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
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
    if (!Array.isArray(account.server.lootGuards)) account.server.lootGuards = [];
    for (const g of account.server.lootGuards) {
      if (!g) continue;
      if (g.item) delete g.item.ptDrop;
      if (g.stackKey && g.stackKey.includes('@pt:') && !g.ptCanon) {
        // Guarda antiga media so a particao marcada; sem selo a chave e
        // comum, entao stackQty vira o total atual da chave (perfil +
        // escrow) uma unica vez, senao snapshot velho apagava o pickup.
        g.stackKey = canonicalStackKey(g.stackKey);
        const inProfile = account.profile ? collectItems(account.profile)
          .filter(({ item }) => item.stackable && stackKeyOf(item) === g.stackKey)
          .reduce((n, { item }) => n + (item.count || 1), 0) : 0;
        let inEscrow = 0;
        try {
          const myKey = Object.keys(store.accounts).find(k => store.accounts[k] === account);
          for (const { item, owner } of escrowItems()) if (owner === myKey && item.stackable && stackKeyOf(item) === g.stackKey) inEscrow += item.count || 1;
        } catch {}
        g.stackQty = Math.max(g.stackQty || 0, inProfile + inEscrow);
        g.ptCanon = true;
      } else if (g.stackKey) g.stackKey = canonicalStackKey(g.stackKey);
    }
    return account.server.lootGuards;
  }
  function recordLootGuard(accountKey, slotIndex, drop, char) {
    const account = store.accounts[accountKey]; if (!account || !char) return null;
    const guard = { id: 'loot:' + drop.id, revision: account.revision || 0, slotIndex, createdAt: Date.now(), charCreatedAt: char.createdAt || null };
    if (drop.type === 'potHp' || drop.type === 'potMp') guard[drop.type] = char[drop.type] || 0;
    else if (drop.item?.stackable) {
      guard.stackKey = stackKeyOf(drop.item);
      guard.stackQty = collectItems(account.profile).filter(({ item }) => item.stackable && stackKeyOf(item) === guard.stackKey)
        .reduce((n, { item }) => n + (item.count || 1), 0);
      guard.item = clone(drop.item);
    } else if (drop.item) guard.itemId = drop.item.id;
    const guards = lootGuards(account).filter(g => g.id !== guard.id);
    guards.push(guard);
    // Guarda nunca evicta por volume: evictar guarda antiga sem ack
    // reabria o furo do snapshot velho apagando loot de horas, chave
    // incluida. Guarda sai por ack, snapshot bom ou uso autoritativo.
    account.server.lootGuards = guards;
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
      byKind[item.kind] = (byKind[item.kind] || 0) + (item.stackable || item.kind === 'potion_hp' || item.kind === 'potion_mp' ? item.count || 1 : 1);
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
      return 'counter';
    }
    const copy = clone(item); copy.count = quantity;
    // Viabilidade ANTES de mutar: rollback trocando account.profile por um
    // clone desanexava o personagem vivo (stats do pickup no bau sumiam).
    const roomOf = (list, cap) => {
      // Capacidade conta linhas reais: fantasma unico duplicado e
      // stacks fundidos nao inventam espaco ocupado.
      if (isVisualItem(copy)) return 1; // cosmetico nao ocupa capacidade fisica
      const rows = normalizeStackList((list || []).map(normalizeItem).filter(Boolean));
      const physical = physicalCount(rows);
      if (!copy.stackable) return physical < cap ? 1 : 0;
      let room = Math.max(0, cap - physical) * stackCapOf(copy);
      for (const ex of rows) if (ex.stackable && stackKeyOf(ex) === stackKeyOf(copy)) room += Math.max(0, stackCapOf(copy) - (ex.count || 1));
      return room;
    };
    const applyAmount = (list, amount, keepId) => {
      // Chamador ja provou que cabe (roomOf); aqui so muta.
      if (!copy.stackable) { list.push(copy); return; }
      let remaining = amount, firstChunk = keepId;
      for (const ex of list) if (ex.stackable && stackKeyOf(ex) === stackKeyOf(copy) && (ex.count || 1) < stackCapOf(copy)) {
        const add = Math.min(stackCapOf(copy) - (ex.count || 1), remaining);
        if (isMaterialKind(copy)) ex.locked = !!ex.locked || !!copy.locked; // mesma assinatura: marca intacta
        ex.count = (ex.count || 1) + add; remaining -= add; if (!remaining) break;
      }
      while (remaining > 0) { const chunk = Math.min(stackCapOf(copy), remaining); list.push({ ...clone(copy), id: firstChunk ? copy.id : newId('item'), count: chunk }); firstChunk = false; remaining -= chunk; }
      const normalized = normalizeStackList(list.map(normalizeItem).filter(Boolean));
      list.splice(0, list.length, ...normalized);
    };
    const char = (preferredSlot !== null && profile.characters[preferredSlot]) || null;
    const invRoom = char ? roomOf(char.inventory, INVENTORY_CAP) : 0;
    const chestRoom = roomOf(profile.chest.items, profile.chest.capacity);
    if (char && invRoom >= quantity) { applyAmount(char.inventory, quantity, true); registerItem(accountKey, copy, 'deliver', { transfer: true }); return 'inventory'; }
    if (chestRoom >= quantity) { applyAmount(profile.chest.items, quantity, true); registerItem(accountKey, copy, 'deliver', { transfer: true }); return 'chest'; }
    // Stack que nao cabe inteiro em nenhum dos dois mas cabe somando os dois
    // (ex.: mochila stack 98 + bau stack 98, entrega 3): divide em vez de
    // recusar e deixar o item expirar no chao / travar a troca.
    if (copy.stackable && char && invRoom > 0 && chestRoom > 0 && invRoom + chestRoom >= quantity) {
      applyAmount(char.inventory, invRoom, true);
      applyAmount(profile.chest.items, quantity - invRoom, false);
      registerItem(accountKey, copy, 'deliver', { transfer: true });
      return 'inventory+chest';
    }
    return false;
  }
  function reconcileProfile(accountKey, incomingRaw) {
    const account = store.accounts[accountKey];
    const stored = clone(account.profile);
    const corrections = [];
    const corr = msg => corrections.push(msg);
    const incoming = {
      characters: Array.from({ length: MAX_CHARACTER_SLOTS }, (_, i) => normalizeCharacter(Array.isArray(incomingRaw.characters) ? incomingRaw.characters[i] : null, i)),
      chest: normalizeChest(incomingRaw.chest),
      // Inventario seguro do pet e autoritativo: snapshot nao move, cria
      // nem apaga item dele. Entra no agregado igual ao guardado para nao
      // financiar transformacao nem parecer consumo.
      account: { pets: { inventory: clone(normalizePets(account.server.pets).inventory) } },
    };
    // Revive forjado sai antes de qualquer agregado de itens: personagem
    // com reviveExtra so e legitimo se ja estava salvo com a mesma
    // identidade. Cliente que perde a marca do extra legitimo nao o apaga.
    for (let slot = 0; slot < MAX_CHARACTER_SLOTS; slot++) {
      const storedChar = stored.characters[slot], incChar = incoming.characters[slot];
      if (!incChar) continue;
      if (storedChar?.reviveExtra) {
        if (incChar.name !== storedChar.name || incChar.classId !== storedChar.classId || incChar.createdAt !== storedChar.createdAt) {
          incoming.characters[slot] = clone(storedChar);
          corr(`identidade do slot extra de revive ${slot} restaurada (${storedChar.name}/${storedChar.classId})`);
        } else incChar.reviveExtra = true;
      } else if (incChar.reviveExtra) {
        incoming.characters[slot] = null;
        corr('slot extra de revive nao aceita criacao normal de personagem');
      }
    }
    // Bau e NPC da cidade: com personagem online fora da cidade, snapshot
    // nao move item entre bau e mochila/alt (troca de set no meio do boss
    // pelo navegador). Item volta para o lugar que o servidor guardou.
    const onlineClients = [...clients.values()].filter(c => c.accountKey === accountKey && c.player && !c.superseded);
    const remoteChest = onlineClients.length > 0 && !onlineClients.some(c => inCity(c.player));
    if (remoteChest) {
      const storedLoc = new Map();
      for (const { item, where, slot } of collectItems(stored)) if (!item.stackable) storedLoc.set(item.id, { where, slot });
      const chestIds = new Set(incoming.chest.items.map(i => i.id));
      for (const char of incoming.characters) {
        if (!char) continue;
        char.inventory = char.inventory.filter(item => {
          const loc = storedLoc.get(item.id);
          if (!item.stackable && (loc?.where === 'chest' || loc?.where === 'petInventory')) { if (!chestIds.has(item.id)) { incoming.chest.items.push(clone(collectItems(stored).find(e => e.item.id === item.id).item)); chestIds.add(item.id); } return false; }
          return true;
        });
        for (const slot of Object.keys(char.equipment)) {
          const item = char.equipment[slot], loc = storedLoc.get(item.id);
          if (loc?.where === 'chest' || loc?.where === 'petInventory') { delete char.equipment[slot]; if (!chestIds.has(item.id)) { incoming.chest.items.push(clone(collectItems(stored).find(e => e.item.id === item.id).item)); chestIds.add(item.id); } }
        }
      }
      incoming.chest.items = incoming.chest.items.filter(item => {
        const loc = storedLoc.get(item.id);
        if (!item.stackable && loc && loc.where !== 'chest') {
          const back = incoming.characters[loc.slot];
          if (back && !back.inventory.some(i => i.id === item.id)) back.inventory.push(clone(collectItems(stored).find(e => e.item.id === item.id).item));
          return false;
        }
        return true;
      });
      // Stack: quantidade por lugar nao sobe acima do guardado fora da cidade
      const storedCharStack = {}, storedChestStack = {};
      for (const { item, where } of collectItems(stored)) if (item.stackable && where !== 'petInventory') { const t = where === 'chest' ? storedChestStack : storedCharStack; const k = stackKeyOf(item); t[k] = (t[k] || 0) + (item.count || 1); }
      const capStacks = (list, caps) => { const used = {}; return list.filter(item => { if (!item.stackable) return true; const k = stackKeyOf(item); const left = Math.max(0, (caps[k] || 0) - (used[k] || 0)); if (left <= 0) return false; if ((item.count || 1) > left) item.count = left; used[k] = (used[k] || 0) + (item.count || 1); return true; }); };
      for (const char of incoming.characters) if (char) char.inventory = capStacks(char.inventory, storedCharStack);
      incoming.chest.items = capStacks(incoming.chest.items, storedChestStack);
      corr('bau congelado fora da cidade: item nao move entre bau e mochila pelo snapshot');
    }
    const lootAcks = new Set(Array.isArray(incomingRaw.__lootAcks) ? incomingRaw.__lootAcks.map(v => clean(v, 100)) : []);
    const guards = lootGuards(account);
    // Marcelo 2026-12-16: snapshot do navegador nao manda em nada.
    // Anuncio de mercado e guild so pelos comandos autoritativos
    // (marketCreate/guildCreate/...); PUT nao importa anuncio nem
    // cria/sai de guild, de qualquer lugar do mapa.
    const importedEscrowByKind = {}, importedEscrowByStack = {}, importedByItemId = {};
    // --- diferencas de consumo (explicam transformacoes legitimas) ---
    const beforeAgg = aggregateItems(stored), afterAgg = aggregateItems(incoming);
    const explicitDeletedEarly = slot => {
      const old = stored.characters[slot]; if (!old) return false;
      const explicitList = Array.isArray(incomingRaw.__deletedCharacters) ? incomingRaw.__deletedCharacters : null;
      return explicitList ? explicitList.some(d => explicitDeletionMatches(d, old, slot))
        : (Array.isArray(incomingRaw.__deletedSlots) && incomingRaw.__deletedSlots.includes(slot));
    };
    // Consumo fantasma nao financia transformacao: stack de personagem
    // omitido/identidade trocada (restaurado intacto), de personagem
    // excluido (itens destruidos) e faltante de loot guard sem ack
    // (restaurado depois) nao foi consumido de verdade.
    const phantomKind = {}, phantomStack = {};
    const addPhantom = item => {
      const qty = item.stackable || item.kind === 'potion_hp' || item.kind === 'potion_mp' ? item.count || 1 : 1;
      phantomKind[item.kind] = (phantomKind[item.kind] || 0) + qty;
      if (item.stackable) { const k = stackKeyOf(item); phantomStack[k] = (phantomStack[k] || 0) + qty; }
    };
    stored.characters.forEach((old, slot) => {
      if (!old) return;
      const inc = incoming.characters[slot];
      const restored = !explicitDeletedEarly(slot) && (!inc || inc.name !== old.name || inc.classId !== old.classId || inc.createdAt !== old.createdAt);
      if (!restored && !explicitDeletedEarly(slot)) return;
      for (const item of old.inventory || []) addPhantom(item);
      for (const item of Object.values(old.equipment || {})) if (item) addPhantom(item);
    });
    for (const guard of guards) {
      if (lootAcks.has(guard.id) || !guard.stackKey || !Number.isFinite(guard.stackQty)) continue;
      const presentQty = collectItems(incoming).filter(({ item }) => item.stackable && stackKeyOf(item) === guard.stackKey)
        .reduce((n, { item }) => n + (item.count || 1), 0)
        + escrowItems().filter(({ item, owner }) => owner === accountKey && item.stackable && stackKeyOf(item) === guard.stackKey)
          .reduce((n, { item }) => n + (item.count || 1), 0);
      const missingRaw = Math.max(0, guard.stackQty - presentQty);
      // Faltante com efeito explicado no snapshot e consumo legitimo
      // (expansao virou capacidade etc.), nao fantasma.
      // So guarda de entrega (mercado) aceita efeito explicado sem ack:
      // pickup tem ack do cliente no PUT; sem ack, omitir+efeito e forja.
      let explainedGuard = 0;
      const deliveryGuard = typeof guard.id === 'string' && guard.id.startsWith('loot:delivery');
      if (!deliveryGuard) explainedGuard = 0;
      else if (guard.stackKey === 'chest_expansion') explainedGuard = Math.max(0, incoming.chest.capacity - stored.chest.capacity);
      else if (guard.stackKey === 'pet_inventory_expansion') explainedGuard = Math.max(0, normalizePets(account.server.pets).inventory.capacity - normalizePets(stored.account?.pets).inventory.capacity);
      else if (guard.stackKey === 'reset') explainedGuard = stored.characters.filter((old, slot) => {
        const inc = incoming.characters[slot];
        return old && inc && inc.createdAt === old.createdAt && ATTRS.some(k => inc.attrs[k] < old.attrs[k]);
      }).length;
      else if (guard.stackKey.startsWith('gem:')) {
        const [, gem, lv] = guard.stackKey.split(':');
        const gainNext = Math.max(0, (afterAgg.byStack[`gem:${gem}:${Number(lv) + 1}`] || 0) - (beforeAgg.byStack[`gem:${gem}:${Number(lv) + 1}`] || 0));
        let newSockets = 0;
        for (const { item } of collectItems(incoming)) if (item.kind === 'equipment') {
          const oldItem = beforeAgg.ids.get(item.id);
          (item.sockets || []).forEach((g, i) => { const og = oldItem?.sockets?.[i];
            if (g && g.gem === gem && g.gemLevel === Number(lv) && (!og || og.gem !== g.gem || og.gemLevel !== g.gemLevel)) newSockets++; });
        }
        explainedGuard = gainNext * 3 + newSockets;
      } else if (guard.stackKey === 'material_tear' || guard.stackKey === 'material_sun') {
        let steps = 0;
        for (const { item } of collectItems(incoming)) if (item.kind === 'equipment')
          steps += Math.max(0, (item.fortify || 0) - (beforeAgg.ids.get(item.id)?.fortify || 0));
        explainedGuard = steps;
      }
      const missing = Math.max(0, missingRaw - explainedGuard);
      if (missing > 0) {
        phantomStack[guard.stackKey] = (phantomStack[guard.stackKey] || 0) + missing;
        const kind = guard.stackKey.split(':')[0];
        phantomKind[kind] = (phantomKind[kind] || 0) + missing;
      }
    }
    const consumedKind = kind => Math.max(0, (beforeAgg.byKind[kind] || 0) - (afterAgg.byKind[kind] || 0) - (importedEscrowByKind[kind] || 0) - (phantomKind[kind] || 0));
    const consumedStack = key => Math.max(0, (beforeAgg.byStack[key] || 0) - (afterAgg.byStack[key] || 0) - (importedEscrowByStack[key] || 0) - (phantomStack[key] || 0));
    const gainedStack = key => Math.max(0, (afterAgg.byStack[key] || 0) - (beforeAgg.byStack[key] || 0));

    // Chave do Novo Heroi NAO libera slot por sumico no snapshot. Omitir
    // personagem, bau ou a propria chave, trocar identidade, excluir,
    // guard de loot ou escrow parcial nao pode virar consumo inferido.
    // Uso valido e so o comando autoritativo useCharacterSlotItem, que
    // consome e libera na mesma transacao idempotente. Chave que some
    // do snapshot volta ao bau no fim do reconcile, sem liberar slot.
    const legacyMigrationAccepted = incomingRaw.__legacyCharacterMigration === true && legacyMigrationEligible(account)
      && account.server.legacyMigrationPending === true && normalCharacterCount(stored.characters) === 0
      && !profileHasData(stored);
    if (legacyMigrationAccepted) {
      account.server.characterSlotsUnlocked = normalizeCharacterSlotsUnlocked(normalCharacterCount(incoming.characters), incoming.characters);
      corr('personagens antigos migrados sem apagar nenhum; limite de slots ajustado ao existente');
    }
    // Migracao fecha sem apagar existentes: sync com dado no servidor ou
    // no snapshot encerra a chance. Snapshot vazio de conta pre-corte
    // ainda vazia nao queima a migracao legitima.
    if (profileHasData(stored) || normalCharacterCount(incoming.characters) > 0) {
      delete account.server.legacyMigrationPending;
      account.server.legacyMigrationDone = true;
    } else normalizeLegacyMigrationState(account);
    const characterSlotsUnlocked = characterSlotsUnlockedOf(account);
    const explicitDeleted = slot => {
      const old = stored.characters[slot]; if (!old) return false;
      const explicitList = Array.isArray(incomingRaw.__deletedCharacters) ? incomingRaw.__deletedCharacters : null;
      return explicitList ? explicitList.some(d => explicitDeletionMatches(d, old, slot) &&
          (d.reason !== 'death' || PERMADEATH_ENABLED))
        : (Array.isArray(incomingRaw.__deletedSlots) && incomingRaw.__deletedSlots.includes(slot));
    };
    // Marca que casa com o personagem guardado, com o motivo separado:
    // manual apaga permanente; morte vira memorial/tombstone de morte
    // (revive continua possivel) e so vale com permadeath ligado.
    const deletionMarkFor = (slot, old) => {
      const explicitList = Array.isArray(incomingRaw.__deletedCharacters) ? incomingRaw.__deletedCharacters : null;
      if (explicitList) return explicitList.find(d => explicitDeletionMatches(d, old, slot)) || null;
      return Array.isArray(incomingRaw.__deletedSlots) && incomingRaw.__deletedSlots.includes(slot)
        ? { slot, slotIndex: slot, name: old.name, classId: old.classId, createdAt: old.createdAt, at: null, reason: 'manual' }
        : null;
    };
    const recordManualDeletion = (old, slot) => {
      if (isObj(account.server?.buffsBySlot)) delete account.server.buffsBySlot[slot]; // exclusao manual nao deixa buff p/ proximo do slot
      if (!store.tombstones.some(t => t.reason === 'deleted' && t.accountKey === accountKey &&
          t.slotIndex === slot && characterIdentityMatches(t, old) &&
          !(Number.isFinite(old.createdAt) && Number.isFinite(Date.parse(t.at)) && old.createdAt > Date.parse(t.at))))
        store.tombstones.push({ id: newId('tombstone'), accountKey, accountId: account.id, name: old.name, classId: old.classId, level: old.level, cause: 'excluido pelo jogador', seconds: old.playSeconds || 0, at: new Date().toISOString(), reservedUntil: Date.now() + 2 * 60 * 60 * 1000, createdAt: old.createdAt, slotIndex: slot, reason: 'deleted' });
    };
    const recordDeathDeletion = (old, slot, mark) => {
      if (isObj(account.server?.buffsBySlot)) delete account.server.buffsBySlot[slot];
      const atMs = Number.isFinite(deletionEntryAt(mark)) ? deletionEntryAt(mark) : Date.now();
      const already = store.memorial.some(m => m.accountKey === accountKey &&
        characterIdentityMatches(m, old) &&
        (!m.createdAt || !old.createdAt || m.createdAt === old.createdAt));
      if (!already) {
        const localMemorial = (Array.isArray(incomingRaw.memorial) ? incomingRaw.memorial : [])
          .find(m => m && characterIdentityMatches(m, old));
        const entry = { id: newId('memorial'), accountKey, accountId: account.id, name: old.name,
          classId: old.classId, level: old.level,
          cause: clean(mark?.cause || localMemorial?.cause, 80) || 'morte',
          seconds: old.playSeconds || 0, at: new Date(atMs).toISOString(),
          reservedUntil: atMs + 2 * 60 * 60 * 1000, createdAt: old.createdAt,
          slotIndex: slot, snapshot: clone(old),
          deathLog: sanitizeDeathLog(localMemorial?.deathLog) };
        recordAdminDeathLog(c, char, entry.cause, deathLog, true);
    store.memorial.push(entry);
        if (store.memorial.length > 1000) store.memorial = store.memorial.slice(-1000);
        const { snapshot: _snap, deathLog: _log, ...tombstone } = entry;
        store.tombstones.push({ ...tombstone, reason: 'death' });
        if (store.tombstones.length > 1000) store.tombstones = store.tombstones.slice(-1000);
        account.server.deaths = (account.server.deaths || 0) + 1;
      }
    };
    let normalCharactersKept = stored.characters.filter((c, slot) => c && !c.reviveExtra && !explicitDeleted(slot)).length;
    let normalCharactersCreated = 0;

    // --- personagens ---
    // Reset: 1 Pergaminho por personagem que redistribuiu. Pergaminho
    // consumido no snapshot cobre primeiro; a redistribuicao gratis do
    // Sacerdote so entra se faltar pergaminho, nunca junto com ele.
    // Diminuicao so pelo clamp de orcamento (sem diminuir no snapshot
    // cru) nao e redistribuicao e nao consome pergaminho nem gratis.
    const resetScrollsConsumed = consumedKind('reset');
    const rawAttrOf = (slot, k) => {
      const raw = Array.isArray(incomingRaw.characters) ? incomingRaw.characters[slot]?.attrs?.[k] : null;
      return Number.isFinite(+raw) && raw !== null && raw !== undefined ? Math.max(5, Math.floor(+raw)) : 5;
    };
    const decreasingSlots = [];
    for (let slot = 0; slot < MAX_CHARACTER_SLOTS; slot++) {
      const old = stored.characters[slot], inc = incoming.characters[slot];
      if (!old || !inc || inc.name !== old.name || inc.classId !== old.classId || inc.createdAt !== old.createdAt) continue;
      if (old.attrResetId && inc.attrResetId !== old.attrResetId) continue; // snapshot de antes do reset admin
      const rawDecreased = ATTRS.some(k => rawAttrOf(slot, k) < old.attrs[k]);
      const effectiveDecreased = ATTRS.some(k => inc.attrs[k] < old.attrs[k]);
      if (rawDecreased && effectiveDecreased) decreasingSlots.push(slot);
    }
    const freeRespecNeeded = Math.max(0, decreasingSlots.length - resetScrollsConsumed);
    const freeRespecSlots = new Set(decreasingSlots.filter(slot => stored.characters[slot].priestFreeRespec).slice(0, freeRespecNeeded));
    const scrollRespecSlots = new Set(decreasingSlots.filter(slot => !freeRespecSlots.has(slot)).slice(0, resetScrollsConsumed));
    const elapsedSec = Math.max(0, (Date.now() - (account.updatedAt || Date.now())) / 1000);
    for (let slot = 0; slot < MAX_CHARACTER_SLOTS; slot++) {
      const old = stored.characters[slot], inc = incoming.characters[slot];
      if (old && !inc) {
        const mark = deletionMarkFor(slot, old);
        const deathMark = mark?.reason === 'death';
        if (!mark || (deathMark && !PERMADEATH_ENABLED)) {
          // Snapshot velho/incompleto NUNCA apaga personagem: so exclusao
          // explicita confirmada pelo jogador apaga, e marca de morte
          // com permadeath desligado preserva o vivo. Progresso nao se perde.
          incoming.characters[slot] = clone(old);
          corr(`personagem do slot ${slot} restaurado: exclusao exige confirmacao explicita`);
          continue;
        }
        if (deathMark) {
          recordDeathDeletion(old, slot, mark);
          corr(`personagem do slot ${slot} morreu; memorial preservado p/ revive`);
        } else {
          recordManualDeletion(old, slot);
          corr(`personagem do slot ${slot} excluido; itens dele foram destruidos`);
        }
        continue;
      }
      if (!inc) continue;
      if (!old) {
        if (normalCharactersKept + normalCharactersCreated >= characterSlotsUnlocked) {
          incoming.characters[slot] = null;
          corr(`criacao recusada: conta tem ${characterSlotsUnlocked} slot(s) de personagem liberado(s); use uma Chave do Novo Heroi para liberar outro; slot extra so nasce por revive administrativo`);
          continue;
        }
        const fresh = inc.level === 1 && inc.xp === 0 && inc.kills === 0 && inc.potHp === 0 && inc.potMp === 0 && inc.inventory.length === 0 && Object.keys(inc.equipment).length === 0 && ATTRS.every(k => inc.attrs[k] === 5);
        if (!classAllowedForAccount(account, inc.classId)) {
          incoming.characters[slot] = null;
          corr('criacao recusada: Espadachim e classe exclusiva da conta do Marcelo');
          continue;
        }
        if (inc.classId === 'priest' && !priestBranchOf(inc) && !legacyMigrationAccepted) {
          incoming.characters[slot] = null;
          corr('criacao recusada: Sacerdote precisa escolher a vertente Healer (Fe) ou Buffer (Devocao) na criacao');
          continue;
        } // migracao legacy: Sacerdote antigo sem vertente entra e escolhe no modal, nao e apagado
        const tomb = store.tombstones.find(t => tombstoneMatchesCharacter(t, accountKey, inc, slot));
        if (tomb) { incoming.characters[slot] = null; corr(`personagem morto/excluido nao ressuscita (slot ${slot})`); continue; }
        if (nameReservedByOther(inc.name, accountKey)) { incoming.characters[slot] = null; corr(`nome ${inc.name} reservado por 2h apos morte de outro jogador`); continue; }
        // Nome vivo e unico no servidor: ranking/guild/revive so mostram o
        // nome do personagem, duplicado entre contas quebra a identidade.
        const nameTaken = Object.entries(store.accounts).some(([k, a]) => (a.profile?.characters || []).some(c => c && c.name.toLowerCase() === inc.name.toLowerCase()))
          || incoming.characters.some((c, i) => c && i !== slot && c.name.toLowerCase() === inc.name.toLowerCase());
        if (nameTaken) { incoming.characters[slot] = null; corr(`nome ${inc.name} ja usado por outro personagem vivo`); continue; }
        // Personagem novo nasce zerado sempre: fresh nao olhava stats/
        // bestiary/playSeconds/bridges e contador forjado ia pro ranking.
        if (!legacyMigrationAccepted) { inc.stats = { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 };
        inc.bestiary = {}; inc.playSeconds = 0; }
        inc.x = CITY_CENTER.x; inc.y = CITY_CENTER.y + 360;
        if (!fresh && !legacyMigrationAccepted) {
          corr(`personagem novo no slot ${slot} resetado para nivel 1: progressao so com credito do servidor`);
          const d = derived({ ...inc, level: 1, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), equipment: {} });
          incoming.characters[slot] = { ...inc, level: 1, xp: 0, kills: 0, potHp: 0, potMp: 0, inventory: [], equipment: {}, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), points: 5, hp: d.maxHp, mana: d.maxMana, x: CITY_CENTER.x, y: CITY_CENTER.y + 360, bestiary: {}, stats: { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 } };
        }
        const createdChar = incoming.characters[slot]; if (createdChar) { createdChar.priestFreeRespec = legacyMigrationAccepted && createdChar.classId === 'priest' && !priestBranchOf(createdChar); createdChar.priestBuildVersion = createdChar.classId === 'priest' ? 4 : 0; createdChar.accelerated = false; if (!legacyMigrationAccepted) { createdChar.friendCode = null; createdChar.friends = []; } createdChar.worldScale170 = true; createdChar.cityScale2 = true; } // codigo de amigo e do servidor (ensureFriendCodes), amigo so por comando
        normalCharactersCreated++;
        continue;
      }
      // Apagou/morreu e recriou no mesmo slot antes do ack: marca casa
      // com o antigo e o novo nasceu depois dela. Aceita o recriado
      // zerado em vez de restaurar o antigo ou apagar o novo.
      {
        const mark = deletionMarkFor(slot, old);
        const markAt = deletionEntryAt(mark);
        const proofAt = Number.isFinite(markAt) ? markAt
          : (mark && Number.isFinite(mark.createdAt) && mark.createdAt === old.createdAt ? old.createdAt : null);
        const identityDiffers = inc.name !== old.name || inc.classId !== old.classId || inc.createdAt !== old.createdAt;
        if (mark && identityDiffers && Number.isFinite(inc.createdAt) && inc.createdAt > 0 &&
            Number.isFinite(proofAt) && inc.createdAt > proofAt &&
            (mark.reason !== 'death' || PERMADEATH_ENABLED)) {
          const recordOld = () => mark.reason === 'death'
            ? recordDeathDeletion(old, slot, mark) : recordManualDeletion(old, slot);
          const rejectNew = why => { recordOld(); incoming.characters[slot] = null; corr(why); };
          if (normalCharactersKept + normalCharactersCreated >= characterSlotsUnlocked) {
            rejectNew(`criacao recusada: conta tem ${characterSlotsUnlocked} slot(s) de personagem liberado(s)`);
            continue;
          }
          if (!classAllowedForAccount(account, inc.classId)) {
            rejectNew('criacao recusada: Espadachim e classe exclusiva da conta do Marcelo');
            continue;
          }
          if (inc.classId === 'priest' && !priestBranchOf(inc)) {
            rejectNew('criacao recusada: Sacerdote precisa escolher a vertente Healer (Fe) ou Buffer (Devocao) na criacao');
            continue;
          }
          const tomb = store.tombstones.find(t => tombstoneMatchesCharacter(t, accountKey, inc, slot));
          if (tomb) { rejectNew(`personagem morto/excluido nao ressuscita (slot ${slot})`); continue; }
          if (nameReservedByOther(inc.name, accountKey)) {
            rejectNew(`nome ${inc.name} reservado por 2h apos morte de outro jogador`); continue;
          }
          const nameTaken = Object.entries(store.accounts).some(([k, a]) =>
              (a.profile?.characters || []).some((c, i) => c &&
                !(k === accountKey && i === slot) &&
                c.name.toLowerCase() === inc.name.toLowerCase()))
            || incoming.characters.some((c, i) => c && i !== slot && c.name.toLowerCase() === inc.name.toLowerCase());
          if (nameTaken) { rejectNew(`nome ${inc.name} ja usado por outro personagem vivo`); continue; }
          recordOld();
          const fresh = inc.level === 1 && inc.xp === 0 && inc.kills === 0 && inc.potHp === 0 && inc.potMp === 0 && inc.inventory.length === 0 && Object.keys(inc.equipment).length === 0 && ATTRS.every(k => inc.attrs[k] === 5);
          inc.stats = { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 };
          inc.bestiary = {}; inc.playSeconds = 0; inc.x = CITY_CENTER.x; inc.y = CITY_CENTER.y + 360;
          inc.reviveExtra = false;
          if (!fresh) {
            corr(`personagem recriado no slot ${slot} resetado para nivel 1: progressao so com credito do servidor`);
            const d = derived({ ...inc, level: 1, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), equipment: {} });
            incoming.characters[slot] = { ...inc, level: 1, xp: 0, kills: 0, potHp: 0, potMp: 0, inventory: [], equipment: {}, attrs: Object.fromEntries(ATTRS.map(k => [k, 5])), points: 5, hp: d.maxHp, mana: d.maxMana, x: CITY_CENTER.x, y: CITY_CENTER.y + 360, bestiary: {}, stats: { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 } };
          }
          const createdChar = incoming.characters[slot];
          if (createdChar) { createdChar.priestFreeRespec = false; createdChar.priestBuildVersion = createdChar.classId === 'priest' ? 4 : 0; createdChar.accelerated = false; createdChar.friendCode = null; createdChar.friends = []; createdChar.worldScale170 = true; createdChar.cityScale2 = true; }
          normalCharactersCreated++;
          corr(`personagem do slot ${slot} ${mark.reason === 'death' ? 'morreu' : 'excluido'} e recriado depois da marca; recriado preservado`);
          continue;
        }
      }
      if (old.reviveExtra) inc.reviveExtra = true;
      // Vertente do Sacerdote: escolha uma vez. Antigo sem vertente aceita
      // a primeira escolha valida; depois disso snapshot nao troca.
      if (old.classId === 'priest') {
        const oldBranch = priestBranchOf(old), incBranch = priestBranchOf(inc);
        if (oldBranch) { if (incBranch !== oldBranch) corr(`vertente do Sacerdote do slot ${slot} mantida (${oldBranch}): escolha e uma vez so`); inc.priestBranch = oldBranch; }
        else inc.priestBranch = incBranch; // null = ainda nao escolheu, modal ao entrar
      } else inc.priestBranch = null;
      // Cooldown e do servidor: snapshot velho/forjado nao zera skill nem pocao.
      inc.skillReadyAt = [0, 1, 2, 3].map(i => Math.max(old.skillReadyAt?.[i] || 0, inc.skillReadyAt?.[i] || 0));
      inc.potReadyAt = { potHp: Math.max(old.potReadyAt?.potHp || 0, inc.potReadyAt?.potHp || 0),
        potMp: Math.max(old.potReadyAt?.potMp || 0, inc.potReadyAt?.potMp || 0) };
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
      // atributos: gastar pontos e livre; diminuir exige 1 pergaminho
      // daquele personagem ou a gratis do Sacerdote. A flag gratis e
      // verdade do servidor: snapshot nao forja nem ressuscita gratis.
      inc.priestFreeRespec = !!old.priestFreeRespec; inc.accelerated = false; inc.worldScale170 = old.worldScale170 === true; inc.cityScale2 = old.cityScale2 === true;
      const attrDecreased = ATTRS.some(k => inc.attrs[k] < old.attrs[k]);
      const rawDecreased = ATTRS.some(k => rawAttrOf(slot, k) < old.attrs[k]);
      const rawAttrSum = ATTRS.reduce((sum, k) => sum + rawAttrOf(slot, k), 0);
      if (old.attrResetId && inc.attrResetId !== old.attrResetId) {
        // Reset admin manda: snapshot de antes do reset (sem o marcador)
        // nao gasta os pontos devolvidos de volta nem consome pergaminho.
        inc.attrs = clone(old.attrs); inc.attrResetId = old.attrResetId;
        corr(`atributos do slot ${slot} mantidos do reset do dashboard: snapshot velho nao redistribui`);
      }
      else if (rawAttrSum > attrBudget(old.level)) { inc.attrs = clone(old.attrs); corr(`atributos do slot ${slot} restaurados: soma acima do orcamento do nivel nao redistribui pelo clamp`); }
      else if (attrDecreased && !rawDecreased) { inc.attrs = clone(old.attrs); corr(`atributos do slot ${slot} restaurados: clamp nao diminui atributo sem Pergaminho de Reset`); }
      else if (attrDecreased && freeRespecSlots.has(slot)) inc.priestFreeRespec = false; // gratis consumida uma vez, sem pergaminho junto
      else if (attrDecreased && !scrollRespecSlots.has(slot)) { inc.attrs = clone(old.attrs); corr(`atributos do slot ${slot} restaurados: redistribuir exige 1 Pergaminho de Reset por personagem`); }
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
      const d = derived(inc, effectiveUnlockedMap());
      if (online) {
        inc.hp = online.player.hp; inc.mana = online.player.mana; inc.x = online.player.x; inc.y = online.player.y;
      } else {
        // Pocao/comida so curam pelo comando autoritativo online;
        // snapshot offline so credita regeneracao pelo tempo real.
        const hpCap = Math.min(d.maxHp, old.hp + d.maxHp * 0.007 * 5 * elapsedSec);
        const manaCap = Math.min(d.maxMana, old.mana + d.maxMana * 0.018 * 5 * elapsedSec);
        if (inc.hp > hpCap) { inc.hp = Math.max(1, hpCap); corr(`HP do slot ${slot} limitado a regeneracao plausivel`); }
        if (inc.mana > manaCap) inc.mana = manaCap;
        inc.x = old.x; inc.y = old.y; // posicao e do servidor, snapshot nao teleporta
      }
      inc.hp = clamp(inc.hp, 1, d.maxHp); inc.mana = clamp(inc.mana, 0, d.maxMana);
      if (online && !online.superseded) {
        // Online o servidor e o unico escritor: credita o trecho da sessao
        // uma vez e ignora o contador do cliente (sem dupla contagem).
        persistLiveChar(online);
        inc.playSeconds = old.playSeconds || 0;
      } else {
        // Offline/solo: teto pelo tempo real desde o ultimo save, sem folga
        // por requisicao (PUT repetido nao farma segundos).
        inc.playSeconds = Math.max(old.playSeconds || 0, Math.min(inc.playSeconds || 0, Math.floor((old.playSeconds || 0) + elapsedSec)));
      }
    }

    {
      const restoredResets = decreasingSlots.filter(slot => !freeRespecSlots.has(slot) && !scrollRespecSlots.has(slot)).length;
      const excessScrolls = resetScrollsConsumed - scrollRespecSlots.size;
      if (restoredResets > 0 && excessScrolls > 0) {
        const back = normalizeItem({ id: newId('item'), kind: 'reset', level: 1, count: Math.min(100, excessScrolls) });
        incoming.chest.items.push(back); registerItem(accountKey, back, 'reset-refund', { transfer: true });
        corr('Pergaminho de Reset devolvido ao bau: redistribuicao recusada nao consome pergaminho');
      }
    }
    // --- bau: capacidade so cresce com expansao consumida ---
    const oldCap = stored.chest.capacity;
    if (incoming.chest.capacity < oldCap) { incoming.chest.capacity = oldCap; corr('capacidade do bau restaurada: nunca encolhe'); }
    if (incoming.chest.capacity > oldCap) {
      incoming.chest.capacity = oldCap;
      corr('capacidade do bau e do servidor: expansao so pelo comando autoritativo');
    }
    if (physicalCount(incoming.chest.items) > incoming.chest.capacity) corr('bau com overflow mantido: item nunca some por capacidade');

    // --- itens: registro, duplicados, nucleo imutavel, stacks ---
    const escrowQtyByStack = {};
    for (const { item, owner } of escrowItems()) if (owner === accountKey && item.stackable) { const k = stackKeyOf(item); escrowQtyByStack[k] = (escrowQtyByStack[k] || 0) + (item.count || 1); }
    const explainedGain = {};
    if (legacyMigrationAccepted) {
      // Migracao autorizada de conta pre-corte vazia: itens que ja existiam
      // no salvamento antigo entram no registro, sem apagar nada. Item de
      // outra conta ganha id novo no registro, nunca rouba identidade.
      for (const { item } of collectItems(incoming)) registerItem(accountKey, item, 'legacy-migration');
      for (const k of Object.keys(afterAgg.byStack)) explainedGain[k] = Math.max(explainedGain[k] || 0, gainedStack(k));
    }
    // Sintese/encaixe/fortify/alicate/comida/expansao: so comando
    // autoritativo (itemAction). Snapshot nao explica ganho de stack.
    const seenIds = new Set();
    const stackUsed = {};
    // Anti-dupe (Marcelo 2026-12-16): orcamentos CUMULATIVOS do snapshot.
    // Pocao de drop e nao-stackable mas tem count: sem teto, count 2 virava
    // 100 no PUT e vendia 100 no mercado. Material/gema consumidos valem
    // uma vez no total, nao uma vez por item fortificado/encaixado.
    const potionBudget = {}, potionUsed = {};
    for (const kind of ['potion_hp', 'potion_mp']) {
      const escrowQty = escrowItems().filter(({ item, owner }) => owner === accountKey && item.kind === kind)
        .reduce((n, { item }) => n + (item.count || 1), 0);
      potionBudget[kind] = Math.max(0, (beforeAgg.byKind[kind] || 0) - escrowQty - (importedEscrowByKind[kind] || 0));
    }
    const escrowIdSet = new Set(escrowItems().map(({ item }) => item.id));
    // Orcamento anti-dupe comeca descontando o inventario seguro do pet:
    // snapshot nao duplica na mochila/bau o que ja esta guardado no pet.
    for (const item of normalizePets(account.server.pets).inventory.items) {
      if (!item.stackable) {
        seenIds.add(item.id);
        if (item.kind === 'potion_hp' || item.kind === 'potion_mp')
          potionUsed[item.kind] = (potionUsed[item.kind] || 0) + (item.count || 1);
      } else {
        const k = stackKeyOf(item);
        stackUsed[k] = (stackUsed[k] || 0) + (item.count || 1);
      }
    }
    const validateList = (list, where) => list.filter(item => {
      if (!item.stackable && escrowIdSet.has(item.id) && !beforeAgg.ids.has(item.id)) { corr(`item em escrow nao volta ao perfil: ${item.name}`); return false; }
      if (!item.stackable) {
        if (seenIds.has(item.id)) { corr(`item duplicado removido: ${item.name}`); return false; }
        seenIds.add(item.id);
        const reg = store.items[item.id];
        if (!reg || reg.owner !== accountKey) { corr(`item nao registrado pelo servidor removido: ${item.name}`); return false; }
        delete item.ptDrop; // marca antiga de PT nao volta pelo snapshot
        // nucleo imutavel; fortify/sockets/locked podem mudar com material
        const core = reg.core, oldItem = beforeAgg.ids.get(item.id);
        Object.assign(item, { kind: core.kind, name: core.name, rarity: core.rarity, level: core.level });
        if (core.desc) item.desc = core.desc; else delete item.desc;
        if (item.kind === 'visual_boss') {
          // Trava e escolha do jogador: snapshot destrava/trava e
          // persiste. Nucleo visual vem do registro, sem status.
          item.slot = VISUAL_SLOT; item.visualType = visualTypeOf({ name: core.name }); // core/nome, nunca snapshot nem core.visualType forjado
          item.classReq = null; item.perfect = false; item.fortify = 0;
          item.damage = 0; item.defense = 0; item.hp = 0; item.mana = 0; item.main = 0; item.crit = 0;
          item.sockets = []; item.extraStats = []; item.stackable = false; item.count = 1;
        }
        if (item.kind === 'equipment') {
          Object.assign(item, { slot: core.slot, classReq: itemClassRequirement({ kind: 'equipment', slot: core.slot, classReq: core.classReq }), perfect: core.perfect, damage: core.damage, defense: core.defense, hp: core.hp, mana: core.mana, main: core.main, crit: core.crit, extraStats: normalizeExtraStats(core.extraStats, core.rarity, core.perfect, core.slot) });
          // Fortify e sockets sao do servidor: RNG do Ferreiro/alicate
          // roda no comando itemAction, snapshot nao sobe nem troca gema.
          item.fortify = oldItem?.fortify || 0;
          const sockCap = core.socketCap ?? (oldItem?.sockets || []).length;
          item.sockets = Array.from({ length: sockCap }, (_, i) => oldItem?.sockets?.[i] ? clone(oldItem.sockets[i]) : null);
        }
        if (item.kind === 'potion_hp' || item.kind === 'potion_mp') {
          const left = Math.max(0, (potionBudget[item.kind] || 0) - (potionUsed[item.kind] || 0));
          if (left <= 0) { corr(`pocao acima do registrado removida: ${item.name}`); return false; }
          if ((item.count || 1) > left) { item.count = left; corr(`pocao limitada ao registrado: ${item.name} x${item.count}`); }
          potionUsed[item.kind] = (potionUsed[item.kind] || 0) + (item.count || 1);
        }
        return true;
      }
      // stackavel: teto pelo ledger da conta (perfil + escrow + drops)
      delete item.ptDrop;
      const key = stackKeyOf(item);
      const regCore = store.items[item.id]?.core;
      if (regCore && store.items[item.id].owner === accountKey) {
        Object.assign(item, { kind: regCore.kind, name: regCore.name, rarity: regCore.rarity, level: regCore.level });
        if (regCore.desc) item.desc = regCore.desc; else delete item.desc;
      }
      // Ledger antigo separava pack marcado (@pt:): soma tudo na chave
      // comum p/ item fundido nao ser cortado na migracao sem selo.
      const ledgerTotal = Object.entries(store.stackTotals[accountKey] || {})
        .reduce((n, [k, v]) => n + (canonicalStackKey(k) === key ? (v || 0) : 0), 0)
        + (explainedGain[key] || 0);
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
      char.inventory = validateList(char.inventory, 'inventory'); // excedente acima de 40 vai ao bau abaixo, nunca some no corte
      for (const slot of Object.keys(char.equipment)) {
        const kept = validateList([char.equipment[slot]], 'equipment');
        if (!kept.length) { delete char.equipment[slot]; continue; }
        const item = kept[0];
        const validEquipped = slot === VISUAL_SLOT
          ? isVisualItem(item) && item.slot === VISUAL_SLOT
          : item.kind === 'equipment' && item.slot === slot && canEquipItem(char, item);
        if (!validEquipped) {
          delete char.equipment[slot];
          if (isVisualItem(item) && !char.equipment[VISUAL_SLOT]) { char.equipment[VISUAL_SLOT] = item; corr(`item visual movido ao slot visual: ${item.name}`); }
          else { char.inventory.push(item); corr(`equipamento fora do slot/classe devolvido a mochila: ${item.name}`); }
        } else char.equipment[slot] = item;
      }
    }
    incoming.chest.items = validateList(incoming.chest.items, 'chest');
    // Item registrado sumido do snapshot (velho/incompleto) volta p/ o bau:
    // nao existe descarte de equipamento; sumico legitimo e escrow/mercado.
    {
      const present = new Set(collectItems(incoming).map(({ item }) => item.id));
      const escrowIds = new Set(escrowItems().map(({ item }) => item.id));
      const deletedSlots = new Set(stored.characters.map((c, slot) => explicitDeletedEarly(slot) ? slot : -1).filter(slot => slot >= 0));
      for (const { item, where, slot } of collectItems(stored)) {
        if (item.stackable || present.has(item.id) || escrowIds.has(item.id)) continue;
        if (slot !== null && deletedSlots.has(slot)) continue;
        const reg = store.items[item.id];
        if (!reg || reg.owner !== accountKey) continue;
        if (isVisualItem(item) || physicalCount(incoming.chest.items) < incoming.chest.capacity) { incoming.chest.items.push(clone(item)); present.add(item.id); corr(`item restaurado ao bau: ${item.name}`); }
        else {
          const char = incoming.characters.find(c => c && physicalCount(c.inventory) < INVENTORY_CAP);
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
        if (Number.isInteger(guard.slotIndex) && explicitDeletedEarly(guard.slotIndex)) continue; // excluido destroi, guard nao salva
        if (guard.charCreatedAt && incoming.characters[guard.slotIndex]?.createdAt !== guard.charCreatedAt) continue; // morto/excluido: guard nao ressuscita item nem pocao no personagem novo
        if (guard.stackKey && Number.isFinite(guard.stackQty)) {
          // Consumo explicado pelo efeito no snapshot nao e snapshot velho:
          // expansao virou capacidade, reset virou redistribuicao, gema
          // sintetizada/encaixada e material fortificado ja foram debitados.
          // So reset pelo snapshot explica consumo; o resto e comando
          // autoritativo, que baixa a guarda na hora do consumo.
          let explained = guard.stackKey === 'reset' ? scrollRespecSlots.size : 0;
          if (explained > 0) guard.stackQty = Math.max(0, guard.stackQty - explained);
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
                  if (ex.stackable && stackKeyOf(ex) === guard.stackKey && (ex.count || 1) < stackCapOf(ex)) {
                    const add = Math.min(stackCapOf(ex) - (ex.count || 1), missing);
                    ex.count = (ex.count || 1) + add; missing -= add;
                  }
                }
              }
              let firstGuardChunk = true;
              while (missing > 0) {
                const chunk = Math.min(stackCapOf(template), missing);
                const idTaken = collectItems(incoming).some(({ item }) => item.id === template.id);
                const restored = { ...clone(template), id: firstGuardChunk && !idTaken ? template.id : newId('item'), count: chunk };
                firstGuardChunk = false;
                if (targetChar && physicalCount(targetChar.inventory) < INVENTORY_CAP) targetChar.inventory.push(restored);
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

    // Chave omitida do snapshot volta: perfil final manda, descontando
    // personagem excluido de forma explicita e escrow importado neste
    // sync. Restauracao de personagem, identidade e guard ja entraram
    // no perfil final, entao nao contam duas vezes. Excedente acima de
    // 100 volta em chunks de ate 100, sem cunhar alem do que existia.
    {
      const keyCountOf = profile => collectItems(profile).filter(({ item }) => item.kind === 'character_slot')
        .reduce((n, { item }) => n + (item.count || 1), 0);
      let deletedKeys = 0;
      stored.characters.forEach((old, slot) => {
        if (!old || !explicitDeleted(slot)) return;
        const inc = incoming.characters[slot];
        if (inc && inc.createdAt === old.createdAt) return;
        deletedKeys += (old.inventory || []).filter(i => i.kind === 'character_slot')
          .reduce((n, i) => n + (i.count || 1), 0);
      });
      let missingKeys = keyCountOf(stored) - deletedKeys
        - (importedEscrowByKind.character_slot || 0) - keyCountOf(incoming);
      if (missingKeys > 0) {
        const presentIds = new Set(collectItems(incoming).map(({ item }) => item.id));
        const template = collectItems(stored).find(({ item }) => item.kind === 'character_slot' && !presentIds.has(item.id))?.item;
        let firstChunk = true;
        while (missingKeys > 0) {
          const chunk = Math.min(100, missingKeys);
          const restored = normalizeItem({ id: firstChunk && template ? template.id : newId('item'), kind: 'character_slot', count: chunk, level: template?.level || 1 });
          firstChunk = false;
          incoming.chest.items.push(restored);
          registerItem(accountKey, restored, 'slot-key-restore', { transfer: true });
          missingKeys -= chunk;
        }
        corr('Chave do Novo Herói restaurada ao baú: sumir do snapshot não consome a chave nem libera slot');
      }
      for (const char of incoming.characters) {
        if (!char || physicalCount(char.inventory) <= INVENTORY_CAP) continue;
        // Corte conta so linha fisica: 40/40 + manto desequipado fica na
        // mochila (aba Cosmeticos), nao exila item fisico nem o manto.
        let physicalSeen = 0; const excess = [];
        char.inventory = char.inventory.filter(item => {
          if (isVisualItem(item)) return true;
          physicalSeen++;
          if (physicalSeen <= INVENTORY_CAP) return true;
          excess.push(item); return false;
        });
        incoming.chest.items.push(...excess);
        corr('mochila acima do limite: excedente guardado no baú sem perder item');
      }
    }

    // --- conta: conquista e do servidor, derivada da evidencia salva;
    // snapshot nao marca boss_kill/level_50 sem ter feito. Pets idem.
    const mergedAchievements = (() => {
      const chars = incoming.characters.filter(Boolean);
      const items = collectItems(incoming).map(e => e.item);
      const earned = {
        first_level: chars.some(c => c.level >= 2), level_10: chars.some(c => c.level >= 10),
        level_25: chars.some(c => c.level >= 25), level_50: chars.some(c => c.level >= 50),
        first_rare: chars.some(c => (c.stats?.rareItems || 0) > 0),
        first_elite: chars.some(c => (c.stats?.elites || 0) > 0),
        first_bridge: chars.some(c => Object.values(c.stats?.bridges || {}).some(Boolean)),
        boss_kill: chars.some(c => (c.stats?.bossKills || 0) > 0),
        first_socket: items.some(i => (i.sockets || []).some(Boolean)),
        synthesize: items.some(i => (i.kind === 'gem' && i.gemLevel >= 2) || (i.sockets || []).some(g => g && g.gemLevel >= 2)),
        fortify_5: items.some(i => (i.fortify || 0) >= 5), fortify_10: items.some(i => (i.fortify || 0) >= 10),
        play_10m: chars.some(c => (c.playSeconds || 0) >= 600), play_1h: chars.some(c => (c.playSeconds || 0) >= 3600),
        first_death: (account.server.deaths || 0) > 0,
      };
      const out = {}, old = stored.account?.achievements || {};
      for (const [id, ok] of Object.entries(earned)) if (ok) out[id] = old[id] || new Date().toISOString();
      return out;
    })();
    const incomingPets = normalizePets(incomingRaw.account?.pets);
    if (incomingPets.active && account.server.pets.unlocked[incomingPets.active]) { account.server.pets.active = incomingPets.active; account.server.pets.recalled = false; }
    else if (incomingPets.recalled) { account.server.pets.active = null; account.server.pets.recalled = true; }
    // Modo do pet NAO vem do snapshot: snapshot periodico montado antes
    // do clique chegava depois e desfazia a Protecao (Marcelo
    // 2026-12-18). Modo so muda pelo petCommand autoritativo.

    { let lastOccupied = -1; incoming.characters.forEach((c, i) => { if (c) lastOccupied = i; }); incoming.characters.length = Math.min(MAX_CHARACTER_SLOTS, Math.max(3, characterSlotsUnlocked, lastOccupied + 1)); }
    // Amigos/codigo sao do servidor: snapshot velho nao apaga nem troca.
    incoming.characters.forEach((inc, slot) => { const old = stored.characters[slot];
      if (inc && old && inc.name === old.name && inc.classId === old.classId && inc.createdAt === old.createdAt) {
        inc.friendCode = old.friendCode || inc.friendCode; inc.friends = clone(old.friends || []); } });
    normalizeProfileStacks(incoming); // restauracao/guard nao deixa pack partido na mesma lista
    account.profile = { characters: incoming.characters, chest: incoming.chest, market: stored.market, guild: stored.guild, account: { ...(stored.account || {}), achievements: mergedAchievements }, memorial: stored.memorial };
    // HP/mana maximos online acompanham atributo/equipamento novo na
    // hora, com clamp do atual. Sem isso reset/equip deixava max velho.
    for (const c of clients.values()) {
      if (c.accountKey !== accountKey || !c.player || c.superseded) continue;
      const char = incoming.characters[c.slotIndex]; if (!char) continue;
      const d = derived(char, effectiveUnlockedMap());
      c.player.maxHp = effectiveMaxHp(c, char); c.player.maxMana = d.maxMana;
      c.player.hp = clamp(c.player.hp, 1, c.player.maxHp); c.player.mana = clamp(c.player.mana, 0, d.maxMana);
      char.hp = Math.round(c.player.hp); char.mana = Math.round(c.player.mana);
      send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: d.maxMana, serverTime: Date.now(), buffs: buffStateFor(c) });
    }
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

  // ---------- Excluir a propria conta (Marcelo 2026-12-16) ----------
  // Apaga conta/personagens/itens/bau/anuncios/guilda/Glorys/pedidos/
  // retiradas/memorial/amigos e libera email, login e CPF p/ cadastro
  // novo. Historico financeiro fica anonimizado (sem login/nome/conta)
  // p/ reconciliacao continuar fechando; auditoria so com contagens.
  // Roda dentro do commit: conflito/falha de CAS nao apaga pela metade.
  function deleteOwnAccount(accountKey) {
    const account = store.accounts[accountKey];
    if (!account) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo.' };
    const now = Date.now();
    const deletionId = newId('account-deleted');
    const anonKey = 'deleted:' + crypto.createHash('sha256').update(deletionId).digest('hex').slice(0, 24);
    const characters = (account.profile?.characters || []).filter(Boolean).length;
    const available = gloryBalanceOf(account), held = gloryHeldOf(account);
    const glorysBurned = available + held;
    ensureGlorysLedger(store, now);
    // Saldo some da circulacao como queima auditada, nao como diferenca.
    if (glorysBurned > 0) recordGlorysMovement(store, { id: deletionId + ':glorys', type: 'account_deleted',
      accountKey: anonKey, account: null, amount: -glorysBurned,
      availableDelta: -available, heldDelta: -held, availableAfter: 0, heldAfter: 0,
      reason: 'conta excluída pelo dono', reference: deletionId, source: 'self-service', at: now });
    // Anonimiza trilha anterior e baseline: recriar com mesmo login/email
    // nao herda divergencia nem identidade da conta apagada.
    const ledger = store.glorysLedger;
    if (ledger?.baseline?.accounts) delete ledger.baseline.accounts[accountKey];
    for (const m of ledger?.movements || []) {
      if (m.accountKey === accountKey) { m.accountKey = anonKey; m.accountId = null; m.login = null; }
      if (m.counterpartyLogin === account.login) m.counterpartyLogin = null;
    }
    if (isObj(ledger?.creditRequests))
      for (const [key, value] of Object.entries(ledger.creditRequests))
        if (value?.accountKey === accountKey) delete ledger.creditRequests[key];
    // Anuncios proprios somem com o escrow; ofertas proprias em anuncio
    // alheio somem com o pagamento em escrow. Nada volta p/ conta morta.
    let listings = 0;
    for (const listing of Object.values(store.market.listings)) {
      if (listing.sellerAccountKey === accountKey) { delete store.market.listings[listing.id]; listings++; continue; }
      for (const [offerId, offer] of Object.entries(listing.offers || {}))
        if (offer.buyerAccountKey === accountKey) delete listing.offers[offerId];
    }
    for (const tx of store.market.transactions || []) {
      if (tx.sellerAccountKey === accountKey) { tx.sellerAccountKey = anonKey; tx.sellerAccountId = null; tx.sellerName = null; }
      if (tx.buyerAccountKey === accountKey) { tx.buyerAccountKey = anonKey; tx.buyerAccountId = null; tx.buyerName = null; }
    }
    store.market.glorysCredits = (store.market.glorysCredits || []).filter(c => c.accountKey !== accountKey);
    // Pedidos/retiradas guardam destino de pagamento: apaga, nao anonimiza.
    for (const [id, order] of Object.entries(store.glorysOrders || {}))
      if (order.accountKey === accountKey) delete store.glorysOrders[id];
    for (const [id, order] of Object.entries(store.glorysWithdrawals || {}))
      if (order.accountKey === accountKey) delete store.glorysWithdrawals[id];
    // Guilda: lider com membros transfere p/ oficial/membro mais antigo;
    // sozinho dissolve. Convites de/para a conta somem.
    let guildDissolved = false, guildTransferred = false;
    const affectedGuildMembers = [];
    for (const guild of Object.values(store.guilds)) {
      for (const [inviteId, invite] of Object.entries(guild.invites || {}))
        if (invite.toAccountKey === accountKey || invite.fromAccountKey === accountKey) delete guild.invites[inviteId];
      if (!guild.members[accountKey]) continue;
      const remaining = Object.keys(guild.members).filter(k => k !== accountKey && store.accounts[k]);
      delete guild.members[accountKey];
      if (!remaining.length) { delete store.guilds[guild.id]; guildDissolved = true; continue; }
      if (guild.leaderAccountKey === accountKey) {
        remaining.sort((a, b) => ((guild.members[b].role === 'officer') - (guild.members[a].role === 'officer')) ||
          ((guild.members[a].joinedAt || 0) - (guild.members[b].joinedAt || 0)));
        guild.leaderAccountKey = remaining[0];
        guild.members[remaining[0]].role = 'leader';
        guildTransferred = true;
      }
      affectedGuildMembers.push(...remaining);
    }
    // Amigos: referencia sai de todos os personagens de outras contas.
    const affectedFriends = new Set();
    for (const [key, other] of Object.entries(store.accounts)) {
      if (key === accountKey) continue;
      for (const ch of other.profile?.characters || []) {
        if (!ch || !Array.isArray(ch.friends)) continue;
        const before = ch.friends.length;
        ch.friends = ch.friends.filter(f => f.accountKey !== accountKey);
        if (ch.friends.length !== before) affectedFriends.add(key);
      }
    }
    store.memorial = (store.memorial || []).filter(m => m.accountKey !== accountKey && m.accountId !== account.id);
    store.tombstones = (store.tombstones || []).filter(m => m.accountKey !== accountKey && m.accountId !== account.id);
    if (Array.isArray(store.boss?.tribute))
      store.boss.tribute = store.boss.tribute.filter(t => t.accountKey !== accountKey);
    for (const [dropId, drop] of Object.entries(store.pendingDrops || {}))
      if (drop.ownerAccountKey === accountKey || drop.reservedFor === accountKey) delete store.pendingDrops[dropId];
    delete store.accounts[accountKey];
    if (!isObj(store.world)) store.world = { unlockedMap: 1 };
    if (!Array.isArray(store.world.accountDeletionAudit)) store.world.accountDeletionAudit = [];
    store.world.accountDeletionAudit.push({ id: deletionId, at: now, action: 'account-deleted',
      source: 'self-service', characters, listings, glorysBurned, guildDissolved, guildTransferred });
    store.world.accountDeletionAudit = store.world.accountDeletionAudit.slice(-200);
    recomputeLedger();
    for (const key of new Set([...affectedGuildMembers, ...affectedFriends]))
      if (store.accounts[key]) bumpRevision(key, 'account-deleted', false);
    return { ok: true, deletionId, characters, listings, glorysBurned, guildDissolved, guildTransferred };
  }

  // ---------- Vendedor: vendas em Glorys com escrow ----------
  function deliverOrOverflow(accountKey, item, quantity, preferredSlot = null) {
    if (deliverToAccount(accountKey, item, quantity, preferredSlot)) return recordDeliveryGuard(accountKey, preferredSlot, item) || true;
    const account = store.accounts[accountKey];
    if (!account) return false;
    if (item === 'potHp' || item === 'potMp') {
      // Sem personagem o contador nao existe: guarda como item de pocao no
      // bau (usavel depois, volta ao contador). Escrow nunca some.
      // Excedente acima de 100 entra em chunks, nunca corta na normalizacao.
      let remaining = quantity;
      while (remaining > 0) {
        const chunk = Math.min(100, remaining);
        const potionItem = normalizeItem({ id: newId('item'), kind: item === 'potHp' ? 'potion_hp' : 'potion_mp', level: 1, count: chunk });
        account.profile.chest.items.push(potionItem);
        registerItem(accountKey, potionItem, 'deliver-overflow-potion');
        remaining -= chunk;
      }
      return true;
    }
    let remaining = quantity, firstChunk = true, lastCopy = null;
    while (remaining > 0) {
      const chunk = Math.min(stackCapOf(item), remaining);
      const copy = clone(item); copy.count = chunk;
      if (!firstChunk) copy.id = newId('item');
      account.profile.chest.items.push(copy); // overflow do bau: nunca perde item em devolucao
      registerItem(accountKey, copy, 'deliver-overflow', { transfer: true });
      lastCopy = copy; remaining -= chunk; firstChunk = false;
    }
    return (lastCopy && recordDeliveryGuard(accountKey, preferredSlot, lastCopy)) || true;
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
  function marketCreateListing(accountKey, { slotIndex = null, sourceType = 'item', itemId = null, quantity = 1, priceGlorys = null, requestId = null } = {}) {
    const account = store.accounts[accountKey];
    if (!account) return { ok: false, reason: 'Conta não encontrada.' };
    if (!['item', 'potHp', 'potMp'].includes(sourceType)) return { ok: false, reason: 'Tipo de anúncio inválido.' };
    // Preco escolhido por quem anuncia: inteiro positivo em Glorys. Texto,
    // fracao, zero e negativo sao recusados sem tirar item de ninguem.
    if (!validGlorysPrice(priceGlorys)) return { ok: false, reason: 'Preço em Glorys inválido. Use um número inteiro maior que zero.' };
    const rid = typeof requestId === 'string' && /^[A-Za-z0-9_.:-]{1,100}$/.test(requestId) ? requestId : null;
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
    if (!isObj(account.server.marketCreateRequests)) account.server.marketCreateRequests = {};
    if (rid && account.server.marketCreateRequests[rid]) {
      const prev = account.server.marketCreateRequests[rid];
      const open = store.market.listings[prev.listingId];
      return { ok: true, duplicate: true, requestId: rid, listing: open ? listingPublic(open) : prev.listing, glorys: gloryBalanceOf(account) };
    }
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
      const found = findOwnedItem(accountKey, itemId ? sanitizedItemId(itemId) : '', slotIndex);
      if (!found) return { ok: false, reason: 'Item não encontrado na mochila ou no baú.' };
      if (found.item.locked) return { ok: false, reason: 'Item travado não pode ser anunciado. Destrave antes.' };
      const available = found.item.stackable || found.item.kind === 'potion_hp' || found.item.kind === 'potion_mp' ? found.item.count || 1 : 1;
      if (quantity > available) return { ok: false, reason: 'Quantidade maior que a disponível.' };
      item = takeFromList(found, quantity, accountKey);
    }
    const lid = newId('listing');
    store.market.listings[lid] = { id: lid, sellerAccountKey: accountKey, sellerAccountId: account.id, sellerName: sellerChar?.name || account.login, sellerClassId: validClassId(sellerChar?.classId), sourceType, item, quantity, priceGlorys, status: 'open', createdAt: Date.now() };
    bumpRevision(accountKey, 'market');
    recomputeLedger();
    const created = { ok: true, duplicate: false, requestId: rid, listing: listingPublic(store.market.listings[lid]), glorys: gloryBalanceOf(account) };
    if (rid) { account.server.marketCreateRequests[rid] = { listingId: lid, listing: created.listing, at: Date.now() };
      const keys = Object.keys(account.server.marketCreateRequests); if (keys.length > 200) for (const k of keys.slice(0, keys.length - 200)) delete account.server.marketCreateRequests[k]; }
    return created;
  }
  // So para a migracao de propostas antigas em escrow (carga do banco).
  function returnOfferPayment(offer) {
    for (const item of offer.paymentItems || []) deliverOrOverflow(offer.buyerAccountKey, item, item.count || 1, offer.buyerSlotIndex);
    if (offer.paymentPotions) for (const [kind, qty] of Object.entries(offer.paymentPotions)) if (qty > 0) deliverOrOverflow(offer.buyerAccountKey, kind, qty, offer.buyerSlotIndex);
  }
  function marketCancelListing(accountKey, listingId) {
    const listing = store.market.listings[listingId];
    if (!listing || (listing.status !== 'open' && listing.status !== 'closed-legacy')) return { ok: false, reason: 'Anúncio não encontrado.' };
    if (listing.sellerAccountKey !== accountKey) return { ok: false, reason: 'Anúncio de outro jogador.' };
    const guard = (listing.sourceType === 'potHp' || listing.sourceType === 'potMp')
      ? deliverOrOverflow(accountKey, listing.sourceType, listing.quantity)
      : deliverOrOverflow(accountKey, listing.item, listing.quantity);
    const returned = bundleOfListing(listing);
    delete store.market.listings[listingId];
    bumpRevision(accountKey, 'market');
    recomputeLedger();
    return { ok: true, cancelled: listingId, listingId, returned, lootGuardId: guard?.id || null, glorys: gloryBalanceOf(store.accounts[accountKey]) };
  }
  // Compra em Glorys, atomica e idempotente: o anuncio fecha na primeira
  // compra; clique duplo/reconexao na segunda nao debita nem duplica item.
  // Saldo insuficiente ou comprador sem espaco: nada muda.
  function marketBuyListing(accountKey, { listingId, slotIndex = null } = {}) {
    const listing = store.market.listings[listingId];
    if (!listing || listing.status !== 'open') return { ok: false, reason: 'Anúncio não encontrado ou já vendido.' };
    if (listing.sellerAccountKey === accountKey) return { ok: false, reason: 'Seu próprio anúncio.' };
    if (!validGlorysPrice(listing.priceGlorys)) return { ok: false, reason: 'Anúncio antigo encerrado. O item volta para o dono.' };
    const buyer = store.accounts[accountKey], seller = store.accounts[listing.sellerAccountKey];
    if (!buyer || !seller) return { ok: false, reason: 'Conta da venda não encontrada; anúncio mantido.' };
    const priceGlorys = listing.priceGlorys;
    const feeGlorys = marketFeeGlorys(priceGlorys);
    const sellerNetGlorys = priceGlorys - feeGlorys;
    if (gloryBalanceOf(buyer) < priceGlorys) return { ok: false, reason: 'Saldo de Glorys insuficiente.', glorys: gloryBalanceOf(buyer), priceGlorys };
    const buyerReceived = bundleOfListing(listing); let buyerGuard = null;
    // Entrega primeiro: se nao couber, saldo e anuncio ficam intactos.
    if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') {
      deliverOrOverflow(accountKey, listing.sourceType, listing.quantity, slotIndex);
    } else {
      registerItem(listing.sellerAccountKey, listing.item, 'market-buy', { transfer: true });
      if (!deliverToAccount(accountKey, listing.item, listing.quantity, slotIndex)) {
        return { ok: false, reason: 'Comprador sem espaço na mochila e no baú.', glorys: gloryBalanceOf(buyer), priceGlorys };
      }
      buyerGuard = recordDeliveryGuard(accountKey, slotIndex, listing.item);
      lowerLootGuardsForStack(listing.sellerAccountKey, listing.item, listing.quantity);
    }
    ensureGlorysLedger(store); // baseline antes de qualquer saldo mexer
    const buyerBeforeGlorys = gloryBalanceOf(buyer);
    const sellerBeforeGlorys = gloryBalanceOf(seller);
    buyer.server.glorys -= priceGlorys;
    seller.server.glorys = sellerBeforeGlorys + sellerNetGlorys;
    if (!Array.isArray(store.market.transactions)) store.market.transactions = [];
    const transaction = {
      id: newId('sale'), at: new Date().toISOString(), listingId: listing.id,
      sellerAccountKey: listing.sellerAccountKey, sellerAccountId: seller.id, sellerName: listing.sellerName,
      buyerAccountKey: accountKey, buyerAccountId: buyer.id,
      buyerName: buyer.profile.characters[slotIndex]?.name || buyer.profile.characters.find(Boolean)?.name || buyer.login,
      item: listing.item ? { id: listing.item.id, kind: listing.item.kind, name: listing.item.name, rarity: listing.item.rarity || null, level: listing.item.level || null } : { kind: listing.sourceType, name: itemLabelOf(null, listing.quantity) },
      quantity: listing.quantity, priceGlorys, feeGlorys, sellerNetGlorys,
    };
    store.market.transactions.push(transaction);
    if (store.market.transactions.length > 10000) store.market.transactions.splice(0, store.market.transactions.length - 10000);
    // Livro razao da venda: comprador paga o preco, vendedor recebe o
    // preco e a taxa sai como movimento proprio que queima. O liquido do
    // vendedor e preco menos taxa, e a circulacao cai so a taxa.
    const saleItemName = transaction.item?.name || itemLabelOf(listing.item, listing.quantity);
    recordGlorysMovement(store, { id: transaction.id + ':buyer', type: 'market_purchase',
      accountKey, account: buyer, amount: -priceGlorys, availableDelta: -priceGlorys,
      availableAfter: buyerBeforeGlorys - priceGlorys, reason: 'compra no Vendedor',
      reference: transaction.id, source: 'market', counterpartyLogin: seller.login,
      itemName: saleItemName, priceGlorys, feeGlorys });
    recordGlorysMovement(store, { id: transaction.id + ':seller', type: 'market_sale',
      accountKey: listing.sellerAccountKey, account: seller, amount: priceGlorys,
      availableDelta: priceGlorys, availableAfter: sellerBeforeGlorys + priceGlorys,
      reason: 'venda no Vendedor', reference: transaction.id, source: 'market',
      counterpartyLogin: buyer.login, itemName: saleItemName, priceGlorys, feeGlorys });
    recordGlorysMovement(store, { id: transaction.id + ':fee', type: 'market_fee',
      accountKey: listing.sellerAccountKey, account: seller, amount: -feeGlorys,
      availableDelta: -feeGlorys, availableAfter: sellerBeforeGlorys + sellerNetGlorys,
      reason: 'taxa de 3% do Vendedor queimada', reference: transaction.id, source: 'market',
      counterpartyLogin: buyer.login, itemName: saleItemName, priceGlorys, feeGlorys });
    const sellerAccountKey = listing.sellerAccountKey;
    delete store.market.listings[listing.id];
    bumpRevision(sellerAccountKey, 'market');
    bumpRevision(accountKey, 'market');
    recomputeLedger();
    return { ok: true, completed: true, sold: true, listingId: listing.id, buyerAccountKey: accountKey, sellerAccountKey, priceGlorys, feeGlorys, sellerNetGlorys, feePercent: MARKET_FEE_PERCENT, buyerGlorys: buyer.server.glorys, sellerGlorys: seller.server.glorys, glorys: buyer.server.glorys, buyerReceived, lootGuardId: buyerGuard?.id || null, itemLabel: itemLabelOf(listing.item, listing.quantity), transactionId: transaction.id };
  }

  // Compra de pocao no Vendedor NPC (estoque do sistema, infinito):
  // atomica e idempotente por requestId. Debita Glorys, entrega no
  // contador do personagem e grava receita do sistema no livro razao,
  // separada da taxa de venda entre jogadores. Saldo insuficiente: nada muda.
  function npcBuyPotion(accountKey, { kind = null, quantity = 1, slotIndex = null, requestId = null } = {}) {
    const account = store.accounts[accountKey];
    if (!account) return { ok: false, reason: 'Conta não encontrada.' };
    if (!NPC_POTION_PRICES[kind]) return { ok: false, reason: 'Poção inválida.' };
    const qty = Number.isInteger(quantity) ? quantity : NaN;
    if (!(qty >= 1 && qty <= 100)) return { ok: false, reason: 'Quantidade de 1 a 100.' };
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
    if (!isObj(account.server.npcPotionRequests)) account.server.npcPotionRequests = {};
    const rid = typeof requestId === 'string' && /^[A-Za-z0-9_.:-]{1,100}$/.test(requestId) ? requestId : null;
    if (rid && account.server.npcPotionRequests[rid]) {
      const rec = account.server.npcPotionRequests[rid];
      return { ok: true, duplicate: true, requestId: rid, kind: rec.kind, quantity: rec.quantity,
        priceGlorys: rec.priceGlorys, glorys: gloryBalanceOf(account),
        potHp: account.profile.characters[slotIndex]?.potHp ?? null, potMp: account.profile.characters[slotIndex]?.potMp ?? null };
    }
    const priceGlorys = NPC_POTION_PRICES[kind] * qty;
    if (gloryBalanceOf(account) < priceGlorys)
      return { ok: false, reason: 'Saldo de Glorys insuficiente.', glorys: gloryBalanceOf(account), priceGlorys };
    const char = (Number.isInteger(slotIndex) && account.profile.characters[slotIndex]) || account.profile.characters.find(Boolean);
    if (!char) return { ok: false, reason: 'Personagem não encontrado.' };
    ensureGlorysLedger(store);
    const before = gloryBalanceOf(account);
    account.server.glorys = before - priceGlorys;
    char[kind] = (char[kind] || 0) + qty;
    const saleId = newId('npcpotion');
    recordGlorysMovement(store, { id: saleId, type: 'npc_potion_sale', accountKey, account,
      amount: -priceGlorys, availableDelta: -priceGlorys, availableAfter: before - priceGlorys,
      reason: 'poção do Vendedor NPC (estoque do sistema)', reference: saleId, source: 'npc_vendor',
      counterpartyLogin: 'Vendedor NPC', itemName: (kind === 'potHp' ? 'Poção de HP' : 'Poção de Mana') + ' x' + qty,
      priceGlorys, feeGlorys: 0 });
    if (rid) {
      account.server.npcPotionRequests[rid] = { at: Date.now(), kind, quantity: qty, priceGlorys };
      const ids = Object.keys(account.server.npcPotionRequests);
      if (ids.length > 200) for (const old of ids.slice(0, ids.length - 200)) delete account.server.npcPotionRequests[old];
    }
    bumpRevision(accountKey, 'npc-potion');
    recomputeLedger();
    return { ok: true, duplicate: false, requestId: rid, kind, quantity: qty, priceGlorys,
      glorys: account.server.glorys, potHp: char.potHp || 0, potMp: char.potMp || 0, saleId };
  }

  // Uso autoritativo da Chave do Novo Heroi: atomico no commit e
  // idempotente por requestId. Clique duplo, reconexao e retry com o
  // mesmo pedido nao consomem segunda chave nem liberam segundo slot.
  // No teto de 5 recusa sem consumir. Snapshot nunca libera slot.
  function useCharacterSlotItem(accountKey, { itemId = null, slotIndex = null, requestId = null } = {}) {
    const account = store.accounts[accountKey];
    if (!account) return { ok: false, reason: 'Conta não encontrada.' };
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS };
    if (!isObj(account.server.slotUseRequests)) account.server.slotUseRequests = {};
    const rid = typeof requestId === 'string' && /^[A-Za-z0-9_.:-]{1,100}$/.test(requestId) ? requestId : null;
    if (rid && account.server.slotUseRequests[rid]) {
      const rec = account.server.slotUseRequests[rid];
      return { ok: true, duplicate: true, requestId: rid, characterSlotsUnlocked: characterSlotsUnlockedOf(account), characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS, profile: publicProfile(accountKey), revision: account.revision || 0 };
    }
    const before = characterSlotsUnlockedOf(account);
    if (before >= MAX_NORMAL_CHARACTER_SLOTS)
      return { ok: false, reason: 'Você já está no limite de 5 slots de personagem. A chave não foi consumida.', characterSlotsUnlocked: before, characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS };
    const wantedId = itemId ? sanitizedItemId(itemId) : null;
    const lists = [];
    const chars = account.profile.characters || [];
    if (Number.isInteger(slotIndex) && chars[slotIndex]) lists.push(chars[slotIndex].inventory || []);
    for (const char of chars) if (char && (!Number.isInteger(slotIndex) || char !== chars[slotIndex])) lists.push(char.inventory || []);
    lists.push(account.profile.chest?.items || []);
    let found = null;
    for (const list of lists) {
      const index = list.findIndex(i => i.kind === 'character_slot' && (!wantedId || i.id === wantedId));
      if (index >= 0) { found = { list, index, item: list[index] }; break; }
    }
    if (!found) return { ok: false, reason: 'Chave do Novo Herói não encontrada na mochila ou no baú.', characterSlotsUnlocked: before, characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS };
    if ((found.item.count || 1) > 1) found.item.count -= 1;
    else found.list.splice(found.index, 1);
    account.server.characterSlotsUnlocked = Math.min(MAX_NORMAL_CHARACTER_SLOTS, before + 1);
    lowerLootGuardsForStack(accountKey, found.item, 1);
    if (rid) {
      account.server.slotUseRequests[rid] = { at: Date.now(), characterSlotsUnlocked: account.server.characterSlotsUnlocked };
      const ids = Object.keys(account.server.slotUseRequests);
      if (ids.length > 200) for (const old of ids.slice(0, ids.length - 200)) delete account.server.slotUseRequests[old];
    }
    bumpRevision(accountKey, 'character-slot');
    recomputeLedger();
    return { ok: true, duplicate: false, requestId: rid, characterSlotsUnlocked: account.server.characterSlotsUnlocked, characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS, profile: publicProfile(accountKey), revision: account.revision || 0 };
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
      id: c.id, accountId: store.accounts[c.accountKey]?.id || null, name: p.name, classId: p.classId, priestBranch: priestBranchOf(p), level: p.level,
      x: Math.round(p.x), y: Math.round(p.y),
      hp: Math.round(p.hp), maxHp: p.maxHp, mana: Math.round(p.mana), maxMana: p.maxMana,
      facing: round3(p.facing), moveAngle: round3(p.moveAngle), aimAngle: round3(p.aimAngle),
      moving: !!p.moving, dashing: !!p.dashing, attacking: !!p.attacking,
      petType: p.petType || null, petX: Math.round(p.petX ?? p.x), petY: Math.round(p.petY ?? p.y),
      petFacing: round3(p.petFacing), petMoving: !!p.petMoving, petTeleportSeq: c.petTeleportSeq || 0, petAttacking: !!p.petAttacking, petMode: p.petMode || 'attack', petLevel: p.petLevel || 1, petHp: Math.round(p.petHp || 0), petMaxHp: p.petMaxHp || 0, petMana: Math.round(p.petMana || 0), petMaxMana: p.petMaxMana || 0, petDown: !!p.petDown,
      partyId: c.partyId || null, guildId: guild?.id || null, guildName: guild?.name || null, slotIndex: c.slotIndex, mapId: clientMapId(c),
      visualType: (() => { const v = storedChar(c)?.equipment?.[VISUAL_SLOT]; return isVisualItem(v) ? visualTypeOf(v) : null; })(),
      ...(c.ghostUntil ? { ghost: true } : null),
    };
  }
  const partyOf = c => c.partyId ? parties.get(c.partyId) : null;
  // Contribuicao do Chefe do Mapa: dano integral + cura efetiva parcial
  // (HP realmente restaurado x 0,22, mesmo fator parcial da ameaca; overheal
  // nao conta). O grupo e o da party NO MOMENTO da contribuicao: entrar
  // tarde nao herda bau, trocar de party nao transfere o grupo antigo para
  // os novos membros e sair nao apaga a contribuicao ja registrada.
  const HEAL_CONTRIBUTION_FACTOR = 0.22;
  const contributionTotalOf = m => [...(m?.contribParty?.values() || [])].reduce((sum, v) => sum + (v.score ?? v.damage ?? 0), 0);
  function contributionForClient(c, m = bossMonster) {
    const total = contributionTotalOf(m);
    const mine = m?.contribAccount?.get(c?.accountKey) || 0;
    let best = null;
    for (const [key, v] of m?.contribParty?.entries() || []) {
      if (!v.accounts?.has(c?.accountKey)) continue;
      const score = v.score ?? v.damage ?? 0;
      if (!best || score > best.score) best = { key, score, damage: v.damage || 0, healing: v.healing || 0 };
    }
    const partyPct = total > 0 && best ? best.score / total * 100 : 0;
    return {
      minePct: total > 0 ? Math.round(mine / total * 1000) / 10 : 0,
      partyPct: Math.round(partyPct * 10) / 10,
      contributed: !!best && mine > 0,
      eligible: !!best && mine > 0 && partyPct >= 5,
      requiredPct: 5,
      partyId: best?.key?.startsWith('party') ? best.key : null,
      damage: Math.round(best?.damage || 0),
      healing: Math.round(best?.healing || 0),
      score: Math.round(best?.score || 0),
    };
  }
  function addBossContribution(c, m, score, { damage = 0, healing = 0 } = {}) {
    if (!c?.accountKey || !m?.boss || !(score > 0)) return null;
    m.contribAccount.set(c.accountKey, (m.contribAccount.get(c.accountKey) || 0) + score);
    const partyKey = c.partyId || ('solo:' + c.accountKey);
    const contrib = m.contribParty.get(partyKey) || { score: 0, damage: 0, healing: 0, accounts: new Set() };
    contrib.score = (contrib.score ?? contrib.damage ?? 0) + score;
    contrib.damage = (contrib.damage || 0) + damage;
    contrib.healing = (contrib.healing || 0) + healing;
    contrib.accounts.add(c.accountKey);
    m.contribParty.set(partyKey, contrib);
    const char = storedChar(c);
    if (char) m.participants.set(c.accountKey, { name: char.name, classId: char.classId, level: char.level, alive: true });
    return contrib;
  }
  function sendBossContribution(c, m = bossMonster) {
    if (!c?.player || !m?.boss) return;
    send(c, { type: 'bossContribution', netId: m.netId, contribution: contributionForClient(c, m) });
  }
  function notifyBossContribution(c, m = bossMonster) {
    if (!m?.boss) return;
    const recipients = new Set([c]);
    const party = c ? partyOf(c) : null;
    if (party) for (const id of party.members) { const o = clients.get(id); if (o?.player) recipients.add(o); }
    for (const o of recipients) if (o?.player) sendBossContribution(o, m);
    if (party && Date.now() - (party.lastContributionHudAt || 0) >= 500) {
      party.lastContributionHudAt = Date.now();
      sendParty(party);
    }
  }
  function partyPayload(party, viewer = null) {
    if (!party) return null;
    const bossAlive = bossMonster && Date.now() >= bossMonster.deadUntil && contributionTotalOf(bossMonster) > 0;
    return { id: party.id, leaderId: party.leaderId, target: party.target || null,
      members: [...party.members].map(id => {
        const member = clients.get(id), pub = publicPlayer(member);
        if (pub && viewer?.player && clientMapId(member) !== clientMapId(viewer)) { delete pub.x; delete pub.y; delete pub.petX; delete pub.petY; }
        if (pub && bossAlive) pub.contributionPct = contributionForClient(member, bossMonster).minePct;
        return pub;
      }).filter(Boolean) };
  }
  function sendParty(party) { if (!party) return; for (const id of party.members) { const viewer = clients.get(id); if (viewer) send(viewer, { type: 'party', party: partyPayload(party, viewer) }); } }
  function leaveParty(c, notify = true) {
    cancelPartyItemOffersFor(c, 'A PT mudou e o envio foi cancelado.');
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
  const accountRateBuckets = new Map();
  function rateAllowAccount(accountKey, key, limit, windowMs) {
    const now = Date.now(), id = accountKey + ':' + key;
    const bucket = accountRateBuckets.get(id);
    if (!bucket || bucket.resetAt <= now) { accountRateBuckets.set(id, { count: 1, resetAt: now + windowMs }); return true; }
    if (bucket.count >= limit) return false;
    bucket.count++; return true;
  }
  function storedChar(c) { return c.accountKey && c.slotIndex !== null ? store.accounts[c.accountKey]?.profile.characters[c.slotIndex] : null; }

  // ---------- Transferencia de item p/ aliado da PT ----------
  // Marcelo 2026-12-19: sem selo PT e sem regra de origem. Qualquer
  // item da mochila (drop solo, PT, comprado, antigo) pode ser enviado
  // para aliado da PT atual. O item fica com quem envia ate o
  // destinatario confirmar; no aceite tudo e revalidado e a
  // transferencia e atomica (tira de um, entra no outro, mesmo id;
  // split de stack ganha id proprio).
  const PARTY_ITEM_OFFER_TTL_MS = 30000;
  function partyItemRoom(char, item, quantity) {
    if (!char) return false;
    if (isVisualItem(item)) return true; // cosmetico nao ocupa capacidade fisica
    const rows = normalizeStackList((char.inventory || []).map(normalizeItem).filter(Boolean));
    const physical = physicalCount(rows);
    if (!item.stackable) return physical < INVENTORY_CAP;
    let room = Math.max(0, INVENTORY_CAP - physical) * stackCapOf(item);
    for (const ex of rows) if (ex.stackable && stackKeyOf(ex) === stackKeyOf(item)) room += Math.max(0, stackCapOf(item) - (ex.count || 1));
    return room >= quantity;
  }
  function validatePartyItemSend(sender, target, itemId) {
    const party = partyOf(sender);
    if (!party) return { ok: false, reason: 'Você não está em uma PT.' };
    if (!target || target.id === sender.id || !target.player || target.dead || target.ghostUntil || target.superseded)
      return { ok: false, reason: 'Destinatário não está online na PT.' };
    if (!party.members.has(target.id) || target.partyId !== party.id)
      return { ok: false, reason: 'Só dá para enviar para quem está na mesma PT agora.' };
    if (target.accountKey === sender.accountKey) return { ok: false, reason: 'Não dá para enviar para a própria conta.' };
    if (sender.dead || sender.ghostUntil || sender.superseded) return { ok: false, reason: 'Personagem indisponível para enviar.' };
    const senderChar = storedChar(sender), targetChar = storedChar(target);
    if (!senderChar || !targetChar) return { ok: false, reason: 'Personagem não encontrado.' };
    const index = (senderChar.inventory || []).findIndex(i => i.id === itemId);
    if (index < 0) return { ok: false, reason: 'Item não está na sua mochila.' };
    const item = senderChar.inventory[index];
    if (item.locked) return { ok: false, reason: 'Item travado. Destrave para enviar.' };
    const reg = store.items[item.id];
    if (reg && reg.owner !== sender.accountKey)
      return { ok: false, reason: 'Item não pertence a esta conta.' };
    delete item.ptDrop;
    const quantity = item.stackable ? (item.count || 1) : 1;
    if (!partyItemRoom(targetChar, item, quantity))
      return { ok: false, reason: 'Mochila de ' + target.player.name + ' sem espaço para esse item.' };
    return { ok: true, party, senderChar, targetChar, index, item, quantity };
  }
  function partyItemResultFor(offer, client, extra = {}) {
    const account = store.accounts[client.accountKey];
    return { type: 'partyItemResult', offerId: offer.id, requestId: offer.requestId || null,
      itemId: offer.itemId, itemLabel: offer.itemLabel, quantity: offer.quantity,
      fromName: offer.fromName, toName: offer.toName,
      profile: publicProfile(client.accountKey), revision: account?.revision || 0, ...extra };
  }
  function finishPartyItemOffer(offer, status, message, extraByClient = {}) {
    if (offer.status !== 'pending') return offer;
    offer.status = status; offer.finishedAt = Date.now(); offer.message = message;
    for (const id of [offer.fromId, offer.toId]) {
      const client = clients.get(id);
      if (client?.player) send(client, partyItemResultFor(offer, client,
        { ok: status === 'sent', status, message, ...(extraByClient[id] || {}) }));
    }
    return offer;
  }
  function cancelPartyItemOffersFor(c, message) {
    for (const offer of [...partyItemOffers.values()])
      if (offer.status === 'pending' && (offer.fromId === c.id || offer.toId === c.id))
        finishPartyItemOffer(offer, 'cancelled', message);
  }
  function createPartyItemOffer(sender, msg) {
    const requestId = typeof msg.requestId === 'string' && /^[A-Za-z0-9_.:-]{1,100}$/.test(msg.requestId) ? msg.requestId : null;
    if (requestId) {
      const dup = [...partyItemOffers.values()].find(o => o.fromId === sender.id && o.requestId === requestId);
      if (dup) { // clique duplo/retry: mesma oferta, sem prompt novo
        send(sender, partyItemResultFor(dup, sender, { ok: dup.status === 'sent', status: dup.status, duplicate: true,
          message: dup.status === 'pending' ? 'Envio aguardando confirmação de ' + dup.toName + '.' : dup.message }));
        return;
      }
    }
    const target = clients.get(String(msg.targetId || ''));
    const itemId = sanitizedItemId(msg.itemId || '');
    const v = validatePartyItemSend(sender, target, itemId);
    if (!v.ok) return send(sender, { type: 'partyItemResult', requestId, ok: false, status: 'rejected', message: v.reason });
    if ([...partyItemOffers.values()].some(o => o.status === 'pending' && o.itemId === itemId && o.fromAccountKey === sender.accountKey))
      return send(sender, { type: 'partyItemResult', requestId, ok: false, status: 'rejected', message: 'Esse item já tem um envio aguardando confirmação.' });
    const offer = { id: newId('ptitem'), requestId, status: 'pending',
      fromId: sender.id, toId: target.id, fromAccountKey: sender.accountKey, toAccountKey: target.accountKey,
      fromSlot: sender.slotIndex, toSlot: target.slotIndex, partyId: v.party.id,
      itemId, quantity: v.quantity, itemLabel: v.item.name, item: clone(v.item),
      fromName: sender.player.name, toName: target.player.name,
      createdAt: Date.now(), expiresAt: Date.now() + PARTY_ITEM_OFFER_TTL_MS };
    partyItemOffers.set(offer.id, offer);
    // ofertas velhas nao acumulam para sempre
    if (partyItemOffers.size > 500) for (const [id, o] of partyItemOffers) {
      if (partyItemOffers.size <= 500) break;
      if (o.status !== 'pending') partyItemOffers.delete(id);
    }
    send(target, { type: 'partyItemOffer', offerId: offer.id, fromId: sender.id, fromName: offer.fromName,
      item: clone(v.item), itemLabel: offer.itemLabel, quantity: offer.quantity, expiresAt: offer.expiresAt });
    send(sender, partyItemResultFor(offer, sender, { ok: false, status: 'pending',
      message: 'Envio aguardando confirmação de ' + offer.toName + '.' }));
  }
  function respondPartyItemOffer(target, msg) {
    const offer = partyItemOffers.get(String(msg.offerId || ''));
    if (!offer || offer.toId !== target.id)
      return send(target, { type: 'partyItemResult', offerId: msg.offerId || null, ok: false, status: 'rejected', message: 'Envio não encontrado.' });
    if (offer.status !== 'pending') { // aceite duplo nao duplica
      send(target, partyItemResultFor(offer, target, { ok: offer.status === 'sent', status: offer.status, duplicate: true, message: offer.message }));
      return;
    }
    if (offer.expiresAt < Date.now()) return finishPartyItemOffer(offer, 'expired', 'O envio expirou sem confirmação.');
    if (!msg.accept) return finishPartyItemOffer(offer, 'refused', offer.toName + ' recusou o envio.');
    const sender = clients.get(offer.fromId);
    if (!sender?.player || sender.accountKey !== offer.fromAccountKey || sender.slotIndex !== offer.fromSlot
      || target.accountKey !== offer.toAccountKey || target.slotIndex !== offer.toSlot)
      return finishPartyItemOffer(offer, 'cancelled', 'A PT mudou e o envio foi cancelado.');
    const v = validatePartyItemSend(sender, target, offer.itemId);
    if (!v.ok) return finishPartyItemOffer(offer, 'rejected', v.reason);
    if (v.quantity < offer.quantity)
      return finishPartyItemOffer(offer, 'rejected', 'A quantidade do item mudou. Envie de novo.');
    const fingerprint = it => JSON.stringify([it.kind, it.name, it.rarity, it.level, it.slot || null, it.classReq || null,
      it.damage || 0, it.defense || 0, it.hp || 0, it.mana || 0, it.main || 0, it.crit || 0, it.fortify || 0,
      it.sockets || [], it.extraStats || [], it.gem || null, it.gemLevel || null]);
    if (fingerprint(v.item) !== fingerprint(offer.item))
      return finishPartyItemOffer(offer, 'rejected', 'O item mudou depois da oferta. Envie de novo.');
    // Atomico: espaco ja provado; tira do remetente e entrega na
    // mochila do destinatario (nunca bau), sem passar por escrow.
    const quantity = offer.quantity;
    const delivered = clone(v.item); delivered.count = quantity;
    if (v.item.stackable && (v.item.count || 1) > quantity) {
      v.item.count -= quantity;
      delivered.id = newId('item'); // split: identidade propria
    } else v.senderChar.inventory.splice(v.index, 1);
    if (delivered.stackable) {
      let remaining = quantity, firstChunk = true;
      for (const ex of v.targetChar.inventory) {
        if (!remaining) break;
        if (ex.stackable && stackKeyOf(ex) === stackKeyOf(delivered) && (ex.count || 1) < stackCapOf(delivered)
          && (isMaterialKind(delivered) || !!ex.locked === !!delivered.locked)) {
          const add = Math.min(stackCapOf(delivered) - (ex.count || 1), remaining);
          if (isMaterialKind(delivered)) ex.locked = !!ex.locked || !!delivered.locked;
          ex.count = (ex.count || 1) + add; remaining -= add;
        }
      }
      while (remaining > 0) {
        const chunk = Math.min(stackCapOf(delivered), remaining);
        v.targetChar.inventory.push({ ...clone(delivered), id: firstChunk ? delivered.id : newId('item'), count: chunk });
        firstChunk = false; remaining -= chunk;
      }
    } else v.targetChar.inventory.push(delivered);
    v.targetChar.inventory = normalizeStackList(v.targetChar.inventory.map(normalizeItem).filter(Boolean));
    registerItem(target.accountKey, delivered, 'party-item-send', { transfer: true });
    // Guardas: snapshot velho do remetente nao ressuscita o enviado;
    // o do destinatario nao apaga o recebido.
    if (delivered.stackable) lowerLootGuardsForStack(sender.accountKey, delivered, quantity);
    else {
      const senderAccount = store.accounts[sender.accountKey];
      if (senderAccount) senderAccount.server.lootGuards = lootGuards(senderAccount).filter(g => g.itemId !== delivered.id);
    }
    const guard = recordDeliveryGuard(target.accountKey, target.slotIndex, delivered);
    bumpRevision(sender.accountKey, 'party-item-send', false);
    bumpRevision(target.accountKey, 'party-item-send', false);
    recomputeLedger(); saveSoon(true);
    finishPartyItemOffer(offer, 'sent', offer.fromName + ' enviou ' + offer.itemLabel + (quantity > 1 ? ' x' + quantity : '') + ' para ' + offer.toName + '.',
      { [sender.id]: { removedItemId: offer.itemId, removedQuantity: quantity },
        [target.id]: { lootGuardId: guard?.id || null, receivedItemId: delivered.id } });
    notifyProfile(sender.accountKey, 'party-item-send', sender);
    notifyProfile(target.accountKey, 'party-item-send', target);
  }

  // Amigos por personagem (Marcelo 16/12): codigo aleatorio unico de 7
  // digitos por personagem; adicionar pelo codigo cria amizade mutua e
  // persistente nos dois personagens. Codigo nao e segredo de conta.
  function ensureFriendCodes() {
    const used = new Set(); let changed = false;
    for (const account of Object.values(store.accounts)) for (const ch of account.profile?.characters || []) {
      if (!ch) continue;
      if (!/^\d{7}$/.test(String(ch.friendCode || '')) || used.has(ch.friendCode)) {
        let code; do { code = String(crypto.randomInt(0, 10000000)).padStart(7, '0'); } while (used.has(code));
        ch.friendCode = code; changed = true;
      }
      used.add(ch.friendCode);
      if (!Array.isArray(ch.friends)) { ch.friends = []; changed = true; }
    }
    return changed;
  }
  function findCharacterByFriendCode(code) {
    ensureFriendCodes();
    for (const [accountKey, account] of Object.entries(store.accounts)) {
      const slotIndex = (account.profile?.characters || []).findIndex(ch => ch && ch.friendCode === code);
      if (slotIndex >= 0) return { accountKey, slotIndex, char: account.profile.characters[slotIndex] };
    }
    return null;
  }
  function friendsStateFor(c) {
    ensureFriendCodes();
    const me = storedChar(c);
    if (!me) return { code: null, friends: [] };
    const friends = [];
    for (const ref of me.friends || []) {
      const other = store.accounts[ref.accountKey]?.profile?.characters?.[ref.slotIndex];
      if (!other) continue; // personagem apagado (permadeath) some da lista
      const onlineClient = [...clients.values()].find(o => o.accountKey === ref.accountKey && o.slotIndex === ref.slotIndex && o.player && !o.superseded);
      friends.push({ code: other.friendCode, name: other.name, classId: other.classId, level: other.level || 1,
        online: !!onlineClient, playerId: onlineClient?.id || null,
        inParty: !!onlineClient?.partyId, sameParty: !!onlineClient?.partyId && onlineClient.partyId === c.partyId, addedAt: ref.addedAt || null });
    }
    friends.sort((a,b)=>(b.online-a.online)||a.name.localeCompare(b.name));
    return { code: me.friendCode, name: me.name, friends, partyCap: PARTY_CAP };
  }
  const sendFriends = c => { if (c?.player) send(c, { type: 'friends', friends: friendsStateFor(c) }); };

  // Inspecionar outro personagem (Marcelo 2026-12-19): so personagem,
  // nome, nivel e equipamentos, igual ao print. Payload sanitizado do
  // servidor: item sem id real; nada de classe escrita, guild, status,
  // mochila, pocoes, conta, login, email, CPF, Glorys ou bau. classId
  // vai so para desenhar o sprite. Autorizacao: mesmo mapa, mesma PT
  // ou amizade do personagem que olha. Amigo offline abre pelo codigo
  // ja conhecido de quem olha.
  function inspectItemPublic(raw) {
    const item = normalizeItem(clone(raw));
    if (!item) return null;
    delete item.id; delete item.ptDrop;
    return item;
  }
  function inspectPayloadFor(viewer, accountKey, slotIndex, targetClient, relation) {
    const char = store.accounts[accountKey]?.profile?.characters?.[slotIndex];
    if (!char) return null;
    const equipment = {};
    for (const slot of EQUIPMENT_SLOTS) {
      const item = char.equipment?.[slot] ? inspectItemPublic(char.equipment[slot]) : null;
      if (item) equipment[slot] = item;
    }
    return {
      name: char.name, classId: char.classId, level: char.level || 1,
      equipment,
    };
  }
  function handleInspectPlayer(viewer, msg) {
    const requestId = clean(msg.requestId, 80) || null;
    const fail = message => send(viewer, { type: 'inspectPlayer', requestId, ok: false, closed: !!msg.refresh, message });
    const allowed = msg.refresh
      ? rateAllow(viewer, 'inspectRefresh', 40, 60000)
      : rateAllow(viewer, 'inspectPlayer', 30, 60000) && rateAllowAccount(viewer.accountKey, 'inspectPlayer', 30, 60000);
    if (!allowed) return fail('Inspeções demais. Espere um pouco.');
    const me = storedChar(viewer);
    if (!me) return fail('Personagem não encontrado.');
    const friendCode = String(msg.friendCode || '').replace(/\D/g, '');
    if (friendCode) {
      if (!/^\d{7}$/.test(friendCode)) return fail('Amigo não encontrado.');
      const found = findCharacterByFriendCode(friendCode);
      const isFriend = found && (me.friends || []).some(f => f.accountKey === found.accountKey && f.slotIndex === found.slotIndex);
      if (!found || !isFriend || found.accountKey === viewer.accountKey) return fail('Só dá para ver itens de quem está no mesmo mapa, na sua PT ou nos seus amigos.');
      const targetClient = [...clients.values()].find(o => o.accountKey === found.accountKey && o.slotIndex === found.slotIndex && o.player && !o.superseded && !o.ghostUntil) || null;
      const inspect = inspectPayloadFor(viewer, found.accountKey, found.slotIndex, targetClient, 'friend');
      if (!inspect) return fail('Personagem não encontrado.');
      return send(viewer, { type: 'inspectPlayer', requestId, ok: true, inspect });
    }
    const target = clients.get(String(msg.targetId || ''));
    if (!target?.player || target.superseded || target.ghostUntil || target.accountKey === viewer.accountKey)
      return fail('Jogador não está mais aqui.');
    const sameMap = clientMapId(target) === clientMapId(viewer);
    const sameParty = !!viewer.partyId && viewer.partyId === target.partyId;
    const isFriend = (me.friends || []).some(f => f.accountKey === target.accountKey && f.slotIndex === target.slotIndex);
    if (!sameMap && !sameParty && !isFriend)
      return fail('Só dá para ver itens de quem está no mesmo mapa, na sua PT ou nos seus amigos.');
    const inspect = inspectPayloadFor(viewer, target.accountKey, target.slotIndex, target,
      sameParty ? 'party' : isFriend ? 'friend' : 'map');
    if (!inspect) return fail('Personagem não encontrado.');
    return send(viewer, { type: 'inspectPlayer', requestId, ok: true, inspect });
  }
  function notifyFriendsOf(c) {
    const me = storedChar(c); if (!me) return;
    for (const ref of me.friends || []) for (const o of clients.values())
      if (o.accountKey === ref.accountKey && o.slotIndex === ref.slotIndex && o.player && !o.superseded) sendFriends(o);
  }
  function persistLiveChar(c) {
    // Clone substituido nao grava por cima da sessao nova. Fantasma em
    // combate substituido ainda grava no fim do fantasma (HP/posicao da
    // vulnerabilidade nao podem sumir), mas nao no tick periodico.
    if (c.superseded && !c.ghostUntil) return;
    const char = storedChar(c); if (!char || !c.player) return;
    char.hp = Math.max(1, Math.round(c.player.hp));
    char.mana = Math.round(c.player.mana);
    char.x = Math.round(c.player.x); char.y = Math.round(c.player.y);
    const now = Date.now();
    if (c.sessionStartedAt) { const credited = Math.max(0, Math.floor((now - c.sessionStartedAt) / 1000)); char.playSeconds = (char.playSeconds || 0) + credited; c.sessionStartedAt += credited * 1000; }
  }
  function bumpRevisionLight(accountKey, reason) {
    const account = store.accounts[accountKey]; if (!account) return;
    account.revision = (account.revision || 0) + 1;
    account.updatedAt = Date.now();
    syncSummaries(accountKey, true);
    for (const c of clients.values()) if (c.accountKey === accountKey) send(c, { type: 'profileSaved', buildId: BUILD_ID, revision: account.revision, reason }) // light: sem perfil, cliente nao avanca revisao;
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
    if (Math.abs(p.x - CITY_CENTER.x) > 1400 || Math.abs(p.y - CITY_CENTER.y) > 1400) return;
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
  function collideAllSolids(c) {
    const p = c.player, startX = p.x, startY = p.y;
    collideDecorSolids(c); collideCitySolids(c);
    // Arvore/pedra na margem: push nao pode prender nem jogar na agua.
    if (!isWalkable(p.x, p.y, 8)) {
      if (isWalkable(p.x, startY, 8)) p.y = startY;
      else if (isWalkable(startX, p.y, 8)) p.x = startX;
      else { p.x = startX; p.y = startY; }
    }
  }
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
          if (damagePlayer(c, m.damage * 0.75, m.name + ' (contato no dash)', m.level, { category: m.category, boss: m.boss, monsterNetId: m.netId })) break;
          if (!c.player || inCity(c.player)) break;
        }
      } else {
        const dexSpeed = moveSpeedForDex(c.player.attrs?.destreza) * (cursor < (c.slowUntil || 0) && cursor >= (c.petSlowImmuneUntil || 0) ? 0.45 : 1); // lentidao de skill em duelo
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
  // ===== Pet autoritativo: HUD, modos Ataque/Protecao, skill e taunt =====
  // Marcelo 2026-12-18: Ataque e simples, mob no range o pet vai e ataca.
  // Protecao volta para perto do dono; mob atacando o dono, o pet
  // intercepta com taunt/aggro, ataca e tenta matar mesmo com dono AFK.
  // HP, mana, posicao, alvo, cooldown e dano sao do servidor. O navegador
  // so manda intencao de modo/skill; snapshot nao forja vital do pet.
  function petStateFor(c) {
    if (!c?.player) return null;
    const p = c.player, now = Date.now();
    return { type: 'petState', petType: p.petType || null, mode: p.petMode || 'attack',
      level: p.petLevel || 1, hp: Math.max(0, Math.round(p.petHp || 0)), maxHp: p.petMaxHp || 0,
      mana: Math.max(0, Math.round(p.petMana || 0)), maxMana: p.petMaxMana || 0,
      x: Math.round(p.petX ?? p.x), y: Math.round(p.petY ?? p.y), facing: round3(p.petFacing || 0),
      vx: Math.round(p.petVx || 0), vy: Math.round(p.petVy || 0), teleportSeq: c.petTeleportSeq || 0,
      moving: !!p.petMoving, attacking: !!p.petAttacking, down: !!p.petDown,
      downRemainingMs: Math.max(0, Math.round((c.petDownUntil || 0) - now)),
      skill: petSkillFor(p.petType), skillDamageRatio: petSkillFor(p.petType).kind === 'damage' ? petSkillFor(p.petType).value : PET_SKILL_DAMAGE_RATIO, skillMana: petSkillManaCost(petSkillFor(p.petType)),
      skillCooldownMs: petSkillFor(p.petType).cooldownMs, ownerSpeedBonus: petSpeedBonusActive(p), ownerSpeedRemainingMs: 0, ownerDropRemainingMs: Math.max(0, Math.round((p.petDropUntil || 0) - now)), ownerDodgeRemainingMs: Math.max(0, Math.round((c.petDodgeUntil || 0) - now)), ownerShieldRemainingMs: Math.max(0, Math.round((c.petShieldUntil || 0) - now)), ownerShieldAmount: Math.max(0, Math.round(c.petShieldAmount || 0)), ownerCritRemainingMs: Math.max(0, Math.round((c.petCritUntil || 0) - now)), ownerFreeSkill: !!c.petFreeSkill, ownerSlowImmuneRemainingMs: Math.max(0, Math.round((c.petSlowImmuneUntil || 0) - now)), ownerReflectRemainingMs: Math.max(0, Math.round((c.petReflectUntil || 0) - now)),
      skillReadyInMs: Math.max(0, Math.round((c.petSkillReadyAt || 0) - now)),
      targetNetId: c.petTargetNetId || null, serverTime: now };
  }
  function sendPetState(c, force = false) {
    if (!c?.player || c.superseded) return;
    const state = petStateFor(c), now = Date.now();
    // Posicao entra na assinatura e pet andando manda a cada tick (100ms):
    // antes 200ms-1s fazia o cliente perseguir ponto velho e voltar.
    const sig = [state.petType, state.mode, state.level, state.hp, state.maxHp, state.mana, state.maxMana,
      state.x, state.y, state.moving ? 1 : 0, state.teleportSeq,
      state.down ? 1 : 0, Math.ceil(state.skillReadyInMs / 250), state.targetNetId].join(':');
    if (!force && now - (c.lastPetStateAt || 0) < (state.moving ? 90 : 200)) return;
    if (!force && sig === c.lastPetStateSig && now - (c.lastPetStateAt || 0) < 1000) return;
    c.lastPetStateSig = sig; c.lastPetStateAt = now;
    send(c, state);
  }
  function ensurePetRuntime(c, now = Date.now()) {
    if (!c?.player) return null;
    const account = store.accounts[c.accountKey];
    if (!account) return null;
    // Caminho quente (tick/move): nao normalizar inventario inteiro a cada
    // frame. Snapshot/acoes ja normalizam; aqui so corrige forma invalida.
    if (!isObj(account.server.pets) || !isObj(account.server.pets.progress) || !isObj(account.server.pets.unlocked)
      || (account.server.pets.active && !account.server.pets.unlocked[account.server.pets.active]))
      account.server.pets = normalizePets(account.server.pets);
    const pets = account.server.pets, active = pets.active || null, p = c.player;
    pets.mode = normalizePetMode(pets.mode);
    if (!isObj(pets.vitals)) pets.vitals = {};
    c.petSkillReadyAt = Math.max(c.petSkillReadyAt || 0, pets.skillReadyAt || 0);
    if (!active) {
      if (p.petType) pets.vitals[p.petType] = { hp: Math.max(0, p.petHp || 0), mana: Math.max(0, p.petMana || 0), at: now };
      Object.assign(p, { petType: null, petX: p.x, petY: p.y, petFacing: p.facing, petMoving: false,
        petAttacking: false, petMode: normalizePetMode(pets.mode), petLevel: 1, petHp: 0, petMaxHp: 0,
        petMana: 0, petMaxMana: 0, petDown: false });
      c.petTargetNetId = null; c.petProtectNetId = null;
      return null;
    }
    const prog = pets.progress[active], derivedPet = petDerivedAttrs(active, prog, effectiveUnlockedMap());
    const vitals = petVitalsDerived(active, prog, p.maxHp || 500, p.maxMana || 100);
    const changedPet = p.petType !== active;
    if (changedPet || !Number.isFinite(p.petX) || !Number.isFinite(p.petY)) {
      p.petX = p.x - 54; p.petY = p.y + 34; p.petFacing = p.facing || 0;
      p.petVx = 0; p.petVy = 0; p.petMoving = false; c.petSettled = true; c.petTeleportSeq = (c.petTeleportSeq || 0) + 1;
      if (p.petType && p.petType !== active)
        pets.vitals[p.petType] = { hp: Math.max(0, p.petHp || 0), mana: Math.max(0, p.petMana || 0), at: now };
      const savedDown = isObj(pets.down) ? pets.down[active] : null;
      const savedVitals = isObj(pets.vitals[active]) ? pets.vitals[active] : null;
      const restSeconds = savedVitals?.at ? Math.max(0, (now - savedVitals.at) / 1000) : 0;
      p.petHp = savedDown?.until > now ? 0 : savedVitals
        ? clamp((Number(savedVitals.hp) || 0) + vitals.maxHp * .025 * restSeconds, 0, vitals.maxHp)
        : vitals.maxHp;
      p.petMana = savedVitals
        ? clamp((Number(savedVitals.mana) || 0) + 9 * restSeconds, 0, vitals.maxMana)
        : vitals.maxMana;
      p.petDown = savedDown?.until > now;
      c.petDownAt = p.petDown ? (savedDown.at || now) : 0;
      c.petDownUntil = p.petDown ? savedDown.until : 0;
      c.petReadyAt = Math.min(c.petReadyAt || 0, now + 350);
      c.petSkillReadyAt = Math.max(c.petSkillReadyAt || 0, pets.skillReadyAt || 0);
      c.petTargetNetId = null; c.petProtectNetId = null;
    }
    p.petType = active; p.petMode = normalizePetMode(pets.mode); p.petLevel = derivedPet.level;
    p.petMaxHp = vitals.maxHp; p.petMaxMana = vitals.maxMana;
    p.petHp = clamp(Number.isFinite(p.petHp) ? p.petHp : vitals.maxHp, 0, vitals.maxHp);
    p.petMana = clamp(Number.isFinite(p.petMana) ? p.petMana : vitals.maxMana, 0, vitals.maxMana);
    // Marcelo 2026-12-18: pet morto revive em 5min no mapa, ou em 1min
    // se o dono voltar para a Cidade Central (prazo conta da queda).
    if (!isObj(pets.down)) pets.down = {};
    if (!p.petDown && pets.down[active]?.until > now) { p.petDown = true; p.petHp = 0; c.petDownAt = pets.down[active].at || now; c.petDownUntil = pets.down[active].until; }
    if (p.petDown && inCity(p) && c.petDownAt) {
      c.petDownUntil = Math.min(c.petDownUntil || Infinity, c.petDownAt + PET_DOWN_CITY_MS);
      pets.down[active] = { at: c.petDownAt, until: c.petDownUntil };
    }
    if (now < (c.petDownUntil || 0)) { p.petHp = 0; p.petDown = true; }
    else if (p.petDown || p.petHp <= 0) {
      // Pet caido volta sozinho ao lado do dono com metade do HP. Nao e
      // permadeath do pet e nao apaga nivel, atributos nem inventario.
      p.petDown = false; c.petDownUntil = 0; c.petDownAt = 0; if (isObj(pets.down)) delete pets.down[active];
      p.petHp = Math.max(1, Math.round(vitals.maxHp * .5));
      p.petMana = Math.max(p.petMana || 0, PET_SKILL_MANA);
      p.petX = p.x - 54; p.petY = p.y + 34; p.petVx = 0; p.petVy = 0; p.petMoving = false;
      c.petSettled = true; c.petTeleportSeq = (c.petTeleportSeq || 0) + 1;
      send(c, { type: 'info', message: 'Seu pet voltou para o seu lado.' });
    }
    pets.vitals[active] = { hp: Math.max(0, p.petHp || 0), mana: Math.max(0, p.petMana || 0), at: now };
    return { pets, active, prog, derivedPet, vitals };
  }
  function clearPetTaunt(c, exceptNetId = null) {
    for (const m of monsters.values()) {
      if (m.petTauntOwnerId !== c.id || m.netId === exceptNetId) continue;
      m.petTauntOwnerId = null; m.petTauntUntil = 0;
      if (m.pendingAttack?.targetPet && m.pendingAttack.targetId === c.id) m.pendingAttack = null;
    }
  }
  function damagePet(c, rawAmount, source, sourceLevel = null, opts = {}) {
    const runtime = ensurePetRuntime(c);
    if (!runtime || c.player.petDown || inCity(c.player)) return false;
    const p = c.player, now = Date.now();
    let amount = Math.max(0, rawAmount);
    if (sourceLevel !== null)
      amount *= monsterCombatModifiers(opts.category, sourceLevel, runtime.derivedPet.level).damageTaken;
    amount = petDamageAfterDefense(amount, runtime.derivedPet);
    p.petHp = Math.max(0, p.petHp - amount);
    if (!isObj(runtime.pets.vitals)) runtime.pets.vitals = {};
    runtime.pets.vitals[runtime.active] = { hp: p.petHp, mana: Math.max(0, p.petMana || 0), at: now };
    c.lastCombatAt = now;
    sendNearby(p.petX, p.petY, { type: 'petDamage', ownerId: c.id, petType: p.petType,
      x: Math.round(p.petX), y: Math.round(p.petY), damage: Math.round(amount), source,
      hp: Math.round(p.petHp), maxHp: p.petMaxHp }, 2600);
    if (p.petHp <= 0) {
      p.petDown = true; p.petMoving = false; p.petAttacking = false;
      c.petDownAt = now;
      c.petDownUntil = now + PET_DOWN_MS;
      if (!isObj(runtime.pets.down)) runtime.pets.down = {};
      runtime.pets.down[runtime.active] = { at: now, until: c.petDownUntil };
      saveSoon(true);
      c.petTargetNetId = null; c.petProtectNetId = null;
      clearPetTaunt(c);
      for (const m of monsters.values())
        if (m.petAggroOwnerId === c.id) { m.petAggroOwnerId = null; m.petAggroUntil = 0; }
      send(c, { type: 'info', message: 'Seu pet caiu. Ele revive em 5 minutos, ou em 1 minuto se você voltar para a Cidade Central.' });
    }
    sendPetState(c, true);
    broadcastState(c, true);
    return p.petDown;
  }
  function petMonsterValid(c, m, rangeFromOwner = PET_ATTACK_RANGE) {
    if (!c?.player || !m || Date.now() < m.deadUntil || m.state === 'return') return false;
    if (clientMapId(c) !== monsterMapId(m) || inCity(c.player)) return false;
    if (m.boss ? !inDome(c.player) : inDome(c.player)) return false;
    if (m.boss && domeGate(c, m)) return false;
    return Math.hypot(m.x - c.player.x, m.y - c.player.y) <= rangeFromOwner + (m.radius || 0);
  }
  function petAttackMonster(c, m, { skill = false } = {}) {
    const runtime = ensurePetRuntime(c), now = Date.now();
    if (!runtime || c.player.petDown || c.player.petMode === 'passive' || !petMonsterValid(c, m, PET_PROTECT_RANGE + 320)) return false;
    const p = c.player, ranged = petIsRanged(runtime.active);
    const dist = Math.hypot(m.x - p.petX, m.y - p.petY);
    const range = skill ? 430 : ranged ? 340 : 96;
    if (dist > range + (m.radius || 0)) return false;
    if (skill) {
      const manaCost = petSkillManaCost(petSkillFor(runtime.active));
      if (now < (c.petSkillReadyAt || 0) || p.petMana < manaCost) return false;
      p.petMana -= manaCost;
      c.petSkillReadyAt = now + petSkillFor(runtime.active).cooldownMs;
      runtime.pets.skillReadyAt = c.petSkillReadyAt;
      if (!isObj(runtime.pets.vitals)) runtime.pets.vitals = {};
      runtime.pets.vitals[runtime.active] = { hp: Math.max(0, p.petHp || 0), mana: Math.max(0, p.petMana || 0), at: now };
      saveSoon(true); // cooldown/mana da skill nao voltam em crash/deploy
    } else {
      if (now < (c.petReadyAt || 0)) return false;
      c.petReadyAt = now + runtime.derivedPet.attackCooldown * 1000;
    }
    p.petFacing = Math.atan2(m.y - p.petY, m.x - p.petX);
    p.petAttacking = true; c.petAttackAnimUntil = now + 360;
    c.petTargetNetId = m.netId;
    sendNearby(p.petX, p.petY, { type: 'petAttack', ownerId: c.id, petType: p.petType, skill,
      ranged, x: Math.round(p.petX), y: Math.round(p.petY), tx: Math.round(m.x), ty: Math.round(m.y),
      netId: m.netId }, 2600);
    if (ranged) {
      // Pet ranged online era hitscan instantaneo atras do visual: agora
      // e projetil autoritativo igual ao solo e para no primeiro corpo.
      const a = Math.atan2(m.y - p.petY, m.x - p.petX), speed = skill ? 620 : 520;
      spawnServerProjectile({ kind: 'pet', owner: c, petSkill: skill,
        mult: skill ? petSkillFor(runtime.active).value : 1, r: skill ? 8 : 6,
        mapId: clientMapId(c), x: p.petX, y: p.petY - 14,
        vx: Math.cos(a) * speed, vy: Math.sin(a) * speed, life: 1.05 });
    } else {
      applyMonsterDamage(c, m, { pet: true, petSkill: skill, mult: skill ? petSkillFor(runtime.active).value : 1 });
    }
    sendPetState(c, true);
    return true;
  }
  function castPetSkill(c, target = null) {
    const runtime = ensurePetRuntime(c), now = Date.now();
    if (!runtime || c.player.petDown || c.player.petMode === 'passive' || inCity(c.player)) return false;
    const p = c.player, skill = petSkillFor(runtime.active);
    if (skill.kind === 'speed') return false; // Passo da Matilha e passiva permanente, sem cast/mana/cooldown
    if (now < (c.petSkillReadyAt || 0) || p.petMana < petSkillManaCost(skill)) return false;
    if (skill.kind === 'damage') return !!target && petAttackMonster(c, target, { skill: true });
    const d = derived(storedChar(c) || p, effectiveUnlockedMap());
    let amount = 0, durationMs = skill.durationMs || 0, effectTarget = null;
    if (skill.kind === 'root' || skill.kind === 'mark' || skill.kind === 'venom') {
      if (!target || !petMonsterValid(c, target, PET_PROTECT_RANGE + 320)) return false;
      if (Math.hypot(target.x - p.petX, target.y - p.petY) > 430 + (target.radius || 0)) return false;
      durationMs = skill.kind === 'root' ? applyPetRoot(target, now, skill.durationMs) : skill.kind === 'mark' ? applyPetMark(target, now, skill.durationMs) : applyPetVenom(target, now, skill.durationMs);
      if (!durationMs) return false;
      effectTarget = target; amount = skill.value;
      if (!target.targetId) target.targetId = c.id;
      if (!target.boss && (!target.petAggroOwnerId || target.petAggroOwnerId === c.id)) {
        target.petAggroOwnerId = c.id; target.petAggroUntil = now + 8000;
      }
      target.state = 'chase'; target.wanderTarget = null; target.wanderMoving = false;
      if (skill.kind === 'root' && target.pendingAttack) {
        target.pendingAttack = null;
        target.nextAttackAt = Math.max(target.nextAttackAt || 0, now + MONSTER_AUTO_ATTACK_CANCEL_DELAY_MS);
        sendNearby(target.x, target.y, { type: 'monsterTelegraphCancel', netId: target.netId, reason: 'root' }, 2600);
      }
      sendMonsterSync(target);
    }
    else if (skill.kind === 'hp') { const ownerMaxHp = effectiveMaxHp(c, storedChar(c) || p); amount = Math.min(ownerMaxHp - p.hp, Math.round(ownerMaxHp * skill.value)); if (amount <= 0) return false; p.hp += amount; }
    else if (skill.kind === 'mana') { amount = Math.min(d.maxMana - p.mana, Math.round(d.maxMana * skill.value)); if (amount <= 0) return false; p.mana += amount; }
    else if (skill.kind === 'drop') { p.petDropUntil = now + skill.durationMs; const char = storedChar(c); if (char) char.petDropUntil = p.petDropUntil; amount = skill.value; }
    else if (skill.kind === 'dodge') { c.petDodgeUntil = now + skill.durationMs; amount = skill.value; }
    else if (skill.kind === 'shield') {
      amount = Math.round((p.maxHp || d.maxHp) * skill.value);
      c.petShieldAmount = Math.max(now < (c.petShieldUntil || 0) ? (c.petShieldAmount || 0) : 0, amount);
      c.petShieldUntil = now + skill.durationMs;
    }
    else if (skill.kind === 'crit') { c.petCritUntil = now + skill.durationMs; amount = skill.value; }
    else if (skill.kind === 'freeSkill') { if (c.petFreeSkill) return false; c.petFreeSkill = true; amount = 1; }
    else if (skill.kind === 'cleanse') { c.slowUntil = 0; c.petSlowImmuneUntil = now + skill.durationMs; amount = 1; }
    else if (skill.kind === 'reflect') { c.petReflectUntil = now + skill.durationMs; amount = skill.value; }
    else if (skill.kind === 'taunt') {
      let taunted = 0;
      for (const m of monsters.values()) {
        if (m.boss || now < m.deadUntil || m.state === 'return' || clientMapId(c) !== monsterMapId(m)) continue;
        if (inDome(c.player) || Math.hypot(p.x - m.homeX, p.y - m.homeY) > MONSTER_CHASE_HOME_RANGE || Math.hypot(m.x - p.petX, m.y - p.petY) > 420 + (m.radius || 0)) continue;
        const effectiveMs = m.category === 'boss' ? Math.round(skill.durationMs / 2) : skill.durationMs;
        m.petSkillTauntOwnerId = c.id; m.petSkillTauntUntil = Math.max(m.petSkillTauntUntil || 0, now + effectiveMs);
        m.targetId = c.id; m.state = 'chase'; m.wanderTarget = null; m.wanderMoving = false;
        if (m.pendingAttack) { m.pendingAttack.targetId = c.id; m.pendingAttack.targetPet = true; m.pendingAttack.x = p.petX; m.pendingAttack.y = p.petY; m.pendingAttack.faceAngle = Math.atan2(p.petY - m.y, p.petX - m.x); }
        sendMonsterSync(m); taunted++;
      }
      if (!taunted) return false;
      amount = taunted; durationMs = skill.durationMs;
    }
    else return false;
    p.petMana -= petSkillManaCost(skill); c.petSkillReadyAt = now + skill.cooldownMs;
    runtime.pets.skillReadyAt = c.petSkillReadyAt;
    if (!isObj(runtime.pets.vitals)) runtime.pets.vitals = {};
    runtime.pets.vitals[runtime.active] = { hp: Math.max(0, p.petHp || 0), mana: Math.max(0, p.petMana || 0), at: now };
    saveSoon(true); // cooldown/mana da skill nao voltam em crash/deploy
    const tx = effectTarget ? effectTarget.x : skill.kind === 'taunt' ? p.petX : p.x, ty = effectTarget ? effectTarget.y : skill.kind === 'taunt' ? p.petY : p.y;
    p.petFacing = Math.atan2(ty - p.petY, tx - p.petX); p.petAttacking = true; c.petAttackAnimUntil = now + 420;
    sendNearby(p.petX, p.petY, { type: 'petSkill', ownerId: c.id, petType: p.petType, skillKind: skill.kind, skillName: skill.name,
      amount, durationMs, targetNetId: effectTarget?.netId || null,
      x: Math.round(p.petX), y: Math.round(p.petY), tx: Math.round(tx), ty: Math.round(ty) }, 2600);
    sendPetState(c, true); broadcastState(c, true);
    return true;
  }
  function tickPet(c, dt, now = Date.now()) {
    const petTypeBefore = c.player?.petType || null;
    const runtime = ensurePetRuntime(c, now);
    // Pet ativou/trocou/recolheu com dono parado: sem isto o tick so
    // transmitia quando o pet se mexia e quem ja estava no mapa nunca via.
    if ((c.player?.petType || null) !== petTypeBefore) broadcastState(c, true);
    if (!runtime) { sendPetState(c); return; }
    const p = c.player;
    p.petAttacking = now < (c.petAttackAnimUntil || 0);
    if (p.petDown) {
      // Caido fica onde caiu (arrastar com o dono era rubber-band no
      // cliente); so acompanha se o dono teleportar para longe.
      p.petMoving = false; p.petAttacking = false; p.petVx = 0; p.petVy = 0;
      if (Math.hypot(p.x - p.petX, p.y - p.petY) > 980) {
        p.petX = p.x - 54; p.petY = p.y + 34; c.petTeleportSeq = (c.petTeleportSeq || 0) + 1;
      }
      c.petOwnerPrev = { x: p.x, y: p.y, map: clientMapId(c) };
      sendPetState(c);
      return;
    }
    // Teleporte do dono (portal, respawn, troca de mapa): pet nasce ao
    // lado com teleportSeq, cliente encaixa sem perseguir o mapa inteiro.
    const ownerPrev = c.petOwnerPrev, mapNow = clientMapId(c);
    if (ownerPrev && (ownerPrev.map !== mapNow || Math.hypot(p.x - ownerPrev.x, p.y - ownerPrev.y) > 300)) {
      p.petX = p.x - 54; p.petY = p.y + 34; p.petVx = 0; p.petVy = 0; p.petMoving = false;
      c.petSettled = true; c.petTeleportSeq = (c.petTeleportSeq || 0) + 1;
      c.petTargetNetId = null; c.petProtectNetId = null; clearPetTaunt(c);
    }
    c.petOwnerPrev = { x: p.x, y: p.y, map: mapNow };
    // Regen autoritativo: mana sempre volta para a skill nao travar o AFK;
    // HP volta devagar em combate e mais rapido fora dele/na cidade.
    const outCombat = now - (c.lastCombatAt || 0) > 7000 || inCity(p);
    p.petMana = Math.min(p.petMaxMana, p.petMana + (outCombat ? 9 : 4.5) * dt);
    p.petHp = Math.min(p.petMaxHp, p.petHp + p.petMaxHp * (outCombat ? .025 : .004) * dt);
    let target = null;
    if (!inCity(p) && p.petMode === 'attack') {
      // Simples como Marcelo pediu: mob vivo no range do dono, pet vai.
      // Gruda no alvo atual (trocar para o mais perto a cada tick fazia
      // o pet pingar entre dois mobs).
      const current = c.petTargetNetId ? monsters.get(c.petTargetNetId) : null;
      if (current && petMonsterValid(c, current, PET_ATTACK_RANGE + 140)) target = current;
      let bestD2 = Infinity;
      for (const m of monsters.values()) {
        if (!petMonsterValid(c, m, PET_ATTACK_RANGE)) continue;
        const dx = m.x - p.x, dy = m.y - p.y, d2 = dx * dx + dy * dy;
        if (d2 < bestD2) { bestD2 = d2; if (!target) target = m; }
      }
      clearPetTaunt(c);
    } else if (!inCity(p) && p.petMode === 'protect') {
      const current = c.petProtectNetId ? monsters.get(c.petProtectNetId) : null;
      if (current && petMonsterValid(c, current, PET_PROTECT_RANGE + 420)
        && (current.targetId === c.id || current.petTauntOwnerId === c.id
          || c.lastAttackerNetId === current.netId)) target = current;
      if (!target) {
        let bestScore = -Infinity;
        for (const m of monsters.values()) {
          if (!petMonsterValid(c, m, PET_PROTECT_RANGE)) continue;
          const attackingOwner = m.targetId === c.id || m.pendingAttack?.targetId === c.id
            || (c.lastAttackerNetId === m.netId && now - (c.lastAttackerAt || 0) < 8000);
          if (!attackingOwner) continue;
          const score = (m.pendingAttack?.targetId === c.id ? 100000 : 0)
            - Math.hypot(m.x - p.x, m.y - p.y);
          if (score > bestScore) { bestScore = score; target = m; }
        }
      }
      if (target) {
        c.petProtectNetId = target.netId;
        // Taunt de verdade: o tick do mob passa a mirar a posicao do pet.
        // Chefe do Mapa fica fora para nao quebrar a raid do Kaito.
        if (!target.boss) {
          target.petTauntOwnerId = c.id;
          target.petTauntUntil = now + 4000;
          target.targetId = c.id;
          if (target.state !== 'return') target.state = 'chase';
          if (target.pendingAttack && target.pendingAttack.targetId === c.id)
            target.pendingAttack.targetPet = true;
        }
        clearPetTaunt(c, target.netId);
      } else {
        c.petProtectNetId = null;
        clearPetTaunt(c);
      }
    } else clearPetTaunt(c);
    c.petTargetNetId = target?.netId || null;
    const dest = petFollowDest(p, { x: p.petX, y: p.petY }, target, target ? petIsRanged(runtime.active) : false);
    if (target) p.petFacing = Math.atan2(target.y - p.petY, target.x - p.petX);
    if (Math.hypot(p.x - p.petX, p.y - p.petY) > 980) {
      p.petX = p.x - 54; p.petY = p.y + 34; p.petVx = 0; p.petVy = 0; p.petMoving = false;
      c.petSettled = true; c.petTeleportSeq = (c.petTeleportSeq || 0) + 1;
    } else {
      const distOwner = Math.hypot(p.x - p.petX, p.y - p.petY);
      let maxSpeed = (target ? 520 : 470) * runtime.derivedPet.moveMult;
      // Catch-up no dash/fuga sem estilingue: rapido longe, chegada
      // proporcional perto (petMovementStep nunca passa do destino).
      if (distOwner > 260) maxSpeed = Math.max(maxSpeed, Math.min(980, distOwner * 2.2));
      if (p.dashing) maxSpeed = Math.max(maxSpeed, 860);
      const wasMoving = !!p.petMoving;
      const step = petMovementStep({ x: p.petX, y: p.petY }, dest, dt,
        { target: !!target, settled: !!c.petSettled, maxSpeed });
      p.petX = step.x; p.petY = step.y; p.petVx = step.vx; p.petVy = step.vy;
      p.petMoving = step.moving; c.petSettled = step.settled;
      if (step.moving && !target) p.petFacing = Math.atan2(dest.y - step.y, dest.x - step.x);
      // Remotos: pet andando com dono parado tambem sai no playerState
      // (antes so presenca de 1Hz, salto na tela dos outros).
      if (step.moving || wasMoving) broadcastState(c);
    }
    const skill = petSkillFor(runtime.active), ownerDerived = derived(storedChar(c) || p, effectiveUnlockedMap());
    const supportWanted = !inCity(p) && p.petMode !== 'passive' && (
      (skill.kind === 'hp' && p.hp < (p.maxHp || ownerDerived.maxHp)) ||
      (skill.kind === 'mana' && p.mana < ownerDerived.maxMana) ||
      (skill.kind === 'drop' && !!target && now >= (p.petDropUntil || 0)) ||
      (skill.kind === 'dodge' && !!target && now >= (c.petDodgeUntil || 0)) ||
      (skill.kind === 'shield' && !!target && (now >= (c.petShieldUntil || 0) || !(c.petShieldAmount > 0))) ||
      (skill.kind === 'root' && !!target && !target.boss && now >= (target.petRootUntil || 0)) ||
      (skill.kind === 'mark' && !!target && now >= (target.petMarkUntil || 0)) ||
      (skill.kind === 'venom' && !!target && !target.boss && now >= (target.petVenomUntil || 0)) ||
      (skill.kind === 'crit' && !!target && now >= (c.petCritUntil || 0)) ||
      (skill.kind === 'freeSkill' && !!target && !c.petFreeSkill) ||
      (skill.kind === 'cleanse' && now < (c.slowUntil || 0) && now >= (c.petSlowImmuneUntil || 0)) ||
      (skill.kind === 'reflect' && !!target && now >= (c.petReflectUntil || 0)) ||
      (skill.kind === 'taunt' && !!target && now >= (target.petSkillTauntUntil || 0)));
    if (supportWanted) castPetSkill(c, target); // skill de suporte automatica
    if (target) {
      // Marcelo 2026-12-19: TODOS os pets dao AA, independente da skill.
      const skillDist = Math.hypot(target.x - p.petX, target.y - p.petY);
      if (skill.kind === 'damage' && now >= (c.petSkillReadyAt || 0) && p.petMana >= petSkillManaCost(skill)
        && skillDist <= 430 + (target.radius || 0)) petAttackMonster(c, target, { skill: true });
      petAttackMonster(c, target); // AA sempre, cooldown proprio
    }
    sendPetState(c);
  }
  function applyPetState(c, msg = {}) {
    // Compatibilidade com move/join antigos: petType/coordenada/animacao
    // do navegador sao ignorados. Quem manda e o runtime do servidor.
    ensurePetRuntime(c);
  }
  function handlePetCommand(c, msg) {
    if (!c?.player || c.dead || c.superseded) return;
    if (!rateAllow(c, 'petCommand', 30, 10000)) return;
    const runtime = ensurePetRuntime(c);
    if (!runtime) return send(c, { type: 'error', message: 'Sem pet ativo desbloqueado.' });
    if (msg.command === 'mode') {
      const mode = normalizePetMode(msg.mode);
      runtime.pets.mode = mode;
      c.player.petMode = mode;
      if (mode === 'protect') c.petProtectNetId = null;
      else { clearPetTaunt(c); c.petProtectNetId = null; }
      if (mode === 'passive') { c.petTargetNetId = null; c.player.petAttacking = false;
        for (const m of monsters.values()) if (m.petAggroOwnerId === c.id) { m.petAggroUntil = 0; m.petAggroOwnerId = null; } }
      saveSoon(true);
      sendPetState(c, true);
      broadcastState(c, true);
      return;
    }
    if (msg.command === 'skill') {
      const target = (c.petTargetNetId && monsters.get(c.petTargetNetId))
        || (c.petProtectNetId && monsters.get(c.petProtectNetId)) || null;
      if (!castPetSkill(c, target))
        send(c, { type: 'error', message: c.player.petMana < petSkillManaCost(petSkillFor(c.player.petType))
          ? 'Mana do pet insuficiente para a skill.'
          : Date.now() < (c.petSkillReadyAt || 0) ? 'Skill do pet em cooldown.' : petSkillFor(runtime.active).kind === 'damage' ? 'Pet sem alvo no alcance da skill.' : 'Skill do pet sem efeito agora.' });
      sendPetState(c, true);
      return;
    }
    send(c, { type: 'error', message: 'Comando do pet inválido.' });
  }
  // playerState por interesse: so quem esta perto (mesmo raio do monsterSync),
  // party e oponente de duelo. Antes era global a cada move (20/s por jogador
  // p/ todo o servidor, mesmo parado do outro lado do mapa).
  // Movimento e coalescido a ~11 Hz com flush final garantido (interpolacao
  // do cliente extrapola 90ms); evento importante (dano, dash, skill, pocao,
  // party) chama com force e sai na hora. Estado identico ao ultimo enviado
  // nao reenvia: jogador parado nao gera trafego.
  const PLAYER_SYNC_RADIUS = 2600, PLAYER_STATE_MIN_MS = 90, PLAYER_PRESENCE_MS = 1000; // presenca minimapa: todo o mesmo mapa a 1 Hz, detalhe so perto
  // Marcelo 17:14: encostou no portal (fim da ponte) o servidor coloca
  // o jogador mais a frente no bioma; voltando, coloca na ponte.
  function checkPortalTeleport(c) {
    if (!c.player || c.dead || Date.now() < (c.portalCooldownUntil || 0)) return false;
    const dx = c.player.x - CITY_CENTER.x, dy = c.player.y - CITY_CENTER.y;
    for (const br of BRIDGES) {
      const along = dx * br.ux + dy * br.uy - br.to, perp = dx * br.vx + dy * br.vy;
      if ((along / 132) ** 2 + (perp / 104) ** 2 > 1) continue;
      const biome = BIOMES.find(b => b.id === br.biomeId); if (!biome) return false;
      const entering = dx * br.ux + dy * br.uy < br.to;
      const dest = entering ? biome.landing : { x: CITY_CENTER.x + br.ux * (br.to - 320), y: CITY_CENTER.y + br.uy * (br.to - 320) };
      c.player.x = dest.x; c.player.y = dest.y; c.player.petX = dest.x - 54; c.player.petY = dest.y + 34; c.player.petVx = 0; c.player.petVy = 0; c.player.petMoving = false; c.petSettled = true; c.petTeleportSeq = (c.petTeleportSeq || 0) + 1; c.petOwnerPrev = { x: dest.x, y: dest.y, map: clientMapId(c) };
      c.moveVx = 0; c.moveVy = 0; c.portalCooldownUntil = Date.now() + 1600; c.portalTeleport = true;
      return true;
    }
    return false;
  }
  function broadcastState(c, force = false) {
    if (!c.player) return;
    const mapNow = clientMapId(c);
    if (c.mapId && c.mapId !== mapNow) {
      const oldMap = c.mapId; c.mapId = mapNow; c.nearIds = new Set(); c.monsterSyncSeen = new Map(); c.lastStateSig = null;
      broadcastMap(oldMap, { type: 'playerLeft', id: c.id, reason: 'mapChanged', mapId: oldMap, onlineCount: onlineCount() }, c.id);
      broadcastMap(mapNow, { type: 'playerJoined', player: publicPlayer(c), mapId: mapNow, onlineCount: onlineCount() }, c.id);
      send(c, { type: 'mapChanged', mapId: mapNow, previousMapId: oldMap,
        players: [...clients.values()].filter(o => o !== c && o.player && !o.ghostUntil && !o.superseded && clientMapId(o) === mapNow).map(publicPlayer).filter(Boolean),
        monsters: [...monsters.values()].filter(m => monsterMapId(m) === mapNow).map(monsterWelcomePublic),
        drops: Object.values(store.pendingDrops).filter(d => d.expiresAt > Date.now() && mapIdAt(d.x, d.y) === mapNow && (!(d.reservedFor && d.reservedUntil > Date.now()) || (d.reservedFor || d.ownerAccountKey) === c.accountKey)).map(dropPublic) });
      force = true;
    } else c.mapId = mapNow;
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
    const staticSig = [pub.accountId, pub.name, pub.classId, pub.level, pub.maxHp, pub.maxMana, pub.petType, pub.partyId, pub.guildId, pub.guildName, pub.slotIndex, pub.visualType].join(':');
    const sig = staticSig + '|' + [pub.x, pub.y, pub.hp, pub.mana, pub.facing, pub.moveAngle, pub.aimAngle, pub.moving ? 1 : 0, pub.dashing ? 1 : 0, pub.attacking ? 1 : 0, pub.petX, pub.petY, pub.petFacing, pub.petMoving ? 1 : 0, pub.petAttacking ? 1 : 0, pub.petMode, pub.petHp, pub.petMana, pub.petDown ? 1 : 0, pub.ghost ? 1 : 0].join(':');
    const duel = c.duelId ? duels.get(c.duelId) : null;
    const duelOpponentId = duel ? (duel.a === c.id ? duel.b : duel.a) : null;
    const partyIds = party ? party.members : null;
    const nearNow = new Set();
    const recipients = [], presenceRecipients = [];
    for (const o of clients.values()) {
      if (o === c || !o.player || o.ghostUntil) continue;
      const dx = o.player.x - c.player.x, dy = o.player.y - c.player.y;
      const near = dx * dx + dy * dy <= PLAYER_SYNC_RADIUS * PLAYER_SYNC_RADIUS;
      if (near) nearNow.add(o.id);
      if (clientMapId(o) === mapNow) (near ? recipients : presenceRecipients).push(o); // detalhe perto; presenca do mapa inteiro p/ minimapa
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
    const presenceDue = presenceRecipients.length && (force || now - (c.lastPresenceBroadcastAt || 0) >= PLAYER_PRESENCE_MS); // force (pet chamou/recolheu/liberou) alcanca o mapa inteiro, nao so perto
    if (!force && !hasNewNear && sig === c.lastStateSig && !presenceDue) { c.lastStateBroadcastAt = now; return; }
    c.lastStateSig = sig;
    c.lastStateBroadcastAt = now;
    if (!recipients.length && !presenceDue) return;
    // Payload enxuto no caminho quente: nome/classe/guild/party/conta ja
    // foram no welcome/playerJoined e o cliente funde no remoto conhecido.
    // Completo quando o estatico muda, alguem entra no raio ou a cada 5s
    // (refresh: quem perdeu um frame droppable se corrige sozinho).
    const full = hasNewNear || staticSig !== c.lastStateStaticSig || now - (c.lastStateFullAt || 0) >= 5000;
    if (full) { c.lastStateStaticSig = staticSig; c.lastStateFullAt = now; }
    const payload = full ? pub : {
      id: pub.id, mapId: pub.mapId, level: pub.level, x: pub.x, y: pub.y, hp: pub.hp, maxHp: pub.maxHp, mana: pub.mana, maxMana: pub.maxMana,
      facing: pub.facing, moveAngle: pub.moveAngle, aimAngle: pub.aimAngle,
      moving: pub.moving, dashing: pub.dashing, attacking: pub.attacking,
      petType: pub.petType, petX: pub.petX, petY: pub.petY, petFacing: pub.petFacing, petMoving: pub.petMoving, petTeleportSeq: pub.petTeleportSeq, petAttacking: pub.petAttacking, petMode: pub.petMode, petLevel: pub.petLevel, petHp: pub.petHp, petMaxHp: pub.petMaxHp, petMana: pub.petMana, petMaxMana: pub.petMaxMana, petDown: pub.petDown,
      ...(pub.ghost ? { ghost: true } : null),
    };
    const detailedDue = force || hasNewNear || sig !== c._prevBroadcastSig;
    c._prevBroadcastSig = sig;
    if (detailedDue) {
      const frame = encodeFrame(JSON.stringify({ type: 'playerState', player: payload }));
      for (const o of recipients) sendFrame(o, frame, true);
    }
    if (presenceDue) {
      c.lastPresenceBroadcastAt = now;
      // Frame completo (nome/classe/mapId): quem perdeu o playerJoined ou
      // limpou remotos numa troca local de mapa se recupera em ate 1s,
      // mesmo longe e mesmo com o amigo parado depois do primeiro move.
      const presenceFrame = encodeFrame(JSON.stringify({ type: 'playerState', presence: true, player: pub }));
      for (const o of presenceRecipients) sendFrame(o, presenceFrame, true);
    }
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
    checkPortalTeleport(c);
    // Correction so quando algo mudou (ou heartbeat de 1s): cliente manda move
    // a cada 50ms mesmo parado, e correction identica 20/s era metade do
    // trafego percebido como lag. Movendo/dash/HP/mana mudando sai sempre.
    // HP/mana fora da assinatura: mudanca de vital ja vai em 'vitals' proprio.
    const corrSig = [Math.round(c.player.x), Math.round(c.player.y), c.player.level, c.dashReadyAt || 0].join(':');
    if (len > 0 || c.player.dashing || corrSig !== c.lastCorrectionSig || now - (c.lastCorrectionAt || 0) >= 1000) {
      c.lastCorrectionSig = corrSig; c.lastCorrectionAt = now;
      send(c, { type: 'correction', ...(c.portalTeleport ? { teleport: true } : null), seq, ackSeq: seq, x: Math.round(c.player.x * 10) / 10, y: Math.round(c.player.y * 10) / 10, hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, level: c.player.level, dashReadyAt: c.dashReadyAt || 0, dashCdRemainingMs: Math.max(0, (c.dashReadyAt || 0) - now) });
    }
    c.portalTeleport = false;
    broadcastState(c, true);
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
    const dexSpeed = moveSpeedForDex(c.player.attrs?.destreza) * (now < (c.slowUntil || 0) && now >= (c.petSlowImmuneUntil || 0) ? 0.45 : 1);
    const speed = now < c.dashUntil ? DASH_SPEED : dexSpeed;
    const maxDist = speed * dt + 1; // folga por mensagem virava velocidade extra a 60 msg/s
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
    checkPortalTeleport(c);
    send(c, { type: 'correction', ...(c.portalTeleport ? { teleport: true } : null), mapId: clientMapId(c), seq: Number.isInteger(msg.seq) ? msg.seq : null, ackSeq: Number.isInteger(msg.seq) ? msg.seq : null, x: c.player.x, y: c.player.y, hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, level: c.player.level, dashReadyAt: c.dashReadyAt || 0, dashCdRemainingMs: Math.max(0, (c.dashReadyAt || 0) - now), ...(dist > maxDist + 120 ? { reason: 'teleporte recusado: velocidade maxima 340' } : {}) });
    broadcastState(c);
  }
  const monsterPublic = m => ({ netId: m.netId, type: m.type, baseName: m.baseName, name: m.name, biome: m.biome, level: m.level, category: m.category, stars: m.stars, elite: m.elite, boss: m.boss, x: Math.round(m.x), y: Math.round(m.y), homeX: Math.round(m.homeX), homeY: Math.round(m.homeY), hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, damage: Math.round(m.damage), defense: Math.round(m.defense), speed: Math.round(m.speed), agility: Math.round((m.agility || monsterAgilityDerived(m.type, m.level, m.category).agility) * 10) / 10, attackCooldownMs: monsterAutoAttackCooldownMs(m), attackSpeedMult: Math.round((m.agilityAttackMult || monsterAgilityDerived(m.type, m.level, m.category).attackMult) * 1000) / 1000, range: m.range, radius: Math.round(m.radius), xp: m.xp, dead: Date.now() < m.deadUntil, deadUntil: m.deadUntil || 0, respawnSeconds: m.deadUntil ? Math.max(0, (m.deadUntil - Date.now()) / 1000) : 0 });
  // monsterSync: identidade completa (nome/estrela/Nv/tipo/categoria) no
  // primeiro sync de cada cliente, a cada respawn (syncGen novo) e a cada
  // 10s de refresh; entre isso vai so o delta (posicao/estado/HP), que o
  // cliente funde no mob conhecido sem perder a placa. Antes a identidade
  // inteira (~263B) repetia a 5Hz por mob em chase p/ todo mundo no raio:
  // 40 mobs = ~55KB/s/cliente so de nome repetido. O tipo do mob vai em
  // monsterType: type e o tipo da MENSAGEM (chave duplicada type
  // sobrescrevia 'monsterSync' e o cliente descartava).
  const monsterSyncPublic = m => ({ type: 'monsterSync', netId: m.netId, monsterType: m.type, baseName: m.baseName, name: m.name, biome: m.biome, level: m.level, category: m.category, stars: m.stars, x: Math.round(m.x), y: Math.round(m.y), state: m.state, hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, elite: !!m.elite, boss: !!m.boss, faceAngle: Math.round((m.faceAngle || 0) * 100) / 100, petRootRemainingMs: Math.max(0, Math.round((m.petRootUntil || 0) - Date.now())), petMarkRemainingMs: Math.max(0, Math.round((m.petMarkUntil || 0) - Date.now())), petVenomRemainingMs: Math.max(0, Math.round((m.petVenomUntil || 0) - Date.now())), petSkillTauntRemainingMs: Math.max(0, Math.round((m.petSkillTauntUntil || 0) - Date.now())) });
  const MONSTER_SYNC_FULL_MS = 10000;
  function sendMonsterSync(m) {
    const now = Date.now(), gen = m.syncGen || 0;
    m.lastMonsterSyncAt = now;
    let fullFrame = null, deltaFrame = null;
    for (const c of clients.values()) {
      if (!c.player || c.ghostUntil) continue;
      if (clientMapId(c) !== monsterMapId(m)) continue;
      const dx = c.player.x - m.x, dy = c.player.y - m.y;
      if (dx * dx + dy * dy > 2600 * 2600) continue;
      if (!c.monsterSyncSeen) c.monsterSyncSeen = new Map();
      const seen = c.monsterSyncSeen.get(m.netId);
      if (!seen || seen.gen !== gen || now - seen.at >= MONSTER_SYNC_FULL_MS) {
        c.monsterSyncSeen.set(m.netId, { gen, at: now });
        if (!fullFrame) fullFrame = encodeFrame(JSON.stringify(monsterSyncPublic(m)));
        sendFrame(c, fullFrame, true);
      } else {
        if (!deltaFrame) deltaFrame = encodeFrame(JSON.stringify({ type: 'monsterSync', netId: m.netId, x: Math.round(m.x), y: Math.round(m.y), state: m.state, hp: Math.max(0, Math.round(m.hp)), faceAngle: Math.round((m.faceAngle || 0) * 100) / 100, petRootRemainingMs: Math.max(0, Math.round((m.petRootUntil || 0) - now)), petMarkRemainingMs: Math.max(0, Math.round((m.petMarkUntil || 0) - now)), petVenomRemainingMs: Math.max(0, Math.round((m.petVenomUntil || 0) - now)), petSkillTauntRemainingMs: Math.max(0, Math.round((m.petSkillTauntUntil || 0) - now)) }));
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
    const out = { netId: m.netId, type: m.type, biome: m.biome, name: m.name, level: m.level, x: Math.round(m.x), y: Math.round(m.y), hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, petRootRemainingMs: Math.max(0, Math.round((m.petRootUntil || 0) - Date.now())), petMarkRemainingMs: Math.max(0, Math.round((m.petMarkUntil || 0) - Date.now())), petVenomRemainingMs: Math.max(0, Math.round((m.petVenomUntil || 0) - Date.now())), petSkillTauntRemainingMs: Math.max(0, Math.round((m.petSkillTauntUntil || 0) - Date.now())) };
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
  const dropPublic = d => ({ mapId: mapIdAt(d.x, d.y), dropId: d.id, type: d.type, label: d.label, item: d.item ? (() => { const it = clone(d.item); delete it.ptDrop; return it; })() : null, x: Math.round(d.x), y: Math.round(d.y), reservedUntil: d.reservedUntil, expiresAt: d.expiresAt, bossChest: !!d.bossChest, protectedOwner: !!d.protectedOwner || d.item?.kind === 'character_slot', ownerAccountId: store.accounts[d.reservedFor || d.ownerAccountKey]?.id || null });

  // ---------- Combate, XP, morte, drops, duelo ----------
  // Estado autoritativo dos buffs com remainingMs: o cliente soma ao
  // relogio dele, entao relogio adiantado/atrasado nao cria nem apaga
  // buff fantasma. null = sem buff, cliente limpa o espelho local.
  function buffStateFor(c, now = Date.now()) {
    const one = (until, mult) => until > now ? { mult, remainingMs: Math.round(until - now), until } : null;
    return {
      damage: one(c.buffUntil || 0, c.buffMult || 1),
      heart: one(c.heartUntil || 0, c.heartMult || 1),
      elixir: one(c.elixirUntil || 0, ELIXIR_MULT),
      shield: one(c.shieldUntil || 0, 0.75),
      egide: one(c.egideUntil || 0, EGIDE_HP_MULT),
      louvor: one(c.louvorUntil || 0, c.louvorMult || LOUVOR_XP_BASE_MULT),
    };
  }
  // Recast mais fraco nunca rebaixa: mantem o multiplicador maior ate
  // expirar. Recast igual ou mais forte renova o prazo inteiro.
  function applyTimedBuff(c, kind, mult, durationMs, now = Date.now()) {
    const untilKey = kind === 'damage' ? 'buffUntil' : 'heartUntil';
    const multKey = kind === 'damage' ? 'buffMult' : 'heartMult';
    if ((c[untilKey] || 0) > now && (c[multKey] || 1) > mult) {
      return { mult: c[multKey], until: c[untilKey], remainingMs: Math.round(c[untilKey] - now), keptStronger: true };
    }
    c[untilKey] = now + durationMs; c[multKey] = mult;
    return { mult, until: c[untilKey], remainingMs: durationMs, keptStronger: false };
  }
  // Egide Solar: HP maximo efetivo com +15% enquanto ativa. Recast nao
  // soma HP de novo (delta so na transicao inativa -> ativa) e expirar
  // clampa o HP atual no maximo base, sem matar.
  function effectiveMaxHp(c, char) {
    const base = derived(char, effectiveUnlockedMap()).maxHp;
    const now = Date.now(); return Math.round(base * (now < (c.egideUntil || 0) ? EGIDE_HP_MULT : 1) * (now < (c.heartUntil || 0) ? (c.heartMult || 1) : 1));
  }
  function syncEgideVitals(c) {
    const char = storedChar(c); if (!char || !c.player) return;
    const maxHp = effectiveMaxHp(c, char);
    if (c.player.maxHp !== maxHp) {
      c.player.maxHp = maxHp;
      c.player.hp = clamp(c.player.hp, 1, maxHp);
      send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, serverTime: Date.now(), buffs: buffStateFor(c) });
      broadcastState(c, true);
    }
  }
  // Buff sobrevive a desconexao dentro do prazo: estado do servidor por
  // slot, restaurado no join e sincronizado no welcome com remainingMs.
  // Expirado nunca ressuscita (buffStateFor filtra pelo relogio do servidor).
  function rememberBuffState(c) {
    const account = store.accounts[c.accountKey];
    if (!account || !Number.isInteger(c.slotIndex)) return;
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
    if (!isObj(account.server.buffsBySlot)) account.server.buffsBySlot = {};
    account.server.buffsBySlot[c.slotIndex] = {
      charCreatedAt: storedChar(c)?.createdAt ?? null, // buff amarrado a identidade: slot reusado nao herda
      buffUntil: c.buffUntil || 0, buffMult: c.buffMult || 1,
      heartUntil: c.heartUntil || 0, heartMult: c.heartMult || 1,
      elixirUntil: c.elixirUntil || 0, shieldUntil: c.shieldUntil || 0, tankUntil: c.tankUntil || 0,
      egideUntil: c.egideUntil || 0, louvorUntil: c.louvorUntil || 0, louvorMult: c.louvorMult || 1,
    };
  }
  function grantXp(c, baseAmount, source, petBaseAmount = null) {
    const char = storedChar(c); if (!char || !c.player) return null;
    const account = store.accounts[c.accountKey];
    account.server.pets = normalizePets(account.server.pets);
    const pets = account.server.pets;
    const bonus = petUnlockedCount(pets) * PET_XP_PER;
    const itemXpPct = characterExtraStats(char).xp;
    const dailyXpBonus = ensureDailyXpBonus(Date.now());
    const dailyXpMult = dailyXpBonus.mult;
    let amount = Math.max(0, baseAmount) * (1 + bonus) * (1 + itemXpPct / 100) * dailyXpMult;
    const biome = BIOMES.find(b => b.id === source?.biome);
    // Trava bioma+5 (player acima do teto do bioma +5 nao ganha XP nele).
    // EXCECAO PENDENTE DE DECISAO DO MARCELO (verificacao 2026-12-16):
    // mob acima do nivel do player da XP integral, mas o boss do bioma e
    // teto+10; player entre teto+6 e teto+9 matando esse boss (acima
    // dele) cai nesta trava e ganha 0. Nao mudar sem o Marcelo decidir
    // se boss/elite/mini furam a trava. Espelho no solo (killMonster).
    if (biome && char.level > biome.maxLevel + 5) amount = 0;
    // Pet nao herda a trava do dono (Marcelo 2026-12-18: dono nv50 na
    // Floresta zerava o XP e o pet nv1 nunca ganhava). Pet usa o nivel
    // dele no debuff e na trava de bioma; dono continua sem XP ali.
    const petLevel = pets.progress[pets.active]?.level || 1;
    ensurePetRuntime(c); // revive vencido (5min mapa / 1min cidade) antes de decidir
    let petAmount = Math.max(0, petBaseAmount ?? baseAmount) * (1 + bonus) * (1 + itemXpPct / 100) * dailyXpMult;
    if (biome && petLevel > biome.maxLevel + 5) petAmount = 0;
    if (!petAliveForXp(c.player, c.petDownUntil || 0)) petAmount = 0; // pet morto nao ganha XP (solo online e PT: grantXp e por membro)
    let levelsGained = 0;
    if (amount > 0) {
      // Sobra da travessia e XP pos-50 acumulam em char.xp; nivel nao
      // passa do teto e nenhum excedente e descartado.
      char.xp = Math.min(MAX_XP_ACCUMULATED, Math.round((Math.max(0, num(char.xp)) + amount) * 10) / 10); // decimos exatos: 2591,999 nao vira 2591 no ranking
      while (char.level < MAX_LEVEL && char.xp >= xpForLevel(char.level)) {
        char.xp -= xpForLevel(char.level);
        char.level++; levelsGained++;
      }
      const d = derived(char, effectiveUnlockedMap());
      c.player.level = char.level; c.player.maxHp = effectiveMaxHp(c, char); c.player.maxMana = d.maxMana;
      if (levelsGained > 0) { c.player.hp = c.player.maxHp; c.player.mana = d.maxMana; refreshGuildMember(c.accountKey, c.slotIndex); }
      char.hp = Math.round(c.player.hp); char.mana = Math.round(c.player.mana);
      bumpRevisionLight(c.accountKey, 'xp');
    }
    char.points = Math.max(0, attrBudget(char.level) - ATTRS.reduce((sum,k)=>sum+(char.attrs[k]||5),0));
    const petXp = petAmount > 0 ? grantPetXp(pets, petAmount) : null;
    if (petXp?.levelsGained > 0 && c.player.petType && !c.player.petDown && c.player.petHp > 0) {
      // +5 HP e +1 mana tambem no atual por nivel ganho, sem cura cheia.
      ensurePetRuntime(c);
      c.player.petHp = Math.min(c.player.petMaxHp, c.player.petHp + PET_HP_PER_LEVEL * petXp.levelsGained);
      c.player.petMana = Math.min(c.player.petMaxMana, c.player.petMana + PET_MANA_PER_LEVEL * petXp.levelsGained);
      if (pets.active) pets.vitals[pets.active] = { hp: c.player.petHp, mana: c.player.petMana, at: Date.now() };
      sendPetState(c, true);
    }
    if (petXp && amount <= 0) bumpRevisionLight(c.accountKey, petXp.levelsGained > 0 ? 'pet-level' : 'pet-xp');
    send(c, { type: 'xpGain', petXp, slotIndex: c.slotIndex, rewardId: newId('xp'), amount: Math.round(amount * 10) / 10, petBonus: bonus, itemXpPct, dailyXpBonusMult: dailyXpMult, dailyXpBonusActive: dailyXpBonus.active, level: char.level, xp: Math.round(char.xp * 10) / 10, xpNext: char.level >= MAX_LEVEL ? 0 : xpForLevel(char.level), totalXp: Math.floor(totalXpCurrent(char)), xpAccumulated: Math.floor(totalXpCurrent(char)), levelsGained, source: source?.netId || null });
    return { amount, levelsGained };
  }
  function endDuel(duel, winnerId, reason) {
    if (!duels.has(duel.id)) return;
    duels.delete(duel.id);
    const winner = clients.get(winnerId);
    for (const id of [duel.a, duel.b]) {
      const c = clients.get(id);
      if (c) {
        c.duelId = null; c.slowUntil = 0;
        const payload = { duelId: duel.id, winnerId, winnerName: winner?.player?.name || null, reason, permadeath: false, myHp: Math.round(c.player?.hp || 1), myMaxHp: c.player?.maxHp || 1, message: winnerId === id ? 'Você venceu o duelo. Sem permadeath.' : 'Duelo encerrado. Sem permadeath.' };
        send(c, { type: 'duelEnd', ...payload });
        send(c, { type: 'duelEnded', ...payload });
      }
    }
  }
  function clearPendingCombat(c) {
    if (c.pendingBasic) { clearTimeout(c.pendingBasic.timer); c.pendingBasic = null; }
    if (c.pendingSkills) for (const t of c.pendingSkills) if (t) clearTimeout(t);
    c.pendingSkills = [null, null, null, null];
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
    const d = derived(char, effectiveUnlockedMap());
    const boss = bossMonster;
    if (boss?.participants.has(c.accountKey)) { applyBossHeat(boss, 12); boss.participants.get(c.accountKey).alive = false; }
    bossState.domeEnteredAt.delete(c.accountKey);
    if (c.duelId) { const duel = duels.get(c.duelId); if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'morte'); }
    clearPendingBasic(c);
    c.attackReadyAt = 0; c.skillReadyAt = [0, 0, 0, 0]; c.petReadyAt = 0;
    c.dashReadyAt = 0; c.dashStartAt = 0; c.dashUntil = 0;
    c.lastDx = 0; c.lastDy = 0; c.moveVx = 0; c.moveVy = 0; c.lastMoveAt = now;
    c.buffUntil = 0; c.heartUntil = 0; c.heartMult = 1; c.elixirUntil = 0; c.shieldUntil = 0; c.tankUntil = 0; c.egideUntil = 0; c.louvorUntil = 0; c.louvorMult = 1; c.petDodgeUntil = 0; c.petShieldUntil = 0; c.petShieldAmount = 0; c.petCritUntil = 0; c.petFreeSkill = false; c.petSlowImmuneUntil = 0; c.petReflectUntil = 0; c.slowUntil = 0;
    char.skillReadyAt = [0, 0, 0, 0];
    rememberBuffState(c); // respawn limpa tambem o estado salvo, sem fantasma
    const deathLog = deathLogFor(c, char);
    c.dead = false; c.ghostUntil = 0; c.lastCombatAt = 0; c.lastPartyXpHitAt = 0; c.lastPartyXpHitMapId = null; c.recentHits = []; c.deathLogKey = null;
    c.player.x = CITY_RESPAWN.x; c.player.y = CITY_RESPAWN.y;
    c.player.maxHp = d.maxHp; c.player.maxMana = d.maxMana;
    c.player.hp = d.maxHp; c.player.mana = d.maxMana;
    c.player.moving = false; c.player.dashing = false; c.player.attacking = false;
    c.player.petX = CITY_RESPAWN.x - 54; c.player.petY = CITY_RESPAWN.y + 34; c.player.petVx = 0; c.player.petVy = 0; c.player.petMoving = false; c.petSettled = true; c.petTeleportSeq = (c.petTeleportSeq || 0) + 1;
    char.hp = d.maxHp; char.mana = d.maxMana;
    char.x = CITY_RESPAWN.x; char.y = CITY_RESPAWN.y;
    if (c.sessionStartedAt) { const credited = Math.max(0, Math.floor((now - c.sessionStartedAt) / 1000)); char.playSeconds = (char.playSeconds || 0) + credited; c.sessionStartedAt += credited * 1000; }
    const cleanCause = clean(cause, 80) || 'monstro';
    recordAdminDeathLog(c, char, cleanCause, deathLog, false);
    bumpRevision(c.accountKey, 'respawn');
    saveSoon(true);
    send(c, { type: 'respawn', permadeath: false, permadeathEnabled: false, name: char.name, cause: cleanCause, slotIndex: c.slotIndex, x: CITY_RESPAWN.x, y: CITY_RESPAWN.y, hp: d.maxHp, maxHp: d.maxHp, mana: d.maxMana, maxMana: d.maxMana, level: char.level, xp: Math.round((char.xp || 0) * 10) / 10, teleport: true, revision: account.revision, serverTime: now, buffs: buffStateFor(c, now), message: 'Você caiu para ' + cleanCause + ' e voltou para a Cidade Central. Permadeath desativado por enquanto: personagem, itens e XP intactos.' });
    pushChat({ type: 'chat', fromId: c.id, name: 'Sistema', text: char.name + ' caiu para ' + cleanCause + ' e voltou para a Cidade Central (permadeath desativado).', at: now });
    broadcastState(c, true);
    if (c.cleanupDone || c.socket?.destroyed) { // ghost morto por mob: sem isso vira clone imortal online
      leaveParty(c); clients.delete(c.id);
      broadcastMap(clientMapId(c), { type: 'playerLeft', id: c.id, reason: 'disconnect', onlineCount: onlineCount() });
    }
    return true;
  }
  function recordAdminDeathLog(c, char, cause, deathLog, permadeath) {
    if (!Array.isArray(store.deathLogs)) store.deathLogs = [];
    store.deathLogs.push({ id: newId('deathlog'), accountId: store.accounts[c.accountKey]?.id || null, name: char.name, classId: char.classId, level: char.level, cause: clean(cause, 80) || 'monstro', permadeath: !!permadeath, at: new Date().toISOString(), deathLog: sanitizeDeathLog(deathLog) });
    if (store.deathLogs.length > 300) store.deathLogs = store.deathLogs.slice(-300);
  }
  function deathLogKey(c, char) { return [c.accountKey, c.slotIndex, char?.createdAt || '', char?.name || ''].join('|'); }
  function recordDeathHit(c, char, hit) {
    const key = deathLogKey(c, char);
    if (c.deathLogKey !== key) { c.deathLogKey = key; c.recentHits = []; }
    if (!Array.isArray(c.recentHits)) c.recentHits = [];
    c.recentHits.push(hit);
    if (c.recentHits.length > DEATH_LOG_LIMIT) c.recentHits = c.recentHits.slice(-DEATH_LOG_LIMIT);
  }
  function deathLogFor(c, char) {
    if (c.deathLogKey !== deathLogKey(c, char) || !Array.isArray(c.recentHits)) return [];
    return c.recentHits.slice(-DEATH_LOG_LIMIT).map(h => ({ ...h }));
  }
  function sanitizeDeathLog(raw) {
    if (!Array.isArray(raw)) return [];
    return raw.slice(-DEATH_LOG_LIMIT).filter(isObj).map(h => ({
      at: clean(h.at, 40) || null,
      source: clean(h.source, 80) || 'desconhecido',
      sourceLevel: Number.isFinite(+h.sourceLevel) ? int(h.sourceLevel, 1, 999, 1) : null,
      category: clean(h.category, 24) || null,
      damage: round1(Math.max(0, Number(h.damage) || 0)),
      hpBefore: round1(Number(h.hpBefore) || 0),
      hpAfter: round1(Number(h.hpAfter) || 0),
      maxHp: round1(Math.max(1, Number(h.maxHp) || 1)),
      defense: round1(Math.max(0, Number(h.defense) || 0)),
      effectiveDefense: round1(Math.max(0, Number(h.effectiveDefense) || 0)),
    }));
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
    snapshot.playSeconds = (char.playSeconds || 0) + Math.max(0, Math.floor((now - (c.sessionStartedAt || now)) / 1000));
    snapshot.hp = Math.max(1, Math.round(c.player.hp || char.hp || 1));
    snapshot.mana = Math.max(0, Math.round(c.player.mana || char.mana || 0));
    snapshot.x = Math.round(c.player.x); snapshot.y = Math.round(c.player.y);
    // Snapshot privado de guild: revive por bug readmite/representa mesmo
    // se a conta saiu/foi expulsa entre a morte e o revive. Nunca vai nas
    // respostas publicas de memorial (campos explicitos la).
    const deathGuild = guildOfAccount(c.accountKey);
    const guildSnapshot = deathGuild ? { id: deathGuild.id, name: deathGuild.name, role: deathGuild.members[c.accountKey]?.role || 'member', leader: deathGuild.leaderAccountKey === c.accountKey } : null;
    const deathLog = deathLogFor(c, char);
    const entry = { id: newId('memorial'), accountKey: c.accountKey, accountId: account.id, name: char.name, classId: char.classId, level: char.level, cause: clean(cause, 80) || 'monstro', seconds: snapshot.playSeconds, at: new Date(now).toISOString(), reservedUntil: now + 2 * 60 * 60 * 1000, createdAt: char.createdAt, slotIndex: c.slotIndex, snapshot, guildSnapshot, deathLog };
    recordAdminDeathLog(c, char, entry.cause, deathLog, true);
    store.memorial.push(entry);
    if (store.memorial.length > 1000) store.memorial = store.memorial.slice(-1000);
    const { snapshot: _privateSnapshot, guildSnapshot: _privateGuild, deathLog: _privateDeathLog, ...tombstone } = entry;
    store.tombstones.push({ ...tombstone, reason: 'death' });
    if (store.tombstones.length > 1000) store.tombstones = store.tombstones.slice(-1000);
    account.server.deaths = (account.server.deaths || 0) + 1;
    if (isObj(account.server?.buffsBySlot)) delete account.server.buffsBySlot[c.slotIndex]; // morte permadeath nao deixa buff p/ proximo do slot
    account.profile.characters[c.slotIndex] = null; // permadeath: so o personagem apaga
    const boss = bossMonster;
    if (boss?.participants.has(c.accountKey)) { applyBossHeat(boss, 12); boss.participants.get(c.accountKey).alive = false; }
    const deadName = char.name, deadId = c.id;
    leaveParty(c);
    if (c.duelId) { const duel = duels.get(c.duelId); if (duel) endDuel(duel, duel.a === c.id ? duel.b : duel.a, 'morte'); }
    clearPendingBasic(c);
    c.attackReadyAt = 0; c.skillReadyAt = [0, 0, 0, 0]; c.petReadyAt = 0;
    c.dashReadyAt = 0; c.dashStartAt = 0; c.dashUntil = 0;
    c.lastDx = 0; c.lastDy = 0; c.moveVx = 0; c.moveVy = 0; c.lastMoveAt = now;
    c.buffUntil = 0; c.heartUntil = 0; c.heartMult = 1; c.elixirUntil = 0; c.shieldUntil = 0; c.tankUntil = 0; c.egideUntil = 0; c.louvorUntil = 0; c.louvorMult = 1; c.petDodgeUntil = 0; c.petShieldUntil = 0; c.petShieldAmount = 0; c.petCritUntil = 0; c.petFreeSkill = false; c.petSlowImmuneUntil = 0; c.petReflectUntil = 0; c.slowUntil = 0;
    c.player = null; c.dead = true; c.ghostUntil = 0;
    bossState.domeEnteredAt.delete(c.accountKey);
    bumpRevision(c.accountKey, 'death');
    recomputeLedger();
    saveSoon(true);
    send(c, { type: 'death', name: deadName, cause: entry.cause, memorial: { name: entry.name, classId: entry.classId, level: entry.level, cause: entry.cause, seconds: entry.seconds, at: entry.at, reservedUntil: entry.reservedUntil }, revision: account.revision });
    c.recentHits = []; c.deathLogKey = null;
    pushChat({ type: 'chat', fromId: deadId, name: 'Sistema', text: deadName + ' morreu para ' + entry.cause + '. Personagem apagado; baú, anúncios, guild e pets permanecem.', at: now });
    broadcastMap(c.mapId, { type: 'playerLeft', id: deadId, reason: 'death', onlineCount: onlineCount() });
    if (c.cleanupDone || c.socket?.destroyed) clients.delete(c.id); // ghost morto nao vaza em clients
  }
  function damagePlayer(c, rawAmount, source, sourceLevel = null, opts = {}) {
    if (!c.player || c.dead) return false;
    if (c.superseded && !c.ghostUntil) return false; // clone substituido nao apanha nem morre de novo
    if (inCity(c.player) && !opts.duel) return false;
    const char = storedChar(c); if (!char) return false;
    const d = derived(char, effectiveUnlockedMap());
    const nowDodge = Date.now();
    if (!opts.duel && nowDodge < (c.petDodgeUntil || 0) && rng() < PET_SKILLS.desert_cultist.value) {
      c.lastCombatAt = nowDodge;
      if (opts.monsterNetId) { c.lastAttackerNetId = opts.monsterNetId; c.lastAttackerAt = nowDodge; }
      send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, damage: 0, dodged: true, source, permadeathEnabled: PERMADEATH_ENABLED });
      broadcastState(c, true);
      return false;
    }
    let amount = rawAmount;
    if (sourceLevel !== null) amount *= monsterCombatModifiers(opts.category, sourceLevel, char.level).damageTaken;
    const effectiveDefense = d.defense * (Date.now() < (c.egideUntil || 0) ? EGIDE_DEF_MULT : 1);
    amount *= defenseDamageMultFor(effectiveDefense, char.classId); // teto 50%, Guerreiro 70%; Egide Solar +10% defesa
    const now = Date.now();
    if (now < (c.tankUntil || 0) && char.classId === 'warrior') amount *= 0.62;
    if (now < (c.shieldUntil || 0)) amount *= 0.75;
    if (opts.boss && char.classId !== 'warrior') amount *= 1.15;
    let petShieldAbsorbed = 0;
    if (!opts.duel) {
      const absorbed = absorbPetShield(c, amount, now);
      amount = absorbed.amount; petShieldAbsorbed = absorbed.absorbed;
    }
    amount = amount > 0 ? Math.max(1, amount) : 0;
    c.lastCombatAt = now;
    if (opts.monsterNetId) { c.lastAttackerNetId = opts.monsterNetId; c.lastAttackerAt = now; }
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
    const hpBefore = c.player.hp;
    c.player.hp -= amount;
    const lethal = c.player.hp <= 0;
    const reflected = opts.duel ? 0 : petReflectAmount(c, Math.min(amount, Math.max(0, hpBefore)), now);
    if (reflected > 0 && opts.monsterNetId) {
      const sourceMonster = monsters.get(opts.monsterNetId);
      if (sourceMonster && now >= sourceMonster.deadUntil && sourceMonster.state !== 'return'
        && (sourceMonster.boss ? inDome(c.player) : !inDome(c.player)))
        applyMonsterDamage(c, sourceMonster, { fixedAmount: reflected, petReflect: true });
    }
    // Reflect pode matar e o XP subir nivel curando tudo, mas golpe letal
    // continua letal: level up nao anula a morte.
    if (lethal) c.player.hp = Math.min(c.player.hp, 0);
    // Registro autoritativo dos ultimos hits (Marcelo, 2026-12-17): fonte,
    // dano final ja mitigado, HP antes/depois, defesa e horario. Fica na
    // conexao/personagem e so entra no memorial na morte; duelo nao entra.
    recordDeathHit(c, char, { at: new Date(now).toISOString(), source: clean(source, 80) || 'desconhecido',
      sourceLevel: sourceLevel === null ? null : int(sourceLevel, 1, 999, 1),
      category: clean(opts.category, 24) || (opts.boss ? 'boss' : null),
      damage: round1(amount), hpBefore: round1(hpBefore), hpAfter: round1(c.player.hp),
      maxHp: round1(c.player.maxHp || d.maxHp), defense: round1(d.defense), effectiveDefense: round1(effectiveDefense) });
    send(c, { type: 'vitals', hp: Math.max(0, Math.round(c.player.hp)), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, damage: Math.round(amount), petShieldAbsorbed: Math.round(petShieldAbsorbed), petShieldRemainingMs: Math.max(0, Math.round((c.petShieldUntil || 0) - now)), petShieldAmount: Math.max(0, Math.round(c.petShieldAmount || 0)), petReflectRemainingMs: Math.max(0, Math.round((c.petReflectUntil || 0) - now)), source, permadeathEnabled: PERMADEATH_ENABLED });
    if (c.player.hp <= 0) { finalizeDeath(c, source); return true; }
    broadcastState(c, true);
    return false;
  }
  function spawnDrop({ type, item = null, label, x, y, ownerAccountKey, reservedFor = null, bossChest = false, ttlMs = 120000 }) {
    // Chave do Novo Heroi no chao e protegida do dono: reserva permanente
    // e sem expiracao. Drop raro de 1 em 20000 nao some por relogio nem
    // vai para outro jogador depois de 5 segundos.
    const protectedKey = item?.kind === 'character_slot';
    const drop = { id: newId('drop'), type, item, label, x, y, ownerAccountKey,
      reservedFor: protectedKey ? (reservedFor || ownerAccountKey) : reservedFor,
      protectedOwner: protectedKey,
      reservedUntil: protectedKey ? PROTECTED_DROP_EXPIRES_AT : Date.now() + (bossChest ? ttlMs : 5000),
      expiresAt: protectedKey ? PROTECTED_DROP_EXPIRES_AT : Date.now() + ttlMs, bossChest };
    if (item) registerItem(ownerAccountKey, item, bossChest ? 'boss-chest' : 'drop');
    store.pendingDrops[drop.id] = drop;
    sendNearby(drop.x, drop.y, { type: 'dropSpawned', drop: dropPublic(drop) }, 2600);
    return drop;
  }
  function killMonster(m, killer) {
    const now = Date.now();
    m.hp = 0;
    m.deathX = m.x; m.deathY = m.y; m.respawnRetries = 0;
    m.pendingSpawn = m.boss ? null : rollRespawnIdentity(BIOMES.find(b => b.id === m.biome) || BOSS_BIOME, monstersByBiome[m.biome] || [], rng, m, null, m.category);
    m.deadUntil = now + respawnDelayMs(m.boss ? 'mapBoss' : m.category, rng, { ...options, bossRespawnMs }); /* delay da categoria que morreu */
    if (m.boss) { if (!isObj(store.boss)) store.boss = { firstKillAt: null, tribute: [], deadUntil: 0 }; store.boss.deadUntil = m.deadUntil; } // respawn 1min sobrevive a restart/deploy
    recordMonsterRespawn(m); // elite/mini/boss/comum: prazo gravado no mundo
    m.killerId = killer.id;
    m.targetId = null; m.pendingAttack = null;
    const party = partyOf(killer);
    const mod = levelDiffModifiers(m.level - killer.player.level);
    const baseXp = Math.round(m.xp * mod.xp * 10) / 10;
    // Marcelo 2026-12-17: XP da PT vale no mapa inteiro, mesmo separados.
    // Anti-leech autoritativo: so recebe quem bateu em monstro deste mapa
    // nos ultimos 10s (golpe validado pelo servidor, inclusive miss de
    // acerto; golpe no ar, pet, cura/buff e timestamp do cliente nao
    // contam). Passou de 10s sem bater, para; bateu de novo, volta na hora.
    const xpActive = o => o.id === killer.id || (o.lastPartyXpHitMapId === monsterMapId(m) && now - (o.lastPartyXpHitAt || 0) <= PARTY_XP_ACTIVITY_MS);
    const activeMembers = party ? [...party.members].map(id => clients.get(id)).filter(o => o?.player && !o.dead && !o.ghostUntil && !o.superseded && clientMapId(o) === monsterMapId(m) && xpActive(o)) : [killer];
    // Marcelo 2026-12-18: XP da PT dividido igualmente so entre ativos
    // dentro de lider-5..lider+5 (limites inclusos). Fora da faixa nao
    // entra no divisor e nao ganha XP da PT (personagem nem pet), mesmo
    // se deu o ultimo hit; drop continua rolando para a PT no mapa.
    const leaderLevel = party ? (clients.get(party.leaderId)?.player?.level || killer.player.level) : killer.player.level;
    const eligibleMembers = party ? activeMembers.filter(o => partyXpInLeaderRange(o.player.level, leaderLevel)) : activeMembers;
    const eligibleIds = new Set(eligibleMembers.map(o => o.id));
    const partyXpIds = party ? eligibleMembers.map(o => o.id) : [];
    const dailyXpMult = ensureDailyXpBonus(now).mult;
    const equalShare = eligibleMembers.length >= 2 ? m.xp * 1.1 / eligibleMembers.length : 0; // bonus de PT de 10% mantido, dividido igual
    const xpById = {};
    for (const member of activeMembers) {
      const priestXpMult = 1; // Luz Sagrada removida: XP do Sacerdote e so Louvor Divino
      const louvorMult = now < (member.louvorUntil || 0) ? (member.louvorMult || LOUVOR_XP_BASE_MULT) : 1;
      const eligible = eligibleIds.has(member.id);
      let amount = 0;
      if (eligible && eligibleMembers.length >= 2) {
        // Parte igual para todos; a unica reducao pessoal na divisao e a
        // regra nova: mob 5+ niveis abaixo do personagem rende 5% da parte.
        amount = equalShare * (m.level - member.player.level <= -5 ? LOW_MOB_XP_MULT : 1) * priestXpMult * louvorMult;
      } else if (eligible) {
        // Solo, ou unico elegivel da PT: regra individual normal.
        amount = m.xp * levelDiffModifiers(m.level - member.player.level).xp * priestXpMult * louvorMult;
      }
      xpById[member.id] = Math.round(amount * dailyXpMult * 10) / 10; // grantXp aplica o mesmo multiplicador uma vez
      const memberPets = normalizePets(store.accounts[member.accountKey]?.server?.pets);
      const memberPetLevel = memberPets.progress[memberPets.active]?.level || 1;
      // Pet: metade do XP normal do mob pelo nivel dele (mob 5+ abaixo do
      // pet rende 5% dessa metade). Nao divide com a PT; dono fora da
      // faixa do lider nao gera XP de pet neste abate.
      const petBaseXp = eligible ? m.xp * levelDiffModifiers(m.level - memberPetLevel).xp * PET_XP_GAIN_RATIO : 0;
      const petAmount = petBaseXp * (eligibleMembers.length >= 2 ? 1.1 : 1) * priestXpMult * louvorMult;
      grantXp(member, amount, m, petAmount);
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
          const account = store.accounts[killer.accountKey];
          account.server.pets = normalizePets(account.server.pets);
          const pets = account.server.pets;
          pets.kills[petKey] = (pets.kills[petKey] || 0) + 1;
          if (!pets.unlocked[petKey] && pets.kills[petKey] >= PET_KILL_GOAL) {
            pets.unlocked[petKey] = true;
            if (!pets.active) pets.active = petKey;
            send(killer, { type: 'petUnlocked', petType: petKey, xpBonus: petUnlockedCount(pets) * PET_XP_PER });
            ensurePetRuntime(killer); sendPetState(killer, true); broadcastState(killer, true); // pet novo aparece pra todo mundo na hora
            bumpRevision(killer.accountKey, 'pet');
          }
        }
      }
    }
    // Marcelo (2026-12-16/17): drop de PT nao e so de quem matou. Cada
    // membro vivo da party no MESMO mapa do mob faz as proprias
    // rolagens independentes, na mesma tabela de taxas (diferenca de
    // nivel e classe de cada membro, igual ao XP de party), e pode
    // receber ate 3 itens do mesmo mob (rollDrops, sem inflar taxa).
    // Exemplo dele: o Sacerdote da PT tem a mesma chance do matador, e
    // os drops dele nascem reservados para ele. Membro em outro mapa
    // nao rola; solo rola so para si, tambem ate 3. Cada drop tem id
    // proprio e item registrado no ledger do dono
    // (spawnDrop/registerItem), entao rolagens nunca viram o mesmo
    // item nem duplicam na coleta.
    const drops = [];
    const dropMembers = party
      ? [...party.members].map(id => clients.get(id)).filter(o => o?.player && !o.dead && !o.ghostUntil && !o.superseded && clientMapId(o) === monsterMapId(m))
      : [killer];
    const rolledAccounts = new Set(); // anti-dupe: um conjunto de rolagens por conta
    dropMembers.forEach((member, index) => {
      if (rolledAccounts.has(member.accountKey)) return;
      rolledAccounts.add(member.accountKey);
      const memberDrops = rollDrops(m.level, m.level - member.player.level, m.elite, m.boss, member.player.classId, rng, m.biome, petDropBonusActive(member.player));
      memberDrops.forEach((drop, slot) => {
        // Espalha por membro e por slot: ate 3 do mesmo dono e os da PT
        // inteira nao nascem empilhados no mesmo pixel.
        const baseAngle = dropMembers.length > 1 ? (index / dropMembers.length) * Math.PI * 2 : rng() * Math.PI * 2;
        const angle = baseAngle + slot * 0.85;
        const radius = (dropMembers.length > 1 ? 34 : 14) + slot * 24;
        drops.push(dropPublic(spawnDrop({ ...drop, x: m.x + Math.cos(angle) * radius, y: m.y + Math.sin(angle) * radius, ownerAccountKey: member.accountKey, reservedFor: member.accountKey })));
      });
    });
    // Bau individual do Boss: grupo (party no momento da contribuicao ou
    // solo) com >=5%; recebe somente quem contribuiu com dano ou cura
    // efetiva parcial e esta vivo no domo. Entrada tardia sem contribuir
    // nao herda bau; trocar de party nao transfere elegibilidade.
    const bossChestFor = [];
    if (m.boss) {
      const totalScore = contributionTotalOf(m) || 1;
      const eligibleAccounts = new Map(); // accountKey -> % do grupo contribuinte
      const ineligibleGroups = [];
      for (const [partyKey, contrib] of m.contribParty.entries()) {
        const score = contrib.score ?? contrib.damage ?? 0;
        const pct = score / totalScore * 100;
        if (score / totalScore < 0.05) { ineligibleGroups.push({ partyKey, contrib, pct }); continue; }
        for (const accountKey of contrib.accounts) {
          const member = [...clients.values()].find(o => o.accountKey === accountKey && o.player && !o.dead && !o.ghostUntil && inDome(o.player));
          if (member) eligibleAccounts.set(accountKey, Math.max(eligibleAccounts.get(accountKey) || 0, pct));
        }
      }
      for (const [accountKey, partyPct] of eligibleAccounts.entries()) {
        const member = [...clients.values()].find(o => o.accountKey === accountKey && o.player && !o.dead && !o.ghostUntil && inDome(o.player));
        if (!member) continue;
        let chestDrop = null;
        for (let i = 0; i < 12 && !chestDrop; i++) { const r = rollDrop(m.level, 0, false, true, member.player.classId, rng, m.biome); if (r?.type === 'item') chestDrop = r; }
        if (!chestDrop) { const item = makeItem(m.level, 'boss', member.player.classId, rng, m.biome); chestDrop = { type: 'item', item, label: item.name }; }
        const chest = spawnDrop({ ...chestDrop, x: member.player.x + (rng() - 0.5) * 60, y: member.player.y + (rng() - 0.5) * 60, ownerAccountKey: accountKey, reservedFor: accountKey, bossChest: true, ttlMs: 600000 });
        drops.push(dropPublic(chest));
        bossChestFor.push(member.id);
        const mine = contributionForClient(member, m);
        send(member, { type: 'bossChest', bossChest: { chestId: chest.id, eligible: true, claimed: false, contributionPct: Math.round(partyPct * 10) / 10, myContributionPct: mine.minePct, items: chest.item ? [clone(chest.item)] : [], label: 'Baú do Chefe' } });
      }
      const notifiedIneligible = new Set();
      for (const { contrib, pct } of ineligibleGroups) {
        for (const accountKey of contrib.accounts) {
          if (eligibleAccounts.has(accountKey) || notifiedIneligible.has(accountKey)) continue;
          const member = [...clients.values()].find(o => o.accountKey === accountKey && o.player && !o.dead);
          if (!member) continue;
          notifiedIneligible.add(accountKey);
          const mine = contributionForClient(member, m);
          send(member, { type: 'bossChest', bossChest: { chestId: null, eligible: false, claimed: false, contributionPct: Math.round(pct * 10) / 10, myContributionPct: mine.minePct, requiredPct: 5, reason: 'below-threshold', items: [], label: 'Baú do Chefe' } });
        }
      }
      // Presente no domo sem nenhuma contribuicao (ex.: entrou tarde numa
      // party qualificada): aviso explicito e nenhum bau.
      for (const member of clients.values()) {
        if (!member?.player || member.dead || member.ghostUntil || !inDome(member.player)) continue;
        if (eligibleAccounts.has(member.accountKey) || notifiedIneligible.has(member.accountKey) || m.contribAccount.has(member.accountKey)) continue;
        notifiedIneligible.add(member.accountKey);
        send(member, { type: 'bossChest', bossChest: { chestId: null, eligible: false, claimed: false, contributionPct: 0, myContributionPct: 0, requiredPct: 5, reason: 'no-contribution', items: [], label: 'Baú do Chefe' } });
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
          // Entrega UNICA autoritativa no personagem presente (preferredSlot):
          // mochila dele, senao bau/overflow com guarda. O reward abaixo e so
          // aviso, SEM visualItem: cliente nao pode giveItem a segunda copia.
          deliverOrOverflow(accountKey, visual, 1, present.slotIndex);
          store.accounts[accountKey].server.bossVisualGranted = true;
          bumpRevision(accountKey, 'boss-first-kill');
          notifyAccount(accountKey, { type: 'reward', reward: { rewardId: 'boss-visual:' + store.accounts[accountKey].id + ':' + now, visualGranted: true } });
        }
        const unlockedMap = unlockNextMap(); // conquista a fase; so abre se Marcelo ja liberou
        broadcast({ type: 'bossFirstKill', tribute: store.boss.tribute.map(({ accountKey, ...rest }) => rest), at: now, unlockedMap, earnedUnlockedMap: earnedUnlockedMap(), releasedMapCap: releasedMapCap(), map2Locked: unlockedMap < 2, attackSpeedCap: attackSpeedCapForMap(unlockedMap) });
      }
    }
    const contributionTotal = contributionTotalOf(m) || 1;
    const contribution = [...m.contribParty.entries()].map(([key, v]) => {
      const score = v.score ?? v.damage ?? 0;
      return { partyId: key.startsWith('party') ? key : null, damage: Math.round(v.damage || 0), healing: Math.round(v.healing || 0), score: Math.round(score), percent: Math.round(score / contributionTotal * 1000) / 10, eligible: score / contributionTotal >= 0.05 };
    });
    if (m.boss) for (const member of clients.values()) if (member?.player && (m.contribAccount.has(member.accountKey) || inDome(member.player))) sendBossContribution(member, m);
    for (const p of parties.values()) if (p.target?.netId === m.netId) { p.target = null; sendParty(p); }
    broadcastMap(monsterMapId(m), { type: 'monsterDead', netId: m.netId, killerId: killer.id, xp: baseXp, xpById, x: Math.round(m.x), y: Math.round(m.y), partyXpIds, boss: m.boss, elite: m.elite, category: m.category, stars: m.stars, drops, bossChestFor, contribution, deadUntil: m.deadUntil, respawnAt: m.deadUntil, respawnSeconds: Math.max(0, (m.deadUntil - now) / 1000) });
    m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear();
    recomputeLedger();
    saveSoon(m.boss || m.category !== 'common'); // incomum grava ja: deploy nao ressuscita
  }
  function threatMultiplier(char) {
    if (char.classId !== 'warrior') return 1;
    const tankAttrs = (char.attrs?.defesa || 5) + (char.attrs?.vitalidade || 5);
    return Math.min(5, 1 + Math.max(0, tankAttrs - 10) / 12.5);
  }
  function applyMonsterDamage(c, m, { mult = 1, pet = false, petSkill = false, fixedAmount = null, petReflect = false } = {}) {
    if (c.superseded || !c.player || clientMapId(c) !== monsterMapId(m)) return; // mapa separado: sem dano cross-map // golpe/projetil/skill de clone velho nao credita nada
    const now = Date.now();
    if (Date.now() < m.deadUntil) { send(c, { type: 'monsterDead', netId: m.netId, killerId: m.killerId, alreadyDead: true, xp: m.xp, x: Math.round(m.x), y: Math.round(m.y) }); return; }
    // Retorno/reset: invulneravel e sem reabrir kite (igual solo
    // 'RESETANDO'). Bater nao para a cura, nao cria alvo/contribuicao.
    if (m.state === 'return') { send(c, { type: 'monsterHp', netId: m.netId, hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: 0, returning: true, state: 'return' }); return; }
    const char = storedChar(c); if (!char) return;
    const d = derived(char, effectiveUnlockedMap());
    const mod = monsterCombatModifiers(m, m.level, char.level);
    c.lastCombatAt = now; c.lastAttackAt = now;
    if (!pet && !petReflect) { c.lastPartyXpHitAt = now; c.lastPartyXpHitMapId = monsterMapId(m); } // bater de verdade renova os 10s do XP da PT
    m.lastDamageAt = now;
    // Marcelo 2026-12-18: pet tambem pega aggro se atacar primeiro.
    // Mob sem alvo passa a perseguir/bater no pet (qualquer modo);
    // mob ja atras de alguem nao troca so pelo hit do pet, quem rouba
    // aggro e o taunt do modo Protecao. Chefe do Mapa fica fora.
    if (pet && !m.boss && (!m.targetId || m.petAggroOwnerId === c.id)) {
      m.petAggroOwnerId = c.id; m.petAggroUntil = now + 8000;
    }
    if (!m.targetId) m.targetId = c.id;
    m.state = 'chase'; m.wanderTarget = null; m.wanderMoving = false;
    if (!Number.isFinite(fixedAmount) && rng() > mod.hitChance) {
      sendNearby(m.x, m.y, { type: 'monsterHp', netId: m.netId, hp: Math.max(0, Math.round(m.hp)), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: 0, miss: true }, 2600);
      return;
    }
    const pets = pet ? normalizePets(store.accounts[c.accountKey].server.pets) : null;
    const petDerived = pet && pets.active ? petDerivedAttrs(pets.active, pets.progress[pets.active]) : null;
    const crit = Number.isFinite(fixedAmount) ? false : pet ? rng() * 100 < (petDerived?.critChance || 0) : rng() * 100 < Math.min(100, d.crit + petCritBonus(c, now));
    let amount = d.damage * mult * (0.9 + rng() * 0.22) * (crit ? 1.75 : 1);
    if (pet) amount = d.damage * (petSkill ? (mult || PET_SKILL_DAMAGE_RATIO) : m.boss ? 0.05 : 0.07) * (petDerived?.damageMult || 1) * (0.9 + rng() * 0.22) * (crit ? 1.5 : 1); // skill do pet: 70% do dano base do dono
    if (!pet && now < (c.buffUntil || 0)) amount *= (c.buffMult || 1.35); // pet nao recebe buff nem elixir, igual ao solo
    if (!pet && now < (c.elixirUntil || 0)) amount *= ELIXIR_MULT;
    amount *= mod.damageDealt * (100 / (100 + m.defense)) * petMarkDamageMult(m, now); // Marca da Podridao: +15% uma vez, sem acumular
    amount = Number.isFinite(fixedAmount) ? Math.max(0, fixedAmount) : pet ? amount : Math.max(1, amount);
    m.hp -= amount;
    if (m.category === 'boss' || m.boss) m.threat.set(c.id, (m.threat.get(c.id) || 0) + amount * ((pet || petReflect) ? 0.2 : threatMultiplier(char)));
    const contribAmount = Math.min(amount, Math.max(0, m.hp + amount)); // overkill nao infla contribuicao alem do HP que restava
    if (m.boss) addBossContribution(c, m, contribAmount, { damage: contribAmount });
    else {
      m.contribAccount.set(c.accountKey, (m.contribAccount.get(c.accountKey) || 0) + contribAmount);
      const partyKey = c.partyId || ('solo:' + c.accountKey);
      const contrib = m.contribParty.get(partyKey) || { score: 0, damage: 0, healing: 0, accounts: new Set() };
      contrib.score = (contrib.score ?? contrib.damage ?? 0) + contribAmount;
      contrib.damage = (contrib.damage || 0) + contribAmount;
      contrib.accounts.add(c.accountKey);
      m.contribParty.set(partyKey, contrib);
    }
    if (m.hp > 0) {
      sendNearby(m.x, m.y, { type: 'monsterHp', netId: m.netId, hp: Math.round(m.hp), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: Math.round(amount), crit, pet, petSkill, petReflect }, 2600);
      if (m.boss) {
        send(c, { type: 'monsterHp', netId: m.netId, hp: Math.round(m.hp), maxHp: m.maxHp, x: Math.round(m.x), y: Math.round(m.y), attackerId: c.id, damage: 0, contributionOnly: true, contribution: contributionForClient(c, m) });
        notifyBossContribution(c, m);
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
    // Compensacao de latencia limitada ao movimento REAL do servidor:
    // parado nao ganha 170px de alcance e direcao forjada nao vira alcance.
    const origin = { x: c.player.x, y: c.player.y };
    if (!Number.isFinite(+msg.predicted?.x) || !Number.isFinite(+msg.predicted?.y)) return origin;
    const char = storedChar(c);
    const speed = Date.now() < (c.dashUntil || 0) ? DASH_SPEED
      : derived(char || c.player, effectiveUnlockedMap()).moveSpeed;
    const vx = (c.lastDx || 0) * speed, vy = (c.lastDy || 0) * speed;
    const v = Math.hypot(vx, vy);
    if (v < 1) return origin;
    const dx = +msg.predicted.x - origin.x, dy = +msg.predicted.y - origin.y;
    const along = (dx * vx + dy * vy) / v; // projecao na direcao real
    if (along <= 0) return origin;
    const capped = Math.min(along, v * 0.25, 110); // ate 250ms de latencia
    for (let step = capped; step > 0; step -= 20) {
      const x = origin.x + vx / v * step, y = origin.y + vy / v * step;
      if (isWalkable(x, y, 8)) return { x, y };
    }
    return origin;
  }
  // Duelo autoritativo sem achatar skill: chuva e circulo desviavel com
  // 5 hits, leque sao 5 projeteis, skill 4 aplica lentidao de verdade.
  function duelDamageAmount(c, char, mult) {
    const d = derived(char, effectiveUnlockedMap());
    const crit = rng() * 100 < Math.min(100, d.crit + petCritBonus(c));
    return d.damage * mult * (0.9 + rng() * 0.22) * (crit ? 1.75 : 1)
      * (Date.now() < (c.buffUntil || 0) ? (c.buffMult || 1.35) : 1)
      * (Date.now() < (c.elixirUntil || 0) ? ELIXIR_MULT : 1);
  }
  function applyDuelSlow(caster, target, seconds) {
    if (!seconds || !target?.player || target.player.hp <= 1) return;
    if (Date.now() < (target.petSlowImmuneUntil || 0)) return;
    target.slowUntil = Math.max(target.slowUntil || 0, Date.now() + seconds * 1000);
    send(target, { type: 'playerSlow', casterId: caster.id, factor: 0.45, durationMs: seconds * 1000, until: target.slowUntil, serverTime: Date.now() });
  }
  function scheduleDuelRain(c, target, duel, skill, skillIndex, msg) {
    const rain = skill.rain;
    // Circulo no cursor do cliente, clamp real de 800 do conjurador.
    let rx = clamp(num(msg.x, target.player.x), 30, WORLD.w - 30);
    let ry = clamp(num(msg.y, target.player.y), 30, WORLD.h - 30);
    const rd = Math.hypot(rx - c.player.x, ry - c.player.y);
    if (rd > skill.range) { rx = c.player.x + (rx - c.player.x) / rd * skill.range; ry = c.player.y + (ry - c.player.y) / rd * skill.range; }
    const rainMap = clientMapId(c);
    const payload = { type: 'skillRain', duel: true, duelId: duel.id, kind: rain.kind, x: Math.round(rx), y: Math.round(ry), r: rain.radius, hits: rain.hits, intervalMs: rain.intervalMs, telegraphMs: rain.telegraphMs || 450, skillIndex, casterId: c.id };
    send(c, payload); send(target, payload); // conjurador tambem ve o circulo
    c.pendingSkillPoints = c.pendingSkillPoints || new Set();
    for (let hitIndex = 0; hitIndex < rain.hits; hitIndex++) {
      const timer = setTimeout(() => {
        c.pendingSkillPoints.delete(timer);
        const liveDuel = duels.get(duel.id);
        if (!liveDuel || c.duelId !== duel.id || target.duelId !== duel.id) return;
        if (!c.player || !target.player || c.superseded || target.superseded || c.dead || target.dead || c.ghostUntil || target.ghostUntil) return;
        if (clients.get(c.id) !== c || clients.get(target.id) !== target) return;
        if (clientMapId(c) !== rainMap || clientMapId(target) !== rainMap) return;
        if (inCity(c.player) || inCity(target.player)) return;
        if (Math.hypot(target.player.x - rx, target.player.y - ry) > rain.radius + 23) return; // saiu do circulo: desvia
        const char = storedChar(c); if (!char) return;
        c.lastCombatAt = Date.now();
        damagePlayer(target, duelDamageAmount(c, char, skill.mult), 'duelo com ' + char.name, null, { duel: true });
      }, (rain.telegraphMs || 450) + hitIndex * rain.intervalMs); // 1o hit apos telegraph de 0,45s, depois a cada 0,75s
      if (timer.unref) timer.unref();
      c.pendingSkillPoints.add(timer);
    }
  }
  function handleAttack(c, msg) {
    const now = Date.now();
    const char = storedChar(c); if (!char || !c.player || c.dead || c.ghostUntil || c.superseded || c.player.hp <= 0) return; // morto/ghost nao ataca nem conjura
    const pet = !!msg.pet || msg.kind === 'pet';
    if (pet) { ensurePetRuntime(c); sendPetState(c, true); return; } // IA do servidor ataca; intent antigo nao duplica dano
    const skillIndex = pet ? -1 : (Number.isInteger(msg.skillIndex) ? msg.skillIndex : Number.isInteger(msg.index) ? msg.index : msg.kind === 'skill' ? 0 : -1); // pet nunca dispara skill gratis
    // Skill em monstro so pelo caminho da skill (projetil, area, telegrafo,
    // cidade segura). Pelo attack virava hitscan instantaneo de longe.
    const isPlayerTarget = msg.targetType === 'player' || (msg.targetId && clients.has(String(msg.targetId)) && !monsters.has(clean(msg.targetId, 32)));
    if (skillIndex >= 0 && !isPlayerTarget) return handleSkill(c, { ...msg, skillIndex });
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
    if (playerTargetId && skillIndex >= 0) {
      // Rota de duelo valida tudo antes do gate: alvo/duelo/mapa/cidade/
      // alcance/mira. Skill recusada aqui nao cobra mana nem cooldown.
      const target = clients.get(playerTargetId);
      const duelSkill = SKILLS[char.classId][skillIndex];
      if (!duelSkill) return rejectSkill(c, skillIndex, msg.seq, 'Skill inválida.');
      if (!target?.player || target.id === c.id || target.dead || target.ghostUntil || target.superseded || target.player.hp <= 0)
        return rejectSkill(c, skillIndex, msg.seq, 'Alvo não encontrado.');
      const duel = duels.get(c.duelId);
      if (!duel || (duel.a !== target.id && duel.b !== target.id)) return rejectSkill(c, skillIndex, msg.seq, 'PvP só em duelo aceito pelos dois lados.');
      if (clientMapId(c) !== clientMapId(target)) return rejectSkill(c, skillIndex, msg.seq, 'Alvo em outro mapa.');
      if (inCity(c.player) || inCity(target.player)) return rejectSkill(c, skillIndex, msg.seq, 'Duelo fora da cidade.');
      const pureBuff = duelSkill.heart || duelSkill.louvor || duelSkill.egide;
      if (!pureBuff && !duelSkill.rain) {
        const duelAim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : (c.player.aimAngle || c.player.facing || 0);
        const range = duelSkill.range + (duelSkill.rect ? 0 : 90);
        if (Math.hypot(target.player.x - c.player.x, target.player.y - c.player.y) > range)
          return rejectSkill(c, skillIndex, msg.seq, 'Alvo fora de alcance.');
        if (duelSkill.rect && !pointInSkillRect(c.player, target.player, duelAim, duelSkill.rect))
          return rejectSkill(c, skillIndex, msg.seq, 'Alvo fora do retângulo da Dança das Lâminas.');
        if (Math.hypot(target.player.x - c.player.x, target.player.y - c.player.y) > 80
          && angleDiff(duelAim, Math.atan2(target.player.y - c.player.y, target.player.x - c.player.x)) > 0.8)
          return rejectSkill(c, skillIndex, msg.seq, 'Mira fora do alvo.');
      }
    }
    if (pet) {
      const pets = normalizePets(store.accounts[c.accountKey].server.pets);
      store.accounts[c.accountKey].server.pets = pets;
      if (!pets.active) return send(c, { type: 'error', message: 'Sem pet ativo desbloqueado.' });
      if (now < (c.petReadyAt || 0)) return;
      c.petReadyAt = now + petDerivedAttrs(pets.active, pets.progress[pets.active], effectiveUnlockedMap()).attackCooldown * 1000; // mesmo teto de mapa da VDA exibida
    } else if (skillIndex >= 0) {
      if (!useSkillGate(c, skillIndex, msg.seq)) return;
    } else {
      ensurePetRuntime(c);
      const d = derived(char, effectiveUnlockedMap(), petSpeedBonusActive(c.player));
      if (now < (c.attackReadyAt || 0)) {
        // Chegou cedo (jitter/frame/lockout de skill de 180ms, ou rajada de
        // substeps em PC fraco com o clique segurado): enfileira para o
        // instante exato da cadência em vez de aceitar mais rápido ou
        // perder o golpe que o cliente ja consumiu. Teto de 2 extras.
        if ((c.attackReadyAt - now) <= Math.max(200, d.rate * 2000)) {
          if (!c.pendingBasic) {
            const fire = () => {
              const pend = c.pendingBasic; c.pendingBasic = null;
              if (!pend || !c.player || c.superseded || c.dead || c.ghostUntil || c.player.hp <= 0) return;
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
      if (clientMapId(c) !== clientMapId(target)) return send(c, { type: 'error', message: 'Alvo em outro mapa.' });
      if (inCity(c.player) || inCity(target.player)) return send(c, { type: 'error', message: 'Duelo fora da cidade.' });
      const duelSkill = skillIndex >= 0 ? SKILLS[char.classId][skillIndex] : null;
      const duelAim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : (c.player.aimAngle || c.player.facing || 0);
      c.player.aimAngle = duelAim; c.player.facing = duelAim;
      // Chuva/Furia: circulo no chao, sem hitscan no oponente e sem exigir
      // mira nele; oponente fora do circulo em cada hit desvia.
      if (duelSkill?.heart || duelSkill?.louvor || duelSkill?.egide) { c.lastCombatAt = now; c.lastAttackAt = now; applySkillEffects(c, skillIndex); broadcastState(c, true); return; } // buff puro em duelo, sem exigir alcance no oponente
      if (duelSkill?.rain) {
        c.lastCombatAt = now; c.lastAttackAt = now;
        scheduleDuelRain(c, target, duel, duelSkill, skillIndex, msg);
        return;
      }
      const range = (duelSkill ? duelSkill.range : CLASSES[char.classId].range) + (duelSkill?.rect || (!duelSkill && char.classId === 'priest') ? 0 : 90); // raio do Sacerdote: teto exato 420
      if (Math.hypot(target.player.x - c.player.x, target.player.y - c.player.y) > range) return send(c, { type: 'error', message: 'Alvo fora de alcance.' });
      if (duelSkill?.rect && !pointInSkillRect(c.player, target.player, duelAim, duelSkill.rect)) return send(c, { type: 'error', message: 'Alvo fora do retângulo da Dança das Lâminas.' });
      if (Math.hypot(target.player.x - c.player.x, target.player.y - c.player.y) > 80 && angleDiff(duelAim, Math.atan2(target.player.y - c.player.y, target.player.x - c.player.x)) > 0.8)
        return send(c, { type: 'error', message: 'Mira fora do alvo.' });
      c.lastCombatAt = now; c.lastAttackAt = now;
      // Skill de projetil (inclui Tiro em Leque, 5 flechas de 95%): projétil
      // simulado so contra o duelista, pode errar se ele sair da linha.
      // Raio em Cadeia em duelo tem 1 alvo so: 1o hit de 165%, sem salto.
      if (duelSkill?.projectile) {
        const pr = duelSkill.projectile;
        const angles = duelSkill.fan
          ? Array.from({ length: duelSkill.fan }, (_, k) => duelAim + (k - (duelSkill.fan - 1) / 2) * 0.16)
          : [duelAim];
        for (const a of angles) {
          const px = c.player.x + Math.cos(a) * PROJECTILE_SPAWN_OFFSET;
          const py = c.player.y + Math.sin(a) * PROJECTILE_SPAWN_OFFSET;
          spawnServerProjectile({
            kind: 'player', owner: c, r: pr.r, mult: duelSkill.mult, mapId: clientMapId(c),
            explode: duelSkill.explode || 0, slow: duelSkill.slow || 0,
            duelId: duel.id, duelTargetId: target.id,
            x: px, y: py, vx: Math.cos(a) * pr.speed, vy: Math.sin(a) * pr.speed, life: pr.life,
          });
          const visual = { type: 'duelProjectile', casterId: c.id, x: Math.round(px), y: Math.round(py), vx: Math.cos(a) * pr.speed, vy: Math.sin(a) * pr.speed, r: pr.r, lifeMs: Math.round(pr.life * 1000), explode: duelSkill.explode || 0, skillIndex };
          send(c, visual); send(target, visual);
        }
        return;
      }
      if (!duelSkill && CLASSES[char.classId].projectile) {
        // Basico ranged em duelo tambem e projetil: para no primeiro
        // corpo, sem dano instantaneo em quem esta atras de outro corpo.
        const cls = CLASSES[char.classId];
        const px = c.player.x + Math.cos(duelAim) * PROJECTILE_SPAWN_OFFSET;
        const py = c.player.y + Math.sin(duelAim) * PROJECTILE_SPAWN_OFFSET;
        const life = (cls.range + PROJECTILE_RANGE_BONUS) / cls.projectile;
        spawnServerProjectile({ kind: 'player', owner: c, r: cls.projectileR, mult: 1,
          mapId: clientMapId(c), duelId: duel.id, duelTargetId: target.id,
          x: px, y: py, vx: Math.cos(duelAim) * cls.projectile,
          vy: Math.sin(duelAim) * cls.projectile, life });
        const visual = { type: 'duelProjectile', casterId: c.id, x: Math.round(px), y: Math.round(py),
          vx: Math.cos(duelAim) * cls.projectile, vy: Math.sin(duelAim) * cls.projectile,
          r: cls.projectileR, lifeMs: Math.round(life * 1000), explode: 0, skillIndex: -1 };
        send(c, visual); send(target, visual);
        return;
      }
      if (!duelSkill && char.classId === 'priest') {
        // Raio do Sacerdote em duelo: autor no payload p/ dedupe por id.
        const bolt = { type: 'priestBolt', casterId: c.id, duel: true, x: Math.round(c.player.x), y: Math.round(c.player.y), tx: Math.round(target.player.x), ty: Math.round(target.player.y), hit: true };
        send(c, bolt); send(target, bolt);
      }
      damagePlayer(target, duelDamageAmount(c, char, mult), 'duelo com ' + char.name, null, { duel: true });
      if (duelSkill?.slow) applyDuelSlow(c, target, duelSkill.slow); // skill 4: lentidao de verdade
      return;
    }
    // Compensacao limitada de latencia (predictedOrigin): nao e teleporte,
    // posicao autoritativa continua sendo a base e o teto e 460px.
    const origin = pet ? { x: c.player.petX ?? c.player.x, y: c.player.petY ?? c.player.y } : predictedOrigin(c, msg); // pet bate da posicao dele, nao da prevista forjavel
    if (pet && inCity(c.player)) return send(c, { type: 'error', message: 'Cidade segura.' });
    if (!pet && skillIndex < 0 && char.classId === 'priest' && !playerTargetId) {
      // Raio sagrado instantaneo (hitscan), servidor autoritativo:
      // alcance exato 420 (2,5x os 168 do Guerreiro) + raio do alvo,
      // mira manual no cone de 0,55 rad. Sem alvo no cone, erra.
      if (inCity(c.player)) return send(c, { type: 'error', message: 'Cidade segura.' });
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : (c.player.aimAngle || 0);
      c.player.aimAngle = aim; c.player.facing = aim;
      let boltTarget = netId ? monsters.get(netId) : null;
      const boltOk = o => o && now >= o.deadUntil && !domeGate(c, o) && !(inDome(c.player) && !o.boss)
        && Math.hypot(o.x - origin.x, o.y - origin.y) <= CLASSES.priest.range + o.radius
        && (Math.hypot(o.x - origin.x, o.y - origin.y) <= 50 || angleDiff(aim, Math.atan2(o.y - origin.y, o.x - origin.x)) <= 0.55);
      if (boltTarget && !boltOk(boltTarget)) boltTarget = null;
      if (!boltTarget) {
        let bestDist = Infinity;
        for (const o of monsters.values()) {
          if (!boltOk(o)) continue;
          const d = Math.hypot(o.x - origin.x, o.y - origin.y);
          if (d < bestDist) { boltTarget = o; bestDist = d; }
        }
      }
      const tx = boltTarget ? boltTarget.x : origin.x + Math.cos(aim) * CLASSES.priest.range;
      const ty = boltTarget ? boltTarget.y : origin.y + Math.sin(aim) * CLASSES.priest.range;
      for (const o of clients.values()) if (o.player && clientMapId(o) === clientMapId(c)) send(o, { type: 'priestBolt', casterId: c.id, x: Math.round(origin.x), y: Math.round(origin.y), tx: Math.round(tx), ty: Math.round(ty), hit: !!boltTarget });
      if (boltTarget) applyMonsterDamage(c, boltTarget, { mult, pet });
      return;
    }
    if (!pet && skillIndex < 0 && char.classId !== 'warrior' && char.classId !== 'priest' && char.classId !== 'dualblade' && !playerTargetId) {
      // Mira manual de verdade: o servidor simula o mesmo projétil do solo
      // (velocidade, raio, alcance range+140, nasce 24px à frente). Pode
      // errar alvo andando, acertar outro mob no caminho e não é hitscan.
      if (inCity(c.player)) return send(c, { type: 'error', message: 'Cidade segura.' });
      const cls = CLASSES[char.classId];
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : (c.player.aimAngle || 0);
      c.player.aimAngle = aim; c.player.facing = aim;
      spawnServerProjectile({
        kind: 'player', owner: c, r: cls.projectileR, mapId: clientMapId(c),
        x: origin.x + Math.cos(aim) * PROJECTILE_SPAWN_OFFSET,
        y: origin.y + Math.sin(aim) * PROJECTILE_SPAWN_OFFSET,
        vx: Math.cos(aim) * cls.projectile, vy: Math.sin(aim) * cls.projectile,
        life: (cls.range + PROJECTILE_RANGE_BONUS) / cls.projectile,
      });
      return;
    }
    if (!pet && skillIndex < 0 && inCity(c.player)) return send(c, { type: 'error', message: 'Cidade segura.' });
    let m = netId ? monsters.get(netId) : null;
    if (!m && !netId && !pet) {
      // ataque basico sem alvo marcado: servidor escolhe o monstro vivo mais
      // perto dentro do alcance e do cone de mira (mira manual pode errar)
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
      const maxRange = (skillIndex >= 0 ? SKILLS[char.classId][skillIndex].range : CLASSES[char.classId].range) + ((char.classId === 'warrior' || char.classId === 'dualblade') && skillIndex < 0 ? 25 : char.classId === 'priest' && skillIndex < 0 ? 0 : 190);
      const cone = skillIndex >= 0 ? (SKILLS[char.classId][skillIndex].cone || 0.8) : ((char.classId === 'warrior' || char.classId === 'dualblade') ? MELEE_CONE : char.classId === 'priest' && skillIndex < 0 ? 0.55 : 0.65);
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
    const meleeBasic = !pet && skillIndex < 0 && (char.classId === 'warrior' || char.classId === 'dualblade'); // basico melee: Guerreiro e Espadachim; Sacerdote e raio ranged
    if (Date.now() < m.deadUntil && !meleeBasic) { send(c, { type: 'monsterDead', netId: m.netId, killerId: m.killerId, alreadyDead: true, xp: m.xp, x: Math.round(m.x), y: Math.round(m.y) }); return; }
    if (Date.now() >= m.deadUntil) {
      const gate = domeGate(c, m);
      if (gate) return send(c, { type: 'error', message: gate });
      if (inDome(c.player) && !m.boss) return send(c, { type: 'error', message: 'Dentro do domo, lute com o chefe do mapa.' });
      const dist = Math.hypot(m.x - origin.x, m.y - origin.y);
      const range = pet ? 460 : (skillIndex >= 0 ? SKILLS[char.classId][skillIndex].range : CLASSES[char.classId].range) + m.radius + ((char.classId === 'warrior' || char.classId === 'dualblade') && skillIndex < 0 ? 25 : char.classId === 'priest' && skillIndex < 0 ? 0 : 140);
      if (!pet && Number.isFinite(+msg.aimAngle) && dist > 50) {
        const cone = skillIndex >= 0 ? (SKILLS[char.classId][skillIndex].cone || 0.8) : ((char.classId === 'warrior' || char.classId === 'dualblade') ? MELEE_CONE : char.classId === 'priest' && skillIndex < 0 ? 0.55 : 0.65);
        if (angleDiff(+msg.aimAngle, Math.atan2(m.y - origin.y, m.x - origin.x)) > cone && !meleeBasic) return send(c, { type: 'error', message: 'Mira fora do alvo: ataque pode errar.' });
      }
      if (dist > range && !meleeBasic) return send(c, { type: 'error', message: 'Monstro fora de alcance.' });
      if (skillIndex >= 0) applySkillEffects(c, skillIndex);
    }
    if (meleeBasic) {
      const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
      const playerInDome = inDome(c.player);
      const arcTargets = [];
      for (const o of monsters.values()) {
        if (now < o.deadUntil) continue;
        const dx = o.x - origin.x, dy = o.y - origin.y;
        if (dx > 600 || dx < -600 || dy > 600 || dy < -600) continue; // arco 273 + excecao do alvo mirado
        if (domeGate(c, o) || (playerInDome && !o.boss)) continue;
        const d = Math.hypot(dx, dy);
        if (d <= CLASSES[char.classId].range + o.radius + 25 && (d <= 50 || angleDiff(aim, Math.atan2(dy, dx)) <= MELEE_CONE))
          arcTargets.push(o); // posicao do alvo e do servidor, sem excecao do cliente
      }
      if (!arcTargets.length) return send(c, { type: 'error', message: 'Monstro fora de alcance.' });
      for (const target of arcTargets) applyMonsterDamage(c, target, { mult, pet });
      return;
    }
    applyMonsterDamage(c, m, { mult, pet });
  }
  function rejectSkill(c, skillIndex, seq, message) {
    // Rollback da predicao: cliente desfaz mana/cd/buff previstos com o
    // estado autoritativo que vai junto (buffs com remainingMs).
    const now = Date.now();
    send(c, { type: 'skillRejected', seq: seq ?? null, skillIndex, message,
      hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, petFreeSkill: !!c.petFreeSkill,
      skillCdRemainingMs: Math.max(0, Math.round((c.skillReadyAt?.[skillIndex] || 0) - now)),
      serverTime: now, buffs: buffStateFor(c, now) });
    return false;
  }
  function useSkillGate(c, skillIndex, seq = null) {
    const char = storedChar(c);
    const skill = SKILLS[char.classId][skillIndex];
    if (!skill) return rejectSkill(c, skillIndex, seq, 'Skill inválida.');
    if (skill.passive) return rejectSkill(c, skillIndex, seq, `${skill.name} é passiva: já está ativa, sem mana nem cooldown.`);
    if (char.level < skillUnlock(skillIndex, char.accelerated)) return rejectSkill(c, skillIndex, seq, `${skill.name} libera no nível ${skillUnlock(skillIndex, char.accelerated)}.`);
    const now = Date.now();
    c.skillReadyAt = c.skillReadyAt || [0, 0, 0, 0];
    if (now < c.skillReadyAt[skillIndex]) return rejectSkill(c, skillIndex, seq, 'Habilidade em cooldown.');
    if (now < (c.skillGlobalReadyAt || 0)) return rejectSkill(c, skillIndex, seq, 'Aguarde a conjuração anterior.');
    c.skillGlobalReadyAt = now + 300;
    const freeSkill = !!c.petFreeSkill;
    if (!freeSkill && c.player.mana < skill.mana) return rejectSkill(c, skillIndex, seq, 'Mana insuficiente.');
    if (freeSkill) consumePetFreeSkill(c); else c.player.mana -= skill.mana;
    c.lastCombatAt = now;
    c.skillReadyAt[skillIndex] = now + skill.cd * 1000;
    char.skillReadyAt = Array.isArray(char.skillReadyAt) ? char.skillReadyAt : [0, 0, 0, 0];
    char.skillReadyAt[skillIndex] = c.skillReadyAt[skillIndex]; saveSoon(true); // cooldown persiste igual pocao
    c.attackReadyAt = Math.max(c.attackReadyAt || 0, now + 180); // lockout do basico apos skill, igual ao cliente
    c.attackAnimUntil = now + 420;
    send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, petFreeSkill: !!c.petFreeSkill });
    send(c, { type: 'skillAck', seq: seq ?? null, skillIndex, serverTime: now, petFreeSkill: !!c.petFreeSkill, buffs: buffStateFor(c, now) });
    return true;
  }
  function applySkillEffects(c, skillIndex) {
    const char = storedChar(c), skill = SKILLS[char.classId][skillIndex], now = Date.now();
    if (skill.tank) {
      c.tankUntil = now + 4500;
      for (const m of monsters.values()) {
        if (Date.now() < m.deadUntil || m.state === 'return' || monsterMapId(m) !== clientMapId(c) || Math.hypot(m.x - c.player.x, m.y - c.player.y) > 340) continue; // taunt nao puxa mob resetando
        m.targetId = c.id; m.tauntTargetId = c.id; m.tauntUntil = now + 6000;
        if (m.category === 'boss' || m.boss) m.threat.set(c.id, (m.threat.get(c.id) || 0) + 250 + (char.attrs?.defesa || 5) * 8);
      }
    }
    const recordEffectiveSupport = targets => {
      const party = partyOf(c);
      const others = [...new Set((targets || []).filter(t => t && t !== c && t.accountKey).map(t => t.accountKey))];
      if (!party || !others.length) return;
      c.lastSupportAt = now;
      c.lastSupportPartyId = party.id;
      c.lastSupportTargetAccounts = new Set(others);
    };
    if (skill.buff || skill.heart) {
      // Marcelo 16/12: dano 5 min, XP 10 min, party no mesmo mapa no
      // momento da conjuracao. Entrada tardia na party/mapa nao recebe.
      const d = derived(char, effectiveUnlockedMap());
      const casterMap = mapIdAt(c.player.x, c.player.y);
      const party = partyOf(c);
      const targets = party ? [...party.members].map(id => clients.get(id)).filter(o => o?.player && !o.dead && !o.ghostUntil && !o.superseded && o.player.hp > 0 && mapIdAt(o.player.x, o.player.y) === casterMap && inDome(o.player) === inDome(c.player)) : [c];
      if (!targets.includes(c) && !c.dead && !c.ghostUntil && !c.superseded && c.player.hp > 0) targets.push(c);
      const durationMs = skill.buff ? PRIEST_DAMAGE_BUFF_MS : PRIEST_HEART_BUFF_MS;
      const mult = skill.buff ? d.buffMult : d.heartMult;
      const effectiveTargets = [];
      for (const t of targets) {
        const oldMaxHp = t.player.maxHp;
        const applied = applyTimedBuff(t, skill.buff ? 'damage' : 'heart', mult, durationMs, now);
        if (skill.heart) { const tChar = storedChar(t); const newMaxHp = tChar ? effectiveMaxHp(t, tChar) : oldMaxHp; if (!applied.keptStronger && newMaxHp > oldMaxHp) t.player.hp = Math.min(newMaxHp, t.player.hp + (newMaxHp - oldMaxHp)); t.player.maxHp = newMaxHp; }
        if (skill.heart) persistLiveChar(t); // delta de HP gravado ja: restart rapido nao perde o delta
        rememberBuffState(t); // persiste na conjuracao: crash/restart antes do disconnect nao apaga o buff
        if (!applied.keptStronger) effectiveTargets.push(t); // recast fraco nao vira suporte efetivo p/ XP
        send(t, { type: 'priestBuff', kind: skill.buff ? 'damage' : 'heart', mult: applied.mult, until: applied.until,
          durationMs: applied.remainingMs, remainingMs: applied.remainingMs, keptStronger: applied.keptStronger,
          serverTime: now, buffs: buffStateFor(t, now), fromName: c.player.name });
        if (skill.heart) { send(t, { type: 'vitals', hp: Math.round(t.player.hp), maxHp: t.player.maxHp, mana: Math.round(t.player.mana), maxMana: t.player.maxMana, serverTime: now, buffs: buffStateFor(t, now) }); broadcastState(t, true); }
      }
      recordEffectiveSupport(effectiveTargets);
      saveSoon(true); // grava ja o buff de todos os alvos, nao so na desconexao
    }
    if (skill.egide) {
      const wasActive = now < (c.egideUntil || 0);
      c.egideUntil = now + EGIDE_MS; // recast renova, nunca empilha
      const maxHp = effectiveMaxHp(c, char);
      if (!wasActive) c.player.hp = Math.min(maxHp, c.player.hp + (maxHp - c.player.maxHp)); // delta uma vez so
      c.player.maxHp = maxHp;
      persistLiveChar(c); // delta de HP da Egide gravado ja, igual Coracao
      rememberBuffState(c); saveSoon(true);
      send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, serverTime: now, buffs: buffStateFor(c, now) });
      broadcastState(c, true);
    }
    if (skill.louvor) {
      // +15% base de XP +0,05% por Devocao dela e da PT no mesmo mapa,
      // regra dos outros buffs do Sacerdote. 
      const casterMap = mapIdAt(c.player.x, c.player.y);
      const party = partyOf(c);
      const targets = party ? [...party.members].map(id => clients.get(id)).filter(o => o?.player && !o.dead && !o.ghostUntil && !o.superseded && o.player.hp > 0 && mapIdAt(o.player.x, o.player.y) === casterMap && inDome(o.player) === inDome(c.player)) : [c];
      if (!targets.includes(c) && !c.dead && !c.ghostUntil && !c.superseded && c.player.hp > 0) targets.push(c);
      const louvorMult = derived(char, effectiveUnlockedMap()).louvorMult;
      const effectiveTargets = [];
      for (const t of targets) {
        const keptStronger = (t.louvorUntil || 0) > now && (t.louvorMult || 1) > louvorMult;
        if (!keptStronger) { t.louvorUntil = now + LOUVOR_MS; t.louvorMult = louvorMult; effectiveTargets.push(t); } // recast fraco nao rebaixa nem renova buff maior
        rememberBuffState(t);
        send(t, { type: 'priestBuff', kind: 'louvor', mult: t.louvorMult || louvorMult, until: t.louvorUntil,
          durationMs: Math.max(0, t.louvorUntil - now), remainingMs: Math.max(0, t.louvorUntil - now), keptStronger,
          serverTime: now, buffs: buffStateFor(t, now), fromName: c.player.name });
      }
      recordEffectiveSupport(effectiveTargets);
      saveSoon(true);
    }
    if (skill.heal) {
      c.shieldUntil = now + 4200; // escudo so no Sacerdote que conjurou, nao na party curada
      // Cura nao mira morto nem ghost (desconectado em combate): igual ao
      // buff. Sem isso curava cadaver/fantasma e contava suporte efetivo.
      // Marcelo 2026-12-17: o curar do Sacerdote pega todo mundo da PT
      // no mesmo mapa, sem raio de distancia dentro dele, igual ao buff
      // de XP. Outro mapa ou outro lado do domo nao cura. Morto e ghost
      // continuam fora; solo cura so a si.
      const casterMap = mapIdAt(c.player.x, c.player.y);
      const targets = partyOf(c) ? [...partyOf(c).members].map(id => clients.get(id)).filter(o => o?.player && !o.dead && !o.ghostUntil && !o.superseded && o.player.hp > 0 && mapIdAt(o.player.x, o.player.y) === casterMap && inDome(o.player) === inDome(c.player)) : [c];
      if (!targets.includes(c) && !c.dead && !c.ghostUntil && c.player.hp > 0) targets.push(c);
      let healedTotal = 0;
      const healedByTarget = new Map();
      for (const t of targets) {
        const priestDerived = derived(char, effectiveUnlockedMap());
        const healed = Math.max(0, Math.min(t.player.maxHp - t.player.hp, t.player.maxHp * priestDerived.healPct + priestDerived.healFlatBonus));
        t.player.hp += healed; healedTotal += healed; healedByTarget.set(t, healed);
        send(t, { type: 'vitals', hp: Math.round(t.player.hp), maxHp: t.player.maxHp, mana: Math.round(t.player.mana), maxMana: t.player.maxMana, healed: true, serverTime: now, buffs: buffStateFor(t, now) });
        broadcastState(t, true);
      }
      // Suporte efetivo p/ XP: somente HP realmente restaurado em outro
      // membro. Curar alvo cheio ou so a si mesmo nao conta.
      recordEffectiveSupport([...healedByTarget.entries()].filter(([t, healed]) => t !== c && healed > 0).map(([t]) => t));
      // Cura so gera ameaca/contribuicao em boss JA em combate: curar perto
      // de boss idle nao pode agrar nem farmar elegibilidade antes do pull.
      if (healedTotal > 0) for (const m of monsters.values()) {
        const engaged = m.state === 'chase' && (m.targetId || m.hp < m.maxHp || m.threat?.size || m.contribAccount?.size);
        if ((m.category === 'boss' || m.boss) && engaged && Date.now() >= m.deadUntil && Math.hypot(m.x - c.player.x, m.y - c.player.y) <= 700)
          m.threat.set(c.id, (m.threat.get(c.id) || 0) + healedTotal * HEAL_CONTRIBUTION_FACTOR);
        if (m.boss && engaged && Date.now() >= m.deadUntil && inDome(c.player)) {
          const effectiveHealing = [...healedByTarget.entries()]
            .filter(([t, healed]) => healed > 0 && t?.player && inDome(t.player))
            .reduce((sum, [, healed]) => sum + healed, 0);
          if (effectiveHealing > 0) {
            addBossContribution(c, m, effectiveHealing * HEAL_CONTRIBUTION_FACTOR, { healing: effectiveHealing });
            notifyBossContribution(c, m);
          }
        }
      }
    }
  }
  function handleSkill(c, msg) {
    const char = storedChar(c); if (!char || !c.player || c.dead || c.ghostUntil || c.superseded || c.player.hp <= 0) return; // morto/ghost nao conjura
    const skillIndex = int(msg.skillIndex ?? msg.index, 0, 3, -1);
    if (skillIndex < 0) return;
    const skill = SKILLS[char.classId][skillIndex];
    // Cidade segura igual ao basico: skill de dano nao sai nem gasta
    // mana/cd. Cura e bencao do Sacerdote funcionam (sem dano em mob).
    const citySafe = inCity(c.player);
    if (citySafe && !skill.heal && !skill.buff && !skill.heart && !skill.egide && !skill.louvor) return rejectSkill(c, skillIndex, msg.seq, 'Cidade segura.'); // cura e buffs conjuram na cidade, sem dano em mob
    // Apertada ate 250ms antes do cd acabar (cliente libera no relogio
    // dele, servidor comecou o cd no recebimento): entra na fila e sai no
    // instante exato, igual ao basico. Antes era descartada em silencio e
    // o cliente ja tinha gasto mana/cd na previsao.
    const readyAt = c.skillReadyAt?.[skillIndex] || 0, nowQueue = Date.now();
    if (nowQueue < readyAt && readyAt - nowQueue <= 250) {
      c.pendingSkills = c.pendingSkills || [null, null, null, null];
      if (!c.pendingSkills[skillIndex]) {
        c.pendingSkills[skillIndex] = setTimeout(() => {
          c.pendingSkills[skillIndex] = null;
          if (c.player && clients.get(c.id) === c && !c.dead && !c.ghostUntil && !c.superseded && c.player.hp > 0) handleSkill(c, msg); // fila nao conjura ghost/morto
        }, readyAt - nowQueue);
        if (c.pendingSkills[skillIndex].unref) c.pendingSkills[skillIndex].unref();
      }
      return;
    }
    if (!useSkillGate(c, skillIndex, msg.seq)) return;
    const aim = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle : c.player.aimAngle;
    let origin = predictedOrigin(c, msg);
    c.player.aimAngle = aim; c.player.facing = aim;
    // Charge em 10 passos de 23px: passo unico pulava agua/casa/decor.
    // O dano em area e medido da posicao FINAL do avanco (igual ao solo),
    // nao da origem pre-charge, senao a Investida passava pelo mob sem bater.
    if (skill.charge) { for (let step = 0; step < 10; step++) { tryMoveEntity(c.player, Math.cos(aim) * 23, Math.sin(aim) * 23); collideAllSolids(c); } origin = { x: c.player.x, y: c.player.y }; }
    applySkillEffects(c, skillIndex);
    if (skill.egide || skill.louvor || skill.heart) { broadcastState(c, true); return; } // buff puro, sem dano
    if (skill.rain) {
      // Chuva de Flechas / Furia Arcana: circulo no chao no cursor
      // (clampado ao alcance), 5 hits a cada 0,75s em quem estiver
      // dentro em cada hit. Sair do circulo desvia dos hits seguintes.
      // Timers no pendingSkillPoints: desconectar/morrer limpa, sem
      // hit fantasma nem duplicar (gate de mana/cd ja passou uma vez).
      const rain = skill.rain;
      let rx = clamp(num(msg.x, origin.x + Math.cos(aim) * 300), 30, WORLD.w - 30);
      let ry = clamp(num(msg.y, origin.y + Math.sin(aim) * 300), 30, WORLD.h - 30);
      const rd = Math.hypot(rx - origin.x, ry - origin.y), rMax = skill.range; // clamp real: alcance 800
      if (rd > rMax) { rx = origin.x + (rx - origin.x) / rd * rMax; ry = origin.y + (ry - origin.y) / rd * rMax; }
      const rainMap = clientMapId(c);
      sendNearby(rx, ry, { type: 'skillRain', kind: rain.kind, x: Math.round(rx), y: Math.round(ry), r: rain.radius, hits: rain.hits, intervalMs: rain.intervalMs, telegraphMs: rain.telegraphMs || 450, skillIndex, casterId: c.id }, 2600);
      c.pendingSkillPoints = c.pendingSkillPoints || new Set();
      for (let hitIndex = 0; hitIndex < rain.hits; hitIndex++) {
        const timer = setTimeout(() => {
          c.pendingSkillPoints.delete(timer);
          if (!c.player || c.superseded || c.dead || c.ghostUntil || c.player.hp <= 0 || clients.get(c.id) !== c) return;
          if (clientMapId(c) !== rainMap) return; // trocou de mapa: chuva nao atravessa
          for (const m of monsters.values()) {
            if (Date.now() < m.deadUntil || monsterMapId(m) !== rainMap) continue;
            if (Math.hypot(m.x - rx, m.y - ry) > rain.radius + m.radius) continue;
            if (domeGate(c, m) || (inDome(c.player) && !m.boss)) continue;
            applyMonsterDamage(c, m, { mult: skill.mult });
          }
          broadcastState(c, true);
        }, (rain.telegraphMs || 450) + hitIndex * rain.intervalMs); // 1o hit apos telegraph de 0,45s, igual solo/duelo
        if (timer.unref) timer.unref();
        c.pendingSkillPoints.add(timer);
      }
      broadcastState(c, true);
      return;
    }
    if (skill.rect) {
      // Dança das Lâminas (Marcelo 2026-12-17): 1 hit só de 320% num
      // retângulo para frente, 356 de comprimento (dobro do autoataque
      // 178) por 190 de largura, na direção da mira. Servidor valida a
      // geometria orientada; lentidão de 2s mantida.
      const rect = skill.rect, rectMap = clientMapId(c);
      sendNearby(origin.x, origin.y, { type: 'skillRect', x: Math.round(origin.x), y: Math.round(origin.y), angle: aim, length: rect.length, width: rect.width, skillIndex, casterId: c.id }, 2600);
      let hit = false;
      for (const m of monsters.values()) {
        if (Date.now() < m.deadUntil || monsterMapId(m) !== rectMap) continue;
        if (!pointInSkillRect(origin, m, aim, rect)) continue;
        if (domeGate(c, m) || (inDome(c.player) && !m.boss)) continue;
        if (skill.slow && m.state !== 'return') m.slowUntil = Math.max(m.slowUntil || 0, Date.now() + skill.slow * 1000);
        applyMonsterDamage(c, m, { mult: skill.mult });
        hit = true;
      }
      if (!hit) send(c, { type: 'error', message: 'Skill não acertou nenhum alvo.' });
      broadcastState(c, true);
      return;
    }
    // Skill ranged = projetil simulado igual ao solo (flecha forte,
    // leque, gelo com slow, bola de fogo que explode no impacto). Mira manual
    // erra, acerta outro mob no caminho e respeita o tempo de voo.
    if (skill.projectile) {
      const pr = skill.projectile;
      const angles = skill.fan
        ? Array.from({ length: skill.fan }, (_, k) => aim + (k - (skill.fan - 1) / 2) * 0.16)
        : [aim];
      for (const a of angles) {
        spawnServerProjectile({
          kind: 'player', owner: c, r: pr.r, mult: skill.mult, mapId: clientMapId(c),
          explode: skill.explode || 0, slow: skill.slow || 0,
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
      if (!c.player || c.superseded || clients.get(c.id) !== c) return;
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
        if (skill.slow && m.state !== 'return') m.slowUntil = Math.max(m.slowUntil || 0, Date.now() + skill.slow * 1000);
        applyMonsterDamage(c, m, { mult: skill.mult * (skill.chain ? Math.max(0.5, 1 - hit * 0.11) : 1) });
        hit++;
      }
      if (!hit && !skill.heal && !skill.buff && !skill.tank) send(c, { type: 'error', message: 'Skill não acertou nenhum alvo.' });
      broadcastState(c, true);
    };
    // Skill com telegrafo: aviso de 450ms igual ao solo (mob sai da area desvia)
    if (skill.delayMs) {
      c.pendingSkillPoints = c.pendingSkillPoints || new Set();
      const timer = setTimeout(() => { c.pendingSkillPoints.delete(timer); if (!c.player || c.dead || c.ghostUntil || c.superseded || c.player.hp <= 0) return; applyTargets(); }, skill.delayMs);
      if (timer.unref) timer.unref();
      c.pendingSkillPoints.add(timer);
      broadcastState(c, true);
      return;
    }
    applyTargets();
  }


  // ---------- Acoes de item autoritativas (Marcelo 2026-12-16) ----------
  // Navegador so manda a intencao; quem consome, rola RNG e aplica e o
  // servidor. Fortify (falha 15%/30%, cai p/ +9 acima de +10), alicate
  // (40%), socket, sintese, comida, pocao p/ contador e expansao de bau
  // nao acontecem mais no cliente nem pelo snapshot PUT.
  function handleItemAction(c, msg) {
    const char = storedChar(c); if (!char || !c.player) return;
    const account = store.accounts[c.accountKey];
    const action = clean(msg.action, 32);
    const requestId = clean(msg.requestId, 80);
    const reply = (extra = {}) => send(c, { type: 'itemActionResult', action, requestId: requestId || null,
      profile: publicProfile(c.accountKey), revision: account.revision || 0,
      hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, ...extra });
    const fail = message => send(c, { type: 'itemActionResult', action, requestId: requestId || null, ok: false, message,
      profile: publicProfile(c.accountKey), revision: account.revision || 0 });
    // Idempotencia por MAPA de requestIds, nao so o ultimo: replay A-B-A
    // (retry atrasado depois de outra acao) nao pode consumir/rolar de novo.
    if (!isObj(account.server.itemActions)) account.server.itemActions = {};
    if (requestId && account.server.lastItemAction?.requestId === requestId && !account.server.itemActions[requestId])
      account.server.itemActions[requestId] = { at: account.server.lastItemAction.at || Date.now(), result: account.server.lastItemAction.result || null };
    if (requestId && account.server.itemActions[requestId])
      return reply({ ok: true, duplicate: true, result: account.server.itemActions[requestId].result || null });
    account.server.pets = normalizePets(account.server.pets);
    const pets = account.server.pets;
    if (['expandPetInventory', 'petDeposit', 'petWithdraw', 'petAllocateAttr', 'petResetAttrs'].includes(action) && !requestId)
      return fail('Ação do pet precisa de confirmação. Tente de novo.');
    const findOwned = id => {
      const cleanId = sanitizedItemId(id || '');
      if (!cleanId) return null;
      const inv = (char.inventory || []).find(i => i.id === cleanId);
      if (inv) return { item: inv, where: 'inventory' };
      for (const slot of Object.keys(char.equipment || {})) if (char.equipment[slot]?.id === cleanId) return { item: char.equipment[slot], where: 'equipment' };
      const chest = (account.profile.chest.items || []).find(i => i.id === cleanId);
      if (chest) return { item: chest, where: 'chest' };
      const petItem = (pets.inventory.items || []).find(i => i.id === cleanId);
      if (petItem) return { item: petItem, where: 'petInventory' };
      return null;
    };
    // Consumo autoritativo: stack TRAVADO nunca e consumido.
    const consumable = item => !item.locked;
    const consumeStack = (kind, qty = 1, gem = null, gemLevel = null) => {
      let need = qty; const plan = [];
      const order = char.inventory.map((item, i) => ({ item, i }))
        .filter(({ item }) => item.kind === kind && consumable(item) && (!gem || (item.gem === gem && item.gemLevel === gemLevel)))
        .sort((a, b) => a.i - b.i);
      for (const { item, i } of order) {
        if (need <= 0) break;
        const take = Math.min(item.count || 1, need); plan.push([i, take, item]); need -= take;
      }
      if (need > 0) return false;
      // Remocao por identidade: plan vem na ordem da mochila,
      // nao por indice decrescente. Splice pelo indice velho duplicava
      // gema e destruia item alheio (espada/elmo) entre os stacks.
      for (const [, take, item] of plan) {
        lowerLootGuardsForStack(c.accountKey, item, take);
        if ((item.count || 1) > take) item.count -= take;
        else { const at = char.inventory.indexOf(item); if (at >= 0) char.inventory.splice(at, 1); }
      }
      return true;
    };
    const countStack = (kind, gem = null, gemLevel = null) => char.inventory
      .filter(i => i.kind === kind && consumable(i) && (!gem || (i.gem === gem && i.gemLevel === gemLevel)))
      .reduce((n, i) => n + (i.count || 1), 0);
    const roomForItem = (list, capacity, item, quantity) => {
      if (isVisualItem(item)) return physicalCount(list) < capacity || list.some(i => i.id === item.id);
      if (!item.stackable) return physicalCount(list) < capacity;
      let room = Math.max(0, capacity - physicalCount(list)) * stackCapOf(item);
      for (const ex of list) if (ex.stackable && stackKeyOf(ex) === stackKeyOf(item) && (isMaterialKind(item) || !!ex.locked === !!item.locked)) room += Math.max(0, stackCapOf(item) - (ex.count || 1));
      return room >= quantity;
    };
    const addItemToList = (list, item, quantity) => {
      if (!item.stackable) { list.push(item); return item; }
      let remaining = quantity, first = null;
      for (const ex of list) {
        if (!remaining) break;
        if (!ex.stackable || stackKeyOf(ex) !== stackKeyOf(item) || (!isMaterialKind(item) && !!ex.locked !== !!item.locked) || (ex.count || 1) >= stackCapOf(item)) continue;
        const add = Math.min(stackCapOf(item) - (ex.count || 1), remaining);
        ex.count = (ex.count || 1) + add; remaining -= add; first ||= ex;
      }
      while (remaining > 0) {
        const chunk = Math.min(stackCapOf(item), remaining);
        const copy = { ...clone(item), id: first ? newId('item') : item.id, count: chunk };
        if (copy.id !== item.id) registerItem(c.accountKey, copy, 'pet-inventory-split');
        list.push(copy); first ||= copy; remaining -= chunk;
      }
      const normalized = normalizeStackList(list.map(normalizeItem).filter(Boolean));
      list.splice(0, list.length, ...normalized);
      return first;
    };
    const takeItemFromList = (list, item, quantity) => {
      const at = list.indexOf(item); if (at < 0) return null;
      if (!item.stackable || quantity >= (item.count || 1)) { list.splice(at, 1); return item; }
      item.count -= quantity;
      const copy = { ...clone(item), id: newId('item'), count: quantity };
      registerItem(c.accountKey, copy, 'pet-inventory-split');
      return copy;
    };
    const consumePetExpansion = () => {
      if (countStack('pet_inventory_expansion') >= 1) return consumeStack('pet_inventory_expansion', 1);
      const item = pets.inventory.items.find(i => i.kind === 'pet_inventory_expansion' && consumable(i));
      if (!item) return false;
      lowerLootGuardsForStack(c.accountKey, item, 1);
      takeItemFromList(pets.inventory.items, item, 1);
      return true;
    };
    let result = null;
    let itemActionNoChange = false;
    if (action === 'fortify') {
      if (!inCity(c.player)) return fail('Fortificar é no Ferreiro, na cidade.');
      const found = findOwned(msg.itemId);
      if (!found || found.item.kind !== 'equipment' || found.where === 'chest' || found.where === 'petInventory') return fail('Item não encontrado na mochila/equipado.');
      const item = found.item, before = item.fortify || 0;
      if (before >= 15) return fail('Fortificação máxima +15.');
      const next = before + 1, material = next <= 9 ? 'material_tear' : 'material_sun';
      if (countStack(material) < 1) return fail('Material insuficiente.');
      consumeStack(material, 1);
      const failChance = next <= 9 ? 0.15 : 0.30;
      if (rng() >= failChance) { item.fortify = next; result = { ok: true, before, after: next, material }; }
      else { item.fortify = before > 10 ? 9 : before; result = { ok: false, before, after: item.fortify, material, failed: true }; }
    } else if (action === 'removeGem') {
      const found = findOwned(msg.itemId);
      const socketIndex = int(msg.socketIndex, 0, 9, -1);
      if (!found || found.item.kind !== 'equipment' || found.where === 'chest' || found.where === 'petInventory') return fail('Item não encontrado.');
      const gem = found.item.sockets?.[socketIndex];
      if (!gem) return fail('Socket vazio.');
      if (countStack('pliers') < 1) return fail('Você precisa de um Alicate Imperfeito.');
      const gemItem = normalizeItem({ id: newId('item'), kind: 'gem', gem: gem.gem, gemLevel: gem.gemLevel, count: 1, level: 1 });
      // Sem falso-cheia: mochila cheia nao bloqueia se a gema cabe em stack
      // existente ou no bau. Entrega via deliverOrOverflow (mochila -> bau
      // -> overflow) com guarda de entrega: snapshot velho nao apaga a gema.
      consumeStack('pliers', 1);
      found.item.sockets[socketIndex] = null;
      if (rng() < 0.4) { deliverOrOverflow(c.accountKey, gemItem, 1, c.slotIndex); result = { ok: true, gem: gem.gem, gemLevel: gem.gemLevel }; }
      else result = { ok: false, failed: true, gem: gem.gem, gemLevel: gem.gemLevel };
    } else if (action === 'socketGem') {
      const found = findOwned(msg.itemId);
      if (!found || found.item.kind !== 'equipment' || found.where === 'chest' || found.where === 'petInventory') return fail('Item não encontrado.');
      const gemKind = clean(msg.gem, 24), gemLevel = int(msg.gemLevel, 1, 10, 0);
      if (!GEM_DEFS[gemKind] || !gemLevel) return fail('Gema inválida.');
      const empty = (found.item.sockets || []).findIndex(g => !g);
      if (empty < 0) return fail('Sem socket vazio neste item.');
      if (countStack('gem', gemKind, gemLevel) < 1) return fail('Gema não encontrada na mochila.');
      consumeStack('gem', 1, gemKind, gemLevel);
      found.item.sockets[empty] = { gem: gemKind, gemLevel };
      result = { ok: true, socketIndex: empty, gem: gemKind, gemLevel };
    } else if (action === 'synthesize') {
      const gemKind = clean(msg.gem, 24), gemLevel = int(msg.gemLevel, 1, 9, 0);
      if (!GEM_DEFS[gemKind] || !gemLevel) return fail('Gema inválida.');
      if (countStack('gem', gemKind, gemLevel) < 3) return fail('Precisa de 3 gemas iguais do mesmo nível.');
      consumeStack('gem', 3, gemKind, gemLevel);
      const gemItem = normalizeItem({ id: newId('item'), kind: 'gem', gem: gemKind, gemLevel: gemLevel + 1, count: 1, level: 1 });
      // Entrega com guarda (mochila -> bau -> overflow): sintese nunca
      // perde gema por mochila cheia nem por snapshot velho do cliente.
      if (!deliverOrOverflow(c.accountKey, gemItem, 1, c.slotIndex)) {
        // retorno das 3 tambem com guarda/overflow, nada se perde
        deliverOrOverflow(c.accountKey, normalizeItem({ id: newId('item'), kind: 'gem', gem: gemKind, gemLevel, count: 3, level: 1 }), 3, c.slotIndex);
        return fail('Mochila e baú cheios. As 3 gemas voltaram.');
      }
      result = { ok: true, gem: gemKind, gemLevel: gemLevel + 1 };
    } else if (action === 'food') {
      if (Date.now() - (c.lastCombatAt || 0) < 7000 && !inCity(c.player)) return fail('Banquete só fora de combate.');
      if (countStack('food') < 1) return fail('Sem Banquete de Caçador na mochila.');
      consumeStack('food', 1);
      c.player.hp = Math.min(c.player.maxHp, c.player.hp + c.player.maxHp * 0.55);
      char.hp = Math.round(c.player.hp);
      result = { ok: true, hp: Math.round(c.player.hp) };
    } else if (action === 'storePotion') {
      const found = findOwned(msg.itemId);
      if (!found || (found.item.kind !== 'potion_hp' && found.item.kind !== 'potion_mp') || found.where !== 'inventory') return fail('Poção não encontrada na mochila.');
      const kind = found.item.kind === 'potion_hp' ? 'potHp' : 'potMp';
      const qty = Math.max(1, found.item.count || 1);
      char.inventory = char.inventory.filter(i => i.id !== found.item.id);
      char[kind] = (char[kind] || 0) + qty;
      result = { ok: true, kind, quantity: qty, potHp: char.potHp || 0, potMp: char.potMp || 0 };
    } else if (action === 'expandChest') {
      if (countStack('chest_expansion') < 1) return fail('Sem Expansão de Baú na mochila.');
      consumeStack('chest_expansion', 1);
      account.profile.chest.capacity = (account.profile.chest.capacity || CHEST_BASE_CAP) + 1;
      result = { ok: true, capacity: account.profile.chest.capacity };
    } else if (action === 'expandPetInventory') {
      if (pets.inventory.capacity >= PET_INVENTORY_MAX_CAP) return fail('Inventário do pet já está no máximo de 20 espaços.');
      if (!consumePetExpansion()) return fail('Sem Mochila do Companheiro na mochila ou no inventário do pet.');
      pets.inventory.capacity = Math.min(PET_INVENTORY_MAX_CAP, pets.inventory.capacity + 1);
      result = { ok: true, capacity: pets.inventory.capacity };
    } else if (action === 'petDeposit' || action === 'petWithdraw') {
      const found = findOwned(msg.itemId);
      const deposit = action === 'petDeposit';
      if (!found || found.where !== (deposit ? 'inventory' : 'petInventory'))
        return fail(deposit ? 'Item não encontrado na mochila.' : 'Item não encontrado no inventário do pet.');
      const quantity = found.item.stackable ? int(msg.quantity, 1, found.item.count || 1, found.item.count || 1) : 1;
      const dest = deposit ? pets.inventory.items : char.inventory;
      const capacity = deposit ? pets.inventory.capacity : INVENTORY_CAP;
      if (!roomForItem(dest, capacity, found.item, quantity))
        return fail(deposit ? 'Inventário do pet cheio.' : 'Mochila cheia.');
      const source = deposit ? char.inventory : pets.inventory.items;
      const moved = takeItemFromList(source, found.item, quantity);
      addItemToList(dest, moved, quantity);
      result = { ok: true, itemId: moved.id, quantity, capacity: pets.inventory.capacity, used: physicalCount(pets.inventory.items) };
    } else if (action === 'petAllocateAttr') {
      const petType = clean(msg.petType, 48), attr = clean(msg.attr, 24);
      if (!PET_KEYS.has(petType) || !pets.unlocked[petType]) return fail('Pet bloqueado.');
      if (!PET_ATTR_KEYS.includes(attr)) return fail('Atributo do pet inválido.');
      const prog = normalizePetProgressEntry(pets.progress[petType]);
      if (petDerivedAttrs(petType, prog).points < 1) return fail('Sem pontos de atributo do pet.');
      prog.attrs[attr] = (prog.attrs[attr] || 0) + 1;
      pets.progress[petType] = prog;
      result = { ok: true, petType, attr, ...petDerivedAttrs(petType, prog) };
    } else if (action === 'petResetAttrs') {
      const petType = clean(msg.petType, 48);
      if (!PET_KEYS.has(petType) || !pets.unlocked[petType]) return fail('Pet bloqueado.');
      if (pets.active !== petType) return fail('Chame esse pet antes de resetar os pontos.');
      const prog = normalizePetProgressEntry(pets.progress[petType]);
      const refunded = PET_ATTR_KEYS.reduce((n, k) => n + (prog.attrs[k] || 0), 0);
      if (!refunded) {
        itemActionNoChange = true;
        result = { ok: true, petType, refunded: 0, returned: 0, changed: false, resetSeq: pets.attrResetSeq?.[petType] || 0, ...petDerivedAttrs(petType, prog, effectiveUnlockedMap()) };
      } else {
        const wasDown = !!c.player.petDown || (pets.down?.[petType]?.until || 0) > Date.now();
        const hpBefore = Number.isFinite(c.player.petHp) ? c.player.petHp : null;
        for (const k of PET_ATTR_KEYS) prog.attrs[k] = 0;
        pets.progress[petType] = prog;
        if (!isObj(pets.attrResetSeq)) pets.attrResetSeq = {};
        pets.attrResetSeq[petType] = (pets.attrResetSeq[petType] || 0) + 1;
        const vitals = petVitalsDerived(petType, prog, c.player.maxHp || 500, c.player.maxMana || 100);
        if (isObj(pets.vitals?.[petType])) {
          const saved = pets.vitals[petType];
          saved.hp = wasDown ? 0 : Math.min(Math.max(0, Number(saved.hp) || 0), vitals.maxHp);
          saved.mana = Math.min(Math.max(0, Number(saved.mana) || 0), vitals.maxMana);
        }
        if (hpBefore !== null && hpBefore > 0 && !wasDown) {
          c.player.petHp = Math.max(1, Math.min(hpBefore, vitals.maxHp));
          c.player.petMaxHp = vitals.maxHp;
        }
        ensurePetRuntime(c);
        sendPetState(c, true);
        result = { ok: true, petType, refunded, returned: refunded, changed: true, resetSeq: pets.attrResetSeq[petType], ...petDerivedAttrs(petType, prog, effectiveUnlockedMap()) };
      }
    } else if (action === 'petSelect' || action === 'petRecall') {
      if (action === 'petRecall') { pets.active = null; pets.recalled = true; }
      else {
        const petType = clean(msg.petType, 48);
        if (!PET_KEYS.has(petType) || !pets.unlocked[petType]) return fail('Pet bloqueado.');
        pets.active = petType; pets.recalled = false;
      }
      applyPetState(c, { petType: pets.active });
      result = { ok: true, active: pets.active };
    } else return fail('Ação de item desconhecida.');
    if (requestId) {
      account.server.lastItemAction = { requestId, at: Date.now(), result };
      account.server.itemActions[requestId] = { at: Date.now(), action, result };
      const ids = Object.keys(account.server.itemActions);
      if (ids.length > 200) for (const old of ids.sort((a, b) => (account.server.itemActions[a].at || 0) - (account.server.itemActions[b].at || 0)).slice(0, ids.length - 200)) delete account.server.itemActions[old];
    }
    if (itemActionNoChange) {
      // No-op idempotente: grava so o requestId, sem revision, notify ou broadcast.
      saveSoon(true);
      reply({ ok: true, result });
      return;
    }
    account.revision = (account.revision || 0) + 1; account.updatedAt = Date.now();
    const d = derived(char, effectiveUnlockedMap());
    c.player.maxHp = effectiveMaxHp(c, char); c.player.maxMana = d.maxMana;
    c.player.hp = clamp(c.player.hp, 1, c.player.maxHp); c.player.mana = clamp(c.player.mana, 0, d.maxMana);
    syncSummaries(c.accountKey); recomputeLedger(); saveSoon(true);
    reply({ ok: true, result });
    notifyProfile(c.accountKey, 'itemAction', c);
    broadcastState(c, true);
  }

  // ---------- Join e despacho de mensagens WS ----------
  function handleJoin(c, msg) {
    if (c.superseded) return;
    if (c.player) return; // join repetido no mesmo socket nao reseta nem duplica
    // Socket ja amarrado no pre-join a uma conta nao troca de conta no
    // join: token de outra conta aqui e recusado sem sobrescrever nada.
    if ((c.accountKey || c.sessionHash) && (!msg.token || tokenHash(msg.token) !== c.sessionHash)) {
      send(c, { type: 'authError', ...sessionNotice('auth-required') });
      return;
    }
    const gate = (storageError || sessionsLoadError) ? null : completionGateForToken(msg.token);
    if (gate) { send(c, completionRequiredMsg(gate.missingFields, msg.requestId || null)); return; }
    const accountKey = (storageError || sessionsLoadError) ? null
      : accountKeyFromTokenForWs(msg.token, c);
    if (!accountKey) {
      const revoked = revokedSessionForToken(msg.token);
      if (revoked) send(c, { type: 'sessionReplaced', reason: revoked.reason, reasonCode: revoked.reasonCode || sessionReasonCode(revoked.reason), message: sessionReplacedMessage(revoked.reason) });
      else send(c, { type: 'authError', ...sessionNotice('auth-required') });
      try { c.socket.destroy(); } catch { /* ja fechado */ }
      return;
    }
    const account = store.accounts[accountKey];
    syncSummaries(accountKey);
    let slot = Number.isInteger(msg.slotIndex) ? msg.slotIndex : null;
    if (slot === null && msg.name) slot = account.profile.characters.findIndex(ch => ch && ch.name.toLowerCase() === clean(msg.name, 24).toLowerCase());
    if (slot === null || slot < 0 || slot >= MAX_CHARACTER_SLOTS || !account.profile.characters[slot]) {
      const alive = account.profile.characters.map((ch, i) => ch ? { slotIndex: i, name: ch.name, classId: ch.classId, level: ch.level, reviveExtra: !!ch.reviveExtra } : null).filter(Boolean);
      if (alive.length === 1 && slot === null) slot = alive[0].slotIndex;
      else {
        send(c, { type: 'characterRequired', message: 'Escolha um personagem salvo da conta (slotIndex ou nome). O servidor não aceita personagem inventado no join.', characters: alive });
        return;
      }
    }
    const char = account.profile.characters[slot];
    if (!classAllowedForAccount(account, char.classId)) {
      send(c, { type: 'characterRequired', code: 'exclusive_class_forbidden', message: 'Espadachim é classe exclusiva da conta do Marcelo.', characters: [] });
      return;
    }
    // sessao duplicada do mesmo personagem: substitui, herdando fantasma em combate
    let inherited = null;
    for (const other of [...clients.values()]) {
      if (other !== c && other.accountKey === accountKey && !other.player && !other.ghostUntil) {
        supersedeClient(other, 'same-account'); // pre-join velho da mesma conta nao fica atuando guild/mercado
        continue;
      }
      if (other !== c && other.accountKey === accountKey && other.player) {
        if (other.ghostUntil && other.slotIndex !== slot) continue; // ghost de outro slot continua vulneravel: trocar de personagem nao e fuga
        persistLiveChar(other);
        if (other.slotIndex === slot) inherited = { x: other.player.x, y: other.player.y, hp: other.player.hp, mana: other.player.mana, lastCombatAt: other.lastCombatAt || 0, partyId: other.partyId,
          attackReadyAt: other.attackReadyAt || 0, skillReadyAt: other.skillReadyAt ? [...other.skillReadyAt] : [0, 0, 0, 0],
          dashReadyAt: other.dashReadyAt || 0, dashStartAt: other.dashStartAt || 0, dashUntil: other.dashUntil || 0, dashAngle: other.dashAngle || 0,
          petReadyAt: other.petReadyAt || 0, buffUntil: other.buffUntil || 0, buffMult: other.buffMult || 1, heartUntil: other.heartUntil || 0, heartMult: other.heartMult || 1, elixirUntil: other.elixirUntil || 0, shieldUntil: other.shieldUntil || 0, tankUntil: other.tankUntil || 0, egideUntil: other.egideUntil || 0, louvorUntil: other.louvorUntil || 0, louvorMult: other.louvorMult || 1 };
        if (other.duelId) { const duel = duels.get(other.duelId); if (duel) endDuel(duel, duel.a === other.id ? duel.b : duel.a, 'desconectou'); }
        const sameSlotParty = other.slotIndex === slot ? partyOf(other) : null;
        if (sameSlotParty) { // reconectar mantem party e lideranca: transfere a vaga pro id novo
          sameSlotParty.members.delete(other.id); sameSlotParty.members.add(c.id);
          if (sameSlotParty.leaderId === other.id) sameSlotParty.leaderId = c.id;
          c.partyId = sameSlotParty.id; other.partyId = null;
        } else leaveParty(other, false);
        // Heranca capturada: clone velho vira superseded (comando na
        // fila, projetil e persist gateados), recebe o aviso e o socket
        // e destruido. Fantasma herdado sai do mapa junto.
        other.ghostUntil = 0;
        // Reconexao da mesma conta: sem playerLeft intermediario (o
        // contador piscava 2-1-2). O playerJoined logo abaixo troca o
        // remoto velho pelo novo no observador (mesma conta) ja com a
        // contagem final; o cliente velho recebe sessionReplaced igual.
        supersedeClient(other, 'same-account', { suppressLeft: true });
      }
    }
    const d = derived(char, effectiveUnlockedMap());
    c.accountKey = accountKey;
    c.sessionHash = tokenHash(msg.token);
    c.slotIndex = slot;
    c.lastPartyXpHitAt = 0; c.lastPartyXpHitMapId = null; // entrou/trocou: XP da PT so depois de bater
    c.dead = false;
    c.ghostUntil = 0;
    c.sessionStartedAt = Date.now();
    c.lastMoveAt = Date.now(); c.lastDx = 0; c.lastDy = 0; c.moveVx = 0; c.moveVy = 0;
    c.lastCombatAt = inherited?.lastCombatAt || 0;
    if (inherited) {
      c.attackReadyAt = inherited.attackReadyAt; c.skillReadyAt = inherited.skillReadyAt;
      c.dashReadyAt = inherited.dashReadyAt; c.dashStartAt = inherited.dashStartAt;
      c.dashUntil = inherited.dashUntil; c.dashAngle = inherited.dashAngle;
      c.petReadyAt = inherited.petReadyAt; c.buffUntil = inherited.buffUntil; c.buffMult = inherited.buffMult; c.heartUntil = inherited.heartUntil; c.heartMult = inherited.heartMult; c.elixirUntil = inherited.elixirUntil || 0;
      c.shieldUntil = inherited.shieldUntil; c.tankUntil = inherited.tankUntil; c.egideUntil = inherited.egideUntil || 0; c.louvorUntil = inherited.louvorUntil || 0; c.louvorMult = inherited.louvorMult || 1;
    } else {
      const savedRaw = account.server?.buffsBySlot?.[slot];
      const saved = savedRaw && (savedRaw.charCreatedAt == null || savedRaw.charCreatedAt === (char.createdAt ?? null)) ? savedRaw : null;
      if (savedRaw && !saved) delete account.server.buffsBySlot[slot]; // buff de outro personagem do slot nao herda
      if (saved) {
        const nowJoin = Date.now();
        c.buffUntil = saved.buffUntil > nowJoin ? saved.buffUntil : 0; c.buffMult = saved.buffMult || 1;
        c.heartUntil = saved.heartUntil > nowJoin ? saved.heartUntil : 0; c.heartMult = c.heartUntil ? (saved.heartMult || 1) : 1;
        c.elixirUntil = saved.elixirUntil > nowJoin ? saved.elixirUntil : 0;
        c.shieldUntil = saved.shieldUntil > nowJoin ? saved.shieldUntil : 0;
        c.tankUntil = saved.tankUntil > nowJoin ? saved.tankUntil : 0;
        c.egideUntil = saved.egideUntil > nowJoin ? saved.egideUntil : 0;
        c.louvorUntil = saved.louvorUntil > nowJoin ? saved.louvorUntil : 0; c.louvorMult = c.louvorUntil ? (saved.louvorMult || LOUVOR_XP_BASE_MULT) : 1;
      }
    }
    // Cooldown de skill sobrevive reconnect limpo/troca: gravado no
    // personagem (igual pocao); herdado da sessao anterior vence se maior.
    c.skillReadyAt = [0, 1, 2, 3].map(i => Math.max(inherited?.skillReadyAt?.[i] || 0, char.skillReadyAt?.[i] || 0));
    c.player = {
      account: account.login, name: char.name, classId: char.classId, priestBranch: priestBranchOf(char), level: char.level,
      x: inherited ? inherited.x : CITY_CENTER.x + (slot - 1) * 140,
      y: inherited ? inherited.y : CITY_CENTER.y + 360,
      hp: clamp(inherited ? inherited.hp : (char.hp || d.maxHp), 1, effectiveMaxHp(c, char)), maxHp: effectiveMaxHp(c, char),
      mana: clamp(inherited ? inherited.mana : char.mana, 0, d.maxMana), maxMana: d.maxMana,
      facing: char.facing || Math.PI / 2, moveAngle: char.moveAngle || Math.PI / 2, aimAngle: char.aimAngle || Math.PI / 2,
      moving: false, dashing: false, attacking: false,
      petType: null, petX: CITY_CENTER.x, petY: CITY_CENTER.y, petFacing: 0, petMoving: false, petAttacking: false,
    };
    applyPetState(c, { petType: account.server.pets.active });
    refreshGuildMember(accountKey, slot);
    send(c, {
      type: 'welcome', buildId: BUILD_ID, instanceId: INSTANCE_ID, bootAt: BOOT_AT, singleChannel: true, protocol: 2, capabilities: CAPABILITIES, id: c.id, accountId: account.id, unlockedMap: effectiveUnlockedMap(), earnedUnlockedMap: earnedUnlockedMap(), releasedMapCap: releasedMapCap(), map2Locked: effectiveUnlockedMap() < 2, attackSpeedCap: attackSpeedCapForMap(effectiveUnlockedMap()), permadeathEnabled: PERMADEATH_ENABLED, worldScale: WORLD_SCALE, worldScaleVersion: 170, xpCurveVersion: XP_CURVE_VERSION, xpDifficulty: XP_DIFFICULTY, attackSpeedVersion: ATTACK_SPEED_VERSION, attackSpeedCapPerMap: ATTACK_SPEED_CAP_PER_MAP, attackSpeedDexForCap: ATTACK_SPEED_DEX_FOR_CAP, attackSpeedDexCaps: ATTACK_SPEED_DEX_CAPS, attackSpeedMax: ATTACK_SPEED_MAX, attackSpeedMaxMap: ATTACK_SPEED_MAX_MAP, attackSpeedProgression200400600: true,
      mapId: clientMapId(c), player: publicPlayer(c),
      players: [...clients.values()].filter(o => o.player && clientMapId(o) === clientMapId(c) && (!o.superseded || o.ghostUntil) && (o === c || o.accountKey !== accountKey)).map(publicPlayer).filter(Boolean),
      monsters: [...monsters.values()].filter(m => monsterMapId(m) === clientMapId(c)).map(monsterWelcomePublic),
      // Welcome nao vaza o mapa inteiro de drops: so os do proprio jogador
      // (reservado/baú/chave) e drops livres ou ja liberados perto dele.
      drops: Object.values(store.pendingDrops).filter(d => {
        if (mapIdAt(d.x, d.y) !== clientMapId(c)) return false;
        const own = (d.reservedFor || d.ownerAccountKey) === accountKey;
        if (d.bossChest || d.protectedOwner || d.item?.kind === 'character_slot') return own && d.expiresAt > Date.now();
        if (d.expiresAt <= Date.now()) return false;
        if (own) return true;
        if (d.reservedFor && d.reservedUntil > Date.now()) return false;
        return Math.hypot(d.x - c.player.x, d.y - c.player.y) <= 2600;
      }).map(dropPublic),
      bossContribution: contributionForClient(c, bossMonster),
      party: partyPayload(partyOf(c), c), friends: friendsStateFor(c), guild: guildStateFor(accountKey), duel: null, onlineCount: onlineCount(),
      market: marketStateFor(accountKey),
      chat: chatHistory.slice(-CHAT_HISTORY_LIMIT),
      memorial: store.memorial.slice(-50).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, at: m.at })),
      profile: publicProfile(accountKey), revision: account.revision || 0, serverTime: Date.now(), dailyXpBonus: ensureDailyXpBonus(Date.now()), buffs: buffStateFor(c), skillReadyAt: [...(c.skillReadyAt || [0, 0, 0, 0])], petState: petStateFor(c),
    });
    c.mapId = clientMapId(c); broadcastMap(c.mapId, { type: 'playerJoined', player: publicPlayer(c), mapId: c.mapId, onlineCount: onlineCount() }, c.id);
    sendFriends(c); notifyFriendsOf(c);
    if (partyOf(c)) sendParty(partyOf(c)); // membros veem o id novo/lider de volta
    // pendencias da conta: convites de guild e
    // bau de Boss ainda nao aberto sobrevivem a reconexao
    for (const guild of Object.values(store.guilds)) for (const invite of Object.values(guild.invites || {})) {
      if (invite.toAccountKey === accountKey && invite.expiresAt > Date.now()) {
        const from = guild.members[invite.fromAccountKey];
        send(c, { type: 'guildInvite', inviteId: invite.id, guildId: guild.id, guildName: guild.name, fromName: from?.charName || 'Player', expiresAt: invite.expiresAt, invite: { id: invite.id, guildId: guild.id, guildName: guild.name, fromName: from?.charName || 'Player', expiresAt: invite.expiresAt } });
      }
    }
    for (const drop of Object.values(store.pendingDrops)) {
      if (drop.bossChest && drop.reservedFor === accountKey && drop.expiresAt > Date.now())
        send(c, { type: 'bossChest', bossChest: { chestId: drop.id, eligible: true, claimed: false, contributionPct: contributionForClient(c, bossMonster).partyPct, myContributionPct: contributionForClient(c, bossMonster).minePct, items: drop.item ? [clone(drop.item)] : [], label: 'Baú do Chefe' } });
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
    const online = [...clients.values()].find(o => o.player && !o.superseded && o.player.name.toLowerCase() === name);
    if (online) return online.accountKey;
    const entry = Object.entries(store.accounts).find(([, a]) => a.profile.characters.some(ch => ch && ch.name.toLowerCase() === name));
    return entry ? entry[0] : null;
  }
  const notifyAccount = (accountKey, msg) => { for (const o of clients.values()) if (o.accountKey === accountKey && !o.superseded) send(o, msg); };

  function handlePartyTarget(c, msg) {
    const party = partyOf(c); if (!party) return send(c, { type: 'error', message: 'Entre em uma party para marcar alvo.' });
    const netId = clean(msg.netId, 32);
    if (!netId) party.target = null;
    else {
      const m = monsters.get(netId);
      if (!m || monsterMapId(m) !== clientMapId(c)) return send(c, { type: 'error', message: 'Alvo não existe neste mapa.' });
      if (Date.now() < m.deadUntil) return send(c, { type: 'error', message: 'Alvo já morreu. Marque outro.' });
      party.target = { netId, name: m.name, level: m.level, markedBy: c.player.name, at: Date.now() };
    }
    sendParty(party);
    return;
  }
  async function handle(c, msg) {
    await ready;
    if (c.superseded) return; // comando enfileirado de clone velho nao executa
    if (!isObj(msg) || typeof msg.type !== 'string' || msg.type.length > 40) return;
    if (['pickupDrop', 'dropPickup', 'bossChestClaim'].includes(msg.type)) {
      // Coleta nao pode sumir em silencio no rate limit de movimento: ou
      // processa, ou responde recusado e o drop continua no chao.
      if (!rateAllow(c, 'pickup', 120, 1000)) {
        send(c, { type: msg.type === 'bossChestClaim' ? 'error' : 'dropRejected', requestId: msg.requestId || null, dropId: msg.dropId || msg.chestId || null, message: 'Coleta rápida demais. Tente de novo.' });
        return;
      }
    } else if (!rateAllow(c, 'all', 90, 1000)) return;
    if (msg.type === 'join') return handleJoin(c, msg);
    // Token divergente do socket amarrado nunca sobrescreve a amarracao
    // nem atua pela outra conta (pre-join ou ja no mundo).
    if (c.sessionHash && msg.token && tokenHash(msg.token) !== c.sessionHash)
      return send(c, { type: 'authError', ...sessionNotice('auth-required') });
    if (c.sessionHash && !sessionStillValid(c.sessionHash, c.accountKey)) {
      const revoked = revokedSessions.get(c.sessionHash);
      supersedeClient(c, revoked ? revoked.reason : 'session-ended');
      return;
    }
    if (!c.player) {
      // guild/mercado tambem funcionam sem personagem no mundo, com
      // token; ativa a sessao da conta igual ao join.
      if (['guildCreate', 'guildInvite', 'guildRespond', 'guildLeave', 'guildRole', 'guildKick', 'guildTransfer', 'guildDissolve', 'guildPromote', 'guildDemote', 'guildSync', 'marketList', 'marketCreate', 'marketCancel', 'marketBuy', 'marketSync', 'syncRequest', 'useCharacterSlotItem'].includes(msg.type)) {
        if (!msg.token && !c.sessionHash)
          return send(c, { type: 'authError', ...sessionNotice('auth-required') });
        const gate = msg.token ? completionGateForToken(msg.token)
          : (c.accountKey && store.accounts[c.accountKey] && accountMissingFields(store.accounts[c.accountKey]).length
            ? { missingFields: accountMissingFields(store.accounts[c.accountKey]) } : null);
        if (gate) return send(c, completionRequiredMsg(gate.missingFields, msg.requestId || null));
        const boundToken = msg.token || null;
        const accountKey = boundToken
          ? ((storageError || sessionsLoadError) ? null
            : accountKeyFromTokenForWs(boundToken, c, { supersedeSameTokenClients: true }))
          : c.accountKey;
        if (!accountKey || (c.accountKey && accountKey !== c.accountKey)) {
          const revoked = revokedSessionForToken(msg.token);
          return send(c, revoked ? { type: 'sessionReplaced', reason: revoked.reason, reasonCode: revoked.reasonCode || sessionReasonCode(revoked.reason), message: sessionReplacedMessage(revoked.reason) } : { type: 'authError', ...sessionNotice('auth-required') });
        }
        if (!c.accountKey) { c.accountKey = accountKey; c.sessionHash = tokenHash(boundToken); }
      } else return;
    }
    const accountKey = c.accountKey;
    if (accountKey && store.accounts[accountKey] && !accountProfileComplete(store.accounts[accountKey]))
      return send(c, completionRequiredMsg(accountMissingFields(store.accounts[accountKey]), msg.requestId || null));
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
      case 'petCommand': return handlePetCommand(c, msg);
      case 'itemAction': return handleItemAction(c, msg);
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
        if (want('market')) send(c, { type: 'marketState', requestId: msg.requestId || null, ...marketStateFor(accountKey) });
        if (want('duel')) send(c, { type: 'duelState', requestId: msg.requestId || null, duel: c.player ? duelStateFor(c) : null });
        if (msg.type === 'syncRequest' && want('party')) send(c, { type: 'party', party: partyPayload(partyOf(c)) });
        if (msg.type === 'syncRequest' && want('friends')) sendFriends(c);
        if (msg.type === 'syncRequest' && want('bossChest')) {
          const drop = Object.values(store.pendingDrops).find(d => d.bossChest && d.reservedFor === accountKey && d.expiresAt > Date.now());
          if (drop) send(c, { type: 'bossChest', bossChest: { chestId: drop.id, eligible: true, claimed: false, contributionPct: contributionForClient(c, bossMonster).partyPct, myContributionPct: contributionForClient(c, bossMonster).minePct, items: drop.item ? [clone(drop.item)] : [], label: 'Baú do Chefe' } });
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
        if (!isObj(char.potReadyAt)) char.potReadyAt = {};
        c.potReadyAt[kind] = Math.max(c.potReadyAt[kind] || 0, char.potReadyAt[kind] || 0);
        const vitalsNow = rejected => ({ type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana, potHp: char.potHp || 0, potMp: char.potMp || 0, potionKind: kind, potionRejected: !!rejected });
        if (now < (c.potReadyAt[kind] || 0)) { send(c, vitalsNow(true)); return send(c, { type: 'error', message: 'Poção em cooldown (10s).' }); }
        if ((char[kind] || 0) < 1) { send(c, vitalsNow(true)); return send(c, { type: 'error', message: 'Sem poção.' }); }
        char[kind]--;
        lowerLootGuardsForPotion(accountKey, c.slotIndex, kind, char[kind]);
        c.potReadyAt[kind] = now + 10000; char.potReadyAt[kind] = c.potReadyAt[kind];
        if (kind === 'potHp') c.player.hp = Math.min(c.player.maxHp, c.player.hp + c.player.maxHp * 0.32);
        else c.player.mana = Math.min(c.player.maxMana, c.player.mana + c.player.maxMana * 0.4);
        bumpRevisionLight(accountKey, 'potion');
        saveSoon();
        send(c, vitalsNow(false));
        broadcastState(c, true);
        return;
      }
      case 'useElixir': {
        // Elixir autoritativo: servidor consome 1 da mochila do personagem
        // online e aplica +30% de dano por 30 min (pet fora). Usar de novo
        // consome outro e RENOVA o prazo a partir de agora: nunca soma
        // tempo nem empilha multiplicador. requestId idempotente:
        // retry/duplo clique com o mesmo id nao consome outro.
        const char = storedChar(c); if (!char) return;
        const account = store.accounts[accountKey];
        const now = Date.now();
        const requestId = clean(msg.requestId, 80);
        const reply = (extra = {}) => send(c, { type: 'elixirBuff', requestId: requestId || null, mult: ELIXIR_MULT,
          remainingMs: Math.max(0, Math.round((c.elixirUntil || 0) - Date.now())), durationMs: ELIXIR_MS,
          serverTime: Date.now(), buffs: buffStateFor(c), profile: publicProfile(accountKey), revision: account.revision || 0, ...extra });
        if (requestId && account.server.lastElixirUse?.requestId === requestId) { reply({ duplicate: true }); return; }
        const idx = (char.inventory || []).findIndex(i => i.kind === 'elixir_damage' && (i.count || 1) > 0);
        if (idx < 0) { send(c, { type: 'error', message: 'Sem Elixir de Dano na mochila.', requestId: requestId || null, serverTime: now, buffs: buffStateFor(c, now) }); return; }
        const item = char.inventory[idx];
        if ((item.count || 1) > 1) item.count--; else char.inventory.splice(idx, 1);
        lowerLootGuardsForStack(accountKey, item, 1);
        c.elixirUntil = now + ELIXIR_MS;
        rememberBuffState(c); // persiste ja: relog/restart dentro do prazo mantem o buff
        if (requestId) account.server.lastElixirUse = { requestId, at: now };
        account.revision = (account.revision || 0) + 1; account.updatedAt = now;
        syncSummaries(accountKey); recomputeLedger(); saveSoon(true);
        reply();
        notifyProfile(accountKey, 'elixir', c);
        return;
      }
      case 'pickupDrop': case 'dropPickup': case 'bossChestClaim': {
        const isChestClaim = msg.type === 'bossChestClaim';
        const drop = store.pendingDrops[clean(msg.dropId || msg.chestId, 80)];
        const fail = message => {
          // Nenhuma rejeicao de coleta silenciosa, mesmo sem requestId.
          send(c, { type: isChestClaim ? 'error' : 'dropRejected', requestId: msg.requestId || null, dropId: msg.dropId || msg.chestId || null, message });
        };
        if (!drop) return fail(isChestClaim ? 'Baú do Chefe não encontrado ou já aberto.' : 'Drop não encontrado.');
        if (isChestClaim && !drop.bossChest) return fail('Esse drop não é o Baú do Chefe.');
        const protectedKey = drop.protectedOwner || drop.item?.kind === 'character_slot';
        if (!protectedKey && drop.expiresAt < Date.now()) { delete store.pendingDrops[drop.id]; recomputeLedger(); return fail('Drop expirou.'); }
        if (protectedKey && (drop.reservedFor || drop.ownerAccountKey) !== accountKey) return fail('Chave do Novo Herói protegida para o dono do drop.');
        if (drop.reservedUntil > Date.now() && drop.reservedFor && drop.reservedFor !== accountKey) return fail('Drop reservado para o dono dele.');
        if (drop.bossChest && drop.reservedFor !== accountKey) return fail('Baú individual de outro jogador.');
        // bau do Boss abre pelo painel (individual e reservado); drop comum exige proximidade
        if (!isChestClaim && mapIdAt(drop.x, drop.y) !== clientMapId(c)) return fail('Drop em outro mapa.');
        if (!isChestClaim && Math.hypot(drop.x - c.player.x, drop.y - c.player.y) > 140) return fail('Longe demais do drop.');
        const char = storedChar(c); if (!char) return fail('Personagem não encontrado.');
        let reward, destination = 'counter';
        if (drop.type === 'potHp' || drop.type === 'potMp') {
          char[drop.type] = (char[drop.type] || 0) + 1;
          reward = { rewardId: 'drop:' + drop.id, potions: { [drop.type]: 1 } };
        } else {
          destination = deliverToAccount(accountKey, drop.item, drop.item.count || 1, c.slotIndex);
          if (!destination) return fail('Mochila e baú cheios.');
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
        const claimed = { requestId: msg.requestId || null, dropId: drop.id, label: drop.label, destination, reward,
          profile: publicProfile(accountKey), revision: account.revision, slotIndex: c.slotIndex,
          potHp: char.potHp || 0, potMp: char.potMp || 0, lootGuardId: guard?.id || null };
        broadcastMap(mapIdAt(drop.x, drop.y), { type: 'dropRemoved', dropId: drop.id, pickerId: c.id });
        send(c, { type: 'dropPicked', dropId: drop.id, label: drop.label, destination });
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

      case 'friendAdd': {
        if (!rateAllow(c, 'friendAdd', 20, 60000) || !rateAllowAccount(c.accountKey, 'friendAdd', 20, 60000)) return send(c, { type: 'error', message: 'Muitas tentativas. Espere um pouco.' });
        const code = String(msg.code || '').replace(/\D/g, '');
        if (!/^\d{7}$/.test(code)) return send(c, { type: 'error', message: 'Código de amigo precisa ter 7 dígitos.' });
        const me = storedChar(c); if (!me) return send(c, { type: 'error', message: 'Personagem não encontrado.' });
        ensureFriendCodes();
        if (code === me.friendCode) return send(c, { type: 'error', message: 'Esse é o seu próprio código.' });
        const target = findCharacterByFriendCode(code);
        if (!target) return send(c, { type: 'error', message: 'Nenhum personagem com esse código.' });
        if ((me.friends || []).some(f => f.accountKey === target.accountKey && f.slotIndex === target.slotIndex))
          return send(c, { type: 'error', message: target.char.name + ' já é seu amigo.' });
        const now = Date.now();
        me.friends = [...(me.friends || []), { accountKey: target.accountKey, slotIndex: target.slotIndex, code, addedAt: now }];
        target.char.friends = [...(target.char.friends || []).filter(f => !(f.accountKey === c.accountKey && f.slotIndex === c.slotIndex)),
          { accountKey: c.accountKey, slotIndex: c.slotIndex, code: me.friendCode, addedAt: now }];
        saveSoon(true); sendFriends(c); notifyFriendsOf(c);
        send(c, { type: 'info', message: target.char.name + ' adicionado aos amigos.' });
        return;
      }
      case 'friendRemove': {
        const code = String(msg.code || '').replace(/\D/g, '');
        const me = storedChar(c); if (!me) return;
        const ref = (me.friends || []).find(f => f.code === code);
        me.friends = (me.friends || []).filter(f => f.code !== code);
        if (ref) { const other = store.accounts[ref.accountKey]?.profile?.characters?.[ref.slotIndex];
          if (other) other.friends = (other.friends || []).filter(f => !(f.accountKey === c.accountKey && f.slotIndex === c.slotIndex)); }
        saveSoon(true); sendFriends(c); notifyFriendsOf(c);
        return;
      }
      case 'friendsSync': { sendFriends(c); return; }
      case 'inspectPlayer': { handleInspectPlayer(c, msg); return; }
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
        if (!party) { party = { id: newId('party'), leaderId: from.id, members: new Set([from.id]), target: null }; parties.set(party.id, party); from.partyId = party.id; }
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
      case 'partyItemSend': {
        if (!rateAllow(c, 'partyItemSend', 20, 60000)) return send(c, { type: 'partyItemResult', requestId: msg.requestId || null, ok: false, status: 'rejected', message: 'Envios demais. Espere um pouco.' });
        createPartyItemOffer(c, msg);
        return;
      }
      case 'partyItemRespond': { respondPartyItemOffer(c, msg); return; }
      case 'partyItemCancel': {
        const offer = partyItemOffers.get(String(msg.offerId || ''));
        if (offer && offer.fromId === c.id && offer.status === 'pending')
          finishPartyItemOffer(offer, 'cancelled', 'Envio cancelado por ' + offer.fromName + '.');
        return;
      }
      case 'duelInvite': {
        if (!rateAllow(c, 'duelInvite', 10, 60000)) return sendSpecificError('duelError', 'Convites de duelo demais.');
        let target = clients.get(String(msg.targetId || ''));
        if (!target && msg.targetName) target = [...clients.values()].find(o => o.player && o.player.name.toLowerCase() === clean(msg.targetName, 24).toLowerCase());
        if (!target || target.id === c.id || !target.player) return sendSpecificError('duelError', 'Jogador não encontrado online.');
        if (clientMapId(c) !== clientMapId(target)) return sendSpecificError('duelError', 'Duelo só no mesmo mapa.');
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
        if (!from?.player || clientMapId(c) !== clientMapId(from) || inCity(c.player) || inCity(from.player) || Math.hypot(c.player.x - from.player.x, c.player.y - from.player.y) > 900) return sendSpecificError('duelError', 'Duelo só fora da cidade, no mesmo mapa, perto um do outro.');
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
        return handleAttack(c, { targetType: 'player', targetId: opponentId, skillIndex: Number.isInteger(msg.skillIndex) ? msg.skillIndex : Number.isInteger(msg.index) ? msg.index : msg.kind === 'skill' ? 0 : -1, aimAngle: msg.aimAngle, x: msg.x, y: msg.y, seq: msg.seq, predicted: msg.predicted });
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
          if (c.superseded || !sessionStillValid(c.sessionHash, accountKey)) return { ok: false, reason: sessionReplacedMessage('session-ended') };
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
      // ----- Vendedor: vendas em Glorys -----
      case 'marketList': {
        send(c, { type: 'market', ...marketStateFor(accountKey) });
        return send(c, { type: 'marketState', requestId: msg.requestId || null, ...marketStateFor(accountKey) });
      }
      case 'marketCreate': case 'marketCancel': case 'marketBuy': {
        if (!rateAllow(c, 'market', 30, 60000)) return sendSpecificError('marketError', 'Operações de mercado demais. Espere um pouco.');
        const result = await commit(() => {
          if (c.superseded || !sessionStillValid(c.sessionHash, accountKey)) return { ok: false, reason: sessionReplacedMessage('session-ended') };
          if (msg.type === 'marketCreate') return marketCreateListing(accountKey, { slotIndex: c.slotIndex ?? (Number.isInteger(msg.slotIndex) ? msg.slotIndex : null), sourceType: msg.sourceType, itemId: msg.itemId || msg.item?.id, quantity: msg.quantity, priceGlorys: msg.priceGlorys, requestId: msg.requestId || null });
          if (msg.type === 'marketCancel') return marketCancelListing(accountKey, clean(msg.listingId, 80));
          return marketBuyListing(accountKey, { listingId: clean(msg.listingId, 80), slotIndex: c.slotIndex ?? (Number.isInteger(msg.slotIndex) ? msg.slotIndex : null) });
        }, { marketTransaction: true, accountKey });
        if (!result.ok) return sendSpecificError('marketError', result.reason);
        const listings = marketListingsPublic();
        send(c, { type: 'market', listings, glorys: gloryBalanceOf(store.accounts[accountKey]), feePercent: MARKET_FEE_PERCENT, result });
        if (msg.type === 'marketCreate' && result.listing)
          send(c, { type: 'marketCreated', requestId: msg.requestId || null, listing: result.listing, glorys: result.glorys });
        if (msg.type === 'marketCancel')
          send(c, { type: 'marketCancelled', requestId: msg.requestId || null, listingId: result.listingId, returned: result.returned || null, lootGuardId: result.lootGuardId || null, glorys: result.glorys });
        if (msg.type === 'marketBuy' && result.completed) {
          send(c, { type: 'marketSold', requestId: msg.requestId || null, listingId: result.listingId, priceGlorys: result.priceGlorys, feeGlorys: result.feeGlorys, sellerNetGlorys: result.sellerNetGlorys, glorys: result.buyerGlorys, received: result.buyerReceived, lootGuardId: result.lootGuardId || null, itemLabel: result.itemLabel });
          if (result.sellerAccountKey && result.sellerAccountKey !== accountKey)
            notifyAccount(result.sellerAccountKey, { type: 'marketSold', listingId: result.listingId, priceGlorys: result.priceGlorys, feeGlorys: result.feeGlorys, sellerNetGlorys: result.sellerNetGlorys, glorys: result.sellerGlorys, itemLabel: result.itemLabel });
        }
        broadcast({ type: 'marketChanged' }, c.id);
        broadcast({ type: 'marketState', listings, feePercent: MARKET_FEE_PERCENT }, c.id);
        send(c, { type: 'marketState', ...marketStateFor(accountKey) });
        return;
      }
      case 'npcBuyPotion': {
        if (!c.player || !inCity(c.player)) return sendSpecificError('marketError', 'Poção do Vendedor é na cidade.');
        if (!rateAllow(c, 'market', 30, 60000)) return sendSpecificError('marketError', 'Operações de mercado demais. Espere um pouco.');
        const result = await commit(() => {
          if (c.superseded || !sessionStillValid(c.sessionHash, accountKey)) return { ok: false, reason: sessionReplacedMessage('session-ended') };
          return npcBuyPotion(accountKey, { kind: msg.kind, quantity: msg.quantity, slotIndex: c.slotIndex ?? (Number.isInteger(msg.slotIndex) ? msg.slotIndex : null), requestId: msg.requestId || null });
        }, { marketTransaction: true, accountKey });
        if (!result.ok) return sendSpecificError('marketError', result.reason);
        send(c, { type: 'npcPotionBought', requestId: msg.requestId || null, duplicate: !!result.duplicate,
          kind: result.kind, quantity: result.quantity, priceGlorys: result.priceGlorys,
          glorys: result.glorys, potHp: result.potHp, potMp: result.potMp });
        send(c, { type: 'marketState', ...marketStateFor(accountKey) });
        return;
      }
      case 'useCharacterSlotItem': {
        if (!rateAllow(c, 'characterSlot', 30, 60000)) return sendSpecificError('characterSlotError', 'Uso de chave rápido demais. Espere um pouco.');
        const result = await commit(() => {
          if (c.superseded || !sessionStillValid(c.sessionHash, accountKey)) return { ok: false, reason: sessionReplacedMessage('session-ended') };
          return useCharacterSlotItem(accountKey, { itemId: msg.itemId || msg.item?.id || null, slotIndex: c.slotIndex ?? (Number.isInteger(msg.slotIndex) ? msg.slotIndex : null), requestId: msg.requestId || null });
        });
        if (!result.ok) return sendSpecificError('characterSlotError', result.reason);
        send(c, { type: 'characterSlotUsed', requestId: msg.requestId || null, duplicate: !!result.duplicate, characterSlotsUnlocked: result.characterSlotsUnlocked, characterSlotsMax: result.characterSlotsMax, profile: result.profile, revision: result.revision });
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
    const agility = monsterAgilityDerived(plan.type, plan.level, plan.category);
    m.agility = agility.agility; m.agilityMoveMult = agility.moveMult; m.agilityAttackMult = agility.attackMult; m.attackCooldownMs = agility.attackCooldownMs;
    m.speed = base.speed * MONSTER_CATEGORIES[plan.category].speed * agility.moveMult;
    m.range = base.range; m.radius = base.radius * MONSTER_CATEGORIES[plan.category].radius;
    m.attackCd = agility.attackCooldownMs / 1000; m.windup = base.windup; m.ranged = !!base.ranged; m.nextAttackAt = 0;
    m.aggro = (base.aggro + plan.level * 1.2) * (MONSTER_CATEGORIES[plan.category].aggroMult || 1);
    m.deadUntil = 0; m.killerId = null; m.targetId = null; m.pendingAttack = null;
    clearMonsterRespawn(m);
    m.pendingSpawn = null; m.deathX = null; m.deathY = null; m.respawnRetries = 0; m.state = 'idle'; m.wanderTarget = null; m.wanderTargetAt = 0; m.wanderMoving = false; m.returnStuckMs = 0; m.wanderPauseUntil = Date.now() + 400 + rng() * 3000; // respawn com pausa aleatoria
    m.syncGen = (m.syncGen || 0) + 1; // identidade nova: proximo sync vai cheio
    m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear(); m.threat = new Map(); m.tauntUntil = 0; m.tauntTargetId = null; m.slowUntil = 0; m.petRootUntil = 0; m.petMarkUntil = 0; m.petVenomUntil = 0; m.petSkillTauntOwnerId = null; m.petSkillTauntUntil = 0; m.dashHitAt = 0; m.dashHitBy = null;
  }
  // ---------- Tick autoritativo: monstros, regen, expiracoes, fantasma ----------
  // Projéteis autoritativos: mesmo modelo do solo (segmento do passo, raio,
  // vida = alcance/velocidade). Passo curto de 25ms para o acerto não ficar
  // quantizado no tick de monstros de 100ms.
  const serverProjectiles = [];
  let lastProjectileAt = Date.now();
  function spawnServerProjectile(pr) { serverProjectiles.push(pr); }
  function projectileFirstBody(pr, prevX, prevY, now) {
    const mapId = pr.mapId || mapIdAt(prevX, prevY);
    let best = null;
    const consider = (kind, x, y, radius, ref) => {
      if (!Number.isFinite(x) || !Number.isFinite(y)) return;
      const reach = pr.r + radius;
      if (x < Math.min(prevX, pr.x) - reach || x > Math.max(prevX, pr.x) + reach
        || y < Math.min(prevY, pr.y) - reach || y > Math.max(prevY, pr.y) + reach) return;
      const t = projectileSegmentHitT(x, y, prevX, prevY, pr.x, pr.y, reach);
      if (t !== null && (!best || t < best.t)) best = { kind, x, y, radius, ref, t };
    };
    for (const m of monsters.values()) {
      if (now < m.deadUntil || monsterMapId(m) !== mapId) continue;
      if (pr.kind === 'enemy' && m.netId === pr.monsterNetId) continue; // atirador nao se bloqueia
      consider('monster', m.x, m.y, m.radius || 22, m);
    }
    for (const c of clients.values()) {
      if (!c.player || c.dead || (c.superseded && !c.ghostUntil) || clientMapId(c) !== mapId) continue;
      // Player atirador nao se bloqueia; dono na frente do pet bloqueia.
      if (!(pr.kind === 'player' && pr.owner === c))
        consider('player', c.player.x, c.player.y, 23, c);
      // Pet atirador nao se bloqueia; qualquer outro pet bloqueia.
      if (c.player.petType && !c.player.petDown && !(pr.kind === 'pet' && pr.owner === c))
        consider('pet', c.player.petX, c.player.petY, 20, c);
    }
    if (best) {
      best.impactX = prevX + (pr.x - prevX) * best.t;
      best.impactY = prevY + (pr.y - prevY) * best.t;
    }
    return best;
  }
  function stepServerProjectiles() {
    const now = Date.now();
    const dt = clamp((now - lastProjectileAt) / 1000, 0, 0.05);
    lastProjectileAt = now;
    if (!serverProjectiles.length) return;
    for (const pr of serverProjectiles) {
      if ((pr.kind === 'player' || pr.kind === 'pet') && pr.owner?.superseded) { pr.life = 0; continue; }
      const prevX = pr.x, prevY = pr.y;
      pr.x += pr.vx * dt; pr.y += pr.vy * dt; pr.life -= dt;
      if (pr.kind === 'player' && pr.duelTargetId) {
        const target = clients.get(pr.duelTargetId), caster = pr.owner;
        const duel = duels.get(pr.duelId);
        if (!duel || !caster?.player || !target?.player || caster.duelId !== pr.duelId || target.duelId !== pr.duelId
          || clientMapId(caster) !== clientMapId(target) || inCity(caster.player) || inCity(target.player)) { pr.life = 0; continue; }
      }
      const hit = projectileFirstBody(pr, prevX, prevY, now);
      if (!hit) continue;
      pr.x = hit.impactX; pr.y = hit.impactY; pr.life = 0;
      if (pr.kind === 'enemy') {
        // Primeiro corpo apanha: pet na frente protege o dono mesmo fora
        // do modo Protecao; outro mob bloqueia sem dano amigo.
        if (hit.kind === 'pet') damagePet(hit.ref, pr.damage, pr.source, pr.sourceLevel, { boss: pr.boss, category: pr.category });
        else if (hit.kind === 'player' && !inCity(hit.ref.player))
          damagePlayer(hit.ref, pr.damage, pr.source, pr.sourceLevel, { boss: pr.boss, category: pr.category, monsterNetId: pr.monsterNetId });
        continue;
      }
      const c = pr.owner;
      if (!c?.player) continue;
      if (pr.duelTargetId) {
        // So o duelista apanha, e so se ele for o primeiro corpo.
        if (hit.kind === 'player' && hit.ref.id === pr.duelTargetId) {
          const char = storedChar(c);
          if (char) {
            c.lastCombatAt = now;
            damagePlayer(hit.ref, duelDamageAmount(c, char, pr.mult || 1), 'duelo com ' + char.name, null, { duel: true });
            if (pr.slow) applyDuelSlow(c, hit.ref, pr.slow);
          }
        }
        continue;
      }
      if (pr.explode) {
        // Bola de Fogo para no primeiro corpo e explode nesse impacto;
        // area explode+raio do mob, domo respeitado alvo a alvo.
        for (const x of monsters.values()) {
          if (now < x.deadUntil || monsterMapId(x) !== (pr.mapId || mapIdAt(pr.x, pr.y))) continue;
          const edx = x.x - pr.x, edy = x.y - pr.y, er = pr.explode + x.radius;
          if (edx * edx + edy * edy >= er * er) continue;
          if (domeGate(c, x) || (inDome(c.player) && !x.boss)) continue;
          if (pr.slow && x.state !== 'return') x.slowUntil = Math.max(x.slowUntil || 0, now + pr.slow * 1000);
          applyMonsterDamage(c, x, { mult: pr.mult || 1, pet: pr.kind === 'pet', petSkill: !!pr.petSkill });
        }
      } else if (hit.kind === 'monster') {
        const m = hit.ref;
        // Domo igual ao solo: sem dano fora da regra, projétil consome.
        if (!domeGate(c, m) && !(inDome(c.player) && !m.boss)) {
          if (pr.slow && m.state !== 'return') m.slowUntil = Math.max(m.slowUntil || 0, now + pr.slow * 1000);
          applyMonsterDamage(c, m, { mult: pr.mult || 1, pet: pr.kind === 'pet', petSkill: !!pr.petSkill });
        }
      }
      // Player/pet na frente: para sem dano em quem esta atras.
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
    if (tickCount % 10 === 0) ensureDailyXpBonus(now, { announce: true });
    // Expiracao derruba o WS sozinha (sem esperar comando): varre as
    // sessoes a cada ~500ms; prune avisa e supersede os clones vencidos.
    if (tickCount % 5 === 0 && pruneSessions(now)) persistSessionsQuiet();
    // Presenca do mapa inteiro (minimapa) a cada ~1s mesmo parado:
    // recupera playerJoined perdido em troca local de mapa.
    if (tickCount % 10 === 0) for (const c of clients.values()) if (c.player && !c.ghostUntil && !c.superseded) broadcastState(c);
    if (tickCount % 200 === 0) {
      // Duas passadas: primeiro poda quem caiu/expirou, depois conta e
      // envia. Contar antes da poda sobrescrevia a contagem certa com
      // valor velho maior nos clientes que sobraram.
      for (const c of [...clients.values()]) {
        if (c.ghostUntil) continue;
        if (c.socket?.destroyed) { const hadPlayer = !!c.player; if (hadPlayer) persistLiveChar(c); leaveParty(c); clients.delete(c.id); if (hadPlayer) broadcastMap(clientMapId(c), { type: 'playerLeft', id: c.id, reason: 'disconnect', onlineCount: onlineCount() }); continue; }
        if (c.sessionHash && !sessionStillValid(c.sessionHash, c.accountKey)) { const revoked = revokedSessions.get(c.sessionHash); supersedeClient(c, revoked ? revoked.reason : 'session-ended'); continue; } // logout/revogacao/expiracao derruba o clone
        if (!c.player && now - (c.joinedAt || now) > 15000) { try { c.socket.destroy(); } catch {} continue; }
        if (now - (c.lastSeenAt || now) > 70000) { try { c.socket.destroy(); } catch {} continue; }
      }
      const onlineNow = onlineCount();
      for (const c of clients.values()) {
        if (c.ghostUntil || c.superseded || c.socket?.destroyed) continue;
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
      if (c.superseded && !c.ghostUntil) continue; // clone velho fora do tick; fantasma substituido segue vulneravel
      players.push(c);
      if (c.player.x < pMinX) pMinX = c.player.x;
      if (c.player.x > pMaxX) pMaxX = c.player.x;
      if (c.player.y < pMinY) pMinY = c.player.y;
      if (c.player.y > pMaxY) pMaxY = c.player.y;
    }
    // domo do Boss: contagem de 10s por jogador; sair cancela
    for (const c of players) {
      if (c.superseded) continue;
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
        broadcastMap(clientMapId(c), { type: 'playerLeft', id: c.id, reason: 'disconnect', onlineCount: onlineCount() });
        saveSoon(true);
      }
    }
    // regen fora de combate (7s) ou na cidade, igual ao cliente
    for (const c of players) {
      if (c.superseded) continue;
      if (c.egideUntil && now >= c.egideUntil) { c.egideUntil = 0; syncEgideVitals(c); rememberBuffState(c); }
      if (c.heartUntil && now >= c.heartUntil) { c.heartUntil = 0; c.heartMult = 1; syncEgideVitals(c); rememberBuffState(c); }
      if (now - (c.lastCombatAt || 0) > 7000 || inCity(c.player)) {
        const mult = inCity(c.player) ? 5 : 1;
        const hpBefore = c.player.hp, manaBefore = c.player.mana;
        c.player.hp = Math.min(c.player.maxHp, c.player.hp + c.player.maxHp * 0.007 * mult * dt);
        c.player.mana = Math.min(c.player.maxMana, c.player.mana + c.player.maxMana * 0.018 * mult * dt);
        if (tickCount % 10 === 0 && (Math.abs(c.player.hp - hpBefore) > 0.01 || Math.abs(c.player.mana - manaBefore) > 0.01))
          send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp, mana: Math.round(c.player.mana), maxMana: c.player.maxMana });
      }
    }
    for (const c of players) if (!c.superseded) tickPet(c, dt, now);
    // monstros
    aggroCount.clear();
    for (const m of monsters.values()) if (m.targetId && !m.boss) aggroCount.set(m.targetId, (aggroCount.get(m.targetId) || 0) + 1);
    const wanderRadiusOf = m => m.boss ? 160 : (m.category === 'boss' ? 140 : m.category === 'common' ? 180 : 150);
    const domeCountdownDone = c => now - (bossState.domeEnteredAt.get(c.accountKey) || now) >= BOSS_DOME.countdownMs;
    const validMonsterTarget = (m, c, maxMobDist = Infinity) => {
      if (!c?.player || c.dead || inCity(c.player) || clientMapId(c) !== monsterMapId(m)) return false;
      if (m.boss ? (!inDome(c.player) || !domeCountdownDone(c)) : inDome(c.player)) return false;
      if (Math.hypot(c.player.x - m.homeX, c.player.y - m.homeY) > (m.boss ? BOSS_DOME.r + 200 : MONSTER_CHASE_HOME_RANGE)) return false;
      if (Math.hypot(c.player.x - m.x, c.player.y - m.y) > maxMobDist) return false;
      return true;
    };
    // Antes de curar/resetar, tenta retarget em quem ja estava na luta
    // (contribuicao/ameaca/party deles) e continua valido perto: um fugir
    // p/ cidade nao reseta o mob com a party ainda batendo.
    const retargetParty = m => {
      const candidates = new Map();
      const add = c => { if (validMonsterTarget(m, c, MONSTER_RETARGET_RANGE)) candidates.set(c.id, c); };
      for (const id of (m.threat?.keys() || [])) add(clients.get(id));
      for (const accountKey of (m.contribAccount?.keys() || [])) {
        const c = [...clients.values()].find(o => o.accountKey === accountKey);
        add(c);
        const party = c ? partyOf(c) : null;
        if (party) for (const id of party.members) add(clients.get(id));
      }
      let best = null, bestScore = -Infinity;
      for (const c of candidates.values()) {
        const score = (m.threat?.get(c.id) || 0) + (m.contribAccount?.get(c.accountKey) || 0) * .5
          - Math.hypot(c.player.x - m.x, c.player.y - m.y) * .05;
        if (score > bestScore) { best = c; bestScore = score; }
      }
      return best;
    };
    const clearMonsterReset = m => {
      m.contribAccount.clear(); m.contribParty.clear(); m.participants.clear();
      m.threat?.clear(); m.tauntUntil = 0; m.tauntTargetId = null; m.petTauntOwnerId = null; m.petTauntUntil = 0; m.petAggroOwnerId = null; m.petAggroUntil = 0; m.petRootUntil = 0; m.petMarkUntil = 0; m.petVenomUntil = 0; m.petSkillTauntOwnerId = null; m.petSkillTauntUntil = 0; m.petVenomUntil = 0; m.petSkillTauntOwnerId = null; m.petSkillTauntUntil = 0;
      if (m.boss) { m.heat = 0; applyBossHeat(m, 0); }
    };
    for (const m of monsters.values()) {
      const prevState = m.state;
      // Morte no meio do tick zera player de quem morreu: as varreduras
      // abaixo pulam !c.player (antes: splice da lista inteira por monstro,
      // 781 x jogadores a cada tick de 100ms).
      if (m.deadUntil && now >= m.deadUntil) {
        if (m.boss) {
          m.deadUntil = 0; if (store.boss) store.boss.deadUntil = 0; saveSoon(true); m.hp = m.maxHp; m.x = BOSS_HOME.x; m.y = BOSS_HOME.y; m.homeX = m.x; m.homeY = m.y; m.heat = 0; applyBossHeat(m, 0); m.threat?.clear(); m.tauntUntil = 0; m.tauntTargetId = null; m.pendingAttack = null;
          m.killerId = null; m.targetId = null; m.state = 'idle'; m.wanderTarget = null; m.wanderTargetAt = 0; m.wanderMoving = false; m.returnStuckMs = 0; m.wanderPauseUntil = now + 400 + rng() * 3000;
          clearMonsterReset(m);
          broadcastMap(monsterMapId(m), { type: 'monsterRespawn', netId: m.netId, monster: monsterPublic(m) }); // so o mapa do mob
        } else {
          const biome = BIOMES.find(b => b.id === m.biome) || BOSS_BIOME;
          const siblings = monstersByBiome[m.biome] || [];
          const plan = m.pendingSpawn || rollRespawnIdentity(biome, siblings, rng, m);
          const avoid = { x: m.deathX ?? m.x, y: m.deathY ?? m.y };
          const point = chooseRespawnPoint(biome, siblings, players.filter(c => c.player).map(c => c.player), avoid, rng, m, plan);
          if (!point || (point.playerDist < 650 && (m.respawnRetries || 0) < 6)) {
            m.pendingSpawn = plan; m.respawnRetries = (m.respawnRetries || 0) + 1; m.deadUntil = now + 2500;
            recordMonsterRespawn(m); saveSoon(m.category !== 'common');
            continue;
          }
          applyMonsterSpawn(m, plan, point);
          if (plan.category !== 'common') saveSoon(true);
          broadcastMap(monsterMapId(m), { type: 'monsterRespawn', netId: m.netId, monster: monsterPublic(m) }); // so o mapa do mob
        }
      }
      if (now < m.deadUntil) continue;
      if (now < (m.petRootUntil || 0) && m.state !== 'return') {
        // Teia Paralisante: preso nao anda, nao persegue e nao ataca.
        if (m.pendingAttack) {
          m.pendingAttack = null;
          m.nextAttackAt = Math.max(m.nextAttackAt || 0, now + MONSTER_AUTO_ATTACK_CANCEL_DELAY_MS);
          sendNearby(m.x, m.y, { type: 'monsterTelegraphCancel', netId: m.netId, reason: 'root' }, 2600);
        }
        m.wanderMoving = false;
        if (m.targetId) m.state = 'chase';
        if (prevState !== m.state || now - (m.lastMonsterSyncAt || 0) >= 200) sendMonsterSync(m);
        continue;
      }
      const wanderRadius = wanderRadiusOf(m);
      const homeDist0 = Math.hypot(m.homeX - m.x, m.homeY - m.y);
      // Deslocado/ferido/retornando nunca dorme: volta e cura mesmo sem
      // player perto (antes ficava ferido fora do spawn p/ sempre).
      const needsReset = m.state === 'return' || m.hp < m.maxHp || homeDist0 > wanderRadius + 30;
      if (!m.boss && !m.targetId && !needsReset) {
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
        if (!anyPlayerNear) { m.state = 'idle'; m.pendingAttack = null; m.wanderMoving = false; continue; }
      }
      let target = m.targetId ? clients.get(m.targetId) : null;
      if (target && !validMonsterTarget(m, target)) target = null;
      if ((m.category === 'boss' || m.boss) && m.state !== 'return' && !(now < (m.petTauntUntil || 0) && m.petTauntOwnerId)) {
        // Ameaca/provocacao valem para Boss de bioma e para o Chefe do Mapa:
        // sem isso o Kaito rapido persegue quem nao e o tanque e a party
        // melee nao alcanca. No domo, candidato valido e quem esta dentro.
        const tauntTarget = now < (m.tauntUntil || 0) ? clients.get(m.tauntTargetId) : null;
        if (tauntTarget && validMonsterTarget(m, tauntTarget)) target = tauntTarget;
        else if (m.threat?.size) {
          let best = null, bestThreat = -1;
          for (const [id, threat] of m.threat) {
            const cand = clients.get(id);
            if (!validMonsterTarget(m, cand)) continue;
            if (threat > bestThreat) { best = cand; bestThreat = threat; }
          }
          if (best) target = best;
        }
      }
      if (m.boss) {
        const inside = players.filter(c => c.player && !c.dead && inDome(c.player) && domeCountdownDone(c));
        if (inside.length) applyBossHeat(m, dt * 0.55);
        if (!inside.length) target = null;
        else if (!target || !inside.includes(target)) {
          // Retarget da party antes de qualquer cura/reset do boss.
          target = retargetParty(m);
          if (!target) {
            let bestD2 = Infinity;
            for (const c of inside) { const dx = c.player.x - m.x, dy = c.player.y - m.y, d2 = dx * dx + dy * dy; if (d2 < bestD2) { bestD2 = d2; target = c; } }
          }
        }
      } else if (!target && m.state !== 'return' && m.level > 20) {
        // Marcelo 2026-12-15: ate nivel 20 nenhum mob agra por proximidade;
        // so persegue quem bateu nele primeiro. Acima de 20 mantem o aggro
        // por proximidade com teto de 3. Retornando nao agra passante.
        let bestD2 = Infinity;
        for (const c of players) {
          if (!c.player || inCity(c.player) || inDome(c.player) || clientMapId(c) !== monsterMapId(m) || (aggroCount.get(c.id) || 0) >= 3) continue;
          const dx = c.player.x - m.x, dy = c.player.y - m.y, d2 = dx * dx + dy * dy;
          if (d2 <= m.aggro * m.aggro && d2 < bestD2) { bestD2 = d2; target = c; }
        }
      }
      // Prioridade: aggro comum < Protecao < Rugido Provocador (skill vence).
      if (!m.boss && now < (m.petAggroUntil || 0) && m.petAggroOwnerId) {
        const owner = clients.get(m.petAggroOwnerId);
        if (owner?.player && owner.player.petType && !owner.player.petDown && owner.player.petMode !== 'passive' && validMonsterTarget(m, owner)) target = owner;
        else { m.petAggroOwnerId = null; m.petAggroUntil = 0; if (m.pendingAttack?.targetPet) m.pendingAttack = null; }
      }
      if (!m.boss && now < (m.petTauntUntil || 0) && m.petTauntOwnerId) {
        const owner = clients.get(m.petTauntOwnerId);
        if (owner?.player && !owner.player.petDown && owner.player.petMode === 'protect' && validMonsterTarget(m, owner)) target = owner;
        else { m.petTauntOwnerId = null; m.petTauntUntil = 0; if (m.pendingAttack?.targetPet) m.pendingAttack = null; }
      }
      if (!m.boss && now < (m.petSkillTauntUntil || 0) && m.petSkillTauntOwnerId) {
        const owner = clients.get(m.petSkillTauntOwnerId);
        if (owner?.player && owner.player.petType && !owner.player.petDown && owner.player.petMode !== 'passive' && validMonsterTarget(m, owner)) target = owner;
        else { m.petSkillTauntOwnerId = null; m.petSkillTauntUntil = 0;
          if (m.pendingAttack?.targetPet) { m.pendingAttack = null; sendNearby(m.x, m.y, { type: 'monsterTelegraphCancel', netId: m.netId, reason: 'petTauntEnd' }, 2600); }
          sendMonsterSync(m); }
      }
      if (!target && needsReset) target = retargetParty(m); // party antes de curar
      if (target && target.id !== m.targetId) aggroCount.set(target.id, (aggroCount.get(target.id) || 0) + 1);
      m.targetId = target ? target.id : null;
      if (!target) {
        m.pendingAttack = null;
        const homeDist = Math.hypot(m.homeX - m.x, m.homeY - m.y);
        if (needsReset) {
          // Estado return autoritativo: invulneravel (applyMonsterDamage),
          // cura no caminho, sem reabrir kite. Completa em casa/area do
          // spawn com HP cheio, limpando ameaca/taunt/contribuicao.
          const entering = prevState !== 'return';
          m.state = 'return'; m.wanderTarget = null; m.wanderMoving = false;
          m.tauntUntil = 0; m.tauntTargetId = null; m.petTauntOwnerId = null; m.petTauntUntil = 0; m.petAggroOwnerId = null; m.petAggroUntil = 0;
          m.hp = Math.min(m.maxHp, m.hp + m.maxHp * (m.boss ? .34 : .16) * dt);
          let moved = 0, snapped = false;
          if (homeDist > 14) {
            const step = Math.min(homeDist, m.speed * 0.55 * petVenomMoveMult(m, now) * dt);
            moved = moveMonsterEntity(m, (m.homeX - m.x) / homeDist * step, (m.homeY - m.y) / homeDist * step);
            // Travado = sem PROGRESSO rumo ao home, nao sem movimento:
            // deslizar de lado na borda da cidade anda, mas a distancia
            // ao home nao cai; contar so o movimento zerava o relogio e
            // o mob nunca chegava no snap.
            const progress = homeDist - Math.hypot(m.homeX - m.x, m.homeY - m.y);
            if (progress < step * .2) m.returnStuckMs = (m.returnStuckMs || 0) + dt * 1000;
            else m.returnStuckMs = Math.max(0, (m.returnStuckMs || 0) - dt * 2000);
            if ((m.returnStuckMs || 0) > 2500) {
              // Travado de verdade (agua/cidade/decor): snap p/ casa, que
              // nasce fora de solido, em vez de resetar p/ sempre.
              m.x = m.homeX; m.y = m.homeY; pushOutDecorSolids(m);
              if (m.boss) { const c = clampBossDomePoint(m.x, m.y, m.radius); m.x = c.x; m.y = c.y; }
              m.hp = m.maxHp; snapped = true; moved = step;
            }
          }
          const homeNow = Math.hypot(m.homeX - m.x, m.homeY - m.y);
          let completed = false;
          if (snapped || homeNow <= 14 || (homeNow <= wanderRadius && m.hp >= m.maxHp)) {
            m.hp = m.maxHp; clearMonsterReset(m);
            m.state = 'idle'; m.returnStuckMs = 0;
            m.wanderPauseUntil = now + wanderPauseMs(rng);
            m.wanderLookAt = now + 900 + rng() * 2400;
            completed = true;
          }
          // Sync 5Hz no retorno + transicao (entrou/completou/curou) na hora.
          if (entering || completed || now - (m.lastMonsterSyncAt || 0) >= 200) sendMonsterSync(m);
          continue;
        }
        m.state = 'idle';
        let transition = prevState !== 'idle';
        if (now < (m.wanderPauseUntil || 0)) {
          m.wanderMoving = false;
          // Olhadinha opcional na pausa: vira o rosto de vez em quando.
          if (now >= (m.wanderLookAt || Infinity)) {
            m.faceAngle = rng() * Math.PI * 2;
            m.wanderLookAt = now + 1800 + rng() * 3200;
            transition = true;
          }
          if (transition) sendMonsterSync(m); // posicao final/pausa/cura nao ficam p/ tras
          continue;
        }
        if (m.wanderTarget && now - (m.wanderTargetAt || now) > 9000) {
          // Alvo velho/travado: desiste e tenta outro ponto depois da pausa.
          m.wanderTarget = null; m.wanderPauseUntil = now + 700 + rng() * 1300;
          m.wanderLookAt = now + 900 + rng() * 2400; m.wanderMoving = false;
          sendMonsterSync(m); continue;
        }
        if (!m.wanderTarget || Math.hypot(m.wanderTarget.x - m.x, m.wanderTarget.y - m.y) < 8) {
          if (m.wanderTarget) {
            m.wanderTarget = null; m.wanderMoving = false;
            m.wanderPauseUntil = now + wanderPauseMs(rng);
            m.wanderLookAt = now + 900 + rng() * 2400;
            sendMonsterSync(m); continue; // chegada + pausa sincronizadas
          }
          const biome = BIOMES.find(b => b.id === m.biome);
          for (let i = 0; i < 16 && !m.wanderTarget; i++) {
            const a = rng() * Math.PI * 2, r = 45 + rng() * (wanderRadius - 45);
            const x = m.homeX + Math.cos(a) * r, y = m.homeY + Math.sin(a) * r;
            if (!isWalkable(x, y, 35) || monsterCityBox(x, y)) continue;
            if (pointInDecorSolid(x, y, (m.radius || 22) + 4)) continue; // alvo fora de solido
            if (biome && Math.hypot(x - biome.x, y - biome.y) > biome.r - 70) continue;
            if (biome && Math.hypot(x - biome.landing.x, y - biome.landing.y) < 578) continue; // nao invade o landing
            if (m.boss && Math.hypot(x - BOSS_DOME.x, y - BOSS_DOME.y) > BOSS_DOME.r - m.radius - 20) continue;
            m.wanderTarget = { x, y }; m.wanderTargetAt = now; m.wanderStuckMs = 0;
          }
          if (!m.wanderTarget) {
            m.wanderPauseUntil = now + 900 + rng() * 1600; // retry do ponto em breve
            m.wanderLookAt = now + 900 + rng() * 2400;
            if (transition) sendMonsterSync(m);
            continue;
          }
        }
        const dx = m.wanderTarget.x - m.x, dy = m.wanderTarget.y - m.y, d = Math.hypot(dx, dy) || 1;
        const step = Math.min(d, (m.boss ? 35 : 55) * petVenomMoveMult(m, now) * dt);
        const moved = moveMonsterEntity(m, dx / d * step, dy / d * step);
        m.wanderMoving = moved > .01; // moved so quando mudou de verdade
        if (moved < step * .2) {
          m.wanderStuckMs = (m.wanderStuckMs || 0) + dt * 1000;
          if (m.wanderStuckMs > 700) { // travado: troca de alvo, nao empurra p/ sempre
            m.wanderTarget = null; m.wanderMoving = false;
            m.wanderPauseUntil = now + 600 + rng() * 1200;
            m.wanderLookAt = now + 900 + rng() * 2400;
            sendMonsterSync(m); continue;
          }
        } else m.wanderStuckMs = 0;
        // Wander a 5Hz (era 2Hz com pulso) + transicao imediata.
        if (transition || (m.wanderMoving && now - (m.lastMonsterSyncAt || 0) >= 200)) sendMonsterSync(m);
        continue;
      }
      m.state = 'chase'; m.wanderTarget = null; m.wanderMoving = false; m.returnStuckMs = 0;
      const targetPet = !m.boss && target.player.petType && !target.player.petDown
        && ((now < (m.petTauntUntil || 0) && m.petTauntOwnerId === target.id && target.player.petMode === 'protect')
          || (now < (m.petSkillTauntUntil || 0) && m.petSkillTauntOwnerId === target.id)
          || (now < (m.petAggroUntil || 0) && m.petAggroOwnerId === target.id));
      const targetX = targetPet ? target.player.petX : target.player.x;
      const targetY = targetPet ? target.player.petY : target.player.y;
      const dist = Math.hypot(targetX - m.x, targetY - m.y);
      const hitRange = monsterAutoAttackHitRange(m);
      if (m.pendingAttack) {
        // Carregando: mob parado, mira travada no inicio da carga. Nao
        // persegue nem gira atras do alvo enquanto carrega.
        const pending = m.pendingAttack;
        const victim = clients.get(pending.targetId);
        const victimDist = victim?.player ? Math.hypot((pending.targetPet ? victim.player.petX : victim.player.x) - m.x, (pending.targetPet ? victim.player.petY : victim.player.y) - m.y) : Infinity;
        const cancelRange = pending.hitRange + (m.ranged ? MONSTER_AUTO_ATTACK_CANCEL_GRACE.ranged : MONSTER_AUTO_ATTACK_CANCEL_GRACE.melee);
        const cancelCharge = reason => {
          m.pendingAttack = null;
          // Cancelou nao vira golpe gratis ao voltar: proxima carga so
          // depois do atraso de cancelamento (e nunca antes dos 2s).
          m.nextAttackAt = Math.max(m.nextAttackAt || 0, now + MONSTER_AUTO_ATTACK_CANCEL_DELAY_MS);
          sendNearby(m.x, m.y, { type: 'monsterTelegraphCancel', netId: m.netId, reason }, 2600);
        };
        if (!victim?.player || victim.dead || clientMapId(victim) !== monsterMapId(m) || pending.targetId !== target.id || (pending.targetPet && victim.player.petDown)) {
          cancelCharge('target');
        } else if (victimDist > cancelRange) {
          // Saiu do range com folga: cancela na hora e volta a perseguir.
          cancelCharge('range');
        } else if (now >= pending.at) {
          m.pendingAttack = null;
          if (victimDist <= pending.hitRange) {
            if (m.ranged) {
              // Linha de aviso, depois projetil desviavel a 470px/s na
              // direcao travada no inicio da carga.
              const a = pending.faceAngle;
              const pr = { kind: 'enemy', x: m.x, y: m.y, vx: Math.cos(a) * 470, vy: Math.sin(a) * 470, r: 10, life: 1.6,
                damage: m.damage * (0.9 + rng() * 0.2), source: m.name, sourceLevel: m.level, boss: m.boss, category: m.category,
                monsterNetId: m.netId, mapId: monsterMapId(m), targetId: victim.id, targetPet: !!pending.targetPet };
              spawnServerProjectile(pr);
              sendNearby(m.x, m.y, { type: 'enemyProjectile', x: Math.round(pr.x), y: Math.round(pr.y), vx: Math.round(pr.vx), vy: Math.round(pr.vy), r: pr.r, lifeMs: 1600, sourceMonsterId: m.netId, sourceMonsterNetId: m.netId }, 2600);
            } else {
              if (m.boss) applyBossHeat(m, 2);
              if (pending.targetPet) damagePet(victim, m.damage * (0.9 + rng() * 0.2), m.name, m.level, { boss: m.boss, category: m.category });
              else damagePlayer(victim, m.damage * (0.9 + rng() * 0.2), m.name, m.level, { boss: m.boss, category: m.category, monsterNetId: m.netId });
            }
          }
          // Fora do range de impacto (mas dentro da margem): golpe erra,
          // sem dano e sem projetil. O cooldown de 2s continua valendo.
        }
      } else if (dist <= hitRange && now >= m.nextAttackAt) {
        const durationMs = Math.round(monsterAutoAttackChargeMs(m) * petVenomAttackCooldownMult(m, now));
        const cooldownMs = Math.round(monsterAutoAttackCooldownMs(m) * petVenomAttackCooldownMult(m, now));
        m.nextAttackAt = now + cooldownMs;
        const faceAngle = Math.atan2(targetY - m.y, targetX - m.x);
        if (durationMs <= 0) {
          // Ranged de qualquer categoria e elite/mini/boss: golpe
          // instantaneo, sem pendingAttack/telegraph de carga. Ranged
          // dispara o projetil na hora (viagem desviavel).
          sendNearby(m.x, m.y, { type: 'monsterAttackInstant', netId: m.netId, autoAttack: true,
            x: Math.round(m.x), y: Math.round(m.y), mx: Math.round(m.x), my: Math.round(m.y),
            targetX: Math.round(targetX), targetY: Math.round(targetY), targetPet,
            ranged: !!m.ranged, hitRange: Math.round(hitRange), durationMs: 0, chargeMs: 0, cooldownMs }, 2600);
          if (m.ranged) {
            const pr = { kind: 'enemy', x: m.x, y: m.y, vx: Math.cos(faceAngle) * 470, vy: Math.sin(faceAngle) * 470, r: 10, life: 1.6,
              damage: m.damage * (0.9 + rng() * 0.2), source: m.name, sourceLevel: m.level, boss: m.boss, category: m.category,
              monsterNetId: m.netId, mapId: monsterMapId(m), targetId: target.id, targetPet };
            spawnServerProjectile(pr);
            sendNearby(m.x, m.y, { type: 'enemyProjectile', x: Math.round(pr.x), y: Math.round(pr.y), vx: Math.round(pr.vx), vy: Math.round(pr.vy), r: pr.r, lifeMs: 1600, sourceMonsterId: m.netId, sourceMonsterNetId: m.netId }, 2600);
          } else {
            if (targetPet) damagePet(target, m.damage * (0.9 + rng() * 0.2), m.name, m.level, { boss: m.boss, category: m.category });
            else damagePlayer(target, m.damage * (0.9 + rng() * 0.2), m.name, m.level, { boss: m.boss, category: m.category, monsterNetId: m.netId });
          }
        } else {
          m.pendingAttack = { targetId: target.id, targetPet, startedAt: now, at: now + durationMs,
            x: targetX, y: targetY, hitRange, faceAngle };
          sendNearby(m.x, m.y, { type: 'monsterTelegraph', netId: m.netId, autoAttack: true,
            x: Math.round(m.x), y: Math.round(m.y),
            targetX: Math.round(targetX), targetY: Math.round(targetY), targetPet,
            mx: Math.round(m.x), my: Math.round(m.y), ranged: !!m.ranged,
            r: Math.round(hitRange), hitRange: Math.round(hitRange),
            durationMs, chargeMs: durationMs, cooldownMs }, 2600);
        }
      } else if (target.player && dist > (m.ranged ? m.range * 0.8 : m.range * 0.85)) {
        const step = m.speed * (now < (m.slowUntil || 0) ? 0.45 : 1) * petVenomMoveMult(m, now) * dt; // slow de skill + Veneno Lento
        moveMonsterEntity(m, (targetX - m.x) / dist * step, (targetY - m.y) / dist * step);
      }
      // Golpe instantaneo pode matar e zerar target.player neste tick.
      if (target.player) m.faceAngle = m.pendingAttack ? m.pendingAttack.faceAngle
        : Math.atan2(targetY - m.y, targetX - m.x);
      // Chase/retorno a 5Hz por relogio (tick variavel nao muda a taxa) +
      // transicao de estado na hora, payload delta enxuto.
      if (prevState !== 'chase' || now - (m.lastMonsterSyncAt || 0) >= 200) sendMonsterSync(m);
    }
    // expiracoes leves
    if (tickCount % 50 === 0) {
      for (const [id, inv] of partyInvites) if (inv.expiresAt < now) partyInvites.delete(id);
      for (const offer of [...partyItemOffers.values()]) if (offer.status === 'pending' && offer.expiresAt < now) finishPartyItemOffer(offer, 'expired', 'O envio expirou sem confirmação.');
      for (const [id, inv] of duelInvites) if (inv.expiresAt < now) duelInvites.delete(id);
      let dirty = false;
      for (const [id, drop] of Object.entries(store.pendingDrops)) if (!drop.protectedOwner && drop.item?.kind !== 'character_slot' && drop.expiresAt < now) { delete store.pendingDrops[id]; broadcastMap(mapIdAt(drop.x, drop.y), { type: 'dropRemoved', dropId: id, expired: true }); dirty = true; }
      for (const guild of Object.values(store.guilds)) for (const [id, inv] of Object.entries(guild.invites || {})) if (inv.expiresAt < now) { delete guild.invites[id]; dirty = true; }
      if (dirty) { recomputeLedger(); saveSoon(); }
    }
    if (tickCount % 300 === 0 && players.length) { for (const c of players) if (!c.superseded) persistLiveChar(c); saveSoon(); }
  }
  const tickTimer = setInterval(() => { try { tick(); } catch (err) { console.error('Erro no tick:', err); } }, tickMs);
  if (tickTimer.unref) tickTimer.unref();


  // Revive administrativo (morte por lag/bug nosso): usa snapshot privado do
  // memorial; para mortes antigas sem snapshot, procura o personagem nos
  // backups rotativos. Nunca expoe conta/login. Sem fonte no nivel da morte,
  // recusa salvo allowPartial explicito (compensacao consciente do admin).
  // Morte sem memorial no store atual (entrada perdida em conflito/deploy
  // ou morte antiga): procura nos backups rotativos o memorial ou o
  // personagem vivo de conta que ainda existe e nao esta vivo agora.
  // Excluido pelo jogador (tombstone reason deleted) nunca volta.

  // Recuperacao pelo memorial local do navegador do dono (Marcelo,
  // 2026-12-17): backups de producao sem o personagem e memorial do
  // servidor perdido. Ao logar conta sem personagem, o cliente envia as
  // entradas locais; aqui valida e cria entrada recuperavel p/ dashboard.
  // NAO revive: quem decide e o admin, vendo a fonte marcada. Anti-forja:
  // sessao do dono, ownerId confere, sem personagem vivo com a identidade,
  // data plausivel, nivel/atributos dentro do orcamento, itens sem
  // duplicar o que ja existe, tetos de pocao/kills/tempo e auditoria.
  const LOCAL_MEMORIAL_MAX_AGE_MS = 30 * 24 * 60 * 60 * 1000;
  function validateLocalMemorialEntry(accountKey, account, raw, now) {
    if (!isObj(raw)) return null;
    const name = clean(raw.name, 24);
    if (name.length < 2 || !CLASSES[raw.classId]) return null;
    if (raw.ownerId && raw.ownerId !== account.id) return null;
    const atMs = Date.parse(raw.at || '');
    if (!Number.isFinite(atMs) || atMs > now + 5 * 60 * 1000 || atMs < now - LOCAL_MEMORIAL_MAX_AGE_MS) return null;
    const level = int(raw.level, 1, MAX_LEVEL, 0);
    if (!level) return null;
    const createdAt = int(raw.snapshot?.createdAt ?? raw.createdAt, 0, now, 0) || null;
    if (createdAt && createdAt > atMs) return null;
    let snapshot = null, strippedItems = 0;
    if (isObj(raw.snapshot)) {
      const snap = raw.snapshot;
      if (clean(snap.name, 24).toLowerCase() !== name.toLowerCase() || snap.classId !== raw.classId) return null;
      if (int(snap.level, 1, MAX_LEVEL, 0) !== level) return null;
      const attrSum = ATTRS.reduce((sum, k) => sum + int(snap.attrs?.[k], 5, 100000, 5), 0);
      if (attrSum > attrBudget(level)) return null;
      snapshot = normalizeCharacter({ ...snap, name, classId: raw.classId, level,
        createdAt: createdAt || atMs, reviveExtra: false, friendCode: null, friends: [],
        potHp: int(snap.potHp, 0, 999, 0), potMp: int(snap.potMp, 0, 999, 0),
        kills: int(snap.kills, 0, 1000000, 0),
        playSeconds: int(snap.playSeconds, 0, LOCAL_MEMORIAL_MAX_AGE_MS / 1000, 0),
        inventory: (Array.isArray(snap.inventory) ? snap.inventory : []).slice(0, 40) },
        int(raw.slotIndex, 0, MAX_CHARACTER_SLOTS - 1, 0));
      if (!snapshot) return null;
      snapshot.hp = Math.max(1, snapshot.hp);
      // Item ja presente em qualquer perfil/escrow ou registrado p/ outra
      // conta nao entra: snapshot local nao clona item.
      const presentIds = new Set();
      for (const a of Object.values(store.accounts))
        for (const { item } of collectItems(a.profile || emptyProfile())) presentIds.add(item.id);
      for (const { item } of escrowItems()) presentIds.add(item.id);
      for (const item of [...snapshot.inventory, ...Object.values(snapshot.equipment)]) {
        const reg = store.items[item.id];
        if (reg && reg.owner !== accountKey) presentIds.add(item.id);
      }
      snapshot.inventory = snapshot.inventory.filter(item => {
        const keep = !presentIds.has(item.id);
        if (!keep) strippedItems++; else presentIds.add(item.id);
        return keep;
      });
      for (const slot of Object.keys(snapshot.equipment)) {
        const item = snapshot.equipment[slot];
        if (presentIds.has(item.id)) { delete snapshot.equipment[slot]; strippedItems++; }
        else presentIds.add(item.id);
      }
    }
    const id = 'memorial-local-' + crypto.createHash('sha256')
      .update([accountKey, name.toLowerCase(), raw.classId, createdAt || '', new Date(atMs).toISOString()].join('|'))
      .digest('hex').slice(0, 24);
    return { id, accountKey, accountId: account.id, name, classId: raw.classId, level,
      cause: clean(raw.cause, 80) || 'morte', seconds: int(raw.seconds, 0, LOCAL_MEMORIAL_MAX_AGE_MS / 1000, 0),
      at: new Date(atMs).toISOString(), reservedUntil: Math.max(now, atMs) + 2 * 60 * 60 * 1000,
      createdAt, slotIndex: int(raw.slotIndex, 0, MAX_CHARACTER_SLOTS - 1, 0),
      snapshot, guildSnapshot: null, deathLog: sanitizeDeathLog(raw.deathLog),
      recoverable: true, source: 'local-browser', submittedAt: new Date(now).toISOString(), strippedItems };
  }
  async function submitLocalMemorial(accountKey, body) {
    const rawEntries = Array.isArray(body?.entries) ? body.entries.slice(0, 5) : [];
    if (!rawEntries.length) return { ok: false, status: 400, reason: 'Memorial local vazio.' };
    const now = Date.now();
    const result = await commit(() => {
      const account = store.accounts[accountKey];
      if (!account) return { ok: false, status: 404, reason: 'Conta não encontrada.' };
      const alive = (account.profile?.characters || []).filter(Boolean);
      const accepted = [], rejected = [];
      let changed = false;
      for (const raw of rawEntries) {
        const entry = validateLocalMemorialEntry(accountKey, account, raw, now);
        if (!entry) { rejected.push(clean(raw?.name, 24) || '?'); continue; }
        if (alive.some(c => c.name.toLowerCase() === entry.name.toLowerCase() &&
            (!entry.createdAt || c.createdAt === entry.createdAt))) { rejected.push(entry.name); continue; }
        if ((store.tombstones || []).some(t => t.reason === 'deleted' &&
            tombstoneMatchesCharacter(t, accountKey, entry, entry.slotIndex))) { rejected.push(entry.name); continue; }
        const existing = (store.memorial || []).find(m => m.id === entry.id ||
          (m.accountKey === accountKey && m.name?.toLowerCase() === entry.name.toLowerCase() && m.at === entry.at));
        if (existing) {
          // Idempotente; snapshot local completa entrada sem snapshot.
          if (!isObj(existing.snapshot) && isObj(entry.snapshot)) {
            existing.snapshot = entry.snapshot; existing.source = 'local-browser';
            existing.recoverable = true; existing.submittedAt = entry.submittedAt;
            existing.strippedItems = entry.strippedItems;
            changed = true;
          }
          accepted.push({ name: existing.name, level: existing.level, at: existing.at, existing: true, hasSnapshot: isObj(existing.snapshot) });
          continue;
        }
        recordAdminDeathLog(c, char, entry.cause, deathLog, true);
    store.memorial.push(entry);
        if (store.memorial.length > 1000) store.memorial = store.memorial.slice(-1000);
        changed = true;
        accepted.push({ name: entry.name, level: entry.level, at: entry.at, existing: false, hasSnapshot: isObj(entry.snapshot) });
      }
      if (changed) {
        if (!isObj(account.server)) account.server = {};
        const audit = Array.isArray(account.server.localMemorialAudit) ? account.server.localMemorialAudit : [];
        audit.push({ at: new Date(now).toISOString(), source: 'local-browser',
          entries: accepted.map(a => ({ name: a.name, level: a.level, at: a.at, hasSnapshot: a.hasSnapshot })) });
        account.server.localMemorialAudit = audit.slice(-20);
        account.revision = (account.revision || 0) + 1;
        account.updatedAt = now;
        syncSummaries(accountKey);
      }
      return { ok: true, accepted, rejected, revision: account.revision || 0,
        ...(changed ? {} : { __noSave: true }) };
    });
    if (result.ok && result.accepted?.some(a => !a.existing)) {
      recoverableCache = { at: 0, entries: [], signature: '', diagnostics: null };
      memorialSummaryCache.clear(); // nome novo no memorial da identidade
      notifyProfile(accountKey, 'local-memorial-recovery'); // revisao ja gravada no commit, sem segundo save inteiro
    }
    return result;
  }

  let recoverableCache = { at: 0, entries: [], signature: '', diagnostics: null };
  async function recoverableMemorialEntries() {
    // Cache curto, mas invalidado na hora quando o store muda (morte,
    // revive, slots): lista vazia de antes da morte nao pode congelar o
    // dashboard por 60s.
    const signature = [storeRevision, (store.memorial || []).length,
      (store.tombstones || []).length, lastBackupAt || 0,
      Object.values(store.accounts).reduce((n, a) => n + (a.profile?.characters || []).filter(Boolean).length, 0)].join(':');
    if (Date.now() - recoverableCache.at < 60000 && recoverableCache.signature === signature)
      return recoverableCache.entries;
    let backups = [];
    try { backups = await readBackupCandidates({ allowRawFallback: true }); } catch { backups = []; }
    const aliveKeys = new Set();
    const emptyAccounts = new Set();
    for (const [key, a] of Object.entries(store.accounts)) {
      const chars = (a.profile?.characters || []).filter(Boolean);
      if (!chars.length) emptyAccounts.add(key);
      for (const c of chars) aliveKeys.add(key + ':' + c.createdAt);
    }
    const memorialIds = new Set((store.memorial || []).map(m => m.id));
    // Memorial atual COM snapshot ja lista sozinho; sem snapshot, o
    // recuperavel de backup entra no lugar (senao dashboard mostra mas
    // revive recusa). Nome vivo em OUTRA conta nao esconde o morto.
    const memorialKeys = new Set((store.memorial || []).filter(m => isObj(m.snapshot))
      .map(m => m.accountKey + ':' + m.createdAt));
    const deletedTombstones = (store.tombstones || []).filter(t => t.reason === 'deleted');
    // Tombstone de morte no store atual e prova de morte nao revivida
    // (revive apaga o tombstone): vale mesmo se o snapshot do backup for
    // de uma morte anterior ja revivida do mesmo personagem.
    const deathTombstones = new Map();
    for (const t of (store.tombstones || []))
      if (t.reason === 'death' && t.accountKey && t.createdAt) deathTombstones.set(t.accountKey + ':' + t.createdAt, t);
    const revivedIds = new Set();
    for (const a of Object.values(store.accounts))
      for (const id of (Array.isArray(a.server?.revivedMemorialIds) ? a.server.revivedMemorialIds : [])) revivedIds.add(id);
    const currentKeyFor = (key, accountId, login) => store.accounts[key] ? key
      : Object.keys(store.accounts).find(k => (accountId && store.accounts[k].id === accountId) ||
          (login && store.accounts[k].login?.toLowerCase() === String(login).toLowerCase())) || null;
    const byKey = new Map();
    const consider = (entry) => {
      if (!entry || !entry.name) return;
      const accountKey = currentKeyFor(entry.accountKey, entry.accountId, entry.login);
      if (!accountKey) return;
      entry = { ...entry, accountKey, accountId: store.accounts[accountKey].id };
      const k = accountKey + ':' + entry.createdAt;
      if (aliveKeys.has(k) || deletedTombstones.some(t => tombstoneMatchesCharacter(t, accountKey, entry, entry.slotIndex))) return;
      const tomb = deathTombstones.get(k);
      // Conta atual SEM nenhum personagem vivo + personagem vivo no backup
      // lista como recuperavel mesmo sem tombstone/memorial (morte perdida
      // inteira) e mesmo com marca de revive de morte anterior: quem decide
      // reviver e o admin no dashboard. Excluido pelo jogador com tombstone
      // reason deleted continua fora (deletedTombstones acima).
      const emptyAccountBackup = entry.fromBackupAlive === true && emptyAccounts.has(accountKey);
      if (memorialIds.has(entry.id) && !emptyAccountBackup) return;
      if (memorialKeys.has(k) && !emptyAccountBackup) return;
      if (revivedIds.has(entry.id) && !tomb && !emptyAccountBackup) return;
      if (tomb) entry = { ...entry, id: tomb.id || entry.id, name: tomb.name || entry.name,
        classId: tomb.classId || entry.classId, level: Math.max(entry.level || 1, tomb.level || 1),
        cause: tomb.cause || entry.cause, at: tomb.at || entry.at,
        seconds: tomb.seconds ?? entry.seconds, slotIndex: tomb.slotIndex ?? entry.slotIndex,
        recoverable: true };
      const prev = byKey.get(k);
      const score = e => totalXpCurrent(e.snapshot || e) * 100000 + (e.snapshot?.kills || 0);
      if (!prev || score(entry) > score(prev)) byKey.set(k, entry);
    };
    for (const backup of backups) {
      const raw = backup.parsed.raw || {};
      for (const m of (Array.isArray(raw.memorial) ? raw.memorial : [])) {
        if (!isObj(m) || !isObj(m.snapshot)) continue;
        consider({ ...clone(m), login: raw.accounts?.[m.accountKey]?.login,
          recoverable: true, cause: m.cause || 'morte (memorial recuperado de backup)' });
      }
      for (const [key, rawAccount] of Object.entries(raw.accounts || {})) {
        const currentKey = currentKeyFor(key, rawAccount?.id, rawAccount?.login);
        if (!currentKey) continue;
        (rawAccount?.profile?.characters || []).forEach((char, slot) => {
          if (!char || !char.name) return;
          // Personagem antigo sem createdAt nao some da listagem: identidade
          // cai para a criacao da conta/backup e o snapshot ganha o campo.
          const createdAt = char.createdAt || rawAccount.createdAt || raw.updatedAt || backup.parsed.lastBackupAt || 1;
          consider({ id: 'recoverable:' + currentKey + ':' + createdAt, accountKey: currentKey,
            accountId: store.accounts[currentKey].id, name: char.name, classId: char.classId,
            level: char.level || 1, cause: 'morte sem memorial (recuperável de backup)',
            seconds: char.playSeconds || 0,
            at: new Date(raw.updatedAt || backup.parsed.lastBackupAt || Date.now()).toISOString(),
            reservedUntil: 0, createdAt, slotIndex: slot, fromBackupAlive: true,
            snapshot: { ...clone(char), createdAt }, guildSnapshot: null, deathLog: [], recoverable: true });
        });
      }
    }
    // Morte provada por tombstone sem memorial e sem snapshot em backup:
    // lista mesmo assim (dashboard nao pode dizer "vazio"); revive exato
    // continua recusando sem snapshot.
    for (const tomb of deathTombstones.values())
      consider({ ...clone(tomb), snapshot: null, guildSnapshot: null, deathLog: [], recoverable: true });
    const entries = [...byKey.values()].sort((a, b) => String(a.at).localeCompare(String(b.at)));
    recoverableCache = { at: Date.now(), entries, signature,
      diagnostics: { backupsRead: backups.length,
        backupsRawFallback: backups.filter(b => b.rawFallback).length,
        recoverable: entries.length, emptyAccounts: emptyAccounts.size,
        memorial: (store.memorial || []).length, tombstones: (store.tombstones || []).length,
        lastBackupAt: lastBackupAt || null } };
    return entries;
  }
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
    let entry = entries[0] || null;
    let recoveredEntry = false;
    if (!entry) {
      const recoverable = await recoverableMemorialEntries();
      entry = recoverable.filter(m => m.name?.toLowerCase() === name.toLowerCase() && (!body.at || m.at === body.at))
        .sort((a, b) => String(b.at).localeCompare(String(a.at)))[0] || null;
      recoveredEntry = !!entry;
    }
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
        return { ok: true, alreadyAlive: true, revived: false, guildPreserved: !!guild, guildRestored: restored, guildName: guild?.name || null, character: { name: ch.name, classId: ch.classId, level: ch.level, xp: Math.floor(ch.xp || 0), kills: ch.kills || 0, drops: ch.stats?.drops || 0 }, slotIndex: slot, reviveExtra: !!ch.reviveExtra, extraSlot: !!ch.reviveExtra };
      });
      return repaired;
    }
    if (!entry) return { ok: false, status: 404, reason: 'Memorial não encontrado para esse personagem.' };
    if (alive.length) return { ok: false, status: 409, reason: 'Já existe personagem vivo com esse nome; revive não duplica.' };
    const account = store.accounts[entry.accountKey];
    if (!account) return { ok: false, status: 404, reason: 'Conta do memorial não existe mais.' };
    const totalXp = totalXpCurrent;
    const candidates = [];
    if (isObj(entry.snapshot)) candidates.push({ source: 'memorial-snapshot', char: entry.snapshot, backupSlot: null, storeRevision: null });
    let backups = [];
    try { backups = await readBackupCandidates({ allowRawFallback: true }); } catch { backups = []; }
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
    const exact = !!best && (best.source === 'memorial-snapshot' || recoveredEntry || (best.char.level || 1) >= (entry.level || 1));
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
        return { ok: true, alreadyAlive: true, revived: false, guildPreserved: !!guild, guildRestored: restored, guildName: guild?.name || null, slotIndex: existingSlot, reviveExtra: !!chars[existingSlot].reviveExtra, extraSlot: !!chars[existingSlot].reviveExtra, character: { name: chars[existingSlot].name, classId: chars[existingSlot].classId, level: chars[existingSlot].level, xp: Math.floor(chars[existingSlot].xp || 0), kills: chars[existingSlot].kills || 0, drops: chars[existingSlot].stats?.drops || 0 } };
      }
      // Slot original livre, senao primeiro indice livre. Se ainda ha
      // slot normal liberado, revive ocupa slot normal; se o limite
      // normal esta cheio, nasce marcado reviveExtra fora do limite.
      // Ninguem e apagado.
      let slot = Number.isInteger(entry.slotIndex) && entry.slotIndex >= 0 && entry.slotIndex < MAX_CHARACTER_SLOTS && !chars[entry.slotIndex] ? entry.slotIndex : -1;
      if (slot < 0) slot = Array.from({ length: MAX_CHARACTER_SLOTS }, (_, i) => i).find(i => !chars[i]) ?? -1;
      if (slot < 0) return { ok: false, status: 409, reason: 'Sem indice livre para revive; nenhum personagem foi apagado.' };
      const reviveIsExtra = normalCharacterCount(chars) >= characterSlotsUnlockedOf(currentAccount);
      if (reviveIsExtra && chars.some(c => c && c.reviveExtra))
        return { ok: false, status: 409, reason: 'slot extra de revive ja ocupado; nenhum personagem foi apagado.' };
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
        base.xp = Number.isFinite(body.xp) ? clampXp(base.level, body.xp) : ((best?.char.level || 1) < (entry.level || 1) ? 0 : base.xp || 0); if (Number.isFinite(body.xp)) base.xpCurveVersion = XP_CURVE_VERSION; // XP informado pelo admin ja e na curva atual
        base.kills = Math.max(base.kills || 0, int(body.kills, 0, 100_000_000, 0));
        base.stats = isObj(base.stats) ? base.stats : {};
        base.stats.drops = Math.max(base.stats.drops || 0, int(body.drops, 0, 100_000_000, 0));
        base.stats.rareItems = Math.max(base.stats.rareItems || 0, int(body.rareItems, 0, 10_000_000, 0));
      }
      base.x = CITY_CENTER.x; base.y = CITY_CENTER.y + 360; base.slotIndex = slot; base.reviveExtra = reviveIsExtra;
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
      const d = derived(char, effectiveUnlockedMap());
      char.hp = d.maxHp; char.mana = d.maxMana;
      char.points = Math.max(0, attrBudget(char.level) - ATTRS.reduce((sum, k) => sum + ((char.attrs || {})[k] || 5), 0));
      chars[slot] = char;
      for (const item of [...char.inventory, ...Object.values(char.equipment)]) registerItem(entry.accountKey, item, 'admin-revive', { transfer: true });
      store.memorial = store.memorial.filter(m => m.id !== entry.id);
      if (isObj(currentAccount.server)) {
        const ids = new Set([...(Array.isArray(currentAccount.server.revivedMemorialIds) ? currentAccount.server.revivedMemorialIds : []), entry.id]);
        currentAccount.server.revivedMemorialIds = [...ids].slice(-100);
      }
      store.tombstones = store.tombstones.filter(t => !(t.accountKey === entry.accountKey && ((entry.createdAt && t.createdAt === entry.createdAt) || t.id === entry.id)));
      if (isObj(currentAccount.server)) currentAccount.server.deaths = Math.max(0, (currentAccount.server.deaths || 0) - 1);
      const { guild, changed: guildChanged, restored: guildRestored } = restoreGuildForRevive(entry.accountKey, slot, entry.guildSnapshot || null);
      if (guild && (guildChanged || guildRestored)) for (const k of Object.keys(guild.members)) if (k !== entry.accountKey) bumpRevision(k, 'admin-revive-guild');
      recomputeLedger();
      return { ok: true, revived: true, alreadyAlive: false, partial: !exact, source: best?.source || 'memorial-partial', backupSlot: best?.backupSlot || null, backupStoreRevision: best?.storeRevision || null, skippedItems, guildPreserved: !!guild, guildRestored, guildName: guild?.name || null, partyRestored: false, slotIndex: slot, reviveExtra: !!char.reviveExtra, extraSlot: !!char.reviveExtra,
        character: { name: char.name, classId: char.classId, level: char.level, xp: Math.floor(char.xp || 0), kills: char.kills || 0, drops: char.stats?.drops || 0, rareItems: char.stats?.rareItems || 0, inventoryItems: char.inventory.length, equippedItems: Object.keys(char.equipment).length, potHp: char.potHp, potMp: char.potMp } };
    });
    if (result.ok && result.revived) { recoverableCache = { at: 0, entries: [], signature: '', diagnostics: null }; bumpRevision(entry.accountKey, 'admin-revive'); saveSoon(true); }
    return result;
  }

  // ---------- Compra de Glorys: cotacao PTAX e pedido pendente ----------
  // PTAX oficial de venda do Banco Central (Olinda, CotacaoDolarPeriodo
  // dos ultimos 10 dias p/ cobrir fim de semana e feriado; vale o ultimo
  // boletim). Cache curto em memoria; se a fonte falhar, ultima cotacao
  // conhecida so entra se recente e marcada quoteStaleFallback, senao
  // falha fechado e nenhum pedido nasce. Cotacao falsa so via
  // options.ptaxProvider do processo (teste), sem bypass em producao.
  let ptaxCache = null; // { sellRate, quotedAt, source, fetchedAtMs }
  let ptaxInFlight = null;
  async function fetchPtaxFromBcb() {
    const today = saoPauloToday();
    const end = new Date(Date.UTC(today.year, today.month - 1, today.day));
    const start = new Date(end.getTime() - 10 * 24 * 60 * 60 * 1000);
    const fmt = d => String(d.getUTCMonth() + 1).padStart(2, '0') + '-' +
      String(d.getUTCDate()).padStart(2, '0') + '-' + d.getUTCFullYear();
    const url = 'https://olinda.bcb.gov.br/olinda/servico/PTAX/versao/v1/odata/' +
      'CotacaoDolarPeriodo(dataInicial=@dataInicial,dataFinalCotacao=@dataFinalCotacao)' +
      "?@dataInicial='" + fmt(start) + "'&@dataFinalCotacao='" + fmt(end) +
      "'&$top=100&$format=json&$select=cotacaoCompra,cotacaoVenda,dataHoraCotacao";
    const res = await fetchImpl(url, {
      headers: { accept: 'application/json' },
      signal: typeof AbortSignal !== 'undefined' && AbortSignal.timeout ? AbortSignal.timeout(8000) : undefined,
    });
    if (!res || !res.ok) throw new Error('PTAX respondeu ' + (res ? res.status : 'sem resposta'));
    const data = await res.json();
    const rows = Array.isArray(data?.value) ? data.value : [];
    const last = [...rows].sort((a, b) => String(a?.dataHoraCotacao || '').localeCompare(String(b?.dataHoraCotacao || '')))
      .reverse().find(r => Number.isFinite(Number(r?.cotacaoVenda)) && Number(r.cotacaoVenda) > 0);
    if (!last) throw new Error('PTAX sem cotacao de venda no periodo');
    return { sellRate: Number(last.cotacaoVenda), quotedAt: clean(last.dataHoraCotacao, 40) || null, source: PTAX_SOURCE };
  }
  async function getPtaxQuote() {
    const now = Date.now();
    if (ptaxCache && now - ptaxCache.fetchedAtMs < ptaxCacheMs)
      return { ...ptaxCache, staleFallback: false, fromCache: true };
    if (!ptaxInFlight) {
      ptaxInFlight = (async () => {
        const raw = ptaxProvider ? await ptaxProvider() : await fetchPtaxFromBcb();
        const sellRate = Number(raw?.sellRate);
        if (!Number.isFinite(sellRate) || sellRate <= 0.1 || sellRate > 100)
          throw new Error('cotacao PTAX invalida');
        ptaxCache = {
          sellRate,
          quotedAt: typeof raw.quotedAt === 'string' ? clean(raw.quotedAt, 40) : null,
          source: typeof raw.source === 'string' && raw.source ? clean(raw.source, 120) : PTAX_SOURCE,
          fetchedAtMs: Date.now(),
        };
        return { ...ptaxCache, staleFallback: false, fromCache: false };
      })().finally(() => { ptaxInFlight = null; });
    }
    try {
      return await ptaxInFlight;
    } catch (err) {
      if (ptaxCache && Date.now() - ptaxCache.fetchedAtMs <= ptaxFallbackMaxMs)
        return { ...ptaxCache, staleFallback: true, fromCache: true };
      const fail = new Error('Cotação do dólar indisponível agora. Nenhum pedido foi criado. Tente de novo em instantes.');
      fail.code = 'ptax_unavailable';
      throw fail;
    }
  }
  const glorysQuoteFor = (usdCents, quote, now = Date.now()) => ({
    usdCents, glorys: glorysForUsdCents(usdCents),
    brlCents: brlCentsForGlorysOrder(usdCents, quote.sellRate),
    ptaxSellRate: quote.sellRate, spreadPercent: GLORYS_BUY_SPREAD_PERCENT,
    finalRate: glorysFinalRate(quote.sellRate),
    quoteSource: quote.source, quoteAt: quote.quotedAt,
    quoteFetchedAt: new Date(quote.fetchedAtMs).toISOString(),
    quoteStaleFallback: !!quote.staleFallback,
    quoteValidUntil: now + glorysOrderTtlMs, orderTtlMs: glorysOrderTtlMs,
    minUsdCents: GLORYS_BUY_MIN_USD_CENTS, maxUsdCents: GLORYS_BUY_MAX_USD_CENTS,
    pixAvailable: mercadoPagoPixEnabled,
  });
  const glorysOrdersOfAccount = accountKey =>
    Object.values(store.glorysOrders || {}).filter(o => o.accountKey === accountKey)
      .sort((a, b) => b.createdAt - a.createdAt);
  // Expira pendentes vencidos da conta (dentro do commit de quem chama).
  function expireGlorysOrders(accountKey, now = Date.now()) {
    let changed = 0;
    for (const order of Object.values(store.glorysOrders || {})) {
      if (order.accountKey !== accountKey) continue;
      if (order.status === 'pending_payment' && order.expiresAt <= now) {
        order.status = 'expired'; order.updatedAt = now; changed++;
      }
    }
    return changed;
  }
  // Criacao idempotente dentro da fila de mutacao: mesma chave devolve o
  // mesmo pedido (clique duplo, reconexao), um pendente por conta, e
  // nenhum caminho mexe no saldo. Cotacao vem travada de fora do commit.
  function createGlorysOrder(accountKey, { usdCents, idempotencyKey, quote }) {
    const account = store.accounts[accountKey];
    if (!account) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo.' };
    if (!accountProfileComplete(account))
      return { ok: false, status: 403, code: 'account_completion_required', missingFields: accountMissingFields(account), reason: 'Complete seu cadastro para comprar Glorys.' };
    if (!isObj(store.glorysOrders)) store.glorysOrders = {};
    const now = Date.now();
    expireGlorysOrders(accountKey, now);
    const mine = glorysOrdersOfAccount(accountKey);
    const sameKey = mine.find(o => o.idempotencyKey === idempotencyKey);
    if (sameKey) {
      if (sameKey.usdCents !== usdCents)
        return { ok: false, status: 409, code: 'idempotency_conflict', reason: 'Esse pedido já foi gerado com outro valor. Gere um novo pedido.' };
      return { ok: true, existing: true, order: glorysOrderPublic(sameKey, now), glorys: gloryBalanceOf(account) };
    }
    const pending = mine.find(o => o.status === 'pending_payment');
    if (pending)
      return { ok: true, existing: true, pendingExists: true, order: glorysOrderPublic(pending, now), glorys: gloryBalanceOf(account) };
    if (!quote)
      return { ok: false, status: 503, code: 'ptax_unavailable', reason: 'Cotação do dólar indisponível agora. Nenhum pedido foi criado. Tente de novo em instantes.' };
    const order = {
      id: newId('glorys-order'), accountKey, accountId: account.id,
      idempotencyKey, status: 'pending_payment',
      usdCents, glorys: glorysForUsdCents(usdCents),
      brlCents: brlCentsForGlorysOrder(usdCents, quote.sellRate),
      ptaxSellRate: quote.sellRate, spreadPercent: GLORYS_BUY_SPREAD_PERCENT,
      finalRate: glorysFinalRate(quote.sellRate),
      quoteSource: quote.source, quoteAt: quote.quotedAt,
      quoteFetchedAt: new Date(quote.fetchedAtMs).toISOString(),
      quoteStaleFallback: !!quote.staleFallback,
      createdAt: now, expiresAt: now + glorysOrderTtlMs, updatedAt: now,
      paymentProvider: null, paymentId: null, previousPaymentIds: [],
      paymentStatus: null, paymentStatusDetail: null, paymentAttempt: 1,
      pixQrCode: null, pixQrCodeBase64: null, pixError: null, pixErrorAt: null,
      paidAt: null, manualReview: null,
    };
    store.glorysOrders[order.id] = order;
    return { ok: true, existing: false, order: glorysOrderPublic(order, now), glorys: gloryBalanceOf(account) };
  }

  // ---------- Retirada de Glorys: pedido e reserva ----------
  // Nasce pending com reserva atomica no mesmo commit: debita do
  // disponivel e credita em glorysHeld. Um ativo (pending ou approved)
  // por conta. Idempotencia por chave do cliente: clique duplo e
  // reconexao devolvem o mesmo pedido sem reservar de novo. Rejeitar,
  // cancelar e expirar devolvem a reserva uma vez so (holdState trava a
  // segunda devolucao). Aprovar e pagar sao do dashboard posterior: a
  // transicao existe no servidor, mas nenhum endpoint de jogador alcanca
  // approved/paid/rejected neste item.
  const glorysWithdrawalsOfAccount = accountKey =>
    Object.values(store.glorysWithdrawals || {}).filter(o => o.accountKey === accountKey)
      .sort((a, b) => b.createdAt - a.createdAt);
  const withdrawalBalances = account => ({
    glorys: gloryBalanceOf(account), glorysHeld: gloryHeldOf(account),
    glorysTotal: gloryBalanceOf(account) + gloryHeldOf(account),
  });
  function transitionWithdrawalInStore(order, nextStatus, { now = Date.now(), reason = null, cpfMaskedBefore = null, cpfMaskedAfter = null, paymentReference = null } = {}) {
    const allowed = {
      pending: ['approved', 'rejected', 'cancelled', 'expired'],
      approved: ['paid', 'rejected', 'cancelled'],
    };
    if (order.status === nextStatus)
      return { ok: true, existing: true, changed: false, order };
    if (!(allowed[order.status] || []).includes(nextStatus))
      return { ok: false, status: 409, code: 'withdrawal_transition_not_allowed',
        reason: 'Esse pedido já foi encerrado e não muda mais.', order };
    const account = store.accounts[order.accountKey];
    ensureGlorysLedger(store, now);
    if (['rejected', 'cancelled', 'expired'].includes(nextStatus) && order.holdState === 'held') {
      if (account) {
        account.server.glorys = gloryBalanceOf(account) + order.glorys;
        account.server.glorysHeld = Math.max(0, gloryHeldOf(account) - order.glorys);
      }
      order.holdState = 'released';
    }
    if (nextStatus === 'paid' && order.holdState === 'held') {
      if (account) account.server.glorysHeld = Math.max(0, gloryHeldOf(account) - order.glorys);
      order.holdState = 'paid';
    }
    order.status = nextStatus;
    if (nextStatus === 'paid' && paymentReference) order.paymentReference = clean(paymentReference, 120);
    order.updatedAt = now;
    if (['paid', 'rejected', 'cancelled', 'expired'].includes(nextStatus)) order.settledAt = now;
    order.history = [...(order.history || []), { at: now, status: nextStatus, reason,
      ...(cpfMaskedBefore ? { cpfMaskedBefore } : {}),
      ...(cpfMaskedAfter ? { cpfMaskedAfter } : {}) }].slice(-20);
    // Trilha da retirada: devolucao nao muda circulacao, pagamento baixa
    // circulacao e esperado juntos. Id deterministico impede duplicar.
    if (account && ['rejected', 'cancelled', 'expired'].includes(nextStatus)) {
      recordGlorysMovement(store, { id: order.id + ':release', type: 'withdrawal_release',
        accountKey: order.accountKey, account, amount: 0,
        availableDelta: order.glorys, heldDelta: -order.glorys,
        reason: reason || nextStatus, reference: order.id, source: 'withdrawal', at: now });
    }
    if (account && nextStatus === 'paid') {
      recordGlorysMovement(store, { id: order.id + ':paid', type: 'withdrawal_paid',
        accountKey: order.accountKey, account, amount: -order.glorys,
        availableDelta: 0, heldDelta: -order.glorys,
        reason: reason || (order.paymentReference ? 'pagamento manual ref ' + order.paymentReference : 'pagamento manual'),
        reference: order.id, source: 'withdrawal', at: now });
    }
    if (account) bumpRevision(order.accountKey, 'glorys-withdrawal');
    return { ok: true, existing: false, changed: true, order };
  }
  // Expira pendentes vencidos da conta devolvendo a reserva (dentro do
  // commit de quem chama).
  function expireGlorysWithdrawals(accountKey, now = Date.now()) {
    let changed = 0;
    for (const order of Object.values(store.glorysWithdrawals || {})) {
      if (order.accountKey !== accountKey) continue;
      if (order.status === 'pending' && order.expiresAt <= now) {
        transitionWithdrawalInStore(order, 'expired', { now, reason: 'expired' });
        changed++;
      }
    }
    return changed;
  }
  function createGlorysWithdrawal(accountKey, { glorys, idempotencyKey, destination, quote = null }) {
    const account = store.accounts[accountKey];
    if (!account) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo.' };
    if (!accountProfileComplete(account))
      return { ok: false, status: 403, code: 'account_completion_required', missingFields: accountMissingFields(account), reason: 'Complete seu cadastro para pedir retirada.' };
    const amount = validateGlorysWithdrawalAmount(glorys);
    if (!amount.ok) return { ...amount, ...withdrawalBalances(account) };
    const dest = validateWithdrawalDestination(account, destination);
    if (!dest.ok) return { ...dest, ...withdrawalBalances(account) };
    if (!isObj(store.glorysWithdrawals)) store.glorysWithdrawals = {};
    const now = Date.now();
    expireGlorysWithdrawals(accountKey, now);
    const mine = glorysWithdrawalsOfAccount(accountKey);
    const sameKey = mine.find(o => o.idempotencyKey === idempotencyKey);
    if (sameKey) {
      if (sameKey.glorys !== amount.glorys ||
          JSON.stringify(sameKey.destinationPrivate) !== JSON.stringify(dest.destinationPrivate))
        return { ok: false, status: 409, code: 'idempotency_conflict', reason: 'Esse pedido já foi gerado com outro valor ou destino. Gere um novo pedido.', ...withdrawalBalances(account) };
      return { ok: true, existing: true, order: glorysWithdrawalPublic(sameKey), ...withdrawalBalances(account) };
    }
    const active = mine.find(o => o.status === 'pending' || o.status === 'approved');
    if (active)
      return { ok: true, existing: true, pendingExists: true, order: glorysWithdrawalPublic(active), ...withdrawalBalances(account) };
    if (gloryBalanceOf(account) < amount.glorys)
      return { ok: false, status: 400, code: 'insufficient_glorys', reason: 'Saldo disponível insuficiente para essa retirada.', ...withdrawalBalances(account) };
    // Sem PTAX nao nasce pedido novo: o valor em reais precisa nascer
    // fixado para o Pix. Replay e pedido ativo acima nao precisam dela.
    if (!quote || !validPtaxRate(Number(quote.sellRate)))
      return { ok: false, status: 503, code: 'ptax_unavailable', reason: 'Cotação do dólar indisponível agora. Nenhum pedido foi criado. Tente de novo em instantes.', ...withdrawalBalances(account) };
    const order = {
      id: newId('glorys-withdrawal'), accountKey, accountId: account.id,
      idempotencyKey, status: 'pending', glorys: amount.glorys,
      destinationPrivate: dest.destinationPrivate,
      destinationMasked: dest.destinationMasked,
      conversion: glorysWithdrawalConversion(amount.glorys, quote, now),
      holdState: 'held',
      createdAt: now, expiresAt: now + glorysWithdrawalTtlMs, updatedAt: now, settledAt: null,
      history: [{ at: now, status: 'pending', reason: 'created' }],
    };
    ensureGlorysLedger(store, now);
    account.server.glorys = gloryBalanceOf(account) - amount.glorys;
    account.server.glorysHeld = gloryHeldOf(account) + amount.glorys;
    store.glorysWithdrawals[order.id] = order;
    recordGlorysMovement(store, { id: order.id + ':hold', type: 'withdrawal_hold',
      accountKey, account, amount: 0, availableDelta: -amount.glorys, heldDelta: amount.glorys,
      reason: 'reserva de retirada', reference: order.id, source: 'withdrawal', at: now });
    bumpRevision(accountKey, 'glorys-withdrawal');
    return { ok: true, existing: false, order: glorysWithdrawalPublic(order), ...withdrawalBalances(account) };
  }
  function cancelGlorysWithdrawal(accountKey, withdrawalId) {
    const account = store.accounts[accountKey];
    if (!account) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo.' };
    expireGlorysWithdrawals(accountKey);
    const order = (store.glorysWithdrawals || {})[withdrawalId];
    if (!order || order.accountKey !== accountKey)
      return { ok: false, status: 404, code: 'withdrawal_not_found', reason: 'Pedido de retirada não encontrado.', ...withdrawalBalances(account) };
    if (order.status === 'approved')
      return { ok: false, status: 409, code: 'withdrawal_already_approved', reason: 'Esse pedido já foi aprovado e não pode ser cancelado aqui.', order: glorysWithdrawalPublic(order), ...withdrawalBalances(account) };
    const result = transitionWithdrawalInStore(order, 'cancelled', { reason: 'owner-cancel' });
    if (!result.ok)
      return { ...result, order: glorysWithdrawalPublic(order), ...withdrawalBalances(account) };
    return { ok: true, existing: !!result.existing, order: glorysWithdrawalPublic(order), ...withdrawalBalances(account) };
  }
  // Troca de CPF com pedido ativo cancela e devolve a reserva, com
  // auditoria mascarada. Nunca redireciona para o CPF novo em silencio e
  // o pedido guarda o destino mascarado da epoca.
  function cancelWithdrawalsForCpfChange(accountKey, prevCpf, nextCpf) {
    let changed = 0;
    for (const order of Object.values(store.glorysWithdrawals || {})) {
      if (order.accountKey !== accountKey) continue;
      if (order.status === 'pending' || order.status === 'approved') {
        transitionWithdrawalInStore(order, 'cancelled', { reason: 'cpf-change',
          cpfMaskedBefore: maskCpf(prevCpf), cpfMaskedAfter: maskCpf(nextCpf) });
        changed++;
      }
    }
    return changed;
  }
  // Transicao interna do dashboard posterior (processo, sem rota de
  // jogador): aprovar mantem a reserva, pagar baixa a reserva, rejeitar
  // devolve. Roda no commit, entao persiste atomico com o saldo.
  async function transitionGlorysWithdrawal(withdrawalId, nextStatus, opts = {}) {
    return commit(() => {
      const order = (store.glorysWithdrawals || {})[withdrawalId];
      if (!order) return { ok: false, status: 404, code: 'withdrawal_not_found', reason: 'Pedido de retirada não encontrado.' };
      const result = transitionWithdrawalInStore(order, nextStatus, opts);
      const account = store.accounts[order.accountKey];
      return { ...result, order: glorysWithdrawalPublic(order),
        ...(account ? withdrawalBalances(account) : {}) };
    });
  }

  // ---------- Dashboard admin: resumo, contas, pedidos e trilha ----------
  // Tudo mascarado: nunca CPF completo, email completo, IP, accountKey,
  // agencia ou conta completa em lista ou resposta do dashboard.
  const maskEmail = email => {
    const text = typeof email === 'string' ? email.trim().toLowerCase() : '';
    const at = text.indexOf('@');
    if (at < 1) return null;
    return text[0] + '***@' + text.slice(at + 1);
  };
  const charactersOfAccount = account => (account.profile?.characters || [])
    .map((c, slotIndex) => c ? { name: c.name, classId: c.classId, level: c.level,
      slotIndex, createdAt: c.createdAt || null, reviveExtra: !!c.reviveExtra,
      attrs: Object.fromEntries(ATTRS.map(k => [k, c.attrs?.[k] || 5])),
      points: Math.max(0, 5 + 5 * (clamp(c.level, 1, MAX_LEVEL) - 1) -
        ATTRS.reduce((s, k) => s + Math.max(0, (c.attrs?.[k] || 5) - 5), 0)) } : null)
    .filter(Boolean);
  function onlineAdminList() {
    return [...clients.values()]
      .filter(c => c.player && !c.ghostUntil && !c.superseded)
      .map(c => { const map = mapIdAt(c.player.x, c.player.y);
        const biome = BIOMES.find(b => b.id === map || map === 'bridge:' + b.id);
        return { name: c.player.name, login: store.accounts[c.accountKey]?.login || null,
          classId: c.player.classId, level: c.player.level, map,
          biome: map === 'city' ? 'Cidade Central' : (biome ? biome.name : null) }; })
      .sort((a, b) => a.name.localeCompare(b.name));
  }
  function petAdminState(account) {
    if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
    account.server.pets = normalizePets(account.server.pets);
    const pets = account.server.pets;
    const catalog = PET_CATALOG.map(pet => ({
      ...pet, unlocked: !!pets.unlocked[pet.key], active: pets.active === pet.key,
      kills: pets.kills[pet.key] || 0, level: pets.progress[pet.key]?.level || 1,
    }));
    const unlockedCount = catalog.filter(pet => pet.unlocked).length;
    return { catalog, active: pets.active || null,
      activePet: catalog.find(pet => pet.active) || null,
      recalled: !!pets.recalled, mode: normalizePetMode(pets.mode),
      unlockedCount, total: catalog.length, xpBonusPercent: unlockedCount,
      audit: petAdminAuditOf(account).slice(-10).map(e => ({ ...e })) };
  }
  function accountAdminPublic(accountKey, account, onlineLogins = null) {
    const glorys = gloryBalanceOf(account), glorysHeld = gloryHeldOf(account);
    const chars = account.profile?.characters || [];
    return { login: account.login, characters: charactersOfAccount(account),
      emailMasked: maskEmail(account.private?.email), cpfMasked: maskCpf(storedCpfOf(account)),
      glorys, glorysHeld, glorysTotal: glorys + glorysHeld,
      characterSlotsUnlocked: characterSlotsUnlockedOf(account),
      characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS,
      exclusiveDualblade: accountCanUseDualblade(account),
      normalCharacters: normalCharacterCount(chars),
      reviveExtraCharacters: chars.filter(c => c && c.reviveExtra).length,
      slotAdminAudit: slotAdminAuditOf(account).slice(-10).map(e => ({ ...e })),
      pets: petAdminState(account),
      characterRenameAudit: (Array.isArray(account.server?.characterRenameAudit) ? account.server.characterRenameAudit : []).slice(-10).map(e => ({ ...e })),
      characterAttrResetAudit: (Array.isArray(account.server?.characterAttrResetAudit) ? account.server.characterAttrResetAudit : []).slice(-10).map(e => ({ ...e })),
      online: onlineLogins ? onlineLogins.has(account.login) : false,
      createdAt: account.createdAt || null };
  }
  const movementAdminPublic = m => ({
    id: m.id, type: m.type, login: m.login, amount: m.amount,
    availableDelta: m.availableDelta, heldDelta: m.heldDelta,
    availableAfter: m.availableAfter, heldAfter: m.heldAfter, balanceAfter: m.balanceAfter,
    at: new Date(m.at).toISOString(), day: m.day, reason: m.reason, reference: m.reference,
    source: m.source, counterpartyLogin: m.counterpartyLogin, itemName: m.itemName,
    priceGlorys: m.priceGlorys, feeGlorys: m.feeGlorys,
  });
  function buyOrderAdminPublic(order) {
    const account = store.accounts[order.accountKey];
    return { id: order.id, status: glorysOrderStatusAt(order),
      login: account?.login || null, characters: account ? charactersOfAccount(account) : [],
      glorys: order.glorys, usdCents: order.usdCents, brlCents: order.brlCents,
      ptaxSellRate: order.ptaxSellRate, spreadPercent: order.spreadPercent, finalRate: order.finalRate,
      createdAt: order.createdAt, expiresAt: order.expiresAt,
      pixAvailable: glorysOrderPublic(order).pixAvailable,
      paymentProvider: order.paymentProvider || null,
      paymentId: order.paymentId || null,
      previousPaymentIds: order.previousPaymentIds || [],
      paymentStatus: order.paymentStatus || null,
      paymentStatusDetail: order.paymentStatusDetail || null,
      pixError: order.pixError || null,
      paidAt: order.paidAt || null,
      manualReview: order.manualReview ? { ...order.manualReview } : null };
  }
  function withdrawalAdminPublic(order) {
    const account = store.accounts[order.accountKey];
    return { id: order.id, status: order.status, login: account?.login || null,
      characters: account ? charactersOfAccount(account) : [],
      glorys: order.glorys, destination: clone(order.destinationMasked),
      conversion: normalizeWithdrawalConversion(order.conversion, order.glorys),
      paymentReference: order.paymentReference || null,
      createdAt: order.createdAt, expiresAt: order.expiresAt,
      updatedAt: order.updatedAt, settledAt: order.settledAt || null,
      history: (order.history || []).map(h => ({ at: h.at, status: h.status, reason: h.reason || null })) };
  }
  function findAccountEntry(targetRaw) {
    const target = clean(targetRaw || '', 120).toLowerCase();
    if (!target) return null;
    // Personagem morto tambem encontra a conta (memorial/tombstone):
    // buscar "Aventureiro" depois da morte nao pode dar conta nao encontrada.
    const deadKeys = new Set([...(store.memorial || []), ...(store.tombstones || [])]
      .filter(m => m.name?.toLowerCase() === target).map(m => m.accountKey));
    return Object.entries(store.accounts).find(([key, account]) =>
      key === target || account.login?.toLowerCase() === target || account.id === target ||
      account.private?.email?.toLowerCase() === target || deadKeys.has(key) ||
      (account.profile?.characters || []).some(c => c && c.name.toLowerCase() === target)) || null;
  }
  // Busca do reset admin: conta, personagem ou email, sem caixa/acento.
  // Nome repetido NAO escolhe a primeira conta: devolve todas p/ o
  // dashboard pedir login/email exato antes de gerar qualquer senha.
  function findAccountEntries(targetRaw) {
    const raw = clean(targetRaw || '', 254).trim();
    if (!raw) return [];
    const lower = raw.toLowerCase(), wanted = normalizeLoginName(raw);
    const deadKeys = new Set([...(store.memorial || []), ...(store.tombstones || [])]
      .filter(m => wanted.length >= 2 && normalizeLoginName(m.name) === wanted).map(m => m.accountKey));
    return Object.entries(store.accounts).filter(([key, account]) =>
      key === lower || account.login?.toLowerCase() === lower || account.id === raw ||
      emailKeyOf(account) === lower || deadKeys.has(key) ||
      (wanted.length >= 2 && normalizeLoginName(account.private?.name) === wanted) ||
      (wanted.length >= 2 && (account.profile?.characters || []).some(c => c && normalizeLoginName(c.name) === wanted)));
  }
  function temporaryPassword() {
    // 12 simbolos sem caracteres ambiguos, agrupados p/ Marcelo ditar/
    // colar. Entropia ~59 bits; so o hash scrypt fica no banco.
    const alphabet = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
    const bytes = crypto.randomBytes(12);
    const chars = [...bytes].map(b => alphabet[b % alphabet.length]).join('');
    return chars.slice(0, 4) + '-' + chars.slice(4, 8) + '-' + chars.slice(8, 12);
  }
  function appendPasswordAudit(account, entry) {
    if (!isObj(account.private)) account.private = { name: null, email: null, cpf: null };
    const audit = Array.isArray(account.private.passwordAudit) ? account.private.passwordAudit : [];
    audit.push(entry);
    account.private.passwordAudit = audit.slice(-20);
  }

  // Liberar pet pelo dashboard: pet e da conta (vale p/ todos os
  // personagens), mas a busca pode ser por conta ou personagem e um
  // personagem de referencia pode ficar na auditoria. O primeiro pet
  // liberado ja nasce ativo; pet ativo existente nunca e trocado sem
  // o jogador escolher. Auth admin/token e CSRF sao da rota.
  async function grantPetAdmin(accountKey, body = {}, adminLoginUsed = 'admin-token') {
    const petType = clean(body.petType || body.pet || '', 48).trim();
    const pet = PET_CATALOG_BY_KEY.get(petType);
    if (!pet)
      return { ok: false, status: 400, code: 'invalid_pet',
        reason: 'Pet inválido. Escolha um dos 15 pets comuns da lista.' };
    const confirmation = clean(body.confirmation || body.confirm || '', 48).trim();
    if (confirmation !== pet.key)
      return { ok: false, status: 400, code: 'confirmation_mismatch',
        reason: 'Confirmação não confere: confirme liberando ' + pet.name + '.' };
    const characterName = clean(body.characterName || body.character || '', 24).trim();
    const wantedSlot = Number.isInteger(body.slotIndex) ? body.slotIndex : null;
    const wantedCreatedAt = Number.isFinite(body.createdAt) && body.createdAt > 0 ? body.createdAt : null;
    const reason = clean(body.reason || '', 240) || null;
    const result = await commit(() => {
      const account = store.accounts[accountKey];
      if (!account) return { ok: false, status: 404, code: 'account_not_found', reason: 'Conta não encontrada.' };
      let character = null;
      if (characterName || wantedSlot !== null || wantedCreatedAt !== null) {
        const matches = (account.profile?.characters || [])
          .map((char, slotIndex) => ({ char, slotIndex }))
          .filter(({ char, slotIndex }) => char &&
            (!characterName || normalizeLoginName(char.name) === normalizeLoginName(characterName)) &&
            (wantedSlot === null || slotIndex === wantedSlot) &&
            (wantedCreatedAt === null || char.createdAt === wantedCreatedAt));
        if (!matches.length)
          return { ok: false, status: 404, code: 'character_not_found',
            reason: 'Personagem de referência não encontrado nesta conta. Nenhum pet foi liberado.',
            account: accountAdminPublic(accountKey, account) };
        if (matches.length > 1)
          return { ok: false, status: 409, code: 'character_ambiguous',
            reason: 'Mais de um personagem confere com a referência. Confira o slot antes de liberar.',
            account: accountAdminPublic(accountKey, account) };
        character = { name: matches[0].char.name, slotIndex: matches[0].slotIndex,
          createdAt: matches[0].char.createdAt || null };
      }
      if (!isObj(account.server)) account.server = { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0 };
      account.server.pets = normalizePets(account.server.pets);
      const pets = account.server.pets;
      const beforeUnlocked = !!pets.unlocked[pet.key];
      const unlockedBefore = petUnlockedCount(pets);
      const activeBefore = pets.active || null;
      let activated = false;
      if (!beforeUnlocked) {
        pets.unlocked[pet.key] = true;
        pets.progress[pet.key] = normalizePetProgressEntry(pets.progress[pet.key]);
        if (unlockedBefore === 0) {
          pets.active = pet.key;
          pets.recalled = false;
          activated = true;
        }
      } else if (unlockedBefore === 1 && !pets.active) {
        // Primeiro/único pet ja liberado mas recolhido ou sem ativo:
        // liberar de novo pelo dashboard deixa ele ativo, como pedido.
        pets.active = pet.key;
        pets.recalled = false;
        activated = true;
      }
      const changed = !beforeUnlocked || activated;
      if (!changed)
        return { ok: true, changed: false, existing: true, alreadyUnlocked: true, accountKey,
          pet: { ...pet, unlocked: true, active: pets.active === pet.key },
          activated: false, active: pets.active || null,
          pets: petAdminState(account), account: accountAdminPublic(accountKey, account),
          __noSave: true };
      const auditEntry = { id: newId('petgrant'), at: Date.now(),
        action: 'admin-grant-pet', source: 'admin-dashboard',
        adminLogin: adminLoginUsed, petType: pet.key, petName: pet.name,
        biomeId: pet.biomeId, biomeName: pet.biomeName,
        beforeUnlocked, afterUnlocked: true,
        activeBefore, activeAfter: pets.active || null, activated,
        character, reason };
      account.server.petAdminAudit = normalizePetAdminAudit(
        [...petAdminAuditOf(account), auditEntry]);
      account.updatedAt = Date.now();
      bumpRevision(accountKey, 'pet-granted-admin', false); // avisa depois do commit salvar
      return { ok: true, changed: true, existing: false, alreadyUnlocked: beforeUnlocked,
        accountKey, pet: { ...pet, unlocked: true, active: pets.active === pet.key },
        activated, active: pets.active || null, audit: auditEntry,
        pets: petAdminState(account), account: accountAdminPublic(accountKey, account) };
    });
    if (result.ok && result.changed) {
      // Online ve na hora: perfil novo + runtime/HUD do pet e presenca
      // pros vizinhos, sem relogar nem trocar pet ativo existente.
      for (const c of clients.values()) {
        if (c.accountKey !== result.accountKey || !c.player || c.superseded) continue;
        ensurePetRuntime(c);
        sendPetState(c, true);
        broadcastState(c, true);
        send(c, { type: 'petUnlocked', petType: result.pet.key,
          xpBonus: result.pets.unlockedCount * PET_XP_PER, adminGranted: true });
      }
      notifyProfile(result.accountKey, 'pet-granted-admin');
      saveSoon(true);
    }
    return result;
  }

  // Apagar personagem pelo dashboard (Marcelo, 2026-12-17: Kazuto
  // Kirigaya voltava apos apagar). Remove SO o personagem confirmado
  // da conta resolvida, grava tombstone reason deleted (merge local,
  // CAS, memorial local e backup recuperavel respeitam), limpa o
  // memorial/snapshot da mesma identidade p/ nao reviver depois e
  // registra auditoria na conta. Bau, anuncios, Glorys, slots e os
  // outros personagens ficam intactos. Confirmacao = nome exato.
  async function deleteCharacterAdmin(accountKey, body = {}, adminLoginUsed = 'admin-token') {
    const characterName = clean(body.characterName || body.name || body.character || '', 24).trim();
    const confirmation = clean(body.confirmation || body.confirm || '', 24).trim();
    if (characterName.length < 2)
      return { ok: false, status: 400, code: 'character_name_required', reason: 'Informe o nome do personagem.' };
    if (normalizeLoginName(confirmation) !== normalizeLoginName(characterName))
      return { ok: false, status: 400, code: 'confirmation_mismatch',
        reason: 'Confirmação não confere: digite/clique confirmando o nome exato do personagem.' };
    const wantedSlot = Number.isInteger(body.slotIndex) ? body.slotIndex : null;
    const wantedCreatedAt = Number.isFinite(body.createdAt) && body.createdAt > 0 ? body.createdAt : null;
    const reason = clean(body.reason || '', 240) || null;
    const result = await commit(() => {
      const account = store.accounts[accountKey];
      if (!account) return { ok: false, status: 404, code: 'account_not_found', reason: 'Conta não encontrada.' };
      const chars = account.profile?.characters || [];
      const matches = chars.map((char, slotIndex) => ({ char, slotIndex }))
        .filter(({ char, slotIndex }) => char &&
          normalizeLoginName(char.name) === normalizeLoginName(characterName) &&
          (wantedSlot === null || slotIndex === wantedSlot) &&
          (wantedCreatedAt === null || char.createdAt === wantedCreatedAt));
      if (!matches.length) {
        const already = (store.tombstones || []).some(t => t.reason === 'deleted' &&
          t.accountKey === accountKey && normalizeLoginName(t.name) === normalizeLoginName(characterName) &&
          (wantedSlot === null || !Number.isInteger(t.slotIndex) || t.slotIndex === wantedSlot));
        if (already) return { ok: true, changed: false, existing: true, alreadyDeleted: true,
          accountKey, deleted: { name: characterName, slotIndex: wantedSlot },
          account: accountAdminPublic(accountKey, account), __noSave: true };
        return { ok: false, status: 404, code: 'character_not_found',
          reason: 'Personagem não encontrado nesta conta. Nada foi apagado.',
          account: accountAdminPublic(accountKey, account) };
      }
      if (matches.length > 1)
        return { ok: false, status: 409, code: 'character_ambiguous',
          reason: 'Mais de um personagem com esse nome nesta conta. Confira o slot antes de apagar.',
          account: accountAdminPublic(accountKey, account) };
      const { char: old, slotIndex: slot } = matches[0];
      const identity = { name: old.name, classId: old.classId, level: old.level,
        createdAt: old.createdAt || null, slotIndex: slot, reviveExtra: !!old.reviveExtra };
      account.profile.characters[slot] = null;
      // Tombstone permanente da identidade: e ele que barra merge
      // local velho, CAS de instancia antiga, memorial local e
      // recuperavel de backup. Recriar o mesmo nome depois (createdAt
      // novo) nao e bloqueado.
      if (!(store.tombstones || []).some(t => t.reason === 'deleted' &&
          tombstoneMatchesCharacter(t, accountKey, old, slot))) {
        store.tombstones.push({ id: newId('tombstone'), accountKey, accountId: account.id,
          name: old.name, classId: old.classId, level: old.level,
          cause: 'excluido pelo dashboard', seconds: old.playSeconds || 0,
          at: new Date().toISOString(), reservedUntil: Date.now() + 2 * 60 * 60 * 1000,
          createdAt: old.createdAt || null, slotIndex: slot, reason: 'deleted',
          source: 'admin-dashboard' });
        if (store.tombstones.length > 1000) store.tombstones = store.tombstones.slice(-1000);
      }
      // Memorial/snapshot da mesma identidade sai junto: apagar de
      // verdade nao deixa revive possivel depois. Morte de outro
      // personagem (createdAt diferente) fica.
      const memorialBefore = (store.memorial || []).length;
      store.memorial = (store.memorial || []).filter(m => !(m.accountKey === accountKey &&
        characterIdentityMatches(m, old)));
      const memorialPurged = memorialBefore - store.memorial.length;
      if (Array.isArray(account.profile.memorial))
        account.profile.memorial = account.profile.memorial.filter(m => !characterIdentityMatches(m, old));
      // Guardas de loot do personagem apagado nao ressuscitam item.
      if (Array.isArray(account.server?.lootGuards))
        account.server.lootGuards = account.server.lootGuards.filter(g => !(g &&
          g.slotIndex === slot && (!g.charCreatedAt || !old.createdAt || g.charCreatedAt === old.createdAt)));
      if (isObj(account.server?.buffsBySlot)) delete account.server.buffsBySlot[slot];
      // Referencias de amigo apontam p/ conta+slot: sem limpar, o
      // proximo personagem do slot herdaria a amizade do apagado.
      for (const other of Object.values(store.accounts))
        for (const c of other.profile?.characters || [])
          if (c && Array.isArray(c.friends))
            c.friends = c.friends.filter(f => !(f.accountKey === accountKey && f.slotIndex === slot));
      // Guild e da conta: membro passa a mostrar outro personagem da
      // conta; sem nenhum personagem, sai da guild (lider transfere).
      const guild = guildOfAccount(accountKey);
      if (guild?.members?.[accountKey] &&
          normalizeLoginName(guild.members[accountKey].charName) === normalizeLoginName(old.name)) {
        const remaining = (account.profile.characters || []).find(Boolean);
        if (remaining) {
          guild.members[accountKey].charName = remaining.name;
          guild.members[accountKey].classId = remaining.classId;
          guild.members[accountKey].level = remaining.level;
        } else {
          const wasLeader = guild.leaderAccountKey === accountKey;
          delete guild.members[accountKey];
          const rest = Object.keys(guild.members);
          if (!rest.length) delete store.guilds[guild.id];
          else if (wasLeader) {
            guild.leaderAccountKey = rest[0];
            if (guild.members[rest[0]]) guild.members[rest[0]].role = 'leader';
          }
        }
      }
      if (!isObj(account.server)) account.server = {};
      const audit = Array.isArray(account.server.characterDeleteAudit)
        ? account.server.characterDeleteAudit : [];
      audit.push({ id: newId('chardelete'), at: Date.now(),
        action: 'admin-delete-character', source: 'admin-dashboard',
        adminLogin: adminLoginUsed, character: identity, memorialPurged, reason });
      account.server.characterDeleteAudit = audit.slice(-20);
      account.updatedAt = Date.now();
      bumpRevision(accountKey, 'character-deleted-admin', false); // avisa depois do commit salvar
      return { ok: true, changed: true, existing: false, accountKey,
        deleted: identity, memorialPurged,
        account: accountAdminPublic(accountKey, account) };
    });
    if (result.ok && result.changed) {
      recoverableCache = { at: 0, entries: [], signature: '', diagnostics: null };
      memorialSummaryCache.clear(); // nome novo no memorial da identidade
      // Quem estava jogando com o personagem apagado sai sem gravar
      // de volta; os outros clientes da conta recebem o perfil novo.
      for (const c of [...clients.values()]) {
        if (c.accountKey !== result.accountKey || !c.player || c.superseded) continue;
        if (c.slotIndex === result.deleted.slotIndex &&
            normalizeLoginName(c.player.name) === normalizeLoginName(result.deleted.name))
          supersedeClient(c, 'session-ended', { persist: false });
      }
      notifyProfile(result.accountKey, 'character-deleted-admin');
      for (const c of clients.values()) if (c.player && !c.superseded) sendFriends(c);
      saveSoon(true);
    }
    return result;
  }

  // Renomear personagem pelo dashboard (Marcelo, 2026-12-17:
  // Espadachim -> Akihiko Kayaba, classe continua Espadachim). So o
  // nome muda, na mesma identidade slot+classe+createdAt: progresso,
  // itens, baú, amigos (conta+slot), guilda, mercado e memorial da
  // identidade acompanham. Nome vivo continua unico sem caixa/acento
  // e nome reservado por morte de outro jogador nao entra. Snapshot
  // velho com nome antigo casa pela identidade e o reconcile restaura
  // o nome do servidor, sem duplicar nem reverter.
  function validateCharacterRename(raw) {
    if (typeof raw !== 'string') return { ok: false, code: 'invalid_character_name',
      reason: 'Informe o nome novo do personagem.' };
    const name = clean(raw, 80).replace(/\s+/g, ' ').trim();
    if (name.length < 2 || name.length > 24 ||
        !/^[\p{L}\p{N}][\p{L}\p{N} '\-]*[\p{L}\p{N}]$/u.test(name) ||
        (name.match(/\p{L}/gu) || []).length < 2)
      return { ok: false, code: 'invalid_character_name',
        reason: 'Nome novo inválido. Use de 2 a 24 caracteres, com letras, números, espaços, hífen ou apóstrofo.' };
    return { ok: true, name };
  }
  async function renameCharacterAdmin(accountKey, body = {}, adminLoginUsed = 'admin-token') {
    const currentName = clean(body.currentName || body.characterName || body.name || body.character || '', 24).trim();
    const wanted = validateCharacterRename(body.newName || body.renameTo || '');
    if (currentName.length < 2)
      return { ok: false, status: 400, code: 'character_name_required', reason: 'Informe o nome atual do personagem.' };
    if (!wanted.ok) return { ok: false, status: 400, code: wanted.code, reason: wanted.reason };
    const confirmation = clean(body.confirmation || body.confirm || '', 80).replace(/\s+/g, ' ').trim();
    if (normalizeLoginName(confirmation) !== normalizeLoginName(wanted.name))
      return { ok: false, status: 400, code: 'confirmation_mismatch',
        reason: 'Confirmação não confere: confirme o nome novo exato do personagem.' };
    const wantedSlot = Number.isInteger(body.slotIndex) ? body.slotIndex : null;
    const wantedCreatedAt = Number.isFinite(body.createdAt) && body.createdAt > 0 ? body.createdAt : null;
    const reason = clean(body.reason || '', 240) || null;
    const result = await commit(() => {
      const account = store.accounts[accountKey];
      if (!account) return { ok: false, status: 404, code: 'account_not_found', reason: 'Conta não encontrada.' };
      const chars = account.profile?.characters || [];
      const matches = chars.map((char, slotIndex) => ({ char, slotIndex }))
        .filter(({ char, slotIndex }) => char &&
          normalizeLoginName(char.name) === normalizeLoginName(currentName) &&
          (wantedSlot === null || slotIndex === wantedSlot) &&
          (wantedCreatedAt === null || char.createdAt === wantedCreatedAt));
      if (!matches.length) {
        // Clique repetido depois de renomear: mesma identidade ja com o
        // nome novo e auditoria da troca = sucesso sem mudar nada.
        const audit = Array.isArray(account.server?.characterRenameAudit)
          ? account.server.characterRenameAudit : [];
        const prior = [...audit].reverse().find(e =>
          normalizeLoginName(e.oldName) === normalizeLoginName(currentName) &&
          normalizeLoginName(e.newName) === normalizeLoginName(wanted.name) &&
          (wantedSlot === null || e.slotIndex === wantedSlot) &&
          (wantedCreatedAt === null || e.createdAt === wantedCreatedAt));
        const renamed = prior ? chars[prior.slotIndex] : null;
        if (prior && renamed && renamed.createdAt === prior.createdAt &&
            normalizeLoginName(renamed.name) === normalizeLoginName(wanted.name))
          return { ok: true, changed: false, existing: true, alreadyRenamed: true, accountKey,
            character: { name: renamed.name, classId: renamed.classId, level: renamed.level,
              slotIndex: prior.slotIndex, createdAt: renamed.createdAt || null },
            renamed: { oldName: prior.oldName, newName: renamed.name, classId: renamed.classId,
              level: renamed.level, slotIndex: prior.slotIndex, createdAt: renamed.createdAt || null },
            account: accountAdminPublic(accountKey, account), __noSave: true };
        return { ok: false, status: 404, code: 'character_not_found',
          reason: 'Personagem não encontrado nesta conta. Nada foi renomeado.',
          account: accountAdminPublic(accountKey, account) };
      }
      if (matches.length > 1)
        return { ok: false, status: 409, code: 'character_ambiguous',
          reason: 'Mais de um personagem com esse nome nesta conta. Confira o slot antes de renomear.',
          account: accountAdminPublic(accountKey, account) };
      const { char, slotIndex: slot } = matches[0];
      const oldName = char.name;
      if (oldName === wanted.name)
        return { ok: true, changed: false, existing: true, accountKey,
          character: { name: char.name, classId: char.classId, level: char.level,
            slotIndex: slot, createdAt: char.createdAt || null },
          renamed: { oldName, newName: char.name, classId: char.classId, level: char.level,
            slotIndex: slot, createdAt: char.createdAt || null },
          account: accountAdminPublic(accountKey, account), __noSave: true };
      const nameTaken = Object.entries(store.accounts).some(([key, other]) =>
        (other.profile?.characters || []).some((c, i) => c &&
          !(key === accountKey && i === slot) &&
          normalizeLoginName(c.name) === normalizeLoginName(wanted.name)));
      if (nameTaken)
        return { ok: false, status: 409, code: 'character_name_taken',
          reason: 'Já existe personagem vivo com esse nome. Nada foi renomeado.',
          account: accountAdminPublic(accountKey, account) };
      if (nameReservedByOther(wanted.name, accountKey))
        return { ok: false, status: 409, code: 'character_name_reserved',
          reason: 'Esse nome está reservado por 2 horas após a morte de outro jogador. Nada foi renomeado.',
          account: accountAdminPublic(accountKey, account) };
      const identity = { name: oldName, classId: char.classId, createdAt: char.createdAt || null };
      char.name = wanted.name;
      char.slotIndex = slot;
      // Guilda e da conta, mas o membro representativo guarda o nome.
      const guild = guildOfAccount(accountKey);
      if (guild?.members?.[accountKey] &&
          normalizeLoginName(guild.members[accountKey].charName) === normalizeLoginName(oldName)) {
        guild.members[accountKey].charName = wanted.name;
        guild.members[accountKey].classId = char.classId;
        guild.members[accountKey].level = char.level;
      }
      // Anuncios abertos/fechados do vendedor acompanham o nome atual;
      // transacao historica fica como estava no dia da venda.
      let listingsRenamed = 0;
      for (const listing of Object.values(store.market?.listings || {}))
        if (listing.sellerAccountKey === accountKey &&
            normalizeLoginName(listing.sellerName) === normalizeLoginName(oldName)) {
          listing.sellerName = wanted.name;
          listing.sellerClassId = char.classId;
          listingsRenamed++;
        }
      // Memorial/tombstone da MESMA identidade: revive nao ressuscita
      // o nome antigo nem duplica o personagem renomeado.
      let memorialRenamed = 0;
      const renameMemorialEntry = entry => {
        if (!entry || !characterIdentityMatches(entry, identity)) return;
        entry.name = wanted.name;
        if (isObj(entry.snapshot)) entry.snapshot.name = wanted.name;
        memorialRenamed++;
      };
      for (const entry of store.memorial || [])
        if (entry.accountKey === accountKey) renameMemorialEntry(entry);
      for (const entry of store.tombstones || [])
        if (entry.accountKey === accountKey) renameMemorialEntry(entry);
      if (Array.isArray(account.profile.memorial))
        for (const entry of account.profile.memorial) renameMemorialEntry(entry);
      if (!isObj(account.server)) account.server = {};
      const audit = Array.isArray(account.server.characterRenameAudit)
        ? account.server.characterRenameAudit : [];
      const auditEntry = { id: newId('charrename'), at: Date.now(),
        action: 'admin-rename-character', source: 'admin-dashboard',
        adminLogin: adminLoginUsed, oldName, newName: wanted.name,
        classId: char.classId, level: char.level, slotIndex: slot,
        createdAt: char.createdAt || null, listingsRenamed, memorialRenamed, reason };
      audit.push(auditEntry);
      account.server.characterRenameAudit = audit.slice(-20);
      account.updatedAt = Date.now();
      bumpRevision(accountKey, 'character-renamed-admin', false); // avisa depois do commit salvar
      return { ok: true, changed: true, existing: false, accountKey,
        character: { name: char.name, classId: char.classId, level: char.level,
          slotIndex: slot, createdAt: char.createdAt || null },
        renamed: { oldName, newName: wanted.name, classId: char.classId, level: char.level,
          slotIndex: slot, createdAt: char.createdAt || null },
        listingsRenamed, memorialRenamed, audit: auditEntry,
        account: accountAdminPublic(accountKey, account) };
    });
    if (result.ok && result.changed) {
      recoverableCache = { at: 0, entries: [], signature: '', diagnostics: null };
      memorialSummaryCache.clear(); // nome novo no memorial da identidade
      // Online com o personagem renomeado: nome vivo troca na hora, sem
      // derrubar sessao nem perder posicao/HP/PT.
      for (const c of clients.values()) {
        if (c.accountKey !== result.accountKey || !c.player || c.superseded) continue;
        if (c.slotIndex === result.renamed.slotIndex &&
            normalizeLoginName(c.player.name) === normalizeLoginName(result.renamed.oldName)) {
          c.player.name = result.renamed.newName;
          broadcastState(c, true);
          const party = partyOf(c); if (party) sendParty(party);
        }
      }
      notifyProfile(result.accountKey, 'character-renamed-admin');
      for (const c of clients.values()) if (c.player && !c.superseded) sendFriends(c);
      broadcast({ type: 'marketState', listings: marketListingsPublic(), feePercent: MARKET_FEE_PERCENT });
      saveSoon(true);
    }
    return result;
  }


  // Reset de atributos pelo dashboard (Marcelo, 2026-12-17): zera o
  // distribuido para base 5 e devolve todos os pontos do nivel
  // (5 + 5 por nivel acima do 1). Nivel/XP/itens/skills/classe ficam.
  // HP/mana atuais so clampam no teto novo, sem matar nem curar.
  // attrResetId novo marca o reset: snapshot velho sem o marcador nao
  // redistribui de volta no reconcile nem no merge do cliente; quem
  // ja recebeu o reset gasta normalmente. Repetir ja zerado e
  // idempotente, sem auditoria falsa.
  async function resetCharacterAttrsAdmin(accountKey, body = {}, adminLoginUsed = 'admin-token') {
    const characterName = clean(body.characterName || body.name || body.character || '', 24).trim();
    const confirmation = clean(body.confirmation || body.confirm || '', 24).trim();
    if (characterName.length < 2)
      return { ok: false, status: 400, code: 'character_name_required', reason: 'Informe o nome do personagem.' };
    if (normalizeLoginName(confirmation) !== normalizeLoginName(characterName))
      return { ok: false, status: 400, code: 'confirmation_mismatch',
        reason: 'Confirmação não confere: confirme o nome exato do personagem.' };
    const wantedSlot = Number.isInteger(body.slotIndex) ? body.slotIndex : null;
    const wantedCreatedAt = Number.isFinite(body.createdAt) && body.createdAt > 0 ? body.createdAt : null;
    const reason = clean(body.reason || '', 240) || null;
    const summaryOf = (char, slot) => ({ name: char.name, classId: char.classId,
      level: char.level, xp: char.xp, slotIndex: slot,
      createdAt: char.createdAt || null,
      attrs: Object.fromEntries(ATTRS.map(k => [k, char.attrs?.[k] || 5])),
      points: Math.max(0, 5 + 5 * (clamp(char.level, 1, MAX_LEVEL) - 1) -
        ATTRS.reduce((s, k) => s + Math.max(0, (char.attrs?.[k] || 5) - 5), 0)) });
    const result = await commit(() => {
      const account = store.accounts[accountKey];
      if (!account) return { ok: false, status: 404, code: 'account_not_found', reason: 'Conta não encontrada.' };
      const chars = account.profile?.characters || [];
      const matches = chars.map((char, slotIndex) => ({ char, slotIndex }))
        .filter(({ char, slotIndex }) => char &&
          normalizeLoginName(char.name) === normalizeLoginName(characterName) &&
          (wantedSlot === null || slotIndex === wantedSlot) &&
          (wantedCreatedAt === null || char.createdAt === wantedCreatedAt));
      if (!matches.length)
        return { ok: false, status: 404, code: 'character_not_found',
          reason: 'Personagem não encontrado nesta conta. Nada foi resetado.',
          account: accountAdminPublic(accountKey, account) };
      if (matches.length > 1)
        return { ok: false, status: 409, code: 'character_ambiguous',
          reason: 'Mais de um personagem com esse nome nesta conta. Confira o slot antes de resetar.',
          account: accountAdminPublic(accountKey, account) };
      const { char, slotIndex: slot } = matches[0];
      const before = summaryOf(char, slot);
      const alreadyBase = ATTRS.every(k => (char.attrs?.[k] || 5) === 5);
      if (alreadyBase)
        return { ok: true, changed: false, existing: true, alreadyReset: true, accountKey,
          character: before, before, after: before,
          account: accountAdminPublic(accountKey, account), __noSave: true };
      const online = [...clients.values()].find(c => c.accountKey === accountKey &&
        c.slotIndex === slot && c.player && !c.superseded);
      const hpBefore = online ? online.player.hp : char.hp;
      const manaBefore = online ? online.player.mana : char.mana;
      char.attrs = Object.fromEntries(ATTRS.map(k => [k, 5]));
      char.points = 5 + 5 * (clamp(char.level, 1, MAX_LEVEL) - 1);
      char.attrResetId = newId('attrreset');
      const d = derived(char, effectiveUnlockedMap());
      const maxHp = online ? effectiveMaxHp(online, char) : d.maxHp;
      char.hp = clamp(hpBefore || maxHp, 1, maxHp);
      char.mana = clamp(manaBefore || 0, 0, d.maxMana);
      if (!isObj(account.server)) account.server = {};
      const audit = Array.isArray(account.server.characterAttrResetAudit)
        ? account.server.characterAttrResetAudit : [];
      const auditEntry = { id: newId('attrreset-audit'), at: Date.now(),
        action: 'admin-reset-character-attrs', source: 'admin-dashboard',
        adminLogin: adminLoginUsed,
        character: { name: char.name, classId: char.classId, level: char.level,
          slotIndex: slot, createdAt: char.createdAt || null },
        beforeAttrs: before.attrs, afterAttrs: { ...char.attrs },
        pointsBefore: before.points, pointsAfter: char.points, reason };
      audit.push(auditEntry);
      account.server.characterAttrResetAudit = audit.slice(-20);
      account.updatedAt = Date.now();
      bumpRevision(accountKey, 'character-attrs-reset-admin', false); // avisa depois do commit salvar
      return { ok: true, changed: true, existing: false, accountKey,
        character: summaryOf(char, slot), before, after: summaryOf(char, slot),
        vitals: { hp: Math.round(char.hp), maxHp, mana: Math.round(char.mana), maxMana: d.maxMana },
        audit: auditEntry, account: accountAdminPublic(accountKey, account) };
    });
    if (result.ok && result.changed) {
      // Online com o personagem resetado: vitais clampam na hora, sem
      // derrubar sessao, posicao, HP alem do teto novo nem PT.
      for (const c of clients.values()) {
        if (c.accountKey !== result.accountKey || !c.player || c.superseded) continue;
        if (c.slotIndex === result.character.slotIndex &&
            normalizeLoginName(c.player.name) === normalizeLoginName(result.character.name)) {
          c.player.maxHp = result.vitals.maxHp; c.player.maxMana = result.vitals.maxMana;
          c.player.hp = clamp(c.player.hp, 1, result.vitals.maxHp);
          c.player.mana = clamp(c.player.mana, 0, result.vitals.maxMana);
          send(c, { type: 'vitals', hp: Math.round(c.player.hp), maxHp: c.player.maxHp,
            mana: Math.round(c.player.mana), maxMana: c.player.maxMana,
            serverTime: Date.now(), buffs: buffStateFor(c) });
          broadcastState(c, true);
        }
      }
      notifyProfile(result.accountKey, 'character-attrs-reset-admin');
      saveSoon(true);
    }
    return result;
  }

  // Criar o Espadachim exclusivo do Marcelo pelo dashboard, depois de
  // publicar a classe. So a conta autorizada, so no slot normal livre ja
  // desbloqueado, nome fixo Espadachim, idempotente e com auditoria.
  // Nao apaga nem move personagem, nao libera slot e nao credita nada.
  async function createExclusiveDualbladeAdmin(accountKey, body = {}, adminLoginUsed = 'admin-token') {
    const confirmation = clean(body.confirmation || body.confirm || '', 24).trim();
    if (normalizeLoginName(confirmation) !== normalizeLoginName(EXCLUSIVE_DUALBLADE_CHARACTER_NAME))
      return { ok: false, status: 400, code: 'confirmation_mismatch',
        reason: 'Confirmação não confere: confirme criando o personagem Espadachim.' };
    const result = await commit(() => {
      const account = store.accounts[accountKey];
      if (!account) return { ok: false, status: 404, code: 'account_not_found', reason: 'Conta não encontrada.' };
      if (!accountCanUseDualblade(account))
        return { ok: false, status: 403, code: 'exclusive_class_forbidden',
          reason: 'Espadachim é classe exclusiva da conta do Marcelo. Nada foi criado.',
          account: accountAdminPublic(accountKey, account) };
      const chars = account.profile?.characters || [];
      // Renomear o Espadachim nao libera criar outro: a classe exclusiva
      // ja existente na conta e a trava, nao o nome atual dela.
      const existingSlot = chars.findIndex(c => c && c.classId === EXCLUSIVE_DUALBLADE_CLASS);
      if (existingSlot >= 0) {
        const existing = chars[existingSlot];
        return { ok: true, changed: false, existing: true, accountKey,
          character: { name: existing.name, classId: existing.classId, level: existing.level,
            slotIndex: existingSlot, createdAt: existing.createdAt || null },
          account: accountAdminPublic(accountKey, account), __noSave: true };
      }
      const nameTaken = Object.entries(store.accounts).some(([, other]) =>
        (other.profile?.characters || []).some(c => c &&
          normalizeLoginName(c.name) === normalizeLoginName(EXCLUSIVE_DUALBLADE_CHARACTER_NAME)));
      if (nameTaken)
        return { ok: false, status: 409, code: 'character_name_taken',
          reason: 'Já existe personagem vivo chamado Espadachim. Nada foi criado.',
          account: accountAdminPublic(accountKey, account) };
      if (nameReservedByOther(EXCLUSIVE_DUALBLADE_CHARACTER_NAME, accountKey))
        return { ok: false, status: 409, code: 'character_name_reserved',
          reason: 'Nome Espadachim reservado por morte recente. Nada foi criado.',
          account: accountAdminPublic(accountKey, account) };
      const unlocked = characterSlotsUnlockedOf(account);
      const normalCount = normalCharacterCount(chars);
      if (normalCount >= unlocked)
        return { ok: false, status: 409, code: 'no_free_character_slot',
          reason: 'Conta sem slot normal livre desbloqueado. Nada foi criado e nenhum personagem foi apagado.',
          characterSlotsUnlocked: unlocked, normalCharacters: normalCount,
          account: accountAdminPublic(accountKey, account) };
      let slot = chars.findIndex((c, i) => !c && i < MAX_NORMAL_CHARACTER_SLOTS);
      if (slot < 0) slot = chars.length < MAX_CHARACTER_SLOTS ? chars.length : -1;
      if (slot < 0)
        return { ok: false, status: 409, code: 'no_free_character_slot',
          reason: 'Conta sem índice livre para personagem. Nada foi criado.',
          account: accountAdminPublic(accountKey, account) };
      const now = Date.now();
      const character = normalizeCharacter({
        name: EXCLUSIVE_DUALBLADE_CHARACTER_NAME,
        classId: EXCLUSIVE_DUALBLADE_CLASS,
        level: 1, xp: 0, xpCurveVersion: XP_CURVE_VERSION,
        attackSpeedVersion: ATTACK_SPEED_VERSION,
        attrs: Object.fromEntries(ATTRS.map(k => [k, 5])),
        x: CITY_CENTER.x, y: CITY_CENTER.y + 360,
        hp: 1, mana: 1, potHp: 0, potMp: 0,
        inventory: [], equipment: {}, createdAt: now, kills: 0,
        playSeconds: 0, stats: { elites: 0, bossKills: 0, bridges: {}, rareItems: 0, drops: 0, deaths: 0 },
        tutorial: { step: 0, done: false, skipped: false },
        slotIndex: slot, friendCode: null, friends: [],
        worldScale170: true, cityScale2: true, reviveExtra: false,
        facing: Math.PI / 2, aimAngle: Math.PI / 2, moveAngle: Math.PI / 2,
        bestiary: {},
      }, slot);
      if (!character)
        return { ok: false, status: 500, code: 'character_create_failed',
          reason: 'Não consegui montar o personagem Espadachim. Nada foi criado.',
          account: accountAdminPublic(accountKey, account) };
      const d = derived(character, effectiveUnlockedMap());
      character.hp = d.maxHp; character.mana = d.maxMana; character.points = 5;
      account.profile.characters[slot] = character;
      if (!isObj(account.server)) account.server = {};
      const audit = Array.isArray(account.server.exclusiveCharacterAudit)
        ? account.server.exclusiveCharacterAudit : [];
      audit.push({ id: newId('exclusive-char'), at: now,
        action: 'admin-create-exclusive-dualblade', source: 'admin-dashboard',
        adminLogin: adminLoginUsed,
        character: { name: character.name, classId: character.classId,
          level: character.level, slotIndex: slot, createdAt: character.createdAt } });
      account.server.exclusiveCharacterAudit = audit.slice(-20);
      account.updatedAt = now;
      bumpRevision(accountKey, 'exclusive-dualblade-created-admin', false);
      return { ok: true, changed: true, existing: false, accountKey,
        character: { name: character.name, classId: character.classId,
          level: character.level, slotIndex: slot, createdAt: character.createdAt },
        account: accountAdminPublic(accountKey, account) };
    });
    if (result.ok && result.changed) {
      ensureFriendCodes();
      notifyProfile(result.accountKey, 'exclusive-dualblade-created-admin');
      saveSoon(true);
    }
    return result;
  }

  function dashboardSummary() {
    const baselineCreated = ensureGlorysLedger(store);
    const online = onlineAdminList();
    const onlineLogins = new Set(online.map(o => o.login).filter(Boolean));
    const reconciliation = glorysReconciliationOf(store);
    const accounts = Object.entries(store.accounts)
      .map(([key, account]) => accountAdminPublic(key, account, onlineLogins))
      .sort((a, b) => b.glorysTotal - a.glorysTotal);
    const purchasedByDayMap = new Map();
    for (const m of store.glorysLedger.movements) {
      if (m.type !== 'purchase_credit') continue;
      const entry = purchasedByDayMap.get(m.day) || { day: m.day, glorys: 0, count: 0 };
      entry.glorys += m.amount; entry.count++; purchasedByDayMap.set(m.day, entry);
    }
    const feeMovements = store.glorysLedger.movements.filter(m => m.type === 'market_fee');
    const summary = {
      ok: true,
      permadeathEnabled: PERMADEATH_ENABLED,
      kaito: bossMonster ? { level: bossMonster.level, hp: bossMonster.maxHp, damage: Math.round(bossMonster.baseDamage || bossMonster.damage), xp: bossMonster.xp, defense: Math.round(bossMonster.defense * 10) / 10, respawnSeconds: bossRespawnMs / 1000, deadUntil: bossMonster.deadUntil || 0 } : null,
      onlineCount: onlineCount(), online,
      onlinePeakToday: { count: onlinePeak.count, at: onlinePeak.at ? new Date(onlinePeak.at).toISOString() : null },
      accountsCount: Object.keys(store.accounts).length,
      charactersCount: Object.values(store.accounts)
        .reduce((n, a) => n + (a.profile?.characters || []).filter(Boolean).length, 0),
      overview: (() => {
        const chars = Object.values(store.accounts).flatMap(a => (a.profile?.characters || []).filter(Boolean));
        const classes = {};
        for (const c of chars) classes[c.classId] = (classes[c.classId] || 0) + 1;
        const sales = store.glorysLedger.movements.filter(m => m.type === 'market_fee');
        const feesByDayMap = new Map();
        for (const m of sales) { const e = feesByDayMap.get(m.day) || { day: m.day, fees: 0, sales: 0, volume: 0 };
          e.fees += Math.abs(m.amount); e.sales++; e.volume += m.priceGlorys || 0; feesByDayMap.set(m.day, e); }
        const itemCounts = new Map();
        for (const m of sales) if (m.itemName) itemCounts.set(m.itemName, (itemCounts.get(m.itemName) || 0) + 1);
        const now = Date.now();
        const lastSeen = new Map();
        for (const sess of sessions.values()) if (sess.accountKey)
          lastSeen.set(sess.accountKey, Math.max(lastSeen.get(sess.accountKey) || 0, sess.lastSeenAt || sess.createdAt || 0));
        return {
          classes, guildsCount: Object.keys(store.guilds).length,
          guildMembers: Object.values(store.guilds).reduce((n, g) => n + Object.keys(g.members || {}).length, 0),
          deaths: (store.memorial || []).length,
          drops: chars.reduce((n, c) => n + (c.stats?.drops || 0), 0),
          kills: chars.reduce((n, c) => n + (c.kills || 0), 0),
          permadeathEnabled: PERMADEATH_ENABLED,
          unlockedMap: effectiveUnlockedMap(), earnedUnlockedMap: earnedUnlockedMap(), releasedMapCap: releasedMapCap(), map2Locked: effectiveUnlockedMap() < 2, bossFirstKillAt: store.boss?.firstKillAt || null,
          circulation: reconciliation.circulation,
          salesCount: sales.length,
          salesVolume: sales.reduce((n, m) => n + (m.priceGlorys || 0), 0),
          feeAverage: sales.length ? reconciliation.counters.feesBurned / sales.length : 0,
          feesByDay: [...feesByDayMap.values()].sort((a, b) => a.day.localeCompare(b.day)).slice(-31),
          topItems: [...itemCounts.entries()].map(([name, count]) => ({ name, count }))
            .sort((a, b) => b.count - a.count).slice(0, 10),
          activeToday: [...lastSeen.values()].filter(t => now - t < 86400000).length,
          active7d: [...lastSeen.values()].filter(t => now - t < 7 * 86400000).length,
          withdrawalsPending: Object.values(store.glorysWithdrawals || {}).filter(w => w.status === 'pending').length,
          marketListingsOpen: Object.values(store.market.listings).filter(l => l.status === 'open').length,
        };
      })(),
      reconciliation: {
        baseline: { circulation: reconciliation.baseline.circulation,
          at: new Date(reconciliation.baseline.at).toISOString() },
        available: reconciliation.available, held: reconciliation.held,
        circulation: reconciliation.circulation, expected: reconciliation.expected,
        difference: reconciliation.difference, alert: reconciliation.alert,
        counters: reconciliation.counters,
        discrepancies: reconciliation.discrepancies.map(({ accountKey, ...rest }) => rest),
      },
      purchasedByDay: [...purchasedByDayMap.values()].sort((a, b) => a.day.localeCompare(b.day)).slice(-31),
      fees: { total: reconciliation.counters.feesBurned, count: feeMovements.length,
        transactions: feeMovements.slice(-100).reverse().map(m => ({
          at: new Date(m.at).toISOString(), day: m.day, sellerLogin: m.login,
          buyerLogin: m.counterpartyLogin, itemName: m.itemName,
          priceGlorys: m.priceGlorys, feeGlorys: Math.abs(m.amount), reference: m.reference })) },
      systemRevenue: (() => { const sales = store.glorysLedger.movements.filter(m => m.type === 'npc_potion_sale');
        const byDay = new Map(); for (const m of sales) { const e = byDay.get(m.day) || { day: m.day, glorys: 0, sales: 0 };
          e.glorys += Math.abs(m.amount); e.sales++; byDay.set(m.day, e); }
        return { total: reconciliation.counters.systemRevenue || 0, count: sales.length,
          byDay: [...byDay.values()].sort((a, b) => a.day.localeCompare(b.day)).slice(-31),
          transactions: sales.slice(-100).reverse().map(m => ({ at: new Date(m.at).toISOString(), day: m.day,
            buyerLogin: m.login, itemName: m.itemName, priceGlorys: Math.abs(m.amount), reference: m.reference })) }; })(),
      buyOrders: Object.values(store.glorysOrders || {})
        .sort((a, b) => b.createdAt - a.createdAt).slice(0, 100).map(buyOrderAdminPublic),
      withdrawals: Object.values(store.glorysWithdrawals || {})
        .sort((a, b) => b.createdAt - a.createdAt).slice(0, 100).map(withdrawalAdminPublic),
      accounts: accounts.slice(0, 500), accountsListed: Math.min(accounts.length, 500),
      recentMovements: store.glorysLedger.movements.slice(-50).reverse().map(movementAdminPublic),
      movementsCount: store.glorysLedger.movements.length,
      withdrawalDestinationReveal: 'pending_decision',
    };
    return { summary, baselineCreated };
  }
  // Credito de compra confirmada: funcao de processo para o item do
  // Mercado Pago chamar so depois do webhook confirmado. Nenhuma rota de
  // jogador alcanca isto. Idempotente pela referencia do pedido.
  async function creditPurchasedGlorys({ accountKey, amount, reference, reason = 'compra de Glorys confirmada' } = {}) {
    const result = await commit(() => {
      const account = store.accounts[accountKey];
      if (!account) return { ok: false, status: 404, reason: 'Conta nao encontrada.' };
      if (!Number.isInteger(amount) || amount <= 0 || amount > 1_000_000_000)
        return { ok: false, status: 400, reason: 'Quantidade de Glorys invalida.' };
      const ref = clean(reference || '', 120);
      if (!ref) return { ok: false, status: 400, reason: 'Referencia do pedido ausente.' };
      ensureGlorysLedger(store);
      const movementId = 'purchase-' + crypto.createHash('sha256').update(ref).digest('hex').slice(0, 32);
      if (store.glorysLedger.movements.some(m => m.id === movementId))
        return { ok: true, existing: true, accountKey, amount, glorys: gloryBalanceOf(account), movementId };
      account.server.glorys = gloryBalanceOf(account) + amount;
      recordGlorysMovement(store, { id: movementId, type: 'purchase_credit', accountKey, account,
        amount, reason, reference: ref, source: 'purchase' });
      bumpRevision(accountKey, 'glorys-purchase');
      return { ok: true, existing: false, accountKey, amount, glorys: account.server.glorys, movementId };
    });
    if (result.ok && !result.existing) {
      const account = store.accounts[result.accountKey];
      notifyAccount(result.accountKey, { type: 'glorysCredited', amount: result.amount, glorys: result.glorys, source: 'purchase' });
      notifyAccount(result.accountKey, { type: 'marketState', listings: marketListingsPublic(), glorys: result.glorys, glorysHeld: account ? gloryHeldOf(account) : 0, feePercent: MARKET_FEE_PERCENT });
    }
    return result;
  }

  // ---------- HTTP ----------
  // Rate limit de auth em memoria, com TTL por entrada e teto de tamanho
  // (mapa nao cresce sem fim): cadastro por IP, falhas de login por
  // IP+identificador e por IP. Reiniciar o servidor zera as janelas.
  const authRate = new Map(); // chave -> { count, resetAt }
  const AUTH_RATE_MAX_KEYS = 10000;
  function pruneAuthRate(now = Date.now()) {
    for (const [key, entry] of authRate) if (!entry || entry.resetAt <= now) authRate.delete(key);
    while (authRate.size > AUTH_RATE_MAX_KEYS) authRate.delete(authRate.keys().next().value);
  }
  // Registra 1 tentativa e devolve segundos p/ tentar de novo (0 = ok).
  function authRateHit(key, limit, windowMs) {
    const now = Date.now();
    if (authRate.size > 1024) pruneAuthRate(now);
    let entry = authRate.get(key);
    if (!entry || entry.resetAt <= now) { entry = { count: 0, resetAt: now + windowMs }; authRate.set(key, entry); }
    entry.count++;
    if (authRate.size > AUTH_RATE_MAX_KEYS) pruneAuthRate(now);
    return entry.count > limit ? Math.max(1, Math.ceil((entry.resetAt - now) / 1000)) : 0;
  }
  const authRateRetry = (key, limit) => {
    const entry = authRate.get(key);
    return entry && entry.resetAt > Date.now() && entry.count >= limit
      ? Math.max(1, Math.ceil((entry.resetAt - Date.now()) / 1000)) : 0;
  };
  // ---------- Mercado Pago Checkout Transparente: so Pix ----------
  // Sem cartao e sem sair do jogo: o servidor cria o pagamento Pix com o
  // valor em BRL travado no pedido, referencia externa igual ao id do
  // pedido e chave de idempotencia estavel por pedido e tentativa. O
  // pedido ja nasce gravado antes da chamada externa: se a API falhar ou
  // o commit do QR conflitar, tentar de novo com a mesma chave devolve o
  // mesmo pagamento, sem duplicar pedido nem pagamento. Credito so pelo
  // webhook com assinatura valida (ou pela consulta curta do dono, que
  // busca o pagamento na API do mesmo jeito): nenhum caminho de jogador
  // credita compra, e o valor e a referencia sao conferidos na API
  // antes de chamar creditPurchasedGlorys uma vez so.
  const MP_WEBHOOK_PATH = '/api/mercado-pago/webhook';
  const pixInFlight = new Map(); // orderId -> promessa de criacao
  const pixSyncInFlight = new Map(); // paymentId -> promessa de sincronizacao
  const pixLastSyncAt = new Map(); // orderId -> ms da ultima consulta a API
  const mercadoPagoNotificationUrlFor = req => {
    if (mercadoPagoNotificationUrl) return mercadoPagoNotificationUrl;
    if (publicBaseUrl) return publicBaseUrl + MP_WEBHOOK_PATH;
    const host = String(req?.headers?.host || '').trim();
    if (!/^[A-Za-z0-9.-]+(?::\d{1,5})?$/.test(host)) return null;
    const local = /^(localhost|127\.0\.0\.1)(:\d+)?$/.test(host);
    let proto = local ? 'http' : 'https';
    if (trustProxy) {
      const forwarded = String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim().toLowerCase();
      if (forwarded === 'http' || forwarded === 'https') proto = forwarded;
    }
    return proto + '://' + host + MP_WEBHOOK_PATH;
  };
  // Validade do Pix no formato que a API espera, no fuso de Sao Paulo.
  const mpExpirationFor = ms => {
    const parts = new Intl.DateTimeFormat('en-CA', { timeZone: 'America/Sao_Paulo',
      year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit',
      minute: '2-digit', second: '2-digit', hourCycle: 'h23' }).formatToParts(ms);
    const get = type => parts.find(part => part.type === type)?.value;
    const asUtc = Date.UTC(Number(get('year')), Number(get('month')) - 1, Number(get('day')),
      Number(get('hour')), Number(get('minute')), Number(get('second')));
    const offsetMin = Math.round((asUtc - Math.floor(ms / 1000) * 1000) / 60000);
    const sign = offsetMin < 0 ? '-' : '+';
    const abs = Math.abs(offsetMin);
    const offset = sign + String(Math.floor(abs / 60)).padStart(2, '0') + ':' +
      String(abs % 60).padStart(2, '0');
    return get('year') + '-' + get('month') + '-' + get('day') + 'T' +
      get('hour') + ':' + get('minute') + ':' + get('second') + '.000' + offset;
  };
  // Chamada a API sem vazar segredo: erro vira codigo generico, corpo de
  // erro da API nao e guardado nem devolvido, e nada e logado aqui.
  async function mercadoPagoApi(pathname, { method = 'GET', body = null, idempotencyKey = null } = {}) {
    let res;
    try {
      res = await mercadoPagoFetch(mercadoPagoApiBase + pathname, {
        method,
        headers: { 'content-type': 'application/json', accept: 'application/json',
          authorization: 'Bearer ' + mercadoPagoAccessToken,
          ...(idempotencyKey ? { 'x-idempotency-key': idempotencyKey } : {}) },
        ...(body ? { body: JSON.stringify(body) } : {}),
        signal: typeof AbortSignal !== 'undefined' && AbortSignal.timeout ? AbortSignal.timeout(10000) : undefined,
      });
    } catch {
      const err = new Error('mercado_pago_unreachable'); err.code = 'mercado_pago_unreachable'; throw err;
    }
    let data = null;
    try { data = await res.json(); } catch { data = null; }
    if (!res || !res.ok) {
      const err = new Error('mercado_pago_http_' + (res ? res.status : 'sem_resposta'));
      err.code = 'mercado_pago_http_error'; err.status = res ? res.status : 0;
      throw err;
    }
    return data;
  }
  const pixOrderSnapshot = orderId => {
    const order = (store.glorysOrders || {})[orderId];
    return order ? glorysOrderPublic(order) : null;
  };
  async function ensureMercadoPagoPix(orderId, accountKey, notificationUrl) {
    if (!mercadoPagoPixEnabled)
      return { ok: false, code: 'pix_not_configured', order: pixOrderSnapshot(orderId) };
    if (pixInFlight.has(orderId)) return pixInFlight.get(orderId);
    const run = (async () => {
      const order = (store.glorysOrders || {})[orderId];
      if (!order || order.accountKey !== accountKey)
        return { ok: false, code: 'order_not_found', order: null };
      if (glorysOrderStatusAt(order) !== 'pending_payment')
        return { ok: true, existing: true, order: glorysOrderPublic(order) };
      if (order.pixQrCode && !MP_TERMINAL_PAYMENT_STATUSES.has(order.paymentStatus))
        return { ok: true, existing: true, order: glorysOrderPublic(order) };
      const account = store.accounts[accountKey];
      const email = emailKeyOf(account);
      if (!email) {
        await commit(() => {
          const fresh = (store.glorysOrders || {})[orderId];
          if (fresh && glorysOrderStatusAt(fresh) === 'pending_payment') {
            fresh.pixError = 'Complete o email da conta para gerar o Pix.';
            fresh.pixErrorAt = Date.now(); fresh.updatedAt = Date.now();
          }
          return { ok: true };
        });
        return { ok: false, code: 'payer_email_missing', order: pixOrderSnapshot(orderId) };
      }
      // Pagamento anterior recusado ou cancelado: nova tentativa com
      // chave nova, mas so depois do estado terminal gravado. Clique
      // duplo simultaneo cai na mesma promessa e na mesma chave.
      let attempt = order.paymentAttempt || 1;
      if (order.paymentId && MP_TERMINAL_PAYMENT_STATUSES.has(order.paymentStatus)) {
        const bumped = await commit(() => {
          const fresh = (store.glorysOrders || {})[orderId];
          if (!fresh || fresh.accountKey !== accountKey) return { ok: false, status: 404 };
          if (glorysOrderStatusAt(fresh) !== 'pending_payment') return { ok: true, attempt: fresh.paymentAttempt || 1 };
          if (fresh.paymentId && MP_TERMINAL_PAYMENT_STATUSES.has(fresh.paymentStatus)) {
            fresh.previousPaymentIds = [...new Set([...(fresh.previousPaymentIds || []), fresh.paymentId])].slice(-5);
            fresh.paymentId = null; fresh.paymentStatus = null; fresh.paymentStatusDetail = null;
            fresh.pixQrCode = null; fresh.pixQrCodeBase64 = null;
            fresh.paymentAttempt = Math.min(20, (fresh.paymentAttempt || 1) + 1);
            fresh.updatedAt = Date.now();
          }
          return { ok: true, attempt: fresh.paymentAttempt || 1 };
        });
        if (!bumped.ok) return { ok: false, code: 'order_not_found', order: null };
        attempt = bumped.attempt;
        const after = (store.glorysOrders || {})[orderId];
        if (!after || glorysOrderStatusAt(after) !== 'pending_payment')
          return { ok: true, existing: true, order: after ? glorysOrderPublic(after) : null };
        if (after.pixQrCode) return { ok: true, existing: true, order: glorysOrderPublic(after) };
      }
      const freshOrder = (store.glorysOrders || {})[orderId];
      const retry = authRateHit('mercado-pago-create:' + accountKey, 10, 60 * 1000);
      if (retry)
        return { ok: false, code: 'rate_limited', retryAfter: retry, order: glorysOrderPublic(freshOrder) };
      let payment;
      try {
        payment = await mercadoPagoApi('/v1/payments', { method: 'POST',
          idempotencyKey: 'wohg-' + orderId + '-a' + attempt,
          body: {
            transaction_amount: freshOrder.brlCents / 100,
            description: 'Glorys War of the Holy Grail ' + freshOrder.glorys,
            payment_method_id: 'pix',
            external_reference: orderId,
            date_of_expiration: mpExpirationFor(freshOrder.expiresAt),
            ...(notificationUrl ? { notification_url: notificationUrl } : {}),
            payer: { email },
          } });
      } catch {
        await commit(() => {
          const fresh = (store.glorysOrders || {})[orderId];
          if (fresh && glorysOrderStatusAt(fresh) === 'pending_payment' && !fresh.pixQrCode) {
            fresh.pixError = 'Não foi possível gerar o Pix agora. Seu pedido continua aguardando pagamento, tente de novo.';
            fresh.pixErrorAt = Date.now(); fresh.updatedAt = Date.now();
          }
          return { ok: true };
        });
        return { ok: false, code: 'pix_create_failed', order: pixOrderSnapshot(orderId) };
      }
      const txData = isObj(payment?.point_of_interaction?.transaction_data)
        ? payment.point_of_interaction.transaction_data : {};
      const paymentId = cleanPaymentId(payment?.id);
      const qrCode = cleanPixQrCode(txData.qr_code);
      const qrCodeBase64 = cleanPixQrBase64(txData.qr_code_base64);
      const paymentStatus = MP_PAYMENT_STATUSES.has(payment?.status) ? payment.status : 'pending';
      if (!paymentId || !qrCode || String(payment?.external_reference || '') !== orderId) {
        await commit(() => {
          const fresh = (store.glorysOrders || {})[orderId];
          if (fresh && glorysOrderStatusAt(fresh) === 'pending_payment' && !fresh.pixQrCode) {
            fresh.pixError = 'O Pix não voltou completo. Seu pedido continua aguardando pagamento, tente de novo.';
            fresh.pixErrorAt = Date.now(); fresh.updatedAt = Date.now();
          }
          return { ok: true };
        });
        return { ok: false, code: 'pix_create_incomplete', order: pixOrderSnapshot(orderId) };
      }
      const saved = await commit(() => {
        const fresh = (store.glorysOrders || {})[orderId];
        if (!fresh || fresh.accountKey !== accountKey) return { ok: false, status: 404 };
        if (glorysOrderStatusAt(fresh) === 'pending_payment' && !fresh.pixQrCode) {
          fresh.paymentProvider = 'mercado_pago';
          fresh.paymentId = paymentId;
          fresh.paymentStatus = paymentStatus;
          fresh.paymentStatusDetail = clean(payment?.status_detail, 80) || null;
          fresh.pixQrCode = qrCode;
          fresh.pixQrCodeBase64 = qrCodeBase64;
          fresh.pixError = null; fresh.pixErrorAt = null;
          fresh.updatedAt = Date.now();
        }
        return { ok: true, order: glorysOrderPublic(fresh) };
      });
      if (!saved.ok || !saved.order?.pixAvailable) {
        // Commit conflitou ou o pedido mudou no meio: o pagamento existe
        // na API com a mesma chave, tentar de novo devolve o mesmo QR.
        return { ok: false, code: 'pix_save_retry', order: pixOrderSnapshot(orderId) };
      }
      pixLastSyncAt.set(orderId, Date.now());
      return { ok: true, existing: false, order: saved.order };
    })().finally(() => { pixInFlight.delete(orderId); });
    pixInFlight.set(orderId, run);
    return run;
  }
  // Marca revisao manual sem creditar: valor divergente, aprovado depois
  // da validade, pagamento duplicado ou estorno depois do credito. O
  // fato fica no pedido e aparece no dashboard.
  async function markGlorysOrderManualReview(orderId, review) {
    const result = await commit(() => {
      const order = (store.glorysOrders || {})[orderId];
      if (!order) return { ok: false, status: 404 };
      if (!order.manualReview || order.manualReview.paymentId !== review.paymentId ||
          order.manualReview.reason !== review.reason) {
        order.manualReview = normalizeManualReview({ ...review, at: Date.now(),
          expectedBrlCents: order.brlCents });
        order.updatedAt = Date.now();
      }
      if (order.status !== 'paid') order.status = 'manual_review';
      return { ok: true, order: glorysOrderPublic(order) };
    });
    return result;
  }
  // Confere o pagamento na API e aplica o estado no pedido. Usado pelo
  // webhook assinado e pela consulta curta do dono. Aprovado com valor e
  // referencia certos e dentro da validade credita uma vez so pela
  // referencia do pedido e entra no livro razao e em comprados por dia.
  async function syncMercadoPagoPayment(paymentIdRaw) {
    const paymentId = cleanPaymentId(paymentIdRaw);
    if (!paymentId) return { ok: false, status: 400, code: 'invalid_payment_id' };
    if (pixSyncInFlight.has(paymentId)) return pixSyncInFlight.get(paymentId);
    const run = (async () => {
      let payment;
      try { payment = await mercadoPagoApi('/v1/payments/' + encodeURIComponent(paymentId)); }
      catch (err) {
        if (err.status === 404) return { ok: true, ignored: true, code: 'payment_not_found' };
        return { ok: false, status: 502, code: 'mercado_pago_unavailable' };
      }
      const fetchedId = cleanPaymentId(payment?.id);
      if (!fetchedId || fetchedId !== paymentId)
        return { ok: false, status: 502, code: 'mercado_pago_mismatch' };
      const reference = typeof payment.external_reference === 'string' ? payment.external_reference : '';
      const orders = Object.values(store.glorysOrders || {});
      const order = orders.find(o => o.id === reference) ||
        orders.find(o => o.paymentId === paymentId || (o.previousPaymentIds || []).includes(paymentId)) || null;
      if (!order) return { ok: true, ignored: true, code: 'order_not_found' };
      pixLastSyncAt.set(order.id, Date.now());
      const paymentStatus = MP_PAYMENT_STATUSES.has(payment.status) ? payment.status : null;
      const amountBrlCents = Number.isFinite(Number(payment.transaction_amount))
        ? Math.round(Number(payment.transaction_amount) * 100) : null;
      const approvedAt = payment.date_approved ? Date.parse(payment.date_approved) : null;
      const reviewBase = { paymentId, paymentStatus, amountBrlCents,
        approvedAt: Number.isFinite(approvedAt) ? approvedAt : null };
      if (paymentStatus === 'approved') {
        if (reference !== order.id)
          return { ok: true, manualReview: true, ...(await markGlorysOrderManualReview(order.id,
            { ...reviewBase, reason: 'external_reference_mismatch' })) };
        if (payment.currency_id && payment.currency_id !== 'BRL')
          return { ok: true, manualReview: true, ...(await markGlorysOrderManualReview(order.id,
            { ...reviewBase, reason: 'currency_mismatch' })) };
        if (payment.payment_method_id && payment.payment_method_id !== 'pix')
          return { ok: true, manualReview: true, ...(await markGlorysOrderManualReview(order.id,
            { ...reviewBase, reason: 'payment_method_mismatch' })) };
        if (amountBrlCents !== order.brlCents)
          return { ok: true, manualReview: true, ...(await markGlorysOrderManualReview(order.id,
            { ...reviewBase, reason: 'amount_mismatch' })) };
        if (order.status === 'paid') {
          if (order.paymentId && order.paymentId !== paymentId)
            return { ok: true, manualReview: true, duplicatePayment: true,
              ...(await markGlorysOrderManualReview(order.id,
                { ...reviewBase, reason: 'duplicate_payment' })) };
          return { ok: true, existing: true, order: glorysOrderPublic(order) };
        }
        if (order.status === 'manual_review')
          return { ok: true, manualReview: true, existing: true, order: glorysOrderPublic(order) };
        if (!Number.isFinite(approvedAt) || approvedAt > order.expiresAt)
          return { ok: true, manualReview: true, ...(await markGlorysOrderManualReview(order.id,
            { ...reviewBase, reason: 'approved_after_expiry' })) };
        const credited = await creditPurchasedGlorys({ accountKey: order.accountKey,
          amount: order.glorys, reference: order.id,
          reason: 'compra de Glorys via Pix Mercado Pago, pagamento ' + paymentId });
        if (!credited.ok) return { ok: false, status: credited.status || 503, code: 'credit_failed' };
        const saved = await commit(() => {
          const fresh = (store.glorysOrders || {})[order.id];
          if (!fresh) return { ok: false, status: 404 };
          fresh.status = 'paid';
          fresh.paymentProvider = 'mercado_pago';
          fresh.paymentId = paymentId;
          fresh.paymentStatus = 'approved';
          fresh.paymentStatusDetail = clean(payment.status_detail, 80) || null;
          fresh.paidAt = approvedAt;
          fresh.pixError = null; fresh.pixErrorAt = null;
          fresh.updatedAt = Date.now();
          return { ok: true, order: glorysOrderPublic(fresh), glorys: gloryBalanceOf(store.accounts[fresh.accountKey]) };
        });
        if (!saved.ok) return { ok: false, status: 503, code: 'order_save_retry' };
        notifyAccount(order.accountKey, { type: 'glorysBuyOrder', order: saved.order, glorys: saved.glorys });
        return { ok: true, credited: !credited.existing, existing: !!credited.existing,
          order: saved.order, glorys: saved.glorys };
      }
      // Nao aprovado: recusado, cancelado, pendente ou estorno nunca
      // credita. So atualiza o estado do pagamento no pedido.
      const saved = await commit(() => {
        const fresh = (store.glorysOrders || {})[order.id];
        if (!fresh) return { ok: false, status: 404 };
        if (fresh.status === 'paid' && ['refunded', 'charged_back'].includes(paymentStatus)) {
          if (!fresh.manualReview || fresh.manualReview.paymentId !== paymentId) {
            fresh.manualReview = normalizeManualReview({ ...reviewBase,
              reason: paymentStatus + '_after_credit', at: Date.now(), expectedBrlCents: fresh.brlCents });
          }
        } else if (fresh.status === 'pending_payment' || fresh.status === 'expired') {
          fresh.paymentProvider = 'mercado_pago';
          if (!fresh.paymentId || fresh.paymentId === paymentId ||
              (fresh.previousPaymentIds || []).includes(paymentId)) {
            fresh.paymentId = paymentId;
            fresh.paymentStatus = paymentStatus;
            fresh.paymentStatusDetail = clean(payment.status_detail, 80) || null;
            if (MP_TERMINAL_PAYMENT_STATUSES.has(paymentStatus) && fresh.status === 'pending_payment')
              fresh.pixError = 'Esse Pix foi recusado ou cancelado. Gere um novo Pix neste pedido.';
          }
          if (fresh.status === 'pending_payment' && fresh.expiresAt <= Date.now())
            fresh.status = 'expired';
        }
        fresh.updatedAt = Date.now();
        return { ok: true, order: glorysOrderPublic(fresh) };
      });
      if (saved.ok) notifyAccount(order.accountKey, { type: 'glorysBuyOrder', order: saved.order });
      return { ok: true, credited: false, order: saved.order || null };
    })().finally(() => { pixSyncInFlight.delete(paymentId); });
    pixSyncInFlight.set(paymentId, run);
    return run;
  }
  // Assinatura do webhook: HMAC SHA256 do manifesto
  // id:{data.id};request-id:{x-request-id};ts:{ts}; com o segredo de
  // ambiente. Sem assinatura valida nada muda. Data id alfanumerico
  // entra em minusculas, como manda a documentacao do Mercado Pago.
  function validMercadoPagoSignature(req, dataId) {
    if (!mercadoPagoWebhookSecret || !dataId) return false;
    const header = String(req.headers['x-signature'] || '');
    const parts = {};
    for (const piece of header.split(',')) {
      const eq = piece.indexOf('=');
      if (eq > 0) parts[piece.slice(0, eq).trim()] = piece.slice(eq + 1).trim();
    }
    const ts = parts.ts, v1 = parts.v1;
    if (!ts || !/^[0-9a-f]{64}$/i.test(v1 || '')) return false;
    const tsMs = Number(ts) > 1e12 ? Number(ts) : Number(ts) * 1000;
    if (!Number.isFinite(tsMs) || Math.abs(Date.now() - tsMs) > 15 * 60 * 1000) return false;
    const requestId = String(req.headers['x-request-id'] || '');
    const idPart = /^[A-Za-z0-9]+$/.test(dataId) ? dataId.toLowerCase() : dataId;
    let manifest = 'id:' + idPart + ';';
    if (requestId) manifest += 'request-id:' + requestId + ';';
    manifest += 'ts:' + ts + ';';
    const expected = crypto.createHmac('sha256', mercadoPagoWebhookSecret).update(manifest).digest();
    const given = Buffer.from(v1, 'hex');
    return given.length === expected.length && crypto.timingSafeEqual(given, expected);
  }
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
  // ETag estavel por conteudo: deploy troca mtime de tudo, mas arquivo
  // igual continua com o mesmo ETag e a revalidacao vira 304 sem corpo.
  const staticEtagCache = new Map();
  function staticEtag(full, stat) {
    const key = full + ':' + stat.size + ':' + Math.floor(stat.mtimeMs);
    let entry = staticEtagCache.get(key);
    if (!entry) {
      entry = fs.promises.readFile(full)
        .then(buf => crypto.createHash('sha256').update(buf).digest('hex').slice(0, 32));
      entry.catch(() => staticEtagCache.delete(key));
      for (const k of staticEtagCache.keys()) if (k.startsWith(full + ':')) staticEtagCache.delete(k);
      if (staticEtagCache.size >= 64) staticEtagCache.clear();
      staticEtagCache.set(key, entry);
    }
    return entry;
  }
  const server = http.createServer(async (req, res) => {
    const url = new URL(req.url, 'http://localhost');
    const json = (status, payload, headers = {}) => {
      // Toda resposta HTTP carrega o build: handshake do login (e de
      // qualquer chamada) nao depende da rota lembrar de incluir.
      if (payload && typeof payload === 'object' && !Array.isArray(payload) && !payload.buildId)
        payload = { ...payload, buildId: BUILD_ID };
      if (res.destroyed || res.writableEnded) return;
      res.writeHead(status, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store', ...headers });
      res.end(JSON.stringify(payload));
    };
    const readBody = (maxBytes = 3_000_000) => new Promise((resolve, reject) => {
      const chunks = []; let size = 0, tooLarge = false, settled = false;
      const timer = readBodyTimeoutMs > 0 ? setTimeout(() => finish(new Error('body-timeout')), readBodyTimeoutMs) : null;
      if (timer?.unref) timer.unref();
      const finish = (err, value) => {
        if (settled) return; settled = true;
        if (timer) clearTimeout(timer);
        req.removeListener('data', onData); req.removeListener('end', onEnd);
        req.removeListener('error', onError); req.removeListener('close', onClose);
        req.removeListener('aborted', onClose);
        if (err) reject(err); else resolve(value);
      };
      const onData = chunk => {
        size += chunk.length;
        if (size > maxBytes) { tooLarge = true; chunks.length = 0; if (size > maxBytes + 1_000_000) req.destroy(); }
        else if (!tooLarge) chunks.push(chunk);
      };
      // Drena ate o fim p/ conseguir responder 413 (destroy matava a resposta).
      const onEnd = () => {
        if (tooLarge) return finish(new Error('too-large'));
        try { finish(null, chunks.length ? JSON.parse(Buffer.concat(chunks).toString('utf8')) : {}); }
        catch { finish(new Error('bad-json')); }
      };
      const onError = err => finish(err);
      // Cliente fechou/abortou no meio (ou destroy por corpo gigante):
      // sem isto a promise nunca resolvia e a rota ficava pendurada.
      const onClose = () => finish(new Error(tooLarge ? 'too-large' : 'request-closed'));
      req.on('data', onData); req.on('end', onEnd);
      req.on('error', onError); req.on('close', onClose); req.on('aborted', onClose);
    });
    const bearer = () => String(req.headers.authorization || '').replace(/^Bearer\s+/i, '');
    if (url.pathname === '/health') { const healthy = readyState && !storageError && !sessionsLoadError && !instanceSuperseded; return json(healthy ? 200 : 503, { ok: healthy, ready: readyState, buildId: BUILD_ID, ...instanceDiag(), channelCount: 1, dailyXpBonusEqualForAll: true, protocol: 2, players: onlineCount(), savedAccounts: Object.keys(store.accounts).length, guilds: Object.keys(store.guilds).length, marketListings: Object.values(store.market.listings).filter(l => l.status === 'open').length, monsters: monsters.size, bossArenaRadius: BOSS_DOME.r, bossMapMonsters: [...monsters.values()].filter(m => m.biome === 'bosslands').length, unlockedMap: effectiveUnlockedMap(), earnedUnlockedMap: earnedUnlockedMap(), releasedMapCap: releasedMapCap(), map2Locked: effectiveUnlockedMap() < 2, guardianMantleRemovedMarcelo: !!normalizeGuardianMantleRemoval(store.world?.guardianMantleRemoval), guardianMantleMarceloItems: guardianMantleMarceloCount(), attackSpeedCap: attackSpeedCapForMap(effectiveUnlockedMap()), permadeathEnabled: PERMADEATH_ENABLED, kaitoRespawnSeconds: bossRespawnMs / 1000, kaitoXp: bossMonster?.xp || 0, kaitoDefense: bossMonster ? Math.round(bossMonster.defense * 10) / 10 : 0, kaitoHp: bossMonster?.maxHp || 0, kaitoDamage: bossMonster ? Math.round(bossMonster.baseDamage || bossMonster.damage) : 0, wipeId: store.world?.wipeId || null, worldScale: WORLD_SCALE, worldScaleVersion: 170, xpCurveVersion: XP_CURVE_VERSION, xpDifficulty: XP_DIFFICULTY, attackSpeedVersion: ATTACK_SPEED_VERSION, attackSpeedCapPerMap: ATTACK_SPEED_CAP_PER_MAP, attackSpeedDexForCap: ATTACK_SPEED_DEX_FOR_CAP, attackSpeedDexCaps: ATTACK_SPEED_DEX_CAPS, attackSpeedMax: ATTACK_SPEED_MAX, attackSpeedMaxMap: ATTACK_SPEED_MAX_MAP, attackSpeedProgression200400600: true, materialPackCap: 50, maxLevelXpAccumulates: true, deathScreen: true, petHud: true, petHudClonePlayer: true, petIdleStill: true, petNoRollback: true, adminPetGrant: true, petModes: PET_MODES, petSkillDamageRatio: PET_SKILL_DAMAGE_RATIO, petBaseHp: PET_BASE_HP, petBaseMana: PET_BASE_MANA, petHpPerVitality: PET_HP_PER_VITALITY, petLevelUpVitals: true, petHpPerLevel: PET_HP_PER_LEVEL, petManaPerLevelBonus: PET_MANA_PER_LEVEL, petManaPerLevelTotal: PET_MANA_GROWTH_PER_LEVEL + PET_MANA_PER_LEVEL, petLevelVitalsRetroactive: true, petVitalityDefense: true, petDefensePerVitality: PET_DEFENSE_PER_VITALITY, petDefenseMaxReduction: PET_DEFENSE_MAX_REDUCTION, playerDefenseMaxReduction: PLAYER_DEFENSE_MAX_REDUCTION, warriorDefenseMaxReduction: WARRIOR_DEFENSE_MAX_REDUCTION, defenseReductionCap50Warrior70: true, defenseReductionPerPoint: DEFENSE_REDUCTION_PER_POINT, playerDefenseForCap: PLAYER_DEFENSE_FOR_CAP, warriorDefenseForCap: WARRIOR_DEFENSE_FOR_CAP, petVitalityForCap: PET_VITALITY_FOR_CAP, petDefenseForCap: PET_DEFENSE_FOR_CAP, petDefenseReductionPerPoint: PET_DEFENSE_REDUCTION_PER_POINT, petVitality90Cap50: true, petVitalityTextVidaDefesa: true, ptItemBadgeRemoved: true, itemTransferNoPtRule: true, petDefense90Cap50: true, defense500Cap50: true, defenseUiCacheFixed: true, marketPotionStackFixed: true, attributeTilesNoSubinfo: true, chestGridAligned: true, petPassiveMode: true, petUniqueSkills: true, petAllAutoAttack: true, petApprovedSkills: true, petAllSkillsApproved: true, petSkillStiFixed: true, petSkillCooldownGlobal: true, petVitalsPersistOnSwap: true, petCleanseAutoWhenSlowed: true, petCritInDuel: true, petFreeSkillInDuelClient: true, petSwampShamanHpPct: PET_SKILLS.swamp_shaman.value, petSwampShamanCooldownMs: PET_SKILLS.swamp_shaman.cooldownMs, petSnowShamanManaPct: PET_SKILLS.snow_shaman.value, petSnowShamanCooldownMs: PET_SKILLS.snow_shaman.cooldownMs, petMarkNonStacking: true, petBruteShieldPct: PET_SKILLS.desert_brute.value, inspectEquipmentOnly: true, petCollectionTooltip: true, itemTooltipFixed: true, petNamesNoDiminutive: true, petCollectionCardClean: true, petPointsReset: true, petPointsResetFree: true, petPointsResetActiveOnly: true, petSkillCatalog: PET_SKILLS, petSpeedBonusAboveCap: PET_SKILLS.forest_wolf.value, petWolfSpeedPermanent: true, petGoblinSkillCooldownMs: PET_SKILLS.forest_goblin.cooldownMs, petGoblinSkillManaCost: petSkillManaCost(PET_SKILLS.forest_goblin), petDropSkillBonus: PET_SKILLS.desert_goblin.value, petDropSkillDurationMs: PET_SKILLS.desert_goblin.durationMs, dualbladeStrengthDamagePerPoint: DUALBLADE_STRENGTH_DAMAGE_PER_POINT, petAttackSpeedCapPerMap: PET_ATTACK_SPEED_CAP_PER_MAP, petAgilityForCap: PET_AGILITY_FOR_CAP, petAttacksPerSecondShown: true, weatherRemoved: true, landingLoginSameScreen: true, landingSignupVisible: true, landingHeroButtonsRemoved: true, landingEverythingSellable: true, landingCardsAligned: true, playSecondsServerAuthoritative: true, passwordEyeFixed: true, vendorPixelArt: true, dailyXpBonusBannerActiveOnly: true, dailyXpBonus: dailyXpBonusPublicState(store.world?.dailyXpBonus, Date.now()), dailyXpBonusMult: DAILY_XP_BONUS_MULT, dailyXpBonusDurationMs: DAILY_XP_BONUS_DURATION_MS, projectilePierce: false, projectilesStopAtFirstBody: true, enemyProjectileVisualFixed: true, petDownSeconds: PET_DOWN_MS / 1000, petDownCitySeconds: PET_DOWN_CITY_MS / 1000, petFirstHitAggro: true, petXpCurveDouble: true, petXpGainRatio: PET_XP_GAIN_RATIO, petXpIndependentOwnerCap: true, petDeadNoXp: true, partyXpLevelRange: PARTY_XP_LEVEL_RANGE, partyXpEqualSplit: true, lowMobXpMult: LOW_MOB_XP_MULT, lowMobDropUnchanged: true, petVisibleToAll: true, petProtectSticky: true, itemLevelRestriction: false, weaponClassRestriction: true, itemTooltipEssentialOnly: true, skillDescriptionsFull: true, bestiarySimple: true, biomeRarityCaps: BIOME_RARITY_CAPS, kaitoRarityFloor: 'rare', visualSlot: true, cosmeticsTab: true, mantleWaterRings: true, priestRanged: true, priestRange: 420, duelRain: true, duelSlow: true, rainRange: 800, rainTelegraphMs: 450, priestBranches: ['healer', 'buffer'], priestSkills: ['Manto da Graça', 'Louvor Divino', 'Bênção de Dano', 'Coração Sagrado'], priestHeartBaseMult: 1.15, priestHeartPerFe: 0.0005, priestBranchMain: { healer: 'fe', buffer: 'devocao' }, dropDifficulty: DROP_DIFFICULTY, potionDropRate: POTION_DROP_RATE, equipmentDropRate: EQUIPMENT_DROP_RATE, marketFeePercent: MARKET_FEE_PERCENT, mercadoPagoPixConfigured: mercadoPagoPixEnabled, storage: storageMode, persistent: storageMode === 'external', storageOk: !storageError, sessionsOk: !sessionsLoadError, schemaVersion: STORE_SCHEMA_VERSION, storeRevision, lastBackupAt: lastBackupAt || null, recovered: storageRecovered, migrated: storageMigrated }); }
    if ((url.pathname === '/admin' || url.pathname === '/dashboard' || url.pathname === '/dashboard.html') &&
        (req.method === 'GET' || req.method === 'HEAD')) {
      // Pagina do dashboard servida pelo proprio servidor. Ela nao guarda
      // token: Marcelo digita na tela e as rotas /api/admin/* seguem
      // protegidas pelo token existente.
      try {
        const html = fs.readFileSync(path.join(ROOT, 'dashboard.html'));
        res.writeHead(200, { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-store',
          'content-length': html.length });
        return res.end(req.method === 'HEAD' ? undefined : html);
      } catch { res.writeHead(404); return res.end('Não encontrado'); }
    }
    if (url.pathname.startsWith('/api/')) {
      try {
        // Seguranca minima: escrita cross-site com Origin de outro host
        // nao passa; corpo precisa ser JSON. Sem Origin (teste, curl,
        // mesmo host sem header) continua igual.
        const isMercadoPagoWebhook = req.method === 'POST' && url.pathname === MP_WEBHOOK_PATH;
        if (['POST', 'PUT', 'DELETE'].includes(req.method) && !isMercadoPagoWebhook) {
          const origin = req.headers.origin;
          if (origin) {
            let originHost = null;
            try { originHost = new URL(String(origin)).host; } catch { originHost = null; }
            if (!originHost || originHost !== String(req.headers.host || ''))
              return json(403, { ok: false, code: 'origin_not_allowed', reason: 'Origem não permitida.' });
          }
          const hasBody = Number(req.headers['content-length'] || 0) > 0 || !!req.headers['transfer-encoding'];
          const mediaType = String(req.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
          if (hasBody && mediaType !== 'application/json')
            return json(415, { ok: false, code: 'unsupported_media_type', reason: 'Envie o pedido em JSON.' });
        }
        // Teto no ready: boot com banco externo pendurado responde 503
        // tratado em vez de segurar toda rota /api ate o cliente desistir.
        if (!readyState && authReadyTimeoutMs > 0)
          await Promise.race([ready, sleep(authReadyTimeoutMs)]);
        else await ready;
        if (!readyState)
          return json(503, { ok: false, code: 'server_starting', serverAccounts: true, buildId: BUILD_ID,
            reason: 'Servidor ainda está acordando. Tente de novo em instantes.' }, { 'retry-after': '2' });
        // Sessao restrita: token valido de conta incompleta so alcanca
        // me, account-details e logout (alem das rotas publicas de
        // entrada/status e do admin, que usa token proprio). O gate le
        // a sessao sem ativar: nao derruba clone nem revoga token.
        {
          const allowed = (req.method === 'GET' && url.pathname === '/api/auth/me') ||
            (req.method === 'POST' && (url.pathname === '/api/auth/account-details' || url.pathname === '/api/auth/logout' ||
              url.pathname === '/api/auth/register' || url.pathname === '/api/auth/login' ||
              url.pathname === '/api/auth/forgot-password' || url.pathname === '/api/auth/reset-password' ||
              url.pathname === '/api/auth/change-password' || url.pathname === '/api/auth/delete-account')) ||
            (req.method === 'GET' && url.pathname === '/api/auth/status') ||
            isMercadoPagoWebhook ||
            url.pathname.startsWith('/api/admin/');
          if (!allowed && !storageError && !sessionsLoadError) {
            const gate = completionGateForToken(bearer());
            if (gate) return json(403, { ok: false, code: 'account_completion_required', missingFields: gate.missingFields, reason: 'Complete seu cadastro para jogar.' });
          }
        }
        if (req.method === 'GET' && url.pathname === '/api/auth/status') return json((storageError || sessionsLoadError) ? 503 : 200, { ok: !storageError && !sessionsLoadError, ready: readyState, serverAccounts: true, buildId: BUILD_ID, protocol: 2, capabilities: CAPABILITIES, passwordResetConfigured: passwordResetEmailConfigured, storage: storageMode, persistent: storageMode === 'external', reason: storageError ? 'Banco de contas indisponível no momento.' : sessionsLoadError ? 'Sessões indisponíveis no momento.' : undefined });
        if (url.pathname.startsWith('/api/admin/')) {
          if (req.method === 'POST' && url.pathname === '/api/admin/login') {
            if (!adminLoginConfigured) return json(503, { ok: false, code: 'admin_login_not_configured',
              reason: 'Login do dashboard ainda não configurado no servidor. Configure WOHG_ADMIN_LOGIN e WOHG_ADMIN_PASSWORD_HASH (ou WOHG_ADMIN_PASSWORD) nas variáveis do servidor.' });
            const retry = authRateHit('admin-login:' + clientIpFromRequest(req), 10, 15 * 60 * 1000);
            if (retry) return json(429, { ok: false, code: 'rate_limited', retryAfter: retry, reason: 'Muitas tentativas. Tente de novo mais tarde.' });
            const body = await readBody(100_000);
            const loginOk = typeof body.login === 'string' &&
              crypto.timingSafeEqual(sha256buf(body.login.trim().toLowerCase()), sha256buf(adminLogin.toLowerCase()));
            if (!loginOk || !(await verifyAdminPassword(body.password)))
              return json(401, { ok: false, code: 'invalid_admin_credentials', reason: 'Login ou senha incorretos.' });
            authRate.delete('admin-login:' + clientIpFromRequest(req)); // sucesso limpa o balde do IP
            const sessionToken = crypto.randomBytes(32).toString('base64url');
            const expiresAt = Date.now() + 8 * 60 * 60 * 1000;
            adminSessions.set(sha256buf(sessionToken).toString('hex'), expiresAt);
            const host = String(req.headers.host || '');
            const secure = !/^(localhost|127\.0\.0\.1)(:\d+)?$/.test(host);
            return json(200, { ok: true, login: adminLogin, expiresAt },
              { 'set-cookie': 'wohg_admin_session=' + sessionToken + '; HttpOnly; SameSite=Strict; Path=/; Max-Age=28800' + (secure ? '; Secure' : '') });
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/session') {
            const sess = adminCookieSession(req);
            return json(200, { ok: true, authenticated: !!sess, configured: adminLoginConfigured,
              login: sess ? adminLogin : null, expiresAt: sess ? sess.expiresAt : null });
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/logout') {
            const sess = adminCookieSession(req);
            if (sess) adminSessions.delete(sess.hash);
            return json(200, { ok: true },
              { 'set-cookie': 'wohg_admin_session=; HttpOnly; SameSite=Strict; Path=/; Max-Age=0' });
          }
          if (!isAdmin(req)) return json(403, { ok: false, reason: 'Administração do banco não autorizada.' });
          if (req.method === 'POST' && adminCookieSession(req) && req.headers['x-wohg-admin'] !== '1')
            return json(403, { ok: false, code: 'csrf_header_required', reason: 'Pedido recusado. Recarregue o dashboard.' });
          if (storageError) return json(503, { ok: false, reason: 'Banco de contas indisponível no momento.' });
          if (req.method === 'GET' && url.pathname === '/api/admin/status') {
            // Online p/ dashboard: mesma funcao do contador do jogo.
            // Lista minima sem email, CPF, IP, accountId nem x,y.
            const online = [...clients.values()]
              .filter(c => c.player && !c.ghostUntil && !c.superseded)
              .map(c => { const map = mapIdAt(c.player.x, c.player.y);
                const biome = BIOMES.find(b => b.id === map || map === 'bridge:' + b.id);
                return { name: c.player.name, classId: c.player.classId, level: c.player.level,
                  map, biome: map === 'city' ? 'Cidade Central' : (biome ? biome.name : null) }; })
              .sort((a, b) => a.name.localeCompare(b.name));
            return json(200, { ok: true, storage: storageMode, persistent: storageMode === 'external', schemaVersion: STORE_SCHEMA_VERSION, storeRevision, savedAccounts: Object.keys(store.accounts).length, guilds: Object.keys(store.guilds).length, marketListings: Object.values(store.market.listings).filter(l => l.status === 'open').length, lastBackupAt: lastBackupAt || null, recovered: storageRecovered, migrated: storageMigrated,
              onlineCount: onlineCount(), online,
              onlinePeakToday: { count: onlinePeak.count, at: onlinePeak.at ? new Date(onlinePeak.at).toISOString() : null } });
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/export') {
            res.writeHead(200, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store', 'content-disposition': 'attachment; filename="wohg-backup.json"' });
            return res.end(lastPersistedText || serializeStore(storeRevision, lastBackupAt));
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/backup') {
            const result = await withMutation(() => saveStore({ forceBackup: true }));
            return json(200, { ok: true, storeRevision: result.storeRevision, backupWritten: result.backupWritten, lastBackupAt });
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/memorial') {
            // Dashboard (autenticado): memorial persistido (vale abrir o
            // dashboard depois da morte) + recuperaveis de backup quando a
            // entrada do memorial se perdeu. Rota publica sem deathLog.
            const recoverable = await recoverableMemorialEntries();
            const all = [...store.memorial.slice(-200), ...recoverable];
            return json(200, { ok: true, diagnostics: recoverableCache.diagnostics, deathLogs: (Array.isArray(store.deathLogs) ? store.deathLogs.slice(-100) : []).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, permadeath: !!m.permadeath, at: m.at, deathLog: sanitizeDeathLog(m.deathLog) })),
              memorial: all.map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, levelReached: m.level, at: m.at, recoverable: !!m.recoverable, source: m.source || (m.recoverable ? 'backup' : 'server'), hasSnapshot: isObj(m.snapshot), deathLog: sanitizeDeathLog(m.deathLog) })) });
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/dashboard') {
            const { summary, baselineCreated } = dashboardSummary();
            if (baselineCreated) saveSoon(true);
            return json(200, summary);
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/dashboard/accounts') {
            const { summary, baselineCreated } = dashboardSummary();
            if (baselineCreated) saveSoon(true);
            return json(200, { ok: true, accounts: summary.accounts,
              accountsCount: summary.accountsCount, charactersCount: summary.charactersCount,
              onlineCount: summary.onlineCount, onlinePeakToday: summary.onlinePeakToday });
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/dashboard/orders') {
            const { summary, baselineCreated } = dashboardSummary();
            if (baselineCreated) saveSoon(true);
            return json(200, { ok: true, buyOrders: summary.buyOrders, withdrawals: summary.withdrawals,
              purchasedByDay: summary.purchasedByDay, fees: summary.fees,
              withdrawalDestinationReveal: summary.withdrawalDestinationReveal });
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/dashboard/movements') {
            if (ensureGlorysLedger(store)) saveSoon(true);
            const entry = findAccountEntry(url.searchParams.get('account') || '');
            if (!entry) return json(404, { ok: false, reason: 'Conta nao encontrada.' });
            const [accountKey, account] = entry;
            const reconciliation = glorysReconciliationOf(store);
            const discrepancy = reconciliation.discrepancies.find(d => d.accountKey === accountKey) || null;
            const movements = store.glorysLedger.movements
              .filter(m => m.accountKey === accountKey).slice(-500).reverse().map(movementAdminPublic);
            return json(200, { ok: true, account: accountAdminPublic(accountKey, account),
              discrepancy: discrepancy ? { discrepancy: discrepancy.discrepancy, total: discrepancy.total,
                expected: discrepancy.expected } : { discrepancy: 0,
                total: gloryBalanceOf(account) + gloryHeldOf(account),
                expected: gloryBalanceOf(account) + gloryHeldOf(account) },
              baseline: { circulation: reconciliation.baseline.circulation,
                at: new Date(reconciliation.baseline.at).toISOString(),
                accountTotal: store.glorysLedger.baseline.accounts?.[accountKey] || 0 },
              movements });
          }
          const withdrawalActionMatch = url.pathname.match(/^\/api\/admin\/dashboard\/withdrawals\/([A-Za-z0-9][A-Za-z0-9._:-]{0,79})\/(approve|reject|pay)$/);
          if (req.method === 'POST' && withdrawalActionMatch) {
            const body = await readBody(100_000);
            const action = withdrawalActionMatch[2];
            const nextStatus = action === 'approve' ? 'approved' : action === 'reject' ? 'rejected' : 'paid';
            const paymentReference = clean(body.paymentReference || body.reference || '', 120);
            if (action === 'pay' && !paymentReference)
              return json(400, { ok: false, code: 'payment_reference_required',
                reason: 'Informe a referencia do pagamento manual para marcar como pago.' });
            const result = await commit(() => {
              const order = (store.glorysWithdrawals || {})[withdrawalActionMatch[1]];
              if (!order) return { ok: false, status: 404, code: 'withdrawal_not_found', reason: 'Pedido de retirada nao encontrado.' };
              const transition = transitionWithdrawalInStore(order, nextStatus, {
                reason: clean(body.reason || '', 240) ||
                  (action === 'approve' ? 'dashboard-approve' : action === 'reject' ? 'dashboard-reject' : null),
                paymentReference: action === 'pay' ? paymentReference : null,
              });
              if (!transition.ok) return { ...transition, order: withdrawalAdminPublic(order) };
              const account = store.accounts[order.accountKey];
              return { ok: true, existing: !!transition.existing, changed: !!transition.changed,
                accountKey: order.accountKey, order: withdrawalAdminPublic(order),
                ...(account ? withdrawalBalances(account) : {}) };
            });
            if (result.ok && result.changed) {
              notifyAccount(result.accountKey, { type: 'marketState', listings: marketListingsPublic(),
                glorys: result.glorys, glorysHeld: result.glorysHeld, feePercent: MARKET_FEE_PERCENT });
              saveSoon(true);
            }
            const { accountKey: _hiddenAccountKey, ...publicResult } = result;
            return json(result.ok ? 200 : (result.status || 400), publicResult);
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/world/map-release') {
            // Marcelo libera/trava a fase: valor absoluto idempotente.
            const body = await readBody(16_384);
            if (!isObj(body) || ![1, 2].includes(body.releasedMapCap))
              return json(400, { ok: false, reason: 'Informe releasedMapCap 1 ou 2.' });
            const result = await commit(() => {
              if (!isObj(store.world)) store.world = { unlockedMap: 1 };
              const cur = normalizeMapRelease(store.world.mapRelease);
              if (cur.cap === body.releasedMapCap)
                return { ok: true, changed: false, __noSave: true, ...mapReleaseState() };
              const at = Date.now();
              store.world.mapRelease = { cap: body.releasedMapCap, epoch: cur.epoch + 1, at,
                audit: [...cur.audit, { at, before: cur.cap, after: body.releasedMapCap,
                  adminLogin: adminCookieSession(req) ? adminLogin : 'admin-token',
                  reason: clean(body.reason || '', 240) || null }].slice(-50) };
              return { ok: true, changed: true, ...mapReleaseState() };
            });
            if (result.ok && result.changed)
              broadcast({ type: 'mapUnlocked', unlockedMap: result.unlockedMap,
                earnedUnlockedMap: result.earnedUnlockedMap, releasedMapCap: result.releasedMapCap,
                map2Locked: result.map2Locked, attackSpeedCap: result.attackSpeedCap });
            return json(result.ok ? 200 : (result.status || 503), result);
          }
          if (url.pathname === '/api/admin/accounts/character-slots' && (req.method === 'GET' || req.method === 'POST')) {
            // Slots de personagem pelo dashboard (Marcelo 2026-12-17):
            // busca por conta/personagem/email, mostra o total atual e
            // define o total normal de 1 a 5. Servidor autoritativo:
            // grava em account.server via commit (CAS), com auditoria.
            // Reduzir abaixo dos personagens normais existentes recusa
            // sem apagar ninguem; reviveExtra nao conta no limite.
            let target = '', total = null, reason = '';
            if (req.method === 'GET') {
              target = clean(url.searchParams.get('account') || '', 254).trim();
            } else {
              const body = await readBody(16_384);
              if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
              target = clean(body.account || body.login || body.email || body.character || '', 254).trim();
              total = body.total ?? body.characterSlotsUnlocked ?? body.slots;
              reason = clean(body.reason || '', 240);
            }
            if (!target) return json(400, { ok: false, field: 'account', reason: 'Informe conta, personagem ou email.' });
            const entries = findAccountEntries(target);
            if (!entries.length) return json(404, { ok: false, code: 'account_not_found', reason: 'Conta não encontrada. Confira nome, personagem ou email.' });
            if (entries.length > 1) return json(409, { ok: false, code: 'account_ambiguous',
              reason: 'Achei mais de uma conta com esse nome. Use o login ou email exato.',
              candidates: entries.slice(0, 8).map(([key, account]) => accountAdminPublic(key, account)) });
            const [accountKey] = entries[0];
            if (req.method === 'GET') {
              const account = store.accounts[accountKey];
              return json(200, { ok: true, account: accountAdminPublic(accountKey, account),
                characterSlotsUnlocked: characterSlotsUnlockedOf(account),
                characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS });
            }
            if (!Number.isInteger(total) || total < BASE_CHARACTER_SLOTS || total > MAX_NORMAL_CHARACTER_SLOTS)
              return json(400, { ok: false, code: 'invalid_slot_total', field: 'total',
                reason: 'Total de slots inválido. Use um inteiro de 1 a 5.' });
            const adminLoginUsed = adminCookieSession(req) ? adminLogin : 'admin-token';
            const result = await commit(() => {
              const account = store.accounts[accountKey];
              if (!account) return { ok: false, status: 404, code: 'account_not_found', reason: 'Conta não encontrada.' };
              const before = characterSlotsUnlockedOf(account);
              const existingNormal = normalCharacterCount(account.profile?.characters);
              if (total < existingNormal)
                return { ok: false, status: 409, code: 'slots_below_existing_characters',
                  reason: 'A conta já tem ' + existingNormal + ' personagem(ns) normal(is). O total não pode ficar abaixo disso e nenhum personagem foi apagado.',
                  characterSlotsUnlocked: before, characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS,
                  normalCharacters: existingNormal, account: accountAdminPublic(accountKey, account) };
              if (total === before)
                return { ok: true, changed: false, existing: true, accountKey,
                  characterSlotsUnlocked: before, characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS,
                  account: accountAdminPublic(accountKey, account) };
              account.server.characterSlotsUnlocked = total;
              const auditEntry = { id: newId('slots'), at: Date.now(),
                action: 'admin-character-slots', before, after: total,
                source: 'admin-dashboard', adminLogin: adminLoginUsed,
                reason: reason || null };
              account.server.slotAdminAudit = normalizeSlotAdminAudit(
                [...slotAdminAuditOf(account), auditEntry]);
              account.updatedAt = Date.now();
              bumpRevision(accountKey, 'character-slots-admin', false); // avisa depois do commit salvar
              return { ok: true, changed: true, existing: false, accountKey,
                characterSlotsUnlocked: total, characterSlotsMax: MAX_NORMAL_CHARACTER_SLOTS,
                audit: auditEntry, account: accountAdminPublic(accountKey, account) };
            });
            if (!result.ok) return json(result.status || 503, { ok: false, code: result.code,
              reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason,
              characterSlotsUnlocked: result.characterSlotsUnlocked,
              characterSlotsMax: result.characterSlotsMax,
              normalCharacters: result.normalCharacters, account: result.account });
            if (result.changed) { notifyProfile(result.accountKey, 'character-slots-admin'); saveSoon(true); }
            const { accountKey: _hiddenSlotsAccountKey, ...publicSlots } = result;
            return json(200, publicSlots);
          }

          if (url.pathname === '/api/admin/accounts/pets' && (req.method === 'GET' || req.method === 'POST')) {
            // Liberar pet pelo dashboard: busca por conta/personagem/
            // email, catalogo dos 15 pets comuns e concessao auditada.
            // Auth admin (sessao do dashboard ou token forte existente)
            // + header CSRF na sessao ja foram exigidos acima.
            let target = '', body = {};
            if (req.method === 'GET') {
              target = clean(url.searchParams.get('account') || '', 254).trim();
            } else {
              body = await readBody(16_384);
              if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
              target = clean(body.account || body.login || body.email || '', 254).trim();
            }
            if (!target) return json(400, { ok: false, field: 'account', reason: 'Informe conta, personagem ou email.' });
            const entries = findAccountEntries(target);
            if (!entries.length) return json(404, { ok: false, code: 'account_not_found', reason: 'Conta não encontrada. Confira conta, personagem ou email.' });
            if (entries.length > 1) return json(409, { ok: false, code: 'account_ambiguous',
              reason: 'Achei mais de uma conta com esse nome. Use o login ou email exato.',
              candidates: entries.slice(0, 8).map(([key, account]) => accountAdminPublic(key, account)) });
            const [accountKey] = entries[0];
            if (req.method === 'GET') {
              const account = store.accounts[accountKey];
              return json(200, { ok: true, account: accountAdminPublic(accountKey, account),
                pets: petAdminState(account) });
            }
            const result = await grantPetAdmin(accountKey, body,
              adminCookieSession(req) ? adminLogin : 'admin-token');
            if (!result.ok) return json(result.status || 503, { ok: false, code: result.code,
              reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason,
              account: result.account });
            const { accountKey: _hiddenPetAccountKey, ...publicPetGrant } = result;
            return json(200, publicPetGrant);
          }

          if (req.method === 'POST' && url.pathname === '/api/admin/accounts/rename-character') {
            // Renomear UM personagem pelo dashboard: conta resolvida sem
            // ambiguidade, nome atual + slot/createdAt + confirmacao do
            // nome novo. Auth admin + header CSRF ja foram exigidos acima.
            const body = await readBody(16_384);
            if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
            const target = clean(body.account || body.login || body.email || '', 254).trim();
            if (!target) return json(400, { ok: false, field: 'account', reason: 'Informe a conta (login ou email exato).' });
            const entries = findAccountEntries(target);
            if (!entries.length) return json(404, { ok: false, code: 'account_not_found', reason: 'Conta não encontrada. Confira login ou email.' });
            if (entries.length > 1) return json(409, { ok: false, code: 'account_ambiguous',
              reason: 'Achei mais de uma conta com esse nome. Use o login ou email exato.',
              candidates: entries.slice(0, 8).map(([key, account]) => accountAdminPublic(key, account)) });
            const [accountKey] = entries[0];
            const result = await renameCharacterAdmin(accountKey, body,
              adminCookieSession(req) ? adminLogin : 'admin-token');
            if (!result.ok) return json(result.status || 503, { ok: false, code: result.code,
              reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason,
              account: result.account });
            const { accountKey: _hiddenRenameAccountKey, ...publicRename } = result;
            return json(200, publicRename);
          }


          if (req.method === 'POST' && url.pathname === '/api/admin/accounts/reset-character-attrs') {
            // Reset de atributos de UM personagem pelo dashboard: conta
            // resolvida sem ambiguidade (conta/personagem/email), nome +
            // confirmacao exatos, slot/createdAt conferidos. Auth admin
            // + header CSRF ja foram exigidos acima.
            const body = await readBody(16_384);
            if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
            const target = clean(body.account || body.login || body.email ||
              body.characterName || body.character || '', 254).trim();
            if (!target) return json(400, { ok: false, field: 'account', reason: 'Informe conta, personagem ou email.' });
            const entries = findAccountEntries(target);
            if (!entries.length) return json(404, { ok: false, code: 'account_not_found', reason: 'Conta não encontrada. Confira conta, personagem ou email.' });
            if (entries.length > 1) return json(409, { ok: false, code: 'account_ambiguous',
              reason: 'Achei mais de uma conta com esse nome. Use o login ou email exato.',
              candidates: entries.slice(0, 8).map(([key, account]) => accountAdminPublic(key, account)) });
            const [accountKey] = entries[0];
            const result = await resetCharacterAttrsAdmin(accountKey, body,
              adminCookieSession(req) ? adminLogin : 'admin-token');
            if (!result.ok) return json(result.status || 503, { ok: false, code: result.code,
              reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason,
              account: result.account });
            const { accountKey: _hiddenResetAccountKey, ...publicReset } = result;
            return json(200, publicReset);
          }

          if (req.method === 'POST' && url.pathname === '/api/admin/accounts/delete-character') {
            // Apagar UM personagem pelo dashboard, permanente: conta
            // resolvida sem ambiguidade, nome + confirmacao exatos,
            // slot/createdAt conferidos quando enviados. Auth admin +
            // header CSRF ja foram exigidos acima.
            const body = await readBody(16_384);
            if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
            const target = clean(body.account || body.login || body.email || '', 254).trim();
            if (!target) return json(400, { ok: false, field: 'account', reason: 'Informe a conta (login ou email exato).' });
            const entries = findAccountEntries(target);
            if (!entries.length) return json(404, { ok: false, code: 'account_not_found', reason: 'Conta não encontrada. Confira login ou email.' });
            if (entries.length > 1) return json(409, { ok: false, code: 'account_ambiguous',
              reason: 'Achei mais de uma conta com esse nome. Use o login ou email exato.',
              candidates: entries.slice(0, 8).map(([key, account]) => accountAdminPublic(key, account)) });
            const [accountKey] = entries[0];
            const result = await deleteCharacterAdmin(accountKey, body,
              adminCookieSession(req) ? adminLogin : 'admin-token');
            if (!result.ok) return json(result.status || 503, { ok: false, code: result.code,
              reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason,
              account: result.account });
            const { accountKey: _hiddenDeleteAccountKey, ...publicDelete } = result;
            return json(200, publicDelete);
          }

          if (req.method === 'POST' && url.pathname === '/api/admin/accounts/create-exclusive-dualblade') {
            // Espadachim exclusivo: auth admin + header CSRF ja exigidos.
            // Conta resolvida sem ambiguidade e conferida de novo dentro
            // da transacao; nome/classe sao fixos no servidor.
            const body = await readBody(16_384);
            if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
            const target = clean(body.account || body.login || body.email || '', 254).trim();
            if (!target) return json(400, { ok: false, field: 'account', reason: 'Informe a conta do Marcelo (login ou email exato).' });
            const entries = findAccountEntries(target);
            if (!entries.length) return json(404, { ok: false, code: 'account_not_found', reason: 'Conta não encontrada. Confira login ou email.' });
            if (entries.length > 1) return json(409, { ok: false, code: 'account_ambiguous',
              reason: 'Achei mais de uma conta com esse nome. Use o login ou email exato.',
              candidates: entries.slice(0, 8).map(([key, account]) => accountAdminPublic(key, account)) });
            const [accountKey] = entries[0];
            const result = await createExclusiveDualbladeAdmin(accountKey, body,
              adminCookieSession(req) ? adminLogin : 'admin-token');
            if (!result.ok) return json(result.status || 503, { ok: false, code: result.code,
              reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason,
              characterSlotsUnlocked: result.characterSlotsUnlocked,
              normalCharacters: result.normalCharacters, account: result.account });
            const { accountKey: _hiddenExclusiveAccountKey, ...publicExclusive } = result;
            return json(200, publicExclusive);
          }

          if (req.method === 'POST' && url.pathname === '/api/admin/accounts/temporary-password') {
            // Marcelo gera senha temporaria p/ passar a pessoa. Auth admin
            // + header CSRF ja foram exigidos acima. A senha crua volta
            // UMA vez nesta resposta, nunca vai p/ banco, auditoria ou log.
            const body = await readBody(16_384);
            if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
            const target = clean(body.account || body.login || body.email || body.character || '', 254).trim();
            if (!target) return json(400, { ok: false, field: 'account', reason: 'Informe conta, personagem ou email.' });
            const entries = findAccountEntries(target);
            if (!entries.length) return json(404, { ok: false, code: 'account_not_found', reason: 'Conta não encontrada. Confira nome, personagem ou email.' });
            if (entries.length > 1) return json(409, { ok: false, code: 'account_ambiguous',
              reason: 'Achei mais de uma conta com esse nome. Use o login ou email exato.',
              candidates: entries.slice(0, 8).map(([key, account]) => accountAdminPublic(key, account)) });
            const [accountKey] = entries[0];
            const tempPassword = temporaryPassword();
            const result = await commit(() => {
              const account = store.accounts[accountKey];
              if (!account) return { ok: false, status: 404, code: 'account_not_found', reason: 'Conta não encontrada.' };
              const salt = crypto.randomBytes(16).toString('hex');
              account.salt = salt;
              account.hash = hashServerPassword(tempPassword, salt);
              account.algo = 'scrypt';
              account.mustChangePassword = true;
              delete account.passwordReset;
              account.updatedAt = Date.now();
              appendPasswordAudit(account, { at: new Date().toISOString(),
                action: 'admin-temporary-password', source: 'admin-dashboard',
                adminLogin: adminCookieSession(req) ? adminLogin : 'admin-token' });
              return { ok: true, account: accountAdminPublic(accountKey, account) };
            });
            if (!result.ok) return json(result.status || 503, { ok: false, code: result.code,
              reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason });
            // Troca derruba sessoes e clientes online da conta na hora.
            revokeConflictingSessions({ accountKey, notify: false });
            for (const c of [...clients.values()]) if (c.accountKey === accountKey) supersedeClient(c, 'session-ended');
            try { await persistSessions(); } catch { /* proximo login revoga de novo */ }
            return json(200, { ok: true, account: result.account, temporaryPassword: tempPassword,
              mustChangePassword: true,
              reason: 'Senha temporária gerada. Passe para a pessoa; ela troca em Dados da conta depois de entrar.' },
              { 'cache-control': 'no-store, private' });
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/glorys/credit') {
            // Credito manual so de Marcelo pelo dashboard com token.
            // Idempotencia: clique duplo com a mesma chave credita uma
            // vez so. Sem chave continua aceito por compatibilidade, mas
            // o dashboard sempre manda chave por intencao de credito.
            const body = await readBody(100_000);
            const result = await commit(() => {
              const amount = body.amount;
              const reason = clean(body.reason, 240);
              const idempotencyKey = body.idempotencyKey === undefined || body.idempotencyKey === null
                ? null : body.idempotencyKey;
              if (idempotencyKey !== null && !validGlorysIdempotencyKey(idempotencyKey))
                return { ok: false, status: 400, code: 'invalid_idempotency_key', reason: 'Pedido invalido. Recarregue o dashboard e tente de novo.' };
              if (!Number.isInteger(amount) || amount <= 0 || amount > 1_000_000_000)
                return { ok: false, status: 400, reason: 'Quantidade de Glorys invalida. Use inteiro positivo.' };
              if (!reason) return { ok: false, status: 400, reason: 'Motivo do credito ausente.' };
              const entry = findAccountEntry(body.account || body.login || body.email || '');
              if (!entry) return { ok: false, status: 404, reason: 'Conta alvo nao encontrada.' };
              const [accountKey, account] = entry;
              ensureGlorysLedger(store);
              if (idempotencyKey) {
                const prior = store.glorysLedger.creditRequests[idempotencyKey];
                if (prior) {
                  if (prior.accountKey !== accountKey || prior.amount !== amount)
                    return { ok: false, status: 409, code: 'idempotency_conflict', reason: 'Esse credito ja foi gerado com outra conta ou valor.' };
                  return { ok: true, existing: true, accountKey, login: account.login,
                    characters: charactersOfAccount(account), amount,
                    glorys: gloryBalanceOf(account), glorysHeld: gloryHeldOf(account),
                    auditId: prior.movementId, movementId: prior.movementId };
                }
              }
              const before = gloryBalanceOf(account);
              account.server.glorys = before + amount;
              if (!Array.isArray(store.market.glorysCredits)) store.market.glorysCredits = [];
              const audit = { id: newId('credit'), at: new Date().toISOString(), accountKey, accountId: account.id, login: account.login, amount, reason, balanceBefore: before, balanceAfter: account.server.glorys, source: 'admin-dashboard' };
              store.market.glorysCredits.push(audit);
              if (store.market.glorysCredits.length > 10000) store.market.glorysCredits.splice(0, store.market.glorysCredits.length - 10000);
              const movementId = idempotencyKey
                ? 'manual-' + crypto.createHash('sha256').update(idempotencyKey).digest('hex').slice(0, 32)
                : audit.id;
              recordGlorysMovement(store, { id: movementId, type: 'manual_credit', accountKey, account,
                amount, reason, reference: audit.id, source: 'admin-dashboard' });
              if (idempotencyKey) {
                store.glorysLedger.creditRequests[idempotencyKey] = { movementId, accountKey, amount,
                  reason, glorysAfter: account.server.glorys, at: Date.now() };
              }
              bumpRevision(accountKey, 'glorys-credit');
              return { ok: true, existing: false, accountKey, login: account.login,
                characters: charactersOfAccount(account), amount,
                glorys: account.server.glorys, glorysHeld: gloryHeldOf(account),
                auditId: audit.id, movementId };
            });
            if (result.ok && !result.existing) {
              // Jogador online ve na hora, sem relogar.
              notifyAccount(result.accountKey, { type: 'glorysCredited', amount: result.amount, glorys: result.glorys });
              notifyAccount(result.accountKey, { type: 'marketState', listings: marketListingsPublic(), glorys: result.glorys, glorysHeld: result.glorysHeld, feePercent: MARKET_FEE_PERCENT });
              saveSoon(true);
            }
            const { accountKey: _hiddenCreditAccountKey, ...publicCredit } = result;
            return json(result.ok ? 200 : (result.status || 400), publicCredit);
          }
          if (req.method === 'GET' && url.pathname === '/api/admin/glorys/transactions') {
            const stripKeys = list => list.slice(-500).map(item => {
              const { accountKey, sellerAccountKey, buyerAccountKey, ...rest } = item;
              return rest;
            });
            return json(200, { ok: true, transactions: stripKeys(store.market.transactions || []),
              credits: stripKeys(store.market.glorysCredits || []) });
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/revive-character') {
            const body = await readBody(100_000);
            const result = await reviveCharacterAdmin(body);
            return json(result.ok ? 200 : (result.status || 400), result);
          }
          if (req.method === 'POST' && url.pathname === '/api/admin/force-wipe') {
            const body = await readBody(100_000);
            if (body.confirm !== 'FORCE_WIPE') return json(400, { ok: false, reason: 'Confirmacao de force wipe ausente.' });
            const wipeId = String(body.wipeId || forceWipeId || '').trim();
            if (!validWipeId(wipeId)) return json(400, { ok: false, reason: 'Identificador de wipe invalido.' });
            const result = await withMutation(() => performForceWipe(wipeId, { persist: opts => saveStore(opts) }));
            return json(result.ok ? 200 : (result.status || 400), { ...result, permadeathEnabled: PERMADEATH_ENABLED });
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
            for (const hash of [...sessions.keys()]) revokeSession(hash, 'session-ended', null, { notify: false });
            try { await persistSessions(); } catch { return json(503, { ok: false, reason: 'Banco restaurado, mas não consegui encerrar as sessões. Tente de novo.' }); }
            for (const client of [...clients.values()]) supersedeClient(client, 'session-ended');
            return json(200, { ok: true, importedAccounts: Object.keys(parsed.raw.accounts).length, storeRevision: result.storeRevision });
          }
          return json(404, { ok: false, reason: 'Rota administrativa não encontrada.' });
        }
        if (storageError || sessionsLoadError) return json(503, { ok: false, reason: 'Servidor indisponível no momento. Tente de novo em instantes.' });
        if (isMercadoPagoWebhook) {
          // Notificacao publica do Mercado Pago: assinatura valida antes
          // de confiar em qualquer dado, depois busca o pagamento na API
          // e confere valor e referencia. Sem configuracao ou sem
          // assinatura valida, erro e nada muda. Resposta nao carrega
          // pedido, QR nem segredo.
          const webhookIp = clientIpFromRequest(req);
          const webhookRateKey = webhookIp === 'unknown'
            ? 'unknown:' + (req.socket?.remotePort || 'sem-porta') : webhookIp;
          const webhookRetry = authRateHit('mercado-pago-webhook:' + webhookRateKey, 300, 60 * 1000);
          if (webhookRetry) return json(429, { ok: false, code: 'rate_limited' }, { 'retry-after': String(webhookRetry) });
          if (!mercadoPagoPixEnabled) return json(503, { ok: false, code: 'pix_not_configured' });
          const body = await readBody(16_384).catch(() => ({}));
          const dataIdRaw = url.searchParams.get('data.id') || body?.data?.id ||
            url.searchParams.get('id') || body?.id || '';
          const dataId = String(dataIdRaw ?? '').trim();
          if (!validMercadoPagoSignature(req, dataId))
            return json(401, { ok: false, code: 'invalid_signature' });
          const noticeType = String(url.searchParams.get('type') || url.searchParams.get('topic') ||
            body?.type || body?.action || '');
          if (noticeType && !noticeType.includes('payment'))
            return json(200, { ok: true, ignored: true });
          const result = await syncMercadoPagoPayment(dataId);
          if (!result.ok) return json(result.status || 502, { ok: false, code: result.code || 'sync_failed' });
          return json(200, { ok: true, credited: !!result.credited,
            existing: !!result.existing, manualReview: !!result.manualReview,
            ignored: !!result.ignored });
        }
        if (req.method === 'GET' && url.pathname === '/api/world/monsters') return json(200, { ok: true, monsters: [...monsters.values()].map(monsterPublic), bossDome: BOSS_DOME, unlockedMap: effectiveUnlockedMap(), earnedUnlockedMap: earnedUnlockedMap(), releasedMapCap: releasedMapCap(), map2Locked: effectiveUnlockedMap() < 2, attackSpeedCap: attackSpeedCapForMap(effectiveUnlockedMap()), bossFirstKillAt: store.boss.firstKillAt, tribute: store.boss.tribute.map(({ accountKey, ...rest }) => rest) });
        if (req.method === 'GET' && url.pathname === '/api/memorial') return json(200, { ok: true, memorial: store.memorial.slice(-200).map(m => ({ name: m.name, classId: m.classId, level: m.level, cause: m.cause, levelReached: m.level, at: m.at })) });
        if (req.method === 'GET' && url.pathname === '/api/ranking') return json(200, { ok: true, ranking: rankingPublic() });
        if (req.method === 'GET' && url.pathname === '/api/guilds') return json(200, { ok: true, guilds: Object.values(store.guilds).map(guildSummary) });
        if (req.method === 'GET' && url.pathname === '/api/market/listings') return json(200, { ok: true, listings: Object.values(store.market.listings).filter(l => l.status === 'open').sort((a, b) => b.createdAt - a.createdAt).map(listingPublic), feePercent: MARKET_FEE_PERCENT });
        if (req.method === 'POST' && (url.pathname === '/api/auth/forgot-password' || url.pathname === '/api/auth/reset-password')) {
          const body = await readBody(16_384);
          if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
          const clientIp = clientIpFromRequest(req);
          const rateIp = clientIp === 'unknown' ? 'unknown:' + (req.socket?.remotePort || crypto.randomBytes(4).toString('hex')) : clientIp;
          if (url.pathname.endsWith('/forgot-password')) {
            if (!passwordResetEmailConfigured)
              return json(503, { ok: false, code: 'password_reset_not_configured', reason: 'Recuperação por email ainda não foi ativada no servidor. Chame o suporte do jogo para recuperar sua conta.' });
            const identifier = String(body.identifier || body.email || body.login || '').trim();
            if (!identifier || identifier.length > 254)
              return json(400, { ok: false, field: 'identifier', reason: 'Informe seu nome, personagem ou email.' });
            const retry = authRateHit('forgot:' + rateIp + ':' + identifier.toLowerCase(), 5, 15 * 60 * 1000) ||
              authRateHit('forgot-ip:' + rateIp, 20, 15 * 60 * 1000);
            if (retry) return json(429, { ok: false, reason: 'Pedidos demais. Espere alguns minutos e tente de novo.' }, { 'retry-after': String(retry) });
            const generic = { ok: true, reason: 'Se essa conta existir, enviamos um link de recuperação para o email cadastrado. Confira também o spam.' };
            const candidates = loginCandidateKeys(store.accounts, identifier);
            // Nome repetido/ambiguo nao escolhe conta: pede email na tela,
            // sem revelar quantas contas existem.
            if (candidates.length !== 1) return json(200, generic);
            const accountKey = candidates[0];
            const account = store.accounts[accountKey];
            const to = emailKeyOf(account);
            if (!to || !validateEmail(to).ok) return json(200, generic);
            const now = Date.now();
            if (account.passwordReset?.createdAt && now - account.passwordReset.createdAt < 60 * 1000)
              return json(200, generic); // cooldown: nao gera token novo nem reenvia
            const token = crypto.randomBytes(32).toString('base64url');
            const tokenHash = crypto.createHash('sha256').update(token).digest('hex');
            const expiresAt = now + passwordResetTtlMs;
            const saved = await commit(() => {
              const fresh = store.accounts[accountKey];
              if (!fresh || emailKeyOf(fresh) !== to) return { ok: false, status: 409, reason: 'Conta mudou. Tente de novo.' };
              fresh.passwordReset = { tokenHash, createdAt: now, expiresAt };
              fresh.updatedAt = now;
              return { ok: true };
            }, { priority: 'high' });
            if (!saved.ok) return json(503, { ok: false, reason: 'Não consegui gerar o link agora. Tente de novo em instantes.' });
            let base = publicBaseUrl;
            if (!base) {
              const host = String(req.headers.host || '').trim();
              if (/^[A-Za-z0-9.-]+(?::\d{1,5})?$/.test(host)) {
                const local = /^(localhost|127\.0\.0\.1)(:\d+)?$/.test(host);
                let proto = local ? 'http' : 'https';
                if (trustProxy) {
                  const forwarded = String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim().toLowerCase();
                  if (forwarded === 'http' || forwarded === 'https') proto = forwarded;
                }
                base = proto + '://' + host;
              }
            }
            const resetUrl = base + '/?resetToken=' + encodeURIComponent(token);
            try { await sendPasswordResetEmail({ to, name: account.private?.name || null, resetUrl, expiresAt }); }
            catch (err) {
              console.error('Falha ao enviar email de recuperacao:', err?.message || 'erro');
              // Apaga o token que nao chegou e libera novo pedido imediato.
              await commit(() => {
                const fresh = store.accounts[accountKey];
                if (fresh?.passwordReset?.tokenHash === tokenHash) delete fresh.passwordReset;
                return { ok: true };
              }, { priority: 'high' }).catch(() => {});
              return json(502, { ok: false, code: 'password_reset_email_failed', reason: 'Não consegui enviar o email agora. Tente de novo em instantes.' });
            }
            return json(200, generic);
          }
          // reset-password: token de uso unico + senha nova confirmada.
          const retry = authRateHit('reset:' + rateIp, 20, 15 * 60 * 1000);
          if (retry) return json(429, { ok: false, reason: 'Tentativas demais. Espere alguns minutos.' }, { 'retry-after': String(retry) });
          const token = typeof body.token === 'string' ? body.token.trim() : '';
          const pwV = validateNewPassword(body.password);
          if (!pwV.ok) return json(400, { ok: false, field: pwV.field, code: pwV.code, reason: pwV.reason });
          if (typeof body.confirmPassword !== 'string' || body.password !== body.confirmPassword)
            return json(400, { ok: false, field: 'confirmPassword', code: 'password_mismatch', reason: 'As senhas não conferem.' });
          const invalidToken = () => json(400, { ok: false, code: 'invalid_reset_token', reason: 'Esse link venceu ou já foi usado. Peça um novo em Esqueci minha senha.' });
          if (!/^[A-Za-z0-9_-]{32,128}$/.test(token)) return invalidToken();
          const tokenHash = crypto.createHash('sha256').update(token).digest('hex');
          const now = Date.now();
          const preEntry = Object.entries(store.accounts).find(([, a]) =>
            a.passwordReset?.tokenHash === tokenHash && a.passwordReset.expiresAt > now);
          if (!preEntry) return invalidToken();
          const salt = crypto.randomBytes(16).toString('hex');
          let newHash;
          try { newHash = await gatedHashPassword(body.password, salt); }
          catch (err) { if (err?.code === 'AUTH_BUSY') return json(503, { ok: false, code: 'auth_busy', reason: 'Servidor ocupado agora. Tente de novo em instantes.' }); throw err; }
          const result = await commit(() => {
            const entry = Object.entries(store.accounts).find(([, a]) =>
              a.passwordReset?.tokenHash === tokenHash && a.passwordReset.expiresAt > now);
            if (!entry) return { ok: false, status: 400, code: 'invalid_reset_token' };
            const [accountKey, account] = entry;
            account.salt = salt;
            account.hash = newHash;
            account.algo = 'scrypt';
            delete account.passwordReset;
            delete account.mustChangePassword;
            appendPasswordAudit(account, { at: new Date(now).toISOString(), action: 'password-changed', source: 'email-reset', adminLogin: null });
            account.updatedAt = now;
            return { ok: true, accountKey };
          }, { priority: 'high' });
          if (!result.ok) return result.code === 'invalid_reset_token' ? invalidToken()
            : json(503, { ok: false, reason: 'Não consegui trocar a senha agora. Tente de novo em instantes.' });
          // Senha trocada derruba todas as sessoes antigas da conta.
          authRate.delete('reset:' + rateIp); // sucesso limpa o balde do IP
          revokeConflictingSessions({ accountKey: result.accountKey, notify: false });
          for (const c of [...clients.values()]) if (c.accountKey === result.accountKey) supersedeClient(c, 'session-ended');
          try { await persistSessionsCapped(); } catch { /* proximo login revoga de novo */ }
          return json(200, { ok: true, reason: 'Senha trocada. Entre com seu nome ou email e a senha nova.' });
        }
        if (req.method === 'POST' && (url.pathname === '/api/auth/register' || url.pathname === '/api/auth/login')) {
          // Corpo de auth e pequeno de proposito (nome/email/senha/CPF).
          const body = await readBody(16_384);
          if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
          const clientIp = clientIpFromRequest(req);
          // Sem rede identificavel nao agrupa todo mundo no mesmo balde.
          const rateIp = clientIp === 'unknown' ? 'unknown:' + (req.socket?.remotePort || crypto.randomBytes(4).toString('hex')) : clientIp;
          if (url.pathname.endsWith('/register')) {
            // Rate limit de cadastro por IP conta so pedido VALIDO (forma
            // completa): erro de digitacao/CPF nao queima o balde de quem
            // esta tentando criar a conta. A reserva entra depois da
            // validacao e antes do scrypt/commit (ver abaixo).
            // Cadastro: Nome, Email, CPF obrigatorio, nascimento de
            // maior de 18, declaracao, Senha e Confirmacao, nesta ordem
            // fixa (a do formulario). Recusa nao cria conta, nao abre
            // sessao, nao derruba outra conta e o email
            // continua livre. Login interno e derivado do email (ou o
            // login informado por cliente/teste antigo).
            const badField = v => json(400, { ok: false, field: v.field, code: v.code, reason: v.reason });
            const nameV = validatePersonName(body.name); if (!nameV.ok) return badField(nameV);
            const emailV = validateEmail(body.email); if (!emailV.ok) return badField(emailV);
            const cpfV = validateCpf(body.cpf); if (!cpfV.ok) return badField(cpfV);
            const birthV = validateBirthDate(body.birthDate); if (!birthV.ok) return badField(birthV);
            const declV = validateAdultDeclaration(body.adultDeclaration); if (!declV.ok) return badField(declV);
            const pwV = validateNewPassword(body.password); if (!pwV.ok) return badField(pwV);
            if (typeof body.confirmPassword !== 'string' || body.password !== body.confirmPassword)
              return json(400, { ok: false, field: 'confirmPassword', code: 'password_mismatch', reason: 'As senhas não conferem.' });
            // UI antiga mandava login=email e o servidor rejeitava o @ (P0):
            // login igual ao email ou com @ e IGNORADO e o login interno e
            // derivado do email. Login explicito valido continua valendo.
            let login = null, explicitLogin = false;
            if (body.login !== undefined && body.login !== null && !(typeof body.login === 'string' && body.login.trim() === '')) {
              if (typeof body.login !== 'string') return json(400, { ok: false, field: 'login', code: 'invalid_login', reason: 'Login inválido.' });
              const rawLogin = body.login.trim();
              if (!rawLogin.includes('@') && rawLogin.toLowerCase() !== emailV.email) {
                const valid = validateAccountInput(rawLogin, body.password);
                if (!valid.ok) return json(400, { ok: false, field: valid.field, code: valid.code, reason: valid.reason });
                login = valid.login; explicitLogin = true;
              }
            }
            if (!login) {
              login = emailV.email.split('@')[0].replace(/[^a-z0-9_.-]/g, '.').replace(/^[.-]+|[.-]+$/g, '').slice(0, 24) || 'jogador';
              if (login.length < 3) login = (login + 'jogador').slice(0, 24);
            }
            const retry = authRateHit('register:' + rateIp, 20, 15 * 60 * 1000);
            if (retry) return json(429, { ok: false, reason: 'Cadastros demais neste aparelho/rede. Espere alguns minutos e tente de novo.' }, { 'retry-after': String(retry) });
            const salt = crypto.randomBytes(16).toString('hex');
            // Senha nunca em texto puro: scrypt com salt, no semaforo.
            let passwordHash;
            try { passwordHash = await gatedHashPassword(body.password, salt); }
            catch (err) { if (err?.code === 'AUTH_BUSY') return json(503, { ok: false, code: 'auth_busy', reason: 'Servidor ocupado agora. Tente de novo em instantes.' }); throw err; }
            const account = { id: 'srv-' + crypto.randomBytes(8).toString('hex'), login, salt, hash: passwordHash, algo: 'scrypt', createdAt: Date.now(), profile: emptyProfile(), private: { name: nameV.name, email: emailV.email, cpf: cpfV.cpf }, eligibility: makeEligibility('register'), revision: 0, updatedAt: Date.now(), server: { deaths: 0, pets: emptyPets(), bossVisualGranted: false, glorys: 0, characterSlotsUnlocked: BASE_CHARACTER_SLOTS, legacyMigrationDone: true, visualSlotMigrated: true } }; // cadastro novo ja nasce no slot visual; trava futura e escolha do dono sem migracao pendente; nascimento nao e gravado
            let accountKey = login.toLowerCase();
            const result = await commit(() => {
              // Unicidade sem caixa: email e CPF de outra conta dao 409.
              if (Object.values(store.accounts).some(a => emailKeyOf(a) === emailV.email))
                return { ok: false, status: 409, field: 'email', code: 'email_taken', reason: 'Esse email já tem conta. Entre com sua senha.' };
              if (Object.values(store.accounts).some(a => storedCpfOf(a) === cpfV.cpf))
                return { ok: false, status: 409, field: 'cpf', code: 'cpf_taken', reason: 'Esse CPF já está em outra conta.' };
              if (store.accounts[accountKey]) {
                if (explicitLogin) return { ok: false, status: 409, field: 'login', code: 'login_taken', reason: 'Esse login já existe. Entre com sua senha ou escolha outro login.' };
                let n = 2;
                while (store.accounts[accountKey]) { const suffix = '-' + n++; accountKey = login.slice(0, 24 - suffix.length) + suffix; }
                account.login = accountKey;
              }
              store.accounts[accountKey] = account; syncSummaries(accountKey); return { ok: true };
            }, { priority: 'high' });
            if (!result.ok) {
              if (result.conflict && Object.values(store.accounts).some(a => emailKeyOf(a) === emailV.email))
                return json(409, { ok: false, field: 'email', code: 'email_taken', reason: 'Esse email já tem conta. Entre com sua senha.' });
              if (result.conflict && Object.values(store.accounts).some(a => storedCpfOf(a) === cpfV.cpf))
                return json(409, { ok: false, field: 'cpf', code: 'cpf_taken', reason: 'Esse CPF já está em outra conta.' });
              return json(result.status === 409 && !result.conflict ? 409 : 503,
                { ok: false, field: result.field, code: result.code, reason: result.conflict ? 'Não consegui salvar a conta no banco. Tente de novo.' : result.reason });
            }
            try { return json(201, authPayload(accountKey, await createSession(accountKey, body.remember))); }
            catch (err) { return err?.code === 'SESSION_REPLACED'
              ? json(401, { ok: false, sessionReplaced: true, reasonCode: err.revoked?.reasonCode || 'same-account', reason: sessionReplacedMessage(err.revoked?.reason || 'same-account') })
              : json(503, { ok: false, reason: 'Conta criada, mas não consegui abrir a sessão agora. Entre com seu email e senha em instantes.' }); }
          }
          // Login: email, login interno, nome de personagem vivo ou nome
          // da conta. CPF nunca e pedido. Senha antiga nao passa pela
          // regra nova (tamanho/espacos). Sessao continua unica por conta.
          const identifier = typeof body.login === 'string' ? body.login.trim()
            : typeof body.email === 'string' ? body.email.trim() : '';
          const password = typeof body.password === 'string' ? body.password : null;
          const failKey = 'login-fail:' + rateIp + ':' + identifier.toLowerCase().slice(0, 254);
          const ipFailKey = 'login-fail-ip:' + rateIp;
          // Reserva de rate ANTES do scrypt: rajada paralela conta na
          // hora (nao so depois que cada senha falha). Sucesso limpa os
          // dois baldes (identificador e IP); falha mantem a reserva.
          const retry = authRateHit(failKey, 10, 5 * 60 * 1000) || authRateHit(ipFailKey, 30, 15 * 60 * 1000);
          if (retry) return json(429, { ok: false, reason: 'Tentativas demais. Espere alguns minutos.' }, { 'retry-after': String(retry) });
          // Prioridade: email/login exato, personagem, nome da conta.
          // Dentro da prioridade confere todos; a primeira prioridade com
          // senha certa decide. Assim nome/personagem repetido de outra
          // conta com a mesma senha nao bloqueia o login exato salvo.
          const loginStartedAt = Date.now();
          const candidateTiers = loginCandidateTiers(store.accounts, identifier, store.memorial, store.tombstones);
          let matchedKeys = [];
          try {
            if (password === null || !candidateTiers.length) await gatedHashPassword(password || '', '0'.repeat(32)); // mesmo custo do login errado
            else for (const tier of candidateTiers) {
              const matches = await Promise.all(tier.map(async key =>
                await gatedPasswordMatches(password, store.accounts[key]) ? key : null));
              matchedKeys = matches.filter(Boolean);
              if (matchedKeys.length) break;
            }
          } catch (err) {
            if (err?.code === 'AUTH_BUSY') return json(503, { ok: false, code: 'auth_busy', reason: 'Servidor ocupado agora. Tente de novo em instantes.' });
            throw err;
          }
          const passwordMs = Date.now() - loginStartedAt;
          const accountKey = matchedKeys.length === 1 ? matchedKeys[0] : null;
          const account = accountKey ? store.accounts[accountKey] : null;
          if (!account) {
            // Reserva pre-scrypt ja contou a falha nos dois baldes.
            return json(401, { ok: false, field: 'password', reason: 'Login ou senha incorretos.' },
              { 'server-timing': 'login;dur=' + passwordMs + ', password;dur=' + passwordMs + ', candidates;desc="' + candidateTiers.flat().length + '"' });
          }
          authRate.delete(failKey);
          authRate.delete(ipFailKey); // sucesso limpa tambem o balde do IP (casa/NAT nao herda falha alheia)
          // Login nunca rearma migracao legacy: so conta pre-corte ainda
          // vazia e sem migracao encerrada mantem a chance original.
          normalizeLegacyMigrationState(account);
          try {
            const sessionStartedAt = Date.now();
            const token = await createSession(accountKey, body.remember);
            const sessionMs = Date.now() - sessionStartedAt;
            const profileStartedAt = Date.now();
            const payload = authPayload(accountKey, token);
            const profileMs = Date.now() - profileStartedAt;
            const totalMs = Date.now() - loginStartedAt;
            if (totalMs > 2000) console.error('Login lento:', totalMs + 'ms', 'candidatos', candidateTiers.flat().length,
              'senha', passwordMs + 'ms', 'sessao', sessionMs + 'ms', 'perfil', profileMs + 'ms');
            return json(200, payload, { 'server-timing': 'login;dur=' + totalMs + ', password;dur=' + passwordMs +
              ', session;dur=' + sessionMs + ', profile;dur=' + profileMs +
              ', candidates;desc="' + candidateTiers.flat().length + '"' });
          }
          catch (err) { return err?.code === 'SESSION_REPLACED'
            ? json(401, { ok: false, sessionReplaced: true, reasonCode: err.revoked?.reasonCode || 'same-account', reason: sessionReplacedMessage(err.revoked?.reason || 'same-account') })
            : json(503, { ok: false, reason: 'Não consegui abrir a sessão agora. Tente de novo em instantes.' }); }
        }
        const bearerToken = bearer();
        const accountKey = accountKeyFromToken(bearerToken);
        if (!accountKey) {
          const revoked = revokedSessionForToken(bearerToken);
          return json(401, { ok: false, sessionReplaced: !!revoked,
            reasonCode: revoked ? (revoked.reasonCode || sessionReasonCode(revoked.reason)) : 'session-expired',
            reason: revoked ? sessionReplacedMessage(revoked.reason) : sessionReplacedMessage('session-expired') });
        }
        const sessionHash = tokenHash(bearerToken);
        // Revalida depois de readBody e dentro/depois do commit: sessao
        // revogada/expirada no meio do pedido nao conclui a operacao.
        const sessionGone = () => !sessionStillValid(sessionHash, accountKey);
        const sessionGoneJson = () => { const revoked = revokedSessions.get(sessionHash);
          return json(401, { ok: false, sessionReplaced: !!revoked,
            reasonCode: revoked ? (revoked.reasonCode || sessionReasonCode(revoked.reason)) : 'session-expired',
            reason: revoked ? sessionReplacedMessage(revoked.reason) : sessionReplacedMessage('session-expired') }); };
        const account = store.accounts[accountKey];
        if (req.method === 'GET' && url.pathname === '/api/auth/me') {
          const priv = accountPrivatePublic(account);
          return json(200, { ok: true, buildId: BUILD_ID, sessionExpiresAt: sessionFromToken(bearer())?.expiresAt || null, rememberDays: Math.round(sessionTtlMs / 86400000), user: { id: account.id, login: account.login, ...priv }, profileComplete: priv.profileComplete, missingFields: priv.missingFields, profile: publicProfile(accountKey), revision: account.revision || 0, protocol: 2, capabilities: CAPABILITIES });
        }
        if (req.method === 'POST' && url.pathname === '/api/auth/account-details') {
          // Completar cadastro (conta existente incompleta) e dados da
          // conta. Atomico: se faltam CPF e maioridade, o pedido precisa
          // trazer os dois validos; parcial nao grava nada. Quem ja tem
          // CPF ve so o mascarado e pede so nascimento e declaracao.
          // Trocar CPF salvo exige senha atual e auditoria mascarada.
          // Primeiro CPF e troca de email exigem senha atual ou sessao
          // fresca de ate 10 minutos (createdAt da sessao). Falhas e
          // conflitos tem rate limit no padrao atual, com 429.
          const body = await readBody(16_384);
          if (sessionGone()) return sessionGoneJson();
          const failKey = 'account-details-fail:' + clientIpFromRequest(req) + ':' + accountKey;
          const retry = authRateRetry(failKey, 10);
          if (retry) return json(429, { ok: false, code: 'rate_limited', reason: 'Tentativas demais. Espere alguns minutos.' }, { 'retry-after': String(retry) });
          const fail = (status, payload) => { authRateHit(failKey, 10, 5 * 60 * 1000); return json(status, { ok: false, ...payload }); };
          if (!isObj(body)) return fail(400, { reason: 'Pedido inválido.' });
          const present = v => v !== undefined && v !== null && !(typeof v === 'string' && v.trim() === '');
          const missingBefore = accountMissingFields(account);
          const updates = {};
          if (present(body.name)) { const v = validatePersonName(body.name); if (!v.ok) return fail(400, { field: v.field, code: v.code, reason: v.reason }); updates.name = v.name; }
          if (present(body.email)) { const v = validateEmail(body.email); if (!v.ok) return fail(400, { field: v.field, code: v.code, reason: v.reason }); updates.email = v.email; }
          if (present(body.cpf)) { const v = validateCpf(body.cpf); if (!v.ok) return fail(400, { field: v.field, code: v.code, reason: v.reason }); updates.cpf = v.cpf; }
          else if (missingBefore.includes('cpf')) { const v = validateCpf(body.cpf); return fail(400, { field: v.field, code: v.code, reason: v.reason }); }
          let eligibilityCandidate = null;
          if (present(body.birthDate) || missingBefore.includes('birthDate')) {
            const v = validateBirthDate(body.birthDate); if (!v.ok) return fail(400, { field: v.field, code: v.code, reason: v.reason });
            const d = validateAdultDeclaration(body.adultDeclaration); if (!d.ok) return fail(400, { field: d.field, code: d.code, reason: d.reason });
            eligibilityCandidate = makeEligibility('completion');
          }
          const existingCpf = storedCpfOf(account);
          const cpfChange = !!updates.cpf && !!existingCpf && updates.cpf !== existingCpf;
          const firstCpf = !!updates.cpf && !existingCpf;
          const emailChange = !!updates.email && emailKeyOf(account) !== updates.email;
          const sess = sessions.get(sessionHash);
          const freshSession = !!sess && Number.isFinite(sess.createdAt) && Date.now() - sess.createdAt <= 10 * 60 * 1000;
          let passwordOk = false;
          if (typeof body.currentPassword === 'string' && body.currentPassword) {
            try { passwordOk = await gatedPasswordMatches(body.currentPassword, account); }
            catch (err) { if (err?.code === 'AUTH_BUSY') return json(503, { ok: false, code: 'auth_busy', reason: 'Servidor ocupado agora. Tente de novo em instantes.' }); throw err; }
          }
          // Troca de CPF: sempre senha atual. Primeiro CPF ou troca de
          // email: senha atual ou sessao fresca.
          if (cpfChange && !passwordOk)
            return fail(403, { field: 'currentPassword', code: 'current_password_required', reason: 'Para trocar o CPF já salvo, informe sua senha atual.' });
          if ((firstCpf || emailChange) && !passwordOk && !freshSession)
            return fail(403, { field: 'currentPassword', code: 'current_password_required', reason: 'Informe sua senha atual para confirmar.' });
          const authorizedSensitive = passwordOk || freshSession;
          const result = await commit(() => {
            if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
            const fresh = store.accounts[accountKey];
            if (!fresh) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo.' };
            // Recheca tudo dentro da fila: estado pode ter mudado entre
            // a leitura e o commit, e parcial continua nao gravando.
            const freshMissing = accountMissingFields(fresh);
            if (freshMissing.includes('cpf') && !updates.cpf)
              return { ok: false, status: 400, field: 'cpf', code: 'cpf_required', reason: 'Informe seu CPF.' };
            if (freshMissing.includes('birthDate') && !eligibilityCandidate)
              return { ok: false, status: 400, field: 'birthDate', code: 'birth_date_required', reason: 'Informe sua data de nascimento.' };
            if (updates.email && Object.entries(store.accounts).some(([k, a]) => k !== accountKey && emailKeyOf(a) === updates.email))
              return { ok: false, status: 409, field: 'email', code: 'email_taken', reason: 'Esse email já tem conta.' };
            if (updates.cpf && Object.entries(store.accounts).some(([k, a]) => k !== accountKey && storedCpfOf(a) === updates.cpf))
              return { ok: false, status: 409, field: 'cpf', code: 'cpf_taken', reason: 'Esse CPF já está em outra conta.' };
            const prevCpf = storedCpfOf(fresh);
            if (updates.cpf && prevCpf && updates.cpf !== prevCpf && !cpfChange)
              return { ok: false, status: 403, field: 'currentPassword', code: 'current_password_required', reason: 'Para trocar o CPF já salvo, informe sua senha atual.' };
            if (updates.cpf && !prevCpf && !authorizedSensitive)
              return { ok: false, status: 403, field: 'currentPassword', code: 'current_password_required', reason: 'Informe sua senha atual para confirmar.' };
            if (updates.email && emailKeyOf(fresh) !== updates.email && !authorizedSensitive)
              return { ok: false, status: 403, field: 'currentPassword', code: 'current_password_required', reason: 'Informe sua senha atual para confirmar.' };
            fresh.private = { name: null, email: null, cpf: null, ...(isObj(fresh.private) ? fresh.private : {}), ...updates };
            if (updates.cpf && prevCpf && updates.cpf !== prevCpf) {
              const audit = Array.isArray(fresh.private.cpfAudit) ? fresh.private.cpfAudit : [];
              audit.push({ at: new Date().toISOString(), action: 'cpf-change', previousMasked: maskCpf(prevCpf), newMasked: maskCpf(updates.cpf) });
              fresh.private.cpfAudit = audit.slice(-20);
              // Pedido de retirada ativo nao segue para o CPF novo:
              // cancela e devolve a reserva no mesmo commit.
              cancelWithdrawalsForCpfChange(accountKey, prevCpf, updates.cpf);
            }
            // Confirmacao de maioridade so preenche vazio: valor
            // existente nunca e sobrescrito em silencio.
            if (eligibilityCandidate && !normalizeEligibility(fresh.eligibility))
              fresh.eligibility = eligibilityCandidate;
            fresh.updatedAt = Date.now();
            return { ok: true };
          }, { priority: 'high' });
          if (!result.ok) {
            if (result.sessionGone) return sessionGoneJson();
            return fail(result.conflict ? 503 : (result.status || 503),
              { field: result.field, code: result.code, reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason });
          }
          if (sessionGone()) return sessionGoneJson();
          authRate.delete(failKey);
          const updated = store.accounts[accountKey] || account;
          const priv = accountPrivatePublic(updated);
          return json(200, { ok: true, user: { id: updated.id, login: updated.login, ...priv }, profileComplete: priv.profileComplete, missingFields: priv.missingFields, profile: publicProfile(accountKey), revision: updated.revision || 0 });
        }
        if (req.method === 'POST' && url.pathname === '/api/auth/change-password') {
          // Troca da senha temporaria (e troca normal) em Dados da conta:
          // exige sessao + senha atual, confirma a nova, limpa a flag e
          // derruba as outras sessoes/clientes, mantendo esta sessao.
          const body = await readBody(16_384);
          if (sessionGone()) return sessionGoneJson();
          const failKey = 'change-password-fail:' + clientIpFromRequest(req) + ':' + accountKey;
          const retry = authRateRetry(failKey, 10);
          if (retry) return json(429, { ok: false, code: 'rate_limited', reason: 'Tentativas demais. Espere alguns minutos.' }, { 'retry-after': String(retry) });
          const fail = (status, payload) => { authRateHit(failKey, 10, 5 * 60 * 1000); return json(status, { ok: false, ...payload }); };
          if (!isObj(body)) return fail(400, { reason: 'Pedido inválido.' });
          const verifiedSalt = account.salt, verifiedHash = account.hash;
          let currentOk = false, unchanged = false;
          try {
            currentOk = typeof body.currentPassword === 'string' &&
              await gatedPasswordMatches(body.currentPassword, account);
            if (currentOk && typeof body.password === 'string')
              unchanged = await gatedPasswordMatches(body.password, account);
          } catch (err) { if (err?.code === 'AUTH_BUSY') return json(503, { ok: false, code: 'auth_busy', reason: 'Servidor ocupado agora. Tente de novo em instantes.' }); throw err; }
          if (!currentOk)
            return fail(403, { field: 'currentPassword', code: 'current_password_required', reason: 'Informe sua senha atual (a temporária, se foi o suporte que gerou).' });
          const pwV = validateNewPassword(body.password);
          if (!pwV.ok) return fail(400, { field: pwV.field, code: pwV.code, reason: pwV.reason });
          if (typeof body.confirmPassword !== 'string' || body.password !== body.confirmPassword)
            return fail(400, { field: 'confirmPassword', code: 'password_mismatch', reason: 'As senhas não conferem.' });
          if (unchanged)
            return fail(400, { field: 'password', code: 'password_unchanged', reason: 'A senha nova precisa ser diferente da atual.' });
          const salt = crypto.randomBytes(16).toString('hex');
          let newHash;
          try { newHash = await gatedHashPassword(body.password, salt); }
          catch (err) { if (err?.code === 'AUTH_BUSY') return json(503, { ok: false, code: 'auth_busy', reason: 'Servidor ocupado agora. Tente de novo em instantes.' }); throw err; }
          const result = await commit(() => {
            if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
            const fresh = store.accounts[accountKey];
            if (!fresh) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo.' };
            // Senha verificada fora da fila (scrypt assincrono): dentro,
            // exige o mesmo salt/hash verificado. Reset admin no meio do
            // pedido muda o hash e a temporaria antiga nao troca a conta.
            if (fresh.salt !== verifiedSalt || fresh.hash !== verifiedHash)
              return { ok: false, status: 403, field: 'currentPassword', code: 'current_password_required', reason: 'Informe sua senha atual (a temporária, se foi o suporte que gerou).' };
            fresh.salt = salt;
            fresh.hash = newHash;
            fresh.algo = 'scrypt';
            delete fresh.mustChangePassword;
            delete fresh.passwordReset;
            appendPasswordAudit(fresh, { at: new Date().toISOString(), action: 'password-changed',
              source: account.mustChangePassword === true ? 'temporary-password' : 'account-details', adminLogin: null });
            fresh.updatedAt = Date.now();
            return { ok: true };
          }, { priority: 'high' });
          if (!result.ok) {
            if (result.sessionGone) return sessionGoneJson();
            return fail(result.conflict ? 503 : (result.status || 503),
              { field: result.field, code: result.code, reason: result.conflict ? 'Não consegui salvar no banco. Tente de novo.' : result.reason });
          }
          authRate.delete(failKey);
          revokeConflictingSessions({ accountKey, keepHash: sessionHash, notify: false });
          for (const c of [...clients.values()])
            if (c.accountKey === accountKey && c.sessionHash !== sessionHash) supersedeClient(c, 'session-ended');
          try { await persistSessionsCapped(); } catch { /* proxima troca/login revoga de novo */ }
          const updated = store.accounts[accountKey] || account;
          const priv = accountPrivatePublic(updated);
          return json(200, { ok: true, user: { id: updated.id, login: updated.login, ...priv },
            profileComplete: priv.profileComplete, missingFields: priv.missingFields,
            mustChangePassword: false, reason: 'Senha trocada. Use a senha nova nos próximos logins.' });
        }
        if (req.method === 'POST' && url.pathname === '/api/auth/logout') {
          await readBody(16_384).catch(() => ({}));
          if (sessionGone()) return sessionGoneJson();
          const before = snapshotSessions();
          revokeSession(sessionHash, 'session-ended', null, { notify: false });
          try { await persistSessionsCapped(); }
          catch {
            if (!sessions.has(sessionHash) && ![...sessions.values()].some(s => s.accountKey === accountKey)) restoreSessions(before);
            return json(503, { ok: false, reason: 'Não consegui encerrar a sessão agora. Tente de novo em instantes.' });
          }
          // Derruba por hash OU conta: clone pre-join amarrado a conta
          // nao sobrevive ao logout mesmo com hash divergente.
          for (const c of [...clients.values()])
            if (c.sessionHash === sessionHash || c.accountKey === accountKey) supersedeClient(c, 'session-ended');
          return json(200, { ok: true });
        }
        if (req.method === 'POST' && url.pathname === '/api/auth/delete-account') {
          // Excluir a propria conta: sessao + senha atual + texto exato.
          // Irreversivel; libera email/login/CPF p/ cadastro novo.
          const body = await readBody(16_384);
          if (sessionGone()) return sessionGoneJson();
          const failKey = 'delete-account-fail:' + clientIpFromRequest(req) + ':' + accountKey;
          const retry = authRateRetry(failKey, 5);
          if (retry) return json(429, { ok: false, code: 'rate_limited', reason: 'Tentativas demais. Espere alguns minutos.' }, { 'retry-after': String(retry) });
          const fail = (status, payload) => { authRateHit(failKey, 5, 15 * 60 * 1000); return json(status, { ok: false, ...payload }); };
          if (!isObj(body)) return fail(400, { reason: 'Pedido inválido.' });
          const verifiedSalt = account.salt, verifiedHash = account.hash;
          let currentOk = false;
          try { currentOk = typeof body.currentPassword === 'string' &&
            await gatedPasswordMatches(body.currentPassword, account); }
          catch (err) { if (err?.code === 'AUTH_BUSY') return json(503, { ok: false, code: 'auth_busy', reason: 'Servidor ocupado agora. Tente de novo em instantes.' }); throw err; }
          if (!currentOk)
            return fail(403, { field: 'currentPassword', code: 'current_password_required', reason: 'Informe sua senha atual para excluir a conta.' });
          if (String(body.confirmation || '').trim().toUpperCase() !== 'EXCLUIR MINHA CONTA')
            return fail(400, { field: 'confirmation', code: 'confirmation_required', reason: 'Digite EXCLUIR MINHA CONTA para confirmar.' });
          const charNames = new Set((account.profile?.characters || []).filter(Boolean).map(c => c.name));
          const result = await commit(() => {
            if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
            const fresh = store.accounts[accountKey];
            if (!fresh) return { ok: false, status: 401, reason: 'Sessão expirada. Entre de novo.' };
            if (fresh.salt !== verifiedSalt || fresh.hash !== verifiedHash)
              return { ok: false, status: 403, field: 'currentPassword', code: 'current_password_required', reason: 'Informe sua senha atual para excluir a conta.' };
            return deleteOwnAccount(accountKey);
          }, { priority: 'high' });
          if (!result.ok) {
            if (result.sessionGone) return sessionGoneJson();
            return fail(result.conflict ? 409 : (result.status || 503),
              { field: result.field, code: result.code, reason: result.conflict ? 'Banco foi atualizado por outra instância. Tente de novo.' : result.reason });
          }
          authRate.delete(failKey);
          // Conta apagada: sessao nao vale mais (token aponta p/ conta
          // inexistente), cliente online cai, party/duelo/chat limpam.
          revokeConflictingSessions({ accountKey, notify: false });
          for (const c of [...clients.values()]) {
            if (c.accountKey !== accountKey) continue;
            leaveParty(c);
            for (const [id, inv] of partyInvites) if (inv.fromId === c.id || inv.toId === c.id) partyInvites.delete(id);
            for (const [id, duel] of duels) if (duel.a === c.id || duel.b === c.id) duels.delete(id);
            for (const [id, inv] of duelInvites) if (inv.fromId === c.id || inv.toId === c.id) duelInvites.delete(id);
            supersedeClient(c, 'session-ended');
          }
          for (let i = chatHistory.length - 1; i >= 0; i--)
            if (charNames.has(chatHistory[i]?.name) || chatHistory[i]?.accountKey === accountKey) chatHistory.splice(i, 1);
          bossState.domeEnteredAt.delete(accountKey);
          if (bossMonster) { bossMonster.contribAccount?.delete(accountKey); bossMonster.participants?.delete(accountKey); }
          try { await persistSessionsCapped(); } catch { /* conta apagada ja invalida o token */ }
          broadcast({ type: 'marketState', listings: marketListingsPublic(), onlineCount: onlineCount() });
          for (const c of clients.values()) if (c.player && !c.superseded) { sendFriends(c); }
          return json(200, { ok: true, deleted: true,
            reason: 'Conta excluída. Seu CPF, email e login estão liberados para criar outra conta.' });
        }
        if (req.method === 'GET' && url.pathname === '/api/profile') {
          for (const c of clients.values()) if (c.accountKey === accountKey && c.player && (!c.superseded || c.ghostUntil)) persistLiveChar(c);
          return json(200, { ok: true, profile: publicProfile(accountKey), revision: account.revision || 0 });
        }
        if (req.method === 'POST' && url.pathname === '/api/memorial/local-recovery') {
          if (!rateAllowAccount(accountKey, 'http-local-memorial', 10, 60000)) return json(429, { ok: false, reason: 'Muitos envios. Espere um pouco.' });
          const body = await readBody(512_000);
          if (sessionGone()) return sessionGoneJson();
          if (!isObj(body) || !Array.isArray(body.entries)) return json(400, { ok: false, reason: 'Pedido inválido.' });
          const result = await submitLocalMemorial(accountKey, body);
          if (!result.ok) return json(result.status || 400, { ok: false, reason: result.reason });
          return json(200, result);
        }
        if (req.method === 'PUT' && url.pathname === '/api/profile') {
          if (!rateAllowAccount(accountKey, 'http-profile', 240, 60000)) return json(429, { ok: false, reason: 'Muitos salvamentos. Espere um pouco.' });
          const body = await readBody();
          if (sessionGone()) return sessionGoneJson();
          if (!isObj(body.profile) || JSON.stringify(body.profile).length > 2_000_000) return json(400, { ok: false, reason: 'Perfil inválido ou grande demais.' });
          // sem baseRevision so vale para conta nova/vazia: sobrescrever perfil
          // existente exige a revisao atual (cliente real sempre envia)
          if ((body.baseRevision === undefined && ((account.revision || 0) > 0 || profileHasData(account.profile))) || (body.baseRevision !== undefined && body.baseRevision !== (account.revision || 0)))
            return json(409, { ok: false, reason: 'Perfil mudou no servidor. Recarregando a versão salva.', profile: publicProfile(accountKey), revision: account.revision || 0 });
          const result = await commit(() => {
            if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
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
            if (result.sessionGone) return sessionGoneJson();
            if ((result.profileConflict || result.conflict) && store.accounts[accountKey])
              return json(409, { ok: false, reason: 'Perfil mudou no servidor. Recarregando a versão salva.', profile: publicProfile(accountKey), revision: store.accounts[accountKey].revision || 0 });
            return json(result.status || 503, { ok: false, reason: result.reason });
          }
          if (sessionGone()) return sessionGoneJson();
          return json(200, result);
        }
        if (req.method === 'GET' && url.pathname === '/api/guild') {
          const guild = guildOfAccount(accountKey);
          const invites = Object.values(store.guilds).flatMap(g => Object.values(g.invites || {}).filter(i => i.toAccountKey === accountKey && i.expiresAt > Date.now()).map(i => ({ id: i.id, guildId: g.id, guildName: g.name, expiresAt: i.expiresAt })));
          return json(200, { ok: true, guild: guildSummary(guild), invites });
        }
        if (req.method === 'POST' && url.pathname.startsWith('/api/guild')) {
          if (!rateAllowAccount(accountKey, 'http-guild', 60, 60000)) return json(429, { ok: false, reason: 'Muitas operações. Espere um pouco.' });
          const body = await readBody();
          if (sessionGone()) return sessionGoneJson();
          const action = url.pathname.slice('/api/guild'.length);
          const targetKey = () => {
            const name = clean(body.targetName || body.login || body.account || '', 24).toLowerCase();
            if (store.accounts[name]) return name;
            const entry = Object.entries(store.accounts).find(([, a]) => a.profile.characters.some(ch => ch && ch.name.toLowerCase() === name));
            return entry ? entry[0] : null;
          };
          const result = await commit(() => {
            if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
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
          if (!result.ok) return result.sessionGone ? sessionGoneJson() : json(result.status || 400, { ok: false, reason: result.reason });
          if (sessionGone()) return sessionGoneJson();
          if (result.targetAccountKey && result.invite) notifyAccount(result.targetAccountKey, { type: 'guildInvite', inviteId: result.invite.id, guildId: result.invite.guildId, guildName: result.invite.guildName, fromName: result.invite.fromName, expiresAt: result.invite.expiresAt, invite: result.invite });
          return json(200, { ok: true, guild: guildSummary(guildOfAccount(accountKey)), result: { ...result, guild: undefined } });
        }
        if (req.method === 'POST' && url.pathname === '/api/character-slot/use') {
          if (!rateAllowAccount(accountKey, 'http-slot', 30, 60000)) return json(429, { ok: false, reason: 'Muitas operações. Espere um pouco.' });
          const body = await readBody(16_384);
          if (sessionGone()) return sessionGoneJson();
          const result = await commit(() => {
            if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
            return useCharacterSlotItem(accountKey, { itemId: body.itemId || null, slotIndex: Number.isInteger(body.slotIndex) ? body.slotIndex : null, requestId: body.requestId || null });
          });
          if (!result.ok) return result.sessionGone ? sessionGoneJson() : json(result.status || 400, { ok: false, reason: result.reason, characterSlotsUnlocked: result.characterSlotsUnlocked, characterSlotsMax: result.characterSlotsMax });
          if (sessionGone()) return sessionGoneJson();
          return json(200, { ok: true, duplicate: !!result.duplicate, requestId: result.requestId, characterSlotsUnlocked: result.characterSlotsUnlocked, characterSlotsMax: result.characterSlotsMax, profile: result.profile, revision: result.revision });
        }
        if (url.pathname.startsWith('/api/glorys/buy')) {
          // Compra de Glorys: cotar, gerar pedido e, com o Mercado Pago
          // configurado, criar o Pix dentro do jogo. Sem configuracao o
          // pedido nasce aguardando pagamento com aviso honesto. Saldo
          // so muda no credito apos pagamento confirmado na API.
          const buyRateRetry = authRateHit('glorys-buy:' + accountKey, 60, 60 * 1000);
          if (buyRateRetry) return json(429, { ok: false, code: 'rate_limited', reason: 'Pedidos demais. Espere um pouco.' }, { 'retry-after': String(buyRateRetry) });
          if (req.method === 'GET' && url.pathname === '/api/glorys/buy/orders') {
            // Consulta curta do dono: se ha pagamento pendente, confere o
            // estado na API com freio de 4 segundos por pedido. E o mesmo
            // caminho validado do webhook, sem creditar por palavra do
            // jogador: aprovado so credita conferindo valor e referencia.
            if (mercadoPagoPixEnabled) {
              const candidate = glorysOrdersOfAccount(accountKey)
                .find(o => o.paymentId && ['pending_payment', 'expired'].includes(o.status));
              if (candidate && Date.now() - (pixLastSyncAt.get(candidate.id) || 0) >= 4000) {
                pixLastSyncAt.set(candidate.id, Date.now());
                await syncMercadoPagoPayment(candidate.paymentId);
              }
            }
            const now = Date.now();
            const needsExpire = glorysOrdersOfAccount(accountKey)
              .some(o => o.status === 'pending_payment' && o.expiresAt <= now);
            if (needsExpire) await commit(() => { expireGlorysOrders(accountKey); return { ok: true }; });
            const mine = glorysOrdersOfAccount(accountKey);
            const pending = mine.find(o => glorysOrderStatusAt(o) === 'pending_payment') || null;
            const freshAccount = store.accounts[accountKey] || account;
            return json(200, { ok: true, glorys: gloryBalanceOf(freshAccount),
              pendingOrder: pending ? glorysOrderPublic(pending) : null,
              latestOrder: mine[0] ? glorysOrderPublic(mine[0]) : null,
              minUsdCents: GLORYS_BUY_MIN_USD_CENTS, maxUsdCents: GLORYS_BUY_MAX_USD_CENTS,
              orderTtlMs: glorysOrderTtlMs, pixAvailable: mercadoPagoPixEnabled,
              pixConfigured: mercadoPagoPixEnabled });
          }
          if (req.method === 'POST' && (url.pathname === '/api/glorys/buy/quote' || url.pathname === '/api/glorys/buy/orders')) {
            const body = await readBody(16_384);
            if (sessionGone()) return sessionGoneJson();
            if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
            const usd = validateGlorysBuyUsdCents(body.usdCents);
            if (!usd.ok) return json(usd.status, { ok: false, code: usd.code, reason: usd.reason, glorys: gloryBalanceOf(account) });
            if (!accountProfileComplete(account))
              return json(403, { ok: false, code: 'account_completion_required', missingFields: accountMissingFields(account), reason: 'Complete seu cadastro para comprar Glorys.' });
            if (url.pathname === '/api/glorys/buy/orders' && !validGlorysIdempotencyKey(body.idempotencyKey))
              return json(400, { ok: false, code: 'invalid_idempotency_key', reason: 'Pedido inválido. Recarregue a aba de compra e tente de novo.', glorys: gloryBalanceOf(account) });
            let quote = null, quoteError = null;
            try { quote = await getPtaxQuote(); } catch (err) { quoteError = err; }
            if (sessionGone()) return sessionGoneJson();
            if (url.pathname === '/api/glorys/buy/quote') {
              if (!quote) return json(503, { ok: false, code: 'ptax_unavailable', reason: quoteError.message, glorys: gloryBalanceOf(account) });
              return json(200, { ok: true, quote: glorysQuoteFor(usd.usdCents, quote), glorys: gloryBalanceOf(account) });
            }
            const result = await commit(() => {
              if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
              return createGlorysOrder(accountKey, { usdCents: usd.usdCents, idempotencyKey: body.idempotencyKey, quote });
            });
            if (!result.ok) return result.sessionGone ? sessionGoneJson()
              : json(result.status || 400, { ok: false, code: result.code, missingFields: result.missingFields, reason: result.reason, glorys: gloryBalanceOf(store.accounts[accountKey] || account) });
            if (sessionGone()) return sessionGoneJson();
            // Pedido gravado primeiro, Pix depois: clique duplo devolve o
            // mesmo pedido e o mesmo QR; falha da API deixa o pedido
            // pendente sem QR e com erro claro para tentar de novo.
            let order = result.order;
            if (mercadoPagoPixEnabled && order.status === 'pending_payment') {
              const stored = (store.glorysOrders || {})[order.id];
              if (stored?.paymentId && MP_TERMINAL_PAYMENT_STATUSES.has(stored.paymentStatus))
                await syncMercadoPagoPayment(stored.paymentId);
              const pix = await ensureMercadoPagoPix(order.id, accountKey,
                mercadoPagoNotificationUrlFor(req));
              if (pix.order) order = pix.order;
            }
            if (sessionGone()) return sessionGoneJson();
            const freshAccount = store.accounts[accountKey] || account;
            const reason = !mercadoPagoPixEnabled
              ? 'Pedido gerado aguardando pagamento. O Pix ainda não está ativo, nenhum Glory foi creditado.'
              : order.status === 'paid'
                ? 'Pagamento confirmado. Glorys creditados no seu saldo.'
                : order.pixAvailable
                  ? 'Pedido gerado. Pague o Pix dentro do jogo antes da validade da cotação.'
                  : (order.pixError || 'Pedido gerado aguardando pagamento. Tente gerar o Pix de novo.');
            return json(result.existing ? 200 : 201, { ok: true, existing: !!result.existing,
              pendingExists: !!result.pendingExists, order,
              glorys: gloryBalanceOf(freshAccount),
              pixAvailable: !!order.pixAvailable,
              pixConfigured: mercadoPagoPixEnabled,
              reason });
          }
          return json(404, { ok: false, reason: 'Rota não encontrada.' });
        }
        if (url.pathname.startsWith('/api/glorys/withdrawals')) {
          // Retirada de Glorys: pedido registrado com reserva, pagamento
          // manual posterior. Nenhum caminho aqui paga, aprova ou credita.
          const withdrawRateRetry = authRateHit('glorys-withdraw:' + accountKey, 60, 60 * 1000);
          if (withdrawRateRetry) return json(429, { ok: false, code: 'rate_limited', reason: 'Pedidos demais. Espere um pouco.' }, { 'retry-after': String(withdrawRateRetry) });
          if (req.method === 'GET' && url.pathname === '/api/glorys/withdrawals') {
            const now = Date.now();
            const needsExpire = glorysWithdrawalsOfAccount(accountKey)
              .some(o => o.status === 'pending' && o.expiresAt <= now);
            if (needsExpire) await commit(() => { expireGlorysWithdrawals(accountKey); return { ok: true }; });
            const fresh = store.accounts[accountKey] || account;
            const mine = glorysWithdrawalsOfAccount(accountKey);
            const active = mine.find(o => o.status === 'pending' || o.status === 'approved') || null;
            return json(200, { ok: true, ...withdrawalBalances(fresh),
              cpfMasked: maskCpf(storedCpfOf(fresh)),
              minGlorys: GLORYS_WITHDRAWAL_MIN,
              pendingOrder: active ? glorysWithdrawalPublic(active) : null,
              latestOrder: mine[0] ? glorysWithdrawalPublic(mine[0]) : null,
              orders: mine.slice(0, 20).map(glorysWithdrawalPublic),
              conversionStatus: 'decided', glorysPerUsd: GLORYS_WITHDRAWAL_PER_USD, feePercent: GLORYS_WITHDRAWAL_FEE_PERCENT, manualPayment: true });
          }
          if (req.method === 'POST' && url.pathname === '/api/glorys/withdrawals') {
            const body = await readBody(16_384);
            if (sessionGone()) return sessionGoneJson();
            if (!isObj(body)) return json(400, { ok: false, reason: 'Pedido inválido.' });
            if (!validGlorysIdempotencyKey(body.idempotencyKey))
              return json(400, { ok: false, code: 'invalid_idempotency_key', reason: 'Pedido inválido. Recarregue a aba de retirada e tente de novo.', ...withdrawalBalances(account) });
            // PTAX do momento do pedido, buscada fora do commit so
            // quando um pedido novo e provavel. Replay, pedido ativo e
            // recusas nao dependem da cotacao e nunca mudam o BRL ja
            // fixado. Se a fonte falhar, nenhum pedido novo nasce.
            let withdrawQuote = null;
            {
              const pre = store.accounts[accountKey] || account;
              const amt = validateGlorysWithdrawalAmount(body.glorys ?? body.amountGlorys);
              const minePre = glorysWithdrawalsOfAccount(accountKey);
              const samePre = minePre.find(o => o.idempotencyKey === body.idempotencyKey);
              const activePre = minePre.find(o => o.status === 'pending' || o.status === 'approved');
              if (amt.ok && accountProfileComplete(pre) && !samePre && !activePre &&
                  gloryBalanceOf(pre) >= amt.glorys &&
                  validateWithdrawalDestination(pre, body.destination).ok) {
                try { withdrawQuote = await getPtaxQuote(); }
                catch (quoteErr) {
                  return json(503, { ok: false, code: 'ptax_unavailable',
                    reason: quoteErr.message, ...withdrawalBalances(pre) });
                }
                if (sessionGone()) return sessionGoneJson();
              }
            }
            const result = await commit(() => {
              if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
              return createGlorysWithdrawal(accountKey, {
                glorys: body.glorys ?? body.amountGlorys,
                idempotencyKey: body.idempotencyKey,
                destination: body.destination,
                quote: withdrawQuote,
              });
            });
            if (!result.ok) return result.sessionGone ? sessionGoneJson()
              : json(result.status || 400, { ok: false, code: result.code, missingFields: result.missingFields, reason: result.reason,
                  ...withdrawalBalances(store.accounts[accountKey] || account) });
            if (sessionGone()) return sessionGoneJson();
            return json(result.existing ? 200 : 201, { ok: true, existing: !!result.existing,
              pendingExists: !!result.pendingExists, order: result.order,
              glorys: result.glorys, glorysHeld: result.glorysHeld, glorysTotal: result.glorysTotal,
              minGlorys: GLORYS_WITHDRAWAL_MIN,
              cpfMasked: maskCpf(storedCpfOf(store.accounts[accountKey] || account)),
              conversionStatus: 'decided', glorysPerUsd: GLORYS_WITHDRAWAL_PER_USD,
              feePercent: GLORYS_WITHDRAWAL_FEE_PERCENT, manualPayment: true,
              reason: 'Pedido de retirada registrado sem taxa: 500 Glorys = US$ 1' +
                (Number.isInteger(result.order?.conversion?.brlCents)
                  ? ', valor fixado de ' + formatBrlCents(result.order.conversion.brlCents) + ' pela cotação do pedido'
                  : '') + '. O pagamento Pix é manual.' });
          }
          const cancelMatch = url.pathname.match(/^\/api\/glorys\/withdrawals\/([A-Za-z0-9][A-Za-z0-9._:-]{0,79})\/cancel$/);
          if (req.method === 'POST' && cancelMatch) {
            await readBody(16_384).catch(() => ({}));
            if (sessionGone()) return sessionGoneJson();
            const result = await commit(() => {
              if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
              return cancelGlorysWithdrawal(accountKey, cancelMatch[1]);
            });
            if (!result.ok) return result.sessionGone ? sessionGoneJson()
              : json(result.status || 400, { ok: false, code: result.code, reason: result.reason, order: result.order,
                  ...withdrawalBalances(store.accounts[accountKey] || account) });
            if (sessionGone()) return sessionGoneJson();
            return json(200, { ok: true, existing: !!result.existing, order: result.order,
              glorys: result.glorys, glorysHeld: result.glorysHeld, glorysTotal: result.glorysTotal,
              reason: 'Pedido cancelado e Glorys reservados de volta ao saldo disponível.' });
          }
          return json(404, { ok: false, reason: 'Rota não encontrada.' });
        }
        if ((req.method === 'POST' || req.method === 'DELETE') && url.pathname.startsWith('/api/market')) {
          if (!rateAllowAccount(accountKey, 'http-market', 90, 60000)) return json(429, { ok: false, reason: 'Muitas operações. Espere um pouco.' });
          const body = req.method === 'POST' ? await readBody() : {};
          if (sessionGone()) return sessionGoneJson();
          const parts = url.pathname.split('/').filter(Boolean); // api, market, ...
          const result = await commit(() => {
            if (sessionGone()) return { ok: false, status: 401, sessionGone: true, reason: sessionReplacedMessage('session-expired') };
            if (req.method === 'POST' && url.pathname === '/api/market/listings')
              return marketCreateListing(accountKey, { slotIndex: Number.isInteger(body.slotIndex) ? body.slotIndex : null, sourceType: body.sourceType, itemId: body.itemId, quantity: body.quantity, priceGlorys: body.priceGlorys, requestId: body.requestId || null });
            if (parts[2] === 'listings' && parts[3] && (req.method === 'DELETE' || parts[4] === 'cancel'))
              return marketCancelListing(accountKey, clean(parts[3], 80));
            if (req.method === 'POST' && parts[2] === 'listings' && parts[3] && parts[4] === 'buy')
              return marketBuyListing(accountKey, { listingId: clean(parts[3], 80), slotIndex: Number.isInteger(body.slotIndex) ? body.slotIndex : null });
            if (parts[2] === 'offers' || parts[4] === 'offers')
              return { ok: false, status: 410, reason: 'Troca item por item acabou. O Vendedor agora vende em Glorys.' };
            return { ok: false, reason: 'Rota não encontrada.', status: 404 };
          }, { marketTransaction: true, accountKey });
          if (!result.ok) return result.sessionGone ? sessionGoneJson() : json(result.status || 400, { ok: false, reason: result.reason, glorys: gloryBalanceOf(store.accounts[accountKey] || account) });
          if (sessionGone()) return sessionGoneJson();
          if (result.completed && result.sellerAccountKey && result.sellerAccountKey !== accountKey)
            notifyAccount(result.sellerAccountKey, { type: 'marketSold', listingId: result.listingId, priceGlorys: result.priceGlorys, feeGlorys: result.feeGlorys, sellerNetGlorys: result.sellerNetGlorys, glorys: result.sellerGlorys, itemLabel: result.itemLabel });
          broadcast({ type: 'marketChanged' });
          return json(200, { ok: true, result, listings: Object.values(store.market.listings).filter(l => l.status === 'open').map(listingPublic), glorys: gloryBalanceOf(account), feePercent: MARKET_FEE_PERCENT, profile: publicProfile(accountKey), revision: account.revision || 0 });
        }
        return json(404, { ok: false, reason: 'Rota não encontrada.' });
      } catch (err) {
        if (err && err.message === 'too-large') return json(413, { ok: false, reason: 'Pedido grande demais.' });
        if (err && err.message === 'body-timeout') return json(408, { ok: false, code: 'body_timeout', reason: 'Pedido demorou demais. Tente de novo.' });
        if (err && err.message === 'request-closed') return json(400, { ok: false, code: 'request_closed', reason: 'Conexão fechada no meio do pedido.' });
        if (err && (err.code === 'SESSIONS_UNAVAILABLE' || err.code === 'SESSIONS_CONFLICT'))
          return json(503, { ok: false, reason: 'Servidor indisponível no momento. Tente de novo em instantes.' });
        return json(400, { ok: false, reason: 'Pedido inválido.' });
      }
    }
    let file = url.pathname === '/' ? 'index.html' : decodeURIComponent(url.pathname.slice(1));
    const full = path.normalize(path.join(ROOT, file));
    const baseName = path.basename(full);
    const dataResolved = path.resolve(dataFile);
    let stat = null;
    try { stat = fs.statSync(full); } catch { stat = null; }
    if (!(full === ROOT || full.startsWith(ROOT + path.sep)) || full === dataResolved || full.startsWith(dataResolved + '.backup-') || full.startsWith(dataResolved + '.tmp-') || baseName.startsWith('.') || baseName.startsWith('server-data.json') || baseName === 'wohg-backup.json' || !['.html','.js','.css','.webp','.png','.jpg','.jpeg','.gif','.svg','.ico','.woff2','.mp3','.ogg','.wav'].includes(path.extname(full).toLowerCase()) || !stat || stat.isDirectory()) { res.writeHead(404); return res.end('Não encontrado'); }
    // Assets versionados por hash de conteudo (?v=...) ficam 30 dias
    // immutable: reload normal nao baixa arte de novo e deploy sem mudar
    // o arquivo mantem a mesma URL. Asset sem versao tambem fica 30 dias,
    // sem immutable, e revalida com ETag de conteudo (304 sem corpo).
    // Index nunca fica em cache: reload normal traz HTML novo depois do
    // deploy, sem precisar Ctrl+F5. Codigo segue no-cache+ETag de conteudo
    // e o handshake de build cobre aba ja aberta.
    const isIndex = url.pathname === '/' || url.pathname === '/index.html';
    const assetVersion = url.searchParams.get('v') || '';
    const cacheControl = isIndex ? 'no-store'
      : url.pathname.startsWith('/assets/')
        ? 'public, max-age=2592000' + (/^[a-f0-9]{8,64}$/i.test(assetVersion) ? ', immutable' : '')
        : 'no-cache';
    const ext = path.extname(full);
    const acceptsGzip = COMPRESSIBLE_EXT.has(ext) && stat.size > 1024
      && /(?:^|,)\s*gzip\s*(?:;|,|$)/i.test(String(req.headers['accept-encoding'] || ''))
      && !/gzip\s*;\s*q=0/i.test(String(req.headers['accept-encoding'] || ''));
    const contentHash = await staticEtag(full, stat).catch(() => stat.size.toString(16));
    const etag = '"' + contentHash + (acceptsGzip ? '-gz' : '') + '"';
    const headers = {
      'content-type': MIME[ext] || 'application/octet-stream',
      'cache-control': cacheControl,
      etag,
    };
    if (COMPRESSIBLE_EXT.has(ext)) headers.vary = 'Accept-Encoding';
    const ifNoneMatch = String(req.headers['if-none-match'] || '');
    if (!isIndex && ifNoneMatch && ifNoneMatch.split(',').some(tag => { const t = tag.trim().replace(/^W\//, ''); return t === '*' || t === etag; })) {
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
    const client = { id: 'p' + (nextId++), socket, superseded: false, lastSeenAt: Date.now(), joinedAt: Date.now(), player: null, partyId: null, accountKey: null, slotIndex: null, buffer: Buffer.alloc(0), fragments: [], fragmentBytes: 0 };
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
      if (client.superseded && !client.ghostUntil) { clients.delete(client.id); return; }
      if (client.cleanupDone || !clients.has(client.id)) return;
      client.cleanupDone = true;
      clearPendingBasic(client);
      const inCombat = client.player && !inCity(client.player) && Date.now() - (client.lastCombatAt || 0) < 10000;
      if (inCombat && !client.ghostUntil) {
        // desconectar em combate nao e fuga: personagem fica vulneravel 10s
        persistLiveChar(client); // cauda da sessao gravada ja, leitura nao volta 20s
        client.ghostUntil = Date.now() + 10000;
        if (client.stateFlushTimer) { clearTimeout(client.stateFlushTimer); client.stateFlushTimer = null; }
        // Contador cai na hora, sem playerLeft: personagem continua
        // visivel e vulneravel marcado ghost. Na expiracao o playerLeft
        // sai com o mesmo numero (ghost ja nao contava).
        broadcastMap(clientMapId(client), { type: 'playerState', player: publicPlayer(client), onlineCount: onlineCount() }, client.id);
        return;
      }
      if (client.stateFlushTimer) { clearTimeout(client.stateFlushTimer); client.stateFlushTimer = null; }
      if (client.player) { persistLiveChar(client); rememberBuffState(client); }
      leaveParty(client);
      if (client.duelId) { const duel = duels.get(client.duelId); if (duel) endDuel(duel, duel.a === client.id ? duel.b : duel.a, 'desconectou'); }
      bossState.domeEnteredAt.delete(client.accountKey);
      const hadPlayer = !!client.player;
      clients.delete(client.id);
      // Socket sem join nao amplifica: churn sem autenticacao nao vira
      // playerLeft para todos os jogadores.
      if (hadPlayer) broadcastMap(client.mapId || clientMapId(client), { type: 'playerLeft', id: client.id, onlineCount: onlineCount() });
      saveSoon(true);
    };
    socket.on('close', cleanup);
    socket.on('error', cleanup);
    // Queda abrupta (FIN sem close frame): sem escutar end, o jogador
    // ficava contado ate a poda de 70s. Mesmo cleanup idempotente;
    // ghost em combate e saida limpa seguem o mesmo caminho de antes.
    socket.on('end', () => { cleanup(); try { if (!socket.destroyed && !socket.writableEnded) socket.end(); } catch { /* ja fechado */ } });
  });

  const snapshotStore = () => {
    const snap = clone(store);
    for (const account of Object.values(snap.accounts)) { delete account.hash; delete account.salt; }
    return snap;
  };
  return {
    server, clients, parties, monsters, dataFile, ready, storageMode,
    permadeathEnabled: PERMADEATH_ENABLED, worldScale: WORLD_SCALE, worldScaleVersion: 170, xpCurveVersion: XP_CURVE_VERSION, xpDifficulty: XP_DIFFICULTY, attackSpeedVersion: ATTACK_SPEED_VERSION, attackSpeedCapPerMap: ATTACK_SPEED_CAP_PER_MAP, attackSpeedDexForCap: ATTACK_SPEED_DEX_FOR_CAP, attackSpeedDexCaps: ATTACK_SPEED_DEX_CAPS, attackSpeedMax: ATTACK_SPEED_MAX, attackSpeedMaxMap: ATTACK_SPEED_MAX_MAP, attackSpeedProgression200400600: true, dropDifficulty: DROP_DIFFICULTY, potionDropRate: POTION_DROP_RATE, equipmentDropRate: EQUIPMENT_DROP_RATE,
    get guilds() { return store.guilds; },
    get market() { return store.market; },
    get glorysOrders() { return store.glorysOrders; },
    get glorysWithdrawals() { return store.glorysWithdrawals; },
    get glorysLedger() { return store.glorysLedger; },
    transitionGlorysWithdrawal, creditPurchasedGlorys,
    mercadoPagoPixEnabled,
    get memorial() { return store.memorial; },
    get tombstones() { return store.tombstones; },
    snapshotStore,
    saveStore,
    flushStore: async () => { for (const c of clients.values()) if (c.player) persistLiveChar(c); return saveStore(); },
    unlockNextMap,
    getUnlockedMap: () => effectiveUnlockedMap(), getEarnedUnlockedMap: () => earnedUnlockedMap(), getMapReleaseState: () => mapReleaseState(),
    getDailyXpBonus: () => ensureDailyXpBonus(Date.now()),
    getStoreState: () => ({ schemaVersion: STORE_SCHEMA_VERSION, storeRevision, lastBackupAt, recovered: storageRecovered, migrated: storageMigrated, savedAccounts: Object.keys(store.accounts).length, storageOk: !storageError, sessionsOk: !sessionsLoadError, ready: readyState }),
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
    for (const c of gameServer.clients.values()) { try { c.socket.destroy(); } catch {} }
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
