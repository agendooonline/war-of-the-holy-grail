// War of the Holy Grail - cliente multiplayer.
// So conecta quando o jogo e servido por http(s). Em file:// o solo fica igual.
// Protocolo assumido (servidor autoritativo pode anunciar em welcome.capabilities):
// - join {token, slotIndex, name, classId, predicted:{x,y}, pet...}; token nunca vai para UI/log.
// - Movimento: moveIntent (ou state legado enriquecido) {seq, move:{x,y}, moveAngle, aimAngle,
//   dash, attacking, predicted:{x,y}}; servidor responde selfState/moveCorrection {ackSeq,x,y,hp,...}.
// - Combate: attackIntent (ou monsterHit legado enriquecido) {seq, netId, kind:basic|skill|pet,
//   skillIndex, aimAngle}; servidor responde monsterHp/monsterDead/reward. Sem confirmacao, sem recompensa.
// - Dano: playerDamageIntent {seq, amount, source, sourceLevel}; servidor responde playerHp/playerDead.
// - Guild: guildCreate/guildInvite/guildRespond/guildLeave/guildKick/guildPromote/guildDemote/
//   guildTransfer/guildDissolve/guildSync -> guildState/guildInvite/guildError.
// - Mercado sem moeda: marketSync/marketCreate/marketCancel/tradePropose/tradeRespond/tradeConfirm/
//   tradeCancel -> marketState/tradeProposal/tradeConfirmState/tradeCompleted/tradeRejected.
// - Party: partyInvite/partyRespond/partyLeave/partyTarget -> party/partyInvite.
// - Duelo opt-in: duelInvite/duelRespond/duelCancel/duelAttack -> duelInvite/duelState/duelHp/duelEnded.
// Campos legados damage/xp/maxHp no monsterHit e x/y no state existem so para o servidor atual
// continuar respondendo. Servidor autoritativo deve ignorar esses campos como verdade.
(function () {
  'use strict';
  if (!/^https?:$/.test(location.protocol)) return;
  // Permadeath DESATIVADO temporariamente (Marcelo, 2026-12-16), igual ao
  // servidor e ao index.html: morte normal vira respawn na cidade, nunca
  // apaga personagem. O servidor confirma a flag no welcome/vitals/respawn;
  // religar e voltar p/ true nos tres arquivos.
  const PERMADEATH_ENABLED = false;
  let serverPermadeathEnabled = PERMADEATH_ENABLED;

  const remotes = new Map();
  const capabilities = new Set();
  const pendingOps = new Map();       // requestId -> operacao aguardando servidor
  const appliedRewards = new Set();   // dedupe em memoria; espelho persistente na conta
  const tradeProposals = new Map();   // tradeId -> proposta recebida
  let ws = null, myId = null, myAccountId = null, party = null, partyTarget = null;
  let joinedFor = null, panelOpen = false, chatFadeTimer = null, lastSend = 0, lastMonsterSync = 0;
  let serverMode = null, serverToken = null, serverRevision = 0, syncTimer = null, lastSyncAt = 0;
  let syncStatus = 'Conta salva no servidor', serverStorage = null;
  let seq = 0, lastAckSeq = 0, correction = null, reconnectTimer = null, reconnectAttempts = 0;
  // Posicao prevista por seq enviado: a correcao compara o servidor com a
  // previsao NO MESMO instante (ackSeq), nao com a posicao atual. Sem isso
  // a latencia vira erro falso e soltar o WASD colapsava a faixa morta
  // (280px correndo -> 16px parado), puxando o jogador para tras.
  const predictedBySeq = new Map();
  let connectionStatus = 'desconectado', authFailed = false, intentionalClose = false;
  let serverOnlineCount = null;
  let guildState = null, serverGuildKnown = false, serverMarketKnown = false, marketListings = [];
  let activeTrade = null, activeDuel = null, pendingDuelOut = null, bossChest = null, bossContribution = null;
  let pendingDeath = null, applyingServerDeath = false, lastChatAt = 0, rateLimitedUntil = 0;
  let lastPanelSignature = '', lastToastKey = '', lastToastAt = 0, syncRequestedFor = null, serverProtocol = 1;
  let suppressMonsterIntentUntil = 0, suppressMonsterIntentKind = null;
  let lastPanelRenderAt = 0, panelRenderTimer = null, lastHudUpdateAt = 0, hudUpdateTimer = null;
  let chatUnread = 0;
  let sessionReplacedFlag = false;
  const suppressMonsterIntentUntilByKind = { basic: 0, skill: 0, pet: 0 };
  // Lembrar login: guarda SO o token de sessao (30 dias) e o nome de login
  // neste aparelho. Senha nunca vai para localStorage/sessionStorage.
  // Desmarcado na tela de entrada: token fica so na aba (sessionStorage).
  const REMEMBER_KEY = 'wohg-remember-session-v1';
  const LEGACY_TOKEN_KEY = 'wohg-server-token-v1';
  let rememberedLogin = '', rememberedInLocal = true, serverSessionExpiresAt = null;
  function clearRememberedSession() {
    rememberedLogin = ''; serverSessionExpiresAt = null;
    try { localStorage.removeItem(REMEMBER_KEY); localStorage.removeItem(LEGACY_TOKEN_KEY); } catch {}
    try { sessionStorage.removeItem(REMEMBER_KEY); } catch {}
  }
  function saveRememberedSession(token, expiresAt, login, remember = true) {
    rememberedInLocal = !!remember;
    rememberedLogin = String(login || rememberedLogin || '');
    serverSessionExpiresAt = Number.isFinite(expiresAt) ? expiresAt : null;
    const payload = JSON.stringify({ token, expiresAt: serverSessionExpiresAt, login: rememberedLogin });
    try { localStorage.removeItem(REMEMBER_KEY); localStorage.removeItem(LEGACY_TOKEN_KEY); } catch {}
    try { sessionStorage.removeItem(REMEMBER_KEY); } catch {}
    try { (remember ? localStorage : sessionStorage).setItem(REMEMBER_KEY, payload); } catch {}
  }
  (function loadRememberedSession() {
    for (const [storage, inLocal] of [[localStorage, true], [sessionStorage, false]]) {
      try {
        const raw = JSON.parse(storage.getItem(REMEMBER_KEY) || 'null');
        if (raw && typeof raw.token === 'string' && raw.token) {
          if (Number.isFinite(raw.expiresAt) && raw.expiresAt <= Date.now()) { storage.removeItem(REMEMBER_KEY); continue; }
          serverToken = raw.token; rememberedInLocal = inLocal;
          rememberedLogin = typeof raw.login === 'string' ? raw.login : '';
          serverSessionExpiresAt = Number.isFinite(raw.expiresAt) ? raw.expiresAt : null;
          return;
        }
      } catch {}
    }
    try { serverToken = localStorage.getItem(LEGACY_TOKEN_KEY); } catch {} // migra no /me
  })();

  const style = document.createElement('style');
  style.textContent = `
  #mpPanel{position:fixed;right:12px;top:196px;z-index:40;width:min(340px,92vw);max-height:calc(100dvh - 212px); /* UX_CLINICAL_20261215 */overflow:auto;color:#fff7d6;background:linear-gradient(180deg,rgba(59,36,19,.95),rgba(28,17,9,.95));border:2px solid #c9a45c;border-radius:14px;padding:10px 12px;font-family:Georgia,serif;box-shadow:0 10px 28px rgba(0,0,0,.55)}
  #mpPanel h3{margin:0 0 6px;font-size:15px;color:#ffd978}#mpPanel h4{margin:12px 0 5px;font-size:13px;color:#ffd978}
  #mpPanel .mpRow{display:flex;justify-content:space-between;gap:6px;align-items:center;margin:4px 0;font-size:13px}
  #mpPanel .mpBtns{display:flex;gap:4px;flex-wrap:wrap;justify-content:flex-end}
  #mpPanel button{background:linear-gradient(180deg,#8a5a2b,#5f3a17);color:#fff7d6;border:1px solid #ffd978;border-radius:10px;padding:7px 12px;min-height:40px;cursor:pointer;font-family:Georgia,serif}
  #mpPanel button:disabled{opacity:.45;cursor:not-allowed}
  #mpPanel input,#mpPanel select{max-width:100%;box-sizing:border-box;background:#1c1109;color:#fff7d6;border:1px solid #c9a45c;border-radius:8px;padding:5px}
  #mpPanel .mpSmall{font-size:11px;opacity:.92;line-height:1.35}
  #mpPanel .mpCard{border:1px solid rgba(201,164,92,.55);border-radius:10px;padding:7px 8px;margin:6px 0;background:rgba(0,0,0,.22)}
  #mpPanel .mpForm{display:grid;gap:6px;margin:6px 0}
  .mpHp{height:7px;background:rgba(0,0,0,.65);border-radius:5px;overflow:hidden;margin:2px 0 6px}.mpHp i{display:block;height:100%;background:#22c55e}
  .mpHp.duel i{background:#ef4444}
  #mpChat{position:fixed;left:12px;bottom:118px;z-index:40;width:min(340px,86vw);color:#fff7d6;font-family:Georgia,serif;pointer-events:auto}
  #mpChatLog{opacity:0;transition:opacity .4s;max-height:150px;overflow-y:auto;overflow-x:hidden;overscroll-behavior:contain;touch-action:pan-y;scrollbar-width:thin;pointer-events:none;background:rgba(20,12,6,.72);border:1px solid rgba(201,164,92,.75);border-radius:12px;padding:8px 10px;font-size:13px;line-height:1.35;text-shadow:0 1px 2px #000}
  #mpChatLog.show,#mpChat:hover #mpChatLog,#mpChat:focus-within #mpChatLog{opacity:1;pointer-events:auto}
  #mpChatNew{display:none;position:absolute;right:8px;bottom:58px;z-index:2;background:rgba(59,36,19,.95);color:#ffd978;border:1px solid #c9a45c;border-radius:999px;padding:4px 10px;font-family:Georgia,serif;font-size:12px;cursor:pointer;box-shadow:0 4px 14px rgba(0,0,0,.5)}
  #mpChat input{opacity:.88;pointer-events:auto;min-height:44px;transition:opacity .25s;width:100%;box-sizing:border-box;margin-top:6px;background:rgba(28,17,9,.94);color:#fff7d6;border:1px solid #c9a45c;border-radius:10px;padding:8px}
  #mpChat:focus-within input{opacity:1;pointer-events:auto;outline:3px solid #ffe9ad;outline-offset:2px}
  #mpToggle{font-size:14px}
  .mpPartyCompact{margin-top:6px;font-size:12px}.mpPartyCompact .mpRow{margin:2px 0}
  #mpInvite{position:fixed;left:50%;top:86px;transform:translateX(-50%);z-index:60;max-width:min(440px,92vw);color:#fff7d6;background:linear-gradient(180deg,rgba(88,52,20,.97),rgba(42,25,11,.97));border:2px solid #ffd978;border-radius:16px;padding:14px 18px;font-family:Georgia,serif;box-shadow:0 14px 36px rgba(0,0,0,.6);text-align:center}
  #mpInvite button{margin:8px 5px 0;background:linear-gradient(180deg,#b97f35,#7c4d1c);color:#fff7d6;border:1px solid #ffd978;border-radius:10px;padding:7px 16px;cursor:pointer;font-family:Georgia,serif}
  #mpDuelBanner{position:fixed;left:50%;top:152px;transform:translateX(-50%);z-index:45;color:#fff7d6;background:linear-gradient(180deg,rgba(127,29,29,.95),rgba(69,10,10,.95));border:2px solid #fca5a5;border-radius:999px;padding:7px 16px;font-family:Georgia,serif;font-size:14px;box-shadow:0 10px 28px rgba(0,0,0,.55);pointer-events:none;text-align:center}
  @media(max-width:760px){#mpChat{bottom:104px;width:72vw}#mpPanel{top:150px;max-width:92vw;max-height:calc(100dvh - 166px)}}`;
  document.head.appendChild(style);
  const panel = document.createElement('div'); panel.id = 'mpPanel'; panel.style.display = 'none';
  const chat = document.createElement('div'); chat.id = 'mpChat'; chat.style.display = 'none';
  chat.innerHTML = '<div id="mpChatLog" aria-label="Histórico do chat"></div><button id="mpChatNew" type="button" aria-label="Ir para as mensagens novas"></button><input id="mpChatInput" maxlength="160" placeholder="Conversar (Enter)" aria-label="Conversar">';
  const duelBanner = document.createElement('div'); duelBanner.id = 'mpDuelBanner'; duelBanner.style.display = 'none';
  document.body.append(panel, chat, duelBanner);

  const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const num = (v, fallback = 0) => Number.isFinite(+v) ? +v : fallback;
  const clampNum = (v, a, b) => Math.max(a, Math.min(b, v));
  const clone = v => { try { return JSON.parse(JSON.stringify(v)); } catch { return null; } };
  const requestId = prefix => prefix + '-' + Date.now().toString(36) + '-' + Math.random().toString(16).slice(2, 10);
  const isOnline = () => !!(ws && ws.readyState === 1 && myId && game);
  const isConnecting = () => !!(game && serverMode && joinedFor === game.player && !myId && !authFailed);
  const hasCap = name => capabilities.has(name);
  function toastSafe(message, ms = 3600) {
    const text = String(message || '').trim(); if (!text) return;
    const now = Date.now();
    if (text === lastToastKey && now - lastToastAt < 2500) return;
    lastToastKey = text; lastToastAt = now;
    if (typeof toast === 'function') toast(text, ms);
  }
  // Chat: historico rolavel de verdade. Quem esta lendo acima nao e puxado
  // para baixo por mensagem nova; so volta ao fim pelo indicador ou ao
  // enviar a propria mensagem. Perto do fim, acompanha automaticamente.
  const CHAT_LIMIT = 50; // teto do historico: ao bater 50, apaga as antigas
  const chatLogEl = () => document.getElementById('mpChatLog');
  function chatNearBottom(log) { return !log || log.scrollHeight - log.scrollTop - log.clientHeight <= 48; }
  function updateChatNewIndicator() {
    const btn = document.getElementById('mpChatNew'); if (!btn) return;
    btn.style.display = chatUnread > 0 ? 'block' : 'none';
    btn.textContent = '↓ ' + chatUnread + (chatUnread === 1 ? ' nova mensagem' : ' novas mensagens');
  }
  function scrollChatToBottom() {
    const log = chatLogEl(); if (!log) return;
    chatUnread = 0; updateChatNewIndicator();
    log.scrollTop = log.scrollHeight;
  }
  function scheduleChatFade() {
    const log = chatLogEl(); if (!log) return;
    clearTimeout(chatFadeTimer);
    // Lendo historico (longe do fim) ou com mouse/foco no chat: nao some.
    if (!chatNearBottom(log) || chat.matches(':hover') || chat.contains(document.activeElement)) return;
    chatFadeTimer = setTimeout(() => { if (chatNearBottom(log)) log.classList.remove('show'); }, 7000);
  }
  function logChat(name, text, opts = {}) {
    const log = chatLogEl(); if (!log) return;
    const stick = !!opts.forceBottom || chatNearBottom(log);
    let keptTop = log.scrollTop;
    const div = document.createElement('div'); div.innerHTML = '<b>' + esc(name) + ':</b> ' + esc(text);
    log.appendChild(div);
    while (log.children.length > CHAT_LIMIT) {
      // offsetHeight forca layout: so le quando vai compensar o scroll
      // de quem esta lendo acima (replay do welcome nao paga 50 layouts).
      if (!stick) keptTop = Math.max(0, keptTop - (log.firstChild.offsetHeight || 0));
      log.firstChild.remove();
    }
    if (opts.batch) return; // replay: quem chama rola/mostra uma vez no fim
    if (stick) scrollChatToBottom();
    else { log.scrollTop = keptTop; chatUnread++; updateChatNewIndicator(); }
    log.classList.add('show'); scheduleChatFade();
  }
  (function initChatScroll() {
    const log = chatLogEl(), btn = document.getElementById('mpChatNew');
    if (!log) return;
    log.addEventListener('scroll', () => {
      log.classList.add('show');
      if (chatNearBottom(log)) { chatUnread = 0; updateChatNewIndicator(); }
      scheduleChatFade();
    }, { passive: true });
    // Roda/toque sobre o historico rola o chat, nao o jogo atras dele.
    log.addEventListener('wheel', e => e.stopPropagation(), { passive: true });
    log.addEventListener('touchmove', e => e.stopPropagation(), { passive: true });
    chat.addEventListener('mouseenter', () => { log.classList.add('show'); clearTimeout(chatFadeTimer); });
    chat.addEventListener('mouseleave', scheduleChatFade);
    chat.addEventListener('focusin', () => { log.classList.add('show'); clearTimeout(chatFadeTimer); });
    chat.addEventListener('focusout', scheduleChatFade);
    if (btn) btn.addEventListener('click', () => { scrollChatToBottom(); log.classList.add('show'); });
  })();
  function logSystem(text) { logChat('Sistema', text); }
  function send(msg) {
    if (!ws || ws.readyState !== 1) return false;
    try { ws.send(JSON.stringify(msg)); return true; } catch { return false; }
  }
  function sendGuarded(msg, label) {
    if (Date.now() < rateLimitedUntil) { toastSafe('Servidor pediu uma pausa por excesso de pedidos. Tente de novo em instantes.'); return false; }
    if (!send(msg)) { toastSafe('Sem conexão com o servidor agora. ' + (label || 'Nada foi alterado.')); return false; }
    return true;
  }
  async function api(path, options = {}, token = serverToken) {
    const headers = { 'content-type': 'application/json', ...(options.headers || {}) };
    if (token) headers.authorization = 'Bearer ' + token;
    const res = await fetch(path, { ...options, headers });
    let data = {}; try { data = await res.json(); } catch {}
    return { status: res.status, data };
  }

  let wakeTimer = null, wakeStartedAt = 0;
  function showWakeLoading() {
    if (document.getElementById('mpWake')) return;
    wakeStartedAt = Date.now();
    const box = document.createElement('div'); box.id = 'mpWake';
    box.setAttribute('role','status');
    box.style.cssText = 'position:fixed;left:50%;bottom:18px;transform:translateX(-50%);z-index:9999;background:rgba(24,17,10,.96);border:1px solid #d9ad55;border-radius:999px;padding:9px 16px;color:#fff7d6;font:700 14px Georgia,serif;box-shadow:0 10px 28px rgba(0,0,0,.5);pointer-events:none';
    box.textContent = 'Acordando o servidor... sua conta continua salva.';
    document.body.appendChild(box);
  }
  function hideWakeLoading() {
    clearInterval(wakeTimer); wakeTimer = null;
    document.getElementById('mpWake')?.remove();
  }
  let probePromise = null;
  async function probeServer() {
    if (serverMode !== null) return serverMode;
    if (probePromise) return probePromise;
    probePromise = (async () => {
      const startedAt = Date.now();
      const wakeDelay = setTimeout(showWakeLoading, 2500);
      try {
        while (Date.now() - startedAt < 80000) {
          try {
            const controller = typeof AbortController !== 'undefined' ? new AbortController() : null;
            const timeout = controller ? setTimeout(() => controller.abort(), 20000) : null;
            const res = await fetch('/api/auth/status', { method: 'GET', signal: controller ? controller.signal : undefined });
            if (timeout) clearTimeout(timeout);
            let data = {}; try { data = await res.json(); } catch {}
            if (res.status === 200 && data.serverAccounts === true) {
              serverStorage = data.storage || null;
              if (data.protocol >= 2) { serverProtocol = data.protocol; capabilities.add('authoritative'); }
              syncStatus = data.persistent ? 'Conta salva no banco externo' : 'Conta salva neste servidor';
              serverMode = true;
              return true;
            }
            if (res.status === 404) { serverMode = false; return false; }
          } catch { /* servidor acordando ou rede oscilando: tenta de novo */ }
          await new Promise(r => setTimeout(r, 3000));
        }
        serverMode = false;
        return false;
      } finally {
        clearTimeout(wakeDelay);
        hideWakeLoading();
        probePromise = null;
      }
    })();
    return probePromise;
  }
  function parseStored(key) { try { return JSON.parse(localStorage.getItem(key)); } catch { return null; } }
  const LOOT_ACK_KEY = 'wohg-loot-acks-v1';
  function lootAcks(userId) {
    const user = userId ? { id: userId } : currentAuthUser();
    if (!user) return [];
    const list = parseStored(LOOT_ACK_KEY + ':' + user.id);
    return Array.isArray(list) ? list.filter(v => typeof v === 'string').slice(-1000) : [];
  }
  function recordLootAck(id) {
    if (!id) return;
    const user = currentAuthUser(); if (!user) return;
    const list = lootAcks(user.id);
    if (!list.includes(id)) list.push(id);
    try { localStorage.setItem(LOOT_ACK_KEY + ':' + user.id, JSON.stringify(list.slice(-1000))); } catch {}
  }
  function refreshInventoryPanels() {
    try {
      const inv = document.getElementById('inventoryPanel');
      if (inv && !inv.classList.contains('hidden') && typeof renderInventory === 'function') renderInventory();
      const service = document.getElementById('servicePanel');
      if (service && !service.classList.contains('hidden') && game?.serviceId && typeof renderService === 'function') renderService(game.serviceId);
    } catch {}
  }
  function snapshotProfile(userId) {
    const suffix = userId ? ':' + userId : '';
    const characters = parseStored(CHARACTERS_KEY + suffix);
    return {
      characters: Array.isArray(characters) ? [characters[0] || null, characters[1] || null, characters[2] || null, ...(characters[3]?.reviveExtra ? [characters[3]] : [])] : [null, null, null],
      chest: parseStored(CHEST_KEY + suffix), market: parseStored(MARKET_KEY + suffix),
      guild: parseStored(GUILD_KEY + suffix), account: parseStored(ACCOUNT_KEY + suffix),
      memorial: parseStored(MEMORIAL_KEY + suffix) || [],
      __deletedSlots: [...pendingDeletedSlots], __deletedCharacters: [...pendingDeletedCharacters],
      __lootAcks: lootAcks(userId),
    };
  }
  function profileHasData(profile) {
    return !!(profile && ((profile.characters || []).some(Boolean) || (profile.chest && profile.chest.items && profile.chest.items.length) ||
      (profile.market && profile.market.listings && profile.market.listings.some(l => l && !l.simulated)) || profile.guild ||
      (profile.memorial && profile.memorial.length)));
  }
  function applyServerProfile(profile) {
    const user = currentAuthUser(); if (!user || !profile) return;
    const set = (base, value) => {
      const key = base + ':' + user.id;
      try { if (value === null || value === undefined) localStorage.removeItem(key); else localStorage.setItem(key, JSON.stringify(value)); } catch {}
    };
    set(CHARACTERS_KEY, Array.isArray(profile.characters) ? [...profile.characters.slice(0, 3), ...(profile.characters[3]?.reviveExtra ? [profile.characters[3]] : [])] : [null, null, null]);
    set(CHEST_KEY, profile.chest || null); set(MARKET_KEY, profile.market || null);
    set(GUILD_KEY, profile.guild || null); set(ACCOUNT_KEY, profile.account || null);
    set(MEMORIAL_KEY, Array.isArray(profile.memorial) ? profile.memorial : []);
    try { localStorage.removeItem(SAVE_KEY + ':' + user.id); } catch {}
  }
  function mirrorServerSession(user) {
    const store = loadAuthStore();
    store.users[user.login.toLowerCase()] = { id: user.id, login: user.login, salt: 'server', hash: 'server-account', algo: 'server-scrypt', createdAt: Date.now() };
    store.sessionUserId = user.id;
    saveAuthStore(store);
  }
  // Merge monotonico: perfil do servidor nunca apaga progresso local ainda
  // nao salvo, e progresso local velho nunca apaga o do servidor.
  function mergeProfilesMonotonic(local, server) {
    if (!server) return local; if (!local) return server;
    const totalXp = c => { let t = c.xp || 0; for (let l = 1; l < (c.level || 1); l++) t += Math.round(2000 * Math.pow(l, 1.35)); return t; };
    const out = clone(server);
    out.characters = [0, 1, 2, 3].map(slot => {
      const lc = (local.characters || [])[slot], sc = (server.characters || [])[slot];
      if (pendingDeletedSlots.has(slot)) return null;
      if (!sc) {
        const dead = (server.memorial || []).some(m => m && lc && m.createdAt && m.createdAt === lc.createdAt);
        if (slot === 3 && !lc?.reviveExtra) return null; // slot extra so revive admin, nunca criacao normal
        return dead ? null : (lc || null);
      }
      if (!lc) return sc;
      if (lc.createdAt !== sc.createdAt) return sc;
      const merged = clone(sc);
      if (totalXp(lc) > totalXp(sc)) { merged.level = lc.level; merged.xp = lc.xp; merged.xpCurveVersion = lc.xpCurveVersion || merged.xpCurveVersion; }
      merged.kills = Math.max(lc.kills || 0, sc.kills || 0);
      merged.stats = { ...(sc.stats || {}) }; for (const k of ['elites','bossKills','rareItems','drops']) merged.stats[k] = Math.max(lc.stats?.[k] || 0, sc.stats?.[k] || 0);
      merged.potHp = Math.max(lc.potHp || 0, sc.potHp || 0);
      merged.potMp = Math.max(lc.potMp || 0, sc.potMp || 0);
      // atributos: soma maior vence (pontos gastos nao somem)
      const sum = c => Object.values(c.attrs || {}).reduce((a, b) => a + (b || 0), 0);
      if (sum(lc) > sum(sc)) merged.attrs = clone(lc.attrs);
      merged.inventory = clone(sc.inventory || []);
      merged.equipment = { ...(lc.equipment || {}), ...(sc.equipment || {}) };
      return merged;
    });
    out.chest = { items: clone(server.chest?.items || []), capacity: Math.max(server.chest?.capacity || 20, local.chest?.capacity || 20) };
    // Dedupe global: mesmo item nao fica na mochila e no bau/equipado ao
    // mesmo tempo. Stack soma por tipo com teto no maior total conhecido,
    // nunca uniao de ids que duplica gema/material ao trocar de pilha.
    const keyOf = item => item.kind === 'gem' ? `gem:${item.gem}:${item.gemLevel}` : `${item.kind}:${item.name}`;
    const collect = profile => {
      const rows = [];
      (profile.characters || []).forEach((c, slot) => {
        if (!c) return;
        (c.inventory || []).forEach(item => rows.push({ item, slot, where: 'inventory' }));
        Object.entries(c.equipment || {}).forEach(([equipSlot, item]) => item && rows.push({ item, slot, where: 'equipment', equipSlot }));
      });
      (profile.chest?.items || []).forEach(item => rows.push({ item, slot: null, where: 'chest' }));
      return rows;
    };
    const serverRows = collect(server), localRows = collect(local);
    const serverIds = new Set(serverRows.map(r => r.item?.id).filter(Boolean));
    const stackTotals = profile => {
      const totals = {};
      for (const { item } of collect(profile)) if (item?.stackable) totals[keyOf(item)] = (totals[keyOf(item)] || 0) + (item.count || 1);
      return totals;
    };
    const serverStacks = stackTotals(server), localStacks = stackTotals(local);
    const mergedStackQty = {};
    for (const row of serverRows) if (row.item?.stackable) mergedStackQty[keyOf(row.item)] = (mergedStackQty[keyOf(row.item)] || 0) + (row.item.count || 1);
    for (const row of localRows) {
      const item = row.item; if (!item || !item.id) continue;
      if (item.stackable) {
        const key = keyOf(item);
        const targetTotal = Math.max(serverStacks[key] || 0, localStacks[key] || 0);
        let missing = targetTotal - (mergedStackQty[key] || 0);
        if (missing <= 0) continue;
        const lists = [];
        if (row.slot !== null && out.characters[row.slot]) lists.push(out.characters[row.slot].inventory);
        lists.push(out.chest.items);
        for (const list of lists) for (const ex of list) {
          if (!missing) break;
          if (ex.stackable && keyOf(ex) === key && (ex.count || 1) < 100) {
            const add = Math.min(100 - (ex.count || 1), missing);
            ex.count = (ex.count || 1) + add; missing -= add; mergedStackQty[key] += add;
          }
        }
        while (missing > 0) {
          const chunk = Math.min(100, missing);
          const copy = { ...clone(item), count: chunk };
          if (row.slot !== null && out.characters[row.slot] && out.characters[row.slot].inventory.length < 40) out.characters[row.slot].inventory.push(copy);
          else out.chest.items.push(copy);
          mergedStackQty[key] += chunk; missing -= chunk;
        }
      } else if (!serverIds.has(item.id)) {
        if (row.where === 'equipment' && row.slot !== null && out.characters[row.slot] && !out.characters[row.slot].equipment[row.equipSlot])
          out.characters[row.slot].equipment[row.equipSlot] = clone(item);
        else if (row.slot !== null && out.characters[row.slot]) out.characters[row.slot].inventory.push(clone(item));
        else out.chest.items.push(clone(item));
        serverIds.add(item.id);
      }
    }
    if (!out.characters[3]) out.characters.length = 3;
    out.__deletedSlots = [...pendingDeletedSlots]; out.__deletedCharacters = [...pendingDeletedCharacters];
    out.__lootAcks = [...new Set([...(local.__lootAcks || []), ...lootAcks()])].slice(-1000);
    return out;
  }
  function applyAuthoritativeProfile(profile) {
    if (!profile) return;
    const user = currentAuthUser(); if (!user) return;
    if (game && typeof saveGame === 'function') saveGame(true); // memoria entra no snapshot antes do merge
    const merged = mergeProfilesMonotonic(snapshotProfile(user.id), profile);
    applyServerProfile(merged);
    if (game && game.player) {
      const slot = Number.isInteger(game.player.slotIndex) ? game.player.slotIndex : 0;
      const saved = (merged.characters || [])[slot];
      if (saved && saved.name === game.player.name) {
        const keep = { x: game.player.x, y: game.player.y, hp: game.player.hp, mana: game.player.mana };
        Object.assign(game.player, clone(saved), keep);
      }
      if (merged.chest) { game.chest = merged.chest.items || []; game.chestCapacity = merged.chest.capacity || 20; }
      if (merged.guild !== undefined) game.guild = merged.guild;
      if (merged.market) game.market = merged.market;
      if (merged.account) game.account = merged.account;
      if (typeof saveGame === 'function') saveGame(true);
      if (typeof updateHud === 'function') updateHud();
      refreshInventoryPanels();
    }
  }
  let syncInFlight = null, syncDirty = false;
  async function syncProfileNow(token = serverToken, keepalive = false, explicitSnapshot = null, explicitUserId = null) {
    if (syncInFlight && !explicitSnapshot) { syncDirty = true; return syncInFlight; }
    const run = syncProfileOnce(token, keepalive, explicitSnapshot, explicitUserId);
    if (!explicitSnapshot) {
      syncInFlight = run;
      try { return await run; } finally {
        syncInFlight = null;
        if (syncDirty) { syncDirty = false; queueProfileSync(true); }
      }
    }
    return run;
  }
  async function syncProfileOnce(token = serverToken, keepalive = false, explicitSnapshot = null, explicitUserId = null) {
    if (sessionReplacedFlag && !explicitSnapshot) return false;
    if (!token || !(await probeServer())) return false;
    const user = explicitUserId ? { id: explicitUserId } : currentAuthUser(); if (!user) return false;
    syncStatus = 'Salvando conta no servidor...'; renderPanel();
    try {
      const { status, data } = await api('/api/profile', {
        method: 'PUT', keepalive,
        body: JSON.stringify({ profile: explicitSnapshot || snapshotProfile(user.id), baseRevision: serverRevision }),
      }, token);
      if (status === 200 && data.ok) {
        serverRevision = data.revision; lastSyncAt = Date.now(); pendingDeletedSlots.clear(); pendingDeletedCharacters.length = 0;
        if (data.profile && Array.isArray(data.corrections) && data.corrections.length) {
          // Servidor autoritativo corrigiu o espelho local: adota a versão dele
          // para não ressuscitar item/nível removido no próximo salvamento.
          applyAuthoritativeProfile(data.profile);
        }
        syncStatus = serverStorage === 'external' ? 'Conta salva no banco externo' : 'Conta salva no servidor'; renderPanel(); return true;
      }
      if (status === 409 && data.profile) {
        // Conflito nao descarta nada: merge monotonico local+servidor e reenvia.
        serverRevision = data.revision;
        const merged = mergeProfilesMonotonic(explicitSnapshot || snapshotProfile(user.id), data.profile);
        applyServerProfile(merged);
        syncStatus = 'Conta mesclada com o servidor, salvando de novo...'; renderPanel();
        const retry = await api('/api/profile', { method: 'PUT', keepalive, body: JSON.stringify({ profile: merged, baseRevision: serverRevision }) }, token);
        if (retry.status === 200 && retry.data.ok) {
          serverRevision = retry.data.revision; lastSyncAt = Date.now(); pendingDeletedSlots.clear(); pendingDeletedCharacters.length = 0;
          if (retry.data.profile) applyAuthoritativeProfile(retry.data.profile);
          syncStatus = serverStorage === 'external' ? 'Conta salva no banco externo' : 'Conta salva no servidor'; renderPanel(); return true;
        }
        if (retry.data && retry.data.profile) { serverRevision = retry.data.revision; applyAuthoritativeProfile(retry.data.profile); }
        syncStatus = 'Conta recarregada do servidor'; renderPanel(); return false;
      }
      syncStatus = 'Falha ao salvar no servidor'; renderPanel(); return false;
    } catch { syncStatus = 'Servidor sem resposta para salvar'; renderPanel(); return false; }
  }
  function queueProfileSync(immediate = false) {
    if (!serverToken || sessionReplacedFlag) return; // aba substituida nao sincroniza perfil solo
    if (immediate) { clearTimeout(syncTimer); syncProfileNow(); return; }
    clearTimeout(syncTimer);
    const wait = Math.max(900, 4000 - (Date.now() - lastSyncAt));
    syncTimer = setTimeout(() => syncProfileNow(), wait);
  }
  const originalCreateLocalAccount = createLocalAccount;
  const originalLoginLocalAccount = loginLocalAccount;
  const originalLogoutLocalAccount = logoutLocalAccount;
  async function serverAuth(mode, login, password, confirmPassword) {
    if (!(await probeServer())) {
      return mode === 'create' ? originalCreateLocalAccount(login, password, confirmPassword) : originalLoginLocalAccount(login, password);
    }
    const localUser = currentAuthUser();
    const sameLocal = localUser && localUser.login.toLowerCase() === String(login || '').trim().toLowerCase();
    const migration = sameLocal ? snapshotProfile(localUser.id) : (!localUser ? snapshotProfile(null) : null);
    let result;
    try {
      result = await api(mode === 'create' ? '/api/auth/register' : '/api/auth/login', {
        method: 'POST', body: JSON.stringify({ login, password, confirmPassword, remember: !document.getElementById('authRemember') || document.getElementById('authRemember').checked }),
      }, null);
    } catch { return { ok: false, reason: 'Servidor não respondeu. Confira se ele está rodando e tente de novo.' }; }
    if (!result.data.ok) return { ok: false, reason: result.data.reason || 'Login ou senha incorretos.' };
    serverToken = result.data.token; serverRevision = result.data.revision || 0;
    if (result.data.protocol >= 2) { serverProtocol = result.data.protocol; capabilities.add('authoritative'); }
    saveRememberedSession(serverToken, result.data.sessionExpiresAt, result.data.user?.login || login, !document.getElementById('authRemember') || document.getElementById('authRemember').checked);
    mirrorServerSession(result.data.user);
    let migrated = false;
    if (!profileHasData(result.data.profile) && profileHasData(migration)) {
      applyServerProfile(migration);
      migrated = await syncProfileNow();
    } else {
      applyServerProfile(mergeProfilesMonotonic(migration, result.data.profile));
      queueProfileSync(true);
    }
    syncStatus = serverStorage === 'external' ? 'Conta salva no banco externo' : 'Conta salva no servidor';
    return { ok: true, user: result.data.user, migrated, server: true };
  }
  createLocalAccount = (login, password, confirmPassword) => serverAuth('create', login, password, confirmPassword);
  loginLocalAccount = (login, password) => serverAuth('login', login, password);
  logoutLocalAccount = function () { pendingDeletedSlots.clear(); pendingDeletedCharacters.length = 0;
    const token = serverToken;
    const userBefore = currentAuthUser();
    const snapshotBefore = userBefore ? snapshotProfile(userBefore.id) : null;
    serverToken = null; authFailed = true; intentionalClose = true;
    clearTimeout(reconnectTimer);
    if (ws) { try { ws.close(); } catch {} ws = null; }
    myId = null; party = null; partyTarget = null; activeDuel = null; remotes.clear(); renderPanel();
    clearRememberedSession();
    if (token) syncProfileNow(token, false, snapshotBefore, userBefore?.id || null).finally(() => api('/api/auth/logout', { method: 'POST', body: '{}' }, token).catch(() => {}));
    return originalLogoutLocalAccount();
  };
  // Exclusao explicita de personagem: servidor so apaga slot marcado aqui.
  const pendingDeletedSlots = new Set();
  const pendingDeletedCharacters = [];
  if (typeof deleteCharacterSlot === 'function') {
    const originalDeleteCharacterSlot = deleteCharacterSlot;
    deleteCharacterSlot = function (index) {
      const before = (typeof loadCharacters === 'function' ? loadCharacters() : [])[index];
      pendingDeletedSlots.add(index);
      if (before) pendingDeletedCharacters.push({ slot: index, createdAt: before.createdAt });
      return originalDeleteCharacterSlot(index);
    };
  }
  const originalSaveCharacters = saveCharacters;
  saveCharacters = function (slots) { const r = originalSaveCharacters(slots); queueProfileSync(); return r; };
  const originalSaveChest = saveChest;
  saveChest = function () { const r = originalSaveChest(); queueProfileSync(); return r; };
  const originalSaveMarketData = saveMarketData;
  saveMarketData = function (market) { const r = originalSaveMarketData(market); queueProfileSync(); return r; };
  const originalSaveGuildData = saveGuildData;
  saveGuildData = function (guild) { const r = originalSaveGuildData(guild); queueProfileSync(); return r; };
  const originalSaveAccount = saveAccount;
  saveAccount = function (account) { const r = originalSaveAccount(account); queueProfileSync(); return r; };
  addEventListener('beforeunload', () => { const u = currentAuthUser(); if (serverToken && u) syncProfileNow(serverToken, true, snapshotProfile(u.id), u.id); });
  document.addEventListener('visibilitychange', () => { if (document.hidden) queueProfileSync(true); });
  const originalRenderAuth = renderAuth;
  renderAuth = function () {
    originalRenderAuth();
    if (!serverMode) return;
    const panelEl = document.getElementById('authPanel'); if (!panelEl) return;
    const walker = document.createTreeWalker(panelEl, NodeFilter.SHOW_TEXT);
    const replacements = [
      ['Conta local conectada', 'Conta conectada no servidor'],
      ['Personagens, baú, trocas e guild desta conta.', 'Personagens, baú, trocas e guild salvos no servidor.'],
      ['Conta local deste protótipo, salva neste navegador. Conta real do multiplayer exigirá servidor.', 'Conta salva no servidor de teste. Só entra com a senha certa desta conta.'],
      ['Achamos um salvamento antigo neste navegador. Ao criar sua conta, personagens, baú, anúncios e guild antigos passam para ela, sem apagar nada.', 'Se houver salvamento antigo neste navegador, ele passa para a conta do servidor ao criar ou entrar, sem apagar nada.'],
    ];
    let node;
    while ((node = walker.nextNode())) for (const [from, to] of replacements) node.nodeValue = node.nodeValue.replace(from, to);
    const loginInput = document.getElementById('authLogin');
    if (loginInput) {
      if (!loginInput.value && rememberedLogin) loginInput.value = rememberedLogin;
      if (!document.getElementById('authRemember')) {
        const label = document.createElement('label');
        label.style.cssText = 'display:flex;align-items:center;gap:10px;margin-top:14px;cursor:pointer;color:#f3d9a4;font-weight:700;min-height:44px';
        label.innerHTML = '<input id="authRemember" type="checkbox" checked style="width:22px;height:22px;accent-color:#d9ad55"> Lembrar login neste aparelho por 30 dias';
        const actions = panelEl.querySelector('.authActions');
        if (actions) panelEl.insertBefore(label, actions); else panelEl.appendChild(label);
      }
    } else if (rememberedInLocal && serverToken && !panelEl.querySelector('[data-remember-note]')) {
      const note = document.createElement('div');
      note.setAttribute('data-remember-note', '1');
      note.className = 'small';
      note.style.marginTop = '8px';
      note.textContent = 'Login lembrado neste aparelho. Ao sair da conta, ele é apagado.';
      panelEl.appendChild(note);
    }
  };
  (async () => {
    if (!(await probeServer())) return;
    if (!game) buildClassChoices();
    if (!serverToken) {
      // Espelho de conta do servidor sem token nao e login: pede entrada.
      const mirror = currentAuthUser();
      const store = loadAuthStore();
      const record = mirror && Object.values(store.users).find(u => u.id === mirror.id);
      if (record && record.algo === 'server-scrypt') { originalLogoutLocalAccount(); if (!game) buildClassChoices(); }
      return;
    }
    try {
      const { status, data } = await api('/api/auth/me', { method: 'GET' });
      if (status === 200 && data.ok) {
        serverRevision = data.revision || 0;
        if (data.protocol >= 2) { serverProtocol = data.protocol; capabilities.add('authoritative'); }
        saveRememberedSession(serverToken, data.sessionExpiresAt, data.user?.login, rememberedInLocal);
        mirrorServerSession(data.user);
        if (!game) { applyServerProfile(mergeProfilesMonotonic(snapshotProfile(data.user?.id || currentAuthUser()?.id), data.profile)); buildClassChoices(); }
        syncStatus = 'Conta salva no servidor';
      } else {
        serverToken = null; clearRememberedSession();
        originalLogoutLocalAccount(); if (!game) buildClassChoices();
      }
    } catch {}
  })();

  // ---------- Conta, escrow e recompensas sem duplicar ----------
  function accountState() {
    if (game && game.account) return game.account;
    return typeof loadAccount === 'function' ? loadAccount() : null;
  }
  function persistAccount(account) {
    if (!account) return;
    if (game) game.account = account;
    saveAccount(account);
  }
  function pendingMirror() {
    const account = accountState(); if (!account) return [];
    if (!Array.isArray(account.mpPendingOps)) account.mpPendingOps = [];
    return account.mpPendingOps;
  }
  function mirrorPending(op) {
    const list = pendingMirror();
    const entry = { requestId: op.requestId, kind: op.kind, escrow: clone(op.escrow), listingId: op.listingId || null,
      tradeId: op.tradeId || null, createdAt: op.createdAt, state: op.state || 'pending' };
    const idx = list.findIndex(o => o.requestId === op.requestId);
    if (idx >= 0) list[idx] = entry; else list.push(entry);
    persistAccount(accountState());
  }
  function unmirrorPending(requestId) {
    const account = accountState(); if (!account || !Array.isArray(account.mpPendingOps)) return;
    account.mpPendingOps = account.mpPendingOps.filter(o => o.requestId !== requestId);
    persistAccount(account);
  }
  function rewardAlreadyApplied(id) {
    if (!id) return false;
    if (appliedRewards.has(id)) return true;
    const account = accountState();
    return !!(account && Array.isArray(account.mpAppliedRewards) && account.mpAppliedRewards.includes(id));
  }
  function markRewardApplied(id) {
    if (!id) return;
    appliedRewards.add(id);
    const account = accountState(); if (!account) return;
    if (!Array.isArray(account.mpAppliedRewards)) account.mpAppliedRewards = [];
    if (!account.mpAppliedRewards.includes(id)) account.mpAppliedRewards.push(id);
    account.mpAppliedRewards = account.mpAppliedRewards.slice(-120);
    persistAccount(account);
  }
  function chestState() {
    if (game) return { items: game.chest, capacity: game.chestCapacity };
    const data = typeof loadChestData === 'function' ? loadChestData() : { items: [], capacity: 20 };
    return data;
  }
  function saveChestState(state) {
    if (game) { game.chest = state.items; game.chestCapacity = state.capacity; saveChest(); return; }
    try { localStorage.setItem(profileKey(CHEST_KEY), JSON.stringify({ items: state.items, capacity: state.capacity })); } catch {}
    queueProfileSync();
  }
  function giveItem(item) {
    if (!item) return false;
    const copy = clone(item); if (!copy) return false;
    if (typeof normalizeItem === 'function') normalizeItem(copy);
    if (game && typeof addToInventory === 'function' && addToInventory(game.player, copy)) return true;
    const chest = chestState();
    const added = typeof addStackToList === 'function' ? addStackToList(chest.items, copy, chest.capacity) : false;
    if (added) { saveChestState(chest); return true; }
    // Stack dividido mochila+bau, igual ao servidor: nao cabe inteiro em
    // nenhum dos dois mas cabe somando, entrega em vez de perder.
    if (game && copy.stackable && typeof addStackToList === 'function' && typeof stackKey === 'function') {
      const roomIn = (list, cap) => list.filter(i => stackKey(i) === stackKey(copy)).reduce((n, i) => n + Math.max(0, 100 - (i.count || 1)), 0) + Math.max(0, cap - list.length) * 100;
      const invRoom = roomIn(game.player.inventory, 40), chestRoom = roomIn(chest.items, chest.capacity), qty = copy.count || 1;
      if (invRoom > 0 && chestRoom > 0 && invRoom + chestRoom >= qty) {
        addStackToList(game.player.inventory, { ...copy, count: invRoom }, 40);
        addStackToList(chest.items, { ...copy, id: requestId('item'), count: qty - invRoom }, chest.capacity);
        saveChestState(chest);
        return true;
      }
    }
    return false;
  }
  function givePotions(kind, quantity) {
    const qty = Math.max(0, Math.floor(num(quantity)));
    if (!qty) return true;
    if (game && (kind === 'potHp' || kind === 'potMp')) { game.player[kind] = (game.player[kind] || 0) + qty; return true; }
    const item = typeof potionListingItem === 'function' ? potionListingItem(kind, qty)
      : { id: requestId('potion'), kind: kind === 'potHp' ? 'potion_hp' : 'potion_mp', name: kind === 'potHp' ? '🧪 Poção de HP' : '🔵 Poção de Mana', rarity: 'common', level: 1, count: qty, locked: false };
    return giveItem(item);
  }
  function giveBundle(bundle) {
    if (!bundle) return true;
    let ok = true;
    const items = bundle.items || (bundle.item ? [bundle.item] : []);
    for (const item of items) if (!giveItem(item)) ok = false;
    const potions = bundle.potions || null;
    if (potions) {
      if (Array.isArray(potions)) for (const p of potions) if (!givePotions(p.kind, p.quantity)) ok = false;
      else if (potions.kind) { if (!givePotions(potions.kind, potions.quantity)) ok = false; }
      else {
        if (potions.potHp && !givePotions('potHp', potions.potHp)) ok = false;
        if (potions.potMp && !givePotions('potMp', potions.potMp)) ok = false;
      }
    }
    if (bundle.potHp && !givePotions('potHp', bundle.potHp)) ok = false;
    if (bundle.potMp && !givePotions('potMp', bundle.potMp)) ok = false;
    if (game && typeof saveGame === 'function') saveGame(true);
    if (game && typeof updateHud === 'function') updateHud();
    refreshInventoryPanels();
    return ok;
  }
  function escrowEmpty(escrow) {
    return !escrow || (!(escrow.items || []).length && !escrow.potHp && !escrow.potMp);
  }
  function restoreEscrow(escrow) {
    if (escrowEmpty(escrow)) return true;
    const remaining = { items: [], potHp: 0, potMp: 0, sourceType: escrow.sourceType, quantity: escrow.quantity, payloadItem: escrow.payloadItem || null };
    for (const item of escrow.items || []) if (!giveItem(item)) remaining.items.push(item);
    if (escrow.potHp && !givePotions('potHp', escrow.potHp)) remaining.potHp = escrow.potHp;
    if (escrow.potMp && !givePotions('potMp', escrow.potMp)) remaining.potMp = escrow.potMp;
    if (game && typeof saveGame === 'function') saveGame();
    if (game && typeof updateHud === 'function') updateHud();
    const ok = escrowEmpty(remaining);
    if (!ok) {
      escrow.items = remaining.items; escrow.potHp = remaining.potHp; escrow.potMp = remaining.potMp;
      toastSafe('Mochila e baú cheios: item reservado aguardando espaço. Libere espaço que ele volta.', 6000);
    }
    return ok;
  }
  function removeEscrowAgain(escrow) {
    // Confirmacao tardia depois de timeout: so aplica o recebido se o pagamento sair de novo.
    if (escrowEmpty(escrow)) return true;
    if (!game) return false;
    const p = game.player;
    if ((p.potHp || 0) < (escrow.potHp || 0) || (p.potMp || 0) < (escrow.potMp || 0)) return false;
    const trial = clone(p.inventory) || [];
    for (const wanted of escrow.items || []) {
      let remaining = wanted.stackable ? (wanted.count || 1) : 1;
      const matches = trial.map((item, index) => ({ item, index })).filter(({ item }) =>
        item.id === wanted.id || (typeof stackKey === 'function' && stackKey(item) === stackKey(wanted)) ||
        (item.kind === wanted.kind && item.name === wanted.name));
      for (const { item } of matches) {
        if (remaining <= 0) break;
        const take = Math.min(remaining, item.stackable ? (item.count || 1) : 1);
        item.count = (item.count || 1) - take; remaining -= take;
      }
      if (remaining > 0) return false;
    }
    p.inventory = trial.filter(item => !item.stackable || (item.count || 0) > 0);
    p.potHp -= escrow.potHp || 0; p.potMp -= escrow.potMp || 0;
    if (typeof saveGame === 'function') saveGame();
    return true;
  }
  function takeInventoryEscrow(index, quantity) {
    if (!game) return null;
    const p = game.player, original = p.inventory[index];
    if (!original || (original.locked && original.kind !== 'visual_boss')) return null;
    const qty = clampNum(Math.floor(num(quantity, 1)), 1, 100);
    const available = original.stackable || original.kind === 'potion_hp' || original.kind === 'potion_mp' ? (original.count || 1) : 1;
    if (qty > available) return null;
    const item = clone(original); item.count = qty; item.locked = false;
    if ((original.stackable || original.kind === 'potion_hp' || original.kind === 'potion_mp') && (original.count || 1) > qty) original.count -= qty;
    else p.inventory.splice(index, 1);
    if (typeof saveGame === 'function') saveGame();
    return { items: [item], potHp: 0, potMp: 0, sourceType: 'item', quantity: qty };
  }
  function takePotionEscrow(kind, quantity) {
    if (!game || (kind !== 'potHp' && kind !== 'potMp')) return null;
    const qty = clampNum(Math.floor(num(quantity, 1)), 1, 100);
    if ((game.player[kind] || 0) < qty) return null;
    game.player[kind] -= qty;
    if (typeof saveGame === 'function') saveGame();
    const item = typeof potionListingItem === 'function' ? potionListingItem(kind, qty) : null;
    return { items: [], payloadItem: item, potHp: kind === 'potHp' ? qty : 0, potMp: kind === 'potMp' ? qty : 0, sourceType: kind, quantity: qty };
  }
  function takePaymentEscrow(payment) {
    if (!game || !payment) return null;
    if (payment.type === 'potion') {
      const escrow = takePotionEscrow(payment.kind, payment.quantity);
      if (escrow) { escrow.items = []; escrow.payloadItem = null; }
      return escrow;
    }
    const p = game.player, escrow = { items: [], potHp: 0, potMp: 0, sourceType: 'item', quantity: payment.quantity || 0 };
    const parts = [...(payment.parts || [])].sort((a, b) => b.index - a.index);
    for (const part of parts) {
      const item = p.inventory[part.index];
      if (!item || item.id !== part.id || item.locked) { restoreEscrow(escrow); return null; }
      const copy = clone(item); copy.count = part.quantity; copy.locked = false;
      escrow.items.push(copy);
      if (item.stackable && (item.count || 1) > part.quantity) item.count -= part.quantity;
      else p.inventory.splice(part.index, 1);
    }
    if (typeof saveGame === 'function') saveGame();
    return escrow;
  }
  function startPendingOp(op) {
    op.createdAt = op.createdAt || Date.now();
    op.state = op.state || 'pending';
    pendingOps.set(op.requestId, op);
    if (op.escrow && !escrowEmpty(op.escrow)) mirrorPending(op);
    const timeoutMs = op.timeoutMs || 12000;
    clearTimeout(op.timer);
    op.timer = setTimeout(() => expirePendingOp(op.requestId), timeoutMs);
    renderPanel();
    return op;
  }
  function finishPendingOp(requestId) {
    const op = pendingOps.get(requestId);
    if (op) clearTimeout(op.timer);
    pendingOps.delete(requestId);
    unmirrorPending(requestId);
    return op || null;
  }
  function expirePendingOp(requestId) {
    const op = pendingOps.get(requestId); if (!op) return;
    pendingOps.delete(requestId);
    if (op.state === 'restored') { unmirrorPending(requestId); renderPanel(); return; }
    if (op.escrow && !escrowEmpty(op.escrow)) {
      // Guarda registro de confirmacao tardia, mas devolve o item para nao travar o jogador.
      if (!restoreEscrow(op.escrow)) {
        op.state = 'restoreFailed'; mirrorPending(op); pendingOps.set(requestId, op);
        op.timer = setTimeout(() => expirePendingOp(requestId), 15000);
        renderPanel(); return;
      }
      op.state = 'restored'; mirrorPending(op);
      toastSafe('Servidor não confirmou a tempo. Item devolvido, nada foi trocado.', 5200);
    } else {
      unmirrorPending(requestId);
      if (op.timeoutMessage) toastSafe(op.timeoutMessage, 5200);
    }
    if (op.onExpire) op.onExpire();
    renderPanel();
  }
  function rejectPendingOp(requestId, message) {
    const op = pendingOps.get(requestId);
    if (!op) { if (message) toastSafe(message); return; }
    finishPendingOp(requestId);
    if (op.escrow && !escrowEmpty(op.escrow) && op.state !== 'restored' && !restoreEscrow(op.escrow)) {
      op.state = 'restoreFailed'; mirrorPending(op); pendingOps.set(requestId, op);
      op.timer = setTimeout(() => expirePendingOp(requestId), 15000);
    }
    // onReject retornando true = ja tratou (ex.: E tentou o proximo drop):
    // nao mostra o toast da recusa intermediaria.
    const handled = op.onReject ? op.onReject(message) : false;
    if (!handled) toastSafe(message || 'Servidor recusou o pedido. Nada foi alterado.');
    renderPanel();
  }
  function findPendingOp(predicate) {
    for (const op of pendingOps.values()) if (predicate(op)) return op;
    const account = accountState();
    const mirrored = account && Array.isArray(account.mpPendingOps) ? account.mpPendingOps.find(predicate) : null;
    if (mirrored) {
      const op = { ...mirrored, recovered: true };
      pendingOps.set(op.requestId, op);
      return op;
    }
    return null;
  }
  function recoverPendingOps() {
    const account = accountState();
    if (!account || !Array.isArray(account.mpPendingOps)) return;
    for (const entry of [...account.mpPendingOps]) {
      if (pendingOps.has(entry.requestId)) continue;
      const op = { ...entry, timeoutMs: entry.state === 'restored' ? 600000 : 15000, timeoutMessage: 'Pedido antigo sem confirmação do servidor foi encerrado.' };
      startPendingOp(op);
    }
  }
  function itemLabel(item, quantity) {
    if (!item) return 'item';
    const qty = quantity || item.count || 1;
    return (qty > 1 ? qty + 'x ' : '') + String(item.name || item.kind || 'item').replace(/^[^\wÀ-ÿ]+/, '');
  }
  function wantLabel(want) {
    if (!want) return 'troca combinada';
    if (typeof tradeWantText === 'function') { try { return tradeWantText(want); } catch {} }
    return (want.quantity || 1) + 'x ' + (want.label || want.id || 'item');
  }
  function applyDropToGround(drop, fallbackX, fallbackY, opts = {}) {
    if (!game || !drop) return;
    const entry = clone(drop) || {};
    entry.type = entry.type || (entry.item ? 'item' : entry.kind);
    if (entry.kind === 'potHp' || entry.kind === 'potion_hp') entry.type = 'potHp';
    if (entry.kind === 'potMp' || entry.kind === 'potion_mp') entry.type = 'potMp';
    entry.x = num(entry.x, fallbackX); entry.y = num(entry.y, fallbackY);
    entry.bornAt = entry.bornAt || Date.now();
    entry.reservedUntil = entry.reservedUntil || (Date.now() + 30000);
    entry.label = entry.label || (entry.type === 'potHp' ? 'Poção de HP' : entry.type === 'potMp' ? 'Poção de Mana' : itemLabel(entry.item));
    entry.icon = entry.icon || (entry.type === 'potHp' ? '🧪' : entry.type === 'potMp' ? '🔵' : '🎒');
    entry.serverDrop = true;
    if (entry.dropId && game.drops.some(d => d.dropId === entry.dropId)) return;
    game.drops.push(entry);
    if (opts.toast !== false) toastSafe('Drop registrado pelo servidor: ' + entry.label + '. Pegue com E.', 5200);
  }
  function applyReward(reward, context = {}) {
    if (!reward || !game) return false;
    if (reward.recipientId && myId && reward.recipientId !== myId && reward.forMe !== true) return false;
    const rewardId = reward.rewardId || reward.id || context.rewardId || null;
    if (rewardId && rewardAlreadyApplied(rewardId)) return false;
    let xp = Math.max(0, num(reward.xp));
    if (reward.partyXp && (reward.partyXpEligible !== false) && (context.partyEligible || reward.partyXpEligible === true)) xp += Math.max(0, num(reward.partyXp));
    if (xp > 0 && typeof gainXp === 'function') gainXp(xp);
    if (reward.drop) applyDropToGround(reward.drop, context.x ?? game.player.x, context.y ?? game.player.y);
    if (Array.isArray(reward.drops)) for (const drop of reward.drops) applyDropToGround(drop, context.x ?? game.player.x, context.y ?? game.player.y);
    let delivered = true;
    if (reward.items || reward.item || reward.potions || reward.potHp || reward.potMp) {
      delivered = giveBundle(reward);
      if (!delivered) toastSafe('Recompensa recebida, mas mochila e baú estão cheios. Libere espaço.', 6000);
    }
    if (reward.visualItem) {
      if (giveItem(reward.visualItem)) toastSafe('🏆 Item visual exclusivo da primeira derrota guardado.', 7000);
      else delivered = false;
    }
    if (reward.bossChest) applyBossChest(reward.bossChest);
    if (reward.contribution) applyContribution(reward.contribution);
    if (rewardId && delivered) markRewardApplied(rewardId);
    if (typeof saveGame === 'function') saveGame(true);
    if (typeof updateHud === 'function') updateHud();
    refreshInventoryPanels();
    return delivered;
  }
  function applyContribution(contribution) {
    if (!contribution) return;
    bossContribution = {
      minePct: num(contribution.minePct ?? contribution.myPct ?? contribution.pct),
      partyPct: num(contribution.partyPct),
      eligible: contribution.eligible !== false,
      damage: num(contribution.damage),
    };
    renderPanel();
  }
  function applyBossChest(chest) {
    if (!chest) return;
    bossChest = {
      chestId: chest.chestId || chest.id || null,
      eligible: chest.eligible !== false,
      claimed: !!chest.claimed,
      contributionPct: num(chest.contributionPct ?? chest.partyPct ?? bossContribution?.partyPct),
      myContributionPct: num(chest.myContributionPct ?? chest.minePct ?? bossContribution?.minePct),
      items: chest.items || (chest.item ? [chest.item] : []),
      label: chest.label || 'Baú do Chefe',
    };
    if (bossChest.eligible && !bossChest.claimed) toastSafe('🏆 Baú do Chefe liberado para você. Abra no painel Online.', 7000);
    else if (!bossChest.eligible) toastSafe('Baú do Chefe: party com ' + bossChest.contributionPct.toFixed(1) + '% de 5% mínimos.', 5200);
    renderPanel();
  }

  // ---------- Guild real ----------
  function normalizeServerGuild(raw) {
    if (!raw) return null;
    const members = (raw.members || []).map(m => ({
      name: String(m.name || 'Sem nome'), classId: m.classId || 'warrior', level: clampNum(Math.round(num(m.level, 1)), 1, 999),
      role: String(m.role || 'Membro'), online: !!m.online, playerId: m.playerId || m.id || null,
      accountId: m.accountId || null, simulated: false,
    }));
    const leader = members.find(m => /líder|lider|leader/i.test(m.role));
    return {
      id: raw.id || raw.guildId || null, name: String(raw.name || 'Guild').slice(0, 24),
      emblem: raw.emblem || 'shield', leaderName: raw.leaderName || leader?.name || '',
      leaderId: raw.leaderId || leader?.playerId || null, members,
      createdAt: raw.createdAt || Date.now(), server: true,
      myRole: raw.myRole || members.find(m => m.playerId === myId || (game && m.name === game.player.name))?.role || null,
      permissions: raw.permissions || {},
    };
  }
  function applyGuildState(raw, explicit = true) {
    capabilities.add('guild');
    serverGuildKnown = true;
    guildState = normalizeServerGuild(raw);
    if (game) {
      // Resumo do servidor manda no espelho local. Offline nao apaga: so chega aqui com mensagem do servidor.
      game.guild = guildState ? clone(guildState) : null;
      saveGuildData(game.guild);
    } else if (explicit) {
      saveGuildData(guildState ? clone(guildState) : null);
    }
    renderPanel();
  }
  function guildPermissions() {
    const g = guildState || (game && game.guild && game.guild.server ? game.guild : null);
    if (!g) return {};
    const role = String(g.myRole || '');
    const leader = /líder|lider|leader/i.test(role) || (myId && g.leaderId === myId);
    const officer = leader || /oficial|officer/i.test(role);
    const p = g.permissions || {};
    return {
      invite: p.canInvite ?? officer, kick: p.canKick ?? officer,
      promote: p.canPromote ?? leader, demote: p.canDemote ?? leader,
      transfer: p.canTransfer ?? leader, dissolve: p.canDissolve ?? leader,
      leave: p.canLeave ?? true, leader, officer,
    };
  }
  function guildAction(type, payload, timeoutMessage) {
    if (!isOnline()) { toastSafe('Guild real precisa de conexão com o servidor. Nada foi alterado.'); return false; }
    const req = requestId('guild');
    const op = startPendingOp({ requestId: req, kind: type, timeoutMs: type === 'guildInvite' || type === 'guildRespond' ? 35000 : 9000,
      timeoutMessage: timeoutMessage || 'Servidor não confirmou a ação de guild. Nada foi alterado localmente.' });
    if (!sendGuarded({ type, requestId: req, ...payload })) { finishPendingOp(req); return false; }
    return op;
  }
  function createServerGuild(name, emblem) {
    const clean = String(name || '').replace(/[<>]/g, '').trim().slice(0, 24);
    if (clean.length < 3) { toastSafe('Nome da guild precisa de 3 a 24 letras.'); return; }
    guildAction('guildCreate', { name: clean, emblem: emblem || 'shield' },
      'Servidor ainda não confirmou a criação da guild. Nenhuma guild local foi criada.');
  }
  function inviteToGuild(targetId, targetName) {
    guildAction('guildInvite', { targetId: targetId || null, targetAccountId: remotes.get(targetId)?.accountId || null, targetName: targetName || null },
      'Servidor não confirmou o convite de guild.');
  }

  // ---------- Mercado real, item por item, sem moeda ----------
  function normalizeServerListing(raw) {
    if (!raw || !raw.item) return null;
    const listing = clone(raw);
    listing.id = String(raw.id || raw.listingId || requestId('listing'));
    listing.ownerName = String(raw.ownerName || raw.sellerName || 'Player');
    listing.ownerId = raw.ownerId || raw.accountId || raw.sellerAccountId || null;
    listing.simulated = false;
    listing.serverListing = true;
    listing.mine = raw.mine === true || raw.isMine === true ||
      (!!myAccountId && listing.ownerId === myAccountId) ||
      (!!game && !!game.account && listing.ownerId === game.account.ownerId);
    listing.sourceType = ['potHp', 'potMp'].includes(raw.sourceType) ? raw.sourceType : 'item';
    listing.quantity = clampNum(Math.floor(num(raw.quantity, raw.item.count || 1)), 1, 100);
    listing.want = typeof normalizeTradeWant === 'function' ? normalizeTradeWant(raw.want) : raw.want;
    listing.item = clone(raw.item); listing.item.count = listing.quantity; listing.item.locked = false;
    if (typeof normalizeItem === 'function') normalizeItem(listing.item);
    listing.createdAt = raw.createdAt || Date.now();
    delete listing.price;
    return listing;
  }
  function applyMarketState(rawListings) {
    capabilities.add('market');
    serverMarketKnown = true;
    marketListings = (rawListings || []).map(normalizeServerListing).filter(Boolean);
    if (game && game.market) {
      const serverIds = new Set(marketListings.map(l => l.id));
      const keptLocal = (game.market.listings || []).filter(l => l.simulated || l.pending || (!l.serverListing && !serverIds.has(l.id)));
      game.market.listings = [...marketListings, ...keptLocal];
      saveMarketData(game.market);
      if (typeof renderService === 'function' && game.serviceId === 'vendor' &&
          !document.getElementById('servicePanel')?.classList.contains('hidden')) renderService('vendor');
    }
    renderPanel();
  }
  function currentListings() {
    if (serverMarketKnown) return marketListings;
    if (game && game.market) return (game.market.listings || []).filter(l => !l.simulated);
    return [];
  }
  function createServerListing(escrow, want) {
    if (!escrow) { toastSafe('Item ou poções insuficientes, ou item travado.'); return false; }
    const req = requestId('market');
    const item = escrow.payloadItem || escrow.items[0] || null;
    const op = startPendingOp({ requestId: req, kind: 'marketCreate', escrow, timeoutMs: 14000 });
    const sent = sendGuarded({ type: 'marketCreate', requestId: req, sourceType: escrow.sourceType,
      quantity: escrow.quantity, item, itemId: item?.id || null, slotIndex: game?.player.slotIndex ?? null, want }, 'Anúncio não enviado.');
    if (!sent) { finishPendingOp(req); restoreEscrow(escrow); return false; }
    toastSafe('Anúncio enviado. Item reservado até o servidor confirmar.');
    if (game && typeof updateHud === 'function') updateHud();
    return op;
  }
  function cancelServerListing(listing) {
    if (!listing) return;
    if (isOnline() && !serverMarketKnown && !listing.simulated) {
      send({ type: 'marketSync' });
      toastSafe('Sincronizando mercado com o servidor antes de cancelar, para não duplicar item.');
      return;
    }
    if (!listing.serverListing) {
      // Anuncio local antigo, fora do servidor: devolver localmente e nao fingir que era real.
      if (game && typeof cancelMarketListing === 'function') {
        const result = cancelMarketListing(game.player, game.market, listing.id, game.account.ownerId);
        toastSafe(result.ok ? 'Anúncio local retirado e item devolvido.' : 'Não deu para retirar: ' + result.reason + '.');
        saveMarketData(game.market);
        if (typeof renderService === 'function' && game.serviceId === 'vendor') renderService('vendor');
      }
      renderPanel(); return;
    }
    const req = requestId('market-cancel');
    startPendingOp({ requestId: req, kind: 'marketCancel', listingId: listing.id, timeoutMs: 12000,
      timeoutMessage: 'Servidor não confirmou o cancelamento. Anúncio continua ativo.' });
    if (!sendGuarded({ type: 'marketCancel', requestId: req, listingId: listing.id })) finishPendingOp(req);
    else toastSafe('Cancelamento enviado. Item só volta após confirmação do servidor.');
  }
  function proposeTrade(listing) {
    if (!game || !listing) return;
    if (listing.simulated) { toastSafe('Player teste simulado não troca no multiplayer real.'); return; }
    if (listing.mine) { toastSafe('Esse anúncio é seu.'); return; }
    if (isOnline() && !serverMarketKnown) {
      send({ type: 'marketSync' });
      toastSafe('Sincronizando mercado com o servidor antes de propor troca.');
      return;
    }
    const payment = typeof findTradePayment === 'function' ? findTradePayment(game.player, listing.want) : null;
    if (!payment) { toastSafe('Você não tem ' + wantLabel(listing.want) + ' para trocar.'); return; }
    const escrow = takePaymentEscrow(payment);
    if (!escrow) { toastSafe('Não consegui reservar o item da troca.'); return; }
    const req = requestId('trade');
    startPendingOp({ requestId: req, kind: 'tradePropose', escrow, listingId: listing.id, timeoutMs: 45000,
      onExpire: () => { if (activeTrade?.listingId === listing.id) activeTrade = null; } });
    const paymentPayload = payment.type === 'potion'
      ? { potions: { kind: payment.kind, quantity: payment.quantity } }
      : { items: escrow.items };
    const paymentItemIds = escrow.items.map(i => ({ id: i.id, quantity: i.count || 1 }));
    const paymentPotions = payment.type === 'potion' ? { [payment.kind]: payment.quantity } : null;
    if (!sendGuarded({ type: 'tradePropose', requestId: req, listingId: listing.id, slotIndex: game.player.slotIndex ?? null,
      payment: paymentPayload, paymentItemIds, paymentPotions, want: listing.want })) {
      finishPendingOp(req); restoreEscrow(escrow); return;
    }
    toastSafe('Proposta enviada. Seu item fica reservado até aceitar, recusar ou expirar.', 5200);
    renderPanel();
  }
  function applyTradeCompleted(msg) {
    const tradeId = msg.tradeId || msg.id || null;
    const rewardId = tradeId ? 'trade:' + tradeId : (msg.requestId ? 'trade-req:' + msg.requestId : null);
    if (rewardId && rewardAlreadyApplied(rewardId)) return;
    let op = findPendingOp(o => (tradeId && o.tradeId === tradeId) ||
      (msg.requestId && o.requestId === msg.requestId) ||
      (msg.listingId && o.listingId === msg.listingId && o.kind === 'tradePropose'));
    if (op && op.state === 'restored' && op.escrow && !removeEscrowAgain(op.escrow)) {
      toastSafe('Troca confirmada tarde, mas o item reservado já voltou para a mochila e não foi encontrado. Nada foi recebido para não duplicar.', 7000);
      send({ type: 'tradeReconcile', tradeId, listingId: msg.listingId || op.listingId, reason: 'payment-not-found' });
      finishPendingOp(op.requestId);
      return;
    }
    if (op) finishPendingOp(op.requestId);
    if (rewardId) markRewardApplied(rewardId);
    activeTrade = null;
    if (msg.listingId) {
      marketListings = marketListings.filter(l => l.id !== msg.listingId);
      if (game && game.market) {
        game.market.listings = (game.market.listings || []).filter(l => l.id !== msg.listingId);
        saveMarketData(game.market);
      }
    }
    const received = msg.received || msg.reward || null;
    if (received && !giveBundle(received)) toastSafe('Troca feita, mas mochila e baú estão cheios. Libere espaço.', 6500);
    else toastSafe('Troca confirmada pelo servidor, item por item.', 5200);
    if (typeof sfx === 'function') sfx('trade');
    if (game && typeof renderService === 'function' && game.serviceId === 'vendor' &&
        !document.getElementById('servicePanel')?.classList.contains('hidden')) renderService('vendor');
    renderPanel();
  }
  function claimBossChest() {
    if (!bossChest || bossChest.claimed || !bossChest.eligible) return;
    const req = requestId('boss-chest');
    startPendingOp({ requestId: req, kind: 'bossChestClaim', timeoutMs: 12000,
      timeoutMessage: 'Servidor não confirmou o baú do Chefe. Nada foi entregue ainda.' });
    if (!sendGuarded({ type: 'bossChestClaim', requestId: req, chestId: bossChest.chestId })) finishPendingOp(req);
  }

  // ---------- Duelo opt-in ----------
  function inviteDuel(targetId, targetName) {
    if (!isOnline()) { toastSafe('Duelo precisa de conexão com o servidor.'); return; }
    if (activeDuel) { toastSafe('Você já está em duelo.'); return; }
    const req = requestId('duel');
    pendingDuelOut = { requestId: req, targetId, targetName, at: Date.now() };
    startPendingOp({ requestId: req, kind: 'duelInvite', timeoutMs: 32000,
      timeoutMessage: 'Convite de duelo expirou ou o servidor ainda não suporta duelo.',
      onExpire: () => { if (pendingDuelOut?.requestId === req) pendingDuelOut = null; } });
    if (!sendGuarded({ type: 'duelInvite', requestId: req, targetId, targetName })) {
      finishPendingOp(req); pendingDuelOut = null; return;
    }
    toastSafe('Convite de duelo enviado para ' + (targetName || 'jogador') + '. Sem permadeath no duelo.');
    renderPanel();
  }
  function cancelDuel() {
    if (pendingDuelOut) {
      send({ type: 'duelCancel', requestId: pendingDuelOut.requestId });
      finishPendingOp(pendingDuelOut.requestId); pendingDuelOut = null;
      toastSafe('Convite de duelo cancelado.'); renderPanel(); return;
    }
    if (activeDuel) {
      sendGuarded({ type: 'duelCancel', duelId: activeDuel.duelId, surrender: true });
      toastSafe('Desistência enviada. Aguardando o servidor encerrar o duelo.');
    }
  }
  function applyDuelState(raw) {
    if (!raw || !(raw.duelId || raw.id) || !(raw.opponentId || raw.opponent?.id)) { activeDuel = null; renderPanel(); return; }
    capabilities.add('duel');
    const opponent = raw.opponent || {};
    activeDuel = {
      duelId: raw.duelId || raw.id || activeDuel?.duelId || null,
      opponentId: raw.opponentId || opponent.id || activeDuel?.opponentId || null,
      opponentName: raw.opponentName || opponent.name || activeDuel?.opponentName || 'Oponente',
      myHp: num(raw.myHp ?? raw.hp, game ? game.player.hp : 0),
      myMaxHp: num(raw.myMaxHp ?? raw.maxHp, game ? derived(game.player).maxHp : 1),
      opponentHp: num(raw.opponentHp ?? opponent.hp, activeDuel?.opponentHp || 0),
      opponentMaxHp: num(raw.opponentMaxHp ?? opponent.maxHp, activeDuel?.opponentMaxHp || 1),
    };
    pendingDuelOut = null;
    if (game && Number.isFinite(raw.myHp ?? raw.hp)) {
      game.player.hp = clampNum(activeDuel.myHp, 1, activeDuel.myMaxHp);
      if (typeof updateHud === 'function') updateHud();
    }
    renderPanel();
  }
  function endDuel(msg) {
    const wasDuel = !!activeDuel || !!msg.duelId;
    activeDuel = null; pendingDuelOut = null;
    if (game && Number.isFinite(msg.myHp ?? msg.hp)) {
      const maxHp = num(msg.myMaxHp ?? msg.maxHp, derived(game.player).maxHp);
      game.player.hp = clampNum(num(msg.myHp ?? msg.hp), 1, maxHp);
      if (typeof saveGame === 'function') saveGame();
      if (typeof updateHud === 'function') updateHud();
    }
    if (wasDuel) toastSafe(msg.message || (msg.winnerId === myId ? 'Você venceu o duelo. Sem permadeath.' :
      msg.winnerName ? msg.winnerName + ' venceu o duelo. Sem permadeath.' : 'Duelo encerrado. Sem permadeath.'), 5200);
    renderPanel();
  }

  // ---------- Painel multiplayer ----------
  function hpBar(hp, maxHp, cls = '') {
    const max = Math.max(1, num(maxHp, 1));
    const pct = clampNum(num(hp) / max * 100, 0, 100);
    return '<div class="mpHp ' + cls + '"><i style="width:' + pct + '%"></i></div>';
  }
  function hpText(entity) {
    if (!entity || !Number.isFinite(+entity.maxHp) || +entity.maxHp <= 1 && +entity.hp <= 1 && !entity.hpKnown) {
      // Servidor antigo sem HP autoritativo pode mandar 1/1; nao fingir precisao.
      if (entity && entity.hpKnown) return Math.max(0, Math.round(entity.hp)) + '/' + Math.round(entity.maxHp);
      if (!entity || entity.maxHp === undefined) return 'HP ?';
    }
    return Math.max(0, Math.round(num(entity.hp))) + '/' + Math.round(num(entity.maxHp, 1));
  }
  function panelSignature() {
    const online = [...remotes.values()].map(p => [p.id, p.name, p.level, Math.round(num(p.hp)), Math.round(num(p.maxHp)), p.guildName || '', p.ghost ? 1 : 0].join(':')).join('|');
    const partySig = party ? party.members.map(m => [m.id, Math.round(num(m.hp)), m.contributionPct || ''].join(':')).join('|') + partyTarget?.netId : '';
    const guildSig = guildState ? guildState.id + guildState.members.map(m => m.name + m.role + m.online).join('|') : (game?.guild?.name || '');
    const marketSig = currentListings().map(l => l.id + l.mine).join('|') +
      (game ? game.player.inventory.map(i => i.id + (i.count || 1)).join('|') + game.player.potHp + '/' + game.player.potMp : '');
    const duelSig = activeDuel ? activeDuel.duelId + Math.round(activeDuel.myHp) + Math.round(activeDuel.opponentHp) : (pendingDuelOut?.targetId || '');
    const tradeSig = [...tradeProposals.keys()].join('|') + (activeTrade ? activeTrade.tradeId + activeTrade.myConfirmed + activeTrade.otherConfirmed : '');
    const bossSig = bossChest ? bossChest.chestId + bossChest.claimed + bossChest.eligible : (bossContribution ? Math.round(bossContribution.partyPct) : '');
    return [myId, connectionStatus, panelOpen, online, serverOnlineCount, partySig, guildSig, marketSig, duelSig, tradeSig, bossSig, syncStatus, pendingOps.size].join('#');
  }
  function preservePanelFields() {
    const saved = {};
    panel.querySelectorAll('input,select').forEach(el => { if (el.id) saved[el.id] = el.value; });
    return { saved, focusId: document.activeElement?.id || null,
      start: document.activeElement?.selectionStart, end: document.activeElement?.selectionEnd };
  }
  function restorePanelFields(state) {
    panel.querySelectorAll('input,select').forEach(el => {
      if (el.id && state.saved[el.id] !== undefined && el.value !== state.saved[el.id]) el.value = state.saved[el.id];
    });
    if (state.focusId && panel.contains(document.getElementById(state.focusId))) {
      const el = document.getElementById(state.focusId); el.focus();
      try { el.setSelectionRange(state.start, state.end); } catch {}
    }
  }
  function wantOptions(selected = 'potHp') {
    const wants = typeof TRADE_WANTS !== 'undefined' ? TRADE_WANTS : [{ id: 'potHp', label: 'Poção de HP' }, { id: 'potMp', label: 'Poção de Mana' }];
    return wants.map(w => '<option value="' + esc(w.id) + '"' + (w.id === selected ? ' selected' : '') + '>' + esc(w.label) + '</option>').join('');
  }
  function renderPanel(force = false) {
    duelBanner.style.display = activeDuel ? 'block' : 'none';
    if (activeDuel) duelBanner.textContent = '⚔️ DUELO contra ' + activeDuel.opponentName + ' • sem permadeath • mire nele para atacar';
    if (!game || (!myId && !isConnecting())) {
      if (panelRenderTimer) { clearTimeout(panelRenderTimer); panelRenderTimer = null; }
      panel.style.display = 'none'; chat.style.display = 'none'; lastPanelSignature = ''; return;
    }
    // playerState chega a cada move de cada remoto: reconstruir o painel
    // (assinatura + innerHTML) nessa taxa trava. Nao-forcado no maximo
    // 4x/s, com trailing; force (clique, convite, conexao) passa na hora.
    const nowPanel = Date.now();
    if (!force && nowPanel - lastPanelRenderAt < 250) {
      if (!panelRenderTimer) panelRenderTimer = setTimeout(() => {
        panelRenderTimer = null; lastPanelRenderAt = 0; renderPanel(false);
      }, 250 - (nowPanel - lastPanelRenderAt));
      return;
    }
    if (panelRenderTimer) { clearTimeout(panelRenderTimer); panelRenderTimer = null; }
    lastPanelRenderAt = nowPanel;
    const signature = panelSignature();
    if (!force && signature === lastPanelSignature && panel.style.display !== 'none') return;
    lastPanelSignature = signature;
    const fields = preservePanelFields();
    panel.style.display = 'block'; chat.style.display = 'block'; // historico legivel reconectando, nao some
    const online = [...remotes.values()];
    if (!panelOpen) {
      let compact = '<button id="mpToggle" aria-expanded="false" title="Online, party, guild, mercado e duelo">👥 ' + (serverOnlineCount ?? (online.length + (myId ? 1 : 0))) + '</button>';
      if (!myId) compact += '<div class="mpPartyCompact">Reconectando...</div>';
      if (activeDuel) compact += '<div class="mpPartyCompact">⚔️ Duelo: ' + esc(activeDuel.opponentName) + '<br>' +
        Math.max(0, Math.round(activeDuel.myHp)) + ' x ' + Math.max(0, Math.round(activeDuel.opponentHp)) + '</div>';
      if (party) {
        compact += '<div class="mpPartyCompact">';
        for (const m of party.members) {
          compact += '<div class="mpRow"><span>' + (m.id === party.leaderId ? '👑 ' : '') + esc(m.name) + '</span><span>' + hpText(m) + '</span></div>' + hpBar(m.hp, m.maxHp);
        }
        compact += '</div>';
      }
      panel.innerHTML = compact;
      panel.style.width = party || activeDuel ? '178px' : 'auto';
      document.getElementById('mpToggle').onclick = () => { panelOpen = true; renderPanel(true); };
      restorePanelFields(fields);
      return;
    }
    panel.style.width = 'min(340px,92vw)';
    const perms = guildPermissions();
    const g = guildState || game.guild;
    let html = '<div class="mpRow"><h3>🌐 Online (' + (serverOnlineCount ?? (online.length + (myId ? 1 : 0))) + ')</h3><button id="mpToggle" aria-expanded="true" title="Recolher">–</button></div>' +
      '<div class="mpSmall">💾 ' + esc(syncStatus) + '<br>Conexão: ' + esc(connectionStatus) +
      (serverGuildKnown || serverMarketKnown ? '<br>Sistemas do servidor: ' + [serverGuildKnown ? 'guild' : '', serverMarketKnown ? 'mercado' : '', capabilities.has('duel') ? 'duelo' : ''].filter(Boolean).join(', ') : '<br>Guild/mercado reais aguardam resposta do servidor.') + '</div>';
    if (!myId) html += '<div class="mpCard">Reconectando ao servidor. O jogo não trava; ações reais ficam aguardando confirmação.</div>';
    if (!online.length) html += '<div class="mpRow"><span>Só você online.</span></div>';
    for (const p of online) {
      html += '<div class="mpCard"><div class="mpRow"><span><b>' + esc(p.name) + '</b> • Nv ' + esc(p.level ?? '?') + (p.ghost ? ' • desconectado' : '') +
        (p.guildName ? '<br><span class="mpSmall">🛡️ ' + esc(p.guildName) + '</span>' : '') + '</span><span>' + hpText(p) + '</span></div>' + hpBar(p.hp, p.maxHp) +
        '<div class="mpBtns"><button data-party-invite="' + esc(p.id) + '">Party</button>' +
        '<button data-duel-invite="' + esc(p.id) + '" data-name="' + esc(p.name) + '">Duelo</button>' +
        (g && perms.invite ? '<button data-guild-invite="' + esc(p.id) + '" data-name="' + esc(p.name) + '">Guild</button>' : '') +
        '</div></div>';
    }
    html += '<div class="mpForm"><div class="mpRow"><input id="mpInviteName" placeholder="Nome do jogador" style="flex:1"><button id="mpInviteBtn">Party</button></div></div>';

    html += '<h4>👥 Party' + (party ? ' (' + party.members.length + '/10)' : '') + '</h4>';
    if (party) {
      for (const m of party.members) {
        html += '<div class="mpRow"><span>' + (m.id === party.leaderId ? '👑 ' : '') + esc(m.name) + ' • Nv ' + esc(m.level ?? '?') +
          (m.contributionPct !== undefined ? '<br><span class="mpSmall">Contribuição no Boss: ' + num(m.contributionPct).toFixed(1) + '%</span>' : '') +
          '</span><span>' + hpText(m) + '</span></div>' + hpBar(m.hp, m.maxHp);
      }
      if (partyTarget) html += '<div class="mpSmall">🎯 Alvo da party: ' + esc(partyTarget.name || partyTarget.netId) + ' (T limpa/marca)</div>';
      html += '<button id="mpLeave">Sair da party</button>';
    } else html += '<div class="mpSmall">Convide alguém online. Tecla T marca alvo para a party.</div>';

    if (bossContribution || bossChest) {
      html += '<h4>🏆 Chefe do Mapa</h4><div class="mpCard">';
      if (bossContribution) html += '<div class="mpSmall">Sua contribuição: ' + bossContribution.minePct.toFixed(1) +
        '%<br>Contribuição da party: ' + bossContribution.partyPct.toFixed(1) + '% (mínimo 5% para baú individual)</div>';
      if (bossChest) {
        html += '<div class="mpSmall">' + esc(bossChest.label) + ': ' +
          (bossChest.claimed ? 'já aberto.' : bossChest.eligible ? 'liberado para você.' : 'sem elegibilidade.') + '</div>';
        if (bossChest.items.length) html += '<div class="mpSmall">' + bossChest.items.map(i => esc(itemLabel(i))).join(', ') + '</div>';
        if (bossChest.eligible && !bossChest.claimed) html += '<button id="mpClaimBossChest">Abrir baú do Chefe</button>';
      }
      html += '</div>';
    }

    html += '<h4>🛡️ Guild real</h4>' + (serverGuildKnown ? '' : '<button id="mpSyncGuild">Sincronizar guild</button>');
    if (!g) {
      html += '<div class="mpSmall">Criar guild pede confirmação do servidor. Sem resposta, nada é criado localmente.</div>' +
        '<div class="mpForm"><input id="mpGuildName" maxlength="24" placeholder="Nome da guild">' +
        '<select id="mpGuildEmblem">' + (typeof GUILD_EMBLEMS !== 'undefined' ? GUILD_EMBLEMS : [{ id: 'shield', icon: '🛡️', name: 'Escudo' }])
          .map(e => '<option value="' + esc(e.id) + '">' + esc(e.icon + ' ' + e.name) + '</option>').join('') + '</select>' +
        '<button id="mpCreateGuild">Criar guild</button></div>';
    } else {
      html += '<div class="mpCard"><b>' + esc(g.name) + '</b><div class="mpSmall">Líder: ' + esc(g.leaderName || '?') +
        (g.myRole ? '<br>Seu cargo: ' + esc(g.myRole) : '') +
        (serverGuildKnown ? '<br>Resumo confirmado pelo servidor.' : '<br>Resumo local antigo. Aguardando servidor.') + '</div></div>';
      for (const m of g.members || []) {
        const isMe = m.playerId === myId || m.name === game.player.name;
        html += '<div class="mpRow"><span>' + (m.online ? '🟢' : '⚪') + ' ' + esc(m.name) + ' • Nv ' + esc(m.level) +
          '<br><span class="mpSmall">' + esc(m.role) + (m.simulated ? ' • teste local' : '') + '</span></span>';
        if (serverGuildKnown && !isMe && (m.playerId || m.accountId)) {
          html += '<span class="mpBtns">';
          if (perms.promote && !/oficial|líder|lider/i.test(m.role)) html += '<button data-guild-promote="' + esc(m.accountId || m.playerId) + '">Promover</button>';
          if (perms.demote && /oficial/i.test(m.role)) html += '<button data-guild-demote="' + esc(m.accountId || m.playerId) + '">Rebaixar</button>';
          if (perms.transfer) html += '<button data-guild-transfer="' + esc(m.accountId || m.playerId) + '">Liderança</button>';
          if (perms.kick && !/líder|lider/i.test(m.role)) html += '<button data-guild-kick="' + esc(m.accountId || m.playerId) + '">Expulsar</button>';
          html += '</span>';
        }
        html += '</div>';
      }
      if (perms.invite) html += '<div class="mpForm"><div class="mpRow"><input id="mpGuildInviteName" placeholder="Convidar por nome" style="flex:1"><button id="mpGuildInviteBtn">Convidar</button></div></div>';
      html += '<div class="mpBtns" style="justify-content:flex-start">' +
        (perms.leave ? '<button id="mpLeaveGuild">Sair da guild</button>' : '') +
        (perms.dissolve ? '<button id="mpDissolveGuild">Dissolver</button>' : '') + '</div>';
    }

    html += '<h4>⚔️ Duelo opt-in</h4>';
    if (activeDuel) {
      html += '<div class="mpCard"><b>Contra ' + esc(activeDuel.opponentName) + '</b>' +
        '<div class="mpRow"><span>Você</span><span>' + Math.round(activeDuel.myHp) + '/' + Math.round(activeDuel.myMaxHp) + '</span></div>' + hpBar(activeDuel.myHp, activeDuel.myMaxHp, 'duel') +
        '<div class="mpRow"><span>' + esc(activeDuel.opponentName) + '</span><span>' + Math.round(activeDuel.opponentHp) + '/' + Math.round(activeDuel.opponentMaxHp) + '</span></div>' + hpBar(activeDuel.opponentHp, activeDuel.opponentMaxHp, 'duel') +
        '<div class="mpSmall">Só o duelista pode ser atacado. Sem friendly fire fora do duelo e sem permadeath.</div>' +
        '<button id="mpCancelDuel">Desistir do duelo</button></div>';
    } else if (pendingDuelOut) {
      html += '<div class="mpCard">Convite enviado para ' + esc(pendingDuelOut.targetName || 'jogador') + '.<br><button id="mpCancelDuel">Cancelar convite</button></div>';
    } else html += '<div class="mpSmall">Use o botão Duelo ao lado de um jogador online. Os dois precisam aceitar.</div>';

    html += '<h4>🏪 Mercado de players</h4><div class="mpSmall">Troca item por item, sem moeda. Item só muda de dono após confirmação do servidor dos dois lados.</div>';
    const listings = currentListings();
    if (!serverMarketKnown) html += '<div class="mpSmall">Aguardando anúncios do servidor. Anúncios locais antigos não são tratados como reais.</div><button id="mpSyncMarket">Sincronizar mercado</button>';
    if (!listings.length) html += '<div class="mpSmall">Nenhum anúncio real agora.</div>';
    for (const listing of listings) {
      const payment = !listing.mine && typeof findTradePayment === 'function' ? findTradePayment(game.player, listing.want) : null;
      html += '<div class="mpCard"><b>' + esc(itemLabel(listing.item, listing.quantity)) + '</b>' +
        '<div class="mpSmall">Player: ' + esc(listing.ownerName) + (listing.mine ? ' (você)' : '') +
        '<br>Quer em troca: ' + esc(wantLabel(listing.want)) + '</div>' +
        (listing.mine
          ? '<button data-market-cancel="' + esc(listing.id) + '">Cancelar anúncio</button>'
          : '<button data-trade-propose="' + esc(listing.id) + '"' + (payment ? '' : ' disabled') + '>' +
            (payment ? 'Propor troca: entregar ' + esc(payment.label) : 'Você não tem o item pedido') + '</button>') +
        '</div>';
    }
    for (const proposal of tradeProposals.values()) {
      html += '<div class="mpCard"><b>Proposta de troca</b><div class="mpSmall">' + esc(proposal.fromName || 'Player') +
        ' oferece ' + esc(proposal.offerLabel || 'item') + ' pelo seu anúncio ' + esc(proposal.listingLabel || '') + '.</div>' +
        '<div class="mpBtns" style="justify-content:flex-start"><button data-trade-accept="' + esc(proposal.tradeId) + '">Aceitar proposta</button>' +
        '<button data-trade-decline="' + esc(proposal.tradeId) + '">Recusar</button></div></div>';
    }
    if (activeTrade) {
      html += '<div class="mpCard"><b>Confirmar troca</b><div class="mpSmall">Você entrega: ' + esc(activeTrade.giveLabel || 'item reservado') +
        '<br>Você recebe: ' + esc(activeTrade.receiveLabel || 'item do anúncio') +
        '<br>Sua confirmação: ' + (activeTrade.myConfirmed ? 'pronta' : 'pendente') +
        '<br>Outro lado: ' + (activeTrade.otherConfirmed ? 'pronta' : 'pendente') + '</div>' +
        '<div class="mpBtns" style="justify-content:flex-start"><button id="mpConfirmTrade"' + (activeTrade.myConfirmed ? ' disabled' : '') + '>Confirmar troca</button>' +
        '<button id="mpCancelTrade">Cancelar troca</button></div></div>';
    }
    html += '<div class="mpForm"><b style="font-size:13px">Anunciar item da mochila</b>' +
      '<select id="mpMarketItem">' + game.player.inventory.map((item, i) =>
        '<option value="' + i + '"' + (item.locked ? ' disabled' : '') + '>' + esc(itemLabel(item)) + (item.locked ? ' (travado)' : '') + '</option>').join('') + '</select>' +
      '<div class="mpRow"><label>Qtd <input id="mpMarketQty" type="number" min="1" max="100" value="1" style="width:58px"></label>' +
      '<label>Quer <select id="mpMarketWant">' + wantOptions('potHp') + '</select></label>' +
      '<label>Qtd <input id="mpMarketWantQty" type="number" min="1" max="100" value="1" style="width:58px"></label></div>' +
      '<button id="mpCreateListing"' + (game.player.inventory.length ? '' : ' disabled') + '>Anunciar item</button>' +
      '<div class="mpRow"><span>🧪 Poção HP: ' + game.player.potHp + '</span><button id="mpCreatePotHp"' + (game.player.potHp ? '' : ' disabled') + '>Anunciar 1</button></div>' +
      '<div class="mpRow"><span>🔵 Poção Mana: ' + game.player.potMp + '</span><button id="mpCreatePotMp"' + (game.player.potMp ? '' : ' disabled') + '>Anunciar 1</button></div>' +
      '<div class="mpSmall">Poções usam o pedido selecionado acima. Quantidade de poção pelo painel do Vendedor também é roteada ao servidor.</div></div>';

    panel.innerHTML = html;
    restorePanelFields(fields);
    document.getElementById('mpToggle').onclick = () => { panelOpen = false; renderPanel(true); };
    panel.querySelectorAll('[data-party-invite]').forEach(b => b.onclick = () => sendGuarded({ type: 'partyInvite', targetId: b.dataset.partyInvite }));
    panel.querySelectorAll('[data-duel-invite]').forEach(b => b.onclick = () => inviteDuel(b.dataset.duelInvite, b.dataset.name));
    panel.querySelectorAll('[data-guild-invite]').forEach(b => b.onclick = () => inviteToGuild(b.dataset.guildInvite, b.dataset.name));
    const inviteBtn = document.getElementById('mpInviteBtn');
    if (inviteBtn) inviteBtn.onclick = () => sendGuarded({ type: 'partyInvite', targetName: document.getElementById('mpInviteName').value });
    const leave = document.getElementById('mpLeave');
    if (leave) leave.onclick = () => sendGuarded({ type: 'partyLeave' });
    const claim = document.getElementById('mpClaimBossChest');
    if (claim) claim.onclick = claimBossChest;
    const syncGuildBtn = document.getElementById('mpSyncGuild');
    if (syncGuildBtn) syncGuildBtn.onclick = () => { syncRequestedFor = null; sendGuarded({ type: 'guildSync' }); };
    const syncMarketBtn = document.getElementById('mpSyncMarket');
    if (syncMarketBtn) syncMarketBtn.onclick = () => sendGuarded({ type: 'marketSync' });
    const createGuildBtn = document.getElementById('mpCreateGuild');
    if (createGuildBtn) createGuildBtn.onclick = () => createServerGuild(document.getElementById('mpGuildName').value, document.getElementById('mpGuildEmblem').value);
    const guildInviteBtn = document.getElementById('mpGuildInviteBtn');
    if (guildInviteBtn) guildInviteBtn.onclick = () => inviteToGuild(null, document.getElementById('mpGuildInviteName').value);
    const leaveGuildBtn = document.getElementById('mpLeaveGuild');
    if (leaveGuildBtn) leaveGuildBtn.onclick = () => window.uxConfirm ? uxConfirm('Sair da guild?','Você perde o cargo e precisa de novo convite para voltar.','Sair',() => guildAction('guildLeave', {})) : guildAction('guildLeave', {});
    const dissolveBtn = document.getElementById('mpDissolveGuild');
    if (dissolveBtn) dissolveBtn.onclick = () => window.uxConfirm ? uxConfirm('Dissolver guild?','A guild acaba para todos os membros. Isso não tem volta.','Dissolver',() => guildAction('guildDissolve', {})) : guildAction('guildDissolve', {});
    panel.querySelectorAll('[data-guild-kick]').forEach(b => b.onclick = () => window.uxConfirm ? uxConfirm('Expulsar membro?','Ele sai da guild na hora e precisa de novo convite para voltar.','Expulsar',() => guildAction('guildKick', { targetId: b.dataset.guildKick, targetAccountId: b.dataset.guildKick })) : guildAction('guildKick', { targetId: b.dataset.guildKick, targetAccountId: b.dataset.guildKick }));
    panel.querySelectorAll('[data-guild-promote]').forEach(b => b.onclick = () => guildAction('guildPromote', { targetId: b.dataset.guildPromote, targetAccountId: b.dataset.guildPromote }));
    panel.querySelectorAll('[data-guild-demote]').forEach(b => b.onclick = () => guildAction('guildDemote', { targetId: b.dataset.guildDemote, targetAccountId: b.dataset.guildDemote }));
    panel.querySelectorAll('[data-guild-transfer]').forEach(b => b.onclick = () => window.uxConfirm ? uxConfirm('Passar a liderança?','Você deixa de ser líder na hora.','Passar liderança',() => guildAction('guildTransfer', { targetId: b.dataset.guildTransfer, targetAccountId: b.dataset.guildTransfer })) : guildAction('guildTransfer', { targetId: b.dataset.guildTransfer, targetAccountId: b.dataset.guildTransfer }));
    const cancelDuelBtn = document.getElementById('mpCancelDuel');
    if (cancelDuelBtn) cancelDuelBtn.onclick = cancelDuel;
    panel.querySelectorAll('[data-market-cancel]').forEach(b => b.onclick = () => {
      const listing = currentListings().find(l => l.id === b.dataset.marketCancel) ||
        (game.market.listings || []).find(l => l.id === b.dataset.marketCancel);
      cancelServerListing(listing);
    });
    panel.querySelectorAll('[data-trade-propose]').forEach(b => b.onclick = () => {
      proposeTrade(currentListings().find(l => l.id === b.dataset.tradePropose));
    });
    panel.querySelectorAll('[data-trade-accept]').forEach(b => b.onclick = () => respondTrade(b.dataset.tradeAccept, true));
    panel.querySelectorAll('[data-trade-decline]').forEach(b => b.onclick = () => respondTrade(b.dataset.tradeDecline, false));
    const confirmTradeBtn = document.getElementById('mpConfirmTrade');
    if (confirmTradeBtn) confirmTradeBtn.onclick = confirmTrade;
    const cancelTradeBtn = document.getElementById('mpCancelTrade');
    if (cancelTradeBtn) cancelTradeBtn.onclick = cancelTrade;
    const readWant = () => ({ id: document.getElementById('mpMarketWant').value,
      quantity: clampNum(Math.floor(num(document.getElementById('mpMarketWantQty').value, 1)), 1, 100) });
    const createListingBtn = document.getElementById('mpCreateListing');
    if (createListingBtn) createListingBtn.onclick = () => {
      const index = Math.floor(num(document.getElementById('mpMarketItem').value, -1));
      const escrow = takeInventoryEscrow(index, document.getElementById('mpMarketQty').value);
      if (!createServerListing(escrow, readWant()) && escrow) restoreEscrow(escrow);
      renderPanel(true);
    };
    const createPotHpBtn = document.getElementById('mpCreatePotHp');
    if (createPotHpBtn) createPotHpBtn.onclick = () => {
      const escrow = takePotionEscrow('potHp', 1);
      if (!createServerListing(escrow, readWant()) && escrow) restoreEscrow(escrow);
      renderPanel(true);
    };
    const createPotMpBtn = document.getElementById('mpCreatePotMp');
    if (createPotMpBtn) createPotMpBtn.onclick = () => {
      const escrow = takePotionEscrow('potMp', 1);
      if (!createServerListing(escrow, readWant()) && escrow) restoreEscrow(escrow);
      renderPanel(true);
    };
  }
  function respondTrade(tradeId, accept) {
    const proposal = tradeProposals.get(tradeId);
    if (!sendGuarded({ type: 'tradeRespond', tradeId, accept })) return;
    tradeProposals.delete(tradeId);
    if (accept && proposal) {
      activeTrade = { tradeId, listingId: proposal.listingId, giveLabel: proposal.listingLabel,
        receiveLabel: proposal.offerLabel, myConfirmed: false, otherConfirmed: false };
    }
    toastSafe(accept ? 'Proposta aceita. Falta confirmar a troca dos dois lados.' : 'Proposta de troca recusada.');
    renderPanel(true);
  }
  function confirmTrade() {
    if (!activeTrade) return;
    if (!sendGuarded({ type: 'tradeConfirm', tradeId: activeTrade.tradeId })) return;
    activeTrade.myConfirmed = true;
    toastSafe('Sua confirmação foi enviada. Item só muda após o servidor confirmar os dois lados.');
    renderPanel(true);
  }
  function cancelTrade() {
    if (!activeTrade) return;
    sendGuarded({ type: 'tradeCancel', tradeId: activeTrade.tradeId });
    toastSafe('Cancelamento da troca enviado. Item reservado só volta após resposta do servidor.');
  }
  function showPrompt(html, actions) {
    document.getElementById('mpInvite')?.remove();
    const box = document.createElement('div'); box.id = 'mpInvite';
    box.innerHTML = html + '<br>' + actions.map((a, i) => '<button data-prompt-action="' + i + '">' + esc(a.label) + '</button>').join('');
    document.body.appendChild(box);
    box.querySelectorAll('[data-prompt-action]').forEach(btn => {
      btn.onclick = () => { const action = actions[Number(btn.dataset.promptAction)]; box.remove(); if (action.run) action.run(); };
    });
    setTimeout(() => box.remove(), 30000);
  }
  function showPartyInvite(msg) {
    showPrompt('<b>' + esc(msg.fromName) + '</b> convidou você para a party.', [
      { label: 'Aceitar', run: () => sendGuarded({ type: 'partyRespond', inviteId: msg.inviteId, accept: true }) },
      { label: 'Recusar', run: () => sendGuarded({ type: 'partyRespond', inviteId: msg.inviteId, accept: false }) },
    ]);
  }
  function showGuildInvite(msg) {
    showPrompt('<b>' + esc(msg.fromName || 'Player') + '</b> convidou você para a guild <b>' + esc(msg.guildName || '') + '</b>.', [
      { label: 'Aceitar', run: () => guildAction('guildRespond', { inviteId: msg.inviteId, accept: true }) },
      { label: 'Recusar', run: () => guildAction('guildRespond', { inviteId: msg.inviteId, accept: false }) },
    ]);
  }
  function showDuelInvite(msg) {
    showPrompt('<b>' + esc(msg.fromName || 'Player') + '</b> chamou você para um duelo opt-in.<br><span style="font-size:13px">Sem permadeath e sem friendly fire fora do duelo.</span>', [
      { label: 'Aceitar duelo', run: () => sendGuarded({ type: 'duelRespond', inviteId: msg.inviteId, accept: true }) },
      { label: 'Recusar', run: () => sendGuarded({ type: 'duelRespond', inviteId: msg.inviteId, accept: false }) },
    ]);
  }
  function showTradeProposal(msg) {
    const proposal = {
      tradeId: msg.tradeId || msg.id, listingId: msg.listingId, fromName: msg.fromName || msg.from?.name || 'Player',
      offerLabel: msg.offerLabel || (msg.payment?.items ? msg.payment.items.map(i => itemLabel(i)).join(', ') :
        msg.payment?.potions ? msg.payment.potions.quantity + 'x ' + (msg.payment.potions.kind === 'potHp' ? 'Poção de HP' : 'Poção de Mana') : 'item oferecido'),
      listingLabel: msg.listingLabel || (msg.listing ? itemLabel(msg.listing.item, msg.listing.quantity) : 'seu anúncio'),
    };
    if (!proposal.tradeId) return;
    tradeProposals.set(proposal.tradeId, proposal);
    showPrompt('<b>' + esc(proposal.fromName) + '</b> propôs troca: oferece <b>' + esc(proposal.offerLabel) +
      '</b> pelo seu <b>' + esc(proposal.listingLabel) + '</b>.', [
      { label: 'Aceitar proposta', run: () => respondTrade(proposal.tradeId, true) },
      { label: 'Recusar', run: () => respondTrade(proposal.tradeId, false) },
    ]);
    renderPanel(true);
  }

  // ---------- Movimento, combate e morte ----------
  function aimAngleNow() {
    if (!game) return 0;
    try {
      const target = typeof screenToWorld === 'function' ? screenToWorld() : null;
      // deadzone igual ao cliente: cursor em cima do personagem nao inverte a mira
      if (target && Math.hypot(target.x - game.player.x, target.y - game.player.y) > 14) return Math.atan2(target.y - game.player.y, target.x - game.player.x);
    } catch {}
    return game.player.aimAngle ?? game.player.facing ?? 0;
  }
  function moveVector() {
    // Painel aberto pausa o cliente; o servidor tem que parar junto.
    // Antes o move seguia com a tecla segurada e o personagem andava
    // sozinho no servidor enquanto a tela estava pausada.
    if (game && game.paused) return { x: 0, y: 0 };
    const held = typeof heldMoveVector === 'function' ? heldMoveVector() : null;
    let x = held ? held.dx : (keys.KeyD ? 1 : 0) - (keys.KeyA ? 1 : 0);
    let y = held ? held.dy : (keys.KeyS ? 1 : 0) - (keys.KeyW ? 1 : 0);
    const len = Math.hypot(x, y);
    if (len) { x /= len; y /= len; }
    if (game && game.dashTime > 0) { x = Math.cos(game.dashDir || 0); y = Math.sin(game.dashDir || 0); }
    return { x, y };
  }
  // updateHud reconstrói skills/DOM: no maximo ~7x/s vindo da rede, com
  // trailing para o valor final nao se perder. O loop do jogo ja atualiza.
  function scheduleHudUpdate() {
    if (typeof updateHud !== 'function' || !game) return;
    const now = Date.now(), wait = 150 - (now - lastHudUpdateAt);
    if (wait <= 0) {
      if (hudUpdateTimer) { clearTimeout(hudUpdateTimer); hudUpdateTimer = null; }
      lastHudUpdateAt = now; updateHud();
    } else if (!hudUpdateTimer) {
      hudUpdateTimer = setTimeout(() => {
        hudUpdateTimer = null; lastHudUpdateAt = Date.now();
        if (game && typeof updateHud === 'function') updateHud();
      }, wait);
    }
  }
  function applyCorrection(msg) {
    if (!game) return;
    const ack = num(msg.ackSeq ?? msg.seq, 0);
    if (ack && ack <= lastAckSeq) return;
    if (ack) lastAckSeq = ack;
    const x = num(msg.x ?? msg.predicted?.x, NaN), y = num(msg.y ?? msg.predicted?.y, NaN);
    if (Number.isFinite(x) && Number.isFinite(y)) {
      const p = game.player;
      const errX = x - p.x, errY = y - p.y;
      const distTo = Math.hypot(errX, errY);
      if (distTo > 620 || msg.teleport) {
        p.x = x; p.y = y; correction = null; predictedBySeq.clear();
        if (typeof updateCamera === 'function') updateCamera(0, true);
      } else if (ack && predictedBySeq.has(ack)) {
        // Erro de verdade: servidor vs previsao do instante ackado. Latencia
        // nao entra (os dois lados descrevem o mesmo momento), entao a
        // faixa morta pode ser pequena e igual correndo ou parado: nada de
        // rollback ao soltar a tecla nem divergencia escondida ate 280px.
        const pred = predictedBySeq.get(ack);
        for (const k of predictedBySeq.keys()) if (k <= ack) predictedBySeq.delete(k);
        const ex = x - pred.x, ey = y - pred.y, err = Math.hypot(ex, ey);
        // Dash: servidor comeca o dash ao receber (ate 50ms depois do
        // cliente), divergencia transitoria legitima maior.
        const charging = game.attackKind === 'skill1' && game.attackAnim > 0;
        const dead = charging ? 240 : (game.dashTime > 0 || Date.now() - (game.dashStartedAt || 0) < 450) ? 70 : 6;
        if (err > dead) {
          const k = (err - dead) / err;
          correction = { dx: ex * k, dy: ey * k, at: Date.now(), lastAt: Date.now() };
        } else correction = null;
      } else if (!ack) {
        // Correction sem seq (morte recusada etc): posicao pode estar
        // velha em relacao a previsao; so teleporta se for salto grande
        // (acima). Nao puxar por erro que pode ser so latencia.
        correction = null;
      } else {
        // Ack sem previsao guardada (reconexao/primeiros moves): faixa
        // morta direcional antiga como reserva, sem colapsar ao parar
        // enquanto ainda ha velocidade residual.
        const mv = moveVector();
        let ux = mv.x, uy = mv.y;
        if (!ux && !uy) {
          const vx = game.moveVx || 0, vy = game.moveVy || 0, sp = Math.hypot(vx, vy);
          if (sp > 40) { ux = vx / sp; uy = vy / sp; }
        }
        const moving = !!(ux || uy);
        const along = moving ? errX * ux + errY * uy : 0;
        const latX = errX - along * ux, latY = errY - along * uy;
        const lat = Math.hypot(latX, latY);
        const behindAllow = moving ? 280 : 120;
        const aheadAllow = moving ? 240 : 120;
        const latAllow = moving ? 140 : 60;
        let excessX = 0, excessY = 0;
        if (along < -behindAllow) { excessX += ux * (along + behindAllow); excessY += uy * (along + behindAllow); }
        else if (along > aheadAllow) { excessX += ux * (along - aheadAllow); excessY += uy * (along - aheadAllow); }
        if (lat > latAllow) { const k = (lat - latAllow) / lat; excessX += latX * k; excessY += latY * k; }
        if (Math.hypot(excessX, excessY) >= 4) correction = { dx: excessX, dy: excessY, at: Date.now(), lastAt: Date.now() };
        else correction = null;
      }
    }
    if (Number.isFinite(+msg.dashCdRemainingMs) && game) {
      const remaining = Math.max(0, +msg.dashCdRemainingMs) / 1000;
      if (remaining > 0) {
        const justDashed = Date.now() - (game.dashStartedAt || 0) < 600;
        if (!(justDashed && remaining < game.dashCd - 1)) game.dashCd = remaining;
      }
      else if (game.dashCd > 0 && Date.now() - (game.dashStartedAt || 0) > 15500) game.dashCd = 0;
    }
    applyAuthoritativeVitals(msg);
  }
  function applyAuthoritativeVitals(msg) {
    if (!game) return;
    if (typeof msg.permadeathEnabled === 'boolean') serverPermadeathEnabled = msg.permadeathEnabled;
    const p = game.player;
    const maxHp = num(msg.maxHp, NaN);
    if (Number.isFinite(maxHp) && maxHp > 0) p.serverMaxHp = maxHp;
    if (Number.isFinite(+msg.level) && msg.level !== undefined) p.level = clampNum(Math.round(+msg.level), 1, 999);
    if (Number.isFinite(+msg.xp) && msg.xp !== undefined) p.xp = Math.max(0, +msg.xp);
    if (Number.isFinite(+msg.mana) && msg.mana !== undefined) p.mana = Math.max(0, +msg.mana);
    if (msg.potHp !== undefined && Number.isFinite(+msg.potHp)) p.potHp = Math.max(0, Math.floor(+msg.potHp));
    if (msg.potMp !== undefined && Number.isFinite(+msg.potMp)) p.potMp = Math.max(0, Math.floor(+msg.potMp));
    if (msg.potionKind === 'potHp' || msg.potionKind === 'potMp') {
      const cdKey = msg.potionKind === 'potHp' ? 'potHpCd' : 'potMpCd';
      game[cdKey] = msg.potionRejected ? 0 : Math.max(game[cdKey] || 0, 10);
      if (typeof saveGame === 'function') saveGame(true);
      refreshInventoryPanels();
    }
    if (msg.hp !== undefined && Number.isFinite(+msg.hp)) {
      const hp = +msg.hp;
      if (hp > 0) {
        if (pendingDeath) { clearTimeout(pendingDeath.timer); pendingDeath = null; }
        p.hp = clampNum(hp, 1, Number.isFinite(maxHp) && maxHp > 0 ? maxHp : derived(p).maxHp);
      } else if (msg.duelId || msg.permadeath === false || activeDuel) {
        p.hp = 1;
        if (activeDuel) activeDuel.myHp = Math.max(0, hp);
      } else if (!PERMADEATH_ENABLED || serverPermadeathEnabled === false) {
        // HP zerado sem permadeath: o respawn do servidor vem em seguida
        // com cidade + HP/mana cheios. Nunca apagar localmente.
        p.hp = 1;
      } else {
        dieFromServer(msg);
        return;
      }
    }
    scheduleHudUpdate();
  }
  function monsterByNetId(netId) { return game && game.monsters.find(m => m.netId === netId); }
  function applyMonsterPublic(sm, replace = false) {
    if (!game || !sm?.netId) return null;
    const idx = game.monsters.findIndex(m => m.netId === sm.netId);
    if (idx < 0) return null;
    const old = game.monsters[idx];
    // Sync usa monsterType; type da mensagem e 'monsterSync'. Welcome/respawn
    // trazem o tipo do mob em type. Nunca tratar 'monsterSync' como tipo.
    const monsterType = sm.monsterType || (sm.type && sm.type !== 'monsterSync' && sm.type !== 'monsterRespawn' ? sm.type : null);
    const identityChanged = (monsterType && old.type !== monsterType) ||
      (sm.level != null && old.level !== sm.level) ||
      (sm.category && old.category !== sm.category) ||
      (sm.name && old.name !== sm.name) ||
      (sm.stars != null && old.stars !== sm.stars);
    let m = old;
    if ((replace || identityChanged) && typeof spawnMonster === 'function' && monsterType) {
      m = spawnMonster(monsterType, sm.x ?? old.x, sm.y ?? old.y, sm.level ?? old.level,
        { category: replace ? (sm.category || (sm.boss ? 'mapBoss' : 'common')) : (sm.category ?? old.category),
          elite: replace ? !!sm.elite : (sm.elite ?? old.elite),
          name: sm.baseName || sm.name || old.baseName || old.name });
      m.id = old.id; m.netId = sm.netId;
      if (!replace) { m.x = old.x; m.y = old.y; }
      game.monsters[idx] = m;
    }
    m.type = monsterType || m.type; m.baseName = sm.baseName || m.baseName; m.name = sm.name || m.name;
    m.biome = sm.biome || m.biome; m.level = sm.level ?? m.level;
    m.category = sm.category || m.category;
    m.stars = sm.stars ?? (sm.category && typeof monsterStars === 'function' ? monsterStars(m.category) : m.stars);
    if ('elite' in sm) m.elite = !!sm.elite;
    if ('boss' in sm) { m.boss = !!sm.boss; m.mapBoss = !!sm.boss; }
    // Posicao do servidor e ALVO de interpolacao (netX/netY), nao teleporte:
    // updateMonsters online desliza o sprite ate la. Snap so em replace
    // (welcome/respawn) ou salto grande demais para ser movimento.
    if (Number.isFinite(+sm.x)) m.netX = +sm.x;
    if (Number.isFinite(+sm.y)) m.netY = +sm.y;
    if (replace || Math.hypot((m.netX ?? m.x) - m.x, (m.netY ?? m.y) - m.y) > 620) {
      if (Number.isFinite(+sm.x)) m.x = +sm.x;
      if (Number.isFinite(+sm.y)) m.y = +sm.y;
      m.netMoving = false;
    }
    if (Number.isFinite(+sm.faceAngle)) m.faceAngle = +sm.faceAngle;
    if (Number.isFinite(+sm.moveAngle)) m.moveAngle = +sm.moveAngle;
    if (Number.isFinite(+sm.homeX)) m.homeX = +sm.homeX;
    if (Number.isFinite(+sm.homeY)) m.homeY = +sm.homeY;
    if (Number.isFinite(+sm.hp)) m.hp = +sm.hp;
    if (Number.isFinite(+sm.maxHp)) { m.maxHp = +sm.maxHp; m.baseMaxHp = +sm.maxHp; }
    if (Number.isFinite(+sm.damage)) m.damage = +sm.damage;
    if (Number.isFinite(+sm.defense)) m.defense = +sm.defense;
    if (Number.isFinite(+sm.speed)) m.speed = +sm.speed;
    if (Number.isFinite(+sm.range)) m.range = +sm.range;
    if (Number.isFinite(+sm.radius)) m.radius = +sm.radius;
    if (Number.isFinite(+sm.xp)) m.xp = +sm.xp;
    if (sm.state) m.state = sm.state;
    if (sm.dead) { m.dead = true; m.respawn = num(sm.respawnSeconds, m.respawn || 20); }
    else if (+sm.hp > 0) { m.dead = false; m.respawn = 0; }
    return m;
  }
  function markMonsterDeadVisual(m, msg) {
    if (!game || !m) return;
    const wasDead = m.dead;
    m.dead = true; m.hp = 0;
    const respawnSeconds = num(msg.respawnSeconds, msg.respawnAt ? Math.max(1, (msg.respawnAt - Date.now()) / 1000) : (m.boss ? 300 : m.elite ? 120 : 20));
    m.respawn = respawnSeconds;
    if (!wasDead) {
      game.mobCorpses.push({ type: m.type, x: m.x, y: m.y, biome: m.biome, elite: m.elite, boss: m.boss, angle: m.faceAngle ?? m.moveAngle ?? 0, deathStartedAt: Date.now(),
        flip: Math.cos(Math.atan2(game.player.y - m.y, game.player.x - m.x)) < 0, until: Date.now() + (m.boss ? 6000 : 2600) });
      if (typeof burst === 'function') burst(m.x, m.y, '#fbbf24', m.boss ? 70 : 24);
      if (typeof sfx === 'function') sfx(m.boss ? 'bossDown' : 'kill');
    }
    if (m.boss && game.dome) { game.dome.active = false; game.dome.inside = false; }
  }
  function applyMonsterDead(msg) {
    const m = monsterByNetId(msg.netId);
    if (!m || !game) return;
    const alreadyDead = m.dead || msg.alreadyDead;
    markMonsterDeadVisual(m, msg);
    if (msg.contribution) applyContribution(msg.contribution);
    if (msg.bossChest) applyBossChest(msg.bossChest);
    if (alreadyDead && !msg.reward) return;
    const partyEligible = Array.isArray(msg.partyXpIds) ? msg.partyXpIds.includes(myId) : !!msg.partyXpEligible;
    const isKiller = msg.killerId === myId;
    if (isKiller && !alreadyDead) {
      const p = game.player;
      p.kills = (p.kills || 0) + 1;
      if (typeof recordBestiary === 'function') recordBestiary(m, 'kill');
      if (m.elite) { p.stats.elites = (p.stats.elites || 0) + 1; if (typeof unlockAchievement === 'function') unlockAchievement('first_elite'); }
      if (m.boss) { p.stats.bossKills = (p.stats.bossKills || 0) + 1; if (typeof unlockAchievement === 'function') unlockAchievement('boss_kill'); }
      if (typeof advanceTutorial === 'function' && advanceTutorial(p, 'kill') && typeof renderTutorial === 'function') renderTutorial();
    }
    if (msg.reward) {
      applyReward(msg.reward, { x: msg.x ?? m.x, y: msg.y ?? m.y, partyEligible,
        rewardId: msg.reward.rewardId || msg.deathId || msg.eventId || null });
    } else if (serverProtocol < 2 && Number.isFinite(+msg.xp) && (isKiller || partyEligible)) {
      // Servidor atual confirma XP, mas nao registra drop. Nao inventar drop online.
      const xp = Math.max(1, Math.round(+msg.xp * (partyEligible ? 1.1 : 1)));
      if (typeof gainXp === 'function') gainXp(xp);
      if (isKiller) logSystem('Morte confirmada pelo servidor. Drop só cai quando o servidor registrar a recompensa.');
    }
    if (m.boss && !msg.reward && !msg.bossChest) toastSafe('Chefe derrotado. Baú e item visual só após registro do servidor.', 6000);
    if (typeof saveGame === 'function') saveGame();
    if (typeof updateHud === 'function') updateHud();
  }
  // Respawn sem permadeath: servidor manda cidade + HP/mana cheios.
  // Personagem, itens, XP, guild, party e ranking nao sao tocados aqui.
  function applyRespawn(msg) {
    if (!game) return;
    if (typeof msg.permadeathEnabled === 'boolean') serverPermadeathEnabled = msg.permadeathEnabled;
    if (pendingDeath) { clearTimeout(pendingDeath.timer); pendingDeath = null; }
    activeDuel = null; pendingDuelOut = null;
    const p = game.player, d = derived(p);
    p.x = num(msg.x, CITY_CENTER.x); p.y = num(msg.y, CITY_CENTER.y + 180);
    p.hp = clampNum(num(msg.hp, d.maxHp), 1, num(msg.maxHp, d.maxHp));
    p.mana = clampNum(num(msg.mana, d.maxMana), 0, num(msg.maxMana, d.maxMana));
    if (Number.isFinite(+msg.level)) p.level = clampNum(Math.round(+msg.level), 1, 999);
    if (Number.isFinite(+msg.xp)) p.xp = Math.max(0, +msg.xp);
    correction = null;
    game.dashCd = 0; game.dashTime = 0; game.skillCds = [0, 0, 0]; game.attackTimer = 0;
    game.enemyProjectiles = []; game.telegraphs = []; game.hazardZones = [];
    if (game.dome) { game.dome.inside = false; game.dome.active = false; }
    for (const m of game.monsters) if (m.state === 'chase' || m.state === 'alert') { m.state = 'return'; m.pendingAttack = null; }
    if (typeof resetHeldInput === 'function') resetHeldInput();
    if (typeof updateCamera === 'function') updateCamera(0, true);
    if (Number.isInteger(msg.revision)) serverRevision = msg.revision;
    if (typeof saveGame === 'function') saveGame(true);
    queueProfileSync(true);
    scheduleHudUpdate();
    toastSafe(msg.message || 'Você voltou para a Cidade Central. Permadeath desativado por enquanto: personagem, itens e XP intactos.', 5200);
    logSystem(msg.message || 'Respawn na Cidade Central (permadeath desativado).');
    renderPanel(true);
  }
  function dieFromServer(msg) {
    if (!game || applyingServerDeath) return;
    if (msg.type === 'respawn' || msg.permadeathEnabled === false) { applyRespawn(msg); return; }
    if (msg.duelId || msg.permadeath === false) { endDuel(msg); return; }
    if (!PERMADEATH_ENABLED || serverPermadeathEnabled === false) {
      // Servidor velho mandando death com a flag desligada aqui: nao apaga.
      // Volta para a cidade cheio e sincroniza; o servidor novo manda respawn.
      applyRespawn({ ...msg, permadeathEnabled: false });
      return;
    }
    applyingServerDeath = true;
    try { die(msg.cause || msg.source || 'servidor'); } finally { applyingServerDeath = false; }
  }

  function requestSystemSync() {
    if (!isOnline() || syncRequestedFor === myId) return;
    syncRequestedFor = myId;
    // Servidor antigo ignora mensagens desconhecidas. Novo pode responder guildState/marketState/duelState.
    if (hasCap('syncRequest')) send({ type: 'syncRequest', systems: ['guild', 'market', 'duel', 'party', 'bossChest'] });
    else { send({ type: 'guildSync' }); send({ type: 'marketSync' }); send({ type: 'duelSync' }); }
  }
  function applyCapabilities(raw) {
    const list = Array.isArray(raw) ? raw : raw && typeof raw === 'object' ? Object.keys(raw).filter(k => raw[k]) : [];
    for (const cap of list) capabilities.add(String(cap));
    if (capabilities.has('authoritative')) {
      ['authoritativeMovement', 'authoritativeCombat', 'authoritativeDamage', 'guild', 'market', 'duel'].forEach(c => capabilities.add(c));
    }
  }
  function isMyClone(p) {
    if (!p || !game) return false;
    const user = typeof currentAuthUser === 'function' ? currentAuthUser() : null;
    return !!(user && p.accountId && p.accountId === user.id && p.slotIndex === game.player.slotIndex);
  }
  function upsertRemote(p) {
    // Clone: mesma conta+slot ou mesmo nome com outro id de conexao
    // (reconexao/sessao substituida) substitui o antigo, nunca duplica.
    for (const [id, old] of [...remotes]) {
      const sameAccount = p.accountId && old.accountId === p.accountId;
      const legacyClone = !p.accountId && !old.accountId && p.name && old.name === p.name && old.slotIndex === p.slotIndex;
      if (id !== p.id && (sameAccount || legacyClone)) remotes.delete(id);
    }
    const old = remotes.get(p.id);
    // playerState enxuto (so dinamico) funde no remoto conhecido: nome/
    // classe/guild/party/maxHp vieram no welcome/playerJoined e no refresh
    // completo periodico. Ghost ausente = nao e mais fantasma.
    const merged = { ...old, ...p, tx: p.x, ty: p.y, x: old ? old.x : p.x, y: old ? old.y : p.y, hpKnown: (p.maxHp ?? old?.maxHp) > 1 };
    if (!p.ghost) delete merged.ghost;
    remotes.set(p.id, merged);
  }
  function onMessage(msg) {
    if (!msg || typeof msg.type !== 'string') return;
    if (msg.type === 'welcome') {
      myId = msg.id; myAccountId = msg.accountId || msg.userId || currentAuthUser()?.id || null;
      connectionStatus = 'conectado'; reconnectAttempts = 0; authFailed = false; sessionReplacedFlag = false;
      applyCapabilities(msg.capabilities || msg.features || msg.systems);
      if (typeof msg.permadeathEnabled === 'boolean') serverPermadeathEnabled = msg.permadeathEnabled;
      if (msg.unlockedMap && typeof setUnlockedMap === 'function') setUnlockedMap(msg.unlockedMap);
      if (Number.isFinite(+msg.onlineCount)) serverOnlineCount = +msg.onlineCount;
      remotes.clear();
      for (const p of msg.players || []) if (p.id !== myId && !isMyClone(p)) upsertRemote(p);
      for (const sm of msg.monsters || []) applyMonsterPublic(sm, true);
      if (msg.self || msg.you || msg.player) applyCorrection(msg.self || msg.you || msg.player);
      if (msg.protocol >= 2) { serverProtocol = msg.protocol; capabilities.add('authoritative'); }
      if (msg.profile) { applyAuthoritativeProfile(msg.profile); if (Number.isInteger(msg.revision)) serverRevision = msg.revision; }
      if (msg.profile?.guild !== undefined && msg.guild === undefined) applyGuildState(msg.profile.guild);
      if (msg.profile?.market !== undefined && msg.market === undefined) applyMarketState(msg.profile.market?.listings || msg.profile.market);
      if (msg.party !== undefined) { party = msg.party; partyTarget = party?.target || null; }
      if (msg.guild !== undefined) applyGuildState(msg.guild);
      if (msg.market !== undefined) applyMarketState(msg.market?.listings || msg.market);
      if (msg.duel !== undefined) applyDuelState(msg.duel);
      if (msg.bossChest) applyBossChest(msg.bossChest);
      // Welcome e a verdade do chao: drop coletado/expirado enquanto estava
      // desconectado nao pode ficar como ghost bloqueando o E para sempre.
      if (game && Array.isArray(msg.drops)) {
        game.drops = game.drops.filter(d => !d.serverDrop && !d.dropId);
        for (const d of msg.drops) applyDropToGround(d, game?.player.x, game?.player.y, { toast: false });
      }
      recoverPendingOps();
      let chatReplayed = false;
      if (Array.isArray(msg.chat) && msg.chat.length) {
        chatReplayed = true;
        const log = chatLogEl();
        const wasReading = log && !chatNearBottom(log), prevTop = log ? log.scrollTop : 0, prevUnread = chatUnread;
        if (log) log.innerHTML = '';
        for (const m of msg.chat.slice(-CHAT_LIMIT)) logChat(m.name || 'Sistema', m.text || '', { forceBottom: true, batch: true });
        if (wasReading && log) { log.scrollTop = prevTop; chatUnread = prevUnread; updateChatNewIndicator(); }
        else scrollChatToBottom();
        chatLogEl()?.classList.add('show'); scheduleChatFade();
      } // welcome vazio (restart) nao apaga o historico local
      if (!chatReplayed) logSystem('Conectado.');
      requestSystemSync();
      renderPanel(true);
    } else if (msg.type === 'playerJoined' || msg.type === 'playerState') {
      if (Number.isFinite(+msg.onlineCount)) serverOnlineCount = +msg.onlineCount;
      if (msg.player.id === myId) applyCorrection(msg.player);
      else if (!isMyClone(msg.player)) {
        upsertRemote(msg.player);
        if (activeDuel && msg.player.id === activeDuel.opponentId) {
          activeDuel.opponentHp = num(msg.player.hp, activeDuel.opponentHp);
          activeDuel.opponentMaxHp = num(msg.player.maxHp, activeDuel.opponentMaxHp);
        }
        renderPanel();
      }
    } else if (msg.type === 'onlineCount') {
      if (Number.isFinite(+msg.onlineCount) && +msg.onlineCount !== serverOnlineCount) { serverOnlineCount = +msg.onlineCount; renderPanel(); }
    } else if (msg.type === 'playerLeft') {
      remotes.delete(msg.id);
      if (Number.isFinite(+msg.onlineCount)) serverOnlineCount = +msg.onlineCount;
      if (activeDuel && msg.id === activeDuel.opponentId) { activeDuel = null; pendingDuelOut = null; }
      renderPanel();
    }
    else if (msg.type === 'mapUnlocked' || msg.type === 'bossFirstKill') {
      if (msg.unlockedMap && typeof setUnlockedMap === 'function') setUnlockedMap(msg.unlockedMap);
      if (msg.type === 'mapUnlocked') toastSafe('Mapa ' + msg.unlockedMap + ' liberado para todo o servidor. Teto de ataque: ' + (msg.attackSpeedCap || 5 * msg.unlockedMap) + 'x.', 6000);
    }
    else if (msg.type === 'selfState' || msg.type === 'moveCorrection' || msg.type === 'playerCorrection' ||
             msg.type === 'positionCorrection' || msg.type === 'authoritativeState' || msg.type === 'correction') applyCorrection(msg);
    else if (msg.type === 'vitals') { applyAuthoritativeVitals(msg); if (Number.isFinite(+msg.x)) applyCorrection(msg); }
    else if (msg.type === 'xpGain') {
      const xpId = msg.rewardId || msg.eventId || msg.id || null;
      if (!xpId || !rewardAlreadyApplied('xp:' + xpId)) {
        if (xpId) markRewardApplied('xp:' + xpId);
        const amount = num(msg.amount ?? msg.xp);
        if (game && game.player && (msg.slotIndex === undefined || msg.slotIndex === game.player.slotIndex) && Number.isFinite(+msg.level) && Number.isFinite(+msg.xp)) { const beforeLevel = game.player.level; game.player.level = +msg.level; game.player.xp = +msg.xp; if (amount > 0 && typeof addText === 'function') addText(game.player.x, game.player.y - 58, '+' + Math.round(amount * 10) / 10 + ' XP', '#ffffff'); if (game.player.level > beforeLevel) { game.player.points = (game.player.points || 0) + 5 * (game.player.level - beforeLevel); if (typeof toastSafe === 'function') toastSafe('Nível ' + game.player.level + '!', 3600); } if (typeof saveGame === 'function') saveGame(true); if (typeof updateHud === 'function') updateHud(); } else if (amount > 0 && msg.slotIndex === undefined && typeof gainXp === 'function') gainXp(amount); // XP de outro slot nunca entra no personagem atual
        if (msg.contribution) applyContribution(msg.contribution);
      }
    }
    else if (msg.type === 'dropSpawned') applyDropToGround(msg.drop || msg, game?.player.x, game?.player.y, { toast: false });
    else if (msg.type === 'dropRemoved') { if (game && msg.dropId) game.drops = game.drops.filter(d => d.dropId !== msg.dropId); }
    else if (msg.type === 'chat') logChat(msg.name || 'Sistema', msg.text || '');
    else if (msg.type === 'domeCountdown') {
      if (game) { if (msg.seconds == null) { game.dome.countdown = 10; game.dome.active = false; } else game.dome.countdown = msg.seconds; }
    }
    else if (msg.type === 'petUnlocked') {
      if (game?.account && msg.petType) {
        const pets = typeof normalizePetProgress === 'function' ? normalizePetProgress(game.account) : null;
        if (pets && !pets.unlocked[msg.petType]) { pets.unlocked[msg.petType] = true; game._petTypeCache = null; }
        toastSafe('🐾 Pet desbloqueado! Bônus total de XP: +' + Math.round((msg.xpBonus || 0) * 100) + '%.', 7000);
        if (typeof renderPets === 'function' && game.serviceId === 'pets') renderPets();
      }
    }
    else if (msg.type === 'characterRequired') {
      intentionalClose = true; authFailed = true; connectionStatus = 'escolha um personagem';
      toastSafe(msg.message || 'Escolha um personagem salvo da conta.', 7000);
      try { ws?.close(); } catch {}
      renderPanel(true);
    }
    else if (msg.type === 'partyInvite') showPartyInvite(msg);
    else if (msg.type === 'party') {
      const hadTarget = partyTarget?.netId;
      party = msg.party; partyTarget = party?.target || null;
      renderPanel();
      if (partyTarget && partyTarget.netId !== hadTarget && typeof sfx === 'function') sfx('partyMark');
      if (party && !hadTarget && !partyTarget) toastSafe('Party com ' + party.members.length + ' jogadores.');
    }
    else if (msg.type === 'attackAck') { /* ack confirma intent; suppress segue cobrindo voo local */ }
    else if (msg.type === 'profileSaved') {
      // Perfil autoritativo junto: aplica merge, nunca so a revisao (snapshot
      // velho com revisao nova apagava item/XP no proximo PUT).
      if (msg.profile) { applyAuthoritativeProfile(msg.profile); serverRevision = msg.revision; }
      // sem perfil: revisao nao avanca, proximo PUT mescla via 409 sem perder
      syncStatus = 'Conta salva no servidor'; renderPanel();
    }
    else if (msg.type === 'sessionReplaced') {
      intentionalClose = true; authFailed = true; sessionReplacedFlag = true; activeDuel = null; pendingDuelOut = null;
      toastSafe(msg.message || 'Personagem aberto em outra aba ou aparelho.', 7000);
      connectionStatus = 'aberto em outra aba'; renderPanel(true);
      try { ws?.close(); } catch {}
    }
    else if (msg.type === 'authError') {
      authFailed = true; connectionStatus = 'conta não autenticada'; clearRememberedSession(); serverToken = null;
      toastSafe(msg.message || 'Conta não autenticada no servidor.', 6000);
      syncStatus = 'Entre de novo para salvar no servidor'; renderPanel(true);
    }
    else if (msg.type === 'guildState' || msg.type === 'guildSummary' || msg.type === 'guildUpdated') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      for (const op of [...pendingOps.values()]) if (op.kind && op.kind.startsWith('guild')) finishPendingOp(op.requestId);
      applyGuildState(msg.guild ?? null);
      if (msg.message) toastSafe(msg.message);
    }
    else if (msg.type === 'guildInvite') showGuildInvite(msg);
    else if (msg.type === 'guildError' || msg.type === 'marketError' || msg.type === 'tradeError' || msg.type === 'duelError') {
      if (msg.requestId) rejectPendingOp(msg.requestId, msg.message);
      else toastSafe(msg.message || 'Servidor recusou o pedido.');
      if (msg.type === 'duelError' && pendingDuelOut) pendingDuelOut = null;
      renderPanel(true);
    }
    else if (msg.type === 'marketState' || msg.type === 'marketListings') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      applyMarketState(msg.listings || msg.market?.listings || []);
    }
    else if (msg.type === 'marketCreated' || msg.type === 'listingCreated') {
      const listing = normalizeServerListing(msg.listing);
      let op = findPendingOp(o => msg.requestId ? o.requestId === msg.requestId : o.kind === 'marketCreate');
      if (op && op.state === 'restored' && op.escrow && !removeEscrowAgain(op.escrow)) {
        toastSafe('Anúncio confirmado tarde, mas o item já tinha voltado e não foi encontrado. Cancelando anúncio para não duplicar.', 7000);
        if (listing) send({ type: 'marketCancel', listingId: listing.id, reason: 'late-confirm-item-missing' });
        finishPendingOp(op.requestId); return;
      }
      if (op) finishPendingOp(op.requestId);
      if (listing) {
        marketListings = [listing, ...marketListings.filter(l => l.id !== listing.id)];
        applyMarketState(marketListings);
        toastSafe('Anúncio confirmado pelo servidor: ' + itemLabel(listing.item, listing.quantity) + '.');
      }
    }
    else if (msg.type === 'marketCancelled' || msg.type === 'listingCancelled') {
      const op = findPendingOp(o => o.requestId === msg.requestId || o.listingId === msg.listingId);
      if (op) finishPendingOp(op.requestId);
      const listing = marketListings.find(l => l.id === msg.listingId) || normalizeServerListing(msg.listing);
      marketListings = marketListings.filter(l => l.id !== msg.listingId);
      if (game && game.market) {
        game.market.listings = (game.market.listings || []).filter(l => l.id !== msg.listingId);
        saveMarketData(game.market);
      }
      if (msg.returned) giveBundle(msg.returned);
      else if (listing) {
        if (listing.sourceType === 'potHp' || listing.sourceType === 'potMp') givePotions(listing.sourceType, listing.quantity);
        else giveItem(listing.item);
      }
      toastSafe('Anúncio cancelado e item devolvido pelo servidor.');
      renderPanel(true);
    }
    else if (msg.type === 'tradeProposal') showTradeProposal(msg);
    else if (msg.type === 'tradeProposed' || msg.type === 'tradeAccepted') {
      const op = findPendingOp(o => o.requestId === msg.requestId || o.listingId === msg.listingId);
      if (op && msg.tradeId) { op.tradeId = msg.tradeId; mirrorPending(op); }
      if (msg.type === 'tradeAccepted' || msg.requiresConfirm) {
        activeTrade = { tradeId: msg.tradeId, listingId: msg.listingId,
          giveLabel: msg.giveLabel || 'item reservado', receiveLabel: msg.receiveLabel || 'item do anúncio',
          myConfirmed: !!msg.myConfirmed, otherConfirmed: !!msg.otherConfirmed };
        panelOpen = true;
        toastSafe('Troca aceita. Confirme no painel Online para concluir dos dois lados.', 6000);
      } else toastSafe(msg.message || 'Proposta registrada. Aguardando o outro player.');
      renderPanel(true);
    }
    else if (msg.type === 'tradeConfirmState' || msg.type === 'tradeConfirmRequired') {
      activeTrade = { tradeId: msg.tradeId, listingId: msg.listingId,
        giveLabel: msg.giveLabel || activeTrade?.giveLabel || 'item reservado',
        receiveLabel: msg.receiveLabel || activeTrade?.receiveLabel || 'item do anúncio',
        myConfirmed: !!msg.myConfirmed, otherConfirmed: !!msg.otherConfirmed };
      panelOpen = true; renderPanel(true);
    }
    else if (msg.type === 'tradeCompleted') applyTradeCompleted(msg);
    else if (msg.type === 'tradeRejected' || msg.type === 'tradeCancelled' || msg.type === 'tradeExpired') {
      const op = findPendingOp(o => o.requestId === msg.requestId || (msg.tradeId && o.tradeId === msg.tradeId) ||
        (msg.listingId && o.listingId === msg.listingId && o.kind === 'tradePropose'));
      activeTrade = null;
      if (msg.tradeId) tradeProposals.delete(msg.tradeId);
      if (op) rejectPendingOp(op.requestId, msg.message || 'Troca recusada ou cancelada. Item reservado devolvido.');
      else toastSafe(msg.message || 'Troca recusada ou cancelada.');
      renderPanel(true);
    }
    else if (msg.type === 'duelInvite') showDuelInvite(msg);
    else if (msg.type === 'duelState' || msg.type === 'duelStarted') {
      if (pendingDuelOut) finishPendingOp(pendingDuelOut.requestId);
      applyDuelState('duel' in msg ? msg.duel : msg);
      if (activeDuel) toastSafe('Duelo iniciado contra ' + activeDuel.opponentName + '. Sem permadeath.', 5200);
    }
    else if (msg.type === 'duelHp') {
      if (!activeDuel) applyDuelState(msg);
      else {
        activeDuel.myHp = num(msg.myHp ?? msg.hp, activeDuel.myHp);
        activeDuel.myMaxHp = num(msg.myMaxHp ?? msg.maxHp, activeDuel.myMaxHp);
        activeDuel.opponentHp = num(msg.opponentHp, activeDuel.opponentHp);
        activeDuel.opponentMaxHp = num(msg.opponentMaxHp, activeDuel.opponentMaxHp);
        applyAuthoritativeVitals({ hp: activeDuel.myHp, maxHp: activeDuel.myMaxHp, duelId: activeDuel.duelId, permadeath: false });
      }
      renderPanel();
    }
    else if (msg.type === 'duelEnded' || msg.type === 'duelCancelled') endDuel(msg);
    else if (msg.type === 'bossChest') applyBossChest(msg.bossChest || msg);
    else if (msg.type === 'bossChestReward' || msg.type === 'bossChestClaimed') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      if (bossChest) bossChest.claimed = true;
      if (msg.profile) {
        // Perfil autoritativo ja contem o loot: aplicar uma vez, sem somar
        // reward por cima (potion/stack duplicava ou sumia no sync).
        applyAuthoritativeProfile(msg.profile);
        if (Number.isInteger(msg.revision)) serverRevision = msg.revision;
        recordLootAck(msg.lootGuardId);
        const rewardId = msg.reward?.rewardId || msg.rewardId || (msg.chestId ? 'boss-chest:' + msg.chestId : null);
        if (rewardId) markRewardApplied(rewardId);
        if (game && msg.slotIndex === game.player.slotIndex) {
          if (Number.isFinite(+msg.potHp)) game.player.potHp = Math.max(0, Math.floor(+msg.potHp));
          if (Number.isFinite(+msg.potMp)) game.player.potMp = Math.max(0, Math.floor(+msg.potMp));
        }
        if (typeof saveGame === 'function') saveGame(true);
        refreshInventoryPanels(); queueProfileSync();
      } else {
        applyReward(msg.reward || msg, { rewardId: msg.rewardId || (msg.chestId ? 'boss-chest:' + msg.chestId : null) });
      }
      toastSafe('Baú do Chefe aberto com confirmação do servidor.');
      renderPanel(true);
    }
    else if (msg.type === 'reward') applyReward(msg.reward || msg, { partyEligible: !!msg.partyXpEligible });
    else if (msg.type === 'dropClaimed' || msg.type === 'dropPickupConfirmed') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      if (game && msg.dropId) game.drops = game.drops.filter(d => d.dropId !== msg.dropId);
      if (msg.profile) {
        applyAuthoritativeProfile(msg.profile);
        if (Number.isInteger(msg.revision)) serverRevision = msg.revision;
        recordLootAck(msg.lootGuardId);
        if (msg.reward?.rewardId) markRewardApplied(msg.reward.rewardId);
        if (game && msg.slotIndex === game.player.slotIndex) {
          if (Number.isFinite(+msg.potHp)) game.player.potHp = Math.max(0, Math.floor(+msg.potHp));
          if (Number.isFinite(+msg.potMp)) game.player.potMp = Math.max(0, Math.floor(+msg.potMp));
        }
        if (typeof saveGame === 'function') saveGame(true);
        if (typeof updateHud === 'function') updateHud();
        refreshInventoryPanels(); queueProfileSync();
      } else if (msg.reward) applyReward(msg.reward, {});
      else if (msg.drop) {
        const drop = msg.drop;
        if (drop.type === 'potHp' || drop.type === 'potMp') givePotions(drop.type, drop.quantity || 1);
        else if (drop.item) giveItem(drop.item);
        if (typeof saveGame === 'function') saveGame(true);
        refreshInventoryPanels();
      }
      const label = msg.label || msg.reward?.items?.[0]?.name || 'Drop';
      const potionCount = /Poção de HP/.test(label) && game ? ' Agora você tem ' + game.player.potHp + '.' :
        /Poção de Mana/.test(label) && game ? ' Agora você tem ' + game.player.potMp + '.' : '';
      toastSafe('Pegou ' + label + '.' + potionCount);
    }
    else if (msg.type === 'dropRejected') {
      if (msg.requestId) rejectPendingOp(msg.requestId, msg.message || 'Servidor não liberou esse drop.');
      if (game && msg.dropId) {
        // Ghost (ja coletado por outro) e expirado saem da lista local, senao
        // o E tenta o mesmo drop morto toda vez e nunca pega o do lado.
        if (/não encontrado|expirou/i.test(msg.message || '')) game.drops = game.drops.filter(d => d.dropId !== msg.dropId);
        else {
          const drop = game.drops.find(d => d.dropId === msg.dropId);
          if (drop) drop.claimPending = false;
        }
      }
    }
    else if (msg.type === 'playerHp' || msg.type === 'playerDamage' || msg.type === 'damageConfirmed') {
      applyAuthoritativeVitals(msg);
      if (msg.attackerId && activeDuel && msg.attackerId === activeDuel.opponentId) renderPanel();
    }
    else if (msg.type === 'respawn') applyRespawn(msg);
    else if (msg.type === 'playerDead' || msg.type === 'deathConfirmed' || msg.type === 'death') {
      if (msg.playerId && msg.playerId !== myId) logSystem((msg.name || 'Um jogador') + (!PERMADEATH_ENABLED || serverPermadeathEnabled === false ? ' caiu e voltou para a Cidade Central.' : ' morreu. Personagem apagado.'));
      else dieFromServer(msg);
    }
    else if (msg.type === 'monsterTelegraph') {
      const m = monsterByNetId(msg.netId);
      if (m && game && Array.isArray(game.telegraphs)) {
        const duration = Math.max(.2, (msg.durationMs || 550) / 1000);
        game.telegraphs.push(msg.ranged
          ? { shape: 'line', x: msg.mx, y: msg.my, x2: msg.x, y2: msg.y, line: true, width: 42, timer: duration, duration, monster: m, color: '192,132,252', patternId: 'onlineShot', label: 'TIRO', damageMult: 0, snapshotX: msg.x, snapshotY: msg.y, threatened: false }
          : { shape: 'circle', x: msg.x, y: msg.y, r: msg.r || 88, timer: duration, duration, monster: m, color: '239,68,68', patternId: 'onlineStrike', label: 'GOLPE', damageMult: 0, snapshotX: msg.x, snapshotY: msg.y, threatened: false });
        m.attackStartedAt = Date.now(); m.attackImpactAt = Date.now() + duration * 1000; m.attackAnimUntil = m.attackImpactAt + 340;
      }
    }
    else if (msg.type === 'enemyProjectile') {
      if (game && Array.isArray(game.enemyProjectiles)) game.enemyProjectiles.push({ x: msg.x, y: msg.y, vx: msg.vx, vy: msg.vy, r: msg.r || 10, life: (msg.lifeMs || 1600) / 1000, damage: 0, visualOnly: true, color: '#c084fc' });
    }
    else if (msg.type === 'monsterHp' || msg.type === 'monsterState') {
      const m = monsterByNetId(msg.netId);
      if (m && (!m.dead || +msg.hp > 0)) {
        if (+msg.hp > 0) m.dead = false; // respawn que nao vimos revive aqui
        if (Number.isFinite(+msg.hp)) m.hp = +msg.hp;
        if (Number.isFinite(+msg.maxHp)) m.maxHp = +msg.maxHp;
        if (Number.isFinite(+msg.x)) m.netX = +msg.x;
        if (Number.isFinite(+msg.y)) m.netY = +msg.y;
        if (msg.state) m.state = msg.state;
        m.lastHitAt = Date.now(); m.hurtUntil = Date.now() + 180;
        if (typeof addText === 'function' && game?.player) {
          const diff = (m.level || 0) - (game.player.level || 0);
          if (!msg.contributionOnly && (msg.miss || +msg.damage === 0)) addText(m.x, m.y - m.radius - 14, diff > 0 ? 'NÍVEL ALTO: RESISTIU' : 'ERROU', diff > 0 ? '#fb923c' : '#d1d5db', 14, 1.05);
          else if (Number.isFinite(+msg.damage) && +msg.damage > 0) {
            if (diff > 0 && Date.now() - (game.lastLevelWallTextAt || 0) > 1600) { game.lastLevelWallTextAt = Date.now(); addText(m.x, m.y - m.radius - 40, 'NÍVEL ALTO: DANO REDUZIDO', '#fb923c', 12, 1.1); }
            addText(m.x + (Math.random() * 24 - 12), m.y - m.radius - 14, (msg.pet ? '🐾 ' : '') + (msg.crit ? 'CRÍTICO ' : '') + Math.round(+msg.damage), msg.pet ? '#bef264' : msg.crit ? '#fde047' : diff > 0 ? '#fb923c' : '#ffffff', msg.crit ? 21 : 15, msg.crit ? 1.35 : 1.05);
            if (typeof burst === 'function') burst(m.x, m.y, msg.crit ? '#fde047' : m.color, msg.crit ? 22 : 9);
            if (typeof sfx === 'function') sfx(msg.crit ? 'crit' : 'hit');
          }
        }
      }
      if (msg.contribution) applyContribution(msg.contribution);
    }
    else if (msg.type === 'monsterSync') applyMonsterPublic(msg.monster || msg);
    else if (msg.type === 'monsterDead') applyMonsterDead(msg);
    else if (msg.type === 'monsterRespawn') {
      const m = applyMonsterPublic(msg.monster || msg, true);
      if (m) { m.dead = false; m.respawn = 0; m.state = 'idle'; }
    }
    else if (msg.type === 'rateLimit' || msg.type === 'rateLimited') {
      const retryMs = num(msg.retryAfterMs, num(msg.retryAfter, 2) * 1000);
      rateLimitedUntil = Date.now() + clampNum(retryMs, 500, 30000);
      if (msg.requestId) rejectPendingOp(msg.requestId, msg.message || 'Muitos pedidos. Item reservado devolvido.');
      toastSafe(msg.message || 'Muitos pedidos em pouco tempo. Pausa curta para não travar o servidor.', 5200);
      logSystem(msg.message || 'Rate limit do servidor.');
    }
    else if (msg.type === 'info' || msg.type === 'notice' || msg.type === 'serverMessage' || msg.type === 'toast') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      toastSafe(msg.message || msg.text || '');
      if (msg.message || msg.text) logSystem(msg.message || msg.text);
    }
    else if (msg.type === 'error') {
      if (msg.requestId) rejectPendingOp(msg.requestId, msg.message);
      else { toastSafe(msg.message || 'Erro do servidor.'); logSystem(msg.message || 'Erro do servidor.'); }
    }
  }
  function scheduleReconnect() {
    if (!game || authFailed || intentionalClose) return;
    clearTimeout(reconnectTimer);
    reconnectAttempts++;
    const delay = Math.min(15000, 1200 * Math.pow(1.7, reconnectAttempts - 1)) + Math.random() * 1500;
    connectionStatus = 'reconectando em ' + Math.ceil(delay / 1000) + 's';
    renderPanel(true);
    reconnectTimer = setTimeout(() => { joinedFor = null; connect(); }, delay);
  }
  async function connect() {
    if (!game || joinedFor === game.player) return;
    if (ws && (ws.readyState === 0 || ws.readyState === 1)) return;
    joinedFor = game.player;
    intentionalClose = false;
    connectionStatus = 'conectando';
    renderPanel(true);
    await syncProfileNow();
    if (!game || joinedFor !== game.player) return;
    game.monsters.forEach((m, i) => { if (!m.netId) m.netId = 'm' + i; });
    const proto = location.protocol === 'https:' ? 'wss:' : 'ws:';
    const socket = new WebSocket(proto + '//' + location.host + '/ws');
    ws = socket;
    // Sem timeout, socket preso em CONNECTING (servidor acordando/rede
    // morta) nunca dispara close, nunca reconecta e isConnecting bloqueia
    // dano/coleta/guild para sempre. 15s cobre wake do plano gratuito.
    const connectTimeout = setTimeout(() => {
      if (ws === socket && !myId) { try { socket.close(); } catch {} }
    }, 15000);
    socket.addEventListener('close', () => clearTimeout(connectTimeout), { once: true });
    socket.onopen = () => {
      if (!game) return;
      const p = game.player, user = typeof currentAuthUser === 'function' ? currentAuthUser() : null;
      const pet = typeof ensurePetState === 'function' ? ensurePetState() : null;
      // HP/nivel nao vao como verdade. Servidor deve carregar personagem pela conta e slot.
      send({ type: 'join', token: serverToken, account: user ? user.login : '', slotIndex: p.slotIndex,
        name: p.name, classId: p.classId, predicted: { x: p.x, y: p.y }, x: p.x, y: p.y,
        facing: typeof anim24QuantizeAngle==='function'?anim24QuantizeAngle(p.facing||0):p.facing||0, moveAngle: typeof anim24QuantizeAngle==='function'?anim24QuantizeAngle(p.moveAngle ?? p.facing ?? 0):p.moveAngle ?? p.facing ?? 0, aimAngle: p.aimAngle ?? p.facing ?? 0,
        petType: pet?.type || null, petX: pet?.x || p.x, petY: pet?.y || p.y,
        petFacing: pet?.facing || 0, petMoving: !!pet?.moving,
        petAttacking: !!pet && Date.now() < pet.attackAnimUntil });
    };
    socket.onmessage = e => { if (ws !== socket) return; try { onMessage(JSON.parse(e.data)); } catch {} };
    socket.onerror = () => { if (ws !== socket) return; connectionStatus = 'erro de conexão'; renderPanel(true); };
    socket.onclose = () => {
      if (ws !== socket) return; // socket substituido: nao mexe na sessao nova
      ws = null;
      const wasOnline = !!myId;
      myId = null; party = null; partyTarget = null; remotes.clear(); syncRequestedFor = null; activeDuel = null; pendingDuelOut = null; serverOnlineCount = null;
      // Guild/mercado/duelo nao sao apagados no disconnect. Duelo ativo fica aguardando servidor.
      connectionStatus = authFailed ? 'conta não autenticada' : 'desconectado';
      if (wasOnline && game && !authFailed) { toastSafe('Conexão caiu. Reconectando sem apagar guild, anúncios ou baú.', 5200); logSystem('Conexão caiu. Reconectando...'); }
      renderPanel(true);
      scheduleReconnect();
    };
  }

  const originalStartGame = startGame;
  startGame = function (player) {
    if (ws) { intentionalClose = true; try { ws.close(); } catch {} ws = null; }
    joinedFor = null; myId = null; remotes.clear(); serverOnlineCount = null;
    originalStartGame(player);
    authFailed = false; intentionalClose = false;
    party = null; partyTarget = null; activeDuel = null; pendingDuelOut = null; activeTrade = null;
    bossChest = null; bossContribution = null; correction = null; pendingDeath = null; predictedBySeq.clear();
    guildState = game.guild && game.guild.server ? game.guild : null;
    recoverPendingOps();
    setTimeout(connect, 50);
    renderPanel(true);
  };
  const originalKillMonster = killMonster;
  killMonster = function (m) {
    if (isOnline() || isConnecting()) {
      // Online, morte e recompensa so existem com monsterDead/reward do servidor.
      if (m && !m.dead) m.hp = Math.max(1, m.hp);
      return;
    }
    return originalKillMonster(m);
  };
  const originalDamageMonster = damageMonster;
  damageMonster = function (m, amount, crit, opts = {}) {
    if (!isOnline() && !isConnecting()) return originalDamageMonster(m, amount, crit, opts);
    if (!game || !m || m.dead) return;
    if (activeDuel) {
      toastSafe('Em duelo, só o duelista pode ser atacado. Mire nele.');
      return;
    }
    if (!m.netId) m.netId = 'm' + game.monsters.indexOf(m);
    const kind = opts.pet ? 'pet' : opts.skill ? 'skill' : 'basic';
    if (serverProtocol >= 2 && kind !== 'pet' && (Date.now() < (suppressMonsterIntentUntilByKind?.[kind] || 0))) { // pet envia intent: antes dano zero online
      m.state = 'chase'; m.lastHitAt = Date.now(); m.hurtUntil = Date.now() + 180;
      return;
    }
    const skillIndex = opts.skillIndex ?? (kind === 'skill' && /^skill\d$/.test(game.attackKind || '') ? Number(game.attackKind.slice(5)) : null);
    m.state = 'chase'; m.lastHitAt = Date.now(); m.hurtUntil = Date.now() + 180;
    if (typeof markCombat === 'function') markCombat();
    if (typeof burst === 'function') burst(m.x, m.y, crit ? '#fde047' : m.color, crit ? 18 : 7);
    if (typeof sfx === 'function') sfx(crit ? 'crit' : 'hit');
    const payload = { seq: ++seq, netId: m.netId, kind, skillIndex, aimAngle: aimAngleNow(),
      target: { x: m.x, y: m.y }, predicted: { x: game.player.x, y: game.player.y } };
    if (serverProtocol >= 2 || hasCap('authoritativeCombat') || hasCap('attackIntent')) {
      send({ type: kind === 'skill' ? 'skill' : 'attack', ...payload, targetId: m.netId, index: skillIndex });
    } else {
      // Degradacao servidor atual: mesmo monsterHit, enriquecido como intencao.
      // damage/xp/maxHp sao legados para ele responder; servidor novo deve ignorar como verdade.
      send({ type: 'monsterHit', ...payload, damage: Math.max(0, num(amount)), crit: !!crit,
        maxHp: m.maxHp, xp: m.xp, level: m.level, boss: !!m.boss, elite: !!m.elite, x: m.x, y: m.y });
    }
  };
  const originalDamagePlayer = damagePlayer;
  damagePlayer = function (amount, source = 'monstro', sourceLevel = null) {
    if (!isOnline() && !isConnecting()) return originalDamagePlayer(amount, source, sourceLevel);
    if (!game) return;
    if (typeof inCity === 'function' && inCity(game.player)) return;
    if (serverProtocol >= 2 && isOnline()) {
      game.hurtUntil = Date.now() + 260; game.hurtAt = Date.now();
      if (typeof markCombat === 'function') markCombat();
      if (typeof sfx === 'function') sfx('hurt');
      return;
    }
    const beforeHp = game.player.hp;
    send({ type: 'playerDamageIntent', seq: ++seq, amount: num(amount), source: String(source || 'monstro'),
      sourceLevel, predicted: { x: game.player.x, y: game.player.y } });
    // Previsao local compativel: mostra dano, mas nao mata sem servidor ou sem prazo de degradacao.
    const originalDieRef = die;
    die = function () {};
    try { originalDamagePlayer(amount, source, sourceLevel); } finally { die = originalDieRef; }
    if (!game) return;
    if (game.player.hp <= 0) {
      game.player.hp = 1;
      if (typeof updateHud === 'function') updateHud();
      if (!pendingDeath) {
        const lethalSource = source;
        const timer = setTimeout(() => {
          pendingDeath = null;
          if (!game) return;
          if (hasCap('authoritativeDamage') && isOnline()) {
            toastSafe('Servidor ainda não confirmou o dano fatal. Você segue com 1 de HP até a resposta.', 6000);
            game.player.hp = Math.max(1, game.player.hp);
            return;
          }
          // Servidor antigo ignora playerDamageIntent. Com permadeath
          // desativado, die() local so volta para a cidade cheio; com a
          // flag ligada, permadeath nao pode ser burlado offline dele.
          die(lethalSource);
        }, 1400);
        pendingDeath = { source: lethalSource, timer, at: Date.now(), beforeHp };
        toastSafe('Dano fatal aguardando confirmação do servidor...', 2200);
      }
    }
  };
  const originalDie = die;
  die = function (source) {
    const dead = game && game.player ? { name: game.player.name, slotIndex: game.player.slotIndex } : null;
    if (pendingDeath) { clearTimeout(pendingDeath.timer); pendingDeath = null; }
    const result = originalDie(source);
    if (!PERMADEATH_ENABLED || serverPermadeathEnabled === false) {
      // Sem permadeath: originalDie ja voltou para a cidade cheio (solo/
      // degradacao) ou o respawn do servidor cuidou disso. Party, guild,
      // trade e personagem ficam; nada de playerDead para o servidor.
      activeDuel = null; pendingDuelOut = null;
      queueProfileSync(true);
      renderPanel(true);
      return result;
    }
    // Permadeath apaga personagem. Conta, bau, guild, anuncios e pets ficam no perfil/conta.
    party = null; partyTarget = null; activeDuel = null; pendingDuelOut = null; activeTrade = null;
    if (dead && !applyingServerDeath) {
      send({ type: 'playerDead', name: dead.name, slotIndex: dead.slotIndex, cause: String(source || ''), seq: ++seq });
    }
    queueProfileSync(true);
    renderPanel(true);
    return result;
  };
  function duelAimOk() {
    if (!game || !activeDuel) return false;
    const opponent = remotes.get(activeDuel.opponentId);
    if (!opponent) return false;
    const p = game.player, ang = aimAngleNow();
    const toOpponent = Math.atan2(opponent.y - p.y, opponent.x - p.x);
    const diff = Math.abs(((toOpponent - ang + Math.PI * 3) % (Math.PI * 2)) - Math.PI);
    const range = (p.classId === 'warrior' || p.classId === 'priest') ? 240 : 680;
    return Math.hypot(opponent.x - p.x, opponent.y - p.y) <= range && diff < .55;
  }
  function sendDuelAttack(kind, skillIndex = null) {
    if (!activeDuel) return false;
    if (!duelAimOk()) { toastSafe('Mire no duelista para atacar. Sem friendly fire fora do duelo.'); return false; }
    return sendGuarded({ type: 'duelAttack', seq: ++seq, duelId: activeDuel.duelId,
      targetId: activeDuel.opponentId, kind, skillIndex, aimAngle: aimAngleNow(),
      predicted: { x: game.player.x, y: game.player.y } });
  }
  const originalBasicAttack = basicAttack;
  basicAttack = function () {
    if (!activeDuel && serverProtocol >= 2 && isOnline()) {
      const target = typeof aimTarget === 'function' ? aimTarget() : null;
      const sent = send({ type: 'attack', seq: ++seq, netId: target?.netId || null, targetId: target?.netId || null,
        kind: 'basic', aimAngle: aimAngleNow(), target: target ? { x: target.x, y: target.y } : null, predicted: { x: game.player.x, y: game.player.y } });
      if (sent) { const win = (game.player.classId === 'warrior' || game.player.classId === 'priest') ? 400 : 1150; suppressMonsterIntentKind = 'basic'; suppressMonsterIntentUntil = Date.now() + win; suppressMonsterIntentUntilByKind.basic = Date.now() + win; }
      return originalBasicAttack();
    }
    if (!activeDuel) return originalBasicAttack();
    if (!game || game.paused) return;
    const p = game.player, ang = aimAngleNow(), d = derived(p);
    game.attackTimer = d.rate; game.attackAnim = .34; game.attackKind = 'basic';
    p.facing = ang; p.aimAngle = ang;
    if (typeof markCombat === 'function') markCombat();
    if (typeof spawnAttackFx === 'function') spawnAttackFx(ang);
    if (typeof sfx === 'function') sfx('attack_' + p.classId);
    sendDuelAttack('basic');
  };
  const originalUseSkill = useSkill;
  useSkill = function (i) {
    if (!activeDuel && serverProtocol >= 2 && isOnline()) {
      if (!game || game.paused) return;
      const p = game.player, skill = SKILLS[p.classId]?.[i];
      if (!skill) return;
      const unlock = typeof skillUnlockLevel === 'function' ? skillUnlockLevel(i, p.accelerated) : 1;
      if (p.level < unlock || game.skillCds[i] > 0 || p.mana < skill.mana) return originalUseSkill(i);
      if (typeof inCity === 'function' && inCity(p) && !(p.classId === 'priest' && i < 2)) return originalUseSkill(i);
      const target = typeof aimTarget === 'function' ? aimTarget() : null;
      const cursor = typeof screenToWorld === 'function' ? screenToWorld() : { x: p.x, y: p.y };
      const sent = send({ type: 'skill', seq: ++seq, skillIndex: i, index: i, netId: target?.netId || null,
        targetId: target?.netId || null, kind: 'skill', aimAngle: aimAngleNow(), target: target ? { x: target.x, y: target.y } : null,
        x: cursor.x, y: cursor.y,
        predicted: { x: game.player.x, y: game.player.y } });
      if (sent) { suppressMonsterIntentKind = 'skill'; suppressMonsterIntentUntil = Date.now() + 2000; suppressMonsterIntentUntilByKind.skill = Date.now() + 2000; }
      return originalUseSkill(i);
    }
    if (!activeDuel) return originalUseSkill(i);
    if (!game || game.paused) return;
    const p = game.player, skill = SKILLS[p.classId][i];
    const unlock = typeof skillUnlockLevel === 'function' ? skillUnlockLevel(i, p.accelerated) : 1;
    if (p.level < unlock) return toastSafe(skill.name + ' libera no nível ' + unlock + '.');
    if (game.skillCds[i] > 0) return;
    if (p.mana < skill.mana) return (typeof deniedFeedback==='function'?deniedFeedback('mana','skill'+i):toastSafe('Mana insuficiente.'));
    if (!duelAimOk()) { toastSafe('Mire no duelista para usar a habilidade nele.'); return; }
    p.mana -= skill.mana; game.skillCds[i] = skill.cd;
    const ang = aimAngleNow(); p.facing = ang; p.aimAngle = ang;
    game.attackAnim = .42; game.attackKind = 'skill' + i;
    if (typeof markCombat === 'function') markCombat();
    if (typeof ringFx === 'function' && typeof CLASSES !== 'undefined') ringFx(p.x, p.y, CLASSES[p.classId].color, 86 + i * 22);
    if (typeof showSkillSplash === 'function') showSkillSplash(skill);
    if (typeof spawnSkillFx === 'function') spawnSkillFx(i);
    if (typeof sfx === 'function') sfx('skill_' + p.classId);
    sendDuelAttack('skill', i);
    if (typeof updateHud === 'function') updateHud();
  };
  const originalUsePotion = usePotion;
  usePotion = function (kind) {
    if (serverProtocol >= 2 && isOnline()) {
      if (!game || game.paused) return;
      const key = kind === 'mp' || kind === 'potMp' ? 'potMp' : 'potHp';
      const cdKey = key === 'potHp' ? 'potHpCd' : 'potMpCd';
      if ((game[cdKey] || 0) > 0) return toastSafe('Poção em cooldown (10s).');
      // Decrementa na hora para HUD/inventario nao mentirem; vitals do
      // servidor corrige o contador exato se o espelho local estiver velho.
      if ((game.player[key] || 0) > 0) {
        game.player[key]--;
        game[cdKey] = 10;
        if (typeof saveGame === 'function') saveGame(true);
        if (typeof updateHud === 'function') updateHud();
        refreshInventoryPanels();
      }
      sendGuarded({ type: 'usePotion', kind, seq: ++seq });
      return;
    }
    return originalUsePotion(kind);
  };
  // Drop reservado para outro (5s do dono, bau de Boss 600s) nao e pegavel:
  // servidor manda ownerAccountId opaco no dropPublic. Sem pular ele, o E e
  // o clique tentavam o drop alheio e ignoravam o pegavel do lado.
  function isReservedForOther(drop) {
    if (!drop || !(drop.reservedUntil > Date.now())) return false;
    if (drop.ownerAccountId && myAccountId) return drop.ownerAccountId !== myAccountId;
    if (drop.ownerId && myId) return drop.ownerId !== myId;
    return false;
  }
  function isDropExpired(drop) {
    // Folga de 5s para relogio do cliente adiantado nao apagar drop valido;
    // a recusa do servidor remove o ghost de verdade.
    return !!(drop && drop.expiresAt && drop.expiresAt < Date.now() - 5000);
  }
  function dropClaimable(drop) {
    return !!(drop && drop.serverDrop && drop.dropId && !drop.claimPending && !isReservedForOther(drop) && !isDropExpired(drop));
  }
  const originalPickupDrop = pickupDrop;
  pickupDrop = function (targetDrop = null, opts = {}) {
    if (!game || (!isOnline() && !isConnecting())) return originalPickupDrop(targetDrop);
    const p = game.player;
    const tried = opts.tried || new Set();
    const autoNext = !!opts.autoNext || !targetDrop; // E: tenta o proximo se recusar
    game.drops = game.drops.filter(d => !isDropExpired(d));
    let best = targetDrop || null;
    if (best && !dropClaimable(best)) {
      // Clique numa pilha: drop reservado/pendente por cima nao bloqueia o
      // pegavel encostado nele.
      const pile = game.drops.filter(d => dropClaimable(d) && !tried.has(d.dropId)
        && Math.hypot(d.x - best.x, d.y - best.y) <= 96 && Math.hypot(d.x - p.x, d.y - p.y) <= 140)
        .sort((a, b) => Math.hypot(a.x - best.x, a.y - best.y) - Math.hypot(b.x - best.x, b.y - best.y))[0];
      if (pile) best = pile;
      else {
        if (isReservedForOther(best)) toastSafe('Esse drop está reservado para outro jogador.');
        else if (best.claimPending) toastSafe('Coleta aguardando confirmação do servidor.');
        else if (!best.serverDrop || !best.dropId) toastSafe('Drop aguardando confirmação do servidor.');
        return false;
      }
    }
    if (!best) {
      let bestDist = 141;
      for (const drop of game.drops) {
        if (!dropClaimable(drop) || tried.has(drop.dropId)) continue;
        const d = Math.hypot(drop.x - p.x, drop.y - p.y);
        if (d < bestDist) { bestDist = d; best = drop; }
      }
      if (!best) {
        if (!opts.chained) {
          const near = game.drops.find(drop => Math.hypot(drop.x - p.x, drop.y - p.y) <= 140);
          if (near?.claimPending) toastSafe('Coleta aguardando confirmação do servidor.');
          else if (near && isReservedForOther(near)) toastSafe('Esse drop está reservado para outro jogador.');
        }
        return false;
      }
    } else if (Math.hypot(best.x - p.x, best.y - p.y) > 140) {
      toastSafe('Chegue mais perto do drop para pegar.');
      return false;
    }
    best.claimPending = true;
    tried.add(best.dropId);
    const req = requestId('drop');
    startPendingOp({ requestId: req, kind: 'dropPickup', timeoutMs: 9000,
      timeoutMessage: 'Servidor não confirmou a coleta. Drop continua no chão.',
      onExpire: () => { best.claimPending = false; },
      onReject: message => {
        best.claimPending = false;
        // Equipamento recusado por lotacao/reserva nao pode esconder a pocao
        // do lado: E segue para o proximo pegavel (max 10 tentativas).
        if (!autoNext || tried.size >= 10) return false;
        if (!/cheios|reservado|não encontrado|expirou|longe demais/i.test(message || '')) return false;
        return pickupDrop(null, { tried, autoNext: true, chained: true }) === true;
      } });
    if (!sendGuarded({ type: serverProtocol >= 2 ? 'pickupDrop' : 'dropPickup', requestId: req, dropId: best.dropId })) {
      finishPendingOp(req); best.claimPending = false;
      return false;
    }
    return true;
  };
  // E perto de NPC com so drop alheio no chao abre o NPC, nao fica preso
  // tentando o drop reservado.
  if (typeof interactOrPickup === 'function') {
    const originalInteractOrPickup = interactOrPickup;
    interactOrPickup = function () {
      if (game && !game.paused && (isOnline() || isConnecting())) {
        const p = game.player;
        const claimableNear = game.drops.some(d => dropClaimable(d) && Math.hypot(d.x - p.x, d.y - p.y) <= 140);
        if (!claimableNear && typeof nearestNpc === 'function' && typeof inCity === 'function' && inCity(p)) {
          const npc = nearestNpc(p);
          if (npc && typeof openService === 'function') {
            if (typeof advanceTutorial === 'function' && advanceTutorial(p, 'npc') && typeof renderTutorial === 'function') renderTutorial();
            return openService(npc.id);
          }
        }
      }
      return originalInteractOrPickup();
    };
  }

  // NPCs locais continuam existindo, mas online as acoes reais vao para o servidor.
  function onlineSystemsBlocked() {
    if (isOnline()) return false;
    if (isConnecting()) { toastSafe('Reconectando. Ação real aguarda o servidor para não duplicar item ou guild.'); return true; }
    return false;
  }
  if (typeof doCreateGuild === 'function') {
    const originalDoCreateGuild = doCreateGuild;
    doCreateGuild = function () {
      if (!isOnline() && !isConnecting()) return originalDoCreateGuild();
      if (onlineSystemsBlocked()) return;
      createServerGuild(document.getElementById('guildName')?.value, document.getElementById('guildEmblem')?.value);
    };
  }
  if (typeof doJoinGuild === 'function') {
    const originalDoJoinGuild = doJoinGuild;
    doJoinGuild = function () {
      if (!isOnline() && !isConnecting()) return originalDoJoinGuild();
      toastSafe('Guild real entra por convite de oficial ou líder. Peça convite pelo painel Online.');
    };
  }
  if (typeof doLeaveGuild === 'function') {
    const originalDoLeaveGuild = doLeaveGuild;
    doLeaveGuild = function () {
      if (!isOnline() && !isConnecting()) return originalDoLeaveGuild();
      if (onlineSystemsBlocked()) return;
      if (typeof uxConfirm === 'function') uxConfirm('Sair da guild?', 'Você perde o cargo e precisa de novo convite para voltar.', 'Sair', () => guildAction('guildLeave', {}));
      else guildAction('guildLeave', {});
    };
  }
  if (typeof doDissolveGuild === 'function') {
    const originalDoDissolveGuild = doDissolveGuild;
    doDissolveGuild = function () {
      if (!isOnline() && !isConnecting()) return originalDoDissolveGuild();
      if (onlineSystemsBlocked()) return;
      if (typeof uxConfirm === 'function') uxConfirm('Dissolver guild?', 'A guild acaba para todos os membros. Isso não tem volta.', 'Dissolver', () => guildAction('guildDissolve', {}));
      else guildAction('guildDissolve', {});
    };
  }
  if (typeof doAddGuildTestMember === 'function') {
    const originalDoAddGuildTestMember = doAddGuildTestMember;
    doAddGuildTestMember = function () {
      if (!isOnline() && !isConnecting()) return originalDoAddGuildTestMember();
      toastSafe('Membro teste local não entra em guild real. Convide um jogador online.');
    };
  }
  if (typeof doRemoveGuildTestMember === 'function') {
    const originalDoRemoveGuildTestMember = doRemoveGuildTestMember;
    doRemoveGuildTestMember = function (index) {
      if (!isOnline() && !isConnecting()) return originalDoRemoveGuildTestMember(index);
      toastSafe('Guild real é alterada pelo servidor no painel Online.');
    };
  }
  function readVendorWant(suffix) {
    return { id: document.getElementById('marketWant' + suffix)?.value || 'potHp',
      quantity: clampNum(Math.floor(num(document.getElementById('marketWantQty' + suffix)?.value, 1)), 1, 100) };
  }
  if (typeof doCreatePotionListing === 'function') {
    const originalDoCreatePotionListing = doCreatePotionListing;
    doCreatePotionListing = function (kind) {
      if (!isOnline() && !isConnecting()) return originalDoCreatePotionListing(kind);
      if (onlineSystemsBlocked()) return;
      const suffix = kind === 'potHp' ? 'PotHp' : 'PotMp';
      const escrow = takePotionEscrow(kind, document.getElementById('marketQty' + suffix)?.value);
      if (!createServerListing(escrow, readVendorWant(suffix)) && escrow) restoreEscrow(escrow);
      if (typeof refreshService === 'function') refreshService('vendor');
    };
  }
  if (typeof doCreateItemListing === 'function') {
    const originalDoCreateItemListing = doCreateItemListing;
    doCreateItemListing = function (index) {
      if (!isOnline() && !isConnecting()) return originalDoCreateItemListing(index);
      if (onlineSystemsBlocked()) return;
      const escrow = takeInventoryEscrow(index, document.getElementById('marketQty-' + index)?.value);
      if (!createServerListing(escrow, readVendorWant('-' + index)) && escrow) restoreEscrow(escrow);
      if (typeof refreshService === 'function') refreshService('vendor');
    };
  }
  if (typeof doCreateSelectedListing === 'function') {
    const originalDoCreateSelectedListing = doCreateSelectedListing;
    doCreateSelectedListing = function () {
      if (!isOnline() && !isConnecting()) return originalDoCreateSelectedListing();
      if (onlineSystemsBlocked()) return;
      const sel = (typeof uiState !== 'undefined' && uiState.marketCreate) || { kind: 'item', index: 0 };
      const qty = document.getElementById('marketQtySel')?.value;
      const want = { id: (typeof uiState !== 'undefined' && uiState.marketWantId) || 'potHp',
        quantity: clampNum(Math.floor(num(document.getElementById('marketWantQtySel')?.value, 1)), 1, 100) };
      const escrow = sel.kind === 'potion' ? takePotionEscrow(sel.potion, qty) : takeInventoryEscrow(sel.index, qty);
      if (!createServerListing(escrow, want) && escrow) restoreEscrow(escrow);
      if (typeof refreshService === 'function') refreshService('vendor');
    };
  }
  if (typeof doCancelListing === 'function') {
    const originalDoCancelListing = doCancelListing;
    doCancelListing = function (id) {
      if (!isOnline() && !isConnecting()) return originalDoCancelListing(id);
      if (onlineSystemsBlocked()) return;
      const listing = currentListings().find(l => l.id === id) || (game.market.listings || []).find(l => l.id === id);
      cancelServerListing(listing);
    };
  }
  if (typeof doAcceptTrade === 'function') {
    const originalDoAcceptTrade = doAcceptTrade;
    doAcceptTrade = function (id) {
      if (!isOnline() && !isConnecting()) return originalDoAcceptTrade(id);
      if (onlineSystemsBlocked()) return;
      const listing = currentListings().find(l => l.id === id) || (game.market.listings || []).find(l => l.id === id);
      if (!listing || listing.simulated || !listing.serverListing) {
        toastSafe('Esse anúncio não é real do servidor. Troca online só com anúncio confirmado.');
        return;
      }
      proposeTrade(listing);
      panelOpen = true; renderPanel(true);
    };
  }
  if (typeof doAcceptOwnBySimulated === 'function') {
    const originalDoAcceptOwnBySimulated = doAcceptOwnBySimulated;
    doAcceptOwnBySimulated = function (id) {
      if (!isOnline() && !isConnecting()) return originalDoAcceptOwnBySimulated(id);
      toastSafe('Player teste simulado não aceita troca no multiplayer real.');
    };
  }

  const originalDraw = draw;
  draw = function () {
    originalDraw();
    if (!game || (!remotes.size && !partyTarget && !activeDuel)) return;
    const cam = game.camera;
    ctx.save(); ctx.translate(-cam.x, -cam.y);
    if (partyTarget && game.monsters) {
      const marked = game.monsters.find(m => m.netId === partyTarget.netId && !m.dead);
      if (marked) {
        const pulse = 1 + Math.sin(Date.now() / 150) * .08;
        ctx.save(); ctx.translate(marked.x, marked.y - marked.radius - 54 + Math.sin(Date.now() / 220) * 4); ctx.scale(pulse, pulse);
        ctx.fillStyle = '#facc15'; ctx.strokeStyle = '#713f12'; ctx.lineWidth = 2; ctx.shadowColor = '#facc15'; ctx.shadowBlur = 14;
        ctx.beginPath(); ctx.moveTo(0, 18); ctx.lineTo(-13, -8); ctx.lineTo(13, -8); ctx.closePath(); ctx.fill(); ctx.stroke();
        ctx.shadowBlur = 6; ctx.font = 'bold 13px Georgia'; ctx.textAlign = 'center'; ctx.fillStyle = '#fff7d6';
        ctx.fillText('ALVO DA PARTY', 0, -16); ctx.restore();
        ctx.save(); ctx.strokeStyle = 'rgba(250,204,21,.9)'; ctx.lineWidth = 3; ctx.setLineDash([8, 7]); ctx.lineDashOffset = -Date.now() / 45;
        ctx.beginPath(); ctx.ellipse(marked.x, marked.y + marked.radius * .72, marked.radius + 24, Math.max(14, marked.radius * .42), 0, 0, Math.PI * 2); ctx.stroke(); ctx.restore();
      }
    }
    const partyIds = party ? new Set(party.members.map(m => m.id)) : null;
    const remoteNow = performance.now();
    const remoteDt = Math.min(.1, Math.max(0, (remoteNow - (draw._remoteAt || remoteNow)) / 1000));
    draw._remoteAt = remoteNow;
    for (const p of remotes.values()) {
      // Interpolacao exponencial por dt real: a 60 e 144 Hz o remoto converge
      // igual (antes .34/frame convergia 2,4x mais rapido a 144 Hz), com
      // extrapolacao curta pela velocidade estimada p/ nao arrastar atras.
      if (p._ltx !== p.tx || p._lty !== p.ty) {
        const msgDt = Math.max(.02, (remoteNow - (p._tAt || remoteNow)) / 1000);
        p._vx = ((p.tx - (p._ltx ?? p.tx)) / msgDt) * .6 + (p._vx || 0) * .4;
        p._vy = ((p.ty - (p._lty ?? p.ty)) / msgDt) * .6 + (p._vy || 0) * .4;
        const vlen = Math.hypot(p._vx, p._vy), vmax = 1100;
        if (vlen > vmax) { p._vx *= vmax / vlen; p._vy *= vmax / vlen; }
        p._ltx = p.tx; p._lty = p.ty; p._tAt = remoteNow;
      }
      const age = Math.min(.09, Math.max(0, (remoteNow - (p._tAt || remoteNow)) / 1000));
      const gx = p.tx + (p._vx || 0) * age, gy = p.ty + (p._vy || 0) * age;
      const rdx = gx - p.x, rdy = gy - p.y;
      if (rdx * rdx + rdy * rdy > 270400) { p.x = p.tx; p.y = p.ty; }
      else if (remoteDt > 0) { const rk = 1 - Math.exp(-remoteDt * 14); p.x += rdx * rk; p.y += rdy * rk; }
      const inParty = !!(partyIds && partyIds.has(p.id));
      const isDuelOpponent = activeDuel && p.id === activeDuel.opponentId;
      const offscreen = p.x < cam.x + 40 || p.y < cam.y + 40 || p.x > cam.x + canvas.width - 40 || p.y > cam.y + canvas.height - 40;
      if (offscreen) {
        if ((inParty && game.settings.partyArrows !== false) || isDuelOpponent) {
          const sx = Math.max(cam.x + 54, Math.min(cam.x + canvas.width - 54, p.x));
          const sy = Math.max(cam.y + 74, Math.min(cam.y + canvas.height - 64, p.y));
          const ang = Math.atan2(p.y - game.player.y, p.x - game.player.x);
          const distM = Math.round(Math.hypot(p.x - game.player.x, p.y - game.player.y) / 50);
          const low = p.maxHp && p.hp / p.maxHp < .32;
          ctx.save(); ctx.translate(sx, sy); ctx.rotate(ang);
          ctx.fillStyle = isDuelOpponent ? '#ef4444' : low && Math.floor(Date.now() / 280) % 2 ? '#ef4444' : '#22c55e';
          ctx.shadowColor = '#000'; ctx.shadowBlur = 8;
          ctx.beginPath(); ctx.moveTo(24, 0); ctx.lineTo(-12, -14); ctx.lineTo(-6, 0); ctx.lineTo(-12, 14); ctx.closePath(); ctx.fill();
          ctx.restore();
          ctx.save(); ctx.font = 'bold 13px Georgia'; ctx.textAlign = 'center';
          ctx.fillStyle = isDuelOpponent || low ? '#fca5a5' : '#bbf7d0'; ctx.shadowColor = '#000'; ctx.shadowBlur = 6;
          ctx.fillText((isDuelOpponent ? '⚔️ DUELO ' : low ? '⚠️ ' : '') + p.name + ' • ' + distM + 'm', sx, sy + 34); ctx.restore();
        }
        continue;
      }
      // Objeto de desenho reutilizado por remoto (antes: spread do jogador
      // local alocando um objeto novo por remoto a cada frame).
      const fake = p._drawFake || (p._drawFake = { remoteAnim: {} });
      fake.name = p.name; fake.classId = p.classId; fake.level = p.level;
      fake.x = p.x; fake.y = p.y; fake.hp = p.hp; fake.radius = 23;
      fake.facing = p.facing; fake.moveAngle = p.moveAngle ?? p.facing;
      fake.aimAngle = p.aimAngle ?? p.facing; fake.moving = !!p.moving;
      fake.guildName = p.guildName || null;
      fake.attrs = p.attrs || game.player.attrs; fake.equipment = game.player.equipment;
      fake.inventory = game.player.inventory;
      fake.buffUntil = game.player.buffUntil; fake.elixirUntil = game.player.elixirUntil;
      fake.remoteAnim.attacking = !!p.attacking;
      fake.remoteAnim.dashing = !!p.dashing;
      fake.remoteAnim.moving = !!p.moving;
      if (p.petType && typeof drawPet === 'function') {
        drawPet({ type: p.petType, x: p.petX ?? p.x - 54, y: p.petY ?? p.y + 34, facing: p.petFacing || p.facing,
          moving: p.petMoving, attackAnimUntil: p.petAttacking ? Date.now() + 180 : 0, seed: 1 }, fake);
      }
      // Aura de nível máximo é pública no mapa: todo remoto na tela passa por
      // drawPlayer, esteja ou não na party/guild.
      drawPlayer(fake);
      if (p.guildName) {
        ctx.save(); ctx.font = 'bold 11px Georgia'; ctx.textAlign = 'center'; ctx.fillStyle = '#bfdbfe';
        ctx.shadowColor = '#000'; ctx.shadowBlur = 5; ctx.fillText('🛡️ ' + p.guildName, p.x, p.y - 62); ctx.restore();
      }
      if (inParty) {
        const low = p.maxHp && p.hp / p.maxHp < .32;
        ctx.strokeStyle = low && Math.floor(Date.now() / 280) % 2 ? 'rgba(239,68,68,.95)' : 'rgba(74,222,128,.9)';
        ctx.lineWidth = 3; ctx.beginPath(); ctx.ellipse(p.x, p.y + 30, 34, 12, 0, 0, Math.PI * 2); ctx.stroke();
      }
      if (isDuelOpponent) {
        const pulse = 1 + Math.sin(Date.now() / 160) * .07;
        ctx.save(); ctx.strokeStyle = 'rgba(239,68,68,.98)'; ctx.lineWidth = 4; ctx.shadowColor = '#ef4444'; ctx.shadowBlur = 16;
        ctx.beginPath(); ctx.ellipse(p.x, p.y + 30, 44 * pulse, 16 * pulse, 0, 0, Math.PI * 2); ctx.stroke();
        ctx.font = 'bold 14px Georgia'; ctx.textAlign = 'center'; ctx.fillStyle = '#fecaca';
        ctx.fillText('⚔️ DUELO', p.x, p.y - 78); ctx.restore();
      }
    }
    ctx.restore();
  };

  setInterval(() => {
    if (game && correction) {
      // Aplica o deslocamento restante aos poucos, acompanhando o jogador
      // (nao persegue ponto fixo atras). Decaimento 7/s, teto 260px/s
      // (420 se o excesso e grande), sem passar do restante.
      const p = game.player;
      const nowMs = Date.now();
      const cdt = Math.min(.1, Math.max(0, (nowMs - (correction.lastAt || nowMs)) / 1000));
      correction.lastAt = nowMs;
      const distTo = Math.hypot(correction.dx, correction.dy);
      if (distTo < 2 || nowMs - correction.at > 1800) correction = null;
      else if (cdt > 0) {
        const cap = distTo > 160 ? 560 : 340;
        const step = Math.min(distTo, distTo * (1 - Math.exp(-cdt * 7)), cap * cdt);
        const sx = correction.dx / distTo * step, sy = correction.dy / distTo * step;
        const nx = p.x + sx, ny = p.y + sy;
        if (typeof isWalkable !== 'function' || isWalkable(nx, ny, 8)) {
          const bx = p.x, by = p.y;
          p.x = nx; p.y = ny;
          // Correcao nao atravessa casa/arvore/NPC: collide empurra de
          // volta e so o deslocamento REAL sai do vetor restante (antes
          // entrava no solido e o proximo frame expulsava: ping-pong).
          if (typeof collide === 'function') collide(p);
          correction.dx -= p.x - bx; correction.dy -= p.y - by;
          if (Math.hypot(p.x - bx, p.y - by) < step * .2) correction = null; // solido bloqueou
        } else correction = null;
      }
    }
    if (!game || !ws || ws.readyState !== 1 || !myId) {
      if (!game && ws && !intentionalClose) { try { ws.close(); } catch {} }
      return;
    }
    const now = Date.now(); if (now - lastSend < (now < rateLimitedUntil ? 320 : 50)) return; lastSend = now;
    const p = game.player;
    const pet = typeof ensurePetState === 'function' ? ensurePetState() : null;
    const move = moveVector();
    const speed = typeof moveSpeedForDex === 'function' ? moveSpeedForDex(game.player.attrs?.destreza) : 340;
    predictedBySeq.set(seq + 1, { x: p.x, y: p.y, at: now });
    if (predictedBySeq.size > 160) for (const k of predictedBySeq.keys()) { if (predictedBySeq.size <= 120) break; predictedBySeq.delete(k); }
    const payload = {
      seq: ++seq, clientTime: now,
      move, speed, moveAngle: typeof anim24QuantizeAngle==='function'?anim24QuantizeAngle(Math.atan2(move.y, move.x) || p.moveAngle || p.facing || 0):Math.atan2(move.y, move.x) || p.moveAngle || p.facing || 0,
      aimAngle: aimAngleNow(), facing: typeof anim24QuantizeAngle==='function'?anim24QuantizeAngle(p.facing || 0):p.facing || 0,
      dash: { active: game.dashTime > 0, angle: game.dashDir || 0 },
      dashing: game.dashTime > 0, attacking: game.attackAnim > 0, moving: !!(move.x || move.y),
      predicted: { x: p.x, y: p.y }, x: p.x, y: p.y,
      petType: pet?.type || null, petX: pet?.x || p.x, petY: pet?.y || p.y,
      petFacing: pet?.facing || 0, petMoving: !!pet?.moving,
      petAttacking: !!pet && Date.now() < pet.attackAnimUntil,
    };
    if (move.x || move.y) payload.moveAngle = typeof anim24QuantizeAngle==='function'?anim24QuantizeAngle(Math.atan2(move.y, move.x)):Math.atan2(move.y, move.x);
    if (serverProtocol >= 2 || hasCap('authoritativeMovement') || hasCap('moveIntent')) {
      send({ type: 'move', ...payload, dx: move.x, dy: move.y, dash: game.dashTime > 0, dashAngle: game.dashDir || 0 });
    } else send({ type: 'state', ...payload });
    // Monstros online sao do servidor: cliente nao simula nem envia posicao deles.
  }, 16);

  document.addEventListener('keydown', e => {
    const input = document.getElementById('mpChatInput');
    const editing = document.activeElement && ['INPUT', 'SELECT', 'TEXTAREA'].includes(document.activeElement.tagName);
    if (e.code === 'KeyT' && game && myId && !editing) {
      const target = (typeof hudTarget === 'function' ? hudTarget() : null) || (typeof aimTarget === 'function' ? aimTarget() : null);
      if (!party) toastSafe('Entre em uma party para marcar alvo.');
      else if (target?.netId) sendGuarded({ type: 'partyTarget', netId: target.netId, name: target.name, level: target.level });
      else if (partyTarget) sendGuarded({ type: 'partyTarget', netId: null });
      else toastSafe('Agrue ou mire um monstro para marcar para a party.');
      return;
    }
    if (e.code === 'Enter' && game && myId && document.activeElement !== input && !editing) { e.preventDefault(); if (typeof resetHeldInput === 'function') resetHeldInput(); input.focus(); }
    else if (document.activeElement === input) {
      e.stopPropagation();
      if (e.code === 'Enter') {
        const text = input.value.trim();
        if (text && Date.now() - lastChatAt > 650) {
          if (sendGuarded({ type: 'chat', text })) { lastChatAt = Date.now(); input.value = ''; scrollChatToBottom(); input.blur(); }
          else toastSafe('Sem conexão: mensagem ficou no campo, tente de novo ao reconectar.');
        } else if (text) toastSafe('Chat rápido demais. Aguarde um instante.');
        else input.blur();
      }
      if (e.code === 'Escape') input.blur();
    }
  }, true);
  canvas.addEventListener('mousedown', e => {
    if (!e.altKey || !game) return;
    const wx = e.clientX + game.camera.x, wy = e.clientY + game.camera.y;
    const target = [...remotes.values()].sort((a, b) => Math.hypot(a.x - wx, a.y - wy) - Math.hypot(b.x - wx, b.y - wy))[0];
    if (target && Math.hypot(target.x - wx, target.y - wy) < 90) {
      e.preventDefault();
      if (e.shiftKey) inviteDuel(target.id, target.name);
      else sendGuarded({ type: 'partyInvite', targetId: target.id });
    }
  }, true);

  window.__MP_TEST__ = {
    remotes,
    get party() { return party; },
    get partyTarget() { return partyTarget; },
    get myId() { return myId; },
    get syncStatus() { return syncStatus; },
    get guild() { return guildState; },
    get marketListings() { return marketListings; },
    get duel() { return activeDuel; },
    get bossChest() { return bossChest; },
    get capabilities() { return [...capabilities]; },
    syncProfileNow,
    logChat, scrollChatToBottom, applyCorrection, renderPanel, onMessage,
    get chatUnread() { return chatUnread; },
    get correction() { return correction; },
  };
})();
