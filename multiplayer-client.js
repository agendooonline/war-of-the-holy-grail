// War of the Holy Grail - cliente multiplayer de teste.
// Só conecta quando o jogo é servido por http(s) pelo server.mjs.
// Abrindo o index.html direto (file://), o modo solo continua igual.
(function () {
  'use strict';
  if (!/^https?:$/.test(location.protocol)) return;
  const remotes = new Map();
  let ws = null, myId = null, party = null, partyTarget = null, joinedFor = null, lastSend = 0, lastMonsterSync = 0, panelOpen = false, chatFadeTimer = null;
  let serverMode = null, serverToken = null, serverRevision = 0, syncTimer = null, lastSyncAt = 0, syncStatus = 'Conta salva no servidor', serverStorage = null;
  try { serverToken = localStorage.getItem('wohg-server-token-v1'); } catch {}
  const pendingKills = new Map(); // netId -> {monster, timer}
  const confirmedKills = new Set();

  const style = document.createElement('style');
  style.textContent = `
  #mpPanel{position:fixed;left:10px;top:58px;z-index:40;width:230px;color:#fff7d6;background:linear-gradient(180deg,rgba(59,36,19,.94),rgba(28,17,9,.94));border:2px solid #c9a45c;border-radius:14px;padding:10px 12px;font-family:Georgia,serif;box-shadow:0 10px 28px rgba(0,0,0,.55)}
  #mpPanel h3{margin:0 0 6px;font-size:15px;color:#ffd978}#mpPanel .mpRow{display:flex;justify-content:space-between;gap:6px;align-items:center;margin:4px 0;font-size:13px}
  #mpPanel button{background:linear-gradient(180deg,#8a5a2b,#5f3a17);color:#fff7d6;border:1px solid #ffd978;border-radius:8px;padding:3px 8px;cursor:pointer;font-family:Georgia,serif}
  #mpPanel input{width:128px;background:#1c1109;color:#fff7d6;border:1px solid #c9a45c;border-radius:8px;padding:5px}
  .mpHp{height:7px;background:rgba(0,0,0,.65);border-radius:5px;overflow:hidden;margin:2px 0 6px}.mpHp i{display:block;height:100%;background:#22c55e}
  #mpChat{position:fixed;left:10px;bottom:150px;z-index:40;width:min(300px,72vw);color:#fff7d6;font-family:Georgia,serif;pointer-events:none}
  #mpChatLog{opacity:0;transition:opacity .4s}
  #mpChatLog.show,#mpChat:focus-within #mpChatLog{opacity:1}
  #mpChat input{opacity:0;pointer-events:none;transition:opacity .25s}
  #mpChat:focus-within input{opacity:1;pointer-events:auto}
  #mpToggle{font-size:14px}
  .mpPartyCompact{margin-top:6px;font-size:12px}
  .mpPartyCompact .mpRow{margin:2px 0}
  #mpChatLog{max-height:96px;overflow:auto;background:rgba(20,12,6,.72);border:1px solid rgba(201,164,92,.75);border-radius:12px;padding:8px 10px;font-size:13px;text-shadow:0 1px 2px #000}
  #mpChat input{width:100%;box-sizing:border-box;margin-top:6px;background:rgba(28,17,9,.94);color:#fff7d6;border:1px solid #c9a45c;border-radius:10px;padding:8px}
  #mpInvite{position:fixed;left:50%;top:86px;transform:translateX(-50%);z-index:60;color:#fff7d6;background:linear-gradient(180deg,rgba(88,52,20,.97),rgba(42,25,11,.97));border:2px solid #ffd978;border-radius:16px;padding:14px 18px;font-family:Georgia,serif;box-shadow:0 14px 36px rgba(0,0,0,.6);text-align:center}
  #mpInvite button{margin:8px 5px 0;background:linear-gradient(180deg,#b97f35,#7c4d1c);color:#fff7d6;border:1px solid #ffd978;border-radius:10px;padding:7px 16px;cursor:pointer;font-family:Georgia,serif}
  #mpWake{position:fixed;inset:0;z-index:1000;display:flex;align-items:center;justify-content:center;background:radial-gradient(circle at 50% 35%,rgba(88,52,20,.92),rgba(10,15,28,.97) 68%);color:#fff7d6;font-family:Georgia,serif;text-align:center;padding:24px}
  #mpWake .mpWakeCard{max-width:620px}#mpWake .mpWakeGrail{font-size:58px;filter:drop-shadow(0 0 18px rgba(250,204,21,.75));animation:grailFloat 1.6s ease-in-out infinite}
  #mpWake h2{margin:10px 0 8px;font-size:clamp(24px,5vw,40px);color:#ffd978}#mpWake p{line-height:1.5}
  #mpWake .mpWakeTrack{height:28px;border:3px solid #8a6a3b;border-radius:999px;background:#171006;overflow:hidden;box-shadow:inset 0 3px 8px #000}
  #mpWake .mpWakeFill{height:100%;width:8%;border-radius:999px;background:linear-gradient(180deg,#fff3c4,#f2c96d 42%,#b45309);transition:width .5s ease}
  @media(max-width:760px){#mpChat{bottom:140px;width:62vw}}`;
  document.head.appendChild(style);
  const panel = document.createElement('div'); panel.id = 'mpPanel'; panel.style.display = 'none';
  const chat = document.createElement('div'); chat.id = 'mpChat'; chat.style.display = 'none';
  chat.innerHTML = '<div id="mpChatLog"></div><input id="mpChatInput" maxlength="160" placeholder="Conversar" aria-label="Conversar">';
  document.body.append(panel, chat);
  const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  function logChat(name, text) {
    const log = document.getElementById('mpChatLog');
    const div = document.createElement('div'); div.innerHTML = '<b>' + esc(name) + ':</b> ' + esc(text);
    log.appendChild(div); while (log.children.length > 40) log.firstChild.remove(); log.scrollTop = log.scrollHeight;
    log.classList.add('show'); clearTimeout(chatFadeTimer);
    chatFadeTimer = setTimeout(() => log.classList.remove('show'), 7000);
  }
  function send(msg) { if (ws && ws.readyState === 1) ws.send(JSON.stringify(msg)); }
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
    box.innerHTML = '<div class="mpWakeCard"><div class="mpWakeGrail">🏆</div><h2>Acordando o servidor de teste...</h2>' +
      '<p>No host grátis, o servidor dorme depois de um tempo sem ninguém jogando. ' +
      'Ele pode levar cerca de 1 minuto para acordar. Não feche a página.</p>' +
      '<div class="mpWakeTrack"><div class="mpWakeFill" id="mpWakeFill"></div></div>' +
      '<p id="mpWakeStatus">Chamando o servidor...</p></div>';
    document.body.appendChild(box);
    wakeTimer = setInterval(() => {
      const seconds = Math.floor((Date.now() - wakeStartedAt) / 1000);
      const fill = document.getElementById('mpWakeFill');
      const label = document.getElementById('mpWakeStatus');
      if (fill) fill.style.width = Math.min(92, 8 + seconds * 1.4) + '%';
      if (label) label.textContent = 'Acordando há ' + seconds + 's. Sua conta e seu personagem continuam salvos.';
    }, 500);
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
      const wakeDelay = setTimeout(showWakeLoading, 900);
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
  function snapshotProfile(userId) {
    const suffix = userId ? ':' + userId : '';
    const characters = parseStored(CHARACTERS_KEY + suffix);
    return {
      characters: Array.isArray(characters) ? [characters[0] || null, characters[1] || null, characters[2] || null] : [null, null, null],
      chest: parseStored(CHEST_KEY + suffix), market: parseStored(MARKET_KEY + suffix),
      guild: parseStored(GUILD_KEY + suffix), account: parseStored(ACCOUNT_KEY + suffix),
      memorial: parseStored(MEMORIAL_KEY + suffix) || [],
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
    set(CHARACTERS_KEY, Array.isArray(profile.characters) ? profile.characters.slice(0, 3) : [null, null, null]);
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
  async function syncProfileNow(token = serverToken, keepalive = false) {
    if (!token || !(await probeServer())) return false;
    const user = currentAuthUser(); if (!user) return false;
    syncStatus = 'Salvando conta no servidor...'; renderPanel();
    try {
      const { status, data } = await api('/api/profile', {
        method: 'PUT', keepalive,
        body: JSON.stringify({ profile: snapshotProfile(user.id), baseRevision: serverRevision }),
      }, token);
      if (status === 200 && data.ok) {
        serverRevision = data.revision; lastSyncAt = Date.now();
        syncStatus = serverStorage === 'external' ? 'Conta salva no banco externo' : 'Conta salva no servidor'; renderPanel(); return true;
      }
      if (status === 409 && data.profile) {
        serverRevision = data.revision; applyServerProfile(data.profile);
        syncStatus = 'Conta recarregada do servidor'; renderPanel(); return false;
      }
      syncStatus = 'Falha ao salvar no servidor'; renderPanel(); return false;
    } catch { syncStatus = 'Servidor sem resposta para salvar'; renderPanel(); return false; }
  }
  function queueProfileSync(immediate = false) {
    if (!serverToken) return;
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
        method: 'POST', body: JSON.stringify({ login, password, confirmPassword }),
      }, null);
    } catch { return { ok: false, reason: 'Servidor não respondeu. Confira se ele está rodando e tente de novo.' }; }
    if (!result.data.ok) return { ok: false, reason: result.data.reason || 'Login ou senha incorretos.' };
    serverToken = result.data.token; serverRevision = result.data.revision || 0;
    try { localStorage.setItem('wohg-server-token-v1', serverToken); } catch {}
    mirrorServerSession(result.data.user);
    let migrated = false;
    if (!profileHasData(result.data.profile) && profileHasData(migration)) {
      applyServerProfile(migration);
      migrated = await syncProfileNow();
    } else {
      applyServerProfile(result.data.profile);
    }
    syncStatus = serverStorage === 'external' ? 'Conta salva no banco externo' : 'Conta salva no servidor';
    return { ok: true, user: result.data.user, migrated, server: true };
  }
  createLocalAccount = (login, password, confirmPassword) => serverAuth('create', login, password, confirmPassword);
  loginLocalAccount = (login, password) => serverAuth('login', login, password);
  logoutLocalAccount = function () {
    const token = serverToken;
    serverToken = null;
    try { localStorage.removeItem('wohg-server-token-v1'); } catch {}
    if (token) syncProfileNow(token).finally(() => api('/api/auth/logout', { method: 'POST', body: '{}' }, token).catch(() => {}));
    return originalLogoutLocalAccount();
  };
  // Toda gravação importante da conta também vai para o servidor.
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
  addEventListener('beforeunload', () => { if (serverToken && currentAuthUser()) syncProfileNow(serverToken, true); });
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
  };
  // Ao abrir pelo servidor, valida a sessão salva e baixa o perfil autoritativo.
  (async () => {
    if (!(await probeServer())) return;
    if (!game) buildClassChoices();
    if (!serverToken) return;
    try {
      const { status, data } = await api('/api/auth/me', { method: 'GET' });
      if (status === 200 && data.ok) {
        serverRevision = data.revision || 0;
        mirrorServerSession(data.user);
        if (!game) { applyServerProfile(data.profile); buildClassChoices(); }
        syncStatus = 'Conta salva no servidor';
      } else {
        serverToken = null; try { localStorage.removeItem('wohg-server-token-v1'); } catch {}
        originalLogoutLocalAccount(); if (!game) buildClassChoices();
      }
    } catch {}
  })();
  function renderPanel() {
    if (!myId) { panel.style.display = 'none'; chat.style.display = 'none'; return; }
    panel.style.display = 'block'; chat.style.display = 'block';
    const online = [...remotes.values()];
    if (!panelOpen) {
      let compact = '<button id="mpToggle" aria-expanded="false" title="Online e party">👥 ' + (online.length + 1) + '</button>';
      if (party) {
        compact += '<div class="mpPartyCompact">';
        for (const m of party.members) {
          compact += '<div class="mpRow"><span>' + (m.id === party.leaderId ? '👑 ' : '') + esc(m.name) + '</span><span>' + Math.max(0, Math.round(m.hp)) + '/' + Math.round(m.maxHp) + '</span></div>'
            + '<div class="mpHp"><i style="width:' + Math.max(0, Math.min(100, m.hp / m.maxHp * 100)) + '%"></i></div>';
        }
        compact += '</div>';
      }
      panel.innerHTML = compact;
      panel.style.width = party ? '168px' : 'auto';
      document.getElementById('mpToggle').onclick = () => { panelOpen = true; renderPanel(); };
      return;
    }
    panel.style.width = '230px';
    let html = '<div class="mpRow"><h3>🌐 Online (' + (online.length + 1) + ')</h3><button id="mpToggle" aria-expanded="true" title="Recolher">–</button></div><div class="mpRow"><span style="font-size:11px;opacity:.9">💾 ' + esc(syncStatus) + '</span></div>';
    if (!online.length) html += '<div class="mpRow"><span>Só você online.</span></div>';
    for (const p of online) html += '<div class="mpRow"><span>' + esc(p.name) + ' • Nv ' + p.level + '</span><button data-invite="' + p.id + '">Party</button></div>';
    html += '<div class="mpRow"><input id="mpInviteName" placeholder="Nome do jogador"><button id="mpInviteBtn">Pedir</button></div>';
    if (party) {
      html += '<h3 style="margin-top:10px">👥 Party (' + party.members.length + '/10)</h3>';
      for (const m of party.members) {
        html += '<div class="mpRow"><span>' + (m.id === party.leaderId ? '👑 ' : '') + esc(m.name) + ' • Nv ' + m.level + '</span><span>' + Math.max(0, Math.round(m.hp)) + '/' + Math.round(m.maxHp) + '</span></div>'
          + '<div class="mpHp"><i style="width:' + Math.max(0, Math.min(100, m.hp / m.maxHp * 100)) + '%"></i></div>';
      }
      html += '<button id="mpLeave">Sair da party</button>';
    }
    panel.innerHTML = html;
    document.getElementById('mpToggle').onclick = () => { panelOpen = false; renderPanel(); };
    panel.querySelectorAll('[data-invite]').forEach(b => b.onclick = () => send({ type: 'partyInvite', targetId: b.dataset.invite }));
    const btn = document.getElementById('mpInviteBtn');
    if (btn) btn.onclick = () => send({ type: 'partyInvite', targetName: document.getElementById('mpInviteName').value });
    const leave = document.getElementById('mpLeave');
    if (leave) leave.onclick = () => send({ type: 'partyLeave' });
  }
  function showInvite(msg) {
    document.getElementById('mpInvite')?.remove();
    const box = document.createElement('div'); box.id = 'mpInvite';
    box.innerHTML = '<b>' + esc(msg.fromName) + '</b> convidou você para a party.<br><button id="mpAccept">Aceitar</button><button id="mpDecline">Recusar</button>';
    document.body.appendChild(box);
    box.querySelector('#mpAccept').onclick = () => { send({ type: 'partyRespond', inviteId: msg.inviteId, accept: true }); box.remove(); };
    box.querySelector('#mpDecline').onclick = () => { send({ type: 'partyRespond', inviteId: msg.inviteId, accept: false }); box.remove(); };
    setTimeout(() => box.remove(), 30000);
  }
  function monsterByNetId(netId) { return game && game.monsters.find(m => m.netId === netId); }
  function onMessage(msg) {
    if (msg.type === 'welcome') {
      myId = msg.id; remotes.clear();
      for (const p of msg.players) if (p.id !== myId) remotes.set(p.id, { ...p, tx: p.x, ty: p.y });
      for (const sm of msg.monsters || []) { const m = monsterByNetId(sm.netId); if (m) { m.hp = sm.hp; if (sm.dead) { m.dead = true; m.respawn = 20; } } }
      logChat('Sistema', 'Conectado.');
      renderPanel();
    } else if (msg.type === 'playerJoined' || msg.type === 'playerState') {
      if (msg.player.id !== myId) { const old = remotes.get(msg.player.id); remotes.set(msg.player.id, { ...msg.player, tx: msg.player.x, ty: msg.player.y, x: old ? old.x : msg.player.x, y: old ? old.y : msg.player.y }); renderPanel(); }
    } else if (msg.type === 'playerLeft') { remotes.delete(msg.id); renderPanel(); }
    else if (msg.type === 'chat') logChat(msg.name, msg.text);
    else if (msg.type === 'partyInvite') showInvite(msg);
    else if (msg.type === 'party') { const hadTarget = partyTarget?.netId; party = msg.party; partyTarget = party?.target || null; renderPanel(); if (partyTarget && partyTarget.netId !== hadTarget && typeof sfx === 'function') sfx('partyMark'); if (party && !hadTarget && !partyTarget) toast('Party com ' + party.members.length + ' jogadores.'); }
    else if (msg.type === 'profileSaved') { serverRevision = msg.revision; syncStatus = 'Conta salva no servidor'; renderPanel(); }
    else if (msg.type === 'authError') { toast(msg.message); syncStatus = 'Entre de novo para salvar no servidor'; renderPanel(); }
    else if (msg.type === 'info' || msg.type === 'error') toast(msg.message);
    else if (msg.type === 'monsterHp') { const m = monsterByNetId(msg.netId); if (m && !m.dead) { m.hp = msg.hp; m.x += (msg.x - m.x) * .35; m.y += (msg.y - m.y) * .35; } }
    else if (msg.type === 'monsterSync') { const m = monsterByNetId(msg.netId); if (m && !m.dead) { m.x += (msg.x - m.x) * .3; m.y += (msg.y - m.y) * .3; } }
    else if (msg.type === 'monsterDead') {
      const m = monsterByNetId(msg.netId); if (!m) return;
      const pending = pendingKills.get(msg.netId);
      if (pending) { clearTimeout(pending.timer); pendingKills.delete(msg.netId); }
      if (msg.killerId === myId && !msg.alreadyDead) {
        confirmedKills.add(msg.netId); m.hp = 0; killMonster(m); confirmedKills.delete(msg.netId);
        if (party && (msg.partyXpIds || []).includes(myId)) gainXp(Math.max(1, Math.round(msg.xp * .1)));
      } else {
        m.dead = true; m.hp = 0; m.respawn = m.boss ? 300 : m.elite ? 120 : 20;
        if (game) game.mobCorpses.push({ type: m.type, x: m.x, y: m.y, biome: m.biome, elite: m.elite, boss: m.boss, flip: false, until: Date.now() + 2600 });
        if (party && (msg.partyXpIds || []).includes(myId)) { gainXp(Math.max(1, Math.round(msg.xp * 1.1))); void 0; }
      }
    }
  }
  async function connect() {
    if (!game || joinedFor === game.player) return;
    joinedFor = game.player;
    await syncProfileNow();
    game.monsters.forEach((m, i) => m.netId = 'm' + i);
    const proto = location.protocol === 'https:' ? 'wss:' : 'ws:';
    ws = new WebSocket(proto + '//' + location.host + '/ws');
    ws.onopen = () => {
      const p = game.player, d = derived(p), user = typeof currentAuthUser === 'function' ? currentAuthUser() : null;
      const pet = typeof ensurePetState === 'function' ? ensurePetState() : null;
      send({ type: 'join', token: serverToken, account: user ? user.login : '', name: p.name, classId: p.classId, level: p.level, x: p.x, y: p.y, hp: p.hp, maxHp: d.maxHp, facing: p.facing || 0, moveAngle: p.moveAngle ?? p.facing ?? 0, aimAngle: p.aimAngle ?? p.facing ?? 0, petType: pet?.type || null, petX: pet?.x || p.x, petY: pet?.y || p.y, petFacing: pet?.facing || 0, petMoving: !!pet?.moving, petAttacking: !!pet && Date.now() < pet.attackAnimUntil });
    };
    ws.onmessage = e => { try { onMessage(JSON.parse(e.data)); } catch {} };
    ws.onclose = () => { myId = null; party = null; partyTarget = null; remotes.clear(); renderPanel(); if (game) setTimeout(() => { joinedFor = null; connect(); }, 3000); };
  }
  const originalStartGame = startGame;
  startGame = function (player) { originalStartGame(player); setTimeout(connect, 50); };
  const originalKillMonster = killMonster;
  killMonster = function (m) {
    if (ws && ws.readyState === 1 && myId && m.netId && !confirmedKills.has(m.netId)) {
      // Servidor confirma a morte: só quem ele apontar ganha XP e drop, sem duplicar.
      m.hp = Math.max(1, m.hp);
      if (!pendingKills.has(m.netId)) {
        const timer = setTimeout(() => { pendingKills.delete(m.netId); if (!m.dead) { confirmedKills.add(m.netId); originalKillMonster(m); confirmedKills.delete(m.netId); } }, 900);
        pendingKills.set(m.netId, { monster: m, timer });
      }
      return;
    }
    return originalKillMonster(m);
  };
  const originalDamageMonster = damageMonster;
  damageMonster = function (m, amount, crit, opts) {
    const before = m.hp;
    originalDamageMonster(m, amount, crit, opts);
    if (ws && ws.readyState === 1 && myId && m.netId && m.hp < before) {
      send({ type: 'monsterHit', netId: m.netId, damage: before - Math.max(0, m.hp), maxHp: m.maxHp, xp: m.xp, level: m.level, boss: m.boss, elite: m.elite, x: m.x, y: m.y });
    }
  };
  const originalDraw = draw;
  draw = function () {
    originalDraw();
    if (!game || (!remotes.size && !partyTarget)) return;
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
    for (const p of remotes.values()) {
      const rdx=p.tx-p.x,rdy=p.ty-p.y;if(Math.hypot(rdx,rdy)>520){p.x=p.tx;p.y=p.ty}else{p.x+=rdx*.34;p.y+=rdy*.34}
      const inParty = party && party.members.some(m => m.id === p.id);
      const offscreen = p.x < cam.x + 40 || p.y < cam.y + 40 || p.x > cam.x + canvas.width - 40 || p.y > cam.y + canvas.height - 40;
      if (offscreen) {
        if (inParty && game.settings.partyArrows !== false) {
          const sx = Math.max(cam.x + 54, Math.min(cam.x + canvas.width - 54, p.x));
          const sy = Math.max(cam.y + 74, Math.min(cam.y + canvas.height - 64, p.y));
          const ang = Math.atan2(p.y - game.player.y, p.x - game.player.x);
          const distM = Math.round(Math.hypot(p.x - game.player.x, p.y - game.player.y) / 50);
          const low = p.maxHp && p.hp / p.maxHp < .32;
          ctx.save(); ctx.translate(sx, sy); ctx.rotate(ang);
          ctx.fillStyle = low && Math.floor(Date.now() / 280) % 2 ? '#ef4444' : '#22c55e';
          ctx.shadowColor = '#000'; ctx.shadowBlur = 8;
          ctx.beginPath(); ctx.moveTo(24, 0); ctx.lineTo(-12, -14); ctx.lineTo(-6, 0); ctx.lineTo(-12, 14); ctx.closePath(); ctx.fill();
          ctx.restore();
          ctx.save(); ctx.font = 'bold 13px Georgia'; ctx.textAlign = 'center'; ctx.fillStyle = low ? '#fca5a5' : '#bbf7d0'; ctx.shadowColor = '#000'; ctx.shadowBlur = 6;
          ctx.fillText((low ? '⚠️ ' : '') + p.name + ' • ' + distM + 'm', sx, sy + 34); ctx.restore();
        }
        continue;
      }
      // Aura de nível máximo é pública no mapa: todo remoto na tela passa por drawPlayer, esteja ou não na party/guild.
      const fake = { ...game.player, name: p.name, classId: p.classId, level: p.level, x: p.x, y: p.y, hp: p.hp, radius: 23, facing: p.facing, moveAngle: p.moveAngle ?? p.facing, aimAngle: p.aimAngle ?? p.facing, moving: !!p.moving, remoteAnim: { attacking: !!p.attacking, dashing: !!p.dashing, moving: !!p.moving } };
      if (p.petType && typeof drawPet === 'function') drawPet({ type: p.petType, x: p.petX ?? p.x - 54, y: p.petY ?? p.y + 34, facing: p.petFacing || p.facing, moving: p.petMoving, attackAnimUntil: p.petAttacking ? Date.now() + 180 : 0, seed: 1 }, fake);
      drawPlayer(fake);
      if (inParty) { const low = p.maxHp && p.hp / p.maxHp < .32; ctx.strokeStyle = low && Math.floor(Date.now() / 280) % 2 ? 'rgba(239,68,68,.95)' : 'rgba(74,222,128,.9)'; ctx.lineWidth = 3; ctx.beginPath(); ctx.ellipse(p.x, p.y + 30, 34, 12, 0, 0, Math.PI * 2); ctx.stroke(); }
    }
    ctx.restore();
  };
  setInterval(() => {
    if (!game || !ws || ws.readyState !== 1 || !myId) { if (!game && ws) { try { ws.close(); } catch {} ws = null; joinedFor = null; } return; }
    const now = Date.now(); if (now - lastSend < 100) return; lastSend = now;
    const p = game.player, d = derived(p);
    const pet = typeof ensurePetState === 'function' ? ensurePetState() : null;
    send({ type: 'state', x: p.x, y: p.y, hp: p.hp, maxHp: d.maxHp, level: p.level, facing: p.facing || 0, moveAngle: p.moveAngle ?? p.facing ?? 0, aimAngle: p.aimAngle ?? p.facing ?? 0, moving: !!(keys.KeyW || keys.KeyA || keys.KeyS || keys.KeyD), dashing: game.dashTime > 0, attacking: game.attackAnim > 0, petType: pet?.type || null, petX: pet?.x || p.x, petY: pet?.y || p.y, petFacing: pet?.facing || 0, petMoving: !!pet?.moving, petAttacking: !!pet && Date.now() < pet.attackAnimUntil });
    if (now - lastMonsterSync > 500) {
      lastMonsterSync = now;
      for (const m of game.monsters) if (!m.dead && m.netId && (m.state === 'chase' || m.state === 'alert') && Math.hypot(m.x - p.x, m.y - p.y) < 900)
        send({ type: 'monsterSync', netId: m.netId, x: m.x, y: m.y, state: m.state });
    }
  }, 60);
  document.addEventListener('keydown', e => {
    const input = document.getElementById('mpChatInput');
    if (e.code === 'KeyT' && game && myId && document.activeElement !== input) {
      const target = (typeof hudTarget === 'function' ? hudTarget() : null) || (typeof aimTarget === 'function' ? aimTarget() : null);
      if (!party) toast('Entre em uma party para marcar alvo.');
      else if (target?.netId) send({ type: 'partyTarget', netId: target.netId, name: target.name, level: target.level });
      else if (partyTarget) send({ type: 'partyTarget', netId: null });
      else toast('Agrue ou mire um monstro para marcar para a party.');
      return;
    }
    if (e.code === 'Enter' && game && myId && document.activeElement !== input) { e.preventDefault(); input.focus(); }
    else if (document.activeElement === input) {
      e.stopPropagation();
      if (e.code === 'Enter') { send({ type: 'chat', text: input.value }); input.value = ''; input.blur(); }
      if (e.code === 'Escape') input.blur();
    }
  }, true);
  canvas.addEventListener('mousedown', e => {
    if (!e.altKey || !game) return;
    const wx = e.clientX + game.camera.x, wy = e.clientY + game.camera.y;
    const target = [...remotes.values()].sort((a, b) => Math.hypot(a.x - wx, a.y - wy) - Math.hypot(b.x - wx, b.y - wy))[0];
    if (target && Math.hypot(target.x - wx, target.y - wy) < 90) { e.preventDefault(); send({ type: 'partyInvite', targetId: target.id }); }
  }, true);
  const originalDie = die;
  die = function (source) {
    const dead = game && game.player ? { name: game.player.name, slotIndex: game.player.slotIndex } : null;
    const result = originalDie(source);
    if (dead) send({ type: 'playerDead', name: dead.name, slotIndex: dead.slotIndex });
    queueProfileSync(true);
    return result;
  };
  window.__MP_TEST__ = { remotes, get party() { return party; }, get partyTarget() { return partyTarget; }, get myId() { return myId; }, get syncStatus() { return syncStatus; }, syncProfileNow };
})();
