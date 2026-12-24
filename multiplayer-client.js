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
// - Vendedor em Glorys: marketSync/marketCreate{priceGlorys}/marketCancel/marketBuy
//   -> marketState{listings,glorys}/marketCreated/marketCancelled/marketSold.
//   Sem troca item por item; taxa de 5% do vendedor (minimo de 1 Glory:
//   max(1, floor(preco*5/100))), saldo comeca 0.
// - Compra de Glorys: HTTP autenticado /api/glorys/buy/quote|orders
//   (US$ 1 = 500 Glorys, valor em real calculado pelo servidor na
//   hora, pedido pending_payment).
// - Party: partyInvite/partyRespond/partyLeave/partyTarget -> party/partyInvite.
// - Duelo opt-in: duelInvite/duelRespond/duelCancel/duelAttack -> duelInvite/duelState/duelHp/duelEnded.
// Campos legados damage/xp/maxHp no monsterHit e x/y no state existem so para o servidor atual
// continuar respondendo. Servidor autoritativo deve ignorar esses campos como verdade.
(function () {
  'use strict';
  if (!/^https?:$/.test(location.protocol)) return;
  // Permadeath LIGADO (Marcelo, 2026-12-21, Beta 4.0), igual ao servidor
  // e ao index.html: morte normal apaga o personagem. O servidor confirma
  // a flag no welcome/vitals/respawn.
  const PERMADEATH_ENABLED = true;
  let serverPermadeathEnabled = PERMADEATH_ENABLED;

  const remotes = new Map();
  if (typeof window !== 'undefined') window.__onMapActivated = next => {
    // Troca local (portal com load assincrono) nao pode apagar quem ja
    // esta no mapa novo: o servidor nao reenvia mapChanged. So sai
    // remoto de outro mapa; sem mapId conhecido, mantem (presenca 1 Hz
    // do servidor corrige em ate 1s).
    for (const [id, p] of [...remotes]) if (p.mapId && next && p.mapId !== next) remotes.delete(id);
  };
  // Corpos remotos para o visual do projetil parar no primeiro player/pet,
  // igual ao servidor. Posicao interpolada (tx/ty e petRx/petRy).
  if (typeof window !== 'undefined') window.__remoteBodiesForProjectiles = () =>
    [...remotes.values()].filter(p => !p.ghost).map(p => ({
      id: p.id, x: p.tx ?? p.x, y: p.ty ?? p.y, mapId: p.mapId || null,
      petType: p.petType || null, petX: p.petRx ?? p.petX, petY: p.petRy ?? p.petY,
      petDown: !!p.petDown,
    }));
  if (typeof window !== 'undefined') window.__remotePlayersForMinimap = () => {
    const partyIds = new Set((party?.members || []).map(m => m.id));
    const friendIds = new Set((friendsState.friends || []).map(f => f.playerId).filter(Boolean));
    return [...remotes.values()].filter(p => !p.ghost).map(p => ({ id: p.id, name: p.name, x: p.tx ?? p.x, y: p.ty ?? p.y, mapId: p.mapId || null, party: partyIds.has(p.id), friend: friendIds.has(p.id) }));
  };
  const capabilities = new Set();
  const pendingOps = new Map();       // requestId -> operacao aguardando servidor
  const appliedRewards = new Set();   // dedupe em memoria; espelho persistente na conta
  let ws = null, myId = null, myAccountId = null, party = null, partyTarget = null;
  let friendsState = { code: null, friends: [] }, socialTab = null;
  let inspectState = null; // {ref:{targetId}|{friendCode}, data, loading, sig}
  let joinedFor = null, panelOpen = false, chatFadeTimer = null, lastSend = 0, lastMonsterSync = 0;
  let serverMode = null, serverToken = null, serverRevision = 0, syncTimer = null, lastSyncAt = 0;
  let syncStatus = 'Conta salva no servidor', serverStorage = null;
  let seq = 0, lastAckSeq = 0, correction = null, reconnectTimer = null, reconnectAttempts = 0, socketOpenedAt = 0, welcomeAt = 0;
  let lastServerMessageAt = 0, fastReconnectNext = false, connectInFlight = false, watchdogGraceUntil = 0; const WS_WATCHDOG_MS = 90000; const WS_SILENT_RECONNECT_MS = 8000;
  let lastHb = 0, lastHbAckSentAt = 0, pendingDisconnectNotice = null, pendingDisconnectTimer = null, silentReconnectRecovered = false; const watchdogClosedSockets = new WeakSet();
  // Beta 4.34: identidade da aba + epoca de posse + motivo da reconexao
  // vao no join/pre-join p/ telemetria e fencing no servidor.
  // Beta 4.35: TAB_ID por carregamento, nunca sessionStorage: aba
  // duplicada copiava o id e parecia a mesma aba retomando.
  const TAB_ID = 'tab-' + Math.random().toString(16).slice(2, 12) + Date.now().toString(16).slice(-6);
  let ownerEpoch = 0, ownerBootId = null, nextReconnectReason = 'initial', silentSuperseded = false;
  // Beta 4.36: lease secreto do dono, so em memoria e so p/ o token
  // que o recebeu no welcome. Prova retomada da mesma aba sem
  // depender de tabId declarado. Retry silencioso nao tem teto que
  // queima: atravessa a janela de 90s do servidor e segue devagar.
  let ownerLease = null, ownerLeaseToken = null, takeoverConfirmedNext = false;
  let silentRetryCount = 0, silentRetryStartedAt = 0, lastCloseIntent = null;
  // Epoca so vale dentro do boot que a emitiu: boot novo substitui,
  // mesmo boot so avanca. Frame silencioso/deferred ensina a epoca.
  function learnOwnerEpoch(msg) {
    if (!msg || !Number.isInteger(msg.ownerEpoch)) return;
    const boot = typeof msg.ownerBootId === 'string' ? msg.ownerBootId : null;
    if (boot && boot !== ownerBootId) { ownerBootId = boot; ownerEpoch = msg.ownerEpoch; }
    else ownerEpoch = Math.max(ownerEpoch, msg.ownerEpoch);
  }
  let connectGeneration = 0, connectQueued = false;
  // Posicao prevista por seq enviado: a correcao compara o servidor com a
  // previsao NO MESMO instante (ackSeq), nao com a posicao atual. Sem isso
  // a latencia vira erro falso e soltar o WASD colapsava a faixa morta
  // (280px correndo -> 16px parado), puxando o jogador para tras.
  const predictedBySeq = new Map();
  let connectionStatus = 'desconectado', authFailed = false, intentionalClose = false;
  let serverOnlineCount = null; // null = desconhecido (reconectando), nunca zero falso
  const validOnlineCount = v => (Number.isInteger(v) && v >= 0 ? v : null);
  function applyOnlineCount(msg) {
    const n = validOnlineCount(msg?.onlineCount);
    if (n === null) return false; // null, negativo, fracionario, texto: mantem o ultimo valido
    const changed = n !== serverOnlineCount;
    serverOnlineCount = n;
    return changed;
  }
  const onlineCountLabel = () => serverOnlineCount === null ? '–' : serverOnlineCount.toLocaleString('pt-BR');
  let guildState = null, serverGuildKnown = false, serverMarketKnown = false, marketListings = [];
  // Mercado tempo real: maior seq ja aplicada e anuncios novos de
  // outro jogador ainda nao vistos na aba A venda (selo NOVO/contador).
  let marketSeqSeen = -1;
  const marketNewIdSet = new Set();
  function syncMarketNewUi() {
    try { if (typeof uiState !== 'undefined') uiState.marketNewIds = [...marketNewIdSet]; } catch {}
  }
  // Banner "Ver anuncio novo" (index) limpa o contador depois de levar
  // ao item; o destaque fica pelo marketHighlightId da tela.
  try {
    window.__WOHG_CLEAR_MARKET_NEW__ = ids => {
      for (const id of ids || [...marketNewIdSet]) marketNewIdSet.delete(id);
      syncMarketNewUi();
    };
  } catch {}
  const marketSeqOfMsg = msg => {
    const v = msg?.marketSeq ?? msg?.seq ?? msg?.market?.marketSeq ?? msg?.market?.seq;
    return Number.isInteger(v) && v >= 0 ? v : null;
  };
  // marketSync com token: funciona tambem pre-join/selecao, onde o
  // socket ainda nao esta amarrado a conta no servidor.
  function requestMarketSync() {
    return send({ type: 'marketSync', ...(serverToken ? { token: serverToken } : {}) });
  }
  let activeDuel = null, pendingDuelOut = null, bossChest = null, bossContribution = null;
  let pendingDeath = null, applyingServerDeath = false, lastChatAt = 0, rateLimitedUntil = 0;
  let lastPanelSignature = '', lastToastKey = '', lastToastAt = 0, syncRequestedFor = null, serverProtocol = 1;
  let suppressMonsterIntentUntil = 0, suppressMonsterIntentKind = null;
  let lastPanelRenderAt = 0, panelRenderTimer = null, lastHudUpdateAt = 0, hudUpdateTimer = null;
  let chatUnread = 0;
  let sessionReplacedFlag = false;
  let deletingOwnAccount = false;
  const suppressMonsterIntentUntilByKind = { basic: 0, skill: 0, pet: 0 };
  const pendingSkillPredictions = new Map(); // seq -> snapshot p/ rollback
  let elixirUseInFlight = false, pendingElixirUse = null, itemActionInFlight = false, itemActionTimer = null;
  // Lembrar login: guarda SO o token de sessao (30 dias) e o nome de login
  // neste aparelho. Senha nunca vai para localStorage/sessionStorage.
  // Desmarcado na tela de entrada: token fica so na aba (sessionStorage).
  const REMEMBER_KEY = 'wohg-remember-session-v1';
  const LEGACY_TOKEN_KEY = 'wohg-server-token-v1';
  let rememberedLogin = '', rememberedInLocal = true, serverSessionExpiresAt = null;
  let authGeneration = 0; // logout/login invalida respostas antigas (/me, sync) que ressuscitariam a conta
  // Escopo dono+geracao de toda resposta assincrona de perfil: sync da
  // conta A que volta depois de trocar p/ B so pode escrever no espelho
  // escopado de A (preserva snapshot/pending explicito do logout), nunca
  // no espelho/tela/jogo/revisao de B. Geracao diferente com o mesmo
  // dono (relogin) tambem nao e a sessao atual: merge preserva o novo.
  function captureAuthScope(ownerId) {
    const id = ownerId || (typeof currentAuthUser === 'function' ? currentAuthUser()?.id : null);
    return id ? { ownerId: id, generation: authGeneration } : null;
  }
  function resolveAuthScope(options = {}) {
    if (options.scope?.ownerId)
      return { ownerId: options.scope.ownerId,
        generation: Number.isInteger(options.scope.generation) ? options.scope.generation : authGeneration };
    if (typeof options === 'string' && options) return captureAuthScope(options);
    if (options.ownerId)
      return { ownerId: options.ownerId,
        generation: Number.isInteger(options.generation) ? options.generation : authGeneration };
    return captureAuthScope();
  }
  function authScopeIsCurrent(scope) {
    return !!scope && scope.generation === authGeneration &&
      (typeof currentAuthUser === 'function' ? currentAuthUser()?.id : null) === scope.ownerId;
  }
  function clearRememberedSession() {
    rememberedLogin = ''; serverSessionExpiresAt = null;
    try { localStorage.removeItem(REMEMBER_KEY); localStorage.removeItem(LEGACY_TOKEN_KEY); } catch {}
    try { sessionStorage.removeItem(REMEMBER_KEY); sessionStorage.removeItem(LEGACY_TOKEN_KEY); } catch {}
  }
  function clearRememberedSessionIfMatches(token) {
    // Outra conta pode ter entrado neste navegador e gravado token novo:
    // aba derrubada nunca apaga a sessao nova compartilhada. Com update
    // pendente/recarregando, o token e o caminho de volta: nao apaga.
    if (!token) return;
    try { if (typeof buildUpdateManager !== 'undefined' && buildUpdateManager.isPending()) return; } catch {}
    for (const storage of [localStorage, sessionStorage]) {
      try {
        const raw = JSON.parse(storage.getItem(REMEMBER_KEY) || 'null');
        if (raw && raw.token === token) storage.removeItem(REMEMBER_KEY);
      } catch {}
    }
    try { if (localStorage.getItem(LEGACY_TOKEN_KEY) === token) localStorage.removeItem(LEGACY_TOKEN_KEY); } catch {}
  }
  let pendingLegacyCharacterMigration = false;
  let mpMarketPriceTouched = false;
  let slotUseInFlight = false;
  let pendingSlotUse = null;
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
  #mpPanel{position:fixed;right:186px;top:14px; /* Marcelo 17:13: online alinhado a esquerda do minimapa, sem sobrepor */z-index:40;width:min(340px,92vw);max-height:calc(100dvh - 212px); /* UX_CLINICAL_20261215 */overflow:auto;color:#fff7d6;background:linear-gradient(180deg,rgba(59,36,19,.95),rgba(28,17,9,.95));border:2px solid #c9a45c;border-radius:14px;padding:10px 12px;font-family:Georgia,serif;box-shadow:0 10px 28px rgba(0,0,0,.55)}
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
  #mpToggle{font-size:14px;min-height:44px;min-width:44px;padding:8px 14px}
  /* Contador junto ao minimapa (topo direito), sem cobrir a barra do
     chefe: retrato desce abaixo de chefe+minimapa, paisagem curta
     fica logo abaixo do minimapa em vez de flutuar longe dele. */
  @media(max-width:900px){#mpPanel{top:14px;right:150px}}
  @media(max-width:760px) and (orientation:portrait){#mpPanel{top:14px;right:132px;max-height:calc(100dvh - 194px)}}
  @media(max-height:620px) and (orientation:landscape){#mpPanel{top:14px;right:138px;max-height:calc(100dvh - 154px)}}
  .mpPartyCompact{margin-top:6px;font-size:12px}.mpPartyCompact .mpRow{margin:2px 0}
  #mpInvite{position:fixed;left:50%;top:86px;transform:translateX(-50%);z-index:60;max-width:min(440px,92vw);color:#fff7d6;background:linear-gradient(180deg,rgba(88,52,20,.97),rgba(42,25,11,.97));border:2px solid #ffd978;border-radius:16px;padding:14px 18px;font-family:Georgia,serif;box-shadow:0 14px 36px rgba(0,0,0,.6);text-align:center}
  #mpInvite button{margin:8px 5px 0;background:linear-gradient(180deg,#b97f35,#7c4d1c);color:#fff7d6;border:1px solid #ffd978;border-radius:10px;padding:7px 16px;cursor:pointer;font-family:Georgia,serif}
  #mpDuelBanner{position:fixed;left:50%;top:152px;transform:translateX(-50%);z-index:45;color:#fff7d6;background:linear-gradient(180deg,rgba(127,29,29,.95),rgba(69,10,10,.95));border:2px solid #fca5a5;border-radius:999px;padding:7px 16px;font-family:Georgia,serif;font-size:14px;box-shadow:0 10px 28px rgba(0,0,0,.55);pointer-events:none;text-align:center}
  #mpSocial{position:fixed;right:64px;top:214px;z-index:41;width:min(320px,calc(100vw - 76px));max-height:calc(100dvh - 230px);overflow:auto;color:#fff7d6;background:linear-gradient(180deg,rgba(59,36,19,.97),rgba(28,17,9,.97));border:2px solid #c9a45c;border-radius:14px;padding:12px;font-family:Georgia,serif;box-shadow:0 10px 28px rgba(0,0,0,.55)}
  #mpSocial h3{margin:0;color:#ffd978;font-size:17px}#mpSocial .mpRow{display:flex;justify-content:space-between;gap:6px;align-items:center;margin:4px 0;font-size:13px}
  #mpSocial button{background:linear-gradient(180deg,#8a5a2b,#5f3a17);color:#fff7d6;border:1px solid #ffd978;border-radius:10px;padding:7px 10px;min-height:38px;cursor:pointer;font-family:Georgia,serif}
  #mpSocial button:disabled{opacity:.45}#mpSocial input{flex:1;min-width:0;background:#1c1109;color:#fff7d6;border:1px solid #c9a45c;border-radius:8px;padding:9px;font-size:16px;letter-spacing:2px}
  #mpSocial .mpCard{border:1px solid rgba(201,164,92,.55);border-radius:10px;padding:7px 8px;margin:6px 0;background:rgba(0,0,0,.22)}
  #mpSocial .mpSmall{font-size:11px;opacity:.92}.mpFriendCode{font-size:24px;font-weight:900;letter-spacing:4px;color:#ffd978}
  @media(max-width:900px){#mpSocial{top:180px;right:56px;max-height:calc(100dvh - 196px)}}
  #mpInspect{position:fixed;left:14px;top:86px;z-index:55;width:min(460px,calc(100vw - 28px));color:#fff7d6;background:linear-gradient(180deg,rgba(59,36,19,.97),rgba(24,15,8,.97));border:2px solid #c9a45c;border-radius:22px;padding:10px;font-family:Georgia,serif;box-shadow:0 22px 54px rgba(0,0,0,.68),inset 0 1px 0 rgba(255,247,214,.22)}
  #mpInspect .dollStage{height:396px!important;min-height:396px!important;margin:0;max-width:none}
  #mpInspect .dollFigure{width:248px!important;height:248px!important;bottom:78px!important;z-index:3}
  #mpInspect .dollFigure .spritePreview{width:248px!important;height:248px!important}
  #mpInspect .dollPedestal{width:220px;height:54px;bottom:62px!important}
  #mpInspect .dollName{bottom:84px!important;max-width:calc(100% - 190px);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
  #mpInspect .mpInspectClose{position:absolute;right:8px;top:8px;z-index:9;width:38px;height:38px;min-height:38px;padding:0;border-radius:50%;background:linear-gradient(180deg,#8a5a2b,#5f3a17);color:#fff7d6;border:1px solid #ffd978;font-size:19px;line-height:1;cursor:pointer;font-family:Georgia,serif}
  #mpInspect .mpInspectLoading{display:grid;place-items:center;height:396px;font-size:15px;color:#e7d8ae}
  #mpSocial .mpInspectName{background:none;border:0;color:#fff7d6;padding:2px 0;min-height:0;font:inherit;text-align:left;cursor:pointer;text-decoration:underline dotted rgba(255,217,120,.65);text-underline-offset:3px}
  #mpSocial .mpInspectName:hover,#mpSocial .mpInspectName:focus-visible{color:#ffd978}
  @media(max-width:760px){#mpInspect{left:8px;right:8px;top:auto;bottom:92px;width:auto;padding:8px}#mpInspect .dollStage{height:368px!important;min-height:368px!important}#mpInspect .dollFigure{width:216px!important;height:216px!important;bottom:72px!important}#mpInspect .dollFigure .spritePreview{width:216px!important;height:216px!important}#mpInspect .mpInspectLoading{height:368px}}
  @media(max-width:760px){#mpChat{bottom:104px;width:72vw}#mpPanel{top:14px;right:132px;max-width:92vw;max-height:calc(100dvh - 166px)}}`;
  document.head.appendChild(style);
  const panel = document.createElement('div'); panel.id = 'mpPanel'; panel.style.display = 'none';
  const chat = document.createElement('div'); chat.id = 'mpChat'; chat.style.display = 'none';
  chat.innerHTML = '<div id="mpChatLog" aria-label="Histórico do chat"></div><button id="mpChatNew" type="button" aria-label="Ir para as mensagens novas"></button><input id="mpChatInput" maxlength="160" placeholder="Conversar (Enter)" aria-label="Conversar" readonly tabindex="-1">';
  const duelBanner = document.createElement('div'); duelBanner.id = 'mpDuelBanner'; duelBanner.style.display = 'none';
  const socialPanel=document.createElement('div');socialPanel.id='mpSocial';socialPanel.style.display='none';
  const inspectPanel=document.createElement('div');inspectPanel.id='mpInspect';inspectPanel.style.display='none';inspectPanel.setAttribute('role','dialog');inspectPanel.setAttribute('aria-label','Equipamentos de outro personagem');
  document.body.append(panel, chat, duelBanner, socialPanel, inspectPanel);

  const sentPartyItems = new Map(); // id -> {at,key,quantity} do envio PT confirmado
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
  // Marcelo 2026-12-16: digitacao do chat SO abre no Enter. O campo nasce
  // readonly e fora do Tab; clique/toque nao foca e foco sem Enter e
  // revogado na hora, para tecla do jogo (WASD, 1-4, Q, R...) nunca cair
  // na digitacao nem ficar presa nela.
  let chatTyping = false;
  const chatInputEl = () => document.getElementById('mpChatInput');
  function openChatTyping() {
    const input = chatInputEl(); if (!input) return;
    chatTyping = true; input.readOnly = false;
    if (typeof resetHeldInput === 'function') resetHeldInput();
    input.focus();
  }
  function closeChatTyping() {
    const input = chatInputEl();
    chatTyping = false;
    if (input) { input.readOnly = true; if (document.activeElement === input) input.blur(); }
  }
  (function initChatTypingGate() {
    const input = chatInputEl(); if (!input) return;
    // Beta 4.19: no celular nao existe Enter fisico para abrir; o toque
    // no campo pequeno abre a digitacao. No PC a regra antiga fica.
    const coarseTouch = () => !!(window.matchMedia && window.matchMedia('(pointer:coarse)').matches);
    if (coarseTouch()) input.placeholder = 'Conversar';
    input.addEventListener('pointerdown', e => {
      if (chatTyping) return;
      e.preventDefault();
      if (coarseTouch() && e.pointerType !== 'mouse') openChatTyping();
    });
    input.addEventListener('focus', () => { if (!chatTyping) { input.readOnly = true; input.blur(); } });
    input.addEventListener('blur', () => { chatTyping = false; input.readOnly = true; });
  })();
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
  // Tipos economicos que cliente desatualizado nao opera (Beta 4.9).
  // Cancelar anuncio fica fora: e protetivo (devolve item ao dono) e o
  // servidor tambem permite, para nao duplicar item em confirmacao tardia.
  const BUILD_UPDATE_ECONOMIC_TYPES = new Set(['marketCreate', 'marketBuy',
    'npcBuyPotion', 'itemAction', 'partyItemSend', 'partyItemRespond', 'useCharacterSlotItem',
    'useDualbladeUnlockItem', 'useElixir', 'autoAttackBuyPro', 'guildCreate',
    'guildInvite', 'guildRespond', 'guildLeave', 'guildRole', 'guildKick',
    'guildTransfer', 'guildDissolve', 'guildPromote', 'guildDemote']);
  function send(msg) {
    if (!ws || ws.readyState !== 1) return false;
    if (msg && BUILD_UPDATE_ECONOMIC_TYPES.has(msg.type) &&
        typeof buildUpdateManager !== 'undefined' && buildUpdateManager.isEconomyPaused()) {
      toastSafe(buildUpdateManager.state().serverOlder
        ? 'Servidor atualizando. Mercado pausado por instantes. Seu progresso está salvo.'
        : 'Nova versão do jogo disponível. Mercado pausado até atualizar. Seu progresso está salvo.', 5200);
      return false;
    }
    // Carimbo de build nas operacoes que o servidor fiscaliza.
    if (msg && (BUILD_UPDATE_ECONOMIC_TYPES.has(msg.type) ||
        ['join', 'marketCancel', 'marketSync', 'prepareClientUpdate', 'autoAttack'].includes(msg.type)) &&
        msg.buildId === undefined)
      msg = { ...msg, buildId: BUILD_ID, buildSeq: BUILD_SEQ };
    if (msg && ['join', 'marketSync', 'guildSync', 'syncRequest'].includes(msg.type) && msg.tabId === undefined)
      msg = { ...msg, tabId: TAB_ID, reconnectReason: nextReconnectReason, ownerEpoch, ownerBootId };
    // Beta 4.35: move/state com buffer cheio e descartado e o proximo
    // tick manda posicao fresca, em vez de enfileirar atraso na frente
    // do hbAck. Comando economico nunca cai aqui.
    if (msg && (msg.type === 'move' || msg.type === 'state') && ws.bufferedAmount > 16384) return false; // Beta 4.36: fila de estado menor
    try { ws.send(JSON.stringify(msg)); return true; } catch { return false; }
  }
  function sendGuarded(msg, label) {
    if (Date.now() < rateLimitedUntil) { toastSafe('Servidor pediu uma pausa por excesso de pedidos. Tente de novo em instantes.'); return false; }
    if (!send(msg)) { toastSafe('Sem conexão com o servidor agora. ' + (label || 'Nada foi alterado.')); return false; }
    return true;
  }
  // Toda chamada tem timeout: sem ele, uma resposta que nunca chega
  // prendia a tela em "Entrando..." p/ sempre (Marcelo, 2026-12-17).
  let httpInFlight = 0;
  async function api(path, options = {}, token = serverToken) {
    httpInFlight++;
    const { timeoutMs = 20000, ...rest } = options;
    const headers = { 'content-type': 'application/json', 'x-wohg-build': BUILD_ID, 'x-wohg-build-seq': String(BUILD_SEQ), ...(rest.headers || {}) };
    if (token) headers.authorization = 'Bearer ' + token;
    const controller = typeof AbortController !== 'undefined' ? new AbortController() : null;
    const timer = controller ? setTimeout(() => controller.abort(), timeoutMs) : null;
    try {
      const res = await fetch(path, { ...rest, headers,
        signal: rest.signal || (controller ? controller.signal : undefined) });
      let data = {}; try { data = await res.json(); } catch {}
      // Handshake em TODA resposta HTTP (login inclusive). Se o reload
      // vai acontecer agora, a resposta de sucesso NAO e descartada:
      // quem chamou recebe o dado (a pagina ja esta saindo) em vez de
      // um erro que faria a UI desfazer operacao ja executada.
      checkBuildHandshake(data);
      return { status: res.status, data };
    } catch (err) {
      if (err && err.name === 'AbortError') {
        const timeout = new Error('Servidor demorou para responder. Tente de novo.');
        timeout.code = 'api_timeout';
        throw timeout;
      }
      throw err;
    } finally { if (timer) clearTimeout(timer); httpInFlight = Math.max(0, httpInFlight - 1); }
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
  const BUILD_ID = 'v4.36-20261224-ws-lease-sem-roubo';
  const VERSION_MATCH = BUILD_ID.match(/^v(\d+)\.(\d+)-/);
  const UPDATE_NUMBER = VERSION_MATCH ? Number(VERSION_MATCH[1]) : null;
  const GAME_VERSION = VERSION_MATCH ? 'Beta ' + VERSION_MATCH[1] + '.' + VERSION_MATCH[2] : 'Beta';
  // Sequencia monotona inteira da build (Beta 4.9 = 40009,
  // Beta 4.10 = 40010): comparar
  // numero, nunca texto solto, para downgrade/overlap nao recarregar.
  const BUILD_SEQ = VERSION_MATCH ? Number(VERSION_MATCH[1]) * 10000 + Number(VERSION_MATCH[2]) : 0; // major*10000+minor
  let buildReloading = false;
  // Versao visivel derivada do BUILD_ID: sem hardcode divergente no HTML.
  try {
    const label = 'Versão ' + GAME_VERSION;
    window.__WOHG_VERSION_LABEL = label;
    document.querySelectorAll('[data-game-version]').forEach(el => { el.textContent = label; });
  } catch {}
  /*WOHG-UPDATE-CORE-START*/
  // Nucleo puro do auto-update (Beta 4.9, Marcelo 2026-12-21: aba aberta
  // antes do deploy ficou no cliente velho sem pilhagem). Testavel sem DOM:
  // cliente-atualizacao-automatica-test.mjs fatia este bloco e simula.
  function wohgParseBuildVersion(buildId) {
    const m = String(buildId || '').match(/^v(\d+)\.(\d+)-/);
    return m ? [Number(m[1]), Number(m[2])] : null;
  }
  function wohgBuildSeq(buildId, buildSeq) {
    // Seq deriva SO do buildId: seq solta forjada ou de formula velha
    // nao decide nada. Build legada sem versao = null.
    const v = wohgParseBuildVersion(buildId);
    return v ? v[0] * 10000 + v[1] : null;
  }
  // So servidor MAIS NOVO dispara update. Servidor mais velho (overlap de
  // deploy, rollback, instancia antiga respondendo status) nunca faz o
  // cliente novo recarregar para tras nem entrar em ping-pong.
  function wohgIsNewerBuild(serverBuild, serverSeq, clientBuild, clientSeq) {
    if (!serverBuild || serverBuild === clientBuild) return false;
    const sSeq = wohgBuildSeq(serverBuild, serverSeq);
    const cSeq = wohgBuildSeq(clientBuild, clientSeq);
    if (sSeq !== null && cSeq !== null) return sSeq > cSeq;
    return false; // servidor legado/sem versao: nunca recarrega para tras
  }
  function createWohgBuildUpdateManager(deps) {
    const { clientBuild, clientSeq, storage, now, isSafe, reload, onState, urlRecord } = deps;
    const maxAttempts = deps.maxAttempts || 3;
    const attemptWindowMs = deps.attemptWindowMs || 10 * 60 * 1000;
    const KEY = 'wohg-build-update-v1';
    let target = null, targetSeq = null, detectedAt = 0;
    let reloading = false, blocked = false, attempts = 0, serverOlder = false, serverBuildSeen = null;
    let refundedTo = null, lastAttempt = null; // Beta 4.34: abort nao consome tentativa
    function readRecord() {
      try { const r = JSON.parse(storage && storage.getItem(KEY) || 'null');
        return r && typeof r === 'object' ? r : null; } catch { return null; }
    }
    function writeRecord(r) {
      try { if (!storage) return false;
        if (r) storage.setItem(KEY, JSON.stringify(r)); else storage.removeItem(KEY);
        return true;
      } catch { return false; }
    }
    function freshRecord(t) {
      // localStorage quebrado nao vira reload infinito: a tentativa
      // tambem viaja na URL (wohgTry) e o teto de 3 vale pelo maior
      // dos dois registros.
      let rec = readRecord();
      if (!rec || rec.target !== target || t - Number(rec.firstAt || 0) > attemptWindowMs)
        rec = { target, attempts: 0, firstAt: t, lastAt: 0 };
      if (urlRecord && urlRecord.target === target
          && t - Number(urlRecord.firstAt || 0) <= attemptWindowMs
          && Number(urlRecord.attempts || 0) > rec.attempts)
        rec = { target, attempts: Number(urlRecord.attempts) || 0,
          firstAt: Number(urlRecord.firstAt) || t, lastAt: rec.lastAt || 0 };
      if (refundedTo !== null && rec.target === target) rec.attempts = Math.min(rec.attempts, refundedTo);
      return rec;
    }
    function state() {
      return { clientBuild, clientSeq, target, targetSeq, detectedAt,
        reloading, blocked, attempts, serverOlder, serverBuildSeen,
        pending: !!target && !reloading };
    }
    function emit() { try { if (onState) onState(state()); } catch {} }
    function tryReload(manual) {
      if (!target || reloading) return false;
      const t = now();
      // Momento seguro decide a fiacao (combate/transacao/formulario).
      // Clique manual do jogador tambem espera operacao pendente drenar:
      // isSafe(true) so libera o que e escolha dele, nao transacao em voo.
      if (!isSafe(!!manual, t - detectedAt)) { emit(); return false; }
      let rec = freshRecord(t);
      if (rec.attempts >= maxAttempts) {
        if (!manual) { blocked = true; attempts = rec.attempts; writeRecord(rec); emit(); return false; }
        rec = { target, attempts: 0, firstAt: t, lastAt: 0 }; // clique explicito reinicia a janela
      }
      rec.attempts += 1; rec.lastAt = t; attempts = rec.attempts; blocked = false; refundedTo = null; lastAttempt = { target, attempts: rec.attempts, firstAt: rec.firstAt };
      writeRecord(rec); // persistente por build alvo, antes de sair da pagina
      reloading = true; emit();
      reload(target, rec.attempts, rec.firstAt, !!manual);
      return true;
    }
    // Retorna true so quando o reload vai acontecer agora. Detectado mas
    // adiado (combate, transacao) retorna false: quem chamou entrega a
    // resposta normalmente, sem descartar sucesso ja executado.
    function check(data) {
      const serverBuild = data && typeof data === 'object' ? data.buildId : data;
      const serverSeq = data && typeof data === 'object' ? data.buildSeq : null;
      if (!wohgIsNewerBuild(serverBuild, serverSeq, clientBuild, clientSeq)) {
        const rec = readRecord();
        if (rec && rec.target === clientBuild) writeRecord(null); // chegou no alvo: limpa
        // Servidor mais velho (overlap/rollback): sem downgrade, mas a
        // economia pausa com pill ate o servidor alcancar esta build.
        const sSeq = wohgBuildSeq(serverBuild, serverSeq);
        const cSeq = wohgBuildSeq(clientBuild, clientSeq);
        const older = !!serverBuild && sSeq !== null && cSeq !== null && sSeq < cSeq;
        if (older !== serverOlder || serverBuildSeen !== serverBuild) {
          serverOlder = older; serverBuildSeen = serverBuild; emit();
        }
        return false;
      }
      if (serverOlder) { serverOlder = false; emit(); }
      if (target !== serverBuild) {
        target = serverBuild; targetSeq = wohgBuildSeq(serverBuild, serverSeq);
        detectedAt = now(); blocked = false;
        const rec = freshRecord(detectedAt);
        attempts = rec.attempts;
        if (attempts >= maxAttempts) blocked = true;
        emit();
      }
      return tryReload(false);
    }
    function tick() { return target && !reloading && !blocked ? tryReload(false) : false; }
    function manualReload() { return tryReload(true); }
    function abortReload() { if (!reloading) return; reloading = false;
      // Reload abortado por perigo nao gastou tentativa: devolve 1.
      if (lastAttempt && lastAttempt.target === target) {
        const rec = freshRecord(now());
        if (rec.attempts === lastAttempt.attempts && rec.attempts > 0) {
          rec.attempts -= 1; attempts = rec.attempts; refundedTo = rec.attempts; writeRecord(rec);
        }
        lastAttempt = null;
      }
      emit(); }
    return { check, tick, manualReload, abortReload, state, isPending: () => !!target,
      isEconomyPaused: () => !!target || serverOlder };
  }
  /*WOHG-UPDATE-CORE-END*/
  // ---- Fiacao do auto-update no jogo real ----
  let updateSyncSettled = true, updateSyncStartedFor = null;
  let updatePrepareAcked = false, pendingUpdateRejoinToken = null;
  const UPDATE_REJOIN_KEY = 'wohg-update-rejoin-v1';
  function buildUpdateBusy() {
    return pendingOps.size > 0 || slotUseInFlight || elixirUseInFlight ||
      itemActionInFlight || !!pendingDuelOut || httpInFlight > 0;
  }
  function buildUpdateSensitiveForm(ageMs) {
    // Formulario/Pix/chat digitado: adia, com teto de 10min (pedido de
    // Glorys e idempotente no servidor e o QR volta na aba de compra).
    if (ageMs > 10 * 60 * 1000) return false;
    try {
      const el = document.activeElement;
      if (el && ['INPUT', 'TEXTAREA', 'SELECT'].includes(el.tagName) &&
          String(el.value || '').trim()) return true;
      // Formulario da landing (login/cadastro) com algo digitado segura
      // o reload mesmo sem foco no campo.
      for (const input of document.querySelectorAll('#authPanel input, #landingPanel input, #characterCreatePanel input'))
        if (String(input.value || '').trim()) return true;
      if (typeof uiState !== 'undefined' && game && game.serviceId === 'vendor' &&
          ['buyGlorys', 'withdrawGlorys'].includes(uiState.marketTab) &&
          !document.getElementById('servicePanel')?.classList.contains('hidden')) return true;
    } catch {}
    return false;
  }
  function buildUpdateIsSafe(manual, ageMs) {
    if (buildUpdateBusy()) return false; // transacao em voo nunca e interrompida
    if (!updateSyncSettled && ageMs < 8000) return false; // sync confirmado ou timeout
    if (!game || !game.player) return true; // landing/selecao: ja
    if (ageMs < 3000 && !manual) return false; // aviso curto antes de sair
    const inTown = typeof inCity === 'function' && inCity(game.player);
    if (inTown) return !buildUpdateSensitiveForm(ageMs) || manual;
    // Fora da cidade: combate recente (<10s, janela do fantasma do
    // servidor), duelo e domo do Kaito NUNCA sao forcados por relogio,
    // nem pelo clique manual sem sair do perigo. Permadeath ligado:
    // reload em combate pode apagar o personagem.
    if (activeDuel) return false;
    if (game.dome && game.dome.inside) return false;
    if (Date.now() - (game.lastCombat || 0) < 10000) return false;
    return !buildUpdateSensitiveForm(ageMs) || manual;
  }
  function renderBuildUpdateBanner(st) {
    let box = document.getElementById('mpBuildUpdate');
    if (!st || (!st.target && !st.serverOlder)) { box?.remove(); return; }
    if (!box) {
      box = document.createElement('div'); box.id = 'mpBuildUpdate';
      box.setAttribute('role', 'status');
      box.style.cssText = 'position:fixed;left:50%;top:14px;transform:translateX(-50%);z-index:10000;background:rgba(24,17,10,.97);border:1px solid #d9ad55;border-radius:999px;padding:8px 14px;color:#fff7d6;font:700 13px Georgia,serif;box-shadow:0 10px 28px rgba(0,0,0,.5);display:flex;gap:10px;align-items:center;max-width:94vw';
      const text = document.createElement('span'); text.id = 'mpBuildUpdateText';
      const btn = document.createElement('button'); btn.type = 'button';
      btn.textContent = 'Atualizar agora';
      btn.style.cssText = 'background:#8a5a2b;color:#fff7d6;border:1px solid #ffd978;border-radius:999px;padding:6px 12px;min-height:36px;cursor:pointer;font-family:Georgia,serif;font-weight:700';
      btn.style.display = st.serverOlder && !st.target ? 'none' : '';
      btn.onclick = () => { if (!buildUpdateManager.manualReload())
        toastSafe('Aguarde sair do combate e terminar a operação atual para atualizar com segurança.', 5200); };
      box.append(text, btn);
      document.body.appendChild(box);
    }
    const text = document.getElementById('mpBuildUpdateText');
    if (text) text.textContent = st.serverOlder && !st.target
      ? 'Servidor atualizando. Mercado pausado por instantes.'
      : st.blocked
      ? 'Não consegui atualizar sozinho. Seu progresso está salvo no servidor.'
      : st.reloading ? 'Atualizando o jogo...'
      : 'Nova versão do jogo disponível. Atualizando em segurança, mercado pausado.';
  }
  function prepareBuildUpdateReload(targetBuild) {
    // Intencao de reentrada de uso unico, so nesta aba (sessionStorage):
    // slot, build alvo, conta e token que o servidor guardou com a
    // posicao/PT. Vale 2min; morreu ou sessao trocou, cai na selecao.
    try {
      if (game && game.player && Number.isInteger(game.player.slotIndex)) {
        const token = requestId('update-rejoin') + '-' + Math.random().toString(16).slice(2, 12);
        sessionStorage.setItem(UPDATE_REJOIN_KEY, JSON.stringify({
          slotIndex: game.player.slotIndex, targetBuild, at: Date.now(),
          accountId: (typeof currentAuthUser === 'function' ? currentAuthUser()?.id : null) || null,
          token }));
        send({ type: 'prepareClientUpdate', slotIndex: game.player.slotIndex, rejoinToken: token });
      }
    } catch {}
    try { if (game && typeof saveGame === 'function') saveGame(true); } catch {}
  }
  const buildUpdateManager = createWohgBuildUpdateManager({
    clientBuild: BUILD_ID, clientSeq: BUILD_SEQ,
    storage: (() => { try { return localStorage; } catch { return null; } })(),
    urlRecord: (() => { try {
      const q = new URLSearchParams(location.search);
      const t = q.get('build'), tries = Number(q.get('wohgTry') || 0);
      return t && tries > 0 ? { target: t, attempts: tries, firstAt: Number(q.get('wohgFirst') || 0) } : null;
    } catch { return null; } })(),
    now: () => Date.now(),
    isSafe: buildUpdateIsSafe,
    reload: async (targetBuild, attempts, firstAt) => {
      buildReloading = true;
      updatePrepareAcked = false;
      prepareBuildUpdateReload(targetBuild);
      // Espera o ack do prepare (teto 800ms) e reconfere o perigo:
      // entrou em combate/duelo nesse meio tempo, aborta o reload e
      // tenta de novo quando sair, sem perder o personagem.
      const deadline = Date.now() + 800;
      while (!updatePrepareAcked && Date.now() < deadline && game?.player)
        await new Promise(r => setTimeout(r, 50));
      if (game?.player && !buildUpdateIsSafe(true, 999999)) {
        buildReloading = false;
        try { sessionStorage.removeItem(UPDATE_REJOIN_KEY); } catch {}
        buildUpdateManager.abortReload();
        toastSafe('Atualização adiada: saia do perigo para atualizar com segurança.', 5200);
        return;
      }
      intentionalClose = true;
      try { ws && ws.close(); } catch {}
      try {
        const url = new URL(location.href);
        url.searchParams.set('build', targetBuild);
        url.searchParams.set('wohgTry', String(attempts || 1));
        url.searchParams.set('wohgFirst', String(firstAt || Date.now()));
        location.replace(url.toString());
      } catch { try { location.reload(); } catch {} }
    },
    onState: st => {
      renderBuildUpdateBanner(st);
      if (st.target && updateSyncStartedFor !== st.target) {
        updateSyncStartedFor = st.target;
        updateSyncSettled = false;
        // Salva e confirma no servidor antes de recarregar (timeout 8s
        // no isSafe: sync travado nao prende o jogador no cliente velho).
        try { if (game && typeof saveGame === 'function') saveGame(true); } catch {}
        Promise.resolve()
          .then(() => (typeof syncProfileNow === 'function' && serverToken) ? syncProfileNow() : true)
          .catch(() => false)
          .finally(() => { updateSyncSettled = true; buildUpdateManager.tick(); });
      }
    },
  });
  if (typeof window !== 'undefined') window.__WOHG_UPDATE__ = buildUpdateManager;
  function checkBuildHandshake(data) { return buildUpdateManager.check(data); }
  // Reavalia o momento seguro a cada 500ms enquanto houver update pendente
  // (saiu do combate, fechou painel, entrou na cidade, drenou transacao).
  setInterval(() => { if (buildUpdateManager.isPending()) buildUpdateManager.tick(); }, 500);
  // Deteccao: poll com timeout e jitter, sem pular aba oculta no codigo
  // (o navegador pode estrangular timer oculto, por isso visibility/
  // pageshow/focus/online conferem na hora ao voltar, e o servidor
  // bloqueia mercado de build velho mesmo com a aba oculta).
  let buildPollInFlight = false;
  async function pollServerBuild() {
    if (buildReloading || buildPollInFlight) return;
    buildPollInFlight = true;
    try {
      const controller = typeof AbortController !== 'undefined' ? new AbortController() : null;
      const timer = controller ? setTimeout(() => controller.abort(), 5000) : null;
      const res = await fetch('/api/auth/status', { method: 'GET', cache: 'no-store',
        headers: { 'x-wohg-build': BUILD_ID },
        signal: controller ? controller.signal : undefined });
      if (timer) clearTimeout(timer);
      const data = await res.json().catch(() => ({}));
      checkBuildHandshake(data);
    } catch {} finally { buildPollInFlight = false; }
  }
  setInterval(pollServerBuild, 15000 + Math.floor(Math.random() * 3000));
  document.addEventListener('visibilitychange', () => { if (!document.hidden) pollServerBuild(); });
  addEventListener('pageshow', () => pollServerBuild());
  addEventListener('focus', () => pollServerBuild());
  addEventListener('online', () => pollServerBuild());
  let probePromise = null, probeRetryAt = 0;
  async function probeServer(maxMs = 30000) {
    if (serverMode === true) return true;
    if (serverMode === false && Date.now() < probeRetryAt) return false;
    if (probePromise) {
      // Quem pede prazo curto nao herda o probe inicial de 30s: login
      // nao pode ficar atras de um status pendurado da abertura da pagina.
      return Promise.race([probePromise,
        new Promise(r => setTimeout(() => r(serverMode === true), Math.max(0, maxMs)))]);
    }
    probePromise = (async () => {
      const startedAt = Date.now();
      const startGeneration = authGeneration;
      const wakeDelay = setTimeout(showWakeLoading, 2500);
      try {
        while (Date.now() - startedAt < maxMs) {
          try {
            const controller = typeof AbortController !== 'undefined' ? new AbortController() : null;
            const timeout = controller ? setTimeout(() => controller.abort(), Math.min(3000, Math.max(500, maxMs - (Date.now() - startedAt)))) : null;
            const res = await fetch('/api/auth/status', { method: 'GET', signal: controller ? controller.signal : undefined });
            if (timeout) clearTimeout(timeout);
            let data = {}; try { data = await res.json(); } catch {}
            if (checkBuildHandshake(data)) return false;
            if (data.serverAccounts === true) { // 503 durante deploy tambem e servidor: login nao cai no espelho local
              serverStorage = data.storage || null;
              if (data.protocol >= 2) { serverProtocol = data.protocol; capabilities.add('authoritative'); }
              syncStatus = data.persistent ? 'Conta salva no banco externo' : 'Conta salva neste servidor';
              serverMode = true;
              return true;
            }
            if (res.status === 404) {
              // Login direto pode ter entrado enquanto o probe inicial
              // esperava: probe velho nunca derruba sessao ja provada.
              if (startGeneration === authGeneration && !serverToken) {
                serverMode = false; probeRetryAt = Date.now() + 30000;
              }
              return serverMode === true;
            }
          } catch { /* servidor acordando ou rede oscilando: tenta de novo */ }
          if (serverMode === true) return true;
          await new Promise(r => setTimeout(r, 750));
        }
        if (startGeneration === authGeneration && !serverToken) {
          serverMode = false; probeRetryAt = Date.now() + 5000; // deploy/rede: proxima tentativa reprova, nao fica preso offline
        }
        return serverMode === true;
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
  const LOOT_ACK_LIMIT = 200;
  function lootAcks(userId) {
    const user = userId ? { id: userId } : currentAuthUser();
    if (!user) return [];
    const list = parseStored(LOOT_ACK_KEY + ':' + user.id);
    return Array.isArray(list) ? [...new Set(list.filter(v => typeof v === 'string'))].slice(-LOOT_ACK_LIMIT) : [];
  }
  function recordLootAck(id) {
    if (!id) return;
    const user = currentAuthUser(); if (!user) return;
    const list = lootAcks(user.id).filter(v => v !== id);
    list.push(id);
    try { localStorage.setItem(LOOT_ACK_KEY + ':' + user.id, JSON.stringify(list.slice(-LOOT_ACK_LIMIT))); } catch {}
  }

  // Exclusao explicita de personagem (Marcelo, 2026-12-17: Kazuto
  // Kirigaya voltava apos apagar). A marca vivia so na memoria da
  // pagina e so com slot+createdAt: recarregar/sair antes do sync, ou
  // createdAt ausente no espelho local, perdia a exclusao e o merge
  // restaurava o personagem do servidor. Agora a marca guarda a
  // identidade (slot+nome+classe+createdAt), fica persistida no
  // aparelho por conta ate o servidor confirmar, e lapide de exclusao
  // vinda no perfil (deletedCharacters) barra espelho velho de outro
  // aparelho/aba. Recriar o mesmo nome depois (createdAt novo) entra.
  const pendingDeletedSlots = new Set();
  const pendingDeletedCharacters = [];
  const PENDING_DELETED_KEY = 'wohg-pending-deleted-characters-v1';
  const DELETED_TOMBSTONE_KEY = 'wohg-deleted-characters-v1';
  const normalizeCharName = value => String(value || '').normalize('NFD')
    .replace(/[\u0300-\u036f]/g, '').trim().toLowerCase().replace(/\s+/g, ' ');
  const characterIdentityMatches = (a, b) => !!a && !!b &&
    normalizeCharName(a.name) === normalizeCharName(b.name) &&
    (!a.classId || !b.classId || a.classId === b.classId) &&
    !(Number.isFinite(a.createdAt) && a.createdAt > 0 &&
      Number.isFinite(b.createdAt) && b.createdAt > 0 && a.createdAt !== b.createdAt);
  const deletedEntryMatches = (entry, char, slot) => !!entry && !!char &&
    // Recriado depois da lapide: nao casa, mesmo nome/classe/slot e
    // mesmo se a lapide antiga nao tem createdAt (SECUPRETO).
    !(Number.isFinite(entry.at) && Number.isFinite(char.createdAt) &&
      char.createdAt > entry.at) &&
    (entry.slot === slot || entry.slotIndex === slot ||
      (Number.isFinite(entry.createdAt) && entry.createdAt > 0 && entry.createdAt === char.createdAt)) &&
    characterIdentityMatches(entry, char);
  function sanitizeDeletedEntries(list) {
    const out = [], seen = new Set();
    for (const e of Array.isArray(list) ? list : []) {
      if (!e || typeof e.name !== 'string' || !e.name.trim()) continue;
      const entry = { slot: Number.isInteger(e.slot) ? e.slot
          : (Number.isInteger(e.slotIndex) ? e.slotIndex : null),
        slotIndex: Number.isInteger(e.slotIndex) ? e.slotIndex
          : (Number.isInteger(e.slot) ? e.slot : null),
        name: String(e.name).slice(0, 24),
        classId: typeof e.classId === 'string' ? e.classId.slice(0, 24) : null,
        createdAt: Number.isFinite(e.createdAt) && e.createdAt > 0 ? e.createdAt : null,
        at: Number.isFinite(e.at) ? e.at : (Number.isFinite(Date.parse(e.at)) ? Date.parse(e.at) : null),
        // Dono da marca: pending em memoria era global e vazava de uma
        // conta para outra no mesmo aparelho/aba (todas as contas caiam
        // na tela de criar). reason separa apagar manual de morte:
        // morte nunca vira exclusao explicita no servidor.
        ownerId: typeof (e.ownerId || e.accountId) === 'string' ? String(e.ownerId || e.accountId).slice(0, 80) : null,
        reason: e.reason === 'death' ? 'death' : 'manual',
        cause: typeof e.cause === 'string' ? e.cause.slice(0, 80) : null };
      const key = [entry.ownerId, entry.reason, entry.slot, normalizeCharName(entry.name), entry.classId, entry.createdAt].join('|');
      if (seen.has(key)) continue;
      seen.add(key); out.push(entry);
    }
    return out.slice(-100);
  }
  function storedDeletedEntries(key, userId) {
    if (!userId) return [];
    // Chave ja e escopada por conta; entrada legada sem dono vale, mas
    // entrada com dono diferente e contaminacao de outra conta: fora.
    return sanitizeDeletedEntries(parseStored(key + ':' + userId))
      .filter(e => !e.ownerId || e.ownerId === userId);
  }
  function persistDeletedEntries(key, userId, list) {
    if (!userId) return;
    try {
      const clean = sanitizeDeletedEntries(list);
      if (clean.length) localStorage.setItem(key + ':' + userId, JSON.stringify(clean));
      else localStorage.removeItem(key + ':' + userId);
    } catch {}
  }
  function pendingDeletedFor(userId) {
    if (!userId) return [];
    // Marca de morte so vale com permadeath ligado: desligado, morte e
    // respawn e marca velha nao esconde nem apaga o personagem vivo.
    const deathMarksCount = PERMADEATH_ENABLED || serverPermadeathEnabled === true;
    return sanitizeDeletedEntries([
      ...storedDeletedEntries(PENDING_DELETED_KEY, userId),
      // Memoria SO da conta dona: marca de outra conta nunca esconde,
      // apaga ou viaja no snapshot desta.
      ...pendingDeletedCharacters.filter(e => e.ownerId === userId)])
      .filter(e => e.reason !== 'death' || deathMarksCount);
  }
  function rememberPendingDeletion(entry) {
    const user = currentAuthUser();
    const clean = sanitizeDeletedEntries([entry])[0];
    if (!clean) return;
    if (!clean.ownerId && user) clean.ownerId = user.id;
    if (!clean.ownerId) return; // sem dono nao entra: global vazava contas
    if (!pendingDeletedCharacters.some(e => e.ownerId === clean.ownerId &&
        e.reason === clean.reason &&
        deletedEntryMatches(e, clean, clean.slot) &&
        e.createdAt === clean.createdAt))
      pendingDeletedCharacters.push(clean);
    if (Number.isInteger(clean.slot)) pendingDeletedSlots.add(clean.slot);
    persistDeletedEntries(PENDING_DELETED_KEY, clean.ownerId, pendingDeletedFor(clean.ownerId));
  }
  // Migracao de conta local p/ conta do servidor: a marca muda de dono
  // junto com o perfil, nunca fica global nem some.
  function transferPendingDeletions(fromId, toId) {
    if (!fromId || !toId || fromId === toId) return;
    const moved = pendingDeletedFor(fromId).map(e => ({ ...e, ownerId: toId }));
    for (let i = pendingDeletedCharacters.length - 1; i >= 0; i--)
      if (pendingDeletedCharacters[i].ownerId === fromId) pendingDeletedCharacters.splice(i, 1);
    for (const e of moved)
      if (!pendingDeletedCharacters.some(x => x.ownerId === toId && x.reason === e.reason &&
          deletedEntryMatches(x, e, e.slot) && x.createdAt === e.createdAt))
        pendingDeletedCharacters.push(e);
    if (moved.length) persistDeletedEntries(PENDING_DELETED_KEY, toId, pendingDeletedFor(toId));
    persistDeletedEntries(PENDING_DELETED_KEY, fromId, []);
  }
  // So limpa a marca quando o servidor confirma: lapide no perfil ou
  // personagem ausente do slot. Se voltou vivo no perfil, a marca
  // fica e o proximo sync tenta de novo (nao ressuscita na tela).
  // Ack so contra perfil GENUINO do servidor (resposta do PUT). Perfil
  // mesclado local ja esconde o personagem pela propria marca: dar ack
  // contra ele esvaziava o espelho e a exclusao/manual ou o personagem
  // vivo sumia sem o servidor confirmar nada.
  function clearAckedPendingDeletions(userId, profile) {
    const pending = pendingDeletedFor(userId);
    if (!pending.length) return [];
    if (!profile || !Array.isArray(profile.characters)) return pending;
    const tombstones = sanitizeDeletedEntries(profile.deletedCharacters);
    const unacked = pending.filter(entry => {
      // Lapide anterior a marca nao confirma exclusao nova do recriado.
      if (entry.reason !== 'death' && tombstones.some(t =>
          !(Number.isFinite(entry.at) && Number.isFinite(t.at) && t.at < entry.at) &&
          (deletedEntryMatches(t, entry, entry.slot) ||
            characterIdentityMatches(t, entry)))) return false;
      const alive = profile.characters.some((c, slot) => deletedEntryMatches(entry, c, slot));
      return alive;
    });
    // So mexe nas marcas desta conta; as de outras ficam intactas.
    for (let i = pendingDeletedCharacters.length - 1; i >= 0; i--)
      if (pendingDeletedCharacters[i].ownerId === userId) pendingDeletedCharacters.splice(i, 1);
    pendingDeletedCharacters.push(...unacked);
    pendingDeletedSlots.clear();
    for (const e of pendingDeletedCharacters) if (Number.isInteger(e.slot)) pendingDeletedSlots.add(e.slot);
    persistDeletedEntries(PENDING_DELETED_KEY, userId, unacked);
    return unacked;
  }
  function refreshInventoryPanels() {
    try {
      const inv = document.getElementById('inventoryPanel');
      if (inv && !inv.classList.contains('hidden') && typeof renderInventory === 'function') renderInventory();
      const service = document.getElementById('servicePanel');
      if (service && !service.classList.contains('hidden') && game?.serviceId && typeof renderService === 'function') renderService(game.serviceId);
      const attrsPanel = document.getElementById('attributesPanel');
      if (attrsPanel && !attrsPanel.classList.contains('hidden') && game?.player && typeof renderAttributes === 'function') renderAttributes();
      const petsPanel = document.getElementById('petsPanel');
      if (petsPanel && !petsPanel.classList.contains('hidden') && typeof renderPets === 'function') renderPets();
    } catch {}
  }
  // Anuncio do servidor vive so na memoria da sessao: nao entra no
  // snapshot (senao volta como import local) nem fica cacheado offline.
  function stripServerListings(market) {
    if (!market || !Array.isArray(market.listings)) return market;
    return { ...market, listings: market.listings.filter(l => l && !l.serverListing && l.status !== 'open' && l.status !== 'closed-legacy') };
  }
  // Sanitiza espelho local antes de merge/envio: chave perigosa, numero
  // nao-finito e item com id fora do padrao nao voltam p/ o servidor
  // (id inseguro era corrigido la e o merge ressuscitava a copia local,
  // gerando corrections em loop a cada sync).
  function sanitizeLocalProfile(value, depth = 0) {
    if (depth > 12) return null;
    if (Array.isArray(value)) return value.slice(0, 500).map(v => sanitizeLocalProfile(v, depth + 1));
    if (value && typeof value === 'object') {
      const out = {};
      for (const [k, v] of Object.entries(value)) {
        if (k === '__proto__' || k === 'constructor' || k === 'prototype') continue;
        out[k] = sanitizeLocalProfile(v, depth + 1);
      }
      if (typeof out.id === 'string' && out.kind !== undefined &&
          !/^[A-Za-z0-9][A-Za-z0-9._:-]{0,79}$/.test(out.id)) out.__unsafeItemId = true;
      return out;
    }
    if (typeof value === 'number') return Number.isFinite(value) ? value : 0;
    if (typeof value === 'string') return value.slice(0, 2000);
    return value;
  }
  const isMaterialKind = item => ['material_tear', 'material_sun'].includes(item?.kind);
  const stackKeyOf = item => item.kind === 'gem' ? `gem:${item.gem}:${item.gemLevel}` : String(item.kind);
  function normalizeProfileStacks(profile) {
    if (!profile) return profile;
    const normalizeList = list => {
      if (!Array.isArray(list)) return list;
      const prepared = list.filter(Boolean).map(item => {
        const copy = clone(item); delete copy.ptDrop; // sem selo PT
        if (isMaterialKind(copy)) {
          const tear = copy.kind === 'material_tear';
          copy.name = tear ? '💧 Lágrima da Deusa' : '☀️ Sol Divino';
          copy.rarity = tear ? 'epic' : 'legendary';
          copy.level = 1; copy.stackable = true;
          copy.count = Math.max(1, Math.min(100, Math.floor(copy.count || 1)));
          delete copy.fortify; delete copy.sockets; delete copy.extraStats;
          delete copy.perfect; delete copy.slot; delete copy.classReq;
        }
        return copy;
      });
      if (typeof normalizeStackList === 'function') return normalizeStackList(prepared);
      // Fallback sem index: funde so material, preserva o resto e o total.
      const out = [], groups = new Map();
      for (const item of prepared) {
        if (!isMaterialKind(item)) { out.push(item); continue; }
        const key = stackKeyOf(item);
        if (!groups.has(key)) {
          const g = { template: item, total: 0, locked: false };
          groups.set(key, g); out.push(g);
        }
        const g = groups.get(key);
        g.total += item.count || 1; g.locked = g.locked || !!item.locked;
      }
      return out.flatMap(entry => {
        if (!entry.template || entry.total === undefined) return [entry];
        const chunks = []; let remaining = entry.total, i = 0;
        while (remaining > 0) {
          const count = Math.min(50, remaining);
          const item = { ...clone(entry.template), id: i === 0 ? entry.template.id : entry.template.id + ':pack' + (i + 1), count, locked: entry.locked };
          delete item.ptDrop;
          chunks.push(item); remaining -= count; i++;
        }
        return chunks;
      });
    };
    for (const c of profile.characters || []) if (c) {
      c.inventory = normalizeList(c.inventory || []);
      for (const item of Object.values(c.equipment || {})) if (item) delete item.ptDrop; // equipado tambem sem selo
    }
    if (profile.chest) profile.chest.items = normalizeList(profile.chest.items || []);
    if (profile.account?.pets?.inventory) profile.account.pets.inventory.items = normalizeList(profile.account.pets.inventory.items || []);
    return profile;
  }
  function stripUnsafeItems(profile) {
    if (!profile || typeof profile !== 'object') return profile;
    const cleanList = list => Array.isArray(list)
      ? list.filter(i => i && !i.__unsafeItemId) : list;
    for (const c of profile.characters || []) {
      if (!c) continue;
      c.inventory = cleanList(c.inventory);
      if (c.equipment) for (const [slot, item] of Object.entries(c.equipment))
        if (item?.__unsafeItemId) delete c.equipment[slot];
    }
    if (profile.chest) profile.chest.items = cleanList(profile.chest.items);
    if (profile.account?.pets?.inventory) profile.account.pets.inventory.items = cleanList(profile.account.pets.inventory.items);
    return profile;
  }
  function snapshotProfile(userId) {
    const suffix = userId ? ':' + userId : '';
    const characters = parseStored(CHARACTERS_KEY + suffix);
    const account = parseStored(ACCOUNT_KEY + suffix);
    const chars = Array.isArray(characters) ? characters.slice(0, 13) : [null, null, null];
    return stripUnsafeItems(sanitizeLocalProfile({
      characters: chars,
      chest: parseStored(CHEST_KEY + suffix), market: stripServerListings(parseStored(MARKET_KEY + suffix)),
      guild: parseStored(GUILD_KEY + suffix), account,
      memorial: parseStored(MEMORIAL_KEY + suffix) || [],
      __deletedSlots: pendingDeletedFor(userId).map(e => e.slot).filter(Number.isInteger),
      __deletedCharacters: pendingDeletedFor(userId),
      __lootAcks: lootAcks(userId),
      __legacyCharacterMigration: pendingLegacyCharacterMigration,
    }));
  }
  // Memorial local do navegador: se a conta logou sem personagem e o
  // servidor perdeu a morte (backup sem o personagem), envia as entradas
  // locais p/ virarem recuperavel no dashboard. Nao revive nada.
  const localMemorialSent = new Set();
  async function submitLocalMemorialRecovery(localMemorial, serverProfile) {
    try {
      if (!serverToken || !Array.isArray(localMemorial) || !localMemorial.length) return;
      if ((serverProfile?.characters || []).some(Boolean)) return;
      const user = currentAuthUser();
      const scope = captureAuthScope(user?.id), token = serverToken;
      const entries = localMemorial.slice(-5).filter(m => m && (!m.ownerId || !user || m.ownerId === user.id));
      const fresh = entries.filter(m => !localMemorialSent.has((m.name || '') + '|' + (m.at || '')));
      if (!fresh.length) return;
      fresh.forEach(m => localMemorialSent.add((m.name || '') + '|' + (m.at || '')));
      const { data } = await api('/api/memorial/local-recovery', { method: 'POST', body: JSON.stringify({ entries: fresh }) }, token);
      // Resposta da conta A apos trocar p/ B nao avanca a revisao de B.
      if (authScopeIsCurrent(scope) && Number.isInteger(data?.revision)) serverRevision = data.revision;
    } catch {}
  }
  function profileHasData(profile) {
    return !!(profile && ((profile.__deletedCharacters || []).length ||
      (profile.characters || []).some(Boolean) || (profile.chest && profile.chest.items && profile.chest.items.length) ||
      (profile.market && profile.market.listings && profile.market.listings.some(l => l && !l.simulated)) || profile.guild ||
      (profile.memorial && profile.memorial.length)));
  }
  // Sync pos-login so quando o aparelho tem progresso p/ mesclar.
  // Memorial local vai pela rota propria; PUT vazio so enfileirava um
  // commit do store inteiro atras do login e travava criar/trocar senha.
  function localProgressToSync(profile) {
    return !!(profile && ((profile.characters || []).some(Boolean) ||
      (profile.chest && profile.chest.items && profile.chest.items.length) || profile.guild ||
      (profile.account && (Object.keys(profile.account.achievements || {}).length ||
        Object.keys(profile.account.pets?.unlocked || {}).length))));
  }
  // Tela de personagens reconstrói sempre que um perfil aplicado muda o
  // espelho fora do jogo (corrections, profileSaved, login, completar
  // cadastro): sem isto a tela de criar ficava congelada vazia mesmo com
  // personagem vivo restaurado no espelho. Conta incompleta nao rebuilda
  // p/ nao apagar CPF/nascimento digitados no formulario.
  function refreshCharacterScreenAfterProfile(scope = null) {
    try {
      // Perfil de outra conta/geracao nunca rebuilda a tela da atual.
      if (scope && !authScopeIsCurrent(scope)) return;
      if (game || !currentAuthUser() || accountIncomplete()) return;
      if (typeof buildClassChoices !== 'function') return;
      const nameEl = document.getElementById('charName');
      const typedName = nameEl ? nameEl.value : null;
      buildClassChoices();
      const nameAfter = document.getElementById('charName');
      if (nameAfter && typedName && !nameAfter.value) nameAfter.value = typedName;
    } catch {}
  }
  function applyServerProfile(profile, options = {}) {
    const { ackDeletions = false, ackProfile = null } = options;
    const scope = resolveAuthScope(options);
    if (!scope || !profile) return false;
    const ownerId = scope.ownerId, isCurrent = authScopeIsCurrent(scope);
    // Ack/lapide so contra o perfil genuino do servidor daquela conta,
    // nunca contra o merge local (que ja esconde o pendente).
    const genuine = ackProfile || profile;
    let toWrite = stripUnsafeItems(sanitizeLocalProfile(clone(profile)));
    if (!isCurrent && currentAuthUser()?.id === ownerId) {
      // Mesma conta, geracao velha (relogin no meio): resposta atrasada
      // mescla com o espelho atual em vez de sobrescrever progresso novo.
      try { toWrite = mergeProfilesMonotonic(snapshotProfile(ownerId), toWrite, scope); } catch {}
    }
    // Espelho SEMPRE o do dono do perfil, mesmo com outra conta logada:
    // e assim que snapshot/pending explicito de A sobrevive a troca p/ B
    // sem contaminar as chaves de B.
    const set = (base, value) => {
      const key = base + ':' + ownerId;
      try { if (value === null || value === undefined) localStorage.removeItem(key); else localStorage.setItem(key, JSON.stringify(value)); } catch {}
    };
    set(CHARACTERS_KEY, Array.isArray(toWrite.characters) ? toWrite.characters.slice(0, 13) : [null, null, null]);
    set(CHEST_KEY, toWrite.chest || null); set(MARKET_KEY, stripServerListings(toWrite.market) || null);
    set(GUILD_KEY, toWrite.guild || null); set(ACCOUNT_KEY, toWrite.account || null);
    set(MEMORIAL_KEY, Array.isArray(toWrite.memorial) ? toWrite.memorial : []);
    if (Array.isArray(genuine.deletedCharacters)) {
      persistDeletedEntries(DELETED_TOMBSTONE_KEY, ownerId,
        genuine.deletedCharacters.map(e => ({ ...e, ownerId })));
      // Merge local nao e ack: so perfil genuino do servidor confirma.
      if (ackDeletions) clearAckedPendingDeletions(ownerId, genuine);
    } else if (ackDeletions) clearAckedPendingDeletions(ownerId, genuine);
    try { localStorage.removeItem(SAVE_KEY + ':' + ownerId); } catch {}
    if (isCurrent) refreshCharacterScreenAfterProfile(scope);
    return true;
  }
  // Espelho local guarda so flags e mascara: nunca CPF completo nem
  // data de nascimento.
  function mirrorServerSession(user) {
    const store = loadAuthStore();
    const missingFields = Array.isArray(user.missingFields) ? user.missingFields.filter(f => f === 'cpf' || f === 'birthDate' || f === 'terms') : [];
    store.users[user.login.toLowerCase()] = { id: user.id, login: user.login, name: user.name || null, email: user.email || null, hasCpf: !!user.hasCpf, cpfMasked: user.cpfMasked || null, hasPhone: !!user.hasPhone, phoneMasked: user.phoneMasked || null, adultDeclared: !!user.adultDeclared, termsAccepted: !!user.termsAccepted, termsVersion: user.termsVersion || null, termsAcceptedAt: user.termsAcceptedAt || null, mustChangePassword: user.mustChangePassword === true, exclusiveDualblade: user.exclusiveDualblade === true, profileComplete: user.profileComplete === true && missingFields.length === 0, missingFields, salt: 'server', hash: 'server-account', algo: 'server-scrypt', createdAt: Date.now() };
    store.sessionUserId = user.id;
    saveAuthStore(store);
  }
  function accountIncomplete() {
    const user = typeof currentAuthUser === 'function' ? currentAuthUser() : null;
    if (!user) return false;
    if (typeof accountCompleteClient === 'function') return !accountCompleteClient(user);
    return user.profileComplete === false || (Array.isArray(user.missingFields) && user.missingFields.length > 0) || !user.hasCpf || !user.adultDeclared || !user.termsAccepted;
  }
  // Migracao/perfil capturados no login incompleto ficam so em memoria:
  // nada sincroniza nem migra antes de completar; depois mescla igual.
  let pendingCompletionMigration = null;
  // Merge monotonico: perfil do servidor nunca apaga progresso local ainda
  // nao salvo, e progresso local velho nunca apaga o do servidor.
  // Guardar/retirar do bau e intencao local de LUGAR: se servidor e
  // local tem exatamente os mesmos itens e totais de stack, so mudou
  // mochila<->bau/equipado. Perfil atrasado nao desfaz a transferencia.
  // Se total/id difere (venda, envio PT, consumo, drop novo), servidor
  // manda e nada ressuscita nem some por esta regra.
  function adoptLocalItemPlacement(out, local, reference) {
    if (!out || !local || !reference) return false;
    const keyOf = stackKeyOf;
    const rowsOf = profile => {
      const rows = [];
      (profile.characters || []).forEach((c, slot) => {
        if (!c) return;
        (c.inventory || []).forEach(item => item && rows.push({ item, slot, where: 'inventory' }));
        Object.entries(c.equipment || {}).forEach(([equipSlot, item]) => item && rows.push({ item, slot, where: 'equipment', equipSlot }));
      });
      (profile.chest?.items || []).forEach(item => item && rows.push({ item, slot: null, where: 'chest' }));
      return rows;
    };
    const localRows = rowsOf(local), refRows = rowsOf(reference);
    const uniqueIds = rows => rows.filter(r => !r.item.stackable).map(r => r.item.id).sort().join(',');
    if (uniqueIds(localRows) !== uniqueIds(refRows)) return false;
    const totals = rows => { const t = {}; for (const r of rows) if (r.item.stackable) t[keyOf(r.item)] = (t[keyOf(r.item)] || 0) + (r.item.count || 1); return t; };
    const lt = totals(localRows), rt = totals(refRows);
    const keys = new Set([...Object.keys(lt), ...Object.keys(rt)]);
    for (const k of keys) if ((lt[k] || 0) !== (rt[k] || 0)) return false;
    // Personagem local precisa ser o mesmo do perfil de saida no slot.
    for (const [slot, lc] of (local.characters || []).entries()) {
      if (!lc) continue;
      const oc = (out.characters || [])[slot];
      if (!oc || oc.classId !== lc.classId || (oc.createdAt ?? null) !== (lc.createdAt ?? null)) return false; // renomear no servidor nao quebra identidade slot+classe+createdAt
    }
    const refUnique = new Map(refRows.filter(r => !r.item.stackable).map(r => [r.item.id, r.item]));
    const refStack = new Map();
    for (const r of refRows) if (r.item.stackable && !refStack.has(keyOf(r.item))) refStack.set(keyOf(r.item), r.item);
    for (const c of out.characters || []) if (c) { c.inventory = []; c.equipment = {}; }
    if (!out.chest) out.chest = { items: [], capacity: 20 };
    out.chest.items = [];
    for (const row of localRows) {
      let item;
      if (row.item.stackable) {
        const template = refStack.get(keyOf(row.item));
        if (!template) return false;
        item = { ...clone(template), id: row.item.id, count: row.item.count || 1, locked: !!row.item.locked };
        delete item.ptDrop;
      } else {
        const template = refUnique.get(row.item.id);
        if (!template) return false;
        item = { ...clone(template), locked: !!row.item.locked };
        delete item.ptDrop;
      }
      if (row.where === 'chest') out.chest.items.push(item);
      else if (row.where === 'equipment' && ((item.kind === 'equipment' && item.slot === row.equipSlot) || (item.kind === 'visual_boss' && row.equipSlot === 'visual'))
        && out.characters[row.slot] && !out.characters[row.slot].equipment[row.equipSlot])
        out.characters[row.slot].equipment[row.equipSlot] = item;
      else if (row.slot !== null && out.characters[row.slot]) out.characters[row.slot].inventory.push(item);
      else out.chest.items.push(item);
    }
    normalizeProfileStacks(out); // lugar local vence, mas pack partido nao ressuscita
    return true;
  }
  function mergeProfilesMonotonic(local, server, scopeOrOwner = null) {
    if (!server) return normalizeProfileStacks(local); if (!local) return normalizeProfileStacks(server);
    // Dono do merge e o da resposta/snapshot, nao quem estiver logado
    // quando a resposta volta: pending/lapide/loot de B nunca entram
    // no merge de A, e o pending explicito de A nao se perde.
    const ownerId = (scopeOrOwner && typeof scopeOrOwner === 'object' ? scopeOrOwner.ownerId : scopeOrOwner)
      || currentAuthUser()?.id || null;
    const ownMarks = list => (Array.isArray(list) ? list : [])
      .filter(e => e && (!e.ownerId || e.ownerId === ownerId))
      .map(e => ({ ...e, ownerId }));
    local = stripUnsafeItems(sanitizeLocalProfile(clone(local)));
    const xpCoeffNew = level => level <= 20 ? 150 : 2500; const xpCoeff = c => (c?.xpCurveVersion >= 23 ? xpCoeffNew(c?.level || 1) : c?.xpCurveVersion >= 22 ? 50 : c?.xpCurveVersion >= 21 ? 500 : c?.xpCurveVersion >= 20 ? 2000 : 1200); const MAX_XP_ACCUMULATED = 900000000000000; const xpCurrent = c => { const coeff = xpCoeff(c); const newCoeff = xpCoeffNew(c?.level || 1); const xp = Math.max(0, +c?.xp || 0); if ((c?.level || 1) >= (typeof levelCap !== 'undefined' ? levelCap : 50)) return Math.min(MAX_XP_ACCUMULATED, coeff === 2500 ? xp : Math.round(xp * 2500 / coeff)); return coeff === newCoeff ? Math.min(xp, Math.round(newCoeff * Math.pow(c.level || 1, 1.35)) - 1) : Math.min(Math.round(newCoeff * Math.pow(c.level || 1, 1.35)) - 1, Math.round(Math.min(xp, Math.round(coeff * Math.pow(c.level || 1, 1.35)) - 1) * newCoeff / coeff)); }; const totalXp = c => { let t = xpCurrent(c); for (let l = 1; l < Math.min(c?.level || 1, 100); l++) t += Math.round(xpCoeffNew(l) * Math.pow(l, 1.35)); return Math.min(MAX_XP_ACCUMULATED, t); }; // XP facil (50 em ~1h) + excedente pos-50 acumulado: compara curvas na mesma escala sem zerar o maximo
    const out = clone(server);
    // Contagem de pontos: pontos livres recalculados
    // do nivel e do ja distribuido, sem perder ponto nem nivel. Snapshot
    // velho com points errado nao desfaz nem duplica ponto no merge.
    const recalcPoints = c => { if (!c) return c; const out2 = clone(c); const keys = ['forca','destreza','inteligencia','fe','devocao','defesa','vitalidade']; out2.attrs = out2.attrs || {}; keys.forEach(k => out2.attrs[k] = Math.max(5, Math.floor(out2.attrs[k] || 5))); const level = Math.min(100, Math.max(1, Math.floor(out2.level || 1))); out2.level = level; out2.points = Math.max(0, (5 + (level - 1) * 5) - keys.reduce((sum, k) => sum + (out2.attrs[k] - 5), 0)); out2.attackSpeedVersion = 6; return out2; };
    const normalCount = chars => (chars || []).filter(c => c && !c.reviveExtra).length;
    const serverUnlocked = Number.isInteger(server.account?.characterSlotsUnlocked) ? server.account.characterSlotsUnlocked : 1;
    const localUnlocked = Number.isInteger(local.account?.characterSlotsUnlocked) ? local.account.characterSlotsUnlocked : 1;
    // Limite do servidor manda: limite local forjado ou velho nao libera
    // personagem novo. Excecao unica: migracao legacy autorizada pelo
    // servidor em conta ainda vazia, com os personagens que ja existiam.
    const allowedNormal = pendingLegacyCharacterMigration && normalCount(server.characters) === 0
      ? Math.max(serverUnlocked, normalCount(local.characters))
      : Math.max(serverUnlocked, normalCount(server.characters));
    let acceptedLocalNormal = 0;
    const slotCount = Math.min(13, Math.max(3, (local.characters || []).length, (server.characters || []).length, allowedNormal));
    const pendingDeletedEntries = sanitizeDeletedEntries([
      ...pendingDeletedFor(ownerId),
      // Pending que veio no snapshot explicito (logout/beforeunload)
      // vale mesmo se a marca persistida ja foi limpa por outro sync
      // da mesma conta; marca de outro dono e contaminacao e sai.
      ...ownMarks(local.__deletedCharacters),
      ...ownMarks(server.__deletedCharacters)])
      // Morte com permadeath desligado nao esconde o vivo, nem vinda
      // do snapshot explicito.
      .filter(e => e.reason !== 'death' || PERMADEATH_ENABLED || serverPermadeathEnabled === true);
    const deletedEntries = sanitizeDeletedEntries([
      ...pendingDeletedEntries,
      ...storedDeletedEntries(DELETED_TOMBSTONE_KEY, ownerId),
      ...(Array.isArray(server.deletedCharacters) ? server.deletedCharacters : []),
      ...ownMarks(local.deletedCharacters)]);
    out.deletedCharacters = sanitizeDeletedEntries(server.deletedCharacters);
    out.characters = Array.from({ length: slotCount }, (_, slot) => {
      const lc = (local.characters || [])[slot], sc = (server.characters || [])[slot];
      // Personagem vivo vindo do servidor nunca some por lapide
      // antiga/guardada: so exclusao explicita ainda pendente neste
      // aparelho esconde ate o servidor confirmar. Sem servidor no
      // slot, lapide continua barrando espelho velho (Kazuto).
      if (sc ? pendingDeletedEntries.some(e => deletedEntryMatches(e, sc, slot))
        : deletedEntries.some(e => deletedEntryMatches(e, lc, slot))) return null;
      if (!sc) {
        const dead = (server.memorial || []).some(m => m && lc &&
          ((m.createdAt && lc.createdAt && m.createdAt === lc.createdAt) ||
            (!lc.createdAt && characterIdentityMatches(m, lc) &&
              !(Number.isFinite(Date.parse(m.at)) && Number.isFinite(lc.createdAt) && lc.createdAt > Date.parse(m.at)))));
        if (!lc || dead) return null;
        if (lc.reviveExtra) return null; // extra so nasce no revive admin do servidor
        if (normalCount(server.characters) + acceptedLocalNormal >= allowedNormal) return null;
        acceptedLocalNormal++;
        return lc;
      }
      if (!lc) return sc;
      if (lc.createdAt !== sc.createdAt) return sc;
      const merged = clone(sc);
      if (totalXp(lc) > totalXp(sc)) { merged.level = lc.level; merged.xp = xpCurrent(lc); merged.xpCurveVersion = 23; }
      merged.kills = Math.max(lc.kills || 0, sc.kills || 0);
      merged.playSeconds = Math.max(lc.playSeconds || 0, sc.playSeconds || 0);
      merged.stats = { ...(sc.stats || {}) }; for (const k of ['elites','bossKills','rareItems','drops']) merged.stats[k] = Math.max(lc.stats?.[k] || 0, sc.stats?.[k] || 0);
      // Beta 4.16: contador do espelho local e descartado ao adotar o
      // perfil do servidor (ele ja migrou para pilhas). Sem max(potHp),
      // senao a pocao duplicava ou ressuscitava.
      delete merged.potHp; delete merged.potMp; delete merged.potionOverflow;
      // Atributos: soma maior vence (pontos gastos nao somem), mas reset
      // local ainda nao confirmado tambem vence: soma menor com
      // pergaminho consumido, ou gratis usada, e intencao nova, nao
      // snapshot velho. Sem isso o merge desfazia o reset e devolvia o
      // pergaminho quando um profileSaved antigo chegava no meio.
      const sum = c => Object.values(c.attrs || {}).reduce((a, b) => a + (b || 0), 0);
      const resetCount = c => (c.inventory || []).filter(i => i.kind === 'reset').reduce((n, i) => n + (i.count || 1), 0);
      const attrsDiffer = JSON.stringify(lc.attrs || {}) !== JSON.stringify(sc.attrs || {});
      const resetIntent = attrsDiffer && resetCount(lc) < resetCount(sc);
      const freeRespecIntent = attrsDiffer && lc.priestFreeRespec === false && sc.priestFreeRespec === true;
      // Reset de atributos pelo dashboard: marcador novo no servidor
      // vence a soma maior do espelho velho, sem desfazer o reset.
      const adminAttrReset = !!(sc.attrResetId && sc.attrResetId !== lc.attrResetId);
      if (!adminAttrReset && (sum(lc) > sum(sc) || resetIntent || freeRespecIntent)) merged.attrs = clone(lc.attrs);
      merged.attrResetId = sc.attrResetId || null;
      // Vertente escolhida local e ainda nao confirmada: servidor null
      // (snapshot atrasado) nao apaga a escolha; servidor com vertente manda.
      if (sc.classId === 'priest' && lc.classId === 'priest' && !sc.priestBranch
        && (lc.priestBranch === 'healer' || lc.priestBranch === 'buffer'))
        merged.priestBranch = lc.priestBranch;
      merged.priestFreeRespec = freeRespecIntent ? false : sc.priestFreeRespec;
      merged.inventory = clone(sc.inventory || []);
      // Equip/desequip local e a intencao mais nova do jogador: vale
      // mesmo se o servidor ganhou item no meio (coleta durante a caca
      // com painel aberto). Condicao: todo item equipado local existe
      // no servidor (mochila ou corpo) e todo equipado do servidor
      // existe no local. Mochila mesclada = mochila do servidor (com o
      // drop novo) sem os equipados locais, mais o que o jogador
      // desequipou. Item nenhum some nem duplica.
      const allIds = c => new Set([...(c.inventory || []), ...Object.values(c.equipment || {}).filter(Boolean)].map(i => i.id));
      const lcIds = allIds(lc), scIds = allIds(sc);
      const lcEquip = Object.values(lc.equipment || {}).filter(Boolean);
      const scEquip = Object.values(sc.equipment || {}).filter(Boolean);
      if (lcEquip.every(i => scIds.has(i.id)) && scEquip.every(i => lcIds.has(i.id))
        && JSON.stringify(lc.equipment || {}) !== JSON.stringify(sc.equipment || {})) {
        merged.equipment = clone(lc.equipment || {});
        const equipIds = new Set(lcEquip.map(i => i.id));
        const localInvIds = new Set((lc.inventory || []).map(i => i.id));
        merged.inventory = (sc.inventory || []).filter(i => !equipIds.has(i.id)).map(i => clone(i));
        for (const item of scEquip) {
          if (!equipIds.has(item.id) && localInvIds.has(item.id)
            && !merged.inventory.some(i => i.id === item.id)) merged.inventory.push(clone(item));
        }
      } else merged.equipment = { ...(lc.equipment || {}), ...(sc.equipment || {}) };
      // Travar/destravar local tambem e intencao do jogador: o servidor
      // nunca muda locked sozinho, entao o valor local vence por id.
      const localLock = new Map([...(lc.inventory || []), ...lcEquip].map(i => [i.id, !!i.locked]));
      for (const item of [...(merged.inventory || []), ...Object.values(merged.equipment || {}).filter(Boolean)]) {
        if (localLock.has(item.id)) item.locked = localLock.get(item.id);
      }
      return merged;
    });
    out.characters = out.characters.map(recalcPoints);
    out.chest = { items: clone(server.chest?.items || []), capacity: Math.max(server.chest?.capacity || 20, local.chest?.capacity || 20) };
    // Dedupe global: mesmo item nao fica na mochila e no bau/equipado ao
    // mesmo tempo. Stack soma por tipo com teto no maior total conhecido,
    // nunca uniao de ids que duplica gema/material ao trocar de pilha.
    // Stack funde por tipo, sem selo PT: marcado antigo soma no comum.
    const keyOf = stackKeyOf;
    const collect = profile => {
      const rows = [];
      (profile.characters || []).forEach((c, slot) => {
        if (!c) return;
        (c.inventory || []).forEach(item => rows.push({ item, slot, where: 'inventory' }));
        Object.entries(c.equipment || {}).forEach(([equipSlot, item]) => item && rows.push({ item, slot, where: 'equipment', equipSlot }));
      });
      (profile.chest?.items || []).forEach(item => rows.push({ item, slot: null, where: 'chest' }));
      (profile.account?.pets?.inventory?.items || []).forEach(item => rows.push({ item, slot: null, where: 'petInventory' }));
      return rows;
    };
    const serverRows = collect(server), localRows = collect(local);
    // Item enviado p/ membro da PT: o perfil local velho nao ressuscita
    // o que o servidor ja transferiu (lapide curta, so p/ corrida de sync).
    const nowMs = Date.now();
    for (const [id, t] of sentPartyItems) if (nowMs - t.at > 120000) sentPartyItems.delete(id);
    const sentStackQty = {};
    for (const t of sentPartyItems.values()) if (t.key) sentStackQty[t.key] = (sentStackQty[t.key] || 0) + t.quantity;
    const serverIds = new Set(serverRows.map(r => r.item?.id).filter(Boolean));
    // Escrow do mercado: item anunciado (meu ou de outro) nao e progresso
    // local p/ mesclar. Snapshot velho de antes do anuncio, ou compra
    // local offline, nao duplica o item nem reabre venda no merge.
    const serverListings = Array.isArray(server.market?.listings) ? server.market.listings : [];
    const escrowIds = new Set(serverListings.map(l => l?.item?.id).filter(Boolean));
    const myOwnerId = server.account?.ownerId || local.account?.ownerId || null;
    const escrowStacks = {};
    for (const l of serverListings) {
      if (!l?.item?.stackable) continue;
      if (l.ownerId && myOwnerId && l.ownerId !== myOwnerId) continue; // stack de outro nao abate meu total
      const k = keyOf(l.item);
      escrowStacks[k] = (escrowStacks[k] || 0) + (l.quantity || l.item.count || 1);
    }
    const stackTotals = profile => {
      const totals = {};
      for (const { item } of collect(profile)) if (item?.stackable) totals[keyOf(item)] = (totals[keyOf(item)] || 0) + (item.count || 1);
      return totals;
    };
    const serverStacks = stackTotals(server), localStacks = stackTotals(local);
    const mergedStackQty = {};
    for (const row of serverRows) if (row.item?.stackable) mergedStackQty[keyOf(row.item)] = (mergedStackQty[keyOf(row.item)] || 0) + (row.item.count || 1);
    for (const row of localRows) {
      if (row.where === 'petInventory') continue; // servidor manda no inventario seguro
      const item = row.item; if (!item || !item.id) continue;
      if (escrowIds.has(item.id)) continue; // em escrow no servidor: nao duplica
      if (item.stackable) {
        const key = keyOf(item);
        const slotKeysConsumed = key === 'character_slot' ? Math.max(0, serverUnlocked - localUnlocked) : 0;
        // Pergaminho consumido num reset local ainda nao confirmado nao
        // volta pelo merge (atributos locais diferentes provam a intencao).
        const resetIntent = key === 'reset' && (localStacks[key] || 0) < (serverStacks[key] || 0)
          && (local.characters || []).some((lc, slot) => lc && server.characters?.[slot]
            && JSON.stringify(lc.attrs || {}) !== JSON.stringify(server.characters[slot].attrs || {}));
        const targetTotal = resetIntent ? (localStacks[key] || 0)
          : Math.max(serverStacks[key] || 0, (localStacks[key] || 0) - (escrowStacks[key] || 0) - slotKeysConsumed - (sentStackQty[key] || 0));
        let missing = targetTotal - (mergedStackQty[key] || 0);
        if (missing <= 0) continue;
        const lists = [];
        if (row.slot !== null && out.characters[row.slot]) lists.push(out.characters[row.slot].inventory);
        lists.push(out.chest.items);
        for (const list of lists) for (const ex of list) {
          if (!missing) break;
          const cap = ['material_tear','material_sun'].includes(item.kind) ? 50 : 100;
          if (ex.stackable && keyOf(ex) === key && (ex.count || 1) < cap) {
            const add = Math.min(cap - (ex.count || 1), missing);
            ex.count = (ex.count || 1) + add; missing -= add; mergedStackQty[key] += add;
          }
        }
        while (missing > 0) {
          const chunk = Math.min(['material_tear','material_sun'].includes(item.kind) ? 50 : 100, missing);
          const copy = { ...clone(item), count: chunk };
          if (row.slot !== null && out.characters[row.slot] && out.characters[row.slot].inventory.filter(i => i.kind !== 'visual_boss').length < 40) out.characters[row.slot].inventory.push(copy); // visual nao ocupa capacidade
          else out.chest.items.push(copy);
          mergedStackQty[key] += chunk; missing -= chunk;
        }
      } else if (!serverIds.has(item.id) && !sentPartyItems.has(item.id)) {
        if (row.where === 'equipment' && row.slot !== null && out.characters[row.slot] && !out.characters[row.slot].equipment[row.equipSlot]
          && ((item.kind === 'equipment' && item.slot === row.equipSlot) || (item.kind === 'visual_boss' && row.equipSlot === 'visual')))
          out.characters[row.slot].equipment[row.equipSlot] = clone(item);
        else if (row.slot !== null && out.characters[row.slot]) out.characters[row.slot].inventory.push(clone(item));
        else out.chest.items.push(clone(item));
        serverIds.add(item.id);
      }
    }
    // Dedupe do resultado (braçadeira fantasma, Marcelo 2026-12-16):
    // merged.equipment junta local+servidor e merged.inventory vem do
    // servidor, entao item equipado local e ainda na mochila do servidor
    // entrava nos dois lugares e cada sync/merge recriava a copia que o
    // anti-dupe do servidor tinha removido. Item unico fica uma vez so:
    // equipado vence, depois mochila, depois bau. Empilhavel nao entra.
    {
      const seenUnique = new Set();
      const claim = item => {
        if (!item || !item.id || item.stackable) return true;
        if (seenUnique.has(item.id)) return false;
        seenUnique.add(item.id); return true;
      };
      // Item no inventario seguro vence copia velha na mochila/bau.
      if (out.account?.pets?.inventory) out.account.pets.inventory.items = (out.account.pets.inventory.items || []).filter(claim);
      for (const c of out.characters) {
        if (!c) continue;
        for (const [slot, item] of Object.entries(c.equipment || {}))
          if (item && !claim(item)) delete c.equipment[slot];
      }
      for (const c of out.characters) if (c) c.inventory = (c.inventory || []).filter(claim);
      if (out.chest) out.chest.items = (out.chest.items || []).filter(claim);
    }
    {
      let lastOccupied = -1; out.characters.forEach((c, i) => { if (c) lastOccupied = i; });
      out.characters.length = Math.min(13, Math.max(3, allowedNormal, lastOccupied + 1));
      if (!out.account) out.account = {};
      out.account.characterSlotsUnlocked = pendingLegacyCharacterMigration && normalCount(server.characters) === 0
        ? Math.min(5, Math.max(serverUnlocked, normalCount(out.characters)))
        : Math.max(serverUnlocked, normalCount(server.characters));
      out.account.characterSlotsMax = 5;
    }
    normalizeProfileStacks(out);
    adoptLocalItemPlacement(out, local, server); // bau: lugar local vence perfil atrasado, total igual
    out.__legacyCharacterMigration = pendingLegacyCharacterMigration;
    // Pending do dono (persistido + snapshot explicito) viaja no merge
    // e no retry do 409; nunca o pending de quem esta logado agora.
    out.__deletedCharacters = pendingDeletedEntries;
    out.__deletedSlots = out.__deletedCharacters.map(e => e.slot).filter(Number.isInteger);
    out.__lootAcks = [...new Set([...(local.__lootAcks || []), ...lootAcks(ownerId)])];
    return out;
  }
  function applyAuthoritativeProfile(profile, options = {}) {
    const { authoritative = false } = options;
    if (!profile) return false;
    const scope = resolveAuthScope(options);
    if (!scope) return false;
    const isCurrent = authScopeIsCurrent(scope);
    // Gasto de pontos ainda nao confirmado (sync em voo quando clicou):
    // corrections adotadas direto nao podem devolver os pontos. So gasto
    // puro dentro do orcamento do nivel do servidor e preservado; acima
    // do orcamento ou diminuindo atributo, o servidor continua mandando.
    const desiredPlacement = isCurrent ? snapshotProfile(scope.ownerId) : null;
    if (desiredPlacement && game?.player) {
      const slot = Number.isInteger(game.player.slotIndex) ? game.player.slotIndex : 0;
      if (desiredPlacement.characters[slot]) {
        desiredPlacement.characters[slot] = { ...desiredPlacement.characters[slot],
          inventory: clone(game.player.inventory || []), equipment: clone(game.player.equipment || {}) };
      }
      desiredPlacement.chest = { items: clone(game.chest || []), capacity: game.chestCapacity || 20 };
    }
    const unsavedAttrSpend = isCurrent && game?.player ? {
      slot: Number.isInteger(game.player.slotIndex) ? game.player.slotIndex : 0,
      name: game.player.name, classId: game.player.classId, createdAt: game.player.createdAt ?? null,
      attrs: clone(game.player.attrs || {}), attrResetId: game.player.attrResetId || null,
    } : null;
    if (isCurrent && !authoritative && game && typeof saveGame === 'function') saveGame(true); // memoria entra no snapshot antes do merge
    // Com corrections o servidor ja reconciliou: adota direto, sem merge
    // do espelho local (merge trazia de volta o que foi corrigido e o
    // proximo sync gerava as mesmas corrections em loop). So na sessao
    // atual: resposta atrasada de A (outra conta logada ou relogin)
    // mescla com o espelho de A, preservando pending/snapshot explicito
    // e sem tocar espelho, tela ou jogo de B.
    // Vertente escolhida local e ainda nao confirmada: snapshot com
    // corrections (sem merge) e servidor null nao apaga a escolha.
    const localBranchBySlot = (() => {
      const snap = isCurrent ? snapshotProfile(scope.ownerId) : null;
      const out = {};
      (snap?.characters || []).forEach((lc, slot) => {
        if (lc?.classId === 'priest' && (lc.priestBranch === 'healer' || lc.priestBranch === 'buffer'))
          out[slot] = { branch: lc.priestBranch, createdAt: lc.createdAt ?? null };
      });
      if (isCurrent && game?.player?.classId === 'priest'
        && (game.player.priestBranch === 'healer' || game.player.priestBranch === 'buffer')) {
        const slot = Number.isInteger(game.player.slotIndex) ? game.player.slotIndex : 0;
        out[slot] = { branch: game.player.priestBranch, createdAt: game.player.createdAt ?? null };
      }
      return out;
    })();
    const merged = authoritative && isCurrent
      ? stripUnsafeItems(sanitizeLocalProfile(clone(profile)))
      // Fora da sessao atual a base e o snapshot explicito que originou
      // a resposta (pending dele nao se perde), nao o espelho de quem
      // estiver logado agora.
      : mergeProfilesMonotonic(!isCurrent && options.localProfile
          ? options.localProfile : snapshotProfile(scope.ownerId), profile, scope);
    const preserveUnsavedAttrSpend = (() => {
      if (!unsavedAttrSpend) return false;
      const saved = (merged.characters || [])[unsavedAttrSpend.slot];
      if (!saved || saved.classId !== unsavedAttrSpend.classId ||
          (saved.createdAt ?? null) !== unsavedAttrSpend.createdAt) return false; // nome pode ter sido renomeado no servidor
      if (saved.attrResetId && saved.attrResetId !== unsavedAttrSpend.attrResetId) return false; // reset admin nao reaplica gasto velho
      const keys = ['forca','destreza','inteligencia','fe','devocao','defesa','vitalidade'];
      const level = Math.min(100, Math.max(1, Math.floor(saved.level || 1)));
      const budget = 5 * keys.length + 5 + 5 * (level - 1);
      const clean = attrs => Object.fromEntries(keys.map(k =>
        [k, Math.max(5, Math.floor(+attrs?.[k] || 5))]));
      const mine = clean(unsavedAttrSpend.attrs), theirs = clean(saved.attrs);
      const sum = attrs => keys.reduce((total, k) => total + attrs[k], 0);
      if (!keys.every(k => mine[k] >= theirs[k])) return false; // redistribuir nao entra aqui
      if (sum(mine) <= sum(theirs) || sum(mine) > budget) return false; // sem gasto novo ou forja
      saved.attrs = mine; saved.points = budget - sum(mine);
      return true;
    })();
    for (const [slot, local] of Object.entries(localBranchBySlot)) {
      const saved = (merged.characters || [])[slot];
      if (saved?.classId === 'priest' && !saved.priestBranch
        && (saved.createdAt ?? null) === local.createdAt)
        saved.priestBranch = local.branch; // servidor com vertente manda; null nao apaga
    }
    { const removedIds = new Set(profile?.account?.removedGuardianMantleItemIds || []);
      if (removedIds.size) {
        for (const c of merged.characters || []) { if (!c) continue;
          c.inventory = (c.inventory || []).filter(i => !removedIds.has(i.id));
          for (const k of Object.keys(c.equipment || {})) if (removedIds.has(c.equipment[k]?.id)) delete c.equipment[k]; }
        if (merged.chest) merged.chest.items = (merged.chest.items || []).filter(i => !removedIds.has(i.id));
        const petInv = merged.account?.pets?.inventory;
        if (petInv) petInv.items = (petInv.items || []).filter(i => !removedIds.has(i.id));
      } }
    normalizeProfileStacks(merged);
    const preservedChestMove = desiredPlacement ? adoptLocalItemPlacement(merged, desiredPlacement, profile) : false;
    normalizeProfileStacks(merged);
    applyServerProfile(merged, { ackDeletions: authoritative === true, ackProfile: profile, scope });
    if (isCurrent && game && game.player) {
      const slot = Number.isInteger(game.player.slotIndex) ? game.player.slotIndex : 0;
      const saved = (merged.characters || [])[slot];
      if (saved && saved.classId === game.player.classId && (saved.createdAt ?? null) === (game.player.createdAt ?? null)) { // renomeado: nome novo do servidor entra sem perder posicao/HP
        const keep = { x: game.player.x, y: game.player.y, hp: game.player.hp, mana: game.player.mana,
          buffUntil: game.player.buffUntil, buffMult: game.player.buffMult,
          heartUntil: game.player.heartUntil, heartMult: game.player.heartMult,
          elixirUntil: game.player.elixirUntil, playSeconds: Math.max(game.player.playSeconds || 0, saved.playSeconds || 0) };
        Object.assign(game.player, clone(saved), keep);
        const dNow = derived(game.player);
        game.player.hp = clampNum(game.player.hp, 1, dNow.maxHp);
        game.player.mana = clampNum(game.player.mana, 0, dNow.maxMana);
      }
      if (merged.chest) { game.chest = merged.chest.items || []; game.chestCapacity = merged.chest.capacity || 20; }
      if (merged.guild !== undefined) game.guild = merged.guild;
      if (merged.market) {
        // Perfil velho nao apaga anuncio novo: market do perfil so
        // entra se a seq dele nao for menor que a ja aplicada.
        const profileMarketSeq = Number.isInteger(merged.market.marketSeq) ? merged.market.marketSeq
          : Number.isInteger(merged.market.seq) ? merged.market.seq : null;
        if (profileMarketSeq === null || profileMarketSeq >= marketSeqSeen) {
          game.market = merged.market;
          if (Array.isArray(merged.market.listings)) {
            applyMarketState(merged.market.listings, merged.market.glorys, { marketSeq: profileMarketSeq });
          }
        } else if (game.market) {
          game.market.listings = marketListings; // mantem a vitrine mais nova
        }
      }
      if (merged.account) game.account = merged.account;
      if (saved && saved.classId === game.player.classId && (saved.createdAt ?? null) === (game.player.createdAt ?? null) && typeof saveGame === 'function') saveGame(true); // recusado nao ressuscita no espelho
      if (preservedChestMove && typeof saveChest === 'function') saveChest();
      if (typeof updateHud === 'function') updateHud();
      refreshInventoryPanels();
    }
    return true;
  }
  // Uso da Chave do Novo Heroi online: comando autoritativo idempotente.
  // Nunca consome local antes do servidor confirmar. Retry da mesma
  // tentativa reusa o mesmo requestId.
  globalThis.__MP_USE_CHARACTER_SLOT__ = function (item, index) {
    if (!serverToken) return false;
    if (slotUseInFlight) { toastSafe('Uso da chave aguardando confirmação do servidor.'); return true; }
    if (!pendingSlotUse || pendingSlotUse.itemId !== item.id)
      pendingSlotUse = { itemId: item.id, requestId: requestId('slot-use') };
    slotUseInFlight = true;
    const attempt = pendingSlotUse;
    const scope = captureAuthScope(), token = serverToken;
    api('/api/character-slot/use', {
      method: 'POST',
      body: JSON.stringify({ itemId: item.id, slotIndex: Number.isInteger(game?.player?.slotIndex) ? game.player.slotIndex : null, requestId: attempt.requestId }),
    }, token).then(({ status, data }) => {
      slotUseInFlight = false;
      const isCurrent = authScopeIsCurrent(scope);
      if (status === 200 && data.ok) {
        pendingSlotUse = null;
        if (isCurrent && Number.isInteger(data.revision)) serverRevision = data.revision;
        if (data.profile) applyAuthoritativeProfile(data.profile, { scope });
        if (isCurrent) {
          toastSafe('Slot de personagem liberado: agora são ' + data.characterSlotsUnlocked + ' de ' + (data.characterSlotsMax || 5) + ' na conta.');
          if (typeof sfx === 'function') sfx('quest');
          if (typeof buildClassChoices === 'function' && !game) buildClassChoices();
        }
      } else {
        if (status !== 0 && status < 500) pendingSlotUse = null;
        if (isCurrent) toastSafe(data.reason || 'Não deu para usar a chave agora. Ela continua na sua mochila.');
      }
      if (isCurrent) refreshInventoryPanels();
    }).catch(() => {
      slotUseInFlight = false;
      if (authScopeIsCurrent(scope))
        toastSafe('Servidor sem resposta. A chave não foi consumida aqui. Tente de novo para confirmar a mesma tentativa.');
    });
    return true;
  };
  // Uso do Juramento do Espadachim online: autoritativo idempotente,
  // nunca consome local antes do servidor confirmar.
  let dualbladeUseInFlight = false, pendingDualbladeUse = null;
  globalThis.__MP_USE_DUALBLADE__ = function (item, index) {
    if (!serverToken) return false;
    if (dualbladeUseInFlight) { toastSafe('Uso aguardando confirmação do servidor.'); return true; }
    if (!pendingDualbladeUse || pendingDualbladeUse.itemId !== item.id)
      pendingDualbladeUse = { itemId: item.id, requestId: requestId('dualblade-use') };
    dualbladeUseInFlight = true;
    const attempt = pendingDualbladeUse;
    const scope = captureAuthScope(), token = serverToken;
    api('/api/dualblade/use', { method: 'POST',
      body: JSON.stringify({ itemId: item.id, slotIndex: Number.isInteger(game?.player?.slotIndex) ? game.player.slotIndex : null, requestId: attempt.requestId }),
    }, token).then(({ status, data }) => {
      dualbladeUseInFlight = false;
      const isCurrent = authScopeIsCurrent(scope);
      if (status === 200 && data.ok) {
        pendingDualbladeUse = null;
        if (isCurrent && Number.isInteger(data.revision)) serverRevision = data.revision;
        if (data.profile) applyAuthoritativeProfile(data.profile, { scope });
        if (isCurrent) { toastSafe('Espadachim liberado nesta conta. Crie o personagem na seleção de personagens. Se vender ou morrer ele, a classe sai da conta.'); if (typeof sfx === 'function') sfx('quest'); }
      } else {
        if (status !== 0 && status < 500) pendingDualbladeUse = null;
        if (isCurrent) toastSafe(data.reason || 'Não deu para usar o item agora. Ele continua na sua mochila.');
      }
      if (isCurrent) refreshInventoryPanels();
    }).catch(() => { dualbladeUseInFlight = false;
      if (authScopeIsCurrent(scope)) toastSafe('Servidor sem resposta. O item não foi consumido aqui. Tente de novo.'); });
    return true;
  };
  // Troca de personagem pelo menu lateral: a sessao continua a mesma e
  // o join novo pede outro slot da mesma conta. Antes de fechar o
  // socket atual, espera operacoes autoritativas e salva o perfil
  // inteiro no servidor. Se nao salvar, a troca e cancelada no cliente.
  globalThis.__MP_PREPARE_CHARACTER_SWITCH__ = async function () {
    if (activeDuel) return { ok: false, reason: 'Termine o duelo antes de trocar de personagem.' };
    if (pendingOps.size || slotUseInFlight || elixirUseInFlight || itemActionInFlight)
      return { ok: false, reason: 'Aguarde a confirmação do servidor antes de trocar de personagem.' };
    if (!serverToken) return { ok: true, offline: true };
    if (syncInFlight) await syncInFlight.catch(() => false);
    const saved = await syncProfileNow();
    if (!saved) return { ok: false, reason: 'Não consegui salvar a conta no servidor. Troca cancelada para não perder progresso.' };
    if (pendingOps.size || slotUseInFlight || elixirUseInFlight || itemActionInFlight)
      return { ok: false, reason: 'Aguarde a confirmação do servidor antes de trocar de personagem.' };
    return { ok: true };
  };
  let syncInFlight = null, syncDirtyScope = null, syncGeneration = 0;
  async function syncProfileNow(token = serverToken, keepalive = false, explicitSnapshot = null, explicitUserId = null) {
    if (explicitSnapshot) return syncProfileOnce(token, keepalive, explicitSnapshot, explicitUserId);
    // Sync em voo NAO serve para quem chamou agora: o snapshot dele
    // nasceu antes desta chamada (ex.: anunciar devolve o escrow e
    // sincroniza; snapshot velho sem o item fazia o servidor recusar
    // o anuncio). Espera o em voo e roda um sync novo de verdade;
    // se outro chamador ja comecou um sync depois desta chamada, o
    // snapshot dele ja inclui o estado atual e basta esperar ele.
    const generationAtCall = syncGeneration;
    while (syncInFlight) {
      const flight = syncInFlight, flightGeneration = syncGeneration;
      try { await flight; } catch {}
      if (flightGeneration > generationAtCall) return flight;
      if (syncInFlight && syncInFlight !== flight && syncGeneration > generationAtCall) {
        try { return await syncInFlight; } catch { return false; }
      }
    }
    const run = syncProfileOnce(token, keepalive, null, explicitUserId);
    syncGeneration++;
    syncInFlight = run;
    try { return await run; } finally {
      if (syncInFlight === run) syncInFlight = null;
      const dirtyScope = syncDirtyScope; syncDirtyScope = null;
      if (dirtyScope && authScopeIsCurrent(dirtyScope)) queueProfileSync(true);
    }
  }
  // PUT de perfil com conflito de revisao: mescla e tenta de novo ate
  // aplicar (coleta/compra durante a caca sobe a revisao no meio do
  // salvar; uma tentativa so perdia equipar/travar/bau em silencio).
  // Esgotou: devolve exhausted para o chamador avisar claro.
  async function putProfileResolvingConflicts({ put, snapshot, baseRevision, merge, onMerged, maxAttempts = 5 }) {
    let profile = snapshot, revision = baseRevision, conflicts = 0;
    while (true) {
      const res = await put(profile, revision);
      if (!res || res.status !== 409 || !res.data?.profile) return { ...res, profileSent: profile, conflicts };
      conflicts++;
      if (conflicts > maxAttempts) return { ...res, exhausted: true, profileSent: profile, conflicts };
      profile = merge(profile, res.data.profile);
      revision = res.data.revision;
      if (onMerged) onMerged(profile, revision);
    }
  }
  async function syncProfileOnce(token = serverToken, keepalive = false, explicitSnapshot = null, explicitUserId = null) {
    if (!explicitSnapshot && accountIncomplete()) return false; // sessao restrita: sem sync antes de completar
    if (sessionReplacedFlag && !explicitSnapshot) return false;
    if (!token) return false; // token ja prova servidor: probe velho nao bloqueia sync
    const user = explicitUserId ? { id: explicitUserId } : currentAuthUser(); if (!user) return false;
    // Escopo capturado ANTES do await: dono, geracao, snapshot e revisao
    // base sao os desta conta, mesmo se a resposta voltar ja com outra
    // conta logada. Nada da resposta escreve em espelho/tela/revisao
    // da conta atual se o escopo nao for mais o atual.
    const scope = captureAuthScope(user.id);
    if (!explicitSnapshot && game && typeof saveGame === 'function') saveGame(true);
    const snapshotToSend = explicitSnapshot || snapshotProfile(user.id);
    const baseRevision = serverRevision;
    const isCurrent = () => authScopeIsCurrent(scope);
    const setStatus = text => { if (isCurrent()) { syncStatus = text; renderPanel(); } };
    // Pending nao confirmado fora da sessao atual nao enfileira sync da
    // conta nova: fica persistido + no espelho do dono (merge escopado)
    // e o proximo login do dono sincroniza. Na sessao atual, reenfileira.
    const preserveUnacked = (localSnapshot, serverProfile) => {
      if (isCurrent()) { queueProfileSync(); return; }
      if (serverProfile) {
        try { applyServerProfile(mergeProfilesMonotonic(localSnapshot, serverProfile, scope), { scope }); } catch {}
      }
    };
    setStatus('Salvando conta no servidor...');
    try {
      const result = await putProfileResolvingConflicts({
        put: (profile, revision) => api('/api/profile', {
          method: 'PUT', keepalive,
          body: JSON.stringify({ profile, baseRevision: revision }),
        }, token),
        snapshot: snapshotToSend,
        baseRevision,
        merge: (localProfile, serverProfile) => mergeProfilesMonotonic(localProfile, serverProfile, scope),
        onMerged: (merged, conflictRevision) => {
          if (isCurrent() && Number.isInteger(conflictRevision)) serverRevision = conflictRevision;
          applyServerProfile(merged, { scope });
          setStatus('Conta mesclada com o servidor, salvando de novo...');
        },
      });
      const { status, data } = result;
      const sentProfile = result.profileSent;
      if (status === 200 && data.ok) {
        if (isCurrent()) { serverRevision = data.revision; lastSyncAt = Date.now(); }
        const unackedDeletions = clearAckedPendingDeletions(user.id, data.profile);
        if (data.profile && Array.isArray(data.corrections) && data.corrections.length) {
          // Servidor autoritativo corrigiu o espelho local: adota a versão dele
          // para não ressuscitar item/nível removido no próximo salvamento.
          // Exclusao nao confirmada entra pelo merge (marca barra o slot).
          // Fora da sessao atual, aplica so no espelho do dono.
          applyAuthoritativeProfile(data.profile, { authoritative: !unackedDeletions.length, scope, localProfile: sentProfile });
          if (isCurrent()) refreshCharacterScreenAfterProfile(scope); // corrections mudaram o espelho: tela acompanha
        } else if (result.conflicts > 0 && data.profile) {
          applyAuthoritativeProfile(data.profile,
            { authoritative: !unackedDeletions.length
              && Array.isArray(data.corrections) && data.corrections.length > 0, scope, localProfile: sentProfile });
        } else if (unackedDeletions.length && !isCurrent()) {
          preserveUnacked(sentProfile, data.profile);
        }
        if (unackedDeletions.length && isCurrent()) queueProfileSync();
        setStatus(serverStorage === 'external' ? 'Conta salva no banco externo' : 'Conta salva no servidor'); return true;
      }
      if (status === 409 && data.profile) {
        // Conflito nao resolveu nem mesclando varias vezes: adota o
        // servidor e avisa claro que a ultima acao pode nao ter
        // aplicado. Nunca sumir em silencio.
        if (isCurrent() && Number.isInteger(data.revision)) serverRevision = data.revision;
        applyAuthoritativeProfile(data.profile, { scope, localProfile: sentProfile });
        if (isCurrent()) {
          toastSafe('Não consegui salvar sua última ação no servidor. Confira o item e tente de novo.');
          refreshInventoryPanels();
        }
        setStatus('Conta recarregada do servidor'); return false;
      }
      // Sessao substituida da conta velha nao derruba a conta nova.
      if (status === 401 && data.sessionReplaced) {
        if (isCurrent()) showSessionReplaced(data.reason, data.reasonCode);
        return false;
      }
      setStatus('Falha ao salvar no servidor'); return false;
    } catch { setStatus('Servidor sem resposta para salvar'); return false; }
  }
  function queueProfileSync(immediate = false) {
    if (!serverToken || sessionReplacedFlag || accountIncomplete()) return; // aba substituida/incompleta nao sincroniza perfil solo
    const scope = captureAuthScope();
    if (immediate) { clearTimeout(syncTimer); syncProfileNow(); return; }
    clearTimeout(syncTimer);
    const wait = Math.max(900, 4000 - (Date.now() - lastSyncAt));
    // Timer da conta A nao sincroniza a conta B se trocar no meio.
    syncTimer = setTimeout(() => { if (authScopeIsCurrent(scope)) syncProfileNow(); }, wait);
  }
  const originalCreateLocalAccount = createLocalAccount;
  const originalLoginLocalAccount = loginLocalAccount;
  const originalLogoutLocalAccount = logoutLocalAccount;
  function validateCreateClient(login, password, confirmPassword, details) {
    if (typeof validatePersonName !== 'function') return null;
    const checks = [validatePersonName(details.name), validateEmail(details.email || login),
      validateCpf(details.cpf), (typeof validatePhone === 'function' ? validatePhone(details.phone) : { ok: true }),
      validateBirthDate(details.birthDate), validateAdultDeclaration(details.adultDeclaration),
      (typeof validateTermsAcceptance === 'function' ? validateTermsAcceptance(details.termsAccepted, details.termsVersion) : { ok: false, field: 'termsAccepted', code: 'terms_required', reason: 'Leia e aceite os Termos de Uso e Privacidade para continuar.' }),
      validateNewPassword(password)];
    for (const v of checks) if (!v.ok) return v;
    if (typeof confirmPassword !== 'string' || password !== confirmPassword)
      return { ok: false, field: 'confirmPassword', code: 'password_mismatch', reason: 'As senhas não conferem.' };
    return null;
  }
  async function serverAuth(mode, login, password, confirmPassword, details = {}) {
    if (mode === 'create') {
      const invalid = validateCreateClient(login, password, confirmPassword, details);
      if (invalid) return invalid;
    }
    // Login/cadastro NAO esperam probe de status. A rota de auth e a
    // prova direta; probe pendurado da abertura (ate 30s) nao pode
    // segurar o clique em Entrar atras dele (Marcelo, 2026-12-17).
    const wanted = String(login || '').trim().toLowerCase();
    const localStoreForMirror = typeof loadAuthStore === 'function' ? loadAuthStore() : { users: {} };
    const hasServerMirror = Object.values(localStoreForMirror.users || {}).some(u => u?.algo === 'server-scrypt' &&
      (String(u.login || '').toLowerCase() === wanted || String(u.email || '').trim().toLowerCase() === wanted ||
       String(u.name || '').trim().toLowerCase() === wanted));
    // Migracao sem orfanar: conta local achada pelo EMAIL do cadastro (ou
    // login/email da entrada, ou sessao local atual) leva os personagens
    // dela p/ a conta do servidor. Sem conta local, vale o salvamento
    // antigo sem dono (snapshot sem escopo).
    const identifier = String((mode === 'create' ? details.email : login) || '').trim().toLowerCase();
    const authStore = typeof loadAuthStore === 'function' ? loadAuthStore() : { users: {} };
    const localCandidates = Object.values(authStore.users || {});
    const localUser = localCandidates.find(u => identifier && typeof u.email === 'string' && u.email.trim().toLowerCase() === identifier)
      || localCandidates.find(u => identifier && typeof u.login === 'string' && u.login.toLowerCase() === identifier);
    // Cadastro novo nasce vazio: nunca importar personagem/perfil que ja
    // estava neste aparelho (conta antiga, excluida ou save sem dono).
    // Login de conta existente so mescla o espelho escopado daquela conta.
    let migration = mode === 'create'
      ? { characters: [null, null, null], chest: null, market: null, guild: null, account: null, memorial: [] }
      : (localUser ? snapshotProfile(localUser.id) : { characters: [null, null, null], chest: null, market: null, guild: null, account: null, memorial: [] });
    const rememberEl = document.getElementById('authRemember');
    const remember = !rememberEl || rememberEl.checked;
    let result;
    try {
      // Cadastro NAO manda login (era login=email e o servidor rejeitava
      // o @); login interno nasce derivado do email no servidor.
      const payload = mode === 'create'
        ? { name: details.name, email: details.email, cpf: String(details.cpf || '').replace(/\D/g, ''), phone: String(details.phone || '').replace(/\D/g, ''), birthDate: details.birthDate, adultDeclaration: details.adultDeclaration === true, termsAccepted: details.termsAccepted === true, termsVersion: details.termsVersion, password, confirmPassword, remember }
        : { login, password, remember };
      const authPath = mode === 'create' ? '/api/auth/register' : '/api/auth/login';
      // Cadastro espera fila de commit+CAS: teto maior que o do login
      // p/ a fila nao estourar o cliente com a conta ja criada atras.
      result = await api(authPath, { method: 'POST', timeoutMs: mode === 'create' ? 20000 : 12000, body: JSON.stringify(payload) }, null);
      if (result.status === 404) {
        serverMode = false; probeRetryAt = Date.now() + 30000;
        if (mode !== 'create' && !hasServerMirror)
          return originalLoginLocalAccount(login, password);
      } else serverMode = true;
    } catch (err) {
      console.error('[auth] rota nao respondeu:', err?.code || err?.message || err);
      if (err?.code === 'build_reload')
        return { ok: false, code: 'build_reload', reason: 'Atualizando o jogo para a versão nova. Entre de novo em instantes.' };
      if (mode !== 'create' && !hasServerMirror && err?.code !== 'api_timeout') {
        try { return await originalLoginLocalAccount(login, password); } catch {}
      }
      return { ok: false, code: err?.code || 'server_unavailable',
        reason: 'Servidor demorou para responder. Confira a conexão e tente entrar de novo.' };
    }
    if (!result.data.ok) return { ok: false, field: result.data.field || null, code: result.data.code || null, reason: result.data.reason || 'Login ou senha incorretos.' };
    authGeneration++; serverToken = result.data.token; serverRevision = result.data.revision || 0;
    sessionReplacedFlag = false; authFailed = false; intentionalClose = false;
    if (result.data.protocol >= 2) { serverProtocol = result.data.protocol; capabilities.add('authoritative'); }
    saveRememberedSession(serverToken, result.data.sessionExpiresAt, result.data.user?.login || login, remember);
    mirrorServerSession(result.data.user);
    const authScope = captureAuthScope(result.data.user?.id);
    // Login pelo nome do personagem/conta nao acha a conta local pelo
    // identificador digitado: o espelho certo e o escopado pelo user.id
    // que o servidor acabou de confirmar. Sem ler ele, o merge com
    // migracao vazia sobrescrevia progresso local ainda nao salvo.
    if (mode === 'login' && result.data.user?.id) {
      const scoped = snapshotProfile(result.data.user.id);
      if (profileHasData(scoped) || (scoped.__deletedCharacters || []).length)
        migration = profileHasData(migration)
          ? mergeProfilesMonotonic(migration, scoped, authScope)
          : scoped;
      if (localUser && localUser.id !== result.data.user.id)
        transferPendingDeletions(localUser.id, result.data.user.id);
    }
    if (accountIncomplete()) {
      // Sessao restrita: nao sincroniza perfil nem migra salvamento
      // local antes de completar (sem 403 e sem perder progresso), mas
      // o perfil do servidor NAO e descartado: aplica o merge no
      // espelho escopado p/ personagem vivo nao sumir da tela e p/
      // completar o cadastro ja cair na lista certa.
      pendingCompletionMigration = migration;
      try { applyServerProfile(mergeProfilesMonotonic(migration, result.data.profile, authScope), { scope: authScope }); }
      catch { try { applyServerProfile(result.data.profile, { ackDeletions: true, scope: authScope }); } catch {} }
      syncStatus = 'Complete seu cadastro para jogar';
      return { ok: true, user: result.data.user, migrated: false, server: true, profileComplete: false };
    }
    pendingCompletionMigration = null;
    let migrated = false;
    if (result.data.profile?.account?.legacyMigrationPending === true && !profileHasData(result.data.profile) && profileHasData(migration)) {
      pendingLegacyCharacterMigration = true;
      try {
        applyServerProfile(migration, { scope: authScope });
        migrated = await syncProfileNow();
      } finally { pendingLegacyCharacterMigration = false; }
    } else if (mode === 'create') {
      // Servidor manda no nascimento: perfil vazio, sem merge local e sem
      // sync que possa gravar personagem antigo na conta nova.
      applyServerProfile(result.data.profile, { ackDeletions: true, scope: authScope });
    } else {
      try {
        applyServerProfile(mergeProfilesMonotonic(migration, result.data.profile, authScope), { scope: authScope });
      } catch (err) {
        // Auth ja deu certo: falha de merge local nao vira "servidor
        // demorou" nem tranca a conta. Perfil do servidor manda.
        console.error('[auth] merge pos-login falhou; usando perfil do servidor:', err);
        try { applyServerProfile(result.data.profile, { ackDeletions: true, scope: authScope }); } catch {}
      }
      if (localProgressToSync(migration) || (migration.__deletedCharacters || []).length ||
          pendingDeletedFor(result.data.user.id).length) queueProfileSync(true);
      submitLocalMemorialRecovery(migration.memorial, result.data.profile);
    }
    syncStatus = serverStorage === 'external' ? 'Conta salva no banco externo' : 'Conta salva no servidor';
    return { ok: true, user: result.data.user, migrated, server: true };
  }
  createLocalAccount = (login, password, confirmPassword, details) => serverAuth('create', login, password, confirmPassword, details);
  loginLocalAccount = (login, password) => serverAuth('login', login, password);
  if (typeof saveAccountDetails === 'function') {
    const originalSaveAccountDetails = saveAccountDetails;
    saveAccountDetails = async function (details = {}) {
      const wasIncomplete = accountIncomplete();
      const present = v => v !== undefined && v !== null && !(typeof v === 'string' && v.trim() === '');
      if (wasIncomplete && typeof validateCpf === 'function') {
        const missing = typeof accountMissingFieldsClient === 'function'
          ? accountMissingFieldsClient(currentAuthUser()) : [];
        if (present(details.cpf) || missing.includes('cpf')) {
          const v = validateCpf(details.cpf); if (!v.ok) return v;
        }
        if (present(details.birthDate) || missing.includes('birthDate')) {
          const v = validateBirthDate(details.birthDate); if (!v.ok) return v;
          const d = validateAdultDeclaration(details.adultDeclaration); if (!d.ok) return d;
        }
        if (missing.includes('terms') && typeof validateTermsAcceptance === 'function') {
          const t = validateTermsAcceptance(details.termsAccepted, details.termsVersion); if (!t.ok) return t;
        }
      }
      if (present(details.phone) && typeof validatePhone === 'function') {
        const v = validatePhone(details.phone); if (!v.ok) return v;
      }
      if (!serverToken && !(await probeServer(3000))) {
        // Offline nao marca CPF nem maioridade como confirmados.
        if (present(details.cpf) || present(details.birthDate) || present(details.phone))
          return { ok: false, field: present(details.cpf) ? 'cpf' : present(details.phone) ? 'phone' : 'birthDate', reason: 'Sem conexão para confirmar o cadastro. Conecte e tente de novo.' };
        return originalSaveAccountDetails(details);
      }
      if (!serverToken) return originalSaveAccountDetails(details);
      try {
        let passwordChanged = false;
        if (present(details.newPassword) || present(details.confirmPassword)) {
          const changed = await api('/api/auth/change-password', { method: 'POST', timeoutMs: 12000,
            body: JSON.stringify({ currentPassword: details.currentPassword || '',
              password: details.newPassword || '', confirmPassword: details.confirmPassword || '' }) }, serverToken);
          if (!changed.data.ok) return { ok: false, field: changed.data.field || null,
            code: changed.data.code || null, reason: changed.data.reason || 'Não deu para trocar a senha.' };
          passwordChanged = true;
          if (changed.data.user) mirrorServerSession(changed.data.user);
          const otherDetails = present(details.name) || present(details.email) ||
            present(details.cpf) || present(details.birthDate) || present(details.phone);
          if (!otherDetails) return { ok: true, user: changed.data.user || currentAuthUser(), passwordChanged };
        }
        const { newPassword: _newPassword, confirmPassword: _confirmPassword, ...restDetails } = details;
        const payload = { ...restDetails, cpf: present(details.cpf) ? String(details.cpf).replace(/\D/g, '') : details.cpf, phone: present(details.phone) ? String(details.phone).replace(/\D/g, '') : details.phone };
        const result = await api('/api/auth/account-details', { method: 'POST', timeoutMs: 12000, body: JSON.stringify(payload) }, serverToken);
        if (!result.data.ok) return { ok: false, field: result.data.field || null, code: result.data.code || null, reason: result.data.reason || 'Não deu para salvar.' };
        mirrorServerSession(result.data.user);
        if (Number.isInteger(result.data.revision)) serverRevision = result.data.revision;
        if (wasIncomplete && !accountIncomplete()) {
          // Liberou a mesma sessao: agora mescla e sincroniza como hoje.
          // Migracao guardada vazia nao descarta o espelho escopado.
          const scopedNow = snapshotProfile(result.data.user?.id || currentAuthUser()?.id);
          const migration = profileHasData(pendingCompletionMigration) ||
              (pendingCompletionMigration?.__deletedCharacters || []).length
            ? pendingCompletionMigration : scopedNow;
          pendingCompletionMigration = null;
          const profile = result.data.profile;
          const completeScope = captureAuthScope(result.data.user?.id || currentAuthUser()?.id);
          if (profile?.account?.legacyMigrationPending === true && !profileHasData(profile) && profileHasData(migration)) {
            pendingLegacyCharacterMigration = true;
            try { applyServerProfile(migration, { scope: completeScope }); await syncProfileNow(); }
            finally { pendingLegacyCharacterMigration = false; }
          } else if (profile) {
            applyServerProfile(mergeProfilesMonotonic(migration, profile, completeScope), { scope: completeScope });
            if (localProgressToSync(migration) || (migration.__deletedCharacters || []).length ||
                pendingDeletedFor(currentAuthUser()?.id).length) queueProfileSync(true);
            submitLocalMemorialRecovery(migration.memorial, profile);
          } else if (profileHasData(migration)) {
            // Resposta sem perfil nao descarta o que ja estava no espelho.
            applyServerProfile(migration, { scope: completeScope });
            if (authScopeIsCurrent(completeScope)) queueProfileSync(true);
          }
          syncStatus = 'Conta salva no servidor';
        }
        return { ok: true, user: result.data.user, passwordChanged };
      } catch { return { ok: false, reason: 'Servidor não respondeu. Tente de novo.' }; }
    };
  }
  logoutLocalAccount = function () {
    const token = serverToken;
    const userBefore = currentAuthUser();
    const wasIncomplete = accountIncomplete();
    const snapshotBefore = userBefore ? snapshotProfile(userBefore.id) : null;
    authGeneration++; // /me ou sync em voo nao pode espelhar a conta de volta
    serverToken = null; authFailed = true; intentionalClose = true;
    clearTimeout(reconnectTimer); clearTimeout(syncTimer);
    if (ws) { try { ws.close(); } catch {} ws = null; }
    myId = null; party = null; partyTarget = null; activeDuel = null; remotes.clear(); renderPanel();
    clearRememberedSession();
    pendingCompletionMigration = null;
    const result = originalLogoutLocalAccount();
    if (token) {
      const revoke = () => api('/api/auth/logout', { method: 'POST', body: '{}', keepalive: true }, token).catch(() => {});
      if (wasIncomplete) revoke();
      else {
        // Salva o perfil antes de revogar, mas sync travado nao segura o
        // logout: em 5s revoga no servidor de qualquer jeito.
        const sync = syncProfileNow(token, true, snapshotBefore, userBefore?.id || null).catch(() => false);
        Promise.race([sync, new Promise(r => setTimeout(r, 5000))]).finally(revoke);
      }
    }
    return result;
  };
  // Excluir a propria conta no servidor (libera CPF/email/login).
  // So limpa o aparelho depois do ok: erro nao apaga espelho local.
  if (typeof deleteOwnAccount === 'function') {
    const originalDeleteOwnAccount = deleteOwnAccount;
    deleteOwnAccount = async function (currentPassword, confirmation) {
      if (!serverToken)
        return { ok: false, reason: 'Sem conexão para excluir a conta no servidor. Conecte e tente de novo.' };
      const token = serverToken;
      const userBefore = currentAuthUser();
      deletingOwnAccount = true;
      try {
        const result = await api('/api/auth/delete-account', { method: 'POST', timeoutMs: 12000,
          body: JSON.stringify({ currentPassword: currentPassword || '', confirmation: confirmation || '' }) }, token);
        if (!result.data.ok) return { ok: false, field: result.data.field || null,
          code: result.data.code || null, reason: result.data.reason || 'Não deu para excluir a conta.' };
        authGeneration++;
        serverToken = null; authFailed = true; intentionalClose = true; sessionReplacedFlag = false;
        clearTimeout(reconnectTimer); clearTimeout(syncTimer);
        if (ws) { try { ws.close(); } catch {} ws = null; }
        myId = null; party = null; partyTarget = null; activeDuel = null; remotes.clear();
        clearRememberedSession();
        pendingCompletionMigration = null;
        if (userBefore)
          for (let i = pendingDeletedCharacters.length - 1; i >= 0; i--)
            if (pendingDeletedCharacters[i].ownerId === userBefore.id) pendingDeletedCharacters.splice(i, 1);
        document.getElementById('mpSessionReplaced')?.remove();
        // Espelho local e perfil do aparelho somem junto.
        if (userBefore) {
          const store = loadAuthStore();
          for (const [key, user] of Object.entries(store.users || {}))
            if (user.id === userBefore.id) delete store.users[key];
          store.sessionUserId = null;
          if (store.legacyClaimedBy === userBefore.id) store.legacyClaimedBy = null;
          saveAuthStore(store);
          for (const base of [SAVE_KEY, MEMORIAL_KEY, CHARACTERS_KEY, ACCOUNT_KEY,
            PENDING_DELETED_KEY, DELETED_TOMBSTONE_KEY,
            'rpg-fase0-chest-v1', 'rpg-fase0-market-v1', 'rpg-fase0-guild-v1'])
            try { localStorage.removeItem(base + ':' + userBefore.id); } catch {}
        }
        renderPanel();
        return { ok: true, deleted: true, reason: result.data.reason };
      } catch { return { ok: false, reason: 'Servidor não respondeu. Tente de novo.' }; }
      finally { deletingOwnAccount = false; }
    };
  }
  // Exclusao explicita de personagem: servidor so apaga slot marcado
  // aqui, com identidade completa e marca persistida ate confirmar.
  if (typeof deleteCharacterSlot === 'function') {
    const originalDeleteCharacterSlot = deleteCharacterSlot;
    deleteCharacterSlot = function (index, options = {}) {
      const before = (typeof loadCharacters === 'function' ? loadCharacters() : [])[index];
      // So apagar manual e morte (permadeath) marcam, e marcados
      // separados: morte nao vira exclusao explicita (memorial/revive
      // ficam), apagar manual continua permanente (Kazuto). Qualquer
      // outra limpeza de slot nao marca nada e o servidor preserva.
      const reason = options?.manualDeletion === true ? 'manual'
        : options?.deathDeletion === true ? 'death' : null;
      if (before && reason) rememberPendingDeletion({ slot: index, slotIndex: index,
        name: before.name, classId: before.classId,
        createdAt: Number.isFinite(before.createdAt) ? before.createdAt : null,
        at: Date.now(), reason,
        cause: reason === 'death' ? String(options.cause || 'morte') : null,
        ownerId: currentAuthUser()?.id || null });
      const result = originalDeleteCharacterSlot(index);
      if (reason) queueProfileSync(true); // nao espera a janela do sync comum
      return result;
    };
  }
  const originalSaveCharacters = saveCharacters;
  saveCharacters = function (slots) { const r = originalSaveCharacters(slots); queueProfileSync(); return r; };
  // Beta 4.10: equipar/desequipar cosmetico sincroniza na hora para o
  // servidor broadcastar o visualType novo e os remotos verem a orbe
  // sem esperar o jogador andar.
  globalThis.__MP_SYNC_PROFILE_NOW__ = function () { queueProfileSync(true); };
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
      ['Personagens, baú, anúncios e guild desta conta.', 'Personagens, baú, anúncios e guild salvos no servidor.'],
    ];
    let node;
    while ((node = walker.nextNode())) for (const [from, to] of replacements) node.nodeValue = node.nodeValue.replace(from, to);
    const loginInput = document.getElementById('authLogin');
    if (loginInput && !loginInput.value && rememberedLogin) loginInput.value = rememberedLogin;
    if (document.getElementById('authForm') || loginInput) {
      if (!document.getElementById('authRemember')) {
        const label = document.createElement('label');
        label.style.cssText = 'display:flex;align-items:center;gap:10px;margin-top:14px;cursor:pointer;color:#f3d9a4;font-weight:700;min-height:44px';
        label.innerHTML = '<input id="authRemember" type="checkbox" checked style="width:22px;height:22px;accent-color:#d9ad55"> Lembrar login neste aparelho por 30 dias';
        const actions = panelEl.querySelector('.authActions');
        if (actions && actions.parentNode === panelEl) panelEl.insertBefore(label, actions); else if (actions) actions.parentNode.insertBefore(label, actions); else panelEl.appendChild(label);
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
    const bootGeneration = authGeneration, bootToken = serverToken;
    if (!(await probeServer())) return;
    if (bootGeneration !== authGeneration || bootToken !== serverToken) return; // login/logout manual ja cuidou da tela
    if (!game) buildClassChoices();
    if (!serverToken) {
      // Espelho de conta do servidor sem token nao e login: pede entrada.
      const mirror = currentAuthUser();
      const store = loadAuthStore();
      const record = mirror && Object.values(store.users).find(u => u.id === mirror.id);
      if (record && record.algo === 'server-scrypt') { originalLogoutLocalAccount(); if (!game) buildClassChoices(); }
      return;
    }
    const meToken = serverToken, meGeneration = authGeneration;
    try {
      const { status, data } = await api('/api/auth/me', { method: 'GET' }, meToken);
      if (meGeneration !== authGeneration || serverToken !== meToken) return; // saiu/entrou outra conta no meio
      if (status === 200 && data.ok) {
        serverRevision = data.revision || 0;
        if (data.protocol >= 2) { serverProtocol = data.protocol; capabilities.add('authoritative'); }
        saveRememberedSession(serverToken, data.sessionExpiresAt, data.user?.login, rememberedInLocal);
        mirrorServerSession(data.user);
        if (accountIncomplete()) {
          pendingCompletionMigration = snapshotProfile(data.user?.id || currentAuthUser()?.id);
          // Perfil do servidor aplicado no espelho mesmo incompleto:
          // completar cadastro nao pode cair em tela de criar vazia.
          const bootScope = captureAuthScope(data.user?.id || currentAuthUser()?.id);
          try { applyServerProfile(mergeProfilesMonotonic(pendingCompletionMigration, data.profile, bootScope), { scope: bootScope }); }
          catch { try { applyServerProfile(data.profile, { ackDeletions: true, scope: bootScope }); } catch {} }
          if (!game) buildClassChoices();
          syncStatus = 'Complete seu cadastro para jogar';
        } else {
          const localBefore = snapshotProfile(data.user?.id || currentAuthUser()?.id);
          if (!game) { const bootScope = captureAuthScope(data.user?.id || currentAuthUser()?.id); applyServerProfile(mergeProfilesMonotonic(localBefore, data.profile, bootScope), { scope: bootScope }); buildClassChoices(); }
          // Auto-rejoin pos-update: intencao de uso unico desta aba,
          // mesmo personagem, ate 2min, so na build alvo e na mesma
          // conta. Qualquer divergencia consome a intencao e fica na
          // selecao, sem retry e sem duplicar sessao.
          try {
            const rawIntent = sessionStorage.getItem(UPDATE_REJOIN_KEY);
            if (rawIntent) {
              sessionStorage.removeItem(UPDATE_REJOIN_KEY);
              const intent = JSON.parse(rawIntent);
              if (!game && intent && intent.targetBuild === BUILD_ID &&
                  Date.now() - Number(intent.at || 0) < 120000 &&
                  Number.isInteger(intent.slotIndex) &&
                  (!intent.accountId || intent.accountId === (data.user?.id || null)) &&
                  typeof loadCharacters === 'function' && loadCharacters()[intent.slotIndex]) {
                pendingUpdateRejoinToken = typeof intent.token === 'string' ? intent.token : null;
                if (typeof continueCharacter === 'function') continueCharacter(intent.slotIndex);
                else if (typeof startGame === 'function') startGame(loadCharacters()[intent.slotIndex]);
              }
            }
          } catch {}
          submitLocalMemorialRecovery(localBefore.memorial, data.profile);
          syncStatus = 'Conta salva no servidor';
        }
      } else {
        const oldToken = serverToken;
        serverToken = null; clearRememberedSessionIfMatches(oldToken);
        if (data.sessionReplaced) showSessionReplaced(data.reason, data.reasonCode);
        else { originalLogoutLocalAccount(); if (!game) buildClassChoices(); }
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
      createdAt: op.createdAt, state: op.state || 'pending' };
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
      const packCap = typeof stackCapOf === 'function' ? stackCapOf(copy) : 100;
      const roomIn = (list, cap) => list.filter(i => typeof stackMergeCompatible === 'function' ? stackMergeCompatible(i, copy) : stackKey(i) === stackKey(copy) && !!i.locked === !!copy.locked).reduce((n, i) => n + Math.max(0, packCap - (i.count || 1)), 0) + Math.max(0, cap - list.filter(i => i.kind !== 'visual_boss').length) * packCap; // visual nao ocupa capacidade fisica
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
    // Beta 4.16: pocao de chefe/bundle legado entra como item da
    // mochila ou do bau, em pilhas de ate 100. Nunca contador.
    let qty = Math.max(0, Math.floor(num(quantity)));
    if (!qty) return true;
    while (qty > 0) {
      const chunk = Math.min(100, qty);
      const item = typeof potionListingItem === 'function' ? potionListingItem(kind, chunk)
        : { id: requestId('potion'), kind: kind === 'potHp' ? 'potion_hp' : 'potion_mp', name: kind === 'potHp' ? '🧪 Poção de HP' : '🔵 Poção de Mana', rarity: 'common', level: 1, count: chunk, locked: false, stackable: true };
      if (!giveItem(item)) return false;
      qty -= chunk;
    }
    return true;
  }
  function bagPotionQty(kind) {
    if (!game) return 0;
    if (typeof potionBagQty === 'function') return potionBagQty(game.player, kind);
    const itemKind = kind === 'potHp' ? 'potion_hp' : 'potion_mp';
    return game.player.inventory.filter(i => i.kind === itemKind && !i.locked).reduce((n, i) => n + (i.count || 1), 0);
  }
  function consumeBagPotion(kind, quantity) {
    if (!game) return false;
    const itemKind = kind === 'potHp' ? 'potion_hp' : 'potion_mp';
    if (typeof consumeFromInventory === 'function') return consumeFromInventory(game.player, i => i.kind === itemKind, quantity);
    return false;
  }
  // Vitals/NPC mandam as pilhas destravadas autoritativas da mochila:
  // troca so elas, preservando travada e o resto do inventario.
  function reconcilePotionStacks(stacks) {
    if (!game || !Array.isArray(stacks)) return;
    const keep = game.player.inventory.filter(i => !((i.kind === 'potion_hp' || i.kind === 'potion_mp') && !i.locked));
    const fresh = stacks.map(item => { const copy = clone(item); if (copy && typeof normalizeItem === 'function') normalizeItem(copy); return copy; }).filter(Boolean);
    game.player.inventory = typeof normalizeStackList === 'function' ? normalizeStackList([...keep, ...fresh]) : [...keep, ...fresh];
    delete game.player.potHp; delete game.player.potMp; delete game.player.potionOverflow;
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
    if (bagPotionQty('potHp') < (escrow.potHp || 0) || bagPotionQty('potMp') < (escrow.potMp || 0)) return false;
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
    if (escrow.potHp && !consumeBagPotion('potHp', escrow.potHp)) return false;
    if (escrow.potMp && !consumeBagPotion('potMp', escrow.potMp)) return false;
    if (typeof saveGame === 'function') saveGame();
    return true;
  }
  function takeInventoryEscrow(index, quantity) {
    if (!game) return null;
    const p = game.player, original = p.inventory[index];
    if (!original || original.locked) return null; // travado nao anuncia, visual incluso: destravar e escolha do dono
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
    // Beta 4.16: anuncia tirando das pilhas destravadas da mochila,
    // anuncio nasce item normal. Nome mantido para os chamadores.
    if (!game || (kind !== 'potHp' && kind !== 'potMp')) return null;
    const qty = clampNum(Math.floor(num(quantity, 1)), 1, 100);
    if (bagPotionQty(kind) < qty) return null;
    if (!consumeBagPotion(kind, qty)) return null;
    if (typeof saveGame === 'function') saveGame();
    const item = typeof potionListingItem === 'function' ? potionListingItem(kind, qty) : null;
    return { items: item ? [item] : [], payloadItem: item, potHp: 0, potMp: 0, sourceType: kind, quantity: qty };
  }
  function takePaymentEscrow(payment) {
    if (!game || !payment) return null;
    if (payment.type === 'potion') return takePotionEscrow(payment.kind, payment.quantity);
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
      toastSafe('Servidor não confirmou a tempo. Item devolvido, nada foi vendido.', 5200);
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
    if (xp > 0 && typeof gainXp === 'function') gainXp(xp, { serverAuthoritative: true });
    if (reward.drop) applyDropToGround(reward.drop, context.x ?? game.player.x, context.y ?? game.player.y);
    if (Array.isArray(reward.drops)) for (const drop of reward.drops) applyDropToGround(drop, context.x ?? game.player.x, context.y ?? game.player.y);
    let delivered = true;
    if (reward.items || reward.item || reward.potions || reward.potHp || reward.potMp) {
      delivered = giveBundle(reward);
      if (!delivered) toastSafe('Recompensa recebida, mas mochila e baú estão cheios. Libere espaço.', 6000);
    }
    if (reward.visualGranted) {
      // Manto ja entregue UMA vez pelo servidor (mochila/bau + perfil).
      // Reward e so aviso: nada de giveItem, senao nasce a segunda copia.
      toastSafe('🏆 Manto do Último Guardião guardado na mochila ou no baú. Clique nele para equipar.', 7000);
    } else if (reward.visualItem) {
      // Compatibilidade com servidor antigo: item ja veio no perfil, nao duplicar.
      toastSafe('🏆 Item visual exclusivo da primeira derrota guardado.', 7000);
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
    // monsterDead.contribution e resumo publico por grupo; a contribuicao
    // pessoal vem em bossContribution/monsterHp.contribution. Array sem o
    // meu grupo nao vira 0% elegivel nem apaga o valor pessoal confirmado.
    if (Array.isArray(contribution)) {
      const mine = party?.id ? contribution.find(entry => entry?.partyId === party.id) : null;
      if (!mine) return;
      bossContribution = {
        minePct: num(bossContribution?.minePct),
        partyPct: num(mine.percent ?? mine.partyPct),
        eligible: mine.eligible === true && bossContribution?.contributed === true,
        contributed: bossContribution?.contributed === true,
        damage: num(mine.damage), healing: num(mine.healing),
      };
      renderPanel();
      return;
    }
    bossContribution = {
      minePct: num(contribution.minePct ?? contribution.myPct ?? contribution.pct),
      partyPct: num(contribution.partyPct ?? contribution.percent),
      eligible: contribution.eligible === true,
      contributed: contribution.contributed === true || num(contribution.minePct ?? contribution.myPct) > 0,
      damage: num(contribution.damage),
      healing: num(contribution.healing),
    };
    renderPanel();
  }
  function applyBossChest(chest) {
    if (!chest) return;
    bossChest = {
      chestId: chest.chestId || chest.id || null,
      eligible: chest.eligible === true,
      reason: chest.reason || null,
      claimed: !!chest.claimed,
      contributionPct: num(chest.contributionPct ?? chest.partyPct ?? bossContribution?.partyPct),
      myContributionPct: num(chest.myContributionPct ?? chest.minePct ?? bossContribution?.minePct),
      items: chest.items || (chest.item ? [chest.item] : []),
      label: chest.label || 'Baú do Chefe',
    };
    if (bossChest.eligible && !bossChest.claimed) toastSafe('🏆 Baú do Chefe liberado para você. Abra no painel Online.', 7000);
    else if (bossChest.reason === 'no-contribution') toastSafe('Baú do Chefe: sem baú para quem não contribuiu com dano ou cura efetiva.', 6200);
    else if (!bossChest.eligible) toastSafe('Baú do Chefe: grupo com ' + bossChest.contributionPct.toFixed(1) + '% de 5% mínimos.', 5200);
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

  // ---------- Vendedor real: vendas em Glorys, taxa 5% do vendedor (minimo 1) ----------
  const marketFeeGlorysMp = price => Math.max(1, Math.floor(price * 5 / 100));
  const SAFE_LISTING_ID_RE = /^[A-Za-z0-9][A-Za-z0-9._:-]{0,79}$/;
  function normalizeServerListing(raw) {
    if (!raw || (!raw.item && raw.sourceType !== 'character' && raw.sourceType !== 'potHp' && raw.sourceType !== 'potMp')) return null;
    const rawId = raw.id || raw.listingId;
    if (typeof rawId !== 'string' || !SAFE_LISTING_ID_RE.test(rawId)) return null; // id fora da whitelist: descarta
    const listing = clone(raw);
    listing.id = rawId;
    listing.ownerName = String(raw.ownerName || raw.sellerName || 'Player');
    listing.sellerClassId = ['warrior', 'archer', 'mage', 'priest', 'dualblade'].includes(raw.sellerClassId) ? raw.sellerClassId
      : ['warrior', 'archer', 'mage', 'priest'].includes(raw.ownerClassId) ? raw.ownerClassId : null;
    listing.ownerClassId = listing.sellerClassId;
    listing.ownerId = raw.ownerId || raw.accountId || raw.sellerAccountId || null;
    listing.simulated = false;
    listing.serverListing = true;
    listing.mine = raw.mine === true || raw.isMine === true ||
      (!!myAccountId && listing.ownerId === myAccountId) ||
      (!!game && !!game.account && listing.ownerId === game.account.ownerId);
    listing.sourceType = raw.sourceType === 'character' ? 'character' : 'item'; // legado do contador vira item
    listing.quantity = clampNum(Math.floor(num(raw.quantity, raw.item?.count || 1)), 1, 100);
    listing.priceGlorys = Number.isInteger(raw.priceGlorys) && raw.priceGlorys > 0 ? raw.priceGlorys : null;
    delete listing.want; delete listing.offers;
    listing.character = raw.character || null;
    listing.item = raw.item ? clone(raw.item) : (raw.sourceType === 'potHp' || raw.sourceType === 'potMp')
      ? (typeof potionListingItem === 'function' ? potionListingItem(raw.sourceType, listing.quantity)
        : { id: 'potion-' + rawId, kind: raw.sourceType === 'potHp' ? 'potion_hp' : 'potion_mp', name: raw.sourceType === 'potHp' ? '🧪 Poção de HP' : '🔵 Poção de Mana', rarity: 'common', level: 1, locked: false, stackable: true })
      : { id: 'char-' + rawId, kind: 'character', name: '👤 ' + (raw.character?.name || 'Personagem') + ' · ' + (raw.character?.className || '') + ' Nv ' + (raw.character?.level || 1), desc: 'Personagem vazio: sem equipamento, sem inventário e sem poções. Pets, guild, baú e Glorys não vão junto.', rarity: 'mythic', level: raw.character?.level || 1 };
    listing.item.count = listing.quantity; listing.item.locked = false;
    if (typeof normalizeItem === 'function') normalizeItem(listing.item);
    listing.createdAt = raw.createdAt || Date.now();
    delete listing.price;
    return listing.priceGlorys ? listing : null; // anuncio antigo de troca nao entra
  }
  let serverGlorys = null;
  function applyGlorysBalance(glorys) {
    if (!Number.isInteger(glorys) || glorys < 0) return;
    serverGlorys = glorys;
    if (game && game.market) game.market.glorys = glorys;
    if (game && game.account) game.account.glorys = glorys;
    // Saldo mudou com a tela do Automatico aberta: preco/falta do
    // Pro acompanham sem fechar e reabrir.
    if (typeof renderAutoAttackPanel === 'function'
        && !document.getElementById('autoAttackPanel')?.classList.contains('hidden'))
      renderAutoAttackPanel();
  }
  function applyMarketState(rawListings, glorys, options = {}) {
    // Sequencia: estado com seq menor que a ja aplicada e velho
    // (perfil em voo, resposta atrasada) e nao sobrescreve a vitrine.
    // Welcome usa force: reconexao/rollback do servidor manda de novo.
    const incomingSeq = Number.isInteger(options.marketSeq) ? options.marketSeq
      : Number.isInteger(options.seq) ? options.seq : null;
    if (incomingSeq !== null && !options.force && incomingSeq < marketSeqSeen) return false;
    // Reconciliacao de anuncio: confirmacao perdida + reload nao duplica
    // item. Se o servidor ja tem anuncio meu com o requestId do pending,
    // o pending fecha sem devolver escrow (o item esta no anuncio).
    try {
      for (const listing of rawListings || []) {
        if (!listing || !listing.createRequestId) continue;
        const op = pendingOps.get(listing.createRequestId);
        if (op && op.kind === 'marketCreate') finishPendingOp(op.requestId);
      }
    } catch {}
    const wasKnown = serverMarketKnown;
    const previousIds = new Set(marketListings.map(l => l.id));
    capabilities.add('market');
    serverMarketKnown = true;
    marketListings = (rawListings || []).map(normalizeServerListing).filter(Boolean);
    if (incomingSeq !== null) marketSeqSeen = options.force ? incomingSeq : Math.max(marketSeqSeen, incomingSeq);
    // Novidade visivel na hora: anuncio novo de outro jogador ganha
    // selo NOVO + contador na aba A venda, sem relogar nem reabrir.
    // Nao enterra em pagina/filtro: banner na aba leva direto ao item.
    const presentIds = new Set(marketListings.filter(l => !l.mine).map(l => l.id));
    for (const id of [...marketNewIdSet]) if (!presentIds.has(id)) marketNewIdSet.delete(id);
    const freshListings = (wasKnown && !options.initial)
      ? marketListings.filter(l => !l.mine && !previousIds.has(l.id)) : [];
    for (const l of freshListings) marketNewIdSet.add(l.id);
    syncMarketNewUi();
    applyGlorysBalance(glorys);
    if (game && game.market) {
      const serverIds = new Set(marketListings.map(l => l.id));
      const keptLocal = (game.market.listings || []).filter(l => !l.serverListing && l.status !== 'open' && !serverIds.has(l.id));
      game.market.listings = [...marketListings, ...keptLocal];
      game.market.marketSeq = marketSeqSeen >= 0 ? marketSeqSeen : undefined;
      if (serverGlorys !== null) game.market.glorys = serverGlorys;
      // Estado vindo do servidor nao agenda sync de perfil: era um
      // PUT por cliente a cada anuncio alheio, e o perfil velho em
      // voo ainda apagava a vitrine nova.
      if (typeof originalSaveMarketData === 'function') originalSaveMarketData(game.market);
      else saveMarketData(game.market);
      if (typeof renderService === 'function' && game.serviceId === 'vendor' &&
          !document.getElementById('servicePanel')?.classList.contains('hidden')) renderService('vendor');
    }
    if (freshListings.length && game && game.serviceId === 'vendor' &&
        !document.getElementById('servicePanel')?.classList.contains('hidden')) {
      const first = freshListings[0];
      toastSafe(freshListings.length === 1
        ? 'Novo anúncio no Vendedor: ' + itemLabel(first.item, first.quantity) + ' por ' + first.priceGlorys + ' Glorys.'
        : freshListings.length + ' anúncios novos no Vendedor. Veja o aviso na aba À venda.', 5200);
    }
    renderPanel();
    return true;
  }
  function currentListings() {
    if (serverMarketKnown) return marketListings;
    if (game && game.market) return (game.market.listings || []).filter(l => !l.simulated);
    return [];
  }
  // ---------- Compra de Glorys: ponte HTTP autenticada p/ a aba do Vendedor ----------
  // Token fica nesta closure; a aba (index.html) so chama estas funcoes.
  // Pix do Mercado Pago aparece na aba pelo pedido do dono; saldo so
  // reflete o que o servidor devolver apos pagamento confirmado.
  async function glorysBuyCall(path, options = {}) {
    if (!serverToken) return { status: 401, data: { ok: false, reason: 'Entre na sua conta para comprar Glorys.' } };
    if ((options.method || 'GET') === 'POST' && buildUpdateManager.isPending())
      return { status: 426, data: { ok: false, code: 'client_outdated', reason: 'Nova versão do jogo disponível. Atualize para comprar Glorys. Nenhum pedido foi gerado.' } };
    try {
      const result = await api(path, options);
      if (Number.isInteger(result.data?.glorys)) applyGlorysBalance(result.data.glorys);
      return result;
    } catch {
      return { status: 0, data: { ok: false, reason: 'Sem conexão com o servidor agora. Nenhum pedido foi gerado.' } };
    }
  }
  window.__WOHG_GLORYS_BUY__ = {
    quote: usdCents => glorysBuyCall('/api/glorys/buy/quote', { method: 'POST', body: JSON.stringify({ usdCents }) }),
    createOrder: (usdCents, idempotencyKey, phone) => glorysBuyCall('/api/glorys/buy/orders', { method: 'POST', body: JSON.stringify({ usdCents, idempotencyKey, phone }) }),
    mine: () => glorysBuyCall('/api/glorys/buy/orders', { method: 'GET' }),
  };
  // Retirada de Glorys: mesma ponte autenticada. O pedido reserva saldo no
  // servidor e o pagamento e manual posterior; aqui so reflete o saldo
  // disponivel que o servidor devolver. Destino completo nunca volta.
  async function glorysWithdrawCall(path, options = {}) {
    if (!serverToken) return { status: 401, data: { ok: false, reason: 'Entre na sua conta para pedir retirada.' } };
    if ((options.method || 'GET') === 'POST' && !path.endsWith('/cancel') && buildUpdateManager.isPending())
      return { status: 426, data: { ok: false, code: 'client_outdated', reason: 'Nova versão do jogo disponível. Atualize para pedir retirada. Nenhum pedido foi gerado.' } };
    try {
      const result = await api(path, options);
      if (Number.isInteger(result.data?.glorys)) applyGlorysBalance(result.data.glorys);
      return result;
    } catch {
      return { status: 0, data: { ok: false, reason: 'Sem conexão com o servidor agora. Nenhum pedido foi gerado.' } };
    }
  }
  window.__WOHG_GLORYS_WITHDRAW__ = {
    createOrder: (glorys, idempotencyKey, destination) => glorysWithdrawCall('/api/glorys/withdrawals', { method: 'POST', body: JSON.stringify({ glorys, idempotencyKey, destination }) }),
    mine: () => glorysWithdrawCall('/api/glorys/withdrawals', { method: 'GET' }),
    cancel: id => glorysWithdrawCall('/api/glorys/withdrawals/' + encodeURIComponent(id) + '/cancel', { method: 'POST', body: '{}' }),
  };
  function createServerListing(escrow, priceGlorys) {
    if (!escrow) { toastSafe('Item ou poções insuficientes, ou item travado.'); return false; }
    if (!Number.isInteger(priceGlorys) || priceGlorys <= 0) { toastSafe('Preço em Glorys inválido. Use número inteiro maior que zero.'); return false; }
    // Beta 4.25: anuncia DIRETO, sem PUT do perfil inteiro antes.
    // O escrow ja saiu da mochila local e o servidor debita a copia
    // dele pelo id (equipamento) ou pelo tipo (pocao: pilha fundida
    // troca de id na normalizacao, id inventado nunca existia la e
    // voltava "Item nao encontrado"). So se o servidor nao achar
    // (item que so existe no cache local) sincroniza e tenta UMA vez
    // com o mesmo requestId, sem duplicar anuncio nem perder item.
    if ([...pendingOps.values()].some(o => o.kind === 'marketCreate')) { restoreEscrow(escrow); toastSafe('Anúncio anterior ainda confirmando. Espera um instante.'); return false; }
    const wanted = escrow.payloadItem || escrow.items[0] || null;
    const sourceType = escrow.sourceType, quantity = escrow.quantity;
    const req = requestId('market');
    const retake = () => {
      if (sourceType === 'potHp' || sourceType === 'potMp') return takePotionEscrow(sourceType, quantity);
      const idx = game?.player?.inventory?.findIndex(i => i && wanted && i.id === wanted.id && !i.locked);
      if (idx >= 0) return takeInventoryEscrow(idx, quantity);
      if (wanted && (wanted.kind === 'potion_hp' || wanted.kind === 'potion_mp'))
        return takePotionEscrow(wanted.kind === 'potion_hp' ? 'potHp' : 'potMp', quantity);
      return null;
    };
    const sendCreate = (escrowNow, retried) => {
      const item = escrowNow.payloadItem || escrowNow.items[0] || null;
      startPendingOp({ requestId: req, kind: 'marketCreate', escrow: escrowNow, timeoutMs: 14000,
        onReject: message => {
          if (retried || !/Item não encontrado|Poções insuficientes/.test(message || '')) return false;
          (async () => {
            toastSafe('Sincronizando com o servidor e tentando de novo...');
            if (game && typeof saveGame === 'function') saveGame(true);
            if (typeof saveChest === 'function') saveChest();
            let resynced = false;
            try { resynced = await syncProfileNow(); } catch { resynced = false; }
            if (!resynced) { toastSafe('Sem confirmação do servidor. Anúncio não enviado, item continua com você.', 5200); renderPanel(true); return; }
            const again = retake();
            if (!again) { toastSafe('Item não está mais disponível para anunciar. Nada foi anunciado.', 5200); renderPanel(true); return; }
            sendCreate(again, true);
          })();
          return true;
        } });
      const sent = sendGuarded({ type: 'marketCreate', requestId: req, sourceType: escrowNow.sourceType,
        quantity: escrowNow.quantity, item, itemId: item?.id || null, slotIndex: game?.player.slotIndex ?? null, priceGlorys }, 'Anúncio não enviado.');
      if (!sent) { finishPendingOp(req); restoreEscrow(escrowNow); renderPanel(true); return false; }
      toastSafe('Anúncio enviado por ' + priceGlorys + ' Glorys. Item reservado até o servidor confirmar.');
      if (game && typeof updateHud === 'function') updateHud();
      renderPanel(true);
      return true;
    };
    return sendCreate(escrow, false);
  }
  window.__WOHG_SELL_CHARACTER__ = function (slotIndex, priceGlorys) {
    if (!isOnline()) { toastSafe('Entre online para anunciar personagem.'); return false; }
    const req = requestId('market-char');
    startPendingOp({ requestId: req, kind: 'marketCreate', timeoutMs: 14000,
      timeoutMessage: 'Servidor não confirmou o anúncio do personagem.' });
    if (!sendGuarded({ type: 'marketCreate', requestId: req, sourceType: 'character', slotIndex, quantity: 1, priceGlorys })) { finishPendingOp(req); return false; }
    toastSafe('Anúncio do personagem enviado. Ele fica travado até vender ou você cancelar.');
    return true;
  };
  function cancelServerListing(listing) {
    if (!listing) return;
    if (isOnline() && !serverMarketKnown && !listing.simulated) {
      requestMarketSync();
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
  function buyNpcPotion(kind, quantity) {
    if (!game || !['potHp', 'potMp'].includes(kind)) return false;
    if ([...pendingOps.values()].some(o => o.kind === 'npcPotion')) return true;
    const req = requestId('npc-potion');
    startPendingOp({ requestId: req, kind: 'npcPotion', timeoutMs: 14000,
      timeoutMessage: 'Servidor não confirmou a poção. Confira saldo e inventário antes de tentar de novo.' });
    if (!sendGuarded({ type: 'npcBuyPotion', requestId: req, kind, quantity, slotIndex: game.player.slotIndex ?? null })) {
      finishPendingOp(req); return false;
    }
    toastSafe('Compra enviada. Glorys só saem com confirmação do servidor.');
    return true;
  }
  if (typeof window !== 'undefined') window.__WOHG_NPC_POTION__ = { buy: buyNpcPotion, prices: { potHp: 3, potMp: 4 } };
  function buyServerListing(listing) {
    if (!game || !listing) return;
    if (listing.simulated) { toastSafe('Player teste simulado não vende no multiplayer real.'); return; }
    if (!listing.serverListing) { toastSafe('Esse anúncio não é real do servidor. Compra online só com anúncio confirmado.'); return; }
    if (listing.mine) { toastSafe('Esse anúncio é seu.'); return; }
    if (isOnline() && !serverMarketKnown) {
      requestMarketSync();
      toastSafe('Sincronizando mercado com o servidor antes de comprar.');
      return;
    }
    // Clique duplo: uma compra pendente por anuncio.
    if ([...pendingOps.values()].some(o => o.kind === 'marketBuy' && o.listingId === listing.id)) return;
    const req = requestId('market-buy');
    startPendingOp({ requestId: req, kind: 'marketBuy', listingId: listing.id, timeoutMs: 14000,
      timeoutMessage: 'Servidor não confirmou a compra. Confira seu saldo e o anúncio antes de tentar de novo.' });
    if (!sendGuarded({ type: 'marketBuy', requestId: req, listingId: listing.id, slotIndex: game.player.slotIndex ?? null })) {
      finishPendingOp(req); return;
    }
    toastSafe('Compra enviada. Glorys só saem com confirmação do servidor.');
    renderPanel();
  }
  // Vendeu ou morreu o Espadachim: classe saiu da conta (Marcelo
  // 2026-12-21). Espelho de sessao e perfil local perdem a liberacao;
  // personagem existente continua jogavel.
  function applyDualbladeRevoked(msg) {
    if (msg.profile) applyAuthoritativeProfile(msg.profile, { authoritative: true });
    try { const store = loadAuthStore(); const me = currentAuthUser();
      if (me && store.users[me.login.toLowerCase()]) { store.users[me.login.toLowerCase()].exclusiveDualblade = false; saveAuthStore(store); } } catch {}
    try { if (game && game.account) { game.account.dualbladeUnlocked = false; game.account.exclusiveDualblade = false; } } catch {}
  }
  function applyMarketSold(msg) {
    const soldSeq = marketSeqOfMsg(msg);
    if (soldSeq !== null && soldSeq > marketSeqSeen) marketSeqSeen = soldSeq;
    const rewardId = msg.listingId ? 'market-sold:' + msg.listingId + ':' + (msg.requestId || 'seller') : null;
    if (rewardId && rewardAlreadyApplied(rewardId)) return;
    const op = findPendingOp(o => (msg.requestId && o.requestId === msg.requestId) ||
      (msg.listingId && o.listingId === msg.listingId && o.kind === 'marketBuy'));
    if (op) finishPendingOp(op.requestId);
    if (msg.lootGuardId) recordLootAck(msg.lootGuardId);
    applyGlorysBalance(msg.glorys);
    if (msg.dualbladeRevoked) applyDualbladeRevoked(msg);
    if (msg.listingId) {
      marketListings = marketListings.filter(l => l.id !== msg.listingId);
      if (game && game.market) {
        game.market.listings = (game.market.listings || []).filter(l => l.id !== msg.listingId);
        if (serverGlorys !== null) game.market.glorys = serverGlorys;
        if (typeof originalSaveMarketData === 'function') originalSaveMarketData(game.market);
        else saveMarketData(game.market);
      }
    }
    // Item e saldo autoritativos chegam no profileSaved/marketState do
    // servidor; nao entregar bundle local por cima para nao duplicar.
    if (msg.received) toastSafe('Compra confirmada: ' + msg.priceGlorys + ' Glorys. Saldo: ' + msg.glorys + ' Glorys.', 5200);
    else toastSafe('Seu item vendeu por ' + msg.priceGlorys + ' Glorys. Taxa ' + msg.feeGlorys + ', você recebeu ' + msg.sellerNetGlorys + ' Glorys.' + (msg.dualbladeRevoked ? ' A classe Espadachim saiu da sua conta: criar outro Espadachim do zero exige novo Juramento.' : ''), 7000);
    if (typeof sfx === 'function') sfx('trade');
    requestMarketSync();
    if (game && typeof renderService === 'function' && game.serviceId === 'vendor' &&
        !document.getElementById('servicePanel')?.classList.contains('hidden')) renderService('vendor');
    renderPanel(true);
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
    if (game) { game.duelSlowUntil = 0; game.webSlowUntil = 0; }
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
      (game ? game.player.inventory.map(i => i.id + (i.count || 1)).join('|') : '');
    const duelSig = activeDuel ? activeDuel.duelId + Math.round(activeDuel.myHp) + Math.round(activeDuel.opponentHp) : (pendingDuelOut?.targetId || '');
    const bossSig = bossChest ? bossChest.chestId + bossChest.claimed + bossChest.eligible : (bossContribution ? Math.round(bossContribution.partyPct) : '');
    return [myId, connectionStatus, panelOpen, online, serverOnlineCount, partySig, guildSig, marketSig, duelSig, bossSig, syncStatus, pendingOps.size].join('#');
  }
  function preservePanelFields() {
    const saved = {};
    panel.querySelectorAll('input,select').forEach(el => { if (el.id) saved[el.id] = el.value; });
    return { saved, focusId: panel.contains(document.activeElement) ? (document.activeElement?.id || null) : null,
      scrollTop: panel.scrollTop,
      start: document.activeElement?.selectionStart, end: document.activeElement?.selectionEnd };
  }
  function restorePanelFields(state) {
    panel.querySelectorAll('input,select').forEach(el => {
      if (el.id && state.saved[el.id] !== undefined && el.value !== state.saved[el.id]) el.value = state.saved[el.id];
    });
    if (Number.isFinite(state.scrollTop)) panel.scrollTop = state.scrollTop;
    if (state.focusId && panel.contains(document.getElementById(state.focusId))) {
      const el = document.getElementById(state.focusId); el.focus();
      try { el.setSelectionRange(state.start, state.end); } catch {}
    }
  }


  // Inspecionar outro personagem (Marcelo 2026-12-19): so o palco do
  // print, personagem no centro, equipamentos ao redor e nome com
  // nivel embaixo. Sem classe, guild, status, mochila ou pocoes.
  // Clique curto no jogador no mundo, ou no nome na PT/Amigos.
  const INSPECT_SLOTS=['weapon','offhand','helmet','armor','gloves','boots','amulet','earring','ring','bracelet'];
  const INSPECT_GHOST={weapon:'sword',offhand:'shield',helmet:'helmet',armor:'armor',gloves:'gloves',boots:'boots',amulet:'amulet',earring:'earring',ring:'ring',bracelet:'bracelet'};
  function inspectTile(item,slot){
    if(!item)return emptyTileHtml({ghostType:INSPECT_GHOST[slot]||'bag',className:'dollSlot pos-'+slot});
    return itemTileHtml(item,{source:'inspect',slot,id:'inspect',noDrag:true,className:'dollSlot pos-'+slot});
  }
  function renderInspect(){
    if(!inspectState||!game){inspectPanel.style.display='none';return;}
    const d=inspectState.data;
    inspectPanel.style.display='block';
    const closeBtn='<button class="mpInspectClose" id="mpInspectClose" aria-label="Fechar">×</button>';
    if(!d){
      inspectPanel.innerHTML='<div class="mpInspectLoading">Buscando...</div>'+closeBtn;
    }else{
      const visualWorn=d.equipment?.visual||null;
      const orbWorn=visualWorn&&typeof alphaOrbOf==='function'?alphaOrbOf(visualWorn):null;
      const visualWear=visualWorn&&!orbWorn&&typeof visualTypeOf==='function'?'<span class="dollVisualWear '+(visualTypeOf(visualWorn)==='crown'?'crown':'guardianMantle')+'" style="background-image:url(\''+(visualTypeOf(visualWorn)==='crown'?'assets/visual-crown.webp?v=e32b21c6f6652d86':'assets/visual-guardian-mantle.webp?v=c4955e7e6808b1ae')+'\')"></span>':'';
      const sprite=visualWear+(visualWorn&&typeof visualTypeOf==='function'&&visualTypeOf(visualWorn)==='guardianMantle'&&typeof waterRingsHtml==='function'?waterRingsHtml():'')+(orbWorn&&typeof alphaOrbsHtml==='function'?alphaOrbsHtml(orbWorn):'')+(typeof classSpriteHtml==='function'?classSpriteHtml(d.classId,'doll'):'');
      const equip=INSPECT_SLOTS.map(slot=>inspectTile(d.equipment?.[slot]||null,slot)).join('');
      inspectPanel.innerHTML=
        '<div class="dollStage" aria-label="Equipamentos do personagem">'+
        '<div class="dollPedestal"></div>'+
        '<div class="dollFigure">'+sprite+'</div>'+equip+
        '<div class="dollName">'+esc(d.name)+' • Lv. '+esc(d.level)+'</div></div>'+closeBtn;
    }
    const close=document.getElementById('mpInspectClose');if(close)close.onclick=()=>closeInspect();
  }
  function closeInspect(message){
    inspectState=null;inspectPanel.style.display='none';inspectPanel.innerHTML='';
    if(typeof hideItemTooltip==='function')hideItemTooltip(true);
    if(message)toastSafe(message,4200);
  }
  function requestInspect(ref,refresh=false,label=''){
    if(!game||!myId){toastSafe('Entre no mundo para ver os itens de outro personagem.');return false;}
    if(!refresh||!inspectState)inspectState={ref,label:label||inspectState?.label||'',data:refresh?inspectState?.data:null,loading:true,sig:inspectState?.sig||''};
    else{inspectState.ref=ref;inspectState.loading=true;}
    renderInspect();
    return sendGuarded({type:'inspectPlayer',requestId:requestId('inspect'),refresh:!!refresh,...ref});
  }
  function applyInspectMessage(msg){
    if(!inspectState)return;
    if(!msg.ok){closeInspect(msg.message||'Não deu para ver os itens desse personagem.');return;}
    const d=msg.inspect||null;if(!d){closeInspect('Não deu para ver os itens desse personagem.');return;}
    const sig=JSON.stringify([d.name,d.classId,d.level,d.equipment]);
    inspectState.loading=false;inspectState.label=d.name;
    if(sig===inspectState.sig&&inspectState.data)return; // refresh igual nao mexe scroll/tooltip
    inspectState.data=d;inspectState.sig=sig;renderInspect();
  }
  setInterval(()=>{
    if(!inspectState)return;
    if(!game||!myId){closeInspect();return;}
    if(inspectState.data&&!inspectState.loading)requestInspect(inspectState.ref,true,inspectState.label);
  },2500);
  document.addEventListener('keydown',e=>{
    if(e.key==='Escape'&&inspectState){e.preventDefault();e.stopPropagation();closeInspect();}
  },true);
  // Clique curto no jogador no mundo. Nao bloqueia o pointerdown: segurar
  // segue atacando/mirando e arrastar cancela a inspecao.
  let inspectClickCandidate=null;
  function remoteAtClientPoint(clientX,clientY){
    if(!game)return null;
    const wx=clientX/CAMERA_ZOOM+game.camera.x,wy=clientY/CAMERA_ZOOM+game.camera.y;
    let best=null,bestScore=Infinity;
    for(const p of remotes.values()){
      if(p.ghost)continue;
      const dx=(wx-p.x)/50,dy=(wy-(p.y-20))/68,score=dx*dx+dy*dy;
      if(score<=1&&score<bestScore){best=p;bestScore=score;}
    }
    return best;
  }
  canvas.addEventListener('pointerdown',e=>{
    inspectClickCandidate=null;
    if(e.button!==0||e.altKey||e.ctrlKey||e.metaKey||!game||game.paused||painelAberto())return;
    if(e.pointerType==='touch'&&e.clientX<innerWidth*.45)return; // lado do joystick
    const target=remoteAtClientPoint(e.clientX,e.clientY);
    if(target)inspectClickCandidate={id:target.id,name:target.name,pointerId:e.pointerId,x:e.clientX,y:e.clientY,at:Date.now()};
  },true);
  addEventListener('pointerup',e=>{
    const c=inspectClickCandidate;inspectClickCandidate=null;
    if(!c||e.pointerId!==c.pointerId||e.button!==0)return;
    if(Date.now()-c.at>400||Math.hypot(e.clientX-c.x,e.clientY-c.y)>9)return; // segurou ou arrastou: era combate/mira
    const target=remoteAtClientPoint(e.clientX,e.clientY);
    if(target&&target.id===c.id)requestInspect({targetId:c.id},false,c.name);
  },true);
  addEventListener('pointercancel',()=>{inspectClickCandidate=null;},true);
  let inspectHoverAt=0;
  canvas.addEventListener('pointermove',e=>{
    if(e.pointerType!=='mouse'||!game||game.paused||painelAberto())return;
    const now=Date.now();if(now-inspectHoverAt<90)return;inspectHoverAt=now;
    canvas.style.cursor=remoteAtClientPoint(e.clientX,e.clientY)?'pointer':'';
  },{passive:true});

  function renderSocial() {
    if (!socialTab || !game) { socialPanel.style.display='none'; return; }
    socialPanel.style.display='block';
    const close='<button id="mpSocialClose" aria-label="Fechar">×</button>';
    let html='';
    if (socialTab==='friends') {
      html='<div class="mpRow"><h3>Amigos</h3>'+close+'</div>'+
        '<div class="mpCard"><div class="mpSmall">Seu código de amigo</div><div class="mpRow"><span class="mpFriendCode">'+esc(friendsState.code||'-------')+'</span><button id="mpCopyCode">Copiar</button></div>'+
        '</div>'+
        '<div class="mpRow"><input id="mpFriendCode" inputmode="numeric" maxlength="7" placeholder="Código de 7 dígitos" aria-label="Código de amigo de 7 dígitos"><button id="mpAddFriend">Adicionar</button></div>';
      if (!friendsState.friends?.length) html+='<div class="mpCard">Nenhum amigo ainda.</div>';
      for (const f of friendsState.friends||[]) html+='<div class="mpCard"><div class="mpRow"><span>'+(f.online?'🟢':'⚪')+' <button class="mpInspectName" data-inspect-friend="'+esc(f.code)+'" data-inspect-label="'+esc(f.name)+'" title="Ver itens de '+esc(f.name)+'"><b>'+esc(f.name)+'</b></button> • Nv '+esc(f.level)+'</span><span>'+
        (f.online&&!f.sameParty?'<button data-friend-pt="'+esc(f.playerId)+'">PT</button> ':'')+'<button data-friend-remove="'+esc(f.code)+'">Remover</button></span></div></div>';
    } else {
      const members=party?.members||[];
      html='<div class="mpRow"><h3>PT '+(party?members.length+'/10':'0/10')+'</h3>'+close+'</div>';
      if (party) {
        for (const m of members) html+='<div class="mpCard"><div class="mpRow"><span>'+(m.id===party.leaderId?'👑 ':'')+(m.id===myId?'<b>'+esc(m.name)+'</b>':'<button class="mpInspectName" data-inspect-player="'+esc(m.id)+'" data-inspect-label="'+esc(m.name)+'" title="Ver itens de '+esc(m.name)+'"><b>'+esc(m.name)+'</b></button>')+' • Nv '+esc(m.level??'?')+'</span><span>'+hpText(m)+'</span></div>'+hpBar(m.hp,m.maxHp)+'</div>';
        html+='<button id="mpLeaveParty">Sair da PT</button>';
      } else html+='<div class="mpCard">Você não está em uma PT.</div>';
      const onlineFriends=(friendsState.friends||[]).filter(f=>f.online&&!f.sameParty);
      if (onlineFriends.length) { html+='<h3 style="font-size:14px;margin-top:10px">Amigos online</h3>';
        for (const f of onlineFriends) html+='<div class="mpRow"><span>🟢 <button class="mpInspectName" data-inspect-friend="'+esc(f.code)+'" data-inspect-label="'+esc(f.name)+'" title="Ver itens de '+esc(f.name)+'">'+esc(f.name)+'</button></span><button data-friend-pt="'+esc(f.playerId)+'">Convidar</button></div>'; }
      const friendIds=new Set((friendsState.friends||[]).filter(f=>f.online).map(f=>f.playerId));
      const partyIds=new Set(members.map(x=>x.id));
      const others=[...remotes.values()].filter(p=>!p.ghost&&!friendIds.has(p.id)&&!partyIds.has(p.id));
      if (others.length) { html+='<h3 style="font-size:14px;margin-top:10px">Online perto de você</h3>';
        for (const p of others) html+='<div class="mpRow"><span><button class="mpInspectName" data-inspect-player="'+esc(p.id)+'" data-inspect-label="'+esc(p.name)+'" title="Ver itens de '+esc(p.name)+'">'+esc(p.name)+'</button> • Nv '+esc(p.level??'?')+'</span><button data-friend-pt="'+esc(p.id)+'">Convidar</button></div>'; }
    }
    const prevCode=document.getElementById('mpFriendCode')?.value||'';
    socialPanel.innerHTML=html;
    const codeInput=document.getElementById('mpFriendCode'); if(codeInput)codeInput.value=prevCode;
    document.getElementById('mpSocialClose').onclick=()=>{socialTab=null;renderSocial();};
    const copy=document.getElementById('mpCopyCode'); if(copy)copy.onclick=()=>{navigator.clipboard?.writeText(friendsState.code||'');toastSafe('Código copiado: '+(friendsState.code||''));};
    const add=document.getElementById('mpAddFriend');
    const doAdd=()=>{const code=(document.getElementById('mpFriendCode')?.value||'').replace(/\D/g,'');
      if(code.length!==7)return toastSafe('Código de amigo precisa ter 7 dígitos.');
      sendGuarded({type:'friendAdd',code});};
    if(add)add.onclick=doAdd;
    if(codeInput)codeInput.onkeydown=e=>{if(e.key==='Enter')doAdd();e.stopPropagation();};
    socialPanel.querySelectorAll('[data-friend-remove]').forEach(b=>b.onclick=()=>sendGuarded({type:'friendRemove',code:b.dataset.friendRemove}));
    socialPanel.querySelectorAll('[data-friend-pt]').forEach(b=>b.onclick=()=>sendGuarded({type:'partyInvite',targetId:b.dataset.friendPt}));
    socialPanel.querySelectorAll('[data-inspect-player]').forEach(b=>b.onclick=()=>requestInspect({targetId:b.dataset.inspectPlayer},false,b.dataset.inspectLabel||''));
    socialPanel.querySelectorAll('[data-inspect-friend]').forEach(b=>b.onclick=()=>requestInspect({friendCode:b.dataset.inspectFriend},false,b.dataset.inspectLabel||''));
    const leave=document.getElementById('mpLeaveParty'); if(leave)leave.onclick=()=>sendGuarded({type:'partyLeave'});
  }
  function toggleSocial(tab){socialTab=socialTab===tab?null:tab;if(socialTab)sendGuarded({type:'friendsSync'});renderSocial();}
  window.toggleSocialTab=toggleSocial;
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
    // Marcelo 2026-12-16: painel online so com a contagem, sem party/
    // guild/duelo/vendedor aqui (isso fica nos NPCs e nas telas proprias).
    panel.style.width = 'auto';
    panel.innerHTML = '<div class="mpOnlineCount" role="status" aria-label="Jogadores online">👥 ' +
      onlineCountLabel() + ' online</div>' +
      (!myId ? '<div class="mpPartyCompact">Reconectando...</div>' : '');
    restorePanelFields(fields);
    return;
    const online = [...remotes.values()];
    if (!panelOpen) {
      const countAria = serverOnlineCount === null
        ? 'Jogadores online: reconectando. Abrir painel de online, party, guild, vendedor e duelo'
        : 'Jogadores online: ' + onlineCountLabel() + '. Abrir painel de online, party, guild, vendedor e duelo';
      let compact = '<button id="mpToggle" aria-expanded="false" aria-label="' + countAria + '" title="Online, party, guild, vendedor e duelo">👥 ' + onlineCountLabel() + ' online</button>';
      if (!myId) compact += '<div class="mpPartyCompact">Reconectando...</div>';
      if (activeDuel) compact += '<div class="mpPartyCompact">⚔️ Duelo: ' + esc(activeDuel.opponentName) + '<br>' +
        Math.max(0, Math.round(activeDuel.myHp)) + ' x ' + Math.max(0, Math.round(activeDuel.opponentHp)) + '</div>';
      if (party) {
        compact += '<div class="mpPartyCompact">';
        for (const m of party.members) {
          compact += '<div class="mpRow"><span>' + (m.id === party.leaderId ? '👑 ' : '') + esc(m.name) +
            (m.contributionPct !== undefined ? ' <span class="mpSmall">Boss ' + num(m.contributionPct).toFixed(1) + '%</span>' : '') +
            '</span><span>' + hpText(m) + '</span></div>' + hpBar(m.hp, m.maxHp);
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
    let html = '<div class="mpRow"><h3>🌐 Online (' + (serverOnlineCount === null ? 'reconectando' : onlineCountLabel()) + ')</h3><button id="mpToggle" aria-expanded="true" aria-label="Recolher painel de jogadores online" title="Recolher">–</button></div>' +
      '<div class="mpSmall">💾 ' + esc(syncStatus) + '<br>Conexão: ' + esc(connectionStatus) +
      (serverGuildKnown || serverMarketKnown ? '<br>Sistemas do servidor: ' + [serverGuildKnown ? 'guild' : '', serverMarketKnown ? 'vendedor' : '', capabilities.has('duel') ? 'duelo' : ''].filter(Boolean).join(', ') : '<br>Guild/vendedor reais aguardam resposta do servidor.') + '</div>';
    if (!myId) html += '<div class="mpCard">Reconectando ao servidor. O jogo não trava; ações reais ficam aguardando confirmação.</div>';
    if (!online.some(p => !p.ghost)) html += '<div class="mpRow"><span>Só você online.</span></div>';
    for (const p of online) {
      html += '<div class="mpCard"><div class="mpRow"><span><b>' + esc(p.name) + '</b> • Nv ' + esc(p.level ?? '?') + (p.ghost ? ' • desconectado em combate (vulnerável)' : '') +
        (p.guildName ? '<br><span class="mpSmall">🛡️ ' + esc(p.guildName) + '</span>' : '') + '</span><span>' + hpText(p) + '</span></div>' + hpBar(p.hp, p.maxHp) +
        (p.ghost ? '' :
        '<div class="mpBtns"><button data-party-invite="' + esc(p.id) + '">Party</button>' +
        '<button data-duel-invite="' + esc(p.id) + '" data-name="' + esc(p.name) + '">Duelo</button>' +
        (g && perms.invite ? '<button data-guild-invite="' + esc(p.id) + '" data-name="' + esc(p.name) + '">Guild</button>' : '') +
        '</div>') + '</div>';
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

    const glorys = serverGlorys ?? (game.market && Number.isInteger(game.market.glorys) ? game.market.glorys : 0);
    html += '<h4>🏪 Vendedor</h4><div class="mpSmall">Vendas entre jogadores em Glorys. Taxa de 5% do vendedor, mínimo de 1 Glory. Seu saldo: <b>' + glorys + ' Glorys</b>.</div>';
    const listings = currentListings();
    if (!serverMarketKnown) html += '<div class="mpSmall">Aguardando anúncios do servidor. Anúncios locais antigos não são tratados como reais.</div><button id="mpSyncMarket">Sincronizar vendedor</button>';
    if (!listings.length) html += '<div class="mpSmall">Nenhum anúncio real agora.</div>';
    for (const listing of listings) {
      const fee = marketFeeGlorysMp(listing.priceGlorys), net = listing.priceGlorys - fee;
      html += '<div class="mpCard"><b>' + esc(itemLabel(listing.item, listing.quantity)) + '</b>' +
        '<div class="mpSmall">Quantidade: ' + (listing.quantity || listing.item.count || 1) + ' • Preço: ' + listing.priceGlorys + ' Glorys • taxa do vendedor ' + fee + ' (5%, mínimo de 1) • vendedor recebe ' + net + '</div>' +
        (listing.mine
          ? '<button data-market-cancel="' + esc(listing.id) + '">Cancelar anúncio</button>'
          : '<button data-market-buy="' + esc(listing.id) + '"' + (glorys >= listing.priceGlorys ? '' : ' disabled') + '>' +
            (glorys >= listing.priceGlorys ? 'Comprar por ' + listing.priceGlorys + ' Glorys' : 'Saldo insuficiente') + '</button>') +
        '</div>';
    }
    html += '<div class="mpForm"><b style="font-size:13px">Anunciar item da mochila</b>' +
      '<select id="mpMarketItem">' + game.player.inventory.map((item, i) =>
        '<option value="' + i + '"' + (item.locked ? ' disabled' : '') + '>' + esc(itemLabel(item)) + (item.locked ? ' (travado)' : '') + '</option>').join('') + '</select>' +
      '<div class="mpRow"><label>Qtd <input id="mpMarketQty" type="number" min="1" max="100" value="1" style="width:58px"></label>' +
      '<label>Preço em Glorys <input id="mpMarketPrice" type="number" min="1" step="1" value="100" style="width:92px"></label></div>' +
      '<button id="mpCreateListing"' + (game.player.inventory.length ? '' : ' disabled') + '>Anunciar venda</button>' +
      '<div class="mpRow"><span>🧪 Poção HP na mochila: ' + bagPotionQty('potHp') + '</span><button id="mpCreatePotHp"' + (bagPotionQty('potHp') ? '' : ' disabled') + '>Anunciar 1</button></div>' +
      '<div class="mpRow"><span>🔵 Poção Mana na mochila: ' + bagPotionQty('potMp') + '</span><button id="mpCreatePotMp"' + (bagPotionQty('potMp') ? '' : ' disabled') + '>Anunciar 1</button></div>' +
      '<div class="mpSmall" id="mpMarketPreview" role="status"></div>' +
      '<div class="mpSmall">Poções usam o preço em Glorys acima. Você escolhe o preço; taxa de 5% (mínimo de 1 Glory) sai do vendedor.</div></div>';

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
    if (syncMarketBtn) syncMarketBtn.onclick = () => requestMarketSync();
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
    panel.querySelectorAll('[data-market-buy]').forEach(b => b.onclick = () => {
      const listing = currentListings().find(l => l.id === b.dataset.marketBuy);
      if (!listing) return;
      const fee = marketFeeGlorysMp(listing.priceGlorys);
      const balance = serverGlorys ?? (game.market && Number.isInteger(game.market.glorys) ? game.market.glorys : 0);
      const confirmBuy = () => buyServerListing(listing);
      if (typeof uxConfirm === 'function') uxConfirm('Comprar item?', itemLabel(listing.item, listing.quantity) + ' (quantidade ' + (listing.quantity || listing.item.count || 1) + ') por ' + listing.priceGlorys + ' Glorys. Taxa de 5% do vendedor (mínimo de 1 Glory): ' + fee + ' Glorys. Vendedor recebe ' + (listing.priceGlorys - fee) + ' Glorys. Seu saldo: ' + balance + ' Glorys, depois da compra: ' + (balance - listing.priceGlorys) + ' Glorys.', 'Comprar', confirmBuy);
      else confirmBuy();
    });
    const readPrice = () => Number(document.getElementById('mpMarketPrice').value);
    const updateSuggestedPrice = () => {
      if (mpMarketPriceTouched) return;
      const priceInput = document.getElementById('mpMarketPrice');
      const itemIndex = Math.floor(num(document.getElementById('mpMarketItem')?.value, -1));
      const item = game.player.inventory[itemIndex];
      const qty = Math.max(1, Math.floor(num(document.getElementById('mpMarketQty')?.value, 1)));
      if (priceInput && item && typeof tradeValueEstimate === 'function')
        priceInput.value = Math.max(1, tradeValueEstimate(item, qty));
    };
    const updatePreview = () => {
      const el = document.getElementById('mpMarketPreview'); if (!el) return;
      const qty = Math.floor(num(document.getElementById('mpMarketQty')?.value, 1));
      el.textContent = typeof marketFeePreviewText === 'function'
        ? marketFeePreviewText(readPrice(), qty)
        : '';
    };
    updateSuggestedPrice();
    updatePreview();
    const priceInputEl = document.getElementById('mpMarketPrice');
    if (priceInputEl) priceInputEl.oninput = () => { mpMarketPriceTouched = true; updatePreview(); };
    const qtyInputEl = document.getElementById('mpMarketQty');
    if (qtyInputEl) qtyInputEl.oninput = () => { updateSuggestedPrice(); updatePreview(); };
    const itemSelectEl = document.getElementById('mpMarketItem');
    if (itemSelectEl) itemSelectEl.onchange = () => { mpMarketPriceTouched = false; updateSuggestedPrice(); updatePreview(); };
    const confirmCreate = (label, qty, run) => {
      if (typeof confirmMarketCreate === 'function' && confirmMarketCreate(label, qty, readPrice(), run)) return;
      toastSafe('Preço em Glorys inválido. Use número inteiro maior que zero, e quantidade de 1 a 100.');
    };
    const createListingBtn = document.getElementById('mpCreateListing');
    if (createListingBtn) createListingBtn.onclick = () => {
      const index = Math.floor(num(document.getElementById('mpMarketItem').value, -1));
      const qty = Math.floor(num(document.getElementById('mpMarketQty').value, 1));
      const item = game.player.inventory[index];
      if (!item) { toastSafe('Item ou poções insuficientes, ou item travado.'); return; }
      confirmCreate(itemLabel(item, qty).replace(/^\d+x /, ''), qty, () => {
        const escrow = takeInventoryEscrow(index, qty);
        if (!createServerListing(escrow, readPrice()) && escrow) restoreEscrow(escrow);
        renderPanel(true);
      });
    };
    const createPotHpBtn = document.getElementById('mpCreatePotHp');
    if (createPotHpBtn) createPotHpBtn.onclick = () => {
      confirmCreate('Poção de HP', 1, () => {
        const escrow = takePotionEscrow('potHp', 1);
        if (!createServerListing(escrow, readPrice()) && escrow) restoreEscrow(escrow);
        renderPanel(true);
      });
    };
    const createPotMpBtn = document.getElementById('mpCreatePotMp');
    if (createPotMpBtn) createPotMpBtn.onclick = () => {
      confirmCreate('Poção de Mana', 1, () => {
        const escrow = takePotionEscrow('potMp', 1);
        if (!createServerListing(escrow, readPrice()) && escrow) restoreEscrow(escrow);
        renderPanel(true);
      });
    };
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
  // Transferencia de item p/ aliado da PT atual: qualquer item, sem
  // regra de origem (Marcelo 2026-12-19). Venda segue normal tambem.
  function partyItemSend(item) {
    if (!item) return;
    if (!party) return toastSafe('Entre numa PT para transferir item.');
    if (item.locked) return toastSafe('Item travado. Destrave para transferir.');
    const members = (party.members || []).filter(m => m.id !== myId);
    if (!members.length) return toastSafe('Nenhum aliado na PT agora.');
    const qty = item.stackable ? (item.count || 1) : 1;
    const label = esc(item.name) + (qty > 1 ? ' x' + qty : '');
    showPrompt('<b>Transferir p/ aliado da PT</b><br>' + label + '<br><span class="mpSmall">Não é troca: vai para quem você escolher, se a pessoa aceitar.</span>',
      [...members.map(m => ({ label: m.name, run: () => showPrompt(
        '<b>Confirmar transferência</b><br>' + label + ' para <b>' + esc(m.name) + '</b>?<br><span class="mpSmall">A pessoa confirma e precisa de espaço na mochila.</span>',
        [{ label: 'Transferir', run: () => sendGuarded({ type: 'partyItemSend', requestId: requestId('ptitem'), itemId: item.id, targetId: m.id }) },
         { label: 'Cancelar' }]) })),
       { label: 'Cancelar' }]);
  }
  window.partyItemSend = partyItemSend;
  function showPartyItemOffer(msg) {
    const qty = msg.quantity || 1;
    showPrompt('<b>Transferência de item</b><br><b>' + esc(msg.fromName) + '</b> quer te enviar ' + esc(msg.itemLabel) + (qty > 1 ? ' x' + qty : '') + '.<br><span class="mpSmall">Precisa de espaço na mochila.</span>',
      [{ label: 'Aceitar', run: () => sendGuarded({ type: 'partyItemRespond', offerId: msg.offerId, accept: true }) },
       { label: 'Recusar', run: () => sendGuarded({ type: 'partyItemRespond', offerId: msg.offerId, accept: false }) }]);
  }
  const SESSION_TEXTS = {
    'same-account': 'Você foi desconectado porque esta conta entrou em outro lugar. Só uma sessão pode ficar aberta por conta.',
    // Legado da regra por rede desativada: nunca mostrar aviso de rede.
    'same-network': 'Sessão encerrada. Entre de novo para continuar.',
    'same-ip': 'Sessão encerrada. Entre de novo para continuar.',
    'session-expired': 'Sua sessão expirou. Entre de novo para continuar.',
    'session-ended': 'Sessão encerrada. Entre de novo para continuar.',
    'auth-required': 'Conta não autenticada no servidor. Entre de novo para continuar.',
  };
  // Beta 4.36: sessao unica manual explicita. O botao e a unica via
  // que manda takeoverConfirmed; nenhum caminho automatico
  // (foreground, online, watchdog, retry, start-game) o arma.
  function showTakeoverButton() {
    if (!game || authFailed || document.getElementById('mpTakeover')) return;
    const box = document.createElement('div');
    box.id = 'mpTakeover'; box.setAttribute('role', 'status');
    box.style.cssText = 'position:fixed;left:50%;bottom:22px;transform:translateX(-50%);z-index:9997;width:min(420px,92vw);color:#fff7d6;background:rgba(42,25,11,.97);border:2px solid #c9a45c;border-radius:14px;padding:14px 16px;font-family:Georgia,serif;text-align:center;box-shadow:0 12px 32px rgba(0,0,0,.55)';
    box.innerHTML = '<b>Esta conta já está em jogo</b><br><span style="font-size:13px;line-height:1.4;display:block;margin-top:6px">Outra aba ou aparelho está jogando agora. Esta tela volta sozinha se lá fechar.</span>'
      + '<button id="mpTakeoverBtn" style="margin-top:12px;background:linear-gradient(180deg,#b97f35,#7c4d1c);color:#fff7d6;border:1px solid #ffd978;border-radius:10px;padding:11px 22px;min-height:46px;cursor:pointer;font-family:Georgia,serif;font-weight:700">Jogar aqui</button>'
      + '<button id="mpTakeoverClose" style="margin:12px 0 0 8px;background:transparent;color:#fff7d6;border:1px solid #c9a45c;border-radius:10px;padding:11px 16px;min-height:46px;cursor:pointer;font-family:Georgia,serif">Esperar</button>';
    document.body.appendChild(box);
    box.querySelector('#mpTakeoverClose').onclick = () => box.remove();
    box.querySelector('#mpTakeoverBtn').onclick = () => {
      box.remove();
      takeoverConfirmedNext = true; silentSuperseded = false; silentRetryCount = 0; silentRetryStartedAt = 0;
      clearTimeout(reconnectTimer); joinedFor = null;
      if (ws && (ws.readyState === 0 || ws.readyState === 1)) {
        const old = ws; lastCloseIntent = { code: 4000, reason: 'manual-takeover', at: Date.now(), socket: old };
        try { old.close(4000, 'manual-takeover'); } catch {}
        ws = null;
      }
      setTimeout(() => connect('manual-takeover'), 120);
    };
  }
  function showSessionReplaced(message, reasonCode) {
    if (deletingOwnAccount) return; // exclusao pedida pela pessoa: sem modal de sessao
    // Texto do servidor antigo com jargao nao vaza p/ tela: vale o
    // texto por reasonCode (rede/conta, sem termo tecnico).
    const text = SESSION_TEXTS[reasonCode] || (message && !/\bIP\b/.test(message) ? message : SESSION_TEXTS['same-account']);
    intentionalClose = true; authFailed = true; sessionReplacedFlag = true; activeDuel = null; pendingDuelOut = null;
    ownerLease = null; ownerLeaseToken = null; takeoverConfirmedNext = false;
    document.getElementById('mpTakeover')?.remove();
    clearTimeout(reconnectTimer);
    clearRememberedSessionIfMatches(serverToken);
    serverToken = null;
    connectionStatus = 'sessão encerrada';
    syncStatus = text;
    // Caixa persistente (sem sumir sozinha): so sai pelo botao, que
    // volta p/ a tela de entrada.
    document.getElementById('mpSessionReplaced')?.remove();
    document.getElementById('mpInvite')?.remove();
    const box = document.createElement('div');
    box.id = 'mpSessionReplaced';
    box.setAttribute('role', 'alertdialog');
    box.setAttribute('aria-live', 'assertive');
    box.dataset.reasonCode = reasonCode || 'same-account';
    box.style.cssText = 'position:fixed;left:50%;top:50%;transform:translate(-50%,-50%);z-index:9998;width:min(440px,92vw);color:#fff7d6;background:linear-gradient(180deg,rgba(88,52,20,.98),rgba(42,25,11,.98));border:2px solid #ffd978;border-radius:16px;padding:20px 22px;font-family:Georgia,serif;box-shadow:0 18px 44px rgba(0,0,0,.68);text-align:center';
    box.innerHTML = '<b style="font-size:19px">Sessão encerrada</b><br><span style="font-size:14px;line-height:1.45;display:block;margin-top:8px">' + esc(text) + '</span>'
      + '<button id="mpSessionBack" style="margin-top:16px;background:linear-gradient(180deg,#b97f35,#7c4d1c);color:#fff7d6;border:1px solid #ffd978;border-radius:10px;padding:11px 22px;min-height:46px;cursor:pointer;font-family:Georgia,serif;font-weight:700">Voltar para a entrada</button>';
    document.body.appendChild(box);
    const back = box.querySelector('#mpSessionBack');
    if (back) { back.focus(); back.onclick = () => {
      box.remove();
      if (typeof logoutToTitle === 'function') logoutToTitle();
      else if (typeof buildClassChoices === 'function') buildClassChoices();
    }; }
    renderPanel(true);
    try { ws?.close(); } catch {}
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
  const painelAberto = () => typeof anyPanelOpen === 'function' && anyPanelOpen();
  function moveVector() {
    // Painel aberto bloqueia o input manual local (WASD/toque nao
    // andam atras do menu), mas NAO pausa o automatico no servidor
    // (Beta 4.14): heartbeat dx=0 e a caca continua la.
    if (game && (game.paused || painelAberto())) return { x: 0, y: 0 }; // painel aberto: heartbeat zerado, automatico segue no servidor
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
    if (Number.isFinite(+msg.mana) && msg.mana !== undefined) {
      const maxMana = Number.isFinite(+msg.maxMana) && +msg.maxMana > 0 ? +msg.maxMana : derived(p).maxMana;
      p.mana = clampNum(+msg.mana, 0, maxMana);
    }
    if (msg.buffs) applyBuffSync(msg);
    if (Array.isArray(msg.potionStacks)) reconcilePotionStacks(msg.potionStacks);
    delete p.potHp; delete p.potMp;
    if (msg.potionKind === 'potHp' || msg.potionKind === 'potMp') {
      const cdKey = msg.potionKind === 'potHp' ? 'potHpCd' : 'potMpCd';
      game[cdKey] = msg.potionRejected ? Math.max(0, (+msg.potionCdRemainingMs || 0) / 1000) : Math.max(game[cdKey] || 0, msg.potionKind === 'potHp' ? 2 : 10);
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
    if (msg.dodged && typeof addText === 'function') addText(p.x, p.y - 42, 'ESQUIVOU', '#bae6fd', 15, 1);
    if (Number.isFinite(+msg.petShieldAmount)) p.petShieldAmount = Math.max(0, +msg.petShieldAmount);
    if (Number.isFinite(+msg.petShieldRemainingMs)) p.petShieldUntil = Date.now() + Math.max(0, +msg.petShieldRemainingMs);
    if (+msg.petShieldAbsorbed > 0 && typeof addText === 'function') addText(p.x, p.y - 58, 'Pele de Pedra -' + Math.round(+msg.petShieldAbsorbed), '#d6d3d1', 13, .9);
    if (typeof msg.petFreeSkill === 'boolean') p.petFreeSkill = msg.petFreeSkill;
    if (Number.isFinite(+msg.petReflectRemainingMs)) p.petReflectUntil = Date.now() + Math.max(0, +msg.petReflectRemainingMs);
    scheduleHudUpdate();
  }
  function monsterByNetId(netId) { return game && game.monsters.find(m => m.netId === netId); }
  // Alvo de rede como segmento linear (sync 5Hz): cliente desliza em
  // velocidade constante ate o proximo pacote, sem pulso exponencial.
  // Boss clampado no domo ja no alvo (autorrecuperacao se vier fora).
  function setMonsterNetTarget(m, x, y, replace = false) {
    if (!Number.isFinite(+x) || !Number.isFinite(+y)) return;
    let tx = +x, ty = +y;
    if (m.boss && typeof BOSS_DOME !== 'undefined' && typeof clampBossDomePoint === 'function') {
      const c = clampBossDomePoint(tx, ty, m.radius || 0); tx = c.x; ty = c.y;
    }
    const now = Date.now();
    const dist = Math.hypot(tx - m.x, ty - m.y);
    m.netX = tx; m.netY = ty;
    if (replace || dist > 620) {
      m.x = tx; m.y = ty; m.netFromX = tx; m.netFromY = ty;
      m.netStartAt = now; m.netDurMs = 1; m.netMoving = false; m.lastNetSyncAt = now;
      return;
    }
    const interval = m.lastNetSyncAt ? now - m.lastNetSyncAt : 200;
    m.netFromX = m.x; m.netFromY = m.y; m.netStartAt = now;
    m.netDurMs = Math.max(140, Math.min(320, interval));
    m.lastNetSyncAt = now;
  }
  function applyMonsterPublic(sm, replace = false) {
    if (!game || !sm?.netId) return null;
    if (sm.biome && game.activeMapId && sm.biome !== game.activeMapId) return null; // frame atrasado de outro mapa nao recria entidade
    let idx = game.monsters.findIndex(m => m.netId === sm.netId);
    if (idx < 0) {
      const t = sm.monsterType || (sm.type && sm.type !== 'monsterSync' && sm.type !== 'monsterRespawn' ? sm.type : null);
      if (!t || typeof spawnMonster !== 'function' || !Number.isFinite(+sm.x)) return null;
      const created = spawnMonster(t, +sm.x, +sm.y, sm.level || 1, { category: sm.category || (sm.boss ? 'mapBoss' : 'common'), elite: !!sm.elite, name: sm.baseName || sm.name });
      created.netId = sm.netId; if (sm.biome) created.biome = sm.biome;
      game.monsters.push(created); idx = game.monsters.length - 1;
    }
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
    if (Number.isFinite(+sm.x) && Number.isFinite(+sm.y)) setMonsterNetTarget(m, +sm.x, +sm.y, replace);
    if (Number.isFinite(+sm.faceAngle)) m.faceAngle = +sm.faceAngle;
    if (Number.isFinite(+sm.moveAngle)) m.moveAngle = +sm.moveAngle;
    if (Number.isFinite(+sm.homeX)) m.homeX = +sm.homeX;
    if (Number.isFinite(+sm.homeY)) m.homeY = +sm.homeY;
    if (Number.isFinite(+sm.hp)) m.hp = +sm.hp;
    if (Number.isFinite(+sm.maxHp)) { m.maxHp = +sm.maxHp; m.baseMaxHp = +sm.maxHp; }
    if (Number.isFinite(+sm.damage)) m.damage = +sm.damage;
    if (Number.isFinite(+sm.defense)) m.defense = +sm.defense;
    if (Number.isFinite(+sm.speed)) m.speed = +sm.speed;
    if (Number.isFinite(+sm.agility)) m.agility = +sm.agility;
    if (Number.isFinite(+sm.attackCooldownMs)) { m.attackCooldownMs = +sm.attackCooldownMs; m.attackCooldownS = +sm.attackCooldownMs / 1000; m.attackCd = m.attackCooldownS; }
    if (Number.isFinite(+sm.attackSpeedMult)) m.agilityAttackMult = +sm.attackSpeedMult;
    if (Number.isFinite(+sm.range)) m.range = +sm.range;
    if (Number.isFinite(+sm.radius)) m.radius = +sm.radius;
    if (Number.isFinite(+sm.xp)) m.xp = +sm.xp;
    if (sm.state) m.state = sm.state;
    if (Number.isFinite(+sm.petRootRemainingMs)) m.petRootUntil = Date.now() + Math.max(0, +sm.petRootRemainingMs);
    if (Number.isFinite(+sm.petMarkRemainingMs)) m.petMarkUntil = Date.now() + Math.max(0, +sm.petMarkRemainingMs);
    if (Number.isFinite(+sm.petVenomRemainingMs)) m.petVenomUntil = Date.now() + Math.max(0, +sm.petVenomRemainingMs);
    if (Number.isFinite(+sm.petSkillTauntRemainingMs)) m.petSkillTauntUntil = Date.now() + Math.max(0, +sm.petSkillTauntRemainingMs);
    if (sm.dead) { m.dead = true; m.respawn = num(sm.respawnSeconds, m.respawn || 20); }
    else if (+sm.hp > 0) { m.dead = false; m.respawn = 0; }
    return m;
  }
  function markMonsterDeadVisual(m, msg) {
    if (!game || !m) return;
    const wasDead = m.dead;
    m.dead = true; m.hp = 0;
    const respawnSeconds = num(msg.respawnSeconds, msg.respawnAt ? Math.max(1, (msg.respawnAt - Date.now()) / 1000) : (m.boss ? 60 : m.category === 'boss' ? 7200 : m.category === 'mini' ? 2700 : m.category === 'elite' ? 900 : 20));
    m.respawn = respawnSeconds;
    if (!wasDead) {
      game.mobCorpses.push({ type: m.type, x: m.x, y: m.y, biome: m.biome, elite: m.elite, boss: m.boss, angle: m.faceAngle ?? m.moveAngle ?? 0, deathStartedAt: Date.now(),
        flip: Math.cos(Math.atan2(game.player.y - m.y, game.player.x - m.x)) < 0, until: Date.now() + (m.boss ? 6000 : 2600) });
      if (typeof burst === 'function') burst(m.x, m.y, '#fbbf24', m.boss ? 70 : 24);
      if (typeof sfx === 'function') sfx(m.boss ? 'bossDown' : 'kill');
    }
    if (m.boss && game.dome) { game.dome.active = false; game.dome.inside = false; }
  }
  // Golpe basico aceito pelo servidor (manual ou automatico): anima
  // dono e remoto pelo evento, sem chamar basicAttack() local (miraria
  // no cursor, texto FORA DE ALCANCE e desligaria o automatico).
  // Manual proprio ja previu na tela: dedupe por auto=false.
  function applyBasicAttackFx(msg) {
    if (!game || !game.player) return;
    const mine = msg.casterId === myId;
    if (mine && !msg.auto) return;
    const angle = Number.isFinite(+msg.aimAngle) ? +msg.aimAngle
      : Math.atan2((msg.ty ?? msg.y) - msg.y, (msg.tx ?? msg.x) - msg.x);
    const animMs = Math.max(120, Math.min(600, +msg.animMs || 340));
    if (mine) {
      const p = game.player;
      p.facing = angle; p.aimAngle = angle;
      game.attackAnim = animMs / 1000; game.attackKind = 'basic';
      game.autoAttackFxAim = { angle, until: Date.now() + animMs };
      if (typeof markCombat === 'function') markCombat();
      if (typeof spawnAttackFx === 'function') spawnAttackFx(angle);
      if (typeof sfx === 'function') sfx('attack_' + p.classId);
    } else {
      const remote = remotes.get(msg.casterId);
      if (remote) {
        remote.facing = angle; remote.aimAngle = angle; remote.attacking = true;
        remote._attackFxStartedAt = Date.now();
        remote._attackFxUntil = Date.now() + animMs;
        if (typeof spawnAttackFx === 'function')
          spawnAttackFx(angle, { x: msg.cx ?? msg.x, y: msg.cy ?? msg.y, classId: msg.classId });
      }
      if (typeof sfx === 'function') sfx('attack_' + (msg.classId || 'warrior'),
        Math.max(-1, Math.min(1, (msg.x - game.player.x) / 650)), .55);
    }
    if (msg.kind === 'melee') {
      const arc = { x: mine ? game.player.x : (msg.cx ?? msg.x), y: mine ? game.player.y : (msg.cy ?? msg.y),
        angle, r: +msg.range || 168, until: Date.now() + 170 };
      if (typeof pushMeleeArcFx === 'function') pushMeleeArcFx(arc); else game.meleeArcFx = arc;
      if (typeof burst === 'function')
        burst(msg.x + Math.cos(angle) * 55, msg.y + Math.sin(angle) * 55,
          msg.classId === 'dualblade' ? '#fca5a5' : '#f59e0b', 8);
    } else if (msg.kind === 'projectile' && Array.isArray(game.projectiles)) {
      game.projectiles.push({ x: msg.x, y: msg.y, vx: +msg.vx || 0, vy: +msg.vy || 0,
        damage: 0, crit: false, r: +msg.r || 7, life: (+msg.lifeMs || 1100) / 1000,
        explode: 0, slow: 0, color: msg.classId === 'archer' ? '#d9f99d' : '#c084fc',
        kind: msg.classId || 'mage', visualOnly: true, casterId: msg.casterId,
        ownerIsMe: mine, hit: new Set() });
    }
    // Sacerdote: o raio vem no priestBolt (auto fura o dedupe proprio).
  }
  function applyMonsterDead(msg) {
    const m = monsterByNetId(msg.netId);
    if (!m || !game) return;
    const alreadyDead = m.dead || msg.alreadyDead;
    // Numero do golpe final: monsterHp nao sai quando o mob morre.
    if (!alreadyDead && +msg.damage > 0 && typeof addText === 'function')
      addText(m.x + (Math.random() * 24 - 12), m.y - m.radius - 14,
        (msg.pet ? '🐾 ' : '') + (msg.crit ? 'CRÍTICO ' : '') + Math.round(+msg.damage),
        msg.pet ? '#bef264' : msg.crit ? '#fde047' : '#ffffff', msg.crit ? 21 : 15, msg.crit ? 1.35 : 1.05);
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
      const xp = Math.max(0, +msg.xp); // servidor ja dividiu/reduziu; cliente nao recalcula
      if (typeof gainXp === 'function') gainXp(xp, { serverAuthoritative: true });
      if (isKiller) logSystem('Morte confirmada pelo servidor. Drop só cai quando o servidor registrar a recompensa.');
    }
    if (m.boss && !msg.reward && !msg.bossChest) toastSafe('Chefe derrotado. Baú e item visual só após registro do servidor.', 6000);
    if (typeof saveGame === 'function') saveGame();
    if (typeof updateHud === 'function') updateHud();
  }
  // Respawn sem permadeath: servidor manda cidade + HP/mana cheios.
  // Personagem, itens, XP, guild, party e ranking nao sao tocados aqui.
  // Buffs autoritativos com remainingMs: soma no relogio local, sem
  // depender do relogio do servidor. null limpa buff fantasma local.
  function applyBuffSync(msg) {
    if (!game || !game.player || !msg || typeof msg !== 'object') return;
    const buffs = msg.buffs;
    if (!buffs || typeof buffs !== 'object') return;
    const now = Date.now(), p = game.player;
    const applyOne = (entry, untilKey, multKey) => {
      if (entry && Number.isFinite(+entry.remainingMs) && +entry.remainingMs > 0) {
        p[untilKey] = now + +entry.remainingMs;
        if (multKey && Number.isFinite(+entry.mult)) p[multKey] = +entry.mult;
      } else { p[untilKey] = 0; if (multKey) p[multKey] = 1; }
    };
    applyOne(buffs.damage, 'buffUntil', 'buffMult');
    applyOne(buffs.heart, 'heartUntil', 'heartMult');
    applyOne(buffs.elixir, 'elixirUntil', null);
    applyOne(buffs.egide, 'egideUntil', null);
    applyOne(buffs.louvor, 'louvorUntil', 'louvorMult');
    if (buffs.shield && +buffs.shield.remainingMs > 0) game.priestShieldUntil = now + +buffs.shield.remainingMs;
    else game.priestShieldUntil = 0;
    if (typeof updateHud === 'function') updateHud();
  }
  function rollbackSkillPrediction(msg) {
    const pred = msg.seq != null ? pendingSkillPredictions.get(msg.seq) : null;
    if (msg.seq != null) pendingSkillPredictions.delete(msg.seq);
    if (!game || !game.player) return;
    const p = game.player;
    if (pred) {
      // So desfaz o que a predicao mudou e ninguem confirmou depois.
      if (p.mana === pred.predictedMana) p.mana = pred.mana;
      if (p.hp === pred.predictedHp) p.hp = pred.hp;
      game.skillCds[pred.skillIndex] = pred.skillCd;
      game.priestShieldUntil = pred.priestShieldUntil;
      if (pred.egideUntil !== undefined) p.egideUntil = pred.egideUntil;
      if (pred.louvorUntil !== undefined) p.louvorUntil = pred.louvorUntil;
      if (pred.heartUntil !== undefined) { p.heartUntil = pred.heartUntil; p.heartMult = pred.heartMult; }
      if (pred.petFreeSkill !== undefined) p.petFreeSkill = pred.petFreeSkill;
    }
    if (Number.isFinite(+msg.skillCdRemainingMs)) game.skillCds[msg.skillIndex] = Math.max(0, +msg.skillCdRemainingMs / 1000);
    applyAuthoritativeVitals(msg);
    applyBuffSync(msg); // verdade do servidor limpa buff fantasma
    if (typeof updateHud === 'function') updateHud();
    if (typeof buildSkills === 'function') buildSkills();
  }
  function applyRespawn(msg) {
    if (!game) return;
    if (msg.dualbladeRevoked) applyDualbladeRevoked(msg);
    if (typeof msg.permadeathEnabled === 'boolean') serverPermadeathEnabled = msg.permadeathEnabled;
    if (pendingDeath) { clearTimeout(pendingDeath.timer); pendingDeath = null; }
    activeDuel = null; pendingDuelOut = null;
    const p = game.player, d = derived(p);
    p.x = num(msg.x, CITY_CENTER.x); p.y = num(msg.y, CITY_CENTER.y + 360);
    p.hp = clampNum(num(msg.hp, d.maxHp), 1, num(msg.maxHp, d.maxHp));
    p.mana = clampNum(num(msg.mana, d.maxMana), 0, num(msg.maxMana, d.maxMana));
    if (Number.isFinite(+msg.level)) p.level = clampNum(Math.round(+msg.level), 1, 999);
    if (Number.isFinite(+msg.xp)) p.xp = Math.max(0, +msg.xp);
    correction = null;
    applyBuffSync(msg);
    if (!msg.buffs) { p.buffUntil = 0; p.heartUntil = 0; p.heartMult = 1; p.elixirUntil = 0; p.egideUntil = 0; p.louvorUntil = 0; p.louvorMult = 1; game.priestShieldUntil = 0; }
    p.petCritUntil = 0; p.petFreeSkill = false; p.petSlowImmuneUntil = 0; p.petReflectUntil = 0; p.petDodgeUntil = 0; p.petShieldUntil = 0; p.petShieldAmount = 0; game.duelSlowUntil = 0; game.webSlowUntil = 0;
    game.dashCd = 0; game.dashTime = 0; game.skillCds = [0, 0, 0, 0]; game.attackTimer = 0;
    game.enemyProjectiles = []; game.telegraphs = []; game.hazardZones = []; game.skillRectFx = [];
    if (game.dome) { game.dome.inside = false; game.dome.active = false; }
    for (const m of game.monsters) if (m.state === 'chase' || m.state === 'alert') { m.state = 'return'; m.pendingAttack = null; }
    if (typeof resetHeldInput === 'function') resetHeldInput();
    if (typeof updateCamera === 'function') updateCamera(0, true);
    if (Number.isInteger(msg.revision)) serverRevision = msg.revision;
    if (typeof saveGame === 'function') saveGame(true);
    queueProfileSync(true);
    scheduleHudUpdate();
    if (typeof showDeathScreen === 'function' && (msg.cause || msg.message)) showDeathScreen({ cause: msg.cause || 'desconhecida', permadeath: false, dualbladeRevoked: !!msg.dualbladeRevoked, name: msg.name || p.name, classId: p.classId, level: p.level, kills: p.kills, seconds: p.playSeconds });
    else toastSafe(msg.message || 'Você voltou para a Cidade Central.', 5200);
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
    if (msg.dualbladeRevoked) applyDualbladeRevoked(msg);
    applyingServerDeath = true;
    try { die(msg.cause || msg.source || 'servidor'); } finally { applyingServerDeath = false; }
  }

  function requestSystemSync() {
    if (!isOnline() || syncRequestedFor === myId) return;
    syncRequestedFor = myId;
    // Servidor antigo ignora mensagens desconhecidas. Novo pode responder guildState/marketState/duelState.
    if (hasCap('syncRequest')) send({ type: 'syncRequest', systems: ['guild', 'market', 'duel', 'party', 'friends', 'bossChest'] });
    else { send({ type: 'guildSync' }); requestMarketSync(); send({ type: 'duelSync' }); }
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
    // Sessao unica por conta: remoto da minha conta e meu clone ou meu
    // ghost de outro slot, nunca outro jogador com botoes de convite.
    return !!(user && p.accountId && p.accountId === user.id);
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
    // Pet remoto com o mesmo buffer do dono: antes desenhava a coordenada
    // crua do snapshot (salto a cada playerState, rollback na tela alheia).
    if (p.petType && typeof PET_DEFS !== 'undefined' && PET_DEFS[p.petType] && typeof ensurePetSprite === 'function') ensurePetSprite(PET_DEFS[p.petType]); // folha do pet alheio carrega mesmo fora do bioma dele
    if (!p.petType) { merged.petSnapBuf = null; merged.petRx = undefined; merged.petRy = undefined; }
    if (p.petType && Number.isFinite(p.petX) && Number.isFinite(p.petY)) {
      if (old?.petSnapBuf) { merged.petSnapBuf = old.petSnapBuf; merged.petTeleportSeq = old.petTeleportSeq; }
      if (typeof petPushSnapshot === 'function'
        && petPushSnapshot(merged, p.petX, p.petY, !!p.petMoving, p.petTeleportSeq)) {
        merged.petRx = p.petX; merged.petRy = p.petY;
      } else if (merged.petRx === undefined) { merged.petRx = p.petX; merged.petRy = p.petY; }
      if (old && p.petAttacking && !old.petAttacking) merged._petAttackAnimUntil = Date.now() + 360;
    }
    if (!p.ghost) delete merged.ghost;
    if (old?._attackFxUntil) merged._attackFxUntil = old._attackFxUntil;
    if (old?._attackFxStartedAt) merged._attackFxStartedAt = old._attackFxStartedAt;
    if (Date.now() < (merged._attackFxUntil || 0)) merged.attacking = true;
    remotes.set(p.id, merged);
  }
  function applyPetState(msg) {
    if (!game || !msg) return;
    game.petServerAuthoritative = true;
    const rawPets = game.account?.pets && typeof game.account.pets === 'object' ? game.account.pets : null;
    const pets = rawPets?.unlocked && rawPets?.progress ? rawPets
      : game.account && typeof normalizePetProgress === 'function' ? normalizePetProgress(game.account) : null;
    if (pets && msg.mode) {
      const serverMode = ['protect','passive'].includes(msg.mode) ? msg.mode : 'attack';
      // Persiste no espelho local so quando muda: snapshot periodico le
      // o localStorage e modo velho ali desfazia a Protecao no servidor.
      if (pets.mode !== serverMode) {
        pets.mode = serverMode;
        if (game.account && typeof saveAccount === 'function') saveAccount(game.account);
        if (typeof renderPets === 'function' && !document.getElementById('petsPanel')?.classList.contains('hidden')) renderPets();
      }
    }
    if (!msg.petType) {
      if (pets) { pets.active = null; pets.recalled = true; }
      // Buff do dono continua valendo mesmo com pet recolhido: HUD e
      // predicao precisam receber o remaining, nao so com pet ativo.
      if (game.player) {
        game.player.petSpeedBonus = Math.max(0, num(msg.ownerSpeedBonus, 0)); delete game.player.petSpeedUntil;
        game.player.petDropUntil = Date.now() + Math.max(0, num(msg.ownerDropRemainingMs, 0));
        game.player.petDodgeUntil = Date.now() + Math.max(0, num(msg.ownerDodgeRemainingMs, 0));
        game.player.petShieldUntil = Date.now() + Math.max(0, num(msg.ownerShieldRemainingMs, 0));
        game.player.petShieldAmount = Math.max(0, num(msg.ownerShieldAmount, 0));
        game.player.petCritUntil = Date.now() + Math.max(0, num(msg.ownerCritRemainingMs, 0));
        if (typeof msg.ownerFreeSkill === 'boolean') game.player.petFreeSkill = msg.ownerFreeSkill;
        game.player.petSlowImmuneUntil = Date.now() + Math.max(0, num(msg.ownerSlowImmuneRemainingMs, 0));
        game.player.petReflectUntil = Date.now() + Math.max(0, num(msg.ownerReflectRemainingMs, 0));
      }
      game.pet = null; game._petTypeCache = null;
      if (typeof updatePetHud === 'function') updatePetHud();
      return;
    }
    if (pets) {
      pets.unlocked[msg.petType] = true; pets.active = msg.petType; pets.recalled = false;
      game._petTypeCache = { account: game.account, type: msg.petType };
    }
    // Sem force: petState e periodico (90-200ms) e recriar o pet a cada
    // pacote teleportava ele pra perto do dono e apagava o buffer de
    // interpolacao (nunca parava + rollback, sistema intensivo 2026-12-18).
    // ensurePetState ja recria sozinho se nao ha pet ou o tipo mudou.
    const pet = typeof ensurePetState === 'function' ? ensurePetState() : (game.pet || (game.pet = { type: msg.petType }));
    if (!pet) return;
    pet.type = msg.petType; pet.mode = ['protect','passive'].includes(msg.mode) ? msg.mode : 'attack';
    pet.level = Math.max(1, Math.round(num(msg.level, pet.level || 1)));
    pet.hp = Math.max(0, num(msg.hp, pet.hp || 0)); pet.maxHp = Math.max(1, num(msg.maxHp, pet.maxHp || 1));
    pet.mana = Math.max(0, num(msg.mana, pet.mana || 0)); pet.maxMana = Math.max(1, num(msg.maxMana, pet.maxMana || 1));
    pet.serverX = num(msg.x, pet.x); pet.serverY = num(msg.y, pet.y);
    const typeChanged = pet._serverType !== msg.petType; pet._serverType = msg.petType;
    if (typeChanged) { pet.petSnapBuf = null; pet.petTeleportSeq = undefined; }
    if (typeof petPushSnapshot === 'function'
      && petPushSnapshot(pet, pet.serverX, pet.serverY, !!msg.moving, msg.teleportSeq)) {
      pet.x = pet.serverX; pet.y = pet.serverY; // teleporte/troca: encaixa, sem perseguir
    } else if (!Number.isFinite(pet.x)) { pet.x = pet.serverX; pet.y = pet.serverY; }
    // Parado nao gira com a mira: facing so muda andando ou atacando.
    if (msg.moving || msg.attacking) pet.facing = num(msg.facing, pet.facing || 0);
    pet.serverMoving = !!msg.moving;
    if (msg.attacking && !pet._atkWas) pet.attackAnimUntil = Date.now() + 360;
    pet._atkWas = !!msg.attacking;
    pet.down = !!msg.down;
    pet.downUntil = Date.now() + Math.max(0, num(msg.downRemainingMs, 0));
    pet.skillReadyAt = Date.now() + Math.max(0, num(msg.skillReadyInMs, 0));
    if (game.player) game.player.petSpeedBonus = Math.max(0, num(msg.ownerSpeedBonus, 0)); delete game.player.petSpeedUntil;
    if (game.player) game.player.petDropUntil = Date.now() + Math.max(0, num(msg.ownerDropRemainingMs, 0));
    if (game.player) game.player.petDodgeUntil = Date.now() + Math.max(0, num(msg.ownerDodgeRemainingMs, 0));
    if (game.player) { game.player.petShieldUntil = Date.now() + Math.max(0, num(msg.ownerShieldRemainingMs, 0)); game.player.petShieldAmount = Math.max(0, num(msg.ownerShieldAmount, 0)); }
    if (game.player) game.player.petCritUntil = Date.now() + Math.max(0, num(msg.ownerCritRemainingMs, 0));
    if (game.player && typeof msg.ownerFreeSkill === 'boolean') game.player.petFreeSkill = msg.ownerFreeSkill;
    if (game.player) game.player.petSlowImmuneUntil = Date.now() + Math.max(0, num(msg.ownerSlowImmuneRemainingMs, 0));
    if (game.player) game.player.petReflectUntil = Date.now() + Math.max(0, num(msg.ownerReflectRemainingMs, 0));
    pet.targetId = msg.targetNetId || null;
    if (typeof updatePetHud === 'function') updatePetHud();
    const panelSig = [msg.petType, pet.level, pet.mode, pet.down ? 1 : 0, game.player?.petSpeedBonus || 0].join('|');
    if (pet._panelSig !== panelSig) { pet._panelSig = panelSig; if (typeof renderPets === 'function' && !document.getElementById('petsPanel')?.classList.contains('hidden')) renderPets(); if (typeof renderAttributes === 'function' && !document.getElementById('attributesPanel')?.classList.contains('hidden')) renderAttributes(); if (typeof updateBuffBar === 'function') updateBuffBar(); }
  }
  // Autoataque (Beta 4.9): cliente so manda intencao e desenha o
  // estado do servidor. Destino vem do servidor para a previsao de
  // movimento local nao brigar com a correcao autoritativa.
  const defaultAutoAttackState = () => ({ enabled: false, pro: false, minLevel: 20, level: 1,
    basicRadius: 900, priceGlorys: 5000, potionWarning: false, buyingPro: false,
    options: { autoPotionHp: true, levelLimiter: true, collectItems: true,
      wholeMap: true, autoReturnScroll: false, noUncommon: true },
    targetNetId: null, dest: null, anchor: null, reason: null });
  let autoAttackState = defaultAutoAttackState();
  let autoAttackBuyRequestId = null;
  let autoAttackBuyInFlight = false;
  let autoAttackBuyTimer = null;
  // Logout/desconexao/startGame: entitlement e da conta anterior, nao
  // vaza para a proxima. Welcome da conta nova restaura do servidor.
  function resetAutoAttackState() {
    autoAttackBuyRequestId = null;
    autoAttackBuyInFlight = false;
    clearTimeout(autoAttackBuyTimer); autoAttackBuyTimer = null;
    autoAttackState = defaultAutoAttackState();
    if (typeof window !== 'undefined') window.__WOHG_AUTOATTACK_STATE__ = autoAttackState;
    if (typeof buildSkills === 'function') buildSkills();
    if (typeof renderAutoAttackPanel === 'function'
        && !document.getElementById('autoAttackPanel')?.classList.contains('hidden'))
      renderAutoAttackPanel();
  }
  function finishAutoAttackBuy() {
    autoAttackBuyInFlight = false;
    clearTimeout(autoAttackBuyTimer); autoAttackBuyTimer = null;
  }
  function applyAutoAttackState(msg) {
    if (!msg || typeof msg !== 'object') return;
    // Servidor desligou sozinho: avisa o motivo (manual/off e o
    // proprio jogador; morte/pergaminho ja tem tela/mensagem).
    if (autoAttackState.enabled && msg.enabled === false) {
      const motivo = { city: 'você entrou na cidade', map: 'você trocou de mapa',
        duel: 'duelo começou', level: 'nível abaixo de 20' }[msg.reason];
      if (motivo) toastSafe('Autoataque desligado: ' + motivo + '.', 4500);
    }
    // Opcoes do servidor: chave ausente/invalida cai no default
    // combinado, nunca herda escolha da conta anterior nem mostra
    // tudo desligado. Sem msg.options (ex.: buyingPro) mantem o atual.
    const nextOptions = msg.options && typeof msg.options === 'object'
      ? Object.fromEntries(Object.entries(defaultAutoAttackState().options)
          .map(([k, d]) => [k, typeof msg.options[k] === 'boolean' ? msg.options[k] : d]))
      : autoAttackState.options;
    const { suspended: _suspendedIgnorado, ...msgSemPausa } = msg; // Beta 4.14: painel nao pausa; campo velho nao entra no estado
    autoAttackState = { ...autoAttackState, ...msgSemPausa, options: nextOptions };
    if (typeof window !== 'undefined') window.__WOHG_AUTOATTACK_STATE__ = autoAttackState;
    if (typeof buildSkills === 'function') buildSkills();
    if (typeof renderSettings === 'function'
        && !document.getElementById('settingsPanel')?.classList.contains('hidden'))
      renderSettings();
    // Beta 4.11: tela propria do Automatico aberta acompanha o
    // estado do servidor (toggle, ligar/desligar, compra do Pro).
    if (typeof renderAutoAttackPanel === 'function'
        && !document.getElementById('autoAttackPanel')?.classList.contains('hidden'))
      renderAutoAttackPanel();
  }
  if (typeof window !== 'undefined') window.__WOHG_AUTOATTACK__ = {
    state: () => autoAttackState,
    reset: () => resetAutoAttackState(),
    toggle: () => {
      if (!isOnline()) { toastSafe('Entre online para usar o autoataque.'); return false; }
      return send({ type: 'autoAttack', enabled: !autoAttackState.enabled });
    },
    setEnabled: enabled => isOnline() && send({ type: 'autoAttack', enabled: !!enabled }),
    setOptions: options => isOnline() && send({ type: 'autoAttack', options }),
    buyPro: () => {
      if (autoAttackState.pro) { toastSafe('Autoataque Pro já está liberado nesta conta, para sempre. Nada foi debitado.'); return false; }
      if (autoAttackBuyInFlight) { toastSafe('Compra do Autoataque Pro aguardando confirmação do servidor.'); return false; }
      if (!isOnline()) { toastSafe('Entre online para comprar o Autoataque Pro. Nada foi debitado.'); return false; }
      if (!autoAttackBuyRequestId) autoAttackBuyRequestId = requestId('autoattack-pro');
      autoAttackBuyInFlight = true;
      applyAutoAttackState({ buyingPro: true });
      clearTimeout(autoAttackBuyTimer);
      autoAttackBuyTimer = setTimeout(() => {
        if (!autoAttackBuyInFlight) return;
        finishAutoAttackBuy();
        applyAutoAttackState({ buyingPro: false });
        toastSafe('Servidor não confirmou a compra a tempo. Confira o saldo antes de tentar de novo: o mesmo pedido não debita duas vezes.', 5200);
      }, 12000);
      if (!send({ type: 'autoAttackBuyPro', requestId: autoAttackBuyRequestId })) {
        finishAutoAttackBuy();
        applyAutoAttackState({ buyingPro: false });
        toastSafe('Sem conexão com o servidor agora. Nada foi debitado.');
        return false;
      }
      return true;
    },
  };
  function onMessage(msg, socketScope = null) {
    const profileScope = socketScope || captureAuthScope();
    if (!msg || typeof msg.type !== 'string') return;
    // Build conferida no topo, em qualquer mensagem que a carregue
    // (welcome, profileSaved, marketState, onlineCount, erro de mercado).
    if (msg.buildId || msg.type === 'clientUpdateRequired') {
      const reloadingNow = checkBuildHandshake(msg);
      if (reloadingNow && msg.type === 'welcome') return; // nao aplica perfil novo no cliente velho
      if (msg.clientUpdateRequired) return; // welcome-sinal de join recusado: nao e entrada no jogo
    }
    if (msg.type === 'clientUpdateRequired') return; // banner/gate ja cuidam
    if (msg.type === 'clientUpdatePrepared') { updatePrepareAcked = true; return; }
    if (msg.type === 'welcome') {
      myId = msg.id; myAccountId = msg.accountId || msg.userId || currentAuthUser()?.id || null;
      connectionStatus = 'conectado'; welcomeAt = Date.now(); authFailed = false; sessionReplacedFlag = false; silentSuperseded = false; silentRetryCount = 0; silentRetryStartedAt = 0; learnOwnerEpoch(msg); // backoff so zera apos conexao estavel, nao no welcome
      if (typeof msg.ownerLease === 'string' && msg.ownerLease) { ownerLease = msg.ownerLease; ownerLeaseToken = serverToken; }
      document.getElementById('mpTakeover')?.remove();
      applyCapabilities(msg.capabilities || msg.features || msg.systems);
      if (typeof msg.permadeathEnabled === 'boolean') serverPermadeathEnabled = msg.permadeathEnabled;
      if (msg.unlockedMap && typeof setUnlockedMap === 'function') setUnlockedMap(msg.unlockedMap);
      if (msg.levelCap && typeof setLevelCap === 'function') setLevelCap(msg.levelCap);
      if (msg.phase && typeof setPlayerPhase === 'function') setPlayerPhase(msg.phase);
      try { kaitoDeadUntil = Number(msg.kaitoDeadUntil) || 0; seraphinaDeadUntil = Number(msg.seraphinaDeadUntil) || 0; if (typeof renderKaitoCounter === 'function') renderKaitoCounter(); } catch {}
      if (msg.dailyXpBonus && typeof setDailyXpBonusServerState === 'function') setDailyXpBonusServerState(msg.dailyXpBonus, msg.serverTime);
      applyOnlineCount(msg);
      remotes.clear(); closeInspect();
      if (game && msg.mapId && typeof activateMap === 'function') activateMap(msg.mapId, true);
      if (game) game.monsters = [];
      for (const p of msg.players || []) if (p.id !== myId && !isMyClone(p) && (!p.mapId || !msg.mapId || p.mapId === msg.mapId)) upsertRemote(p);
      for (const sm of msg.monsters || []) applyMonsterPublic(sm, true);
      if (msg.self || msg.you || msg.player) applyCorrection(msg.self || msg.you || msg.player);
      if (msg.protocol >= 2) { serverProtocol = msg.protocol; capabilities.add('authoritative'); }
      if (msg.profile) { applyAuthoritativeProfile(msg.profile, { scope: profileScope }); if (authScopeIsCurrent(profileScope) && Number.isInteger(msg.revision)) serverRevision = msg.revision; }
      applyBuffSync(msg); // reconexao: buff herdado volta, expirado nao vira fantasma
      if (msg.petState) applyPetState(msg.petState); else if (game) game.petServerAuthoritative = true;
      if (msg.autoAttack) applyAutoAttackState(msg.autoAttack);
      if (game && Array.isArray(msg.skillReadyAt)) {
        const skew = Number.isFinite(+msg.serverTime) ? Date.now() - +msg.serverTime : 0;
        game.skillCds = [0, 1, 2, 3].map(i => Math.max(0, (+msg.skillReadyAt[i] || 0) + skew - Date.now()) / 1000);
        if (game.player) game.player.skillReadyAt = msg.skillReadyAt.map(v => (+v || 0) + skew);
        if (typeof buildSkills === 'function') buildSkills();
      }
      if (msg.profile?.guild !== undefined && msg.guild === undefined) applyGuildState(msg.profile.guild);
      if (msg.profile?.market !== undefined && msg.market === undefined) applyMarketState(msg.profile.market?.listings || msg.profile.market, msg.profile.market?.glorys ?? msg.profile.account?.glorys, { marketSeq: marketSeqOfMsg(msg.profile), force: true });
      if (msg.party !== undefined) { party = msg.party; partyTarget = party?.target || null; }
      if (msg.friends !== undefined) friendsState = msg.friends || {code:null,friends:[]};
      if (msg.guild !== undefined) applyGuildState(msg.guild);
      if (msg.market !== undefined) applyMarketState(msg.market?.listings || msg.market, msg.market?.glorys ?? msg.profile?.account?.glorys, { marketSeq: marketSeqOfMsg(msg), force: true });
      if (msg.duel !== undefined) applyDuelState(msg.duel);
      if (msg.bossContribution) applyContribution(msg.bossContribution);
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
      const disconnectWasAnnounced = !!pendingDisconnectNotice?.announced;
      if (pendingDisconnectTimer) clearTimeout(pendingDisconnectTimer);
      pendingDisconnectTimer = null; pendingDisconnectNotice = null;
      if (!chatReplayed && !silentReconnectRecovered) logSystem('Conectado.');
      else if (disconnectWasAnnounced) logSystem('Conectado.');
      silentReconnectRecovered = false;
      requestSystemSync();
      renderPanel(true);
    } else if (msg.type === 'serverRestart') {
      reconnectAttempts = Math.min(reconnectAttempts, 1); try { ws && ws.close(1012, 'serverRestart'); } catch {}
    } else if (msg.type === 'dailyXpBonus') {
      if (typeof setDailyXpBonusServerState === 'function') setDailyXpBonusServerState(msg.dailyXpBonus, msg.serverTime);
    } else if (msg.type === 'mapChanged') {
      applyOnlineCount(msg);
      // Mapa separado: descarrega entidades do anterior, entra so o novo.
      remotes.clear();
      if (game && typeof activateMap === 'function') activateMap(msg.mapId, true);
      if (game) { game.monsters = []; game.drops = (game.drops || []).filter(d => !d.serverDrop && !d.dropId); }
      for (const p of msg.players || []) if (p.id !== myId && !isMyClone(p)) upsertRemote(p);
      for (const sm of msg.monsters || []) applyMonsterPublic(sm, true);
      for (const d of msg.drops || []) applyDropToGround(d, game?.player.x, game?.player.y, { toast: false });
      if (inspectState) requestInspect(inspectState.ref,true,inspectState.label);
      renderPanel(true);
    } else if (msg.type === 'playerJoined' || msg.type === 'playerState') {
      const countChanged = applyOnlineCount(msg);
      if (msg.player?.id === myId) applyCorrection(msg.player);
      else if (msg.player && !isMyClone(msg.player) && (!msg.player.mapId || !game?.activeMapId || msg.player.mapId === game.activeMapId)) {
        upsertRemote(msg.player);
        if (activeDuel && msg.player.id === activeDuel.opponentId) {
          activeDuel.opponentHp = num(msg.player.hp, activeDuel.opponentHp);
          activeDuel.opponentMaxHp = num(msg.player.maxHp, activeDuel.opponentMaxHp);
        }
      }
      // Render mesmo se remoto for de outro mapa/clone: estado novo sem
      // render consumia o resync e a tela ficava velha sem prazo.
      if (countChanged) renderPanel();
    } else if (msg.type === 'onlineCount') {
      applyOnlineCount(msg);
      renderPanel(); // assinatura evita rebuild; nunca perde wakeup
    } else if (msg.type === 'playerLeft') {
      remotes.delete(msg.id);
      if (inspectState?.ref?.targetId===msg.id) closeInspect('Esse jogador saiu do jogo.');
      applyOnlineCount(msg);
      if (activeDuel && msg.id === activeDuel.opponentId) { activeDuel = null; pendingDuelOut = null; }
      renderPanel();
    }
    else if (msg.type === 'phaseChanged') {
      if (msg.levelCap && typeof setLevelCap === 'function') setLevelCap(msg.levelCap);
      if (msg.unlockedMap && typeof setUnlockedMap === 'function') setUnlockedMap(msg.unlockedMap);
      if (typeof setPlayerPhase === 'function') setPlayerPhase(msg.phase);
      remotes.clear();
      if (game && typeof activateMap === 'function') activateMap(msg.mapId || (msg.phase === 2 ? 'city2' : 'city'), true);
      if (game) { game.monsters = []; game.drops = (game.drops || []).filter(d => !d.serverDrop && !d.dropId); }
      toastSafe(msg.phase === 2 ? 'Vila Alta de Aurum, mapa 2: biomas de nível 51 a 100.' : 'Cidade Central, mapa 1: biomas de nível 1 a 50.', 5000);
      renderPanel(true);
    }
    else if (msg.type === 'kaitoDead' || msg.type === 'kaitoRespawned' || msg.type === 'seraphinaDead' || msg.type === 'seraphinaRespawned' || msg.type === 'boss2FirstKill') {
      try {
        if (msg.type === 'kaitoDead') kaitoDeadUntil = Number(msg.kaitoDeadUntil) || (Date.now() + 15 * 24 * 3600 * 1000);
        if (msg.type === 'kaitoRespawned') kaitoDeadUntil = 0;
        if (msg.type === 'seraphinaDead') seraphinaDeadUntil = Number(msg.seraphinaDeadUntil) || (Date.now() + 15 * 24 * 3600 * 1000);
        if (msg.type === 'seraphinaRespawned') seraphinaDeadUntil = 0;
        if (typeof renderKaitoCounter === 'function') renderKaitoCounter();
      } catch {}
      if (msg.unlockedMap && typeof setUnlockedMap === 'function') setUnlockedMap(msg.unlockedMap);
      if (msg.levelCap && typeof setLevelCap === 'function') setLevelCap(msg.levelCap);
      if (msg.type === 'kaitoDead') toastSafe('⚔️ O Mestre Kaito caiu. Nível 100 e mapa 2 abertos para todos. Ele volta em 15 dias, contador na tela.', 9000);
      else if (msg.type === 'kaitoRespawned') toastSafe('⚔️ O Mestre Kaito voltou.', 7000);
      else if (msg.type === 'seraphinaDead') toastSafe('👑 A Guardiã Seraphina caiu. Ela volta em 15 dias, contador na tela.', 9000);
      else if (msg.type === 'seraphinaRespawned') toastSafe('👑 A Guardiã Seraphina voltou.', 7000);
      else if (msg.type === 'boss2FirstKill') toastSafe('👑 Primeira morte da Guardiã Seraphina registrada. Coroa do Cálice Inteiro guardada.', 8000);
      if (typeof updateHud === 'function' && game) updateHud();
    }
    else if (msg.type === 'levelCapUnlocked') {
      if (msg.levelCap && typeof setLevelCap === 'function') setLevelCap(msg.levelCap);
      if (msg.unlockedMap && typeof setUnlockedMap === 'function') setUnlockedMap(msg.unlockedMap);
      toastSafe('Kaito caiu. Nível 100 e mapa 2 liberados para todo o servidor. Ele volta em 15 dias.', 8000);
      if (typeof updateHud === 'function' && game) updateHud();
    }
    else if (msg.type === 'mapUnlocked' || msg.type === 'bossFirstKill') {
      if (msg.unlockedMap && typeof setUnlockedMap === 'function') setUnlockedMap(msg.unlockedMap);
      if (msg.levelCap && typeof setLevelCap === 'function') setLevelCap(msg.levelCap);
      if (msg.type === 'bossFirstKill') toastSafe('Kaito caiu. Nível 100 e mapa 2 liberados para todo o servidor. Ele volta em 15 dias.', 7000);
      else if (msg.map2Locked) toastSafe('Mapa 2 travado. Teto de ataque: ' + String(msg.attackSpeedCap || 3).replace('.', ',') + 'x.', 6000);
      else toastSafe('Mapa ' + msg.unlockedMap + ' liberado para todo o servidor. Teto de ataque: ' + String(msg.attackSpeedCap || 3 * Math.min(3, msg.unlockedMap || 1)).replace('.', ',') + 'x.', 6000);
    }
    else if (msg.type === 'selfState' || msg.type === 'moveCorrection' || msg.type === 'playerCorrection' ||
             msg.type === 'positionCorrection' || msg.type === 'authoritativeState' || msg.type === 'correction') applyCorrection(msg);
    else if (msg.type === 'vitals') { applyAuthoritativeVitals(msg); if (Number.isFinite(+msg.x)) applyCorrection(msg); }
    else if (msg.type === 'xpGain') {
      const xpId = msg.rewardId || msg.eventId || msg.id || null;
      if (!xpId || !rewardAlreadyApplied('xp:' + xpId)) {
        if (xpId) markRewardApplied('xp:' + xpId);
        const amount = num(msg.amount ?? msg.xp);
        if (game && game.player && (msg.slotIndex === undefined || msg.slotIndex === game.player.slotIndex) && Number.isFinite(+msg.level) && Number.isFinite(+msg.xp)) { const beforeLevel = game.player.level; game.player.level = +msg.level; game.player.xp = +msg.xp; if (amount > 0 && typeof addText === 'function') addText(game.player.x, game.player.y - 58, '+' + Math.round(amount * 10) / 10 + ' XP', '#ffffff'); if (game.player.level > beforeLevel) { game.player.points = (game.player.points || 0) + 5 * (game.player.level - beforeLevel); if (typeof toastSafe === 'function') toastSafe('Nível ' + game.player.level + '!', 3600); } if (typeof saveGame === 'function') saveGame(true); if (typeof updateHud === 'function') updateHud(); } else if (amount > 0 && msg.slotIndex === undefined && typeof gainXp === 'function') gainXp(amount, { serverAuthoritative: true }); // XP de outro slot nunca entra no personagem atual
        if (msg.petXp?.petType && game?.account) {
          const pets = typeof normalizePetProgress === 'function' ? normalizePetProgress(game.account) : null;
          if (pets) {
            const prog = pets.progress[msg.petXp.petType] || { level: 1, xp: 0, attrs: {} };
            prog.level = msg.petXp.level; prog.xp = msg.petXp.xp;
            pets.progress[msg.petXp.petType] = prog;
            if (msg.petXp.levelsGained > 0) toastSafe('Pet subiu para o nível ' + msg.petXp.level + '! +' + (msg.petXp.levelsGained * 5) + ' HP máximo, +' + msg.petXp.levelsGained + ' mana máxima, +' + (msg.petXp.levelsGained * 3) + ' pontos de atributo.', 5200);
            if (typeof saveAccount === 'function') saveAccount(game.account);
            if (typeof updatePetHud === 'function') updatePetHud();
            if (typeof renderPets === 'function' && !document.getElementById('petsPanel')?.classList.contains('hidden')) renderPets();
          }
        }
        if (msg.contribution) applyContribution(msg.contribution);
      }
    }
    else if (msg.type === 'dropSpawned') applyDropToGround(msg.drop || msg, game?.player.x, game?.player.y, { toast: false });
    else if (msg.type === 'dropRemoved') { if (game && msg.dropId) game.drops = game.drops.filter(d => d.dropId !== msg.dropId); }
    else if (msg.type === 'chat') logChat(msg.name || 'Sistema', msg.text || '');
    else if (msg.type === 'domeCountdown') {
      if (game) { if (msg.seconds == null) { game.dome.countdown = 10; game.dome.active = false; } else game.dome.countdown = msg.seconds; }
    }
    else if (msg.type === 'petState') applyPetState(msg);
    else if (msg.type === 'petAttack') {
      if (game) {
        const def = typeof PET_DEFS !== 'undefined' ? PET_DEFS[msg.petType] : null;
        if (msg.ownerId === myId && game.pet) game.pet.attackAnimUntil = Date.now() + 360;
        if (def && typeof burst === 'function') burst(msg.tx, msg.ty - 12, def.color, msg.skill ? 18 : 8);
        if (msg.skill && typeof ringFx === 'function') ringFx(msg.x, msg.y, def?.color || '#facc15', 58);
        if (msg.ranged && Array.isArray(game.projectiles)) {
          const a = Math.atan2(msg.ty - msg.y, msg.tx - msg.x), speed = msg.skill ? 620 : 520;
          game.projectiles.push({ x: msg.x, y: msg.y - 14, vx: Math.cos(a) * speed, vy: Math.sin(a) * speed,
            damage: 0, crit: false, r: msg.skill ? 8 : 6, life: 1.05, explode: 0, slow: 0,
            color: def?.color || '#facc15', kind: 'petVisual', visualOnly: true,
            ownerId: msg.ownerId, ownerIsMe: msg.ownerId === myId, hit: new Set() });
        }
        if (typeof sfx === 'function') sfx('petAttack', .25, msg.skill ? 1 : .75);
      }
    }
    else if (msg.type === 'petSkill') {
      const color = msg.skillKind === 'hp' ? '#4ade80' : msg.skillKind === 'mana' ? '#60a5fa' : msg.skillKind === 'dodge' ? '#7dd3fc' : msg.skillKind === 'shield' ? '#d6d3d1' : msg.skillKind === 'mark' ? '#a3e635' : msg.skillKind === 'root' ? '#e7e5e4' : msg.skillKind === 'venom' ? '#84cc16' : msg.skillKind === 'crit' ? '#e0f2fe' : msg.skillKind === 'taunt' ? '#fbbf24' : msg.skillKind === 'freeSkill' ? '#c084fc' : msg.skillKind === 'cleanse' ? '#a78bfa' : msg.skillKind === 'reflect' ? '#e879f9' : '#facc15';
      if (game && typeof burst === 'function') burst(msg.tx, msg.ty - 14, color, 18);
      if (game && typeof ringFx === 'function') ringFx(msg.tx, msg.ty, color, 58);
      const targetMonster = msg.targetNetId ? monsterByNetId(msg.targetNetId) : null;
      if (targetMonster && msg.skillKind === 'root') targetMonster.petRootUntil = Date.now() + Math.max(0, num(msg.durationMs, 1200));
      if (targetMonster && msg.skillKind === 'mark') targetMonster.petMarkUntil = Date.now() + Math.max(0, num(msg.durationMs, 6000));
      if (targetMonster && msg.skillKind === 'venom') targetMonster.petVenomUntil = Date.now() + Math.max(0, num(msg.durationMs, 4000));
      if (game?.player && msg.ownerId === myId && msg.skillKind === 'dodge') game.player.petDodgeUntil = Date.now() + Math.max(0, num(msg.durationMs, 5000));
      if (game?.player && msg.ownerId === myId && msg.skillKind === 'shield') { game.player.petShieldUntil = Date.now() + Math.max(0, num(msg.durationMs, 6000)); game.player.petShieldAmount = Math.max(game.player.petShieldAmount || 0, num(msg.amount)); }
      if (game?.player && msg.ownerId === myId && msg.skillKind === 'crit') game.player.petCritUntil = Date.now() + Math.max(0, num(msg.durationMs, 6000));
      if (game?.player && msg.ownerId === myId && msg.skillKind === 'freeSkill') game.player.petFreeSkill = true;
      if (game?.player && msg.ownerId === myId && msg.skillKind === 'cleanse') { game.webSlowUntil = 0; game.duelSlowUntil = 0; game.player.petSlowImmuneUntil = Date.now() + Math.max(0, num(msg.durationMs, 5000)); }
      if (game?.player && msg.ownerId === myId && msg.skillKind === 'reflect') game.player.petReflectUntil = Date.now() + Math.max(0, num(msg.durationMs, 5000));
      const label = msg.skillKind === 'speed' ? '+0,5 Velocidade de ataque'
        : msg.skillKind === 'drop' ? '+1% chance de drop'
        : msg.skillKind === 'dodge' ? 'Miragem: 20% esquiva'
        : msg.skillKind === 'shield' ? 'Pele de Pedra ' + Math.round(num(msg.amount))
        : msg.skillKind === 'root' ? '🕸️ PRESO'
        : msg.skillKind === 'mark' ? '☠️ +15% DANO'
        : msg.skillKind === 'venom' ? '🧪 VENENO LENTO -30%'
        : msg.skillKind === 'crit' ? 'Faro da Nevasca: +10% crítico'
        : msg.skillKind === 'taunt' ? '🦍 RUGIDO PROVOCADOR'
        : msg.skillKind === 'freeSkill' ? 'Rito do Vazio: próxima skill sem mana'
        : msg.skillKind === 'cleanse' ? 'Passo Sombrio: sem lentidão'
        : msg.skillKind === 'reflect' ? 'Espinhos Sombrios: reflete 25%'
        : '+' + Math.round(num(msg.amount)) + (msg.skillKind === 'hp' ? ' HP' : ' Mana');
      if (game && typeof addText === 'function') addText(msg.tx, msg.ty - 48, label, color, 14, 1);
    }
    else if (msg.type === 'petDamage') {
      if (game && typeof addText === 'function') addText(msg.x, msg.y - 42, '-' + Math.round(num(msg.damage)), '#fca5a5', 13, .9);
      if (game && typeof burst === 'function') burst(msg.x, msg.y - 12, '#ef4444', 7);
    }
    else if (msg.type === 'petUnlocked') {
      if (game?.account && msg.petType) {
        const pets = typeof normalizePetProgress === 'function' ? normalizePetProgress(game.account) : null;
        if (pets && !pets.unlocked[msg.petType]) { pets.unlocked[msg.petType] = true; game._petTypeCache = null; }
        toastSafe('🐾 Pet desbloqueado! Bônus total de XP: +' + Math.round((msg.xpBonus || 0) * 100) + '%.', 7000);
        if (typeof renderPets === 'function' && !document.getElementById('petsPanel')?.classList.contains('hidden')) renderPets();
      }
    }
    else if (msg.type === 'characterRequired') {
      intentionalClose = true; authFailed = true; connectionStatus = 'escolha um personagem';
      try { ws?.close(); } catch {}
      ws = null; myId = null; joinedFor = null;
      if (typeof closePanels === 'function') closePanels();
      ['hud','skills','minimapWrap','topInfo','bossHud','targetHud','tutorialBox','domeCountdown'].forEach(id => document.getElementById(id)?.classList.add('hidden'));
      document.getElementById('deathScreen')?.classList.add('hidden');
      document.getElementById('startScreen')?.classList.remove('hidden');
      if (typeof game !== 'undefined') game = null; // sem solo com personagem recusado
      if (typeof buildClassChoices === 'function') buildClassChoices();
      toastSafe(msg.message || 'Escolha um personagem salvo da conta.', 7000);
      renderPanel(true);
    }
    else if (msg.type === 'basicAttackFx') applyBasicAttackFx(msg);
    else if (msg.type === 'priestBolt') { if (typeof spawnPriestBolt === 'function' && (msg.casterId !== myId || msg.auto)) spawnPriestBolt(msg.x, msg.y - 18, msg.tx, msg.ty - 10, msg.hit); } // dedupe por autor/id: proprio ja previu (PvE e duelo), outro Sacerdote perto aparece
    else if (msg.type === 'priestBuff') {
      if (game && game.player) {
        if (msg.buffs) applyBuffSync(msg);
        else {
          const remaining = Number.isFinite(+msg.remainingMs) ? +msg.remainingMs
            : Number.isFinite(+msg.until) && Number.isFinite(+msg.serverTime) ? Math.max(0, +msg.until - +msg.serverTime)
            : +msg.durationMs || 0;
          if (msg.kind === 'damage') { game.player.buffUntil = Date.now() + remaining; game.player.buffMult = msg.mult; }
          if (msg.kind === 'heart') { game.player.heartUntil = Date.now() + remaining; game.player.heartMult = msg.mult; }
          if (msg.kind === 'louvor') { game.player.louvorUntil = Date.now() + remaining; game.player.louvorMult = msg.mult; }
        }
        const pct = Math.round(((msg.mult || 1) - 1) * 10000) / 100;
        const mins = Math.max(1, Math.round((msg.remainingMs ?? msg.durationMs ?? 0) / 60000));
        toastSafe(msg.kind === 'louvor'
          ? (msg.keptStronger ? 'Louvor mais forte continua ativo. Recast fraco não rebaixou o buff.' : 'Louvor Divino XP +' + String(pct).replace('.', ',') + '% por ' + mins + ' minutos. ')
          : msg.keptStronger
          ? (msg.kind === 'damage' ? 'Bênção mais forte continua ativa.' : 'Coração Sagrado mais forte continua ativo.') + ' Recast fraco não rebaixou o buff.'
          : (msg.kind === 'damage' ? 'Bênção de Dano +' : 'Coração Sagrado vida máxima +') + String(pct).replace('.', ',') + '% por ' + mins + ' minutos.', 5000);
        if (typeof updateHud === 'function') updateHud();
      }
    }
    else if (msg.type === 'elixirBuff') {
      elixirUseInFlight = false; pendingElixirUse = null;
      if (msg.profile) { applyAuthoritativeProfile(msg.profile, { scope: profileScope }); if (authScopeIsCurrent(profileScope) && Number.isInteger(msg.revision)) serverRevision = msg.revision; }
      applyBuffSync(msg);
      if (!msg.duplicate) toastSafe('Elixir ativo: dano de todas as fontes +30% por 30 minutos. Pet não recebe.', 4000);
      refreshInventoryPanels();
    }
    else if (msg.type === 'autoAttackState') { applyAutoAttackState(msg); }
    else if (msg.type === 'autoAttackProBought') {
      autoAttackBuyRequestId = null;
      finishAutoAttackBuy();
      if (msg.profile) { applyAuthoritativeProfile(msg.profile, { scope: profileScope }); if (authScopeIsCurrent(profileScope) && Number.isInteger(msg.revision)) serverRevision = msg.revision; }
      applyAutoAttackState({ pro: true, buyingPro: false });
      toastSafe(msg.duplicate
        ? 'Autoataque Pro já estava liberado nesta conta. Nada foi debitado de novo.'
        : 'Autoataque Pro liberado para sempre nesta conta!', 5000);
      if (typeof updateHud === 'function') updateHud();
    }
    else if (msg.type === 'autoAttackError') {
      // Erro nao zera o requestId: retry reusa o mesmo pedido
      // idempotente (saldo insuficiente nao gravou dedupe no servidor;
      // ja dono responde duplicate sem debitar).
      finishAutoAttackBuy();
      applyAutoAttackState({ buyingPro: false });
      toastSafe(msg.message || 'Autoataque recusado pelo servidor.', 5000);
    }
    else if (msg.type === 'itemActionResult') {
      itemActionInFlight = false; clearTimeout(itemActionTimer); itemActionTimer = null;
      // Feedback do Ferreiro no caminho online: desarma a confirmacao,
      // dispara FX/som/animacao igual ao caminho local.
      try {
        if (typeof uiState !== 'undefined' && ['fortify','synthesize','socketGem','removeGem'].includes(msg.action)) {
          const rr = msg.result || {};
          uiState.smithArmedId = null;
          uiState.smithFx = { kind: msg.ok && rr.ok !== false ? 'ok' : 'fail', at: Date.now() };
          if (typeof triggerNpcAnim === 'function') triggerNpcAnim('smith', 'hammer', 1200);
          if (typeof sfx === 'function') sfx(msg.ok && rr.ok !== false ? 'quest' : 'smithHammer', .28, msg.ok && rr.ok !== false ? 1 : .45);
          if (msg.action === 'fortify' && rr.ok && typeof unlockAchievement === 'function') {
            if (rr.after >= 5) unlockAchievement('fortify_5');
            if (rr.after >= 10) unlockAchievement('fortify_10');
          }
          if (msg.action === 'synthesize' && rr.ok && typeof unlockAchievement === 'function') unlockAchievement('synthesize');
          if (msg.action === 'socketGem' && rr.ok && typeof unlockAchievement === 'function') unlockAchievement('first_socket');
          setTimeout(() => { if (game?.serviceId === 'smith' && uiState.smithFx && Date.now() - uiState.smithFx.at >= 1500) { uiState.smithFx = null; if (typeof renderService === 'function') renderService('smith'); } }, 1650);
        }
      } catch {}
      if (msg.profile) { applyAuthoritativeProfile(msg.profile, { scope: profileScope }); if (authScopeIsCurrent(profileScope) && Number.isInteger(msg.revision)) serverRevision = msg.revision; }
      if (game && Number.isFinite(msg.hp)) { game.player.hp = msg.hp; game.player.maxHp = msg.maxHp; game.player.mana = msg.mana; game.player.maxMana = msg.maxMana; }
      const r = msg.result || {};
      if (!msg.ok) toastSafe(msg.message || 'Ação recusada pelo servidor.', 4500);
      else if (msg.action === 'fortify') toastSafe(r.ok ? 'Fortificação +' + r.after + ' sucesso!' : (r.after < r.before ? 'Falhou! Caiu para +' + r.after + '.' : 'Falhou! Material perdido.'), 4500);
      else if (msg.action === 'removeGem') toastSafe(r.ok ? 'Gema removida com sucesso!' : 'A gema quebrou ao remover.', 4500);
      else if (msg.action === 'socketGem') toastSafe('Gema encaixada!', 3500);
      else if (msg.action === 'synthesize') toastSafe('Gema sintetizada para o nível ' + r.gemLevel + '!', 3500);
      else if (msg.action === 'food') toastSafe('Banquete: +55% de HP.', 3500);
      else if (msg.action === 'useReturnScroll' && !msg.duplicate) toastSafe('Pergaminho de Retorno: você voltou para ' + (r.cityName || 'a cidade') + '.', 4000);
      else if (msg.action === 'expandChest') toastSafe('Baú expandido para ' + r.capacity + ' espaços!', 3500);
      else if (msg.action === 'expandPetInventory') toastSafe('Inventário do pet expandido para ' + r.capacity + ' espaços!', 3500);
      else if (msg.action === 'petDeposit') toastSafe('Item guardado no inventário seguro do pet.', 3000);
      else if (msg.action === 'petWithdraw') toastSafe('Item retirado para a mochila.', 3000);
      else if (msg.action === 'petAllocateAttr') toastSafe('Atributo do pet aumentado.', 3000);
      else if (msg.action === 'petResetAttrs' && !msg.duplicate) toastSafe(r.changed===false?'Pet já está sem pontos distribuídos.':'Pontos do pet resetados. '+(r.refunded||0)+' pontos livres para redistribuir.',4200);
      else if (msg.action === 'petSelect') toastSafe('Pet chamado.', 2500);
      else if (msg.action === 'petRecall') toastSafe('Pet recolhido.', 2500);
      if (typeof saveGame === 'function') saveGame(true);
      if (typeof updateHud === 'function') updateHud();
      refreshInventoryPanels();
      if (typeof updatePetHud === 'function') updatePetHud();
      if (typeof renderPets === 'function' && !document.getElementById('petsPanel')?.classList.contains('hidden')) { renderPets(); if (msg.action === 'petResetAttrs') document.querySelector('[data-pet-reset]')?.focus?.(); }
    }
    else if (msg.type === 'skillRain') {
      // PvE: conjurador ja previu o circulo. Duelo: servidor manda e os
      // dois veem (conjurador nao previu circulo no caminho de duelo).
      if (game && (msg.duel || msg.casterId !== myId)) {
        const telegraph = (msg.telegraphMs || 450) / 1000;
        for (let h = 0; h < (msg.hits || 5); h++)
          game.telegraphs.push({ x: msg.x, y: msg.y, r: msg.r || 170, timer: telegraph + h * ((msg.intervalMs || 750) / 1000), duration: telegraph + h * ((msg.intervalMs || 750) / 1000), friendly: true, rain: msg.kind, damage: 0, color: msg.kind === 'arrows' ? '132,204,22' : msg.kind === 'iceMeteor' ? '125,211,252' : '192,132,252' });
        if (msg.kind === 'iceMeteor' && typeof spawnIceMeteorFx === 'function') spawnIceMeteorFx(msg.x, msg.y, msg.r || 220);
      }
    }
    else if (msg.type === 'playerSlow') {
      if (game && Date.now() >= (game.player?.petSlowImmuneUntil || 0)) { game.duelSlowUntil = Date.now() + (msg.durationMs || 0); game.duelSlowFactor = msg.factor || 0.45; }
    }
    else if (msg.type === 'duelProjectile') {
      if (game && Array.isArray(game.projectiles)) game.projectiles.push({ x: msg.x, y: msg.y, vx: msg.vx, vy: msg.vy, damage: 0, crit: false, r: msg.r || 7, life: (msg.lifeMs || 1100) / 1000, explode: msg.explode || 0, slow: 0, color: msg.explode ? '#fb923c' : '#d9f99d', kind: 'duel', skill: true, visualOnly: true, casterId: msg.casterId, ownerIsMe: msg.casterId === myId, hit: new Set() });
    }
    else if (msg.type === 'skillRect') {
      if (game && msg.casterId !== myId && typeof spawnBladeDanceFx === 'function')
        spawnBladeDanceFx(msg.x, msg.y, msg.angle || 0, msg.length || 356, msg.width || 190);
    }
    else if (msg.type === 'skillAck') {
      if (msg.seq != null) pendingSkillPredictions.delete(msg.seq);
      if (game?.player && typeof msg.petFreeSkill === 'boolean') game.player.petFreeSkill = msg.petFreeSkill;
      // Buff da skill vem no priestBuff/vitals logo depois; ack nao limpa
      // predicao de buff que o servidor ainda vai confirmar.
    }
    else if (msg.type === 'skillRejected') {
      rollbackSkillPrediction(msg);
      toastSafe(msg.message || 'Habilidade recusada pelo servidor.', 4000);
    }
    else if (msg.type === 'friends') { friendsState = msg.friends || {code:null,friends:[]}; renderSocial(); }
    else if (msg.type === 'inspectPlayer') applyInspectMessage(msg);
    else if (msg.type === 'partyInvite') showPartyInvite(msg);
    else if (msg.type === 'partyItemOffer') showPartyItemOffer(msg);
    else if (msg.type === 'partyItemResult') {
      if (msg.status === 'sent' && msg.removedItemId) {
        const localItem = (game?.player?.inventory || []).find(i => i.id === msg.removedItemId);
        const key = localItem?.stackable ? stackKeyOf(localItem) : null;
        sentPartyItems.set(msg.removedItemId, { at: Date.now(), key, quantity: msg.removedQuantity || msg.quantity || 1 });
      }
      if (msg.profile) { applyAuthoritativeProfile(msg.profile, { scope: profileScope }); if (authScopeIsCurrent(profileScope) && msg.revision != null) serverRevision = msg.revision; }
      if (msg.message) toastSafe(msg.message, 4200);
      renderPanel(); renderSocial();
    }
    else if (msg.type === 'party') {
      const hadTarget = partyTarget?.netId;
      party = msg.party; partyTarget = party?.target || null;
      renderPanel(); renderSocial();
      if (partyTarget && partyTarget.netId !== hadTarget && typeof sfx === 'function') sfx('partyMark');
      if (party && !hadTarget && !partyTarget) toastSafe('Party com ' + party.members.length + ' jogadores.');
    }
    else if (msg.type === 'attackAck') { /* ack confirma intent; suppress segue cobrindo voo local */ }
    else if (msg.type === 'profileSaved') {
      // Aba online de build antigo (ex.: sem a classe Espadachim)
      // recarrega uma vez ao receber perfil do servidor novo.
      if (checkBuildHandshake(msg)) return;
      // Perfil autoritativo junto: aplica merge, nunca so a revisao (snapshot
      // velho com revisao nova apagava item/XP no proximo PUT).
      if (msg.profile) { applyAuthoritativeProfile(msg.profile, { scope: profileScope }); if (authScopeIsCurrent(profileScope)) serverRevision = msg.revision; }
      // sem perfil: revisao nao avanca, proximo PUT mescla via 409 sem perder
      syncStatus = 'Conta salva no servidor'; renderPanel();
    }
    else if (msg.type === 'accountCompletionRequired') {
      // Sessao restrita: token e login lembrado ficam; volta para a
      // tela completar cadastro sem apagar progresso.
      if (msg.requestId) rejectPendingOp(msg.requestId, 'Complete seu cadastro para jogar.');
      const user = typeof currentAuthUser === 'function' ? currentAuthUser() : null;
      if (user) mirrorServerSession({ ...user, profileComplete: false, missingFields: msg.missingFields || user.missingFields || [] });
      syncStatus = 'Complete seu cadastro para jogar';
      intentionalClose = true;
      try { ws?.close(); } catch {}
      ws = null; myId = null; joinedFor = null;
      if (typeof closePanels === 'function') closePanels();
      ['hud','skills','minimapWrap','topInfo','bossHud','targetHud','tutorialBox','domeCountdown'].forEach(id => document.getElementById(id)?.classList.add('hidden'));
      document.getElementById('deathScreen')?.classList.add('hidden');
      document.getElementById('startScreen')?.classList.remove('hidden');
      if (typeof game !== 'undefined') game = null;
      if (typeof buildClassChoices === 'function') buildClassChoices();
      toastSafe('Complete seu cadastro para jogar.', 6000);
      renderPanel(true);
    }
    else if (msg.type === 'sessionReplaced' && msg.silent) {
      // Clone silencioso mesmo token: sem modal, sem apagar token.
      // Fila silenciosa: fencing do servidor segura ate o dono calar
      // ou esta aba voltar ao primeiro plano (foreground).
      silentSuperseded = true; intentionalClose = false; authFailed = false; sessionReplacedFlag = false;
      learnOwnerEpoch(msg);
      connectionStatus = 'reconectando'; renderPanel(true);
    }
    else if (msg.type === 'joinDeferred') {
      silentSuperseded = true; intentionalClose = false; authFailed = false; sessionReplacedFlag = false;
      learnOwnerEpoch(msg);
      connectionStatus = 'outra aba está jogando nesta conta'; renderPanel(true);
      showTakeoverButton(); // Beta 4.36: manual so pelo clique Jogar aqui
    }
    else if (msg.type === 'sessionReplaced') {
      showSessionReplaced(msg.message, msg.reasonCode || msg.reason);
    }
    else if (msg.type === 'authError') {
      if (msg.reasonCode) { showSessionReplaced(msg.message, msg.reasonCode); return; }
      authFailed = true; connectionStatus = 'conta não autenticada'; clearRememberedSessionIfMatches(serverToken); serverToken = null;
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
    else if (msg.type === 'guildError' || msg.type === 'marketError' || msg.type === 'duelError') {
      if (msg.requestId) rejectPendingOp(msg.requestId, msg.message);
      else toastSafe(msg.message || 'Servidor recusou o pedido.');
      if (msg.type === 'duelError' && pendingDuelOut) pendingDuelOut = null;
      renderPanel(true);
    }
    else if (msg.type === 'marketState' || msg.type === 'marketListings') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      applyOnlineCount(msg);
      applyMarketState(msg.listings || msg.market?.listings || [], msg.glorys ?? msg.market?.glorys,
        { marketSeq: marketSeqOfMsg(msg) });
    }
    else if (msg.type === 'marketChanged') {
      // Rede de seguranca: aviso sem vitrine (caminho antigo) pede o
      // estado completo na hora, sem relogar nem reabrir o Vendedor.
      requestMarketSync();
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
        applyGlorysBalance(msg.glorys);
        applyMarketState(marketListings, msg.glorys, { marketSeq: marketSeqOfMsg(msg) });
        if (typeof uiState !== 'undefined') uiState.marketTab = 'mine';
        toastSafe('Anúncio no ar: ' + itemLabel(listing.item, listing.quantity) + ' por ' + listing.priceGlorys +
          ' Glorys. Já está em Meus anúncios e na vitrine À venda para os outros jogadores, em tempo real.', 6500);
        if (typeof renderService === 'function' && game?.serviceId === 'vendor') renderService('vendor');
      }
    }
    else if (msg.type === 'marketCancelled' || msg.type === 'listingCancelled') {
      const cancelledSeq = marketSeqOfMsg(msg);
      if (cancelledSeq !== null && cancelledSeq > marketSeqSeen) marketSeqSeen = cancelledSeq;
      const op = findPendingOp(o => o.requestId === msg.requestId || o.listingId === msg.listingId);
      if (op) finishPendingOp(op.requestId);
      if (msg.lootGuardId) recordLootAck(msg.lootGuardId);
      const listing = marketListings.find(l => l.id === msg.listingId) || normalizeServerListing(msg.listing);
      marketListings = marketListings.filter(l => l.id !== msg.listingId);
      marketNewIdSet.delete(msg.listingId); syncMarketNewUi();
      if (game && game.market) {
        game.market.listings = (game.market.listings || []).filter(l => l.id !== msg.listingId);
        if (typeof originalSaveMarketData === 'function') originalSaveMarketData(game.market);
        else saveMarketData(game.market);
      }
      applyGlorysBalance(msg.glorys);
      toastSafe('Anúncio cancelado e item devolvido pelo servidor.');
      renderPanel(true);
    }
    else if (msg.type === 'glorysBuyOrder') { if (Number.isInteger(msg.glorys)) applyGlorysBalance(msg.glorys); if (typeof loadGlorysBuyMine === 'function') loadGlorysBuyMine(); }
    else if (msg.type === 'npcPotionBought') {
      const op = findPendingOp(o => msg.requestId && o.requestId === msg.requestId);
      if (op) finishPendingOp(op.requestId);
      applyGlorysBalance(msg.glorys);
      if (msg.profile) { applyAuthoritativeProfile(msg.profile, { scope: profileScope }); if (authScopeIsCurrent(profileScope) && Number.isInteger(msg.revision)) serverRevision = msg.revision; }
      else if (Array.isArray(msg.potionStacks)) reconcilePotionStacks(msg.potionStacks);
      if (msg.lootGuardId) recordLootAck(msg.lootGuardId);
      if (game?.player) {
        if (typeof saveGame === 'function') saveGame(true);
        if (typeof updateHud === 'function') updateHud();
        refreshInventoryPanels();
      }
      toastSafe((msg.kind === 'potMp' ? 'Poção de Mana' : 'Poção de HP') + ' x' + msg.quantity +
        ' comprada por ' + msg.priceGlorys + ' Glorys' + (msg.destination === 'chest' ? ' (foi para o baú)' : msg.destination === 'inventory+chest' ? ' (dividido entre mochila e baú)' : '') + '. Saldo: ' + msg.glorys + ' Glorys.', 5200);
      if (typeof sfx === 'function') sfx('trade');
      if (typeof renderService === 'function' && game?.serviceId === 'vendor' &&
          !document.getElementById('servicePanel')?.classList.contains('hidden')) renderService('vendor');
    }
    else if (msg.type === 'glorysCredited') { if (game?.market) game.market.glorys = msg.glorys; if (game?.account) game.account.glorys = msg.glorys; toast('Você recebeu ' + msg.amount + ' Glorys. Saldo: ' + msg.glorys + ' Glorys.'); if (typeof renderService === 'function' && !document.getElementById('servicePanel')?.classList.contains('hidden')) renderService('vendor'); }
    else if (msg.type === 'marketSold') applyMarketSold(msg);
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
    else if (msg.type === 'bossContribution') applyContribution(msg.contribution || msg);
    else if (msg.type === 'bossChest') applyBossChest(msg.bossChest || msg);
    else if (msg.type === 'bossChestReward' || msg.type === 'bossChestClaimed') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      if (bossChest) bossChest.claimed = true;
      if (msg.profile) {
        // Perfil autoritativo ja contem o loot: aplicar uma vez, sem somar
        // reward por cima (potion/stack duplicava ou sumia no sync).
        applyAuthoritativeProfile(msg.profile, { scope: profileScope });
        if (authScopeIsCurrent(profileScope) && Number.isInteger(msg.revision)) serverRevision = msg.revision;
        recordLootAck(msg.lootGuardId);
        const rewardId = msg.reward?.rewardId || msg.rewardId || (msg.chestId ? 'boss-chest:' + msg.chestId : null);
        if (rewardId) markRewardApplied(rewardId);
        if (typeof saveGame === 'function') saveGame(true);
        refreshInventoryPanels(); queueProfileSync();
      } else {
        applyReward(msg.reward || msg, { rewardId: msg.rewardId || (msg.chestId ? 'boss-chest:' + msg.chestId : null) });
      }
      toastSafe('Baú do Chefe aberto com confirmação do servidor.' + (msg.destination === 'chest' ? ' Item foi para o baú da cidade.' : msg.destination === 'inventory+chest' ? ' Item dividido entre mochila e baú.' : msg.destination === 'inventory' ? ' Item foi para a mochila.' : ''));
      renderPanel(true);
    }
    else if (msg.type === 'reward') applyReward(msg.reward || msg, { partyEligible: !!msg.partyXpEligible });
    else if (msg.type === 'dropClaimed' || msg.type === 'dropPickupConfirmed') {
      if (msg.requestId) finishPendingOp(msg.requestId);
      if (game && msg.dropId) game.drops = game.drops.filter(d => d.dropId !== msg.dropId);
      if (msg.profile) {
        applyAuthoritativeProfile(msg.profile, { scope: profileScope });
        if (authScopeIsCurrent(profileScope) && Number.isInteger(msg.revision)) serverRevision = msg.revision;
        recordLootAck(msg.lootGuardId);
        if (msg.reward?.rewardId) markRewardApplied(msg.reward.rewardId);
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
      const potionCount = /Poção de HP/.test(label) && game ? ' Agora você tem ' + bagPotionQty('potHp') + ' na mochila.' :
        /Poção de Mana/.test(label) && game ? ' Agora você tem ' + bagPotionQty('potMp') + ' na mochila.' : '';
      const destinationText = msg.destination === 'chest' ? ' Foi para o baú da cidade.' :
        msg.destination === 'inventory+chest' ? ' Dividido entre mochila e baú.' :
        msg.destination === 'inventory' ? ' Foi para a mochila.' : '';
      toastSafe('Pegou ' + label + '.' + destinationText + potionCount);
    }
    else if (msg.type === 'dropRejected') {
      if (msg.requestId) rejectPendingOp(msg.requestId, msg.message || 'Servidor não liberou esse drop.');
      else toastSafe(msg.message || 'Servidor não liberou esse drop.');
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
        const duration = Math.max(.2, (msg.durationMs || msg.chargeMs || 900) / 1000);
        const hitRange = msg.hitRange || msg.r || 90;
        // Autoataque: circulo centrado no MOB (range real do golpe), nao no
        // snapshot do jogador. Sair do circulo evita; fugir alem da margem
        // cancela a carga no servidor (monsterTelegraphCancel).
        game.telegraphs = game.telegraphs.filter(t => !(t.monster === m && t.autoAttack));
        game.telegraphs.push(msg.ranged
          ? { shape: 'line', x: msg.mx, y: msg.my, x2: msg.targetX ?? msg.x, y2: msg.targetY ?? msg.y, line: true, width: 42, timer: duration, duration, monster: m, color: '192,132,252', patternId: 'onlineShot', label: 'TIRO', damageMult: 0, snapshotX: msg.targetX ?? msg.x, snapshotY: msg.targetY ?? msg.y, threatened: false, autoAttack: true, hitRange, cancelRange: hitRange + 95 }
          : { shape: 'circle', x: msg.mx ?? msg.x, y: msg.my ?? msg.y, r: hitRange, timer: duration, duration, monster: m, color: '239,68,68', patternId: 'onlineStrike', label: 'GOLPE', damageMult: 0, snapshotX: msg.targetX ?? msg.x, snapshotY: msg.targetY ?? msg.y, threatened: false, autoAttack: true, hitRange, cancelRange: hitRange + 58 });
        m.attackStartedAt = Date.now(); m.attackImpactAt = Date.now() + duration * 1000; m.attackAnimUntil = m.attackImpactAt + 340;
        m.charging = true; m.chargeUntil = m.attackImpactAt;
        if (Number.isFinite(msg.mx) && Number.isFinite(msg.my)) { m.x = msg.mx; m.y = msg.my; m.netX = msg.mx; m.netY = msg.my; }
      }
    }
    else if (msg.type === 'monsterAttackInstant') {
      const m = monsterByNetId(msg.netId);
      if (m && game && Array.isArray(game.telegraphs)) {
        game.telegraphs = game.telegraphs.filter(t => !(t.monster === m && t.autoAttack));
        m.attackStartedAt = Date.now(); m.attackImpactAt = Date.now(); m.attackAnimUntil = Date.now() + 340;
        m.charging = false; m.chargeUntil = 0; m.pendingAttack = null;
        if (Number.isFinite(msg.mx) && Number.isFinite(msg.my)) { m.x = msg.mx; m.y = msg.my; m.netX = msg.mx; m.netY = msg.my; }
        if (Number.isFinite(msg.targetX) && Number.isFinite(msg.targetY)) m.faceAngle = Math.atan2(msg.targetY - m.y, msg.targetX - m.x);
      }
    }
    else if (msg.type === 'monsterTelegraphCancel') {
      const m = monsterByNetId(msg.netId);
      if (m && game && Array.isArray(game.telegraphs)) {
        game.telegraphs = game.telegraphs.filter(t => !(t.monster === m && t.autoAttack));
        m.charging = false; m.chargeUntil = 0; m.attackImpactAt = 0;
        m.attackAnimUntil = Math.min(m.attackAnimUntil || 0, Date.now() + 160);
      }
    }
    else if (msg.type === 'enemyProjectile') {
      if (game && Array.isArray(game.enemyProjectiles)) game.enemyProjectiles.push({ x: msg.x, y: msg.y, vx: msg.vx, vy: msg.vy, r: msg.r || 10, life: (msg.lifeMs || 1600) / 1000, damage: 0, visualOnly: true, sourceMonsterId: msg.sourceMonsterId || msg.sourceMonsterNetId || null, sourceMonsterNetId: msg.sourceMonsterNetId || msg.sourceMonsterId || null, color: '#c084fc' });
    }
    else if (msg.type === 'monsterHp' || msg.type === 'monsterState') {
      const m = monsterByNetId(msg.netId);
      if (m && (!m.dead || +msg.hp > 0)) {
        if (+msg.hp > 0) m.dead = false; // respawn que nao vimos revive aqui
        if (Number.isFinite(+msg.hp)) m.hp = +msg.hp;
        if (Number.isFinite(+msg.maxHp)) m.maxHp = +msg.maxHp;
        if (Number.isFinite(+msg.x) && Number.isFinite(+msg.y) && !msg.returning) setMonsterNetTarget(m, +msg.x, +msg.y);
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
      if (msg.buffs) applyBuffSync(msg);
      if (pendingElixirUse && msg.requestId === pendingElixirUse.requestId) { elixirUseInFlight = false; pendingElixirUse = null; }
      if (msg.requestId) rejectPendingOp(msg.requestId, msg.message);
      else { toastSafe(msg.message || 'Erro do servidor.'); logSystem(msg.message || 'Erro do servidor.'); }
    }
  }
  function scheduleReconnect(reason) {
    if (!game || authFailed || intentionalClose) return;
    if (reason) nextReconnectReason = reason;
    clearTimeout(reconnectTimer);
    // Beta 4.36: retry silencioso atravessa os 90s sem queimar
    // agendamento. Oculto nao consome tentativa: pausa e o
    // visibilitychange reagenda. Sem teto de tentativas; o ritmo
    // afrouxa ate 15s e o botao Jogar aqui fica disponivel.
    if (silentSuperseded) {
      if (!silentRetryStartedAt) silentRetryStartedAt = Date.now();
      if (document.hidden) { connectionStatus = 'outra aba está jogando nesta conta'; renderPanel(true); return; }
      silentRetryCount++;
      const delay = Math.min(15000, 4000 + silentRetryCount * 1500) + Math.random() * 500;
      connectionStatus = 'outra aba está jogando nesta conta';
      renderPanel(true);
      const genSilent = connectGeneration;
      reconnectTimer = setTimeout(() => {
        if (genSilent !== connectGeneration) return;
        if (document.hidden) { scheduleReconnect('silent-retry'); return; } // oculto nao queima: reagenda ao voltar
        joinedFor = null; connect('silent-retry');
      }, delay);
      return;
    }
    reconnectAttempts++;
    const delay = fastReconnectNext ? 250 + Math.random() * 1000 : Math.min(5000, 2000 * Math.pow(2, reconnectAttempts - 1)) + Math.random() * 1000; fastReconnectNext = false;
    connectionStatus = 'reconectando em ' + Math.ceil(delay / 1000) + 's';
    renderPanel(true);
    const gen = connectGeneration;
    reconnectTimer = setTimeout(() => { if (gen !== connectGeneration) return; joinedFor = null; connect(); }, delay);
  }
  async function connect(reason) {
    if (reason) nextReconnectReason = reason;
    if (!game || joinedFor === game.player) return;
    if (connectInFlight) { connectQueued = true; return; } // corrida startGame/online nao perde o pedido
    connectInFlight = true;
    try { return await connectInner(); }
    finally { connectInFlight = false;
      if (connectQueued) { connectQueued = false; joinedFor = null; connect(); } }
  }
  async function connectInner() {
    if (ws && (ws.readyState === 0 || ws.readyState === 1)) return;
    const gen = connectGeneration, playerAtStart = game.player;
    joinedFor = game.player;
    intentionalClose = false;
    connectionStatus = 'conectando';
    renderPanel(true);
    // Beta 4.35: reconexao nao espera PUT de perfil. PUT lento/409 em
    // loop atrasava o join 36-53s e ele chegava como clone roubando a
    // sessao. Sync segue em paralelo, merge do servidor protege.
    syncProfileNow().catch(() => false);
    if (!game || gen !== connectGeneration || joinedFor !== game.player || game.player !== playerAtStart) return; // pedido novo entra pela fila
    game.monsters.forEach((m, i) => { if (!m.netId) m.netId = 'm' + i; });
    const proto = location.protocol === 'https:' ? 'wss:' : 'ws:';
    const socketScope = captureAuthScope();
    const socket = new WebSocket(proto + '//' + location.host + '/ws');
    ws = socket; lastHb = 0; lastHbAckSentAt = 0; // sequencia heartbeat reinicia por conexao/servidor
    // Sem timeout, socket preso em CONNECTING (servidor acordando/rede
    // morta) nunca dispara close, nunca reconecta e isConnecting bloqueia
    // dano/coleta/guild para sempre. 15s cobre wake do plano gratuito.
    const connectTimeout = setTimeout(() => {
      if (ws === socket && !myId) { try { socket.close(); } catch {} }
    }, 15000);
    socket.addEventListener('close', () => clearTimeout(connectTimeout), { once: true });
    socket.onopen = () => { if (ws !== socket) return; socketOpenedAt = Date.now(); lastServerMessageAt = Date.now();
      if (!game) return;
      const p = game.player, user = typeof currentAuthUser === 'function' ? currentAuthUser() : null;
      const pet = typeof ensurePetState === 'function' ? ensurePetState() : null;
      // HP/nivel nao vao como verdade. Servidor deve carregar personagem pela conta e slot.
      const takeoverConfirmed = takeoverConfirmedNext === true && nextReconnectReason === 'manual-takeover';
      takeoverConfirmedNext = false; // uso unico, so o clique arma
      send({ type: 'join', token: serverToken, tabId: TAB_ID, reconnectReason: nextReconnectReason, ownerEpoch, ownerBootId,
        ownerLease: ownerLease && ownerLeaseToken === serverToken ? ownerLease : undefined,
        takeoverConfirmed: takeoverConfirmed || undefined, buildId: BUILD_ID, buildSeq: BUILD_SEQ, updateRejoinToken: pendingUpdateRejoinToken || undefined, account: user ? user.login : '', slotIndex: p.slotIndex,
        name: p.name, classId: p.classId, createdAt: p.createdAt || null, predicted: { x: p.x, y: p.y }, x: p.x, y: p.y,
        facing: typeof anim24QuantizeAngle==='function'?anim24QuantizeAngle(p.facing||0):p.facing||0, moveAngle: typeof anim24QuantizeAngle==='function'?anim24QuantizeAngle(p.moveAngle ?? p.facing ?? 0):p.moveAngle ?? p.facing ?? 0, aimAngle: p.aimAngle ?? p.facing ?? 0,
        petType: pet?.type || null, petX: pet?.x || p.x, petY: pet?.y || p.y,
        petFacing: pet?.facing || 0, petMoving: !!pet?.moving,
        petAttacking: !!pet && Date.now() < pet.attackAnimUntil });
    };
    socket.onmessage = e => { if (ws !== socket) return; lastServerMessageAt = Date.now(); try { const msg = JSON.parse(e.data);
      if (msg?.type === 'heartbeat') { if (Number.isInteger(msg.hb) && msg.hb > lastHb) lastHb = msg.hb;
        if (lastHb > 0 && Date.now() - lastHbAckSentAt >= 1000) { lastHbAckSentAt = Date.now(); send({ type: 'hbAck', hb: lastHb }); } return; } // Beta 4.35: ack dedicado sempre, jogando ativo tambem
      if (msg?.type === 'sessionReplaced' && watchdogClosedSockets.has(socket)) return;
      onMessage(msg, socketScope); } catch {} };
    socket.onerror = () => { if (ws !== socket) return; connectionStatus = 'erro de conexão'; renderPanel(true); };
    socket.onclose = event => { if (typeof setDailyXpBonusServerState === 'function') setDailyXpBonusServerState(null);
      if (ws !== socket) return; // socket substituido: nao mexe na sessao nova
      ws = null;
      if (game) game.petServerAuthoritative = false;
      const wasOnline = !!myId;
      myId = null; party = null; partyTarget = null; remotes.clear(); syncRequestedFor = null; activeDuel = null; pendingDuelOut = null; serverOnlineCount = null;
      itemActionInFlight = false; clearTimeout(itemActionTimer); itemActionTimer = null; // disconnect nao trava o Ferreiro
      resetAutoAttackState(); // Pro nao vaza entre contas/sessoes
      // Guild/mercado/duelo nao sao apagados no disconnect. Duelo ativo fica aguardando servidor.
      connectionStatus = authFailed ? 'conta não autenticada' : 'desconectado';
      const durationMs = welcomeAt ? Date.now() - welcomeAt : (socketOpenedAt ? Date.now() - socketOpenedAt : 0);
      if (durationMs >= 60000) reconnectAttempts = 0; // conexao estavel zera backoff; queda rapida mantem e cresce
      welcomeAt = 0; socketOpenedAt = 0;
      const closeCode = event?.code || 1006;
      if (closeCode === 4004 || silentSuperseded) { silentSuperseded = true; intentionalClose = false; authFailed = false; sessionReplacedFlag = false; connectionStatus = 'reconectando'; }
      else if ((closeCode === 4001 || closeCode === 4003) && !watchdogClosedSockets.has(socket) && !authFailed) showSessionReplaced('', closeCode === 4003 ? 'auth-required' : 'same-account');
      else if (wasOnline && game && !authFailed && !intentionalClose && closeCode !== 1012) { const intent = lastCloseIntent && lastCloseIntent.socket === socket ? lastCloseIntent : null; const reason = String(event?.reason || intent?.reason || '').slice(0, 60); const secs = Math.max(0, Math.round(durationMs / 1000)); // Beta 4.36: motivo do vigia nao e sobrescrito
        silentReconnectRecovered = true;
        pendingDisconnectNotice = { code: closeCode, reason, secs, at: Date.now(), announced: false };
        clearTimeout(pendingDisconnectTimer);
        pendingDisconnectTimer = setTimeout(() => { if (!myId && pendingDisconnectNotice && !pendingDisconnectNotice.announced) { pendingDisconnectNotice.announced = true; silentReconnectRecovered = false;
          toastSafe('Conexão caiu. Reconectando sem apagar guild, anúncios ou baú.', 5200);
          logSystem('Conexão caiu (código ' + pendingDisconnectNotice.code + (pendingDisconnectNotice.reason ? ', ' + pendingDisconnectNotice.reason : '') + ', durou ' + pendingDisconnectNotice.secs + 's). Reconectando...'); } }, WS_SILENT_RECONNECT_MS); }
      renderPanel(true);
      scheduleReconnect(silentSuperseded ? 'silent-retry' : 'socket-close');
    };
  }

  const originalStartGame = startGame;
  startGame = function (player) {
    resetAutoAttackState(); // conta/personagem novo: welcome restaura
    connectGeneration++; clearTimeout(reconnectTimer); silentSuperseded = false; silentRetryCount = 0; silentRetryStartedAt = 0; takeoverConfirmedNext = false; nextReconnectReason = 'start-game';
    if (ws) { intentionalClose = true; try { ws.close(); } catch {} ws = null; }
    joinedFor = null; myId = null; remotes.clear(); serverOnlineCount = null;
    originalStartGame(player);
    authFailed = false; intentionalClose = false;
    party = null; partyTarget = null; activeDuel = null; pendingDuelOut = null;
    bossChest = null; bossContribution = null; correction = null; pendingDeath = null; predictedBySeq.clear();
    guildState = game.guild && game.guild.server ? game.guild : null;
    recoverPendingOps();
    const gen = connectGeneration; setTimeout(() => { if (gen === connectGeneration) connect('start-game'); }, 50);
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
    if (kind === 'pet' && serverProtocol >= 2) return; // IA do servidor ataca; cliente nao duplica dano do pet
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
  die = function (source, serverDeathLog) {
    const dead = game && game.player ? { name: game.player.name, slotIndex: game.player.slotIndex } : null;
    if (pendingDeath) { clearTimeout(pendingDeath.timer); pendingDeath = null; }
    const result = originalDie(source, serverDeathLog);
    if (!PERMADEATH_ENABLED || serverPermadeathEnabled === false) {
      // Sem permadeath: originalDie ja voltou para a cidade cheio (solo/
      // degradacao) ou o respawn do servidor cuidou disso. Party, guild,
      // anuncios e personagem ficam; nada de playerDead para o servidor.
      activeDuel = null; pendingDuelOut = null;
      queueProfileSync(true);
      renderPanel(true);
      return result;
    }
    // Permadeath apaga personagem. Conta, bau, guild, anuncios e pets ficam no perfil/conta.
    party = null; partyTarget = null; activeDuel = null; pendingDuelOut = null;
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
    const range = p.classId === 'warrior' ? 240 : p.classId === 'priest' ? 420 : p.classId === 'archer' ? 762 : 680; // Arqueira 672+90, espelho do gate do servidor
    return Math.hypot(opponent.x - p.x, opponent.y - p.y) <= range && diff < .55;
  }
  function sendDuelAttack(kind, skillIndex = null, extra = {}) {
    if (!activeDuel) return false;
    if (!extra.rain && !extra.pureBuff && !duelAimOk()) { toastSafe('Mire no duelista para atacar. Sem friendly fire fora do duelo.'); return false; }
    return sendGuarded({ type: 'duelAttack', seq: ++seq, duelId: activeDuel.duelId,
      targetId: activeDuel.opponentId, kind, skillIndex, aimAngle: aimAngleNow(),
      x: extra.x, y: extra.y,
      predicted: { x: game.player.x, y: game.player.y } });
  }
  const originalBasicAttack = basicAttack;
  basicAttack = function () {
    if (painelAberto()) return; // clique atras do painel nao vira ataque manual
    if (!activeDuel && serverProtocol >= 2 && isOnline()) {
      const target = typeof aimTarget === 'function' ? aimTarget() : null;
      const sent = send({ type: 'attack', seq: ++seq, netId: target?.netId || null, targetId: target?.netId || null,
        kind: 'basic', aimAngle: aimAngleNow(), target: target ? { x: target.x, y: target.y } : null, predicted: { x: game.player.x, y: game.player.y } });
      if (sent) { const win = game.player.classId === 'warrior' ? 400 : game.player.classId === 'priest' ? 500 : 1150; suppressMonsterIntentKind = 'basic'; suppressMonsterIntentUntil = Date.now() + win; suppressMonsterIntentUntilByKind.basic = Date.now() + win; }
      return originalBasicAttack();
    }
    if (!activeDuel) return originalBasicAttack();
    if (!game || game.paused) return;
    const p = game.player, ang = aimAngleNow(), d = derived(p);
    game.attackTimer = d.rate; game.attackAnim = .34; game.attackKind = 'basic';
    p.facing = ang; p.aimAngle = ang;
    if (typeof markCombat === 'function') markCombat();
    if (typeof spawnAttackFx === 'function') spawnAttackFx(ang);
    if (p.classId === 'priest' && typeof spawnPriestBolt === 'function') {
      const opponent = remotes.get(activeDuel.opponentId);
      if (opponent) spawnPriestBolt(p.x, p.y - 18, opponent.x, opponent.y - 10, true);
    }
    if (typeof sfx === 'function') sfx('attack_' + p.classId);
    sendDuelAttack('basic');
  };
  const originalUseSkill = useSkill;
  useSkill = function (i) {
    if (painelAberto()) return;
    if (!activeDuel && serverProtocol >= 2 && isOnline()) {
      if (!game || game.paused) return;
      const p = game.player, skill = SKILLS[p.classId]?.[i];
      if (!skill) return;
      const unlock = typeof skillUnlockLevel === 'function' ? skillUnlockLevel(i, p.accelerated) : 1;
      if (p.level < unlock || game.skillCds[i] > 0 || (!p.petFreeSkill && p.mana < skill.mana)) return originalUseSkill(i);
      // Cidade: skills de buff do Sacerdote (i<=3, inclui Louvor) e a
      // Egide do Guerreiro vao ao servidor, sem dano em mob.
      if (typeof inCity === 'function' && inCity(p) && !((p.classId === 'priest' && i <= 3) || (p.classId === 'warrior' && i === 1))) return originalUseSkill(i);
      const target = typeof aimTarget === 'function' ? aimTarget() : null;
      const cursor = typeof screenToWorld === 'function' ? screenToWorld() : { x: p.x, y: p.y };
      const skillSeq = ++seq;
      const sent = send({ type: 'skill', seq: skillSeq, skillIndex: i, index: i, netId: target?.netId || null,
        targetId: target?.netId || null, kind: 'skill', aimAngle: aimAngleNow(), target: target ? { x: target.x, y: target.y } : null,
        x: cursor.x, y: cursor.y,
        predicted: { x: game.player.x, y: game.player.y } });
      if (!sent) return toastSafe('Sem conexão com o servidor agora. Habilidade não foi gasta.');
      suppressMonsterIntentKind = 'skill'; suppressMonsterIntentUntil = Date.now() + 2000; suppressMonsterIntentUntilByKind.skill = Date.now() + 2000;
      // Predicao com snapshot: skillRejected desfaz mana/cd/cura/escudo
      // e o buff fantasma com o estado autoritativo do servidor.
      const pred = { skillIndex: i, mana: p.mana, hp: p.hp, skillCd: game.skillCds[i] || 0,
        priestShieldUntil: game.priestShieldUntil || 0, egideUntil: p.egideUntil || 0, louvorUntil: p.louvorUntil || 0, heartUntil: p.heartUntil || 0, heartMult: p.heartMult || 1, petFreeSkill: !!p.petFreeSkill, predictedMana: null, predictedHp: null };
      pendingSkillPredictions.set(skillSeq, pred);
      if (pendingSkillPredictions.size > 12) pendingSkillPredictions.delete(pendingSkillPredictions.keys().next().value);
      const result = originalUseSkill(i);
      pred.predictedMana = p.mana; pred.predictedHp = p.hp;
      return result;
    }
    if (!activeDuel) return originalUseSkill(i);
    if (!game || game.paused) return;
    const p = game.player, skill = SKILLS[p.classId][i];
    const unlock = typeof skillUnlockLevel === 'function' ? skillUnlockLevel(i, p.accelerated) : 1;
    if (p.level < unlock) return toastSafe(skill.name + ' libera no nível ' + unlock + '.');
    if (game.skillCds[i] > 0) return;
    if (!p.petFreeSkill && p.mana < skill.mana) return (typeof deniedFeedback==='function'?deniedFeedback('mana','skill'+i):toastSafe('Mana insuficiente.'));
    const isRain = (i === 1 && (p.classId === 'archer' || p.classId === 'mage')) || (i === 3 && p.classId === 'mage'); // Meteoro de Gelo tambem e circulo no cursor
    const isPureBuff = (p.classId === 'priest' && (i === 1 || i === 3)) || (p.classId === 'warrior' && i === 1); // Louvor/Coracao/Egide: buff puro, sem mirar oponente
    if (!isRain && !isPureBuff && !duelAimOk()) { toastSafe('Mire no duelista para usar a habilidade nele.'); return; }
    const ang = aimAngleNow(); p.facing = ang; p.aimAngle = ang;
    game.attackAnim = .42; game.attackKind = 'skill' + i;
    if (typeof markCombat === 'function') markCombat();
    if (typeof ringFx === 'function' && typeof CLASSES !== 'undefined') ringFx(p.x, p.y, CLASSES[p.classId].color, 86 + i * 22);
    if (typeof showSkillSplash === 'function') showSkillSplash(skill);
    if (typeof spawnSkillFx === 'function') spawnSkillFx(i);
    if (typeof sfx === 'function') sfx('skill_' + p.classId);
    let sent = false;
    if (isRain) {
      const cursor = typeof screenToWorld === 'function' ? screenToWorld() : { x: p.x, y: p.y };
      sent = sendDuelAttack('skill', i, { rain: true, x: cursor.x, y: cursor.y }); // posicao do circulo; skillRain volta do servidor
    } else sent = sendDuelAttack('skill', i, { pureBuff: isPureBuff });
    if (!sent) return; // nao cobra mana/cd de skill que nem saiu
    if (p.petFreeSkill) p.petFreeSkill = false; else p.mana -= skill.mana; game.skillCds[i] = skill.cd;
    p.skillReadyAt = Array.isArray(p.skillReadyAt) ? p.skillReadyAt : [0, 0, 0, 0];
    p.skillReadyAt[i] = Date.now() + skill.cd * 1000;
    if (typeof updateHud === 'function') updateHud();
  };
  const originalUsePotion = usePotion;
  function sendUsePotion(kind) {
    if (!game || game.paused) return;
    const key = kind === 'mp' || kind === 'potMp' ? 'potMp' : 'potHp';
    const cdKey = key === 'potHp' ? 'potHpCd' : 'potMpCd';
    if ((game[cdKey] || 0) > 0) return toastSafe(key === 'potHp' ? 'Poção de HP em recarga (2s).' : 'Poção de Mana em recarga (10s).');
    // Previsao sobre a pilha destravada da mochila; vitals do servidor
    // reconcilia as pilhas exatas se o espelho local estiver velho.
    if (consumeBagPotion(key, 1)) {
      game[cdKey] = key === 'potHp' ? 2 : 10;
      if (typeof saveGame === 'function') saveGame(true);
      if (typeof updateHud === 'function') updateHud();
      refreshInventoryPanels();
    } else {
      const itemKind = key === 'potHp' ? 'potion_hp' : 'potion_mp';
      const locked = game.player.inventory.some(i => i.kind === itemKind && i.locked);
      toastSafe(locked ? 'Poção travada na mochila. Destrave para beber.' : (key === 'potHp' ? 'Sem Poção de HP na mochila.' : 'Sem Poção de Mana na mochila.'));
    }
    sendGuarded({ type: 'usePotion', kind, seq: ++seq });
  }
  usePotion = function (kind) {
    if (painelAberto()) return;
    if (serverProtocol >= 2 && isOnline()) return sendUsePotion(kind);
    return originalUsePotion(kind);
  };
  const originalUseInventoryItem = useInventoryItem;
  useInventoryItem = function (index) {
    const item = game?.player?.inventory?.[index];
    if (item?.kind === 'elixir_damage' && serverProtocol >= 2 && isOnline()) {
      // Online quem consome e aplica +30%/30min e o servidor. Nada consome
      // local antes da confirmacao; retry reusa o mesmo requestId.
      if (elixirUseInFlight) return toastSafe('Elixir aguardando confirmação do servidor.');
      if (!pendingElixirUse) pendingElixirUse = { requestId: requestId('elixir') };
      elixirUseInFlight = true;
      if (!send({ type: 'useElixir', requestId: pendingElixirUse.requestId, seq: ++seq })) {
        elixirUseInFlight = false;
        return toastSafe('Sem conexão com o servidor agora. Elixir não foi consumido.');
      }
      return;
    }
    return originalUseInventoryItem(index);
  };
  // Marcelo 2026-12-16: navegador so manda intencao. Fortify, alicate,
  // socket, sintese, comida e expansao rodam no
  // servidor (RNG e consumo la); nada muda local antes da resposta.
  function sendItemAction(action, fields = {}) {
    if (itemActionInFlight) { toastSafe('Aguardando confirmação do servidor.'); return false; }
    itemActionInFlight = true;
    if (!send({ type: 'itemAction', action, requestId: requestId('item'), seq: ++seq, ...fields })) {
      itemActionInFlight = false;
      toastSafe('Sem conexão com o servidor agora. Nada foi consumido.');
      return false;
    }
    // Timeout: resposta perdida nao trava o Ferreiro para sempre. O servidor
    // e idempotente por requestId; aqui so libera a UI e desarma.
    clearTimeout(itemActionTimer);
    itemActionTimer = setTimeout(() => {
      if (!itemActionInFlight) return;
      itemActionInFlight = false; itemActionTimer = null;
      try { if (typeof uiState !== 'undefined') uiState.smithArmedId = null; } catch {}
      toastSafe('Servidor não confirmou a tempo. Confira a mochila antes de tentar de novo.', 5200);
      refreshInventoryPanels();
    }, 12000);
    return true;
  }
  globalThis.__MP_PET_ACTION__ = function (action, fields = {}) {
    // Online a acao e do servidor sempre: se ja tem uma em voo ou a
    // conexao caiu, NAO cai no caminho local (alocava ponto local que o
    // perfil do servidor desfazia depois, parecia que o + nao funcionava).
    if (serverProtocol >= 2 && isOnline()) { sendItemAction(action, fields); return true; }
    if (isOnline() || isConnecting()) { toastSafe('Conecte ao servidor para mexer no pet.'); return true; }
    return false;
  };
  globalThis.__MP_PET_COMMAND__ = function (command, fields = {}) {
    if (serverProtocol >= 2 && isOnline()) return send({ type: 'petCommand', command, ...fields });
    if (isOnline() || isConnecting()) { toastSafe('Conecte ao servidor para comandar o pet.'); return true; }
    return false;
  };
  const originalUseInventoryItem2 = useInventoryItem;
  useInventoryItem = function (index) {
    const item = game?.player?.inventory?.[index];
    if (item && serverProtocol >= 2 && isOnline()) {
      if (item.kind === 'food') return sendItemAction('food');
      if (item.kind === 'return_scroll') return sendItemAction('useReturnScroll', { itemId: item.id });
      if (item.kind === 'chest_expansion') return sendItemAction('expandChest');
      if (item.kind === 'pet_inventory_expansion') return sendItemAction('expandPetInventory');
      if (item.kind === 'potion_hp' || item.kind === 'potion_mp') return sendUsePotion(item.kind === 'potion_hp' ? 'hp' : 'mp'); // clique bebe 1 igual Q/R
    }
    // Pergaminho nunca cai no uso local com conexao em andamento ou
    // protocolo antigo: local nao sabe de duelo e consumiria/teleportaria
    // no navegador sem o servidor. Aguarda a conexao, nada e consumido.
    if (item && item.kind === 'return_scroll' && (isOnline() || isConnecting())) {
      toastSafe('Aguardando conexão com o servidor para usar o Pergaminho de Retorno. Nada foi consumido.', 5200);
      return true;
    }
    return originalUseInventoryItem2(index);
  };
  // Ponte UI -> servidor com as assinaturas REAIS da tela (antes os
  // overrides esperavam objetos e a UI passava id/indice: itemId ia
  // undefined e fortify/socket/remove nunca funcionavam online; sintese
  // nem tinha override porque doSynthesizeGem nao existe na tela).
  if (typeof doFortifyConfirmed === 'function') {
    const originalFortify = doFortifyConfirmed;
    doFortifyConfirmed = function (id) {
      if (serverProtocol >= 2 && isOnline()) return sendItemAction('fortify', { itemId: typeof id === 'string' ? id : id?.id });
      if (isOnline()) return toastSafe('Conecte ao servidor para fortificar.');
      return originalFortify(id);
    };
  }
  if (typeof doRemoveGemConfirmed === 'function') {
    const originalRemove = doRemoveGemConfirmed;
    doRemoveGemConfirmed = function (socketIndex) {
      if (serverProtocol >= 2 && isOnline()) {
        const itemId = typeof uiState !== 'undefined' ? uiState.socketItemId : null;
        if (!itemId) return toastSafe('Escolha o equipamento do socket primeiro.');
        return sendItemAction('removeGem', { itemId, socketIndex });
      }
      if (isOnline()) return toastSafe('Conecte ao servidor para remover a gema.');
      return originalRemove(socketIndex);
    };
  }
  if (typeof doSocketGem === 'function') {
    const originalSocket = doSocketGem;
    doSocketGem = function (index) {
      if (serverProtocol >= 2 && isOnline()) {
        const gem = game?.player?.inventory?.[index];
        const itemId = typeof uiState !== 'undefined' ? uiState.socketItemId : null;
        if (!gem || gem.kind !== 'gem' || !itemId) return toastSafe('Escolha um equipamento com socket vazio.');
        return sendItemAction('socketGem', { itemId, gem: gem.gem, gemLevel: gem.gemLevel || 1 });
      }
      if (isOnline()) return toastSafe('Conecte ao servidor para encaixar a gema.');
      return originalSocket(index);
    };
  }
  const synthesizeBridge = original => function (index) {
    if (serverProtocol >= 2 && isOnline()) {
      const gem = game?.player?.inventory?.[index];
      if (!gem || gem.kind !== 'gem') return toastSafe('Ponha uma gema na bigorna.');
      return sendItemAction('synthesize', { gem: gem.gem, gemLevel: gem.gemLevel || 1 });
    }
    if (isOnline()) return toastSafe('Conecte ao servidor para sintetizar.');
    return original(index);
  };
  if (typeof doSynthesizeSmith === 'function') doSynthesizeSmith = synthesizeBridge(doSynthesizeSmith);
  if (typeof doSynthesize === 'function') doSynthesize = synthesizeBridge(doSynthesize);
  // Drop reservado para outro (5s do dono, bau de Boss 600s) nao e pegavel:
  // servidor manda ownerAccountId opaco no dropPublic. Sem pular ele, o E e
  // o clique tentavam o drop alheio e ignoravam o pegavel do lado.
  function isReservedForOther(drop) {
    if (!drop) return false;
    const protectedKey = drop.protectedOwner || (drop.item?.kind === 'character_slot' || drop.item?.kind === 'dualblade_unlock' || drop.item?.kind === 'return_scroll');
    if (!protectedKey && !(drop.reservedUntil > Date.now())) return false;
    if (drop.ownerAccountId && myAccountId) return drop.ownerAccountId !== myAccountId;
    if (drop.ownerId && myId) return drop.ownerId !== myId;
    return false;
  }
  // Marcador de drop (mundo/minimapa/mapa grande): so drop proprio ou ja
  // liberado. Reservado de outro e Chave protegida alheia nao sinalizam.
  if (typeof window !== 'undefined') window.__dropMarkerVisible = drop =>
    !!drop && !drop.claimPending && !isReservedForOther(drop) && !isDropExpired(drop);
  function isDropExpired(drop) {
    // Folga de 5s para relogio do cliente adiantado nao apagar drop valido;
    // a recusa do servidor remove o ghost de verdade.
    if (drop && (drop.protectedOwner || (drop.item?.kind === 'character_slot' || drop.item?.kind === 'dualblade_unlock' || drop.item?.kind === 'return_scroll'))) return false;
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
        if (isReservedForOther(best)) toastSafe(best.protectedOwner || (best.item?.kind === 'character_slot' || best.item?.kind === 'dualblade_unlock' || best.item?.kind === 'return_scroll') ? 'Esse item está protegido para o dono dele.' : 'Esse drop está reservado para outro jogador.');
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
  // Abrir o Vendedor pede a vitrine atual na hora (tempo real tambem
  // para quem estava pre-join ou com a tela fechada): sem relogar.
  if (typeof openService === 'function') {
    const originalOpenService = openService;
    openService = function (id) {
      const result = originalOpenService(id);
      if (id === 'vendor' && (isOnline() || isConnecting() || serverToken)) requestMarketSync();
      return result;
    };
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
  function readVendorPrice(suffix) {
    return Number(document.getElementById('marketPrice' + suffix)?.value);
  }
  if (typeof doCreatePotionListing === 'function') {
    const originalDoCreatePotionListing = doCreatePotionListing;
    doCreatePotionListing = function (kind) {
      if (!isOnline() && !isConnecting()) return originalDoCreatePotionListing(kind);
      if (onlineSystemsBlocked()) return;
      const suffix = kind === 'potHp' ? 'PotHp' : 'PotMp';
      const escrow = takePotionEscrow(kind, document.getElementById('marketQty' + suffix)?.value);
      if (!createServerListing(escrow, readVendorPrice(suffix)) && escrow) restoreEscrow(escrow);
      if (typeof refreshService === 'function') refreshService('vendor');
    };
  }
  if (typeof doCreateItemListing === 'function') {
    const originalDoCreateItemListing = doCreateItemListing;
    doCreateItemListing = function (index) {
      if (!isOnline() && !isConnecting()) return originalDoCreateItemListing(index);
      if (onlineSystemsBlocked()) return;
      const escrow = takeInventoryEscrow(index, document.getElementById('marketQty-' + index)?.value);
      if (!createServerListing(escrow, readVendorPrice('-' + index)) && escrow) restoreEscrow(escrow);
      if (typeof refreshService === 'function') refreshService('vendor');
    };
  }
  if (typeof doCreateSelectedListing === 'function') {
    const originalDoCreateSelectedListing = doCreateSelectedListing;
    doCreateSelectedListing = function () {
      if (!isOnline() && !isConnecting()) return originalDoCreateSelectedListing();
      if (onlineSystemsBlocked()) return;
      const sel = (typeof uiState !== 'undefined' && uiState.marketCreate) || { kind: 'item', index: 0 };
      const qty = Math.floor(num(document.getElementById('marketQtySel')?.value, 1));
      const priceGlorys = Number(document.getElementById('marketPriceSel')?.value);
      // Painel nao pausa o automatico: a mochila muda entre escolher,
      // clicar e confirmar. O id escolhido manda, nunca o indice
      // velho (anunciava outro item ou nada).
      const resolveSelIndex = () => {
        if (sel.kind === 'potion') return -1;
        if (sel.id) return game.player.inventory.findIndex(i => i && i.id === sel.id);
        return Number.isInteger(sel.index) ? sel.index : -1;
      };
      const selIndex = resolveSelIndex();
      const selItem = sel.kind === 'potion' ? null : game.player.inventory[selIndex];
      if (sel.kind !== 'potion' && (!selItem || (sel.id && selItem.id !== sel.id))) {
        toastSafe('O item escolhido não está mais na mochila. Nada foi anunciado. Escolha o item de novo.', 5200);
        if (typeof renderService === 'function') renderService('vendor');
        return;
      }
      if (selItem?.locked) {
        toastSafe('Item travado não pode ser anunciado. Destrave antes. Nada foi anunciado.', 5200);
        return;
      }
      const label = sel.kind === 'potion' ? (sel.potion === 'potHp' ? 'Poção de HP' : 'Poção de Mana')
        : itemLabel(selItem, qty).replace(/^\d+x /, '');
      const run = () => {
        // Re-resolve pelo id DENTRO da confirmacao: coleta/compra com
        // o modal aberto nao troca o item anunciado.
        const freshIndex = resolveSelIndex();
        const freshItem = sel.kind === 'potion' ? null : game.player.inventory[freshIndex];
        if (sel.kind !== 'potion' && (!freshItem || (sel.id && freshItem.id !== sel.id) || freshItem.locked)) {
          toastSafe('O item escolhido saiu da mochila ou travou antes de confirmar. Nada foi anunciado.', 5200);
          if (typeof renderService === 'function') renderService('vendor');
          return;
        }
        const escrow = sel.kind === 'potion' ? takePotionEscrow(sel.potion, qty) : takeInventoryEscrow(freshIndex, qty);
        if (!escrow) {
          toastSafe('Não deu para reservar o item escolhido. Nada foi anunciado.', 5200);
          if (typeof renderService === 'function') renderService('vendor');
          return;
        }
        if (!createServerListing(escrow, priceGlorys) && escrow) restoreEscrow(escrow);
        if (typeof refreshService === 'function') refreshService('vendor');
      };
      if (typeof confirmMarketCreate === 'function' && confirmMarketCreate(label, qty, priceGlorys, run)) return;
      toastSafe('Preço em Glorys inválido. Use número inteiro maior que zero, e quantidade de 1 a 100.');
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
  if (typeof doBuyListingConfirmed === 'function') {
    const originalDoBuyListingConfirmed = doBuyListingConfirmed;
    doBuyListingConfirmed = function (id) {
      if (!isOnline() && !isConnecting()) return originalDoBuyListingConfirmed(id);
      if (onlineSystemsBlocked()) return;
      const listing = currentListings().find(l => l.id === id) || (game.market.listings || []).find(l => l.id === id);
      if (!listing || listing.simulated || !listing.serverListing) {
        // Representante da pilha vendeu no meio: recusa sem debitar e
        // rerenderiza o proximo igual, nunca troca de vendedor.
        toastSafe(listing ? 'Esse anúncio não é real do servidor. Compra online só com anúncio confirmado.'
          : 'Esse anúncio já vendeu. Nada foi debitado, a vitrine foi atualizada.');
        if (typeof renderService === 'function' && game && game.serviceId === 'vendor') renderService('vendor');
        return;
      }
      buyServerListing(listing);
    };
  }
  if (typeof doAcceptOwnBySimulated === 'function') {
    const originalDoAcceptOwnBySimulated = doAcceptOwnBySimulated;
    doAcceptOwnBySimulated = function (id) {
      toastSafe('Player teste não compra. Seu anúncio vende só para outro jogador, em Glorys.');
    };
  }

  const originalDraw = draw;
  draw = function () {
    originalDraw();
    if (!game || (!remotes.size && !partyTarget && !activeDuel)) return;
    const cam = game.camera;
    ctx.save(); ctx.scale(CAMERA_ZOOM, CAMERA_ZOOM); ctx.translate(-cam.x, -cam.y); // zoom 0,75 igual ao draw base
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
      const offscreen = p.x < cam.x - 90 || p.y < cam.y - 70 || p.x > cam.x + canvas.width / CAMERA_ZOOM + 90 || p.y > cam.y + canvas.height / CAMERA_ZOOM + 130; /* margem externa pela altura do sprite/nome: parcial na borda desenha, sem pop; seta so fora de verdade */
      if (offscreen) {
        if ((inParty && game.settings.partyArrows !== false) || isDuelOpponent) {
          const sx = Math.max(cam.x + 54, Math.min(cam.x + canvas.width / CAMERA_ZOOM - 54, p.x));
          const sy = Math.max(cam.y + 74, Math.min(cam.y + canvas.height / CAMERA_ZOOM - 64, p.y));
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
      fake.x = p.x; fake.y = p.y; fake.hp = p.hp; fake.maxHp = p.maxHp; fake.radius = 23; // maxHp real do snapshot dele, barra nao usa derived local
      fake.facing = p.facing; fake.moveAngle = p.moveAngle ?? p.facing;
      fake.aimAngle = p.aimAngle ?? p.facing; fake.moving = !!p.moving;
      fake.crowdSimplify = !!(typeof wohgMobilePerf === 'function' && wohgMobilePerf() && remotes.size > 15);
      fake.guildName = p.guildName || null; fake.visualType = p.visualType || null; // so o visual publico dele, nunca o equipamento local
      fake.attrs = p.attrs || game.player.attrs; fake.equipment = game.player.equipment;
      fake.inventory = game.player.inventory;
      fake.buffUntil = game.player.buffUntil; fake.elixirUntil = game.player.elixirUntil;
      fake.remoteAnim.attacking = !!p.attacking || Date.now() < (p._attackFxUntil || 0);
      fake.remoteAnim.attackStartedAt = p._attackFxStartedAt || 0;
      fake.remoteAnim.dashing = !!p.dashing;
      fake.remoteAnim.moving = !!p.moving;
      if (p.petType && typeof drawPet === 'function') {
        const petPos = typeof petInterpPos === 'function' ? petInterpPos(p.petSnapBuf, performance.now()) : null;
        if (petPos) { p.petRx = petPos.x; p.petRy = petPos.y; }
        const petFake = p._petDrawFake || (p._petDrawFake = { seed: 1 });
        petFake.type = p.petType;
        petFake.x = p.petRx ?? p.petX ?? p.x - 54; petFake.y = p.petRy ?? p.petY ?? p.y + 34;
        petFake.facing = (p.petMoving || p.petAttacking) ? (p.petFacing || p.facing) : (petFake.facing ?? p.petFacing ?? p.facing);
        petFake.moving = petPos ? petPos.moving : !!p.petMoving;
        petFake.attackAnimUntil = p._petAttackAnimUntil || 0;
        petFake.down = !!p.petDown; petFake.level = p.petLevel || 1;
        petFake.hp = p.petHp || 0; petFake.maxHp = p.petMaxHp || 0;
        petFake.remote = true;
        if (petFake.y <= fake.y) drawPet(petFake, fake);
      }
      // Aura de nível máximo é pública no mapa: todo remoto na tela passa por
      // drawPlayer, esteja ou não na party/guild.
      drawPlayer(fake);
      if (p.petType && p._petDrawFake && p._petDrawFake.y > fake.y) drawPet(p._petDrawFake, fake); // pet na frente do dono nao some atras do sprite
      if (p.guildName && !(typeof wohgMobilePerf === 'function' && wohgMobilePerf() && remotes.size > 15)) {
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

  // Beta 4.34 vigia: stall de rede/cliente de 36-43s nao pode virar
  // auto-supersede. So reconecta apos 90s sem heartbeat/mensagem; ack
  // prova JS vivo e reconexao rapida volta sem toast/chat.
  function watchdogReconnect() {
    if (!game || !ws || ws.readyState !== 1 || !myId || !lastServerMessageAt || intentionalClose || authFailed) return;
    if (Date.now() < watchdogGraceUntil) return;
    if (Date.now() - lastServerMessageAt <= WS_WATCHDOG_MS) return;
    const staleSocket = ws; watchdogClosedSockets.add(staleSocket); fastReconnectNext = true; lastServerMessageAt = 0; nextReconnectReason = 'watchdog';
    lastCloseIntent = { code: 4000, reason: 'watchdog-silence', at: Date.now(), socket: staleSocket };
    try { staleSocket.close(4000, 'watchdog-silence'); } catch {}
    const gen = connectGeneration; setTimeout(() => { if (gen === connectGeneration && ws === staleSocket) { ws = null; myId = null; joinedFor = null; connect('watchdog'); } }, 2500);
  }
  setInterval(watchdogReconnect, 1000);
  document.addEventListener('visibilitychange', () => { if (!document.hidden) { watchdogGraceUntil = Date.now() + 10000; setTimeout(watchdogReconnect, 10000); } });
  document.addEventListener('resume', () => { watchdogGraceUntil = Date.now() + 10000; setTimeout(watchdogReconnect, 10000); });
  window.addEventListener('pageshow', () => { watchdogGraceUntil = Date.now() + 10000; setTimeout(watchdogReconnect, 10000); });
  window.addEventListener('online', () => { if (!game || intentionalClose || authFailed) return;
    if (silentSuperseded) { scheduleReconnect('silent-retry'); return; } // Beta 4.35: rede voltando nao e intencao de roubar
    if (!ws || ws.readyState === 2 || ws.readyState === 3) { clearTimeout(reconnectTimer); reconnectAttempts = 0; ws = null; myId = null; joinedFor = null; connect('online'); }
    else if (ws.readyState === 1) { if (lastHb > 0) { lastHbAckSentAt = Date.now(); send({ type: 'hbAck', hb: lastHb }); } watchdogReconnect(); } });
  document.addEventListener('visibilitychange', () => {
    // Beta 4.35: voltar ao primeiro plano nao rouba sessao. So agenda
    // o retry silencioso limitado que estava pausado oculto.
    if (!document.hidden && silentSuperseded && game && !authFailed) scheduleReconnect('silent-retry'); });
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
      seq: ++seq, clientTime: now, hbAck: lastHb,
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
    if (typeof priestBranchChoicePending === 'function' && priestBranchChoicePending()) return; // modal da vertente: Enter escolhe, nao abre chat
    const input = document.getElementById('mpChatInput');
    const editing = document.activeElement && ['INPUT', 'SELECT', 'TEXTAREA'].includes(document.activeElement.tagName);
    if (e.code === 'KeyT' && game && myId && !editing && !painelAberto()) {
      const target = (typeof hudTarget === 'function' ? hudTarget() : null) || (typeof aimTarget === 'function' ? aimTarget() : null);
      if (!party) toastSafe('Entre em uma party para marcar alvo.');
      else if (target?.netId) sendGuarded({ type: 'partyTarget', netId: target.netId, name: target.name, level: target.level });
      else if (partyTarget) sendGuarded({ type: 'partyTarget', netId: null });
      else toastSafe('Agrue ou mire um monstro para marcar para a party.');
      return;
    }
    const isEnter = e.code === 'Enter' || e.code === 'NumpadEnter';
    const editingOther = editing && document.activeElement !== input;
    if (document.activeElement === input && !chatTyping) closeChatTyping(); // foco sem Enter: revoga e a tecla segue para o jogo
    if (isEnter && game && myId && document.activeElement !== input && !editingOther && !painelAberto()) { e.preventDefault(); openChatTyping(); }
    else if (document.activeElement === input && chatTyping) {
      e.stopPropagation();
      if (isEnter) {
        const text = input.value.trim();
        if (text && Date.now() - lastChatAt > 650) {
          if (sendGuarded({ type: 'chat', text })) { lastChatAt = Date.now(); input.value = ''; scrollChatToBottom(); closeChatTyping(); }
          else toastSafe('Sem conexão: mensagem ficou no campo, tente de novo ao reconectar.');
        } else if (text) toastSafe('Chat rápido demais. Aguarde um instante.');
        else closeChatTyping();
      }
      if (e.code === 'Escape') closeChatTyping();
    }
  }, true);
  canvas.addEventListener('mousedown', e => {
    if (!e.altKey || !game || painelAberto()) return;
    const wx = e.clientX / CAMERA_ZOOM + game.camera.x, wy = e.clientY / CAMERA_ZOOM + game.camera.y;
    const target = [...remotes.values()].sort((a, b) => Math.hypot(a.x - wx, a.y - wy) - Math.hypot(b.x - wx, b.y - wy))[0];
    if (target && Math.hypot(target.x - wx, target.y - wy) < 90) {
      e.preventDefault();
      if (e.shiftKey) inviteDuel(target.id, target.name);
      else sendGuarded({ type: 'partyInvite', targetId: target.id });
    }
  }, true);

  window.__MP_TEST__ = {
    remotes,
    get party() { return party; }, partyItemSend,
    get friends() { return friendsState; }, toggleSocial, renderSocial,
    get inspect() { return inspectState; }, requestInspect, closeInspect, renderInspect, remoteAtClientPoint,
    get partyTarget() { return partyTarget; },
    get myId() { return myId; },
    get syncStatus() { return syncStatus; },
    get guild() { return guildState; },
    get marketListings() { return marketListings; },
    get marketSeq() { return marketSeqSeen; },
    get marketNewIds() { return [...marketNewIdSet]; },
    applyMarketState, requestMarketSync,
    get duel() { return activeDuel; },
    get bossChest() { return bossChest; },
    get capabilities() { return [...capabilities]; },
    syncProfileNow, mergeProfilesMonotonic, putProfileResolvingConflicts, applyBuffSync, applyAuthoritativeProfile,
    logChat, scrollChatToBottom, applyCorrection, renderPanel, onMessage,
    get chatUnread() { return chatUnread; },
    get correction() { return correction; },
    get dailyXpBonus() { return typeof currentDailyXpBonus === 'function' ? currentDailyXpBonus() : null; },
  };
})();
