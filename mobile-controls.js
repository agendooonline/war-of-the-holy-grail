/* War of the Holy Grail, Beta 4.18 (Equipe 1): controles mobile.
 *
 * Arquivo separado de proposito (STI2 V2, 3 equipes no mesmo index):
 * este modulo NAO cria protocolo novo e NAO muda regra nenhuma.
 * Ele so traduz toque em intencao que ja existe:
 *   joystick  -> touchMove/heldMoveVector (index.html), o mesmo vetor
 *                que o multiplayer manda em {type:'move'} e que o
 *                servidor quantiza em 8 direcoes e usa para desligar
 *                o automatico quando ha input manual.
 *   ataque    -> pressBasic() + mouse.down segurado (igual segurar o
 *                clique no PC; o loop do jogo repete o basico).
 *   skills    -> pressSkill(0..3)   dash -> pressDash()
 *   Q/R       -> usePotion('hp'/'mp')  (1 toque = 1 pocao da mochila,
 *                NAO desliga o automatico, igual tecla Q/R no PC)
 *   F         -> toggleAutoAttack(); engrenagem ou segurar o F abre
 *                toggleAutoAttackPanel() sem alternar.
 *   E         -> interactOrPickup() (drop/NPC perto)
 *   mira      -> escreve mouse.x/mouse.y, o canal de mira que ja
 *                existe: screenToWorld/aimTarget/aimAngleNow leem dele
 *                no momento da chamada, entao targetId + aimAngle +
 *                x/y da skill de chuva saem juntos e coerentes para o
 *                servidor autoritativo. Nenhum type de WS novo.
 *
 * Painel aberto (Beta 4.14): controles ficam inertes e o lock limpa;
 * abrir menu nao pausa nem desliga o automatico. Input manual atras
 * de painel continua travado por manualInputBlocked()/press*.
 *
 * PC intacto: deteccao combinada (pointer coarse E sem pointer fine
 * E touch E menor dimensao de celular/tablet). Notebook touchscreen
 * com mouse nao ganha controles. Mouse nos botoes e ignorado.
 *
 * Integracao (Equipe 3): ver equipe1-controles.md. Resumo: link do
 * CSS no head, script DEPOIS do script principal e do
 * multiplayer-client.js, e init opcional. Sem hook no index, o
 * fallback de captura no document assume o toque no canvas
 * preservando NPC/drop/inspect; com hook (init({canvasHook:true}) +
 * 3 linhas no index) o caminho e direto, sem fallback.
 */
(function () {
  'use strict';

  var DEADZONE = 0.22;          // fracao do raio do joystick
  var JOY_RADIUS = 44;          // px de arrasto para vetor cheio
  var LOCK_HYSTERESIS = 1.6;    // mantem lock se nao estiver muito pior
  var MANUAL_AIM_MS = 1400;     // mira arrastada vence o lock por um tempo
  var LONG_PRESS_F_MS = 450;
  var SYNC_MS = 50;

  var state = {
    inited: false, forced: null, canvasHook: false,
    active: false,          // controles visiveis e jogando
    root: null, joyEl: null, knobEl: null, lockEl: null, aimEl: null,
    buttons: {},            // data-mc -> elemento
    joyPointer: null, joyOrigin: null, joyVec: { dx: 0, dy: 0 }, joyDead: false,
    attackPointer: null, attackDead: false,
    aimPointer: null, aimPoint: null, manualAimUntil: 0,
    lockId: null, lockMob: null,
    savedMouse: null,       // mouse.x/y de antes de emprestar a mira
    mapKey: null, charKey: null,
    pressTimers: {}, cloneSig: {},
    syncTimer: null
  };

  /* ---------- helpers puros (testaveis sem DOM) ---------- */

  // Servidor quantiza movimento em 8 direcoes (server.mjs handleMove).
  // Quantizar igual no cliente evita previsao analogica brigando com a
  // correcao do servidor (rubber-band em diagonal torta).
  function quantize8(dx, dy) {
    if (!dx && !dy) return { dx: 0, dy: 0 };
    var ang = Math.round(Math.atan2(dy, dx) / (Math.PI / 4)) * (Math.PI / 4);
    return { dx: Math.cos(ang), dy: Math.sin(ang), angle: ang };
  }

  // Vetor do joystick: deadzone sem ruido (vetor zero nao desliga o
  // automatico), magnitude cheia fora da deadzone igual WASD, 8 direcoes.
  function joystickVector(dxPx, dyPx, radius) {
    var r = radius || JOY_RADIUS;
    var d = Math.hypot(dxPx, dyPx);
    if (d < r * DEADZONE) return { dx: 0, dy: 0, knobX: dxPx, knobY: dyPx, active: false };
    var q = quantize8(dxPx, dyPx);
    var kd = Math.min(d, r);
    return {
      dx: q.dx, dy: q.dy, angle: q.angle, active: true,
      knobX: dxPx / d * kd, knobY: dyPx / d * kd
    };
  }

  // Deteccao combinada: nunca so largura, nunca so pointer:coarse.
  // Notebook touchscreen com mouse: pointer fine primario -> fora.
  function isMobileUi(env) {
    if (!env) return false;
    if (env.forced === true) return true;
    if (env.forced === false) return false;
    return !!env.coarse && !env.fine && (env.maxTouchPoints || 0) > 0 &&
      Math.min(env.width || 0, env.height || 0) <= 920 &&
      Math.min(env.width || 0, env.height || 0) > 0;
  }

  // Lock: mob vivo mais perto dentro do alcance; histerese para nao
  // pular entre dois mobs; lock manual (toque no mob) vence ate morrer,
  // sair do alcance folgado ou trocar de mapa/painel/morte (limpeza fora).
  function pickLock(monsters, player, range, currentId) {
    var best = null, bestD = Infinity, current = null, currentD = Infinity;
    for (var i = 0; i < (monsters || []).length; i++) {
      var m = monsters[i];
      if (!m || m.dead) continue;
      var d = Math.hypot(m.x - player.x, m.y - player.y) - (m.radius || 0);
      if (m.id === currentId || (m.netId != null && m.netId === currentId)) { current = m; currentD = d; }
      if (d <= range && d < bestD) { best = m; bestD = d; }
    }
    if (current && currentD <= range * 1.18 && currentD <= Math.max(bestD * LOCK_HYSTERESIS, bestD + 90)) return current;
    return best;
  }

  // Dash mobile: joystick > lock/mira > facing. Nunca o canto do botao.
  function dashAimSource(joyVec, hasLockOrAim) {
    if (joyVec && (joyVec.dx || joyVec.dy)) return 'joystick';
    if (hasLockOrAim) return 'aim';
    return 'facing';
  }

  /* ---------- acesso aos globais do jogo (adaptador) ---------- */
  function gGame() { try { return typeof game !== 'undefined' ? game : null; } catch (e) { return null; } }
  function gMouse() { try { return typeof mouse !== 'undefined' ? mouse : null; } catch (e) { return null; } }
  function gTouchMove() { try { return typeof touchMove !== 'undefined' ? touchMove : null; } catch (e) { return null; } }
  function setTouchMove(v) { try { touchMove = v; } catch (e) { /* sem index carregado: nada a fazer */ } }
  function blocked() {
    try { return typeof manualInputBlocked === 'function' ? manualInputBlocked() : !gGame(); }
    catch (e) { return true; }
  }
  function panelOpen() {
    try { return typeof anyPanelOpen === 'function' && anyPanelOpen(); } catch (e) { return false; }
  }
  function call(name, arg) {
    try {
      var fn = { pressBasic: typeof pressBasic !== 'undefined' ? pressBasic : null,
        pressSkill: typeof pressSkill !== 'undefined' ? pressSkill : null,
        pressDash: typeof pressDash !== 'undefined' ? pressDash : null,
        usePotion: typeof usePotion !== 'undefined' ? usePotion : null,
        toggleAutoAttack: typeof toggleAutoAttack !== 'undefined' ? toggleAutoAttack : null,
        toggleAutoAttackPanel: typeof toggleAutoAttackPanel !== 'undefined' ? toggleAutoAttackPanel : null,
        interactOrPickup: typeof interactOrPickup !== 'undefined' ? interactOrPickup : null }[name];
      return fn ? fn(arg) : undefined;
    } catch (e) { return undefined; }
  }
  function cameraZoom() {
    try { return typeof CAMERA_ZOOM !== 'undefined' && CAMERA_ZOOM > 0 ? CAMERA_ZOOM : 0.75; }
    catch (e) { return 0.75; }
  }
  function classRange() {
    var gm = gGame();
    try {
      var cls = typeof CLASSES !== 'undefined' && gm ? CLASSES[gm.player.classId] : null;
      return cls && cls.range ? cls.range : 300;
    } catch (e) { return 300; }
  }
  function worldToScreen(wx, wy) {
    var gm = gGame(); if (!gm) return null;
    var z = cameraZoom();
    return { x: (wx - gm.camera.x) * z, y: (wy - gm.camera.y) * z };
  }
  function screenToWorldPt(sx, sy) {
    var gm = gGame(); if (!gm) return null;
    var z = cameraZoom();
    return { x: sx / z + gm.camera.x, y: sy / z + gm.camera.y };
  }
  function playerScreen() {
    var gm = gGame(); if (!gm) return { x: innerWidth / 2, y: innerHeight / 2 };
    return worldToScreen(gm.player.x, gm.player.y);
  }

  /* ---------- mira / lock ---------- */
  function borrowMouse() {
    var m = gMouse();
    if (m && !state.savedMouse) state.savedMouse = { x: m.x, y: m.y };
  }
  function restoreMouse() {
    var m = gMouse();
    if (m && state.savedMouse) { m.x = state.savedMouse.x; m.y = state.savedMouse.y; }
    state.savedMouse = null;
  }
  function setAimScreen(x, y) {
    var m = gMouse(); if (!m) return;
    borrowMouse();
    m.x = x; m.y = y;
  }
  function clearLock() {
    state.lockId = null; state.lockMob = null;
    if (state.lockEl) state.lockEl.style.display = 'none';
  }
  function lockRange() {
    // Melee pre-locka um pouco alem do alcance para ja mirar quem chega;
    // ranged usa alcance + bonus de projetil que o jogo ja usa (140).
    return Math.max(classRange() + 140, 320);
  }
  function updateLock() {
    var gm = gGame();
    if (!gm || !gm.player || gm.paused || panelOpen()) { clearLock(); return null; }
    var mob = pickLock(gm.monsters, gm.player, lockRange(), state.lockId);
    if (!mob) { clearLock(); return null; }
    state.lockMob = mob;
    state.lockId = mob.netId != null ? mob.netId : mob.id;
    return mob;
  }
  // Escreve a mira no canal existente. Prioridade: arrasto manual
  // recente > lock > direcao do movimento/facing a frente do jogador.
  function applyAim() {
    var gm = gGame(); if (!gm || !gm.player) return;
    var now = Date.now();
    if (state.aimPoint && now < state.manualAimUntil) {
      setAimScreen(state.aimPoint.x, state.aimPoint.y);
      return;
    }
    var mob = updateLock();
    if (mob) {
      var s = worldToScreen(mob.x, mob.y);
      if (s) setAimScreen(s.x, s.y);
      return;
    }
    var p = gm.player;
    var ang = (state.joyVec.dx || state.joyVec.dy)
      ? Math.atan2(state.joyVec.dy, state.joyVec.dx)
      : (p.aimAngle != null ? p.aimAngle : (p.facing != null ? p.facing : Math.PI / 2));
    var ps = playerScreen();
    setAimScreen(ps.x + Math.cos(ang) * 220, ps.y + Math.sin(ang) * 220);
  }
  function drawLockRing() {
    if (!state.lockEl) return;
    var mob = state.lockMob;
    if (!state.active || !mob || mob.dead || panelOpen()) { state.lockEl.style.display = 'none'; return; }
    var s = worldToScreen(mob.x, mob.y);
    if (!s) { state.lockEl.style.display = 'none'; return; }
    var size = Math.max(44, Math.min(96, (mob.radius || 24) * 2 * cameraZoom() + 18));
    state.lockEl.style.display = 'block';
    state.lockEl.style.width = size + 'px';
    state.lockEl.style.height = size + 'px';
    state.lockEl.style.margin = (-size / 2) + 'px 0 0 ' + (-size / 2) + 'px';
    state.lockEl.style.transform = 'translate(' + s.x + 'px,' + s.y + 'px)';
  }

  /* ---------- limpeza de ponteiros ---------- */
  function releaseJoystick() {
    state.joyPointer = null; state.joyOrigin = null;
    state.joyVec = { dx: 0, dy: 0 }; state.joyDead = false;
    var tm = gTouchMove();
    if (tm && tm.mobileControls) setTouchMove(null);
    if (state.joyEl) {
      state.joyEl.classList.remove('wohg-mc-on');
      state.joyEl.style.left = ''; state.joyEl.style.top = ''; state.joyEl.style.bottom = '';
    }
    if (state.knobEl) state.knobEl.style.transform = 'translate(-50%,-50%)';
  }
  function releaseAttack() {
    state.attackPointer = null; state.attackDead = false;
    var m = gMouse(); if (m) m.down = false;
    var b = state.buttons.atk; if (b) b.classList.remove('wohg-mc-pressed');
  }
  function releaseAim() {
    state.aimPointer = null;
    if (state.aimEl) state.aimEl.style.display = 'none';
  }
  // up/cancel/blur/visibility/painel/morte/girar/troca de mapa: nada
  // fica preso (touchMove, mouse.down, lock, timers de segurar).
  function releaseAll(reason) {
    releaseJoystick(); releaseAttack(); releaseAim();
    clearLock();
    state.manualAimUntil = 0; state.aimPoint = null;
    Object.keys(state.pressTimers).forEach(function (k) {
      clearTimeout(state.pressTimers[k]); delete state.pressTimers[k];
    });
    Object.keys(state.buttons).forEach(function (k) {
      state.buttons[k].classList.remove('wohg-mc-pressed');
    });
    if (reason !== 'pointer') restoreMouse();
  }

  /* ---------- acoes (1 toque = 1 intencao, sem click sintetico) ---------- */
  function doAction(mc) {
    if (blocked()) return;
    if (mc === 'atk') { applyAim(); call('pressBasic'); return; }
    if (mc === 'dash') {
      var src = dashAimSource(state.joyVec, !!(state.lockMob || Date.now() < state.manualAimUntil));
      if (src === 'joystick') {
        var ps = playerScreen();
        setAimScreen(ps.x + state.joyVec.dx * 220, ps.y + state.joyVec.dy * 220);
      } else applyAim(); // lock/mira ou facing a frente, nunca o botao
      call('pressDash');
      return;
    }
    if (mc === 'q') { call('usePotion', 'hp'); return; }  // nao desliga automatico
    if (mc === 'r') { call('usePotion', 'mp'); return; }
    if (mc === 'f') { call('toggleAutoAttack'); return; }
    if (mc === 'e') { call('interactOrPickup'); return; }
    if (/^s[1-4]$/.test(mc)) { applyAim(); call('pressSkill', Number(mc[1]) - 1); }
  }

  function bindButton(el, mc) {
    state.buttons[mc] = el;
    el.addEventListener('pointerdown', function (e) {
      if (e.pointerType === 'mouse') return;      // PC nao usa estes botoes
      if (e.pointerType === 'touch') e.preventDefault(); // sem focus/click sintetico
      e.stopPropagation();
      try { el.setPointerCapture(e.pointerId); } catch (err) {}
      if (el.blur) el.blur();
      if (panelOpen()) return;                    // nao vaza atras de painel
      el.classList.add('wohg-mc-pressed');
      if (mc === 'f') {
        // Engrenagem: abre a tela do Automatico, nao alterna.
        var r = el.getBoundingClientRect();
        if (e.clientX >= r.right - 26 && e.clientY <= r.top + 26) {
          state.pressTimers.f = 'gear';
          call('toggleAutoAttackPanel');
          return;
        }
        // Segurar o F abre a tela; toque curto alterna no soltar.
        state.pressTimers.f = setTimeout(function () {
          state.pressTimers.f = 'long';
          call('toggleAutoAttackPanel');
        }, LONG_PRESS_F_MS);
        return;
      }
      if (mc === 'atk') {
        state.attackPointer = e.pointerId; state.attackDead = false;
        applyAim();
        var m = gMouse(); if (m) m.down = true;   // segurar = igual segurar clique
        call('pressBasic');
        return;
      }
      // Skill/dash/Q/R/E: dispara uma vez no toque. Segurar nao repete
      // nem reenfileira buffer; o buffer de 150ms do press* e o mesmo do PC.
      doAction(mc);
    });
    function up(e) {
      if (e.pointerType === 'mouse') return;
      if (e.pointerType === 'touch') e.preventDefault();
      e.stopPropagation();
      el.classList.remove('wohg-mc-pressed');
      if (el.blur) el.blur();
      if (mc === 'atk' && state.attackPointer === e.pointerId) releaseAttack();
      if (mc === 'f') {
        var t = state.pressTimers.f;
        if (t && t !== 'gear' && t !== 'long') {
          clearTimeout(t);
          if (!panelOpen()) call('toggleAutoAttack'); // toque curto
        }
        delete state.pressTimers.f;
      }
    }
    if (mc === 'atk') {
      // Arrastar o dedo segurando o ataque mira na direcao do arrasto
      // (vence o lock por um tempo, igual arrastar no canvas).
      el.addEventListener('pointermove', function (e) {
        if (state.attackPointer !== e.pointerId || e.pointerType === 'mouse') return;
        var r = el.getBoundingClientRect();
        var dx = e.clientX - (r.left + r.width / 2), dy = e.clientY - (r.top + r.height / 2);
        var d = Math.hypot(dx, dy);
        if (d < 26) return;
        var ps = playerScreen();
        state.aimPoint = { x: ps.x + dx / d * 260, y: ps.y + dy / d * 260 };
        state.manualAimUntil = Date.now() + MANUAL_AIM_MS;
        setAimScreen(state.aimPoint.x, state.aimPoint.y);
      });
    }
    el.addEventListener('pointerup', up);
    el.addEventListener('pointercancel', up);
    // Click sintetico pos-toque nunca duplica skill/pocao/F.
    el.addEventListener('click', function (e) { e.preventDefault(); e.stopPropagation(); });
    el.addEventListener('contextmenu', function (e) { e.preventDefault(); });
    // Botao focado nao sintetiza acao com Espaco/Enter; a tecla segue
    // para o jogo (dash continua sendo Espaco, uma vez so).
    el.addEventListener('keydown', function (e) {
      if (e.code === 'Space' || e.code === 'Enter' || e.code === 'NumpadEnter') {
        e.preventDefault(); if (el.blur) el.blur();
      }
    });
  }

  /* ---------- joystick flutuante ---------- */
  function joyStart(pointerId, x, y) {
    state.joyPointer = pointerId; state.joyDead = false;
    state.joyOrigin = { x: x, y: y };
    state.joyVec = { dx: 0, dy: 0 };
    if (state.joyEl) {
      var size = state.joyEl.offsetWidth || 128;
      var cx = Math.max(size / 2 + 4, Math.min(innerWidth * 0.45, x));
      var cy = Math.max(size / 2 + 4, Math.min(innerHeight - size / 2 - 4, y));
      state.joyOrigin = { x: cx, y: cy };
      state.joyEl.style.left = (cx - size / 2) + 'px';
      state.joyEl.style.top = (cy - size / 2) + 'px';
      state.joyEl.style.bottom = 'auto';
      state.joyEl.classList.add('wohg-mc-on');
    }
    setTouchMove({ id: pointerId, ox: state.joyOrigin.x, oy: state.joyOrigin.y, dx: 0, dy: 0, mobileControls: true });
  }
  function joyMove(pointerId, x, y) {
    if (state.joyPointer !== pointerId || state.joyDead || !state.joyOrigin) return;
    if (blocked()) { releaseJoystick(); return; }
    var v = joystickVector(x - state.joyOrigin.x, y - state.joyOrigin.y, JOY_RADIUS);
    state.joyVec = { dx: v.dx, dy: v.dy };
    // Mesmo objeto que heldMoveVector le. Vetor ja quantizado em 8
    // direcoes; dentro da deadzone dx=dy=0 e o automatico nao desliga.
    setTouchMove({ id: pointerId, ox: state.joyOrigin.x, oy: state.joyOrigin.y, dx: v.dx, dy: v.dy, mobileControls: true });
    if (state.knobEl) {
      state.knobEl.style.transform =
        'translate(calc(-50% + ' + v.knobX + 'px), calc(-50% + ' + v.knobY + 'px))';
    }
  }
  function joyEnd(pointerId) {
    if (state.joyPointer === pointerId) releaseJoystick();
  }

  /* ---------- toque no canvas: mira/lock sem quebrar NPC/drop/inspect ---------- */
  function npcOrDropAt(sx, sy) {
    var gm = gGame(); if (!gm || !gm.player) return false;
    var w = screenToWorldPt(sx, sy); if (!w) return false;
    try {
      if (typeof NPCS !== 'undefined' && typeof inCity === 'function' && inCity(gm.player)) {
        for (var i = 0; i < NPCS.length; i++) {
          if (Math.hypot(NPCS[i].x - w.x, NPCS[i].y - w.y) <= 70 &&
              Math.hypot(NPCS[i].x - gm.player.x, NPCS[i].y - gm.player.y) <= 150) return true;
        }
      }
    } catch (e) {}
    var drops = gm.drops || [];
    for (var j = 0; j < drops.length; j++) {
      if (Math.hypot(drops[j].x - w.x, drops[j].y - w.y) <= 48 &&
          Math.hypot(drops[j].x - gm.player.x, drops[j].y - gm.player.y) <= 140) return true;
    }
    return false;
  }
  function remoteAt(sx, sy) {
    // Adaptador opcional: sem hook no index, usa o que o multiplayer
    // ja expoe para nao engolir o toque de inspecionar jogador.
    try {
      var t = window.__MP_TEST__;
      if (t && typeof t.remoteAtClientPoint === 'function') return t.remoteAtClientPoint(sx, sy);
    } catch (e) {}
    return null;
  }
  function mobAtScreen(sx, sy) {
    var gm = gGame(); if (!gm) return null;
    var w = screenToWorldPt(sx, sy); if (!w) return null;
    var best = null, bestD = Infinity;
    (gm.monsters || []).forEach(function (m) {
      if (!m || m.dead) return;
      var d = Math.hypot(m.x - w.x, m.y - w.y);
      if (d <= Math.max(90 / cameraZoom(), (m.radius || 24) + 30) && d < bestD) { best = m; bestD = d; }
    });
    return best;
  }
  // Retorna true se consumiu (hook da Equipe 3 faz return no handler
  // antigo). NPC/drop/inspect retornam false: fluxo antigo intacto.
  function handleCanvasPointerDown(e) {
    if (!state.active || e.pointerType === 'mouse') return false;
    if (blocked()) return false;
    if (npcOrDropAt(e.clientX, e.clientY)) return false;
    if (remoteAt(e.clientX, e.clientY)) return false; // inspect preservado
    if (e.pointerType === 'touch') e.preventDefault();
    if (e.clientX < innerWidth * 0.45 && e.clientY > innerHeight * 0.38 && state.joyPointer == null) {
      joyStart(e.pointerId, e.clientX, e.clientY);
      return true;
    }
    // Resto da tela: mira por toque/arrastar. Toque num mob trava o
    // lock nele; arrastar mira manual e vence o lock por um tempo.
    var mob = mobAtScreen(e.clientX, e.clientY);
    if (mob) { state.lockMob = mob; state.lockId = mob.netId != null ? mob.netId : mob.id; }
    state.aimPointer = e.pointerId;
    state.aimPoint = { x: e.clientX, y: e.clientY };
    state.manualAimUntil = Date.now() + MANUAL_AIM_MS;
    setAimScreen(e.clientX, e.clientY);
    if (state.aimEl) {
      state.aimEl.style.display = 'block';
      state.aimEl.style.transform = 'translate(' + e.clientX + 'px,' + e.clientY + 'px)';
    }
    return true;
  }
  function handleCanvasPointerMove(e) {
    if (e.pointerType === 'mouse') return false;
    if (state.joyPointer === e.pointerId) { joyMove(e.pointerId, e.clientX, e.clientY); return true; }
    if (state.aimPointer === e.pointerId) {
      if (e.pointerType === 'touch') e.preventDefault();
      state.aimPoint = { x: e.clientX, y: e.clientY };
      state.manualAimUntil = Date.now() + MANUAL_AIM_MS;
      setAimScreen(e.clientX, e.clientY);
      if (state.aimEl) state.aimEl.style.transform = 'translate(' + e.clientX + 'px,' + e.clientY + 'px)';
      return true;
    }
    return false;
  }
  function handleCanvasPointerUp(e) {
    if (state.joyPointer === e.pointerId) { joyEnd(e.pointerId); return true; }
    if (state.aimPointer === e.pointerId) { releaseAim(); return true; }
    return false;
  }

  /* ---------- arte/CD clonados da hotbar (fora de #skills) ---------- */
  var CLONE_MAP = { f: 0, s1: 1, s2: 2, s3: 3, s4: 4, dash: 5, q: 6, r: 7 };
  function stripHandlers(html) {
    return html.replace(/\son\w+="[^"]*"/g, '').replace(/\son\w+='[^']*'/g, '');
  }
  function syncClones() {
    var skills = document.getElementById('skills');
    if (!skills || !skills.querySelectorAll) return;
    var slots = skills.querySelectorAll('.skill');
    Object.keys(CLONE_MAP).forEach(function (mc) {
      var src = slots[CLONE_MAP[mc]], btn = state.buttons[mc];
      if (!src || !btn) return;
      var sig = src.className + '|' + src.innerHTML.replace(/style="[^"]*"/g, '').replace(/>\d+(\.\d+)?</g, '><');
      if (state.cloneSig[mc] !== sig) {
        state.cloneSig[mc] = sig;
        var key = btn.querySelector('.wohg-mc-key');
        btn.innerHTML = stripHandlers(src.innerHTML) +
          (mc === 'f' ? '<span class="wohg-mc-gear" aria-hidden="true">⚙</span>' : '');
        if (key) btn.appendChild(key);
        btn.classList.toggle('wohg-mc-locked', src.classList.contains('locked'));
        btn.classList.toggle('wohg-mc-auto-on', src.classList.contains('autoOn'));
      }
      // Cooldown anda sem rebuild da hotbar: copia estilo/texto do .cd.
      var srcCd = src.querySelector('.cd'), btnCd = btn.querySelector('.cd');
      if (srcCd && btnCd) {
        btnCd.style.cssText = srcCd.style.cssText;
        if (btnCd.textContent !== srcCd.textContent) btnCd.textContent = srcCd.textContent;
      }
    });
  }

  /* ---------- visibilidade / ciclo ---------- */
  function envNow() {
    var mm = window.matchMedia ? function (q) { return window.matchMedia(q).matches; } : function () { return false; };
    return {
      forced: state.forced,
      coarse: mm('(pointer:coarse)'), fine: mm('(pointer:fine)'),
      maxTouchPoints: navigator.maxTouchPoints || 0,
      width: innerWidth, height: innerHeight
    };
  }
  function inGame() {
    var gm = gGame();
    if (!gm || !gm.player) return false;
    var start = document.getElementById('startScreen');
    if (start && !start.classList.contains('hidden')) return false;
    var death = document.getElementById('deathScreen');
    if (death && !death.classList.contains('hidden')) return false;
    return gm.player.hp > 0;
  }
  function sync() {
    var shouldShow = isMobileUi(envNow()) && inGame();
    if (shouldShow !== state.active) {
      state.active = shouldShow;
      document.body.classList.toggle('wohg-mc-active', shouldShow);
      if (!shouldShow) releaseAll('off');
    }
    if (!state.active) return;
    var gm = gGame();
    // Troca de mapa/fase/personagem ou morte: lock e ponteiros limpam.
    var mapKey = gm ? String(gm.activeMapId || '') + '/' +
      (typeof playerPhase !== 'undefined' ? playerPhase : '') : '';
    var charKey = gm && gm.player ? String(gm.player.slotIndex) + '/' + String(gm.player.createdAt || gm.player.name) : '';
    if ((state.mapKey && mapKey !== state.mapKey) || (state.charKey && charKey !== state.charKey)) {
      releaseAll('map');
    }
    state.mapKey = mapKey; state.charKey = charKey;
    if (panelOpen() || (gm && gm.paused)) {
      if (state.joyPointer != null || state.attackPointer != null || state.lockMob) releaseAll('panel');
      if (state.root) state.root.classList.add('wohg-mc-panel');
      return;
    }
    if (state.root) state.root.classList.remove('wohg-mc-panel');
    // resetHeldInput externo (fechar painel, morte, blur do jogo)
    // zerou touchMove/mouse.down com o dedo ainda na tela: nao revive
    // input preso, espera soltar e tocar de novo.
    if (state.joyPointer != null && !state.joyDead) {
      var tm = gTouchMove();
      if (!tm || tm.id !== state.joyPointer) { state.joyDead = true; state.joyVec = { dx: 0, dy: 0 }; }
    }
    if (state.attackPointer != null && !state.attackDead) {
      var m = gMouse();
      if (m && !m.down) state.attackDead = true;
    }
    applyAim();
    drawLockRing();
    syncClones();
  }

  /* ---------- montagem ---------- */
  function buildDom() {
    var root = document.createElement('div');
    root.id = 'wohgMc';
    root.setAttribute('aria-label', 'Controles mobile');
    root.innerHTML =
      '<div id="wohgMcLock" aria-hidden="true"></div>' +
      '<div id="wohgMcAim" aria-hidden="true"></div>' +
      '<div id="wohgMcJoy" role="button" aria-label="Joystick de movimento"><div id="wohgMcKnob"></div></div>' +
      '<div id="wohgMcBtns">' +
      ['f', 'q', 'r', 'e', 's1', 's2', 's3', 's4', 'dash', 'atk'].map(function (mc) {
        var label = { f: 'Automático (F). Segurar abre as opções', q: 'Poção de HP (Q)',
          r: 'Poção de mana (R)', e: 'Pegar ou falar (E)', s1: 'Habilidade 1', s2: 'Habilidade 2',
          s3: 'Habilidade 3', s4: 'Habilidade 4', dash: 'Dash', atk: 'Ataque. Segurar ataca' }[mc];
        var glyph = mc === 'atk' ? '<span class="wohg-mc-glyph" aria-hidden="true">⚔</span>'
          : mc === 'e' ? '<span class="wohg-mc-glyph" aria-hidden="true">✋</span>' : '';
        var key = { f: 'F', q: 'Q', r: 'R', e: 'E', s1: '1', s2: '2', s3: '3', s4: '4' }[mc];
        return '<button type="button" class="wohg-mc-btn" data-mc="' + mc + '" aria-label="' + label + '">' +
          glyph + (key ? '<span class="wohg-mc-key" aria-hidden="true">' + key + '</span>' : '') + '</button>';
      }).join('') +
      '</div>';
    document.body.appendChild(root);
    state.root = root;
    state.joyEl = root.querySelector('#wohgMcJoy');
    state.knobEl = root.querySelector('#wohgMcKnob');
    state.lockEl = root.querySelector('#wohgMcLock');
    state.aimEl = root.querySelector('#wohgMcAim');
    root.querySelectorAll('.wohg-mc-btn').forEach(function (el) {
      bindButton(el, el.getAttribute('data-mc'));
    });
    // Joystick tambem recebe toque direto no elemento (alem da zona
    // flutuante do canvas): multi-touch por pointerId, captura propria.
    state.joyEl.addEventListener('pointerdown', function (e) {
      if (e.pointerType === 'mouse' || panelOpen() || blocked()) return;
      if (e.pointerType === 'touch') e.preventDefault();
      e.stopPropagation();
      try { state.joyEl.setPointerCapture(e.pointerId); } catch (err) {}
      joyStart(e.pointerId, e.clientX, e.clientY);
    });
    state.joyEl.addEventListener('pointermove', function (e) {
      if (state.joyPointer === e.pointerId) {
        if (e.pointerType === 'touch') e.preventDefault();
        joyMove(e.pointerId, e.clientX, e.clientY);
      }
    });
    ['pointerup', 'pointercancel'].forEach(function (type) {
      state.joyEl.addEventListener(type, function (e) { joyEnd(e.pointerId); });
    });
    state.joyEl.addEventListener('contextmenu', function (e) { e.preventDefault(); });
  }

  function init(opts) {
    opts = opts || {};
    if (opts.canvasHook) state.canvasHook = true;
    if (opts.force != null) state.forced = !!opts.force;
    if (state.inited) { sync(); return api; }
    state.inited = true;
    if (!document.body) {
      document.addEventListener('DOMContentLoaded', function () { state.inited = false; init(opts); });
      return api;
    }
    buildDom();

    // Fallback sem hook no index: captura no document (antes do canvas)
    // so para toque, so com controles ativos, preservando NPC/drop/
    // inspect. Com canvasHook:true quem chama e o handler do index.
    document.addEventListener('pointerdown', function (e) {
      if (state.canvasHook || !state.active) return;
      var canvas = document.getElementById('game');
      if (e.target !== canvas) return;
      if (handleCanvasPointerDown(e)) e.stopPropagation();
    }, true);
    document.addEventListener('pointermove', function (e) {
      if (!state.active) return; // idempotente mesmo com hook no index
      if (handleCanvasPointerMove(e)) e.stopPropagation();
    }, true);

    // Multi-touch: pointerup/cancel de OUTRO dedo nao pode zerar o
    // ataque segurado (o handler antigo zera mouse.down em qualquer
    // pointerup button 0). Registrado depois dele: restaura na hora.
    window.addEventListener('pointerup', function (e) {
      if (state.attackPointer != null && e.pointerId !== state.attackPointer && !state.attackDead) {
        var m = gMouse(); if (m && !blocked()) m.down = true;
      }
      handleCanvasPointerUp(e);
    });
    window.addEventListener('pointercancel', function (e) {
      if (state.attackPointer != null && e.pointerId !== state.attackPointer && !state.attackDead) {
        var m = gMouse(); if (m && !blocked()) m.down = true;
      }
      handleCanvasPointerUp(e);
    });
    window.addEventListener('blur', function () { releaseAll('blur'); });
    document.addEventListener('visibilitychange', function () {
      if (document.hidden) releaseAll('visibility');
    });
    window.addEventListener('pagehide', function () { releaseAll('pagehide'); });
    window.addEventListener('orientationchange', function () { releaseAll('rotate'); sync(); });
    window.addEventListener('resize', function () { sync(); });

    state.syncTimer = setInterval(sync, SYNC_MS);
    sync();
    return api;
  }

  var api = {
    init: init,
    // Forca para teste/screenshot da integracao; null volta ao automatico.
    force: function (v) { state.forced = v == null ? null : !!v; sync(); },
    // Equipe 3 pode chamar de resetHeldInput() se quiser amarrar direto.
    reset: function () { releaseAll('reset'); },
    handleCanvasPointerDown: handleCanvasPointerDown,
    handleCanvasPointerMove: handleCanvasPointerMove,
    handleCanvasPointerUp: handleCanvasPointerUp,
    get active() { return state.active; },
    get lockId() { return state.lockId; },
    _test: {
      quantize8: quantize8, joystickVector: joystickVector,
      isMobileUi: isMobileUi, pickLock: pickLock,
      dashAimSource: dashAimSource, state: state
    }
  };

  if (typeof window !== 'undefined') {
    window.WOHG_MOBILE_CONTROLS = api;
    // Auto-init seguro: deteccao combinada decide; no PC fica inerte.
    if (document.readyState === 'loading') {
      document.addEventListener('DOMContentLoaded', function () { init(); });
    } else init();
  }
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
})();
