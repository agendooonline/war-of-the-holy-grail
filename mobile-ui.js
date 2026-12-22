/* =====================================================================
   War of the Holy Grail - mobile-ui.js (Beta 4.18, Equipe 2 STI2 V2)
   Toque nos menus: inspecionar item sem equipar/usar, teclado virtual
   e posicao do menu sob o HUD. Nao mexe em combate (Equipe 1).
   Integracao (Equipe 3): <script src="mobile-ui.js?v=..." defer></script>
   DEPOIS do script principal do index.html (usa showItemTooltip global).
   Em PC com mouse este arquivo nao faz nada.
   ===================================================================== */
(function(){
'use strict';
var coarse = window.matchMedia && window.matchMedia('(pointer:coarse)').matches;
if(!coarse) return;
document.documentElement.classList.add('mui-touch');

function tileOf(e){
  return e.target && e.target.closest ? e.target.closest('[data-tooltip-key]') : null;
}
function inspect(el){
  if(typeof window.showItemTooltip === 'function' && el.dataset.tooltipKey){
    window.showItemTooltip(el.dataset.tooltipKey, 0, 0, el, true); /* fixado, com acoes */
  }
}

/* --- 1. Toque inspeciona; acao so pelos botoes do tooltip fixado ---
   Equipar, usar, beber, guardar/retirar do bau, travar, anunciar e
   encaixar gema ja sao botoes em .tipActions (bagTileActions no index).
   Sem isso o toque equipava/usava direto (tilePrimary) e Alt/Ctrl+clique
   nao existem no celular. Arrastar HTML5 tambem nao: as acoes acima
   cobrem depositar/retirar/anunciar/travar sem arrastar. */
var suppressClickUntil = 0;
document.addEventListener('click', function(e){
  if(Date.now() < suppressClickUntil){ e.preventDefault(); e.stopPropagation(); return; }
  var el = tileOf(e);
  if(!el || e.target.closest('#itemTooltip')) return;
  e.preventDefault(); e.stopPropagation();
  inspect(el);
}, true);

/* --- 2. Long-press 480ms, mesmo padrao do pet (index, data-pet-tooltip) --- */
var pressTimer = null, pressStart = null, pressEl = null;
function cancelPress(){ clearTimeout(pressTimer); pressTimer = null; pressStart = null; pressEl = null; }
document.addEventListener('pointerdown', function(e){
  if(e.pointerType === 'mouse') return;
  var el = tileOf(e);
  if(!el) return;
  pressEl = el; pressStart = {x:e.clientX, y:e.clientY};
  clearTimeout(pressTimer);
  pressTimer = setTimeout(function(){
    if(pressEl){ inspect(pressEl); suppressClickUntil = Date.now() + 700; }
    cancelPress();
  }, 480);
}, true);
document.addEventListener('pointermove', function(e){
  if(pressStart && Math.hypot(e.clientX - pressStart.x, e.clientY - pressStart.y) > 10) cancelPress();
}, true);
document.addEventListener('pointerup', cancelPress, true);
document.addEventListener('pointercancel', cancelPress, true);
/* sem menu de contexto / callout do iOS sobre os quadradinhos */
document.addEventListener('contextmenu', function(e){
  if(tileOf(e) || (e.target.closest && e.target.closest('[data-pet-tooltip]'))) e.preventDefault();
}, true);

/* --- 3. Teclado virtual: altura visivel real em qualquer largura ---
   (a regra antiga so valia ate 820px; 844 deitado ficava de fora) */
var vv = window.visualViewport;
function syncViewport(){
  var h = vv ? vv.height : window.innerHeight;
  document.documentElement.style.setProperty('--mui-vvh', h + 'px');
  document.body.classList.toggle('mui-kbd', !!vv && (window.innerHeight - vv.height) > 120);
}
if(vv){ vv.addEventListener('resize', syncViewport); vv.addEventListener('scroll', syncViewport); }
window.addEventListener('orientationchange', function(){ setTimeout(syncViewport, 250); });
syncViewport();
document.addEventListener('focusin', function(e){
  var t = e.target;
  if(!t || !/^(INPUT|SELECT|TEXTAREA)$/.test(t.tagName)) return;
  setTimeout(function(){
    syncViewport();
    try{ t.scrollIntoView({block:'center', behavior:'smooth'}); }catch(_){ t.scrollIntoView(); }
  }, 300);
});

/* --- 4. Menu 13 botoes colado sob o HUD (buff/pet mudam a altura) --- */
function syncMenuTop(){
  var hud = document.getElementById('hud');
  if(!hud || hud.classList.contains('hidden')) return;
  var bottom = hud.getBoundingClientRect().bottom;
  if(bottom > 0) document.documentElement.style.setProperty('--mui-menu-top', Math.round(bottom + 6) + 'px');
}
window.addEventListener('resize', syncMenuTop);
window.addEventListener('orientationchange', function(){ setTimeout(syncMenuTop, 250); });
if(window.ResizeObserver){
  var hudEl = document.getElementById('hud');
  if(hudEl) new ResizeObserver(syncMenuTop).observe(hudEl);
}
setInterval(syncMenuTop, 1500); /* HUD aparece depois do login */
syncMenuTop();

/* --- 5. Fechar sem "(Esc)" no celular --- */
function fixCloseLabels(root){
  var btns = (root && root.querySelectorAll) ? root.querySelectorAll('.closeBtn') : [];
  for(var i = 0; i < btns.length; i++){
    if(btns[i].textContent.indexOf('(Esc)') !== -1) btns[i].textContent = 'Fechar';
  }
}
fixCloseLabels(document);
if(window.MutationObserver){
  var pending = false;
  new MutationObserver(function(){
    if(pending) return; pending = true;
    requestAnimationFrame(function(){ pending = false; fixCloseLabels(document); });
  }).observe(document.body, {childList:true, subtree:true});
}
})();

/* Beta 4.19: menu recolhivel. O arquivo ja retornou em PC sem toque;
   o botao so aparece no CSS de celular deitado. Abrir um item fecha a
   grade para nao cobrir o painel nem o centro do jogo. */
(function(){
  var topInfo = document.getElementById('topInfo');
  if(!topInfo || document.getElementById('muiMenuToggle')) return;
  var btn = document.createElement('button');
  btn.id = 'muiMenuToggle';
  btn.className = 'muiMenuToggle';
  btn.type = 'button';
  btn.textContent = '☰';
  btn.setAttribute('aria-label', 'Abrir menu');
  btn.setAttribute('aria-expanded', 'false');
  topInfo.insertBefore(btn, topInfo.firstChild);
  function setOpen(open){
    document.body.classList.toggle('mui-menu-open', open);
    btn.textContent = open ? '×' : '☰';
    btn.setAttribute('aria-label', open ? 'Fechar menu' : 'Abrir menu');
    btn.setAttribute('aria-expanded', String(open));
  }
  btn.addEventListener('click', function(e){
    e.preventDefault(); e.stopPropagation();
    setOpen(!document.body.classList.contains('mui-menu-open'));
  });
  topInfo.addEventListener('click', function(e){
    if(e.target.closest && e.target.closest('.topActions button')) setOpen(false);
  });
  window.__WOHG_MOBILE_MENU__ = { setOpen: setOpen };
})();
