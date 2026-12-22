// War of the Holy Grail - service worker (Beta 4.21, PWA instalavel).
// Regra de ouro: quem manda no reload de versao nova e a atualizacao
// automatica do cliente (multiplayer-client.js), NUNCA este SW.
// Por isso aqui nao tem skipWaiting, nao tem clients.claim e a pagina
// nao escuta controllerchange: SW novo espera as abas fecharem e nunca
// prende ninguem em build velha nem recarrega duas vezes.
// Cache so de arte (/assets/ e icones), em runtime, sem precache
// (o jogo tem ~99MB de assets; precache travaria a instalacao).
// Navegacao, index, JS, CSS, manifest, este sw.js, /api/, /health,
// /dashboard e /admin passam direto para a rede (sem respondWith),
// igual a nao ter SW. WebSocket nao passa por SW.
const BUILD_ID = 'v4.21-20261222-compra-glorys-valor-real-mercado-tempo-real';
const CACHE = 'wohg-assets-' + BUILD_ID;

self.addEventListener('install', () => {
  // Sem precache e sem skipWaiting de proposito (ver topo).
});

self.addEventListener('activate', event => {
  // Limpa cache de arte de builds antigas. Sem clients.claim: aba ja
  // aberta continua com o SW dela ate fechar, sem reload forcado.
  event.waitUntil(
    caches.keys()
      .then(keys => Promise.all(keys.filter(k => k.startsWith('wohg-assets-') && k !== CACHE).map(k => caches.delete(k))))
      .catch(() => {})
  );
});

self.addEventListener('fetch', event => {
  const req = event.request;
  if (req.method !== 'GET') return;
  let url;
  try { url = new URL(req.url); } catch { return; }
  if (url.origin !== self.location.origin) return;
  const path = url.pathname;
  const isAsset = path.startsWith('/assets/');
  const isIcon = path === '/icon-192.png' || path === '/icon-512.png'
    || path === '/icon-maskable-512.png' || path === '/apple-touch-icon.png';
  // Todo o resto (navegacao, /, index.html, multiplayer-client.js,
  // mobile-*.js/css, manifest.webmanifest, sw.js, /api/, /health,
  // /dashboard, /admin) vai direto para a rede: build nova aparece
  // no reload normal e a atualizacao automatica segue dona do jogo.
  if (!isAsset && !isIcon) return;
  // Asset com ?v=<hash> e imutavel (servidor manda immutable 30d):
  // cache-first puro. Asset sem hash e icone: serve do cache e
  // revalida atras (stale-while-revalidate), nunca fica velho p/ sempre.
  const immutable = isAsset && /^[a-f0-9]{8,64}$/i.test(url.searchParams.get('v') || '');
  event.respondWith((async () => {
    const cache = await caches.open(CACHE);
    const hit = await cache.match(req);
    const network = fetch(req).then(res => {
      if (res && res.ok) cache.put(req, res.clone()).catch(() => {});
      return res;
    });
    if (hit) {
      if (!immutable) network.catch(() => {});
      return hit;
    }
    return network;
  })());
});
