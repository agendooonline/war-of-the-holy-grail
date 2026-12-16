// Marcelo 16/12/2026: load do bioma so comeca encostando no portal.
// Antes disparava a 430px do fim da ponte (375px antes do centro do
// portal), com o personagem ainda no meio da ponte.
import assert from 'node:assert';
import fs from 'node:fs';
import vm from 'node:vm';
const html = fs.readFileSync(new URL('./index.html', import.meta.url), 'utf8');
const match = html.match(/<script>([\s\S]*?)<\/script>/);
assert(match, 'script do cliente');
function fakeElement(id = '') {
  return { id, children: [], style: {}, dataset: {},
    classList: (() => { const s = new Set(['hidden']); return { add(c){s.add(c)}, remove(c){s.delete(c)}, toggle(c,f){ f===undefined ? (s.has(c)?s.delete(c):s.add(c)) : (f?s.add(c):s.delete(c)); }, contains(c){return s.has(c)} }; })(),
    addEventListener(){}, appendChild(){}, querySelector(){ return null; }, querySelectorAll(){ return []; }, focus(){}, setSelectionRange(){},
    getBoundingClientRect(){ return { left:0, right:100, top:0, bottom:50, width:100, height:50 }; }, offsetHeight: 260,
    getContext(){ if (!this._ctx) { const el = this; this._ctx = new Proxy({}, { get:(t,k)=>k in t?t[k]:((...a)=>{ if (String(k).startsWith('create')) return { addColorStop(){} }; }), set:(t,k,v)=>{ t[k]=v; return true; } }); } return this._ctx; },
    set innerHTML(v){ this._html = v; }, get innerHTML(){ return this._html || ''; }, textContent: '', value: '', checked: false, width: 1280, height: 720 };
}
const elements = new Map(), store = new Map();
const sandbox = { console, Math, Date, JSON, setTimeout, clearTimeout, performance, innerWidth: 1280, innerHeight: 720,
  document: { getElementById(id){ if (!elements.has(id)) elements.set(id, fakeElement(id)); return elements.get(id); }, querySelectorAll(){ return []; } },
  localStorage: { getItem(k){ return store.has(k) ? store.get(k) : null; }, setItem(k,v){ store.set(k, String(v)); }, removeItem(k){ store.delete(k); } },
  addEventListener(){}, requestAnimationFrame(){}, Image: class { constructor(){ this.complete = true; this.naturalWidth = 0; } } };
sandbox.window = sandbox; sandbox.globalThis = sandbox;
vm.createContext(sandbox); vm.runInContext(match[1], sandbox);
const T = sandbox.__RPG_TEST__;
assert(T && T.portalTouch, 'portalTouch exportado');
let pass = 0; const ok = (n, c) => { assert(c, n); pass++; console.log('OK   ' + n); };

ok('sem preload antecipado de 430px no fonte', !html.includes('bridgeNow.to-430'));
ok('gatilho e o contato com o portal', html.includes('portalTouch(bridgeNow,p.x,p.y)'));
ok('zona colada na elipse desenhada (124x56 + 8px)', T.PORTAL_TOUCH_RX === 132 && T.PORTAL_TOUCH_RY === 64);

for (const br of T.BRIDGES) {
  const at = (proj, perp = 0) => [T.CITY_CENTER.x + br.ux * proj + br.vx * perp,
                                  T.CITY_CENTER.y + br.uy * proj + br.vy * perp];
  const center = br.to - 55;
  ok(br.biomeId + ': meio da ponte nao carrega', !T.portalTouch(br, ...at((br.from + br.to) / 2)));
  ok(br.biomeId + ': ponto do gatilho antigo (375px do centro) nao carrega', !T.portalTouch(br, ...at(center - 375)));
  ok(br.biomeId + ': 200px antes do centro nao carrega', !T.portalTouch(br, ...at(center - 200)));
  ok(br.biomeId + ': encostando na borda do portal carrega', T.portalTouch(br, ...at(center - 130)));
  ok(br.biomeId + ': no centro do portal carrega', T.portalTouch(br, ...at(center)));
  ok(br.biomeId + ': ao lado do portal (perp 90) nao carrega', !T.portalTouch(br, ...at(center, 90)));
}
ok('nao recarrega bioma ja carregado', html.includes('!game.loadedBiomes?.[target.id]') &&
   html.includes('game.loadedBiomes?.[biome.id]'));
ok('permadeath off, XP x20 e drop x3 preservados',
   T.PERMADEATH_ENABLED === false && T.XP_CURVE_VERSION === 20 && T.DROP_DIFFICULTY === 3);
console.log('\n' + pass + ' OK, 0 falhas');
console.log('TODOS OS TESTES PORTAL TOUCH PASSARAM');
