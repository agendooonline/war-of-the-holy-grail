// Revive admin: snapshot exato, backup parcial recusado/compensado,
// idempotencia, guild preservada e nenhum login exposto.
import { createGameServer } from './server.mjs';
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import crypto from 'node:crypto';
let checks=0; const assert=(c,m)=>{if(!c)throw new Error('FALHOU: '+m);checks++;console.log('OK:',m)};
const ADMIN='token-admin-revive-com-mais-de-32-caracteres';
const clone=v=>JSON.parse(JSON.stringify(v));
function account(login,profile){const salt=crypto.randomBytes(16).toString('hex');return{id:'srv-'+login.toLowerCase(),login,salt,hash:crypto.scryptSync('senha123',salt,64,{N:16384,r:8,p:1}).toString('hex'),algo:'scrypt',createdAt:1700000000000,profile,revision:1,updatedAt:Date.now(),server:{deaths:1,pets:{kills:{},unlocked:{},active:null},bossVisualGranted:false}}}
const attrs={forca:5,destreza:5,inteligencia:5,fe:10,devocao:8,defesa:7,vitalidade:10};
const equip={id:'revive-weapon',kind:'equipment',slot:'weapon',classReq:'priest',rarity:'rare',perfect:false,level:4,fortify:2,locked:false,sockets:[null,null,null],name:'Cetro do Druias',damage:20,defense:0,hp:10,mana:20,main:4,crit:1,count:1,stackable:false};
const gem={id:'revive-gem',kind:'gem',gem:'Rubi',gemLevel:1,name:'Rubi Nv1',rarity:'uncommon',level:1,count:3,stackable:true,locked:false};
function char(name,level,xp,kills,drops,createdAt){return{name,classId:'priest',level,xp,points:0,attrs:clone(attrs),x:100,y:100,hp:1,mana:0,potHp:4,potMp:3,inventory:[clone(gem)],equipment:{weapon:clone(equip)},kills,playSeconds:7200,createdAt,stats:{elites:2,bossKills:0,bridges:{},rareItems:1,drops,deaths:0},tutorial:{step:0,done:true,skipped:false},bestiary:{forest_wolf:{seen:kills,kills}}}}
function profile(chars){return{characters:chars,chest:{capacity:20,items:[clone(gem)]},market:{seeded:true,listings:[]},guild:null,account:{achievements:{},deaths:1,pets:{kills:{},unlocked:{},active:null}},memorial:[]}}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'wohg-revive-')); const dataFile=path.join(dir,'server-data.json');
const druiasCreated=1797380000000, partialCreated=1797381000000;
const snapshot=char('Druias',4,1234,211,7,druiasCreated);
const replacement=char('AlexiaRobert',1,107,0,0,1797388000000); replacement.inventory=[];replacement.equipment={};replacement.potHp=0;replacement.potMp=0;
const filler=(name,createdAt)=>{const c=char(name,2,10,3,0,createdAt);c.inventory=[];c.equipment={};c.potHp=0;c.potMp=0;return c};
const store={version:2,accounts:{
  contaoculta:account('ContaOculta',profile([replacement,filler('OcultoB',1797388100000),filler('OcultoC',1797388200000)])),
  outraoculta:account('OutraOculta',profile([null,null,null])),
  cheiaoculta:account('CheiaOculta',profile([filler('CheiaA',1797388300000),filler('CheiaB',1797388400000),filler('CheiaC',1797388500000)])),
},guilds:{g1:{id:'g1',name:'PLANACHICA',nameKey:'planachica',emblem:'crown',leaderAccountKey:'contaoculta',createdAt:1797387225878,members:{contaoculta:{accountKey:'contaoculta',accountId:'srv-contaoculta',login:'ContaOculta',charName:'AlexiaRobert',classId:'priest',level:1,role:'leader',joinedAt:1797387225878}},invites:{}}},
market:{listings:{}},memorial:[
 {id:'mem-druias',accountKey:'contaoculta',accountId:'srv-contaoculta',name:'Druias',classId:'priest',level:4,cause:'Lobo da Floresta *',seconds:7200,at:'2026-12-16T02:34:30.941Z',reservedUntil:Date.now()+7200000,createdAt:druiasCreated,slotIndex:0,snapshot},
 {id:'mem-parcial',accountKey:'outraoculta',accountId:'srv-outraoculta',name:'Parcial',classId:'priest',level:4,cause:'lag',seconds:3600,at:'2026-12-16T02:35:00.000Z',reservedUntil:Date.now()+7200000,createdAt:partialCreated,slotIndex:0},
 {id:'mem-druiasmin',accountKey:'cheiaoculta',accountId:'srv-cheiaoculta',name:'DruiasMin',classId:'priest',level:4,cause:'Lobo da Floresta *',seconds:3600,at:'2026-12-16T02:34:30.941Z',reservedUntil:Date.now()+7200000,createdAt:1797388600000,slotIndex:0},
],tombstones:[
 {id:'mem-druias',accountKey:'contaoculta',accountId:'srv-contaoculta',name:'Druias',classId:'priest',level:4,cause:'Lobo da Floresta *',at:'2026-12-16T02:34:30.941Z',reservedUntil:Date.now()+7200000,createdAt:druiasCreated,slotIndex:0,reason:'death'},
 {id:'mem-parcial',accountKey:'outraoculta',accountId:'srv-outraoculta',name:'Parcial',classId:'priest',level:4,cause:'lag',at:'2026-12-16T02:35:00.000Z',reservedUntil:Date.now()+7200000,createdAt:partialCreated,slotIndex:0,reason:'death'},
 {id:'mem-druiasmin',accountKey:'cheiaoculta',accountId:'srv-cheiaoculta',name:'DruiasMin',classId:'priest',level:4,cause:'Lobo da Floresta *',at:'2026-12-16T02:34:30.941Z',reservedUntil:Date.now()+7200000,createdAt:1797388600000,slotIndex:0,reason:'death'},
],items:{},stackTotals:{},pendingDrops:{},boss:{firstKillAt:null,tribute:[]},world:{unlockedMap:1}};
fs.writeFileSync(dataFile,JSON.stringify(store));
// Backup antigo do Parcial: Nv2, anterior a morte Nv4.
const backup=clone(store); backup.accounts.outraoculta.profile=profile([char('Parcial',2,500,40,2,partialCreated),null,null]); backup.memorial=[];backup.tombstones=[];
fs.writeFileSync(dataFile+'.backup-1.json',JSON.stringify(backup));
let game=createGameServer({dataFile,adminToken:ADMIN,backupIntervalMs:0});
await new Promise(r=>game.server.listen(0,'127.0.0.1',r)); let base='http://127.0.0.1:'+game.server.address().port;
async function api(route,{method='GET',admin,body,token}={}){const res=await fetch(base+route,{method,headers:{'content-type':'application/json',...(admin?{'x-admin-token':admin}:{}),...(token?{authorization:'Bearer '+token}:{})},body:body===undefined?undefined:JSON.stringify(body)});let data={};try{data=await res.json()}catch{}return{status:res.status,data}}
try{
 let r=await api('/api/admin/revive-character',{method:'POST',body:{name:'Druias',confirm:'REVIVER'}});
 assert(r.status===403,'sem token admin revive responde 403');
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'Druias'}});
 assert(r.status===400,'revive exige confirmacao REVIVER');
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'Druias',confirm:'REVIVER'}});
 assert(r.status===200&&r.data.revived&&!r.data.partial&&r.data.source==='memorial-snapshot','Druias revive exato pelo snapshot');
 assert(r.data.character.level===4&&r.data.character.xp===1234&&r.data.character.kills===211&&r.data.character.drops===7,'level XP kills drops preservados');
 assert(r.data.character.equippedItems===1&&r.data.character.inventoryItems===0&&r.data.skippedItems===1,'equipamento volta e stack ja no bau nao duplica');
 assert(r.data.guildPreserved&&r.data.slotIndex===3&&r.data.reviveExtra===true&&r.data.extraSlot===true,'conta cheia: guild preservada e slot extra de revive usado sem apagar ninguem');
 assert(!JSON.stringify(r.data).toLowerCase().includes('contaoculta'),'resposta nao expoe conta/login');
 let ranking=await api('/api/ranking'); assert(ranking.data.ranking.level.filter(c=>c.name==='Druias').length===1,'ranking mostra Druias uma vez');
 assert(ranking.data.ranking.guilds[0].leaderName==='Druias','lider da guild volta a ser Druias');
 let memorial=await api('/api/memorial'); assert(!memorial.data.memorial.some(m=>m.name==='Druias'),'memorial do Druias removido apos revive');
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'Druias',confirm:'REVIVER'}});
 assert(r.status===200&&r.data.alreadyAlive&&!r.data.revived,'segunda chamada idempotente nao duplica');
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'Parcial',confirm:'REVIVER'}});
 assert(r.status===409&&r.data.partialAvailable&&r.data.source.level===2&&r.data.death.level===4,'backup anterior a morte recusa revive exato e mostra fonte');
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'Parcial',confirm:'REVIVER',allowPartial:true,xp:321,kills:180,drops:5}});
 assert(r.status===200&&r.data.partial&&r.data.character.level===4&&r.data.character.xp===321&&r.data.character.kills===180&&r.data.character.drops===5,'allowPartial compensa nivel XP kills drops sem inventar exato');
 // Caso real Druias: conta cheia, sem snapshot, parcial nos minimos conhecidos.
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'DruiasMin',confirm:'REVIVER',at:'2026-12-16T02:34:30.941Z',allowPartial:true,level:4,xp:1158,kills:24,drops:1}});
 assert(r.status===200&&r.data.revived&&r.data.partial&&r.data.slotIndex===3&&r.data.reviveExtra,'Druias parcial Nv4 revive no slot extra com conta cheia');
 assert(r.data.character.level===4&&r.data.character.xp===1158&&r.data.character.kills===24&&r.data.character.drops===1,'minimos conhecidos XP1158 kills24 drops1 sem inventar raro');
 // Perfil mostra 4, os 3 normais intactos, extra marcado.
 let login=await api('/api/auth/login',{method:'POST',body:{login:'CheiaOculta',password:'senha123'}});
 assert(login.status===200&&login.data.profile.characters.length===4,'cliente/perfil mostra slot extra ocupado');
 assert(login.data.profile.characters.slice(0,3).map(c=>c.name).join(',')==='CheiaA,CheiaB,CheiaC','nenhum dos 3 personagens normais foi apagado');
 assert(login.data.profile.characters[3].name==='DruiasMin'&&login.data.profile.characters[3].reviveExtra===true&&login.data.profile.characters[3].slotIndex===3,'extra marcado reviveExtra no slot 3');
 // Troca/relog via PUT do proprio perfil: extra persiste.
 let put=await api('/api/profile',{method:'PUT',token:login.data.token,body:{profile:login.data.profile,baseRevision:login.data.revision}});
 assert(put.status===200&&put.data.profile.characters.length===4&&put.data.profile.characters[3].name==='DruiasMin','PUT/troca de personagem preserva slot extra');
 // Criacao normal de 4o continua proibida em conta sem extra.
 let login2=await api('/api/auth/login',{method:'POST',body:{login:'OutraOculta',password:'senha123'}});
 const invented=clone(login2.data.profile); invented.characters=[invented.characters[0]||null,null,null,{name:'Inventado',classId:'mage',level:1,xp:0,points:5,attrs:{forca:5,destreza:5,inteligencia:5,fe:5,devocao:5,defesa:5,vitalidade:5},inventory:[],equipment:{},potHp:0,potMp:0,kills:0,createdAt:Date.now(),hp:200,mana:107,slotIndex:3,stats:{elites:0,bossKills:0,bridges:{},rareItems:0,drops:0,deaths:0}}];
 put=await api('/api/profile',{method:'PUT',token:login2.data.token,body:{profile:invented,baseRevision:login2.data.revision}});
 assert(put.status===200&&!put.data.profile.characters[3],'criacao normal no slot extra e recusada pelo servidor');
 assert((put.data.corrections||[]).some(c=>String(c).includes('slot extra')),'correcao explica slot extra so de revive');
 // Cliente: criacao so nos 3, extra visivel com rotulo.
 const indexHtml=fs.readFileSync(new URL('./index.html',import.meta.url),'utf8');
 const mpClient=fs.readFileSync(new URL('./multiplayer-client.js',import.meta.url),'utf8');
 assert(indexHtml.includes('slots.slice(0,3).findIndex')&&indexHtml.includes('revive por bug'),'cliente cria so nos 3 slots e mostra rotulo do extra');
 assert(mpClient.includes('characters[3]')&&mpClient.includes('slice(0, 4)'),'cliente sincroniza slot extra sem cortar');
 // Restart/relog: extra sobrevive no banco.
 await new Promise(r=>game.server.close(r));
 game=createGameServer({dataFile,adminToken:ADMIN,backupIntervalMs:0});
 await new Promise(r=>game.server.listen(0,'127.0.0.1',r)); base='http://127.0.0.1:'+game.server.address().port;
 login=await api('/api/auth/login',{method:'POST',body:{login:'CheiaOculta',password:'senha123'}});
 assert(login.status===200&&login.data.profile.characters[3]?.name==='DruiasMin'&&login.data.profile.characters[3].level===4,'restart e relog preservam Druias no slot extra');
 ranking=await api('/api/ranking'); assert(ranking.data.ranking.level.filter(c=>c.name==='DruiasMin').length===1,'ranking mostra revivido do slot extra uma vez');
 const health=await api('/health'); assert(health.data.ok&&health.data.savedAccounts===3&&health.data.monsters===781,'health ok contas e monstros preservados');
 console.log('revive-test:',checks,'checks OK');
}finally{await new Promise(r=>game.server.close(r));fs.rmSync(dir,{recursive:true,force:true})}
