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
const store={version:2,accounts:{
  contaoculta:account('ContaOculta',profile([replacement,null,null])),
  outraoculta:account('OutraOculta',profile([null,null,null])),
},guilds:{g1:{id:'g1',name:'PLANACHICA',nameKey:'planachica',emblem:'crown',leaderAccountKey:'contaoculta',createdAt:1797387225878,members:{contaoculta:{accountKey:'contaoculta',accountId:'srv-contaoculta',login:'ContaOculta',charName:'AlexiaRobert',classId:'priest',level:1,role:'leader',joinedAt:1797387225878}},invites:{}}},
market:{listings:{}},memorial:[
 {id:'mem-druias',accountKey:'contaoculta',accountId:'srv-contaoculta',name:'Druias',classId:'priest',level:4,cause:'Lobo da Floresta *',seconds:7200,at:'2026-12-16T02:34:30.941Z',reservedUntil:Date.now()+7200000,createdAt:druiasCreated,slotIndex:0,snapshot},
 {id:'mem-parcial',accountKey:'outraoculta',accountId:'srv-outraoculta',name:'Parcial',classId:'priest',level:4,cause:'lag',seconds:3600,at:'2026-12-16T02:35:00.000Z',reservedUntil:Date.now()+7200000,createdAt:partialCreated,slotIndex:0},
],tombstones:[
 {id:'mem-druias',accountKey:'contaoculta',accountId:'srv-contaoculta',name:'Druias',classId:'priest',level:4,cause:'Lobo da Floresta *',at:'2026-12-16T02:34:30.941Z',reservedUntil:Date.now()+7200000,createdAt:druiasCreated,slotIndex:0,reason:'death'},
 {id:'mem-parcial',accountKey:'outraoculta',accountId:'srv-outraoculta',name:'Parcial',classId:'priest',level:4,cause:'lag',at:'2026-12-16T02:35:00.000Z',reservedUntil:Date.now()+7200000,createdAt:partialCreated,slotIndex:0,reason:'death'},
],items:{},stackTotals:{},pendingDrops:{},boss:{firstKillAt:null,tribute:[]},world:{unlockedMap:1}};
fs.writeFileSync(dataFile,JSON.stringify(store));
// Backup antigo do Parcial: Nv2, anterior a morte Nv4.
const backup=clone(store); backup.accounts.outraoculta.profile=profile([char('Parcial',2,500,40,2,partialCreated),null,null]); backup.memorial=[];backup.tombstones=[];
fs.writeFileSync(dataFile+'.backup-1.json',JSON.stringify(backup));
const game=createGameServer({dataFile,adminToken:ADMIN,backupIntervalMs:0});
await new Promise(r=>game.server.listen(0,'127.0.0.1',r)); const base='http://127.0.0.1:'+game.server.address().port;
async function api(route,{method='GET',admin,body}={}){const res=await fetch(base+route,{method,headers:{'content-type':'application/json',...(admin?{'x-admin-token':admin}:{})},body:body===undefined?undefined:JSON.stringify(body)});let data={};try{data=await res.json()}catch{}return{status:res.status,data}}
try{
 let r=await api('/api/admin/revive-character',{method:'POST',body:{name:'Druias',confirm:'REVIVER'}});
 assert(r.status===403,'sem token admin revive responde 403');
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'Druias'}});
 assert(r.status===400,'revive exige confirmacao REVIVER');
 r=await api('/api/admin/revive-character',{method:'POST',admin:ADMIN,body:{name:'Druias',confirm:'REVIVER'}});
 assert(r.status===200&&r.data.revived&&!r.data.partial&&r.data.source==='memorial-snapshot','Druias revive exato pelo snapshot');
 assert(r.data.character.level===4&&r.data.character.xp===1234&&r.data.character.kills===211&&r.data.character.drops===7,'level XP kills drops preservados');
 assert(r.data.character.equippedItems===1&&r.data.character.inventoryItems===0&&r.data.skippedItems===1,'equipamento volta e stack ja no bau nao duplica');
 assert(r.data.guildPreserved&&r.data.slotIndex===1,'guild preservada e slot livre usado sem apagar substituto');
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
 const health=await api('/health'); assert(health.data.ok&&health.data.savedAccounts===2&&health.data.monsters===781,'health ok contas e monstros preservados');
 console.log('revive-test:',checks,'checks OK');
}finally{await new Promise(r=>game.server.close(r));fs.rmSync(dir,{recursive:true,force:true})}
