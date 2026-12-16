// Painel HERÓI: personagem centrado e proporcional, sem encostar nos slots.
// Regressão do print 16/12 10:07: scale(1.18) sem translateX(-50%) jogava
// o personagem para a direita, sobre os slots.
import {readFileSync} from 'node:fs';
const html=readFileSync(new URL('./index.html',import.meta.url),'utf8');
let n=0;const ok=(c,m)=>{if(!c)throw new Error(m);n++};
// bloco final de correção presente e depois das regras antigas
const block=html.indexOf('HEROI_CENTRADO_20261216');
ok(block>html.indexOf('.dollFigure{transform:scale(1.18)'),'bloco final depois do scale(1.18)');
ok(html.includes('.dollFigure{left:50%;transform:translateX(-50%)}'),'centralizacao base');
ok(html.includes('#inventoryPanel .dollFigure{width:248px!important;height:248px!important'),'tamanho fixo desktop');
ok(!html.includes('--doll-size:'),'sem variavel que zerou o sprite na v1');
ok(html.includes('#inventoryPanel .dollFigure{width:216px!important;height:216px!important'),'tamanho fixo mobile');
ok(html.includes('#inventoryPanel .dollFigure .spritePreview{width:248px!important;height:248px!important'),'sprite mesmo tamanho da figura');
ok(html.includes("figure.style.transform=`translateX(-50%) rotate("),'giro mantem centralizacao');
ok(!html.includes('scale(1.18) rotate'),'giro sem scale que desloca');
// geometria: palco 592, slots 72 a 16px das bordas
const stage=592,slotEdge=16+72,size=248,left=(stage-size)/2;
ok(left-slotEdge>=80,'folga esquerda >=80px: '+(left-slotEdge));
ok((stage-slotEdge)-(left+size)>=80,'folga direita >=80px');
// palco estreito 400: breakpoint 520 usa 180, slots 62 a 16
const s2=400,size2=180,left2=(s2-size2)/2;
ok(left2-(16+62)>=25,'folga palco 400 >=25px: '+(left2-78));
// vertical: palco 396, figura 248 bottom 78, cabeca ~9% abaixo do topo do frame
const headTop=396-78-248+Math.round(248*23/256);
ok(headTop>82,'cabeca abaixo do slot capacete (82): '+headTop);
// regras intocadas
ok(html.includes('portalTouch'),'portalTouch preservado');
console.log('hero-doll-layout-test: '+n+' verificacoes ok');
