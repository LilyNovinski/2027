/* GIF : on relit le fond, on pose le pseudo, on réécrit. Même palette, donc aucune perte. */
function lireGif(b){
  let p=13;const w=b[6]|b[7]<<8,h=b[8]|b[9]<<8,n=2<<(b[10]&7),pal=b.slice(p,p+n*3);p+=n*3;
  const images=[];let delai=5,trans=-1;
  const blocs=()=>{const t=[];let l;while(l=b[p++]){t.push(b.subarray(p,p+l));p+=l}return t};
  for(;;){const o=b[p++];
    if(o===0x21){const e=b[p++];if(e===0xf9){trans=b[p+1]&1?b[p+4]:-1;delai=b[p+2]|b[p+3]<<8}blocs()}
    else if(o===0x2c){const x=b[p]|b[p+1]<<8,y=b[p+2]|b[p+3]<<8,iw=b[p+4]|b[p+5]<<8,ih=b[p+6]|b[p+7]<<8,fl=b[p+8];p+=9;
      if(fl&0xc0)throw Error('format');const min=b[p++];images.push({x,y,w:iw,h:ih,delai,trans,min,d:blocs()})}
    else break}
  return{w,h,pal,n,images};
}
function delzw(im){
  const out=new Uint8Array(im.w*im.h),pre=new Uint16Array(4096),suf=new Uint8Array(4096),pile=new Uint8Array(4097),clear=1<<im.min;
  let taille=im.min+1,suiv=clear+2,vieux=-1,prem=0,acc=0,nb=0,o=0;for(let i=0;i<clear;i++)suf[i]=i;
  for(const bl of im.d)for(let i=0;i<bl.length;i++){acc|=bl[i]<<nb;nb+=8;
    while(nb>=taille){let c=acc&((1<<taille)-1);acc>>>=taille;nb-=taille;
      if(c===clear){taille=im.min+1;suiv=clear+2;vieux=-1;continue}if(c===clear+1)return out;
      if(vieux<0){out[o++]=prem=suf[c];vieux=c;continue}
      const recu=c;let s=0;if(c>=suiv){pile[s++]=prem;c=vieux}while(c>=clear){pile[s++]=suf[c];c=pre[c]}prem=suf[c];pile[s++]=prem;
      while(s)out[o++]=pile[--s];if(suiv<4096){pre[suiv]=vieux;suf[suiv++]=prem;if(suiv===1<<taille&&taille<12)taille++}vieux=recu}}
  return out;
}
class Sortie{constructor(){this.b=new Uint8Array(1<<22);this.n=0}
  o(v){if(this.n===this.b.length){const a=new Uint8Array(this.b.length*2);a.set(this.b);this.b=a}this.b[this.n++]=v}
  s(v){this.o(v&255);this.o(v>>8&255)}}
const cles=new Int32Array(1<<15),vals=new Uint16Array(1<<15);
function lzw(px,out){
  out.o(8);let acc=0,nb=0,taille=9,suiv=258,bloc=[];
  const vider=()=>{if(bloc.length){out.o(bloc.length);for(const v of bloc)out.o(v);bloc=[]}};
  const mettre=c=>{acc|=c<<nb;nb+=taille;while(nb>=8){bloc.push(acc&255);acc>>>=8;nb-=8;if(bloc.length===255)vider()}};
  cles.fill(-1);mettre(256);let cur=px[0];
  for(let i=1;i<px.length;i++){const k=cur<<8|px[i];let h=(k*40503>>>5)&32767;while(cles[h]!==-1&&cles[h]!==k)h=h+1&32767;
    if(cles[h]===k){cur=vals[h];continue}
    mettre(cur);if(suiv<4096){if(suiv===1<<taille)taille++;cles[h]=k;vals[h]=suiv++}else{mettre(256);cles.fill(-1);taille=9;suiv=258}cur=px[i]}
  mettre(cur);mettre(257);if(nb)bloc.push(acc&255);vider();out.o(0);
}
async function fabriquer(G,T,avance){ // T : calque RGBA à poser sur chaque image
  const {w,h,pal}=G,N=w*h,zone=[];
  for(let i=0;i<N;i++)if(T[i*4+3]>3)zone.push(i);
  const tr=G.images.find(i=>i.trans>=0)?.trans??255,memo=new Map();
  const proche=(r,g,b)=>{const k=r>>2<<12|g>>2<<6|b>>2;let v=memo.get(k);if(v!==undefined)return v;let m=1e9;for(let i=0;i<G.n;i++){if(i===tr)continue;const x=pal[i*3]-r,y=pal[i*3+1]-g,z=pal[i*3+2]-b,d=x*x*2+y*y*4+z*z*3;if(d<m){m=d;v=i}}memo.set(k,v);return v};
  const out=new Sortie(),plein=new Uint8Array(N),avant=new Uint8Array(N).fill(tr),ici=new Uint8Array(N);
  for(const ch of'GIF89a')out.o(ch.charCodeAt());out.s(w);out.s(h);out.o(0xf7);out.o(0);out.o(0);for(let i=0;i<768;i++)out.o(pal[i]||0);
  for(const v of[0x21,0xff,11])out.o(v);for(const ch of'NETSCAPE2.0')out.o(ch.charCodeAt());for(const v of[3,1,0,0,0])out.o(v);
  for(let f=0;f<G.images.length;f++){const im=G.images[f],d=delzw(im);
    for(let y=0,q=0;y<im.h;y++)for(let x=0,o=(y+im.y)*w+im.x;x<im.w;x++,q++,o++)if(d[q]!==im.trans)plein[o]=d[q];
    ici.set(plein);for(const i of zone){const a=T[i*4+3]/255,p=plein[i]*3;ici[i]=proche(pal[p]*(1-a)+T[i*4]*a,pal[p+1]*(1-a)+T[i*4+1]*a,pal[p+2]*(1-a)+T[i*4+2]*a)}
    const px=new Uint8Array(N);for(let i=0;i<N;i++){px[i]=f&&ici[i]===avant[i]?tr:ici[i]}avant.set(ici);
    for(const v of[0x21,0xf9,4,f?5:4])out.o(v);out.s(im.delai);out.o(tr);out.o(0);out.o(0x2c);out.s(0);out.s(0);out.s(w);out.s(h);out.o(0);lzw(px,out);
    if(f%4===3){avance((f+1)/G.images.length);await new Promise(r=>setTimeout(r))}}
  out.o(0x3b);return out.b.slice(0,out.n);
}
if(typeof module!=='undefined')module.exports={lireGif,fabriquer};
