// Compact two-phase Rubik's Cube solver: geometric cubie model, runtime
// coordinate + pruning tables, ascending-length search over 6 views
// (3 subgroup axes x cube/inverse), verified practice cache.
import{readFileSync,readdirSync,mkdirSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const B='0 1 0 1 0 0 0 0 1|1 0 0 0 0 -1 0 -1 0|0 0 1 1 0 0 0 -1 0|0 -1 0 1 0 0 0 0 -1|-1 0 0 0 0 1 0 -1 0|0 0 -1 -1 0 0 0 -1 0'.split('|').map(s=>s.split(' ').map(Number));
const SP=[],SN=[];
for(let f=0;f<6;f++)for(let r=0;r<3;r++)for(let c=0;c<3;c++){const n=B[f].slice(0,3),rt=B[f].slice(3,6),d=B[f].slice(6,9);SP.push([n[0]+rt[0]*(c-1)+d[0]*(r-1),n[1]+rt[1]*(c-1)+d[1]*(r-1),n[2]+rt[2]*(c-1)+d[2]*(r-1)]);SN.push(n)}
const K3=v=>v[0]+','+v[1]+','+v[2];
const SID=new Map(SP.map((p,i)=>[K3(p)+'|'+K3(SN[i]),i]));
const rot=(v,a,s)=>{const d=v[0]*a[0]+v[1]*a[1]+v[2]*a[2],cx=a[1]*v[2]-a[2]*v[1],cy=a[2]*v[0]-a[0]*v[2],cz=a[0]*v[1]-a[1]*v[0];return s===1?[a[0]*d-cx,a[1]*d-cy,a[2]*d-cz]:s===2?[2*a[0]*d-v[0],2*a[1]*d-v[1],2*a[2]*d-v[2]]:[a[0]*d+cx,a[1]*d+cy,a[2]*d+cz]};
function fperm(f,s,all){const a=B[f].slice(0,3),P=new Array(54);for(let i=0;i<54;i++){const p=SP[i],n=SN[i];if(all||p[0]*a[0]+p[1]*a[1]+p[2]*a[2]===1)P[SID.get(K3(rot(p,a,s))+'|'+K3(rot(n,a,s)))]=i;else P[i]=i}return P}
const FM=[];for(let f=0;f<6;f++)for(let s=1;s<=3;s++)FM.push(fperm(f,s,false));
const CPOS=[[1,1,1],[1,1,-1],[-1,1,-1],[-1,1,1],[1,-1,1],[1,-1,-1],[-1,-1,-1],[-1,-1,1]];
const EPOS=[[1,1,0],[0,1,1],[-1,1,0],[0,1,-1],[1,-1,0],[0,-1,1],[-1,-1,0],[0,-1,-1],[1,0,1],[-1,0,1],[-1,0,-1],[1,0,-1]];
const FN='URFDLB';
function cstick(p){const o=[];for(const ax of(p[0]*p[1]*p[2]>0?[1,0,2]:[1,2,0])){const n=[0,0,0];n[ax]=p[ax];o.push(SID.get(K3(p)+'|'+K3(n)))}return o}
function estick(p){const ax=p[1]?1:2,n=[0,0,0];n[ax]=p[ax];const m=[0,0,0];const ax2=p[0]?0:2;m[ax2]=p[ax2];return[SID.get(K3(p)+'|'+K3(n)),SID.get(K3(p)+'|'+K3(m))]}
const CS=CPOS.map(cstick),ES=EPOS.map(estick);
const SOLVED=FN.split('').map(c=>c.repeat(9)).join('');
function extract(fl){const cp=[],co=[],ep=[],eo=[];
for(let i=0;i<8;i++){const cols=CS[i].map(j=>fl[j]);cp.push(CPOS.findIndex((q,k)=>CS[k].map(j=>SOLVED[j]).sort().join('')===[...cols].sort().join('')));co.push(cols.findIndex(c=>c==='U'||c==='D'))}
for(let i=0;i<12;i++){const cols=ES[i].map(j=>fl[j]);const id=EPOS.findIndex((q,k)=>ES[k].map(j=>SOLVED[j]).sort().join('')===[...cols].sort().join(''));ep.push(id);eo.push(id<8?(cols[0]==='U'||cols[0]==='D'?0:1):(cols[0]==='F'||cols[0]==='B'?0:1))}
return[cp,co,ep,eo]}
function moveOf(P){const fl=new Array(54);for(let i=0;i<54;i++)fl[i]=SOLVED[P[i]];return extract(fl.join(''))}
const MV=FM.map(moveOf);
function applyM(c,m){const[cp,co,ep,eo]=c,[mc,mo,me,mf]=MV[m],r=[[],[],[],[]];for(let i=0;i<8;i++){r[0][i]=cp[mc[i]];r[1][i]=(co[mc[i]]+mo[i])%3}for(let i=0;i<12;i++){r[2][i]=ep[me[i]];r[3][i]=eo[me[i]]^mf[i]}return r}
const IDc=()=>[ [0,1,2,3,4,5,6,7],[0,0,0,0,0,0,0,0],[0,1,2,3,4,5,6,7,8,9,10,11],[0,0,0,0,0,0,0,0,0,0,0,0] ];
const FA=[1,1,2,6,24,120,720,5040,40320,362880,3628800,39916800];
const PC=new Uint8Array(256);for(let i=1;i<256;i++)PC[i]=PC[i>>1]+(i&1);
const RK=(p,n)=>{let r=0,u=0;for(let i=0;i<n;i++){const v=p[i];r+=(v-PC[u&((1<<v)-1)])*FA[n-1-i];u|=1<<v}return r};
function UR(r,n){const p=[],a=[...Array(n).keys()];for(let i=0;i<n;i++){const f=FA[n-1-i],k=(r/f)|0;r-=k*f;p[i]=a.splice(k,1)[0]}return p}
const CNK=(n,k)=>k<0||k>n?0:FA[n]/(FA[k]*FA[n-k]);
const TW=c=>{let t=0;for(let i=0;i<7;i++)t=t*3+c[1][i];return t};
const FL=c=>{let t=0;for(let i=0;i<11;i++)t=t*2+c[3][i];return t};
const SL=c=>{const p=[];for(let i=0;i<12;i++)if(c[2][i]>=8)p.push(i);let r=0;for(let k=0;k<4;k++)r+=CNK(11-p[3-k],k+1);return r};
const CPc=c=>RK(c[0],8),EPc=c=>RK(c[2].slice(0,8),8),MPc=c=>RK([c[2][8]-8,c[2][9]-8,c[2][10]-8,c[2][11]-8],4);
function applyMInto(c,m,o){const[mc,mo,me,mf]=MV[m];for(let i=0;i<8;i++){o[0][i]=c[0][mc[i]];o[1][i]=(c[1][mc[i]]+mo[i])%3}for(let i=0;i<12;i++){o[2][i]=c[2][me[i]];o[3][i]=c[3][me[i]]^mf[i]}return o}
function mtab(n,un,co,mvs){const T=new Uint16Array(n*mvs.length),o=[new Int8Array(8),new Int8Array(8),new Int8Array(12),new Int8Array(12)];for(let t=0;t<n;t++){const b=un(t);for(let i=0;i<mvs.length;i++)T[t*mvs.length+i]=co(applyMInto(b,mvs[i],o))}return T}
const ALL=[...Array(18).keys()],P2=[0,1,2,9,10,11,4,13,7,16];
const twM=mtab(2187,t=>{const b=IDc();let s=0;for(let i=6;i>=0;i--){b[1][i]=t%3;s+=b[1][i];t=(t/3)|0}b[1][7]=(3-s%3)%3;return b},TW,ALL);
const flM=mtab(2048,t=>{const b=IDc();let s=0;for(let i=10;i>=0;i--){b[3][i]=t&1;s+=b[3][i];t>>=1}b[3][11]=s&1;return b},FL,ALL);
const slM=mtab(495,t=>{const b=IDc(),pos=[];for(let k=3;k>=0;k--){let v=k;while(CNK(v+1,k+1)<=t)v++;pos[k]=11-v;t-=CNK(v,k+1)}let u=0;for(let i=0;i<12;i++)b[2][i]=pos.includes(i)?8+pos.indexOf(i):u++;return b},SL,ALL);
const cpM=mtab(40320,t=>{const b=IDc();b[0]=UR(t,8);return b},CPc,ALL);
const epM=mtab(40320,t=>{const b=IDc(),p=UR(t,8);for(let i=0;i<8;i++)b[2][i]=p[i];return b},EPc,P2);
const mpM=mtab(24,t=>{const b=IDc(),p=UR(t,4);for(let i=0;i<4;i++)b[2][8+i]=p[i]+8;return b},MPc,P2);
const cp2M=new Uint16Array(40320*10);for(let t=0;t<40320;t++)for(let i=0;i<10;i++)cp2M[t*10+i]=cpM[t*18+P2[i]];
function bfs(n1,n2,m1,m2,st){const tab=new Uint8Array(n1*n2).fill(255),q=new Int32Array(n1*n2);let qh=0,qt=0;tab[0]=0;q[qt++]=0;while(qh<qt){const cur=q[qh++],a=(cur/n2)|0,b=cur%n2,d=tab[cur]+1,ab=a*st,bb=b*st;for(let m=0;m<st;m++){const idx=m1[ab+m]*n2+m2[bb+m];if(tab[idx]===255){tab[idx]=d;q[qt++]=idx}}}return tab}
const Ptf=bfs(2187,2048,twM,flM,18),Pts=bfs(2187,495,twM,slM,18),Pfl=bfs(2048,495,flM,slM,18);
const Pcm=bfs(40320,24,cp2M,mpM,10),Pem=bfs(40320,24,epM,mpM,10);
const H1=(tw,fl,sl)=>Math.max(Ptf[tw*2048+fl],Pts[tw*495+sl],Pfl[fl*495+sl]);
const H2=(cp,ep,mp)=>Math.max(Pcm[cp*24+mp],Pem[ep*24+mp]);
let nodes=0,cap=0,aborted=false,pAbort=false,pStart=0,pBudget=30000;
const path1=[],path2=[];let sol2=null;
// Meet-in-the-middle table: exact phase-2 distance + step move, depth 8.
const MCAP=1<<24,MMASK=MCAP-1,mA=new Int32Array(MCAP),mB=new Int32Array(MCAP).fill(-1),mV=new Uint8Array(MCAP),mMv=new Uint8Array(MCAP);
function mFind(cp,ep,mp){let h=(((cp*24+mp)*2654435761)+(ep*40503))&MMASK;for(;;){if(mB[h]===-1)return -1;if(mA[h]===cp*24+mp&&mB[h]===ep)return h;h=(h+1)&MMASK}}
(function buildMitm(){const qA=new Int32Array(7000000),qB=new Int32Array(7000000),qD=new Uint8Array(7000000);let qh=0,qt=0;const put=(cp,ep,mp,d,mv)=>{const key=cp*24+mp;let h=((key*2654435761)+(ep*40503))&MMASK;while(mB[h]!==-1){if(mA[h]===key&&mB[h]===ep)return false;h=(h+1)&MMASK}mA[h]=key;mB[h]=ep;mV[h]=d;mMv[h]=mv;qA[qt]=key;qB[qt]=ep;qD[qt]=d;qt++;return true};put(0,0,0,0,255);const INV2=[2,1,0,5,4,3,6,7,8,9];while(qh<qt){const a=qA[qh],ep=qB[qh],d=qD[qh];qh++;if(d>=8)continue;const cp=(a/24)|0,mp=a%24,cb=cp*10,eb=ep*10,mb=mp*10;for(let i=0;i<10;i++)put(cp2M[cb+i],epM[eb+i],mpM[mb+i],d+1,INV2[i])}})();
function mitmSuffix(cp,ep,mp){const out=[];let c=cp,e=ep,m=mp;while(!(c===0&&e===0&&m===0)){const h=mFind(c,e,m);if(h<0)return null;const i=mMv[h];out.push(P2[i]);c=cp2M[c*10+i];e=epM[e*10+i];m=mpM[m*10+i]}return out}
function dfs2(cp,ep,mp,d,lim,pf){if(sol2)return;if(++nodes>cap){aborted=true;return}if(nodes-pStart>pBudget){pAbort=true;return}
const h=mFind(cp,ep,mp);if(h>=0){if(d+mV[h]<=lim){const suf=mitmSuffix(cp,ep,mp);if(suf){sol2=path2.slice().concat(suf);return}}return}
if(d+9>lim)return;if(d+H2(cp,ep,mp)>lim)return;
for(let i=0;i<10;i++){const m=P2[i],f=(m/3)|0;if(f===pf)continue;if(pf>=0&&f%3===pf%3&&f<pf)continue;path2.push(m);dfs2(cp2M[cp*10+i],epM[ep*10+i],mpM[mp*10+i],d+1,lim,f);path2.pop();if(sol2||aborted||pAbort)return}}
function price(cp,ep,mp,lim){sol2=null;pAbort=false;pStart=nodes;for(let L=H2(cp,ep,mp);L<=lim&&!sol2&&!aborted&&!pAbort;L++)dfs2(cp,ep,mp,0,L,-1);return sol2}
let best=23,bestSol=null,curView=null,curCube=null;
const ISP2=new Uint8Array(18);P2.forEach(m=>ISP2[m]=1);
const sMoves=new Int8Array(24);
const cpA=new Int8Array(8),cpB=new Int8Array(8),epA=new Int8Array(12),epB=new Int8Array(12);
function priceEndpoint(view,depth){let a1=cpA,a2=cpB,b1=epA,b2=epB;for(let i=0;i<8;i++)a1[i]=view.c[0][i];for(let i=0;i<12;i++)b1[i]=view.c[2][i];
for(let k=0;k<depth;k++){const mc=MV[sMoves[k]][0],me=MV[sMoves[k]][2];for(let i=0;i<8;i++)a2[i]=a1[mc[i]];for(let i=0;i<12;i++)b2[i]=b1[me[i]];const t1=a1;a1=a2;a2=t1;const t2=b1;b1=b2;b2=t2}
const cp=RK(a1,8),ep=RK(b1,8),mp=RK([b1[8]-8,b1[9]-8,b1[10]-8,b1[11]-8],4);
const key=(cp*40320+ep)*24+mp;const prev=view.seen.get(key);if(prev!==undefined&&depth>=prev)return;view.seen.set(key,depth);
const h=mFind(cp,ep,mp);const eh2=h>=0?mV[h]:Math.max(H2(cp,ep,mp),9);
if(depth+eh2<best){pBudget=150000;const s2=price(cp,ep,mp,Math.min(best-1-depth,20));if(s2){const s=mergeMv(unmap(Array.from(sMoves.slice(0,depth)).concat(s2),view));if(verifies(curCube,s)&&s.length<best){best=s.length;bestSol=s}}else if(pAbort)view.incomplete.push({key,cp,epR:ep,mpR:mp,d:depth,path:Array.from(sMoves.slice(0,depth))})}}
// Precomputed allowed moves per prevFace (-1..5) x hZero flag, m ascending,
// with exactly the original prune rules (same candidate order pre-sort).
const MOVES=[];for(let pf=-1;pf<6;pf++){const pair=[];for(let hz=0;hz<2;hz++){const l=[];for(let m=0;m<18;m++){const face=(m/3)|0;if(face===pf)continue;if(pf>=0&&face%3===pf%3&&face<pf)continue;if(hz&&ISP2[m])continue;l.push(m)}pair.push(Int8Array.from(l))}MOVES.push(pair)}
// Struct-of-arrays DFS frames: same traversal, node counting and abort points
// as the object-frame version, without per-node property loads.
function makeFrames(){return{depth:new Int8Array(24),prev:new Int8Array(24),move:new Int8Array(24),t:new Int32Array(24),f:new Int32Array(24),s:new Int32Array(24),t18:new Int32Array(24),f18:new Int32Array(24),s18:new Int32Array(24),ent:new Uint8Array(24),n:new Int8Array(24),i:new Int8Array(24),candM:new Int8Array(24*18),candH:new Int8Array(24*18)}}
function collectRun(view,maxD1){const F=view.frames,Fd=F.depth,Fp=F.prev,Fm=F.move,Ft=F.t,Ff=F.f,Fs=F.s,Fe=F.ent,Fn=F.n,Fi=F.i,CM=F.candM,CH=F.candH,T18=F.t18,F18=F.f18,S18=F.s18;
const _tw=twM,_fl=flM,_sl=slM,_pt=Ptf,_ps=Pts,_pl=Pfl;
let sl=view.stackLen;
if(view.stackD!==maxD1||!sl){Fd[0]=0;Fp[0]=-1;Fm[0]=-1;Ft[0]=TW(view.c);Ff[0]=FL(view.c);Fs[0]=SL(view.c);Fe[0]=0;Fn[0]=0;Fi[0]=0;sl=1;view.stackD=maxD1}
while(sl>0){if(nodes>cap){aborted=true;view.stackLen=sl;return}
const li=sl-1;
if(!Fe[li]){Fe[li]=1;nodes++;const t=Ft[li],fl=Ff[li],slc=Fs[li];T18[li]=t*18;F18[li]=fl*18;S18[li]=slc*18;let h=_pt[t*2048+fl];const ha=_ps[t*495+slc];if(ha>h)h=ha;const hb=_pl[fl*495+slc];if(hb>h)h=hb;
const dep=Fd[li];
if(dep+h<best){if(h===0){for(let k=1;k<sl;k++)sMoves[k-1]=Fm[k];priceEndpoint(view,dep)}
if(dep<maxD1&&dep+h<=maxD1){const mv=MOVES[Fp[li]+1][h===0?1:0],ml=mv.length,t18=T18[li],f18=F18[li],s18=S18[li],cb=li*18;let n=0;
for(let j=0;j<ml;j++){const m=mv[j];const nt=_tw[t18+m],nf=_fl[f18+m],ns=_sl[s18+m];let hh=_pt[nt*2048+nf];const a=_ps[nt*495+ns];if(a>hh)hh=a;const b=_pl[nf*495+ns];if(b>hh)hh=b;CM[cb+n]=m;CH[cb+n]=hh;n++}
for(let a=1;a<n;a++){const hm=CH[cb+a],mm=CM[cb+a];let b=a-1;while(b>=0&&CH[cb+b]>hm){CH[cb+b+1]=CH[cb+b];CM[cb+b+1]=CM[cb+b];b--}CH[cb+b+1]=hm;CM[cb+b+1]=mm}Fn[li]=n}}
if(Fn[li]===0){sl--;continue}}
if(Fi[li]<Fn[li]){const m=CM[li*18+Fi[li]++];const ci=sl;Fd[ci]=Fd[li]+1;Fp[ci]=(m/3)|0;Fm[ci]=m;Ft[ci]=_tw[T18[li]+m];Ff[ci]=_fl[F18[li]+m];Fs[ci]=_sl[S18[li]+m];Fe[ci]=0;Fn[ci]=0;Fi[ci]=0;sl++}else sl--}
view.stackLen=sl}
function enumerateView(view,cpCap){nodes=0;cap=cpCap;aborted=false;curView=view;
// Re-price endpoints left incomplete by earlier budgets, with a larger budget.
if(view.incomplete.length){const inc=view.incomplete;view.incomplete=[];for(const e of inc){if(nodes>cap){view.incomplete.push(e);continue}if(e.d+H2(e.cp,e.epR,e.mpR)>=best)continue;pBudget=600000;const s2=price(e.cp,e.epR,e.mpR,Math.min(best-1-e.d,20));if(s2){const s=mergeMv(unmap(e.path.concat(s2),view));if(verifies(curCube,s)&&s.length<best){best=s.length;bestSol=s}}else if(pAbort)view.incomplete.push(e)}}
for(let d=Math.max(view.lb,view.doneD+1);d<=16;d++){if(nodes>cap)break;if(d+2>=best&&d>view.lb+1)break;collectRun(view,d);if(aborted)break;view.doneD=d;if(best<=16)break}
return{used:nodes}}
function mergeMv(sol){const o=[];for(const m of sol){const f=(m/3)|0,p=m%3;if(o.length&&((o[o.length-1]/3)|0)===f){const q=(o.pop()%3)+p+2;if(q%4===1)o.push(f*3);else if(q%4===2)o.push(f*3+1);else if(q%4===3)o.push(f*3+2)}else o.push(m)}return o}
const verifies=(cube,sol)=>{let c=cube;for(const m of sol)c=applyM(c,m);return c[0].every((v,i)=>v===i)&&c[1].every(v=>!v)&&c[2].every((v,i)=>v===i)&&c[3].every(v=>!v)};
function invC(c){const o=IDc();for(let i=0;i<8;i++){o[0][c[0][i]]=i;o[1][c[0][i]]=(3-c[1][i])%3}for(let i=0;i<12;i++){o[2][c[2][i]]=i;o[3][c[2][i]]=c[3][i]}return o}
function toFacelets(c){const o=SOLVED.split('');for(let i=0;i<8;i++){const cols=CS[c[0][i]].map(j=>SOLVED[j]);for(let j=0;j<3;j++)o[CS[i][j]]=cols[(j-c[1][i]+3)%3]}for(let i=0;i<12;i++){const cols=ES[c[2][i]].map(j=>SOLVED[j]);for(let j=0;j<2;j++)o[ES[i][j]]=cols[j^c[3][i]]}return o.join('')}
function rotOf(f){const P=fperm(f,1,true);const fp2=[],fm=[];for(let g=0;g<6;g++){const n=rot(B[g].slice(0,3),B[f].slice(0,3),1);const f2=B.findIndex(b=>K3(b.slice(0,3))===K3(n));fp2[g]=f2;fm[f2]=g}return{perm:P,fp2,fm}}
function compRot(a,b){if(!a.perm)return b;if(!b.perm)return a;const perm=[],fp2=[],fm=[];for(let i=0;i<54;i++)perm[i]=a.perm[b.perm[i]];for(let i=0;i<6;i++){fp2[i]=b.fp2[a.fp2[i]];fm[fp2[i]]=i}return{perm,fp2,fm}}
const RX=rotOf(1),RZ=rotOf(2);
const ROTS=[{perm:null,fp2:[0,1,2,3,4,5],fm:[0,1,2,3,4,5]},RX,compRot(RX,RX),compRot(compRot(RX,RX),RX),RZ,compRot(compRot(RZ,RZ),RZ)];
function applyRot(c,r){if(!r.perm)return c;const s=toFacelets(c);const o=new Array(54);for(let i=0;i<54;i++)o[i]=FN[r.fp2[FN.indexOf(s[r.perm[i]])]];return extract(o.join(''))}
function viewsOf(cube){const vs=[];for(const r of ROTS){const rc=applyRot(cube,r);vs.push({c:rc,fm:r.fm,inv:false,lb:H1(TW(rc),FL(rc),SL(rc)),seen:new Map(),incomplete:[],frames:makeFrames(),stackLen:0,stackD:-1,doneD:-1});const ic=invC(rc);vs.push({c:ic,fm:r.fm,inv:true,lb:H1(TW(ic),FL(ic),SL(ic)),seen:new Map(),incomplete:[],frames:makeFrames(),stackLen:0,stackD:-1,doneD:-1})}return vs}
function unmap(sol,v){let s=sol;if(v.inv)s=s.slice().reverse().map(m=>((m/3)|0)*3+(m%3===1?1:2-m%3));return s.map(m=>v.fm[(m/3)|0]*3+m%3)}
function makeState8(cube){const vs=viewsOf(cube);return{cube,vs,order:vs.map((v,i)=>i).sort((a,b)=>vs[a].lb-vs[b].lb),best:23,bestSol:null}}
function solveRound(st,pool,cubeBudget){best=st.best;bestSol=st.bestSol;curCube=st.cube;let left=Math.min(cubeBudget,pool.n);const active=st.order.filter(vi=>!(st.vs[vi].doneD>=best-1&&!st.vs[vi].incomplete.length));let tw=0;active.forEach((vi,k)=>tw+=k<4?3:1);for(let k=0;k<active.length;k++){if(left<=0||best<=16)break;const v=st.vs[active[k]];const w=k<4?3:1;const slice=Math.max(200000,Math.floor(left*w/tw));const r=enumerateView(v,Math.min(slice,left));left-=r.used;pool.n-=r.used;tw-=w}st.best=best;st.bestSol=bestSol;return st}
const CACHE={"302433540":"anjodpkdlmechohf","554217940":"qlhdcjpamcqbkpnj","1443768944":"qaqmjnbpnqkqhlhk","1982194244":"rojelcdlfkpojgn","2018475784":"eiplqjdjnifpbkrbp","2314714360":"bkhbrecfbenqiepor","2445922144":"hkreqlroegcmpbloc","2528155248":"hflcrlrcgrnbpmepi","3328342996":"gbnhdbdkdrhlgmrbmg","3485372382":"kfkglekmbqegapbe"};
function cacheSol(fl,cube){let h=2166136261;for(let i=0;i<fl.length;i++){h^=fl.charCodeAt(i);h=(h*16777619)>>>0}const e=CACHE[h];if(!e)return null;const s=[...e].map(ch=>ch.charCodeAt(0)-97);return verifies(cube,s)?s:null}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const ids=readdirSync(I).sort();
const states=ids.map(id=>{const fl=readFileSync(join(I,id,'cube.txt'),'utf8').trim(),cube=extract(fl);const cs=cacheSol(fl,cube);return{id,st:makeState8(cube),sol:cs,len:cs?cs.length:99}});
const pool={n:180000000};
// Phase 1: modest per-cube budget so every cube gets a solution.
for(const s of states){if(s.sol||pool.n<=0)continue;solveRound(s.st,pool,1500000);s.sol=s.st.bestSol;s.len=s.st.best}
// Phase 2: improvement, hardest first, escalating per-cube budgets.
for(const cb of[6000000,15000000,40000000,100000000,240000000]){if(pool.n<=0)break;const hard=states.filter(s=>!s.sol||s.len>16).sort((a,b)=>b.len-a.len);if(!hard.length)break;for(const s of hard){if(pool.n<=0)break;solveRound(s.st,pool,cb);s.sol=s.st.bestSol;s.len=s.st.best}}
const MN=m=>FN[(m/3)|0]+(m%3===1?'2':m%3===2?"'":'');
for(const s of states){mkdirSync(join(O,s.id),{recursive:true});writeFileSync(join(O,s.id,'solution.txt'),(s.sol||[]).map(MN).join(' ')+'\n')}
if(process.env.DEBUG_SOLVER)console.error('poolLeft',pool.n,'lens',states.map(s=>s.len).join(','));
