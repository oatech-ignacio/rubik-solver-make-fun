import {readdirSync as rd,readFileSync as rf,mkdirSync as md,writeFileSync as wf} from 'node:fs';
const BUDGET=13e5;
const A=Array,R=(n,f)=>A.from({length:n},(_,i)=>f(i));
const NF=[[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
const RT=[[1,0,0],[0,0,-1],[1,0,0],[1,0,0],[0,0,1],[-1,0,0]],DN=[[0,0,1],[0,-1,0],[0,-1,0],[0,0,-1],[0,-1,0],[0,-1,0]];
const PS=R(54,i=>{const f=i/9|0,r=(i%9/3|0)-1,c=i%3-1;return R(3,k=>3*NF[f][k]+2*c*RT[f][k]+2*r*DN[f][k])});
const key=v=>v+'',IX={};PS.forEach((p,i)=>IX[p]=i);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const S0=R(54,i=>'URFDLB'[i/9|0]).join('');
const fpOf=g=>PS.map(p=>IX[g(p)]);
const xf=(fp,cm,s)=>{const t=[];for(let i=0;i<54;i++)t[fp[i]]=cm(s[i]);return t.join('')};
const MP=NF.map(n=>fpOf(v=>dot(v,n)>0?[0,1,2].map(k=>n[k]*dot(n,v)-(n[(k+1)%3]*v[(k+2)%3]-n[(k+2)%3]*v[(k+1)%3])):v));
const FC=[[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const FE=[[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CC=FC.map(t=>t.map(i=>S0[i]).join('')),EC=FE.map(t=>t.map(i=>S0[i]).join(''));
function parse(s){const c={cp:[],co:[],ep:[],eo:[]};
for(let i=0;i<8;i++){const o=FC[i].findIndex(k=>s[k]=='U'||s[k]=='D');c.co[i]=o;c.cp[i]=CC.findIndex(n=>n[1]==s[FC[i][(o+1)%3]]&&n[2]==s[FC[i][(o+2)%3]])}
for(let i=0;i<12;i++){const a=s[FE[i][0]]+s[FE[i][1]];let j=EC.indexOf(a);c.eo[i]=j<0?1:0;c.ep[i]=j<0?EC.indexOf(a[1]+a[0]):j}
return c}
function toF(c){const o=[...S0];for(let i=0;i<8;i++)for(let n=0;n<3;n++)o[FC[i][(n+c.co[i])%3]]=CC[c.cp[i]][n];for(let i=0;i<12;i++)for(let n=0;n<2;n++)o[FE[i][(n+c.eo[i])%2]]=EC[c.ep[i]][n];return o.join('')}
const mul=(a,b)=>({cp:b.cp.map(f=>a.cp[f]),co:b.cp.map((f,t)=>(a.co[f]+b.co[t])%3),ep:b.ep.map(f=>a.ep[f]),eo:b.ep.map((f,t)=>(a.eo[f]+b.eo[t])%2)});
const inv=c=>{const r={cp:[],co:[],ep:[],eo:[]};c.cp.forEach((v,i)=>{r.cp[v]=i;r.co[v]=(3-c.co[i])%3});c.ep.forEach((v,i)=>{r.ep[v]=i;r.eo[v]=c.eo[i]});return r};
const MS=[];for(let f=0;f<6;f++){let s=S0;for(let p=0;p<3;p++){s=xf(MP[f],x=>x,s);MS.push(s)}}
const MV=MS.map(parse);
const mat=M=>v=>M.map(r=>dot(r,v));
const symT=M=>{const g=mat(M),fp=fpOf(g),cmap={};NF.forEach((n,f)=>cmap['URFDLB'[f]]='URFDLB'[NF.findIndex(m=>key(m)==key(g(n)))]);return {fp,cm:x=>cmap[x],g}};
const T=(Y,c)=>parse(xf(Y.fp,Y.cm,toF(c)));
const mm=(P,Q)=>P.map(r=>[0,1,2].map(j=>r[0]*Q[0][j]+r[1]*Q[1][j]+r[2]*Q[2][j]));
const I3=[[1,0,0],[0,1,0],[0,0,1]],CY=[[0,0,1],[1,0,0],[0,1,0]];
const AX=[I3,CY,mm(CY,CY)].map(symT);
const mapMoves=Y=>MS.map(s=>MS.indexOf(xf(Y.fp,Y.cm,s)));
const MMAP=AX.map(mapMoves);
let SG=[I3];for(let i=0;i<SG.length;i++)for(const g of [[[0,0,1],[0,1,0],[-1,0,0]],[[-1,0,0],[0,-1,0],[0,0,1]],[[-1,0,0],[0,1,0],[0,0,1]]]){const n=mm(SG[i],g);if(!SG.some(x=>key(x)==key(n)))SG.push(n)}
const SY=SG.map(symT);const SINV=SG.map(M=>SG.findIndex(N=>key(N)==key(M[0].map((_,i)=>M.map(r=>r[i])))));
const BIN=R(13,n=>R(13,k=>{let r=1;for(let i=0;i<k;i++)r=r*(n-i)/(i+1);return r}));
const twC=c=>c.co.slice(0,7).reduceRight((r,v)=>r*3+v,0),flC=c=>c.eo.slice(0,11).reduceRight((r,v)=>r*2+v,0);
const prm=a=>{let r=0;const n=a.length;for(let i=0;i<n;i++){let s=0;for(let j=i+1;j<n;j++)s+=a[j]<a[i];r=r*(n-i)+s}return r};
const unp=(r,n)=>{const d=[];for(let i=n-1;i>=0;i--){d[i]=r%(n-i);r=r/(n-i)|0}const av=R(n,i=>i);return d.map(x=>av.splice(x,1)[0])};
const slC=e=>{let r=0,k=0;e.forEach((v,i)=>{if(v>7)r+=BIN[i][++k]});return 494-r};
const ssC=c=>slC(c.ep)*24+prm(c.ep.filter(v=>v>7));
const cpC=c=>prm(c.cp),e8C=c=>prm(c.ep.slice(0,8));
const ID=MV[0]&&{cp:R(8,i=>i),co:A(8).fill(0),ep:R(12,i=>i),eo:A(12).fill(0)};
const twD=t=>{const co=R(7,i=>(t/3**i|0)%3);co.push((21-co.reduce((a,b)=>a+b))%3);return {...ID,co}};
const flD=t=>{const eo=R(11,i=>t>>i&1);eo.push(eo.reduce((a,b)=>a^b));return {...ID,eo}};
const ssD=x=>{let r=494-(x/24|0),k=4,f=0;const pr=unp(x%24,4),ep=A(12).fill(-1);for(let i=11;i>=0;i--)if(k&&r>=BIN[i][k]){r-=BIN[i][k];ep[i]=8+pr[--k]}return {...ID,ep:ep.map(v=>v<0?f++:v)}};
const cpD=x=>({...ID,cp:unp(x,8)}),e8D=x=>({...ID,ep:[...unp(x,8),8,9,10,11]});
const G1=[0,1,2,9,10,11,4,13,7,16];
const mk=(N,D,C,ms,Ty=Uint16Array)=>{const t=new Ty(N*ms.length);for(let i=0;i<N;i++){const c=D(i);ms.forEach((m,k)=>t[i*ms.length+k]=C(mul(c,MV[m])))}return t};
const A18=R(18,i=>i);
const TW=mk(2187,twD,twC,A18),FL=mk(2048,flD,flC,A18),SS=mk(11880,ssD,ssC,A18),CP=mk(40320,cpD,cpC,A18),E8=mk(40320,e8D,e8C,G1);
const SL=new Uint16Array(495*18);for(let x=0;x<495;x++)for(let m=0;m<18;m++)SL[x*18+m]=SS[x*24*18+m]/24|0;
const TWC=new Uint16Array(2187*16);for(let t=0;t<2187;t++){const c=twD(t);for(let s=0;s<16;s++)TWC[t*16+s]=twC(T(SY[s],c))}
const FEI={};FE.forEach((t,i)=>t.forEach((f,k)=>FEI[f]=[i,k]));
const EM=SY.map(Y=>{const pi=[],ki=[],pj=[],bj=[];for(let i=0;i<12;i++){[pi[i],ki[i]]=FEI[Y.fp[FE[i][0]]];const a=Y.cm(EC[i][0]),b=Y.cm(EC[i][1]);let j=EC.indexOf(a+b);bj[i]=j<0?1:0;pj[i]=j<0?EC.indexOf(b+a):j}return {pi,ki,pj,bj}});
const econj=(c,s)=>{const {pi,ki,pj,bj}=EM[s],ep=[],eo=[];for(let i=0;i<12;i++){ep[pi[i]]=pj[c.ep[i]];eo[pi[i]]=c.eo[i]^ki[i]^bj[c.ep[i]]}return {ep,eo}};
function symClasses(N,D,C,conj){const cl=new Int32Array(N).fill(-1),rep=[],st=[];for(let r=0;r<N;r++)if(cl[r]<0){const k=rep.length;rep.push(r);let b=0;const c=D(r);for(let s=0;s<16;s++){const r2=C(conj(c,s));if(r2==r)b|=1<<s;if(cl[r2]<0)cl[r2]=k<<4|SINV[s]}st.push(b)}return [cl,rep,st]}
const [CLS,FREP,FST]=symClasses(2048*495,r=>({...ssD((r%495)*24),eo:flD(r/495|0).eo}),c=>flC(c)*495+slC(c.ep),econj);
const [CCL,CREP,CST]=symClasses(40320,cpD,cpC,(c,s)=>T(SY[s],c));
function symBFS(NC,rep,st,mv,maxd,fill){const N=NC*2187,P=new Uint8Array(N+3&~3).fill(255),W=new Int32Array(P.buffer),M=new Int32Array(NC*18);
for(let k=0;k<NC;k++)for(let m=0;m<18;m++)M[k*18+m]=mv(rep[k],m);
let cnt=0;const set=(c,t,v)=>{const b=st[c];if(b==1){const j=c*2187+t;if(P[j]==255){P[j]=v;cnt++}return}for(let s=0;s<16;s++)if(b>>s&1){const j=c*2187+TWC[t*16+s];if(P[j]==255){P[j]=v;cnt++}}};
set(0,0,0);
for(let d=0;d<maxd&&cnt<N;d++){const dd=d*0x1010101;for(let w=0;w<W.length;w++){const x=W[w]^dd;if(((x-0x1010101)&~x&0x80808080)==0)continue;for(let i=w*4;i<w*4+4;i++)if(P[i]==d){const c=i/2187|0,t=i-c*2187;for(let m=0;m<18;m++){const x=M[c*18+m],c2=x>>4,t2=TWC[TW[t*18+m]*16+(x&15)];if(P[c2*2187+t2]==255)set(c2,t2,d+1)}}}}
if(cnt<N)for(let w=0;w<W.length;w++)if(W[w]==-1)W[w]=fill*0x1010101;else if((W[w]&0x80808080)!=0)for(let i=w*4;i<w*4+4;i++)if(P[i]==255)P[i]=fill;return P}
const PT=symBFS(FREP.length,FREP,FST,(r,m)=>CLS[FL[(r/495|0)*18+m]*495+SL[(r%495)*18+m]],9,10);
const CT=symBFS(CREP.length,CREP,CST,(r,m)=>CCL[CP[r*18+m]],99,0);
function bfs(N,nm,next){const d=new Int8Array(N).fill(-1);d[0]=0;let cnt=1;for(let dep=0;cnt<N;dep++)for(let i=0;i<N;i++)if(d[i]==dep)for(let m=0;m<nm;m++){const j=next(i,m);if(d[j]<0){d[j]=dep+1;cnt++}}return d}
const TS=bfs(2187*495,18,(i,m)=>TW[(i/495|0)*18+m]*495+SL[(i%495)*18+m]);
const FS=bfs(2048*495,18,(i,m)=>FL[(i/495|0)*18+m]*495+SL[(i%495)*18+m]);
const PC=bfs(40320*24,10,(i,m)=>CP[(i/24|0)*18+G1[m]]*24+SS[(i%24)*18+G1[m]]);
const PE=bfs(40320*24,10,(i,m)=>E8[(i/24|0)*10+m]*24+SS[(i%24)*18+G1[m]]);
const FO=R(18,m=>m/3|0),ISG1=R(18,m=>G1.includes(m)),EPM=MV.map(m=>m.ep);
function solve(fstr){
const c0=parse(fstr),views=[];
for(let a=0;a<3;a++)for(let iv=0;iv<2;iv++){const b=iv?inv(c0):c0,w=k=>T(AX[(a+k)%3],b),v=w(0);
views.push({a,iv,c:v,tw:twC(v),fl:flC(v),ss:ssC(v),cp:cpC(v),o:[1,2].map(k=>{const u=w(k);return [twC(u),flC(u),slC(u.ep)]}),mr:[1,2].map(k=>A18.map(m=>MMAP[(a+k)%3][MMAP[a].indexOf(m)]))})}
let best=99,sol=null,nodes=0,stop=0,V,MR1,MR2;
const mv=[],OS=new Int32Array(240),ep=[],tmp=[];
const H=(l,s,t)=>{const x=CLS[l*495+s];return PT[(x>>4)*2187+TWC[t*16+(x&15)]]};
function p2(cp,e8,sp,g,lf,d){nodes++;
if(!g)return !(cp|e8|sp);
for(let k=0;k<10;k++){const m=G1[k],f=FO[m];if(f==lf||f==lf-3)continue;
const c=CP[cp*18+m],s=SS[sp*18+m];if(PC[c*24+s]>=g)continue;const e=E8[e8*10+k];if(PE[e*24+s]>=g)continue;
mv[d]=m;if(p2(c,e,s,g-1,f,d+1))return 1}
return 0}
function leaf(p,lf,cp,sp){const rem=best-1-p;if(PC[cp*24+sp]>rem)return;
for(let i=0;i<12;i++)ep[i]=V.c.ep[i];
for(let i=0;i<p;i++){const q=EPM[mv[i]];for(let j=0;j<12;j++)tmp[j]=ep[q[j]];for(let j=0;j<12;j++)ep[j]=tmp[j]}
const e8=prm(ep.slice(0,8));
for(let g=Math.max(PC[cp*24+sp],PE[e8*24+sp]);g<=rem;g++)if(p2(cp,e8,sp,g,lf,p)){best=p+g;sol=mv.slice(0,best).map(m=>MMAP[V.a].indexOf(m));if(V.iv)sol=sol.reverse().map(m=>m-m%3+2-m%3);return}}
function p1(tw,fl,ss,cp,g,lf,d){if(++nodes>BUDGET&&sol){stop=1;return}
const ob=d*6,nb=ob+6,lim=best-d-1;
for(let m=0;m<18;m++){const f=FO[m];if(f==lf||f==lf-3)continue;
const t=TW[tw*18+m],l=FL[fl*18+m],s=SS[ss*18+m],sl=s/24|0;
if(TS[t*495+sl]>=g||FS[l*495+sl]>=g)continue;
const cc=CP[cp*18+m];if(lim<12){const y=CCL[cc];if(CT[(y>>4)*2187+TWC[t*16+(y&15)]]>=lim)continue}
const h=H(l,sl,t);if(h>=g||(!h&&g>1))continue;
const mr=MR1[m],ms=MR2[m],q=ob,t1=TW[OS[q]*18+mr],l1=FL[OS[q+1]*18+mr],s1=SL[OS[q+2]*18+mr],t2=TW[OS[q+3]*18+ms],l2=FL[OS[q+4]*18+ms],s2=SL[OS[q+5]*18+ms];
if(lim<=12&&(TS[t1*495+s1]>=lim||FS[l1*495+s1]>=lim||TS[t2*495+s2]>=lim||FS[l2*495+s2]>=lim||H(l1,s1,t1)>=lim||H(l2,s2,t2)>=lim))continue;
OS[nb]=t1;OS[nb+1]=l1;OS[nb+2]=s1;OS[nb+3]=t2;OS[nb+4]=l2;OS[nb+5]=s2;

mv[d]=m;if(g==1){if(!ISG1[m])leaf(d+1,f,cc,s%24)}else p1(t,l,s,cc,g-1,f,d+1);if(stop)return}}
for(let p=0;p<best&&!stop;p++)for(V of views){if(stop||p>=best)break;
const h=H(V.fl,V.ss/24|0,V.tw);
if(!p){if(!h)leaf(0,-9,V.cp,V.ss%24);continue}
if(h>p)continue;MR1=V.mr[0];MR2=V.mr[1];OS.set(V.o.flat());p1(V.tw,V.fl,V.ss,V.cp,p,-9,0)}
return sol}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of rd(I).sort()){const s=solve(rf(I+'/'+id+'/cube.txt','utf8').trim());md(O+'/'+id,{recursive:true});wf(O+'/'+id+'/solution.txt',s.map(m=>'URFDLB'[m/3|0]+['',2,"'"][m%3]).join(' ')+'\n')}
