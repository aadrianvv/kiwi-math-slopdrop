console.log(JSON.stringify((() => {
"use strict";
const e=2**-48, U=x=>x+(Math.abs(x)+1)*e,D=x=>x-(Math.abs(x)+1)*e;
const zero=[0,0],one=[1,1], PI=[D(3.141592653589793),U(3.141592653589793)];
function add(x,y){return [D(x[0]+y[0]),U(x[1]+y[1])]}
function sub(x,y){return [D(x[0]-y[1]),U(x[1]-y[0])]}
function mulp(x,y){return [Math.max(0,D(x[0]*y[0])),U(x[1]*y[1])]}
function divp(x,y){if(!(y[0]>0))throw "zero denom";return [Math.max(0,D(x[0]/y[1])),U(x[1]/y[0])]}
function nonneg(x){return [Math.max(0,x[0]),Math.max(0,x[1])]}
function abs(x){return [Math.max(0,x[0],-x[1]),Math.max(x[1],-x[0])]}
function sq(x){let a=abs(x);return mulp(a,a);}
function sqrtp(x){
 const l=Math.max(0,D(Math.sqrt(x[0]))),u=U(Math.sqrt(x[1]));
 if((l>0&&(l*l)*(1+2**-49)>x[0])||(u*u)*(1-2**-49)<x[1])throw "sqrt check "+JSON.stringify([x,l,u]);
 return [l,u];
}
function prob(x){return [Math.max(0,x[0]),Math.min(1,x[1])]}
function sinfrac(f){
 if(f===0)return zero;if(f===1)return one;
 let x=mulp(PI,[Math.max(0,D(f/2)),U(f/2)]),x2=mulp(x,x),cur=x,sum=x;
 for(let k=1;k<=12;k++){let z=(2*k)*(2*k+1);cur=divp(mulp(cur,x2),[z,z]);sum=k%2?sub(sum,cur):add(sum,cur);}
 return prob(add(sum,[-1e-20,1e-20]));
}
function tanfrac(f){return divp(sinfrac(f),sinfrac(1-f))}
const Q=1024,JG=1024,JN=128,FN=96,GN=128,FG=384,FH=192,N=64;
const Sl=[],Su=[];for(let i=0;i<=Q;i++){let v=sinfrac(i/Q);Sl.push(v[0]);Su.push(v[1]);}
function asinIndexLo(x){if(x<=0)return 0;if(x>=1)return Q;let a=0,b=Q;while(b-a>1){let c=(a+b)>>1;if(Su[c]<=x)a=c;else b=c;}return a;}
function asinIndexHi(x){if(x<=0)return 0;if(x>=1)return Q;let a=0,b=Q;while(b-a>1){let c=(a+b)>>1;if(Sl[c]>=x)b=c;else a=c;}return b;}
const jSin=[];for(let i=0;i<JN;i++)jSin.push(sinfrac((i+.5)/JN));
const jLo=[],jHi=[];
for(let k=0;k<=JG;k++){
 let t=k/JG,s=0,T=0;for(let u of jSin){s+=asinIndexLo(D(t*u[0]));T+=asinIndexHi(U(t*u[1]));}
 jLo.push(Math.max(0,D(s/(Q*JN)-1/(2*JN))));
 jHi.push(Math.min(1,U(T/(Q*JN)+1/(2*JN))));
}
function jBound(x,up){ // x >= 0 is a single exactly representable number
 if(x===0)return 0;
 if(x<=1)return up?jHi[Math.ceil(x*JG)]:jLo[Math.floor(x*JG)];
 if(up){let a=Math.max(0,D(1/x));return Math.min(1,U(1-jLo[Math.floor(a*JG)]));}
 let a=Math.min(1,U(1/x));return Math.max(0,D(1-jHi[Math.ceil(a*JG)]));
}
const fSin=[],fCos=[],fGrid=Array(FG+1),fLo=[],fHi=[],RRl=[],RRu=[];
for(let i=0;i<FN;i++){let a=(i+.5)/FN;fSin.push(sq(sinfrac(a)));fCos.push(sq(sinfrac(1-a)));}
for(let i=0;i<FN;i++){
 let y=tanfrac((i+.5)/FN);
 let s2=sq(mulp(add(sqrtp(add([4,4],sq(y))),y),[.5,.5]));
 for(let j=0;j<FN;j++){
  let inv=divp(one,sqrtp(add(mulp(fSin[j],s2),divp(fCos[j],s2))));
  RRl.push(inv[0]);RRu.push(inv[1]);
 }
}
fGrid[FH]=one;let fac=[33/32,33/32];
for(let i=FH+1;i<=FG;i++)fGrid[i]=mulp(fGrid[i-1],fac);
for(let i=FH-1;i>=0;i--)fGrid[i]=divp(fGrid[i+1],fac);
for(let i=0;i<=FG;i++){
 let a=0,b=0,x=fGrid[i][0],z=fGrid[i][1];for(let j=0;j<RRl.length;j++){
  a+=asinIndexLo(D(RRl[j]/z));b+=asinIndexHi(U(RRu[j]/x));
 }
 // Absolute midpoint error of product quadrature <= 3/(2FN).
 fLo.push(Math.max(0,D(a/(RRl.length*Q)-U(3/(2*FN)))));
 fHi.push(Math.min(1,U(b/(RRl.length*Q)+U(3/(2*FN)))));
}
function fBound(b,up){
 if(b===0)return 1;if(b===Infinity)return 0;
 if(up){if(b<fGrid[0][1])return 1;if(b>=fGrid[FG][1])return fHi[FG];let a=0,z=FG;
  while(z-a>1){let m=(a+z)>>1;if(fGrid[m][1]<=b)a=m;else z=m;}return fHi[a];}
 if(b>fGrid[FG][0])return 0;if(b<=fGrid[0][0])return fLo[0];let a=0,z=FG;
 while(z-a>1){let m=(a+z)>>1;if(fGrid[m][0]>=b)z=m;else a=m;}return fLo[z];
}
const Y=[];for(let i=0;i<GN;i++){let u=(i+.5)/GN-.5,y=tanfrac(2*Math.abs(u));Y.push(u>0?y:[-y[1],-y[0]]);}
function gBound(A,B,up){
 if(B===0)return 2;if(B===Infinity)return 0;
 function Jof(m){let x=divp(sqrtp(add(one,sq(m))),[B,B]);return jBound(up?x[1]:x[0],up);}
 let a=[A,A],s=0;for(let y of Y)s=up?U(s+Jof(sub(y,a))):D(s+Jof(sub(y,a)));
 return up?Math.min(2,U(Jof(a)+Math.min(1,U(s/GN+1/GN)))):Math.max(0,D(Jof(a)+Math.max(0,D(s/GN-1/GN))));
}
let t=[],c=[];for(let i=0;i<N;i++){let a=tanfrac(i/N);t.push(a);c.push(sqrtp(add(one,sq(a))));}
const h=[zero,zero]; // signed expectations of the differences for A and C
function accum(j,a,b,w){h[j]=add(h[j],mulpSigned([a,b],w));}
function mulpSigned(x,w){return [D(x[0]*w),U(x[1]*w)]}
for(let i=0;i<N;i++)for(let j=0;j<=i;j++){
 let w=(i===j?1:2)/(N*N);
 if(i===N-1){accum(0,-1,0,w);accum(1,-2,0,w);continue;}
 let bpl=add(c[i],c[j])[0],bph=add(c[i+1],c[j+1])[1],bml=nonneg(sub(c[i],c[j+1]))[0],bmh=nonneg(sub(c[i+1],c[j]))[1];
 accum(0,D(fBound(bph,false)-fBound(bml,true)),U(fBound(bpl,true)-fBound(bmh,false)),w);
 for(let sg=0;sg<2;sg++){
  let al=sg?nonneg(sub(t[i],t[j+1]))[0]:add(t[i],t[j])[0],ah=sg?sub(t[i+1],t[j])[1]:add(t[i+1],t[j+1])[1];
  accum(1,D(gBound(al,bph,false)-gBound(ah,bml,true)),U(gBound(ah,bpl,true)-gBound(al,bmh,false)),w/2);
 }
}
const ans=h.map(x=>add([.5,.5],mulpSigned(x,.25)));
if(!(ans[0][0]>.37&&ans[1][0]>.21&&ans[1][1]<.35))throw new Error(JSON.stringify(ans));
return ans;
})()));
