# Reproducible speed check: three equal cookies \(p=9/10\)

This supplement changes no proof in the [exact speed manuscript](madden-et-al-excited-walk-exact-analytic-ballistic-speed.md). For three cookies of strength \(9/10\), the speed is in \((0.72869880776360,\ 0.72869880776362)\); the invariant masses \(\pi_0,\pi_1\) are approximately \(0.884004328148605\) and \(0.0978170614804154\).

Set \(z=1/t=1-s\). Then \(f=(1+z)^{-1}\), \(A=(1+\frac45z)^3/(1+z)\), \(\delta=12/5\). For \(p=9/10,\ q=1/10\), direct cookie-word enumeration gives \(g_0=p+pqs+pq^2s^2+q^3s^3f\) and \(g_1=p^2+2p^2qs+3pq^2s^2f+q^3s^3f^2\). Use \(r_0=g_0-A,\ r_1=g_1-Af\). The replay finds \(u_{00}=1.08,\ u_{01}=-0.144,\ u_{10}=81/175,\ u_{11}=-1053/1750\) (the last two are \(0.462857\ldots\) and \(-0.601714\ldots\)). It uses denominator \((1+z)^{L+1}\) for the residual, and checks its first \(L+2\) coefficients are exactly zero.

Normalize the homogeneous solution at \(t=1\), and subtract \(h_i(1)Q(t)/Q(1)\) from \(h_i\); call the resulting particular \(\widehat h_i\). For \(L=6\) and each \(i\), differentiate (6) at 1. Since \(C_n(t)=Q(t)/Q(t+n)\), one obtains
\[
  \widehat h_i'(1)=P_i'(1)-\ell_Q(1)P_i(1)
      +\sum_{n\ge0}C_n(1)\big[b_i'(1+n)-\ell_Q(1+n)b_i(1+n)\big],
       \qquad
  \ell_Q(t)=\frac1t+3\big(\psi(t)-\psi(t+\tfrac45)\big).
\]
Here \(\psi=\Gamma'/\Gamma\). The linear equations are \(u_{00}\pi_0+u_{10}\pi_1=1\) and \((1-\widehat h_1'(1))\pi_1=(\ell_Q(1)+\widehat h_0'(1))\pi_0\). Finally use (9) of the main proof.

**Error bounds.** In both cases for the residual numerator \(B(z)=\sum B_jz^j\), exact rational sums give \(\sum |B_j|<0.04,\ \sum j|B_j|<0.36\). Also \(|P_i(1)|<1\). From \(3\log(1+0.8/t)-\log(1+1/t)\le1.4/t+0.5/t^2\), \(C_{t-1}(1)\le12t^{1.4}\). The convergent digamma difference series gives \(|\ell_Q(t)|\le 5.8/t\) for \(t\ge1\). Thus the omitted derivative terms after \(t=512\) are at most \(12(0.36+12.8\cdot0.04)512^{-6.6}/6.6<3\cdot10^{-18}\). To approximate \(\ell_Q\), shift the digamma arguments to \(x\ge24\) by their exact recurrence and use seven Bernoulli terms after \(\log x-1/(2x)\). By the alternating remainder bound from Binet's integral, the pointwise error is at most \((3617/8160)24^{-16}\); the difference of the logarithms is approximated by seven terms of \(2\sum_{j\ge0}a^{2j+1}/(2j+1)\), \(|a|\le1/61\). Thus \(|\text{error in }\ell_Q|<10^{-20}\); this enters \(\widehat h_i'\) multiplied in total by at most \(|P_i(1)|+12(0.04)\sum_{t\ge1}t^{-6.6}<2\). All displayed numerical arithmetic except these analytic truncations is rational, rounding each evaluated summand toward zero on a \(10^{-40}\) mesh. In particular \(\widehat h_i'\) has absolute error less than \(10^{-17}\); bounding the positive denominators in the two scalar solves gives the displayed speed interval.

An independent capped-chain check (send each \(j>K\) to \(K\), then solve its stationary law by power iteration) gives \((\pi_0,\pi_1)\) approximately \((.88402832732,.09781971704)\) at \(K=128\), \((.88401366722,.09781809487)\) at \(K=256\), and \((.88400968663,.09781765441)\) at \(K=384\). This is only a comparison, not the proof of the error bound.

## Pure JavaScript exact-rational replay

Values are reported as integers scaled by \(10^{40}\). Expected third output component for \(v\): 7286988077636086185272664676572389872604 before analytic error bounds.

```js

let gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a||1n};
function R(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
let add=(x,y)=>R(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>R(-x[0],x[1]),mul=(x,y)=>R(x[0]*y[0],x[1]*y[1]),div=(x,y)=>R(x[0]*y[1],x[1]*y[0]),flt=x=>Number(x[0])/Number(x[1]);
const Z=R(0),C=(x)=>[x],shift=(a,k)=>[...Array(k).fill(Z),...a],plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||Z,b[i]||Z)),times=(a,b)=>{let r=Array(a.length+b.length-1).fill(Z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=add(r[i+j],mul(a[i],b[j]));return r};
let scale=(a,x)=>a.map(y=>mul(x,y)),minus=(a,b)=>plus(a,scale(b,R(-1))),pow=(a,n)=>Array.from({length:n}).reduce(r=>times(r,a),[R(1)]);
const ap=[R(1),R(1)],am=[R(1),R(-1)],an=pow([R(1),R(4,5)],3),p=R(9,10),q=R(1,10);
const p2=mul(p,p),q2=mul(q,q),q3=mul(q,q2);
let g0=[scale(pow(ap,2),p),scale(times(am,pow(ap,2)),mul(p,q)),scale(times(pow(am,2),pow(ap,2)),mul(p,q2)),scale(times(pow(am,3),ap),q3)].reduce(plus,[Z]);
let g1=[scale(pow(ap,2),p2),scale(times(am,pow(ap,2)),mul(R(2),mul(p2,q))),scale(times(pow(am,2),ap),mul(R(3),mul(p,q2))),scale(pow(am,3),q3)].reduce(plus,[Z]);
let rns=[minus(g0,times(an,ap)),minus(g1,an)];
function build(L,rn){
 let b=times(rn,pow(ap,L-1)),u=[],D=pow(ap,L+1);
 for(let k=0;k<=L;k++){let a=div(b[k+1]||Z,R(5*(k+1)-12,5));u.push(a);b=minus(b,scale(shift(minus(D,times(an,pow(ap,L-k))),k),a));}
 if(b.slice(0,L+2).some(x=>x[0]!==0n))throw Error("residual zero jet failed");
 return {U:u,B:b,D:L+1};
}

let rrpow=(x,k)=>R(x[0]**BigInt(k),x[1]**BigInt(k));
function rex(a,z){let y=Z,d=Z;for(let i=a.length-1;i>=0;i--){d=add(mul(d,z),y);y=add(mul(y,z),a[i])}return [y,d]}
function logdR(t){
 const main=R(t),a=R(4,5),x=R(Math.max(24,t)),y=add(x,a), invx=div(R(1),x),invy=div(R(1),y);
 const z=div(a,add(mul(R(2),x),a)); let diff=Z;
 for(let j=0;j<7;j++)diff=add(diff,mul(R(-2,2*j+1),rrpow(z,2*j+1)));
 diff=add(diff,mul(R(-1,2),add(invx,neg(invy))));
 let cs=[R(-1,12),R(1,120),R(-1,252),R(1,240),R(-1,132),R(691,32760),R(-1,12)];
 for(let j=0;j<cs.length;j++){let k=2*j+2;diff=add(diff,mul(cs[j],add(rrpow(invx,k),neg(rrpow(invy,k)))))}
 for(let j=t;j<Math.max(24,t);j++)diff=add(diff,neg(div(a,mul(R(j),add(R(j),a)))));
 return add(div(R(1),main),mul(R(3),diff));
}
const S=10n**40n;
const fix=x=>x[0]*S/x[1],sfix=x=>R(x,S);
function hdR({U,B,D},max) {
 let prod=R(1);
 const [p,dp]=rex(U,R(1));
 let h=fix(add(neg(dp),neg(mul(logdR(1),p))));
 for(let t=1;t<=max;t++){
  const z=R(1,t),zp=add(R(1),z),[b,db]=rex(B,z),den=rrpow(zp,D);
  const c=div(b,den);
  const dc=div(mul(neg(rrpow(z,2)),add(db,neg(div(mul(b,R(D)),zp)))),den);
  h+=fix(mul(prod,add(dc,neg(mul(logdR(t),c)))));
  prod=mul(prod,div(rrpow(add(R(1),mul(R(4,5),z)),3),zp));
 }
 return h;
}
function approx(){
 let j=rns.map(rn=>build(6,rn)),h=j.map(x=>hdR(x,512)),ld=logdR(1), cc=div(add(ld,sfix(h[0])),add(R(1),neg(sfix(h[1]))));
 let pi0=div(R(1),add(j[0].U[0],mul(cc,j[1].U[0]))),pi1=mul(pi0,cc);
 let speed=div(R(1),add(R(1),mul(R(-2),add(mul(pi0,j[0].U[1]),mul(pi1,j[1].U[1])))));
 return {logQ:String(fix(ld)),h:h.map(String),propFixed:[pi0,pi1,speed].map(x=>String(fix(x)))};
}

console.log(approx());
```
