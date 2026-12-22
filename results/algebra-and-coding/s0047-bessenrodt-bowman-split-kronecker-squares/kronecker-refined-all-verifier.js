"use strict";
// Node.js, no packages. Bits 1,2 certify symmetric, exterior occurrences.
function parts(n,max=n,L=n,first=[]) {
  if(!n) return [first];
  let out=[]; if(!L) return out;
  for(let i=Math.min(n,max);i>=1;i--)
    for(const a of parts(n-i,i,L-1,first.concat(i))) out.push(a);
  return out;
}
const key=a=>a.join(",");
function transpose(a) {
  let h=Array(a[0]||0).fill(0);
  for(const x of a) for(let j=0;j<x;j++) ++h[j];
  return h;
}
function kernel(m,a) {
  const T=i=>m*i-i*(i-1)/2;
  for(let j=2;2*j<=m;j++) {
    const C=j*(j-1)/2;
    if(j>a[0]||C>=a.length) continue;
    const z=a.map((v,i)=>v-(i==0?j:i<=C?1:0));
    let good=true;
    for(let t=1;t<=m-j-1;t++)
      if(z.reduce((b,x)=>b+Math.min(t,x),0)<T(t+(t>=j-1?1:0))) good=false;
    if(good) return true;
  }
  return false;
}
const W=[new Map([["",1]])];
function lower(m,a,two) {
  if(a.length<=2) return 1; // row cuts
  if(a[0]==1) return m%4==2?2:1;
  let mask=0;
  if(a[0]>=m) {
    // All horizontal strip removals of size m.
    function recur(i,t,v) {
      if(i==a.length) {
        if(!t) mask|=W[m-1].get(key(v));
        return;
      }
      const lo=a[i+1]||0,hi=a[i];
      for(let d=Math.max(0,t-lo);d<=Math.min(t,hi-lo)&&mask!=3;d++)
        recur(i+1,t-d,hi==d?v:v.concat(hi-d));
    }
    recur(0,m,[]);
  }
  if(mask!=3&&m>=3) {
    const h=transpose(a);
    for(const [nu,z,alt] of two) {
      if(nu.length>a.length||nu.some((x,i)=>x>a[i])) continue;
      const lengths=h.map((x,j)=>x-(z[j]||0));
      const b=transpose(lengths.sort((x,y)=>y-x));
      const q=W[m-2].get(key(b));
      if(q===undefined) throw new Error("missing residual");
      mask|=alt?((q&1)<<1)|((q&2)>>1):q;
      if(mask==3) break;
    }
  }
  if(mask!=3&&kernel(m,a)) return 3;
  return mask;
}

// Frobenius coefficient via lowering a beta number by the first cycle.
function character(a,p,memo) {
  if(!p.length) return a.length?0n:1n;
  const id=key(a)+"|"+key(p);
  if(memo.has(id)) return memo.get(id);
  const h=a.length,b=a.map((x,i)=>x+h-1-i);
  let s=0n;
  for(let i=0;i<h;i++){
    const x=b[i]-p[0]; if(x<0||b.includes(x)) continue;
    const c=b.slice(); c[i]=x;
    let j=i;
    while(j+1<h&&c[j]<c[j+1]) {
      [c[j],c[j+1]]=[c[j+1],c[j]]; j++;
    }
    const a1=c.map((y,t)=>y-h+1+t).filter(Boolean);
    const v=character(a1,p.slice(1),memo);
    s+=((j-i)%2?-v:v);
  }
  memo.set(id,s);
  return s;
}
function full(m,targets){
  const n=m*(m+1)/2;
  const rho=Array.from({length:m},(_,i)=>m-i);
  let fact=1n; for(let i=2;i<=n;i++) fact*=BigInt(i);
  const memo=new Map(),table=[];
  for(const p of parts(n)){
    const p2=p.flatMap(k=>k%2?[k]:[k/2,k/2]).sort((a,b)=>b-a);
    const x=character(rho,p,memo),y=character(rho,p2,memo);
    if(!x&&!y) continue;
    let z=1n; const seen=Array(n+1).fill(0);
    for(const b of p) z*=BigInt(b*(++seen[b]));
    const c=fact/z;
    table.push([p,c*(x*x+y),c*(x*x-y)]);
  }
  for(const a of targets){
    let u=0n,v=0n;
    for(const [p,x,y] of table) {
      const t=character(a,p,memo);
      u+=t*x; v+=t*y;
    }
    if(u%(2n*fact)||v%(2n*fact)||u<0n||v<0n) throw new Error("character");
    const bits=(u?1:0)|(v?2:0);
    const expected=(a[0]==1?(m%4==2?2:1):
      a.length<=2&&(a[1]||0)<=2?1:m==3&&key(a)=="2,2,2"?1:3);
    if(bits!=expected) throw new Error("unexpected split "+key(a));
  }
}
for(let m=1;m<=9;m++){
  const n=m*(m+1)/2,rows=new Map(),targets=[];
  const two=parts(2*m-1,2*m-1,4).map(b=>
    [b,transpose(b),b.filter(x=>x%2).length==3]);
  let long=0;
  for(const a of parts(n)) {
    const q=lower(m,a,two); rows.set(key(a),q);
    if(a.length>=3&&q!=3){
      long++;
      if(m>=8&&a[0]!=1&&!(a[0]==m&&a[1]==1))
        throw new Error("cyclic base "+key(a));
    }
    if(m<=7&&q!=3) targets.push(a);
  }
  W.push(rows);
  if(m<=7) full(m,targets);
  console.log(m, rows.size,long,targets.length);
}

// Small-rank bound for the conjugate-hook traces.
function choose(n,k){
  let x=1n;
  for(let i=1;i<=k;i++) x=x*BigInt(n+1-i)/BigInt(i);
  return x;
}
let I=[1n,1n],fact=1n;
for(let m=2;m<=27;m++){
  I[m]=I[m-1]+BigInt(m-1)*I[m-2];
  fact*=BigInt(m);
  if(m<8) continue;
  let d=Math.ceil(m/2),bound=0n;
  for(let r=0;r<m;r++) for(let c=0;c<d;c++){
    const u=(r-c*(2*c+(m%2?-1:1)))/2;
    if(u>=0&&Number.isInteger(u)) bound+=I[r]*choose(d-c-1+u,u);
  }
  if(2n*bound>=fact) throw new Error("hook "+m);
}
