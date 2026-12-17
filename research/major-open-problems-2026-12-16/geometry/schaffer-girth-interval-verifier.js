// Exact arithmetic certificate for the unrestricted Schaeffer counterexample.
// Run with Node.js. All evaluated interval endpoints are integers times 2^(-80).
'use strict';

const S = 1n << 80n;
const GRID = 72;
const POLY = [
  [0,1,-6249], [0,2,631], [0,3,9594], [0,4,-6558],
  [1,0,-33318], [1,1,73021], [1,2,-20151], [1,3,-25018],
  [2,0,169303], [2,1,-268088], [2,2,69638],
  [3,0,-418243], [3,1,398904], [3,2,-67179],
  [4,0,551241], [4,1,-215909], [5,0,-372659], [6,0,101677],
].map(([i,j,c]) => [i,j,BigInt(c)]);
const Z = [0n,0n], ONE = [S,S];
function ck(b,msg) { if (!b) throw new Error(msg); }
function lo(a,b) { return a < 0n ? (a-b+1n)/b : a/b; }
function hi(a,b) { return -lo(-a,b); }
function min(a,b) { return a < b ? a : b; }
function max(a,b) { return a > b ? a : b; }
function add(a,b) { return [a[0]+b[0],a[1]+b[1]]; }
function sub(a,b) { return [a[0]-b[1],a[1]-b[0]]; }
function neg(a) { return [-a[1],-a[0]]; }
function scale(a,k) { return k < 0n ? [-a[1]*(-k),-a[0]*(-k)] : [a[0]*k,a[1]*k]; }
function div(a,k) { return [lo(a[0],k),hi(a[1],k)]; }
function mul(a,b) {
  const x = a[0]*b[0], y = a[0]*b[1], z = a[1]*b[0], w = a[1]*b[1];
  return [lo(min(min(x,y),min(z,w)),S),hi(max(max(x,y),max(z,w)),S)];
}
function sq(a) {
  const x = a[0]*a[0], y = a[1]*a[1];
  return [a[0] <= 0n && a[1] >= 0n ? 0n : lo(min(x,y),S),hi(max(x,y),S)];
}
function isqrt(x) {
  ck(x >= 0n, 'negative square root');
  if (x < 2n) return x;
  let y = 1n << BigInt((x.toString(2).length+1) >> 1);
  while (true) {
    const z=(y+x/y)>>1n;
    if (z >= y) return y;
    y=z;
  }
}
function sqrt(a) {
  const x=a[0]*S, y=a[1]*S, t=isqrt(y);
  return [isqrt(x),t+(t*t === y ? 0n : 1n)];
}
function ratioSqrt(u,v) { // exact target: u/sqrt(v), v a positive integer
  if (u < 0n) return neg(ratioSqrt(-u,v));
  const A=u*u*S*S, t=isqrt(A/v);
  return [t,t+(t*t*v === A ? 0n : 1n)];
}
function clamp(a,l,u) {
  const L=max(a[0],l), U=min(a[1],u);
  ck(L<=U, 'invalid clamp');
  return [L,U];
}
function powers(a,n) {
  const p=[ONE,a];
  for (let k=2;k<=n;k++) p.push(mul(p[k-1],a));
  return p;
}
function makeTrig() {
  let c=Z, s;
  // Starting from cos(pi/2), take four exact half-angle interval steps.
  for (let k=0;k<4;k++) {
    s=sqrt(div(sub(ONE,c),2n));
    c=sqrt(div(add(ONE,c),2n));
  }
  const C=[ONE], T=[Z]; // intervals for cos(j pi/32), sin(j pi/32)
  for (let j=1;j<64;j++) {
    C[j]=clamp(sub(mul(C[j-1],c),mul(T[j-1],s)),-S,S);
    T[j]=clamp(add(mul(C[j-1],s),mul(T[j-1],c)),-S,S);
  }
  return [C,T];
}
const [COS,SIN]=makeTrig();

function frame(i,j) {
  const N=BigInt(GRID), a=BigInt(i), b=BigInt(j), d=N*N+a*a, e=d+b*b;
  const n=[ratioSqrt(N,e),ratioSqrt(a,e),ratioSqrt(b,e)];
  const p=[ratioSqrt(a,d),ratioSqrt(-N,d),Z];
  const q=[ratioSqrt(b*N,d*e),ratioSqrt(a*b,d*e),ratioSqrt(-d,d*e)];
  return [p,q,n];
}
function values(v,n) {
  const [x,y,z]=v, [nx,ny,nz]=n, x2=sq(x),y2=sq(y),z2=sq(z);
  const x4=sq(x2),y4=sq(y2),z4=sq(z2);
  const r=clamp(div(sub(scale(add(add(x4,y4),z4),3n),ONE),2n),0n,S);
  const yz=mul(y,z),xz=mul(x,z),xy=mul(x,y),xyz=mul(x,yz);
  const t=clamp(scale(sq(xyz),27n),0n,S);
  const dr=scale(add(add(mul(nx,mul(x2,x)),mul(ny,mul(y2,y))),mul(nz,mul(z2,z))),6n);
  const dt=scale(mul(xyz,add(add(mul(nx,yz),mul(ny,xz)),mul(nz,xy))),54n);
  const R=powers(r,6), T=powers(t,4);
  let F=Z, A=Z;
  for (const [k,l,c] of POLY) {
    F=add(F,scale(mul(R[k],T[l]),c));
    if(k) A=add(A,scale(mul(mul(R[k-1],T[l]),dr),c*BigInt(k)));
    if(l) A=add(A,scale(mul(mul(R[k],T[l-1]),dt),c*BigInt(l)));
  }
  return [div(F,1000n),div(A,1000n)];
}
function sample(i,j) {
  const [p,q,n]=frame(i,j);
  const FA=[];
  for (let k=0;k<32;k++) {
    const v=p.map((h,l) => clamp(add(mul(h,COS[k]),mul(q[l],SIN[k])),-S,S));
    FA.push(values(v,n));
  }
  let out=Z;
  for (let m=3;m<=24;m++) {
    const odd=m%2;
    let c=Z,s=Z;
    for (let k=0;k<32;k++) {
      const t=(k*m)%64;
      c=add(c,mul(FA[k][odd],COS[t]));
      s=add(s,mul(FA[k][odd],SIN[t]));
    }
    const a=add(sq(div(c,16n)),sq(div(s,16n)));
    const W=m%4===0 ? [3*m*m,2] : m%4===2 ? [4-m*m,2] :
            m%4===1 ? [1-m,2*(m+1)] : [-m-1,2*(m-1)];
    out=add(out,div(scale(a,BigInt(W[0])),BigInt(W[1])));
  }
  return out;
}
function verify() {
  let count=0, minlo=2n*S, maxhi=0n, smallest, largest;
  for(let i=0;i<=GRID;i++) for(let j=0;j<=i;j++) {
    const [a,b]=sample(i,j);
    ck(4n*a > S && 2n*b < 3n*S, 'failed at ('+i+','+j+')');
    count++;
    if (a<minlo) {minlo=a;smallest=[i,j]}
    if (b>maxhi) {maxhi=b;largest=[i,j]}
  }
  ck(count===2701,'incorrect number of normals');
  return {count, denominator:S.toString(), minNumerator:minlo.toString(),
          maxNumerator:maxhi.toString(), smallest,largest};
}
if (typeof console !== 'undefined') console.log(JSON.stringify(verify()));
