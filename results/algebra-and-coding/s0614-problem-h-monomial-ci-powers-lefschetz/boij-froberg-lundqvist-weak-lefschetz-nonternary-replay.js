// Standalone Node.js. Final finite nonternary WLP cases, using actual monomials.
function row(n,d,k,i) {
  const values=Array(k).fill(0);
  function visit(t,max,w,fs) {
    if(t===0) {if(w===0) ++values[fs]; return;}
    for(let a=0;a<=Math.min(max,w,d*k-1);++a) {
      const q=fs+Math.floor(a/d);
      if(q<k) visit(t-1,a,w-a,q);
    }
  }
  visit(n,i,i,0);
  return values;
}
const expected=[
  [5,4,4,18,[0,2,32,79],[0,1,24,86]],
  [7,4,3,17,[4,27,83],[3,23,87]],
  [9,4,3,20,[8,45,141],[7,41,145]],
  [5,6,3,23,[2,42,163],[1,33,171]],
  [7,6,3,28,[13,142,543],[10,124,559]]
];
for(const [n,d,k,i,a,b] of expected) {
  const u=row(n,d,k,i), v=row(n,d,k,i+1);
  if(String(u)!==String(a) || String(v)!==String(b)) throw Error("orbit count");
  console.log({n,d,k,i,u,v});
}
const n=5,d=4,k=3,i=14,p=1009,base=d*k;
const norm=x=>((x%p)+p)%p;
const inv=[0,1];
for(let r=2;r<p;++r) inv[r]=p-(Math.floor(p/r)*inv[p%r])%p;
const R=[new Map(),new Map()];
function add(degree, site, key, floors) {
  if(site===n) {
    if(degree===i || degree===i+1) R[degree-i].set(key,R[degree-i].size);
    return;
  }
  for(let a=0;a<base;++a) {
    if(degree+a>i+1 || floors+Math.floor(a/d)>=k) break;
    add(degree+a,site+1,key+a*base**site,floors+Math.floor(a/d));
  }
}
add(0,0,0,0);
const rows=R[1].size, cols=R[0].size;
const A=Array.from({length:rows},()=>new Int16Array(cols));
for(const [x,a] of R[0]) for(let q=0;q<n;++q) {
  if(Math.floor(x/base**q)%base===base-1) continue;
  const b=R[1].get(x+base**q);
  if(b!==undefined) A[b][a]=1;
}
let rank=0;
for(let j=0;j<cols;++j) {
  let t=rank;
  while(t<rows && !A[t][j]) ++t;
  if(t===rows) continue;
  [A[rank],A[t]]=[A[t],A[rank]];
  const B=A[rank], q=inv[B[j]], live=[];
  for(let k=j;k<cols;++k) if(B[k]) live.push(k);
  for(let t=rank+1;t<rows;++t) {
    const C=A[t], c=norm(C[j]*q);
    if(c) for(const k of live) C[k]=norm(C[k]-c*B[k]);
  }
  ++rank;
}
if(rows!==2651 || cols!==2535 || rank!==2535) throw Error("Unexpected matrix or rank");
console.log({n,d,k,i,domain:cols,target:rows,rank});
