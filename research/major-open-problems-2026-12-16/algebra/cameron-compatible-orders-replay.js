/* Standalone deterministic replay. Run: node cameron-compatible-orders-replay.js */
'use strict';
const assert=(p,m)=>{if(!p)throw new Error(m);};
const seq=n=>Array.from({length:n},(_,i)=>i);
function* perm(xs,p=[]) {
  if (!xs.length) { yield p; return; }
  for (let j=0;j<xs.length;j++) yield* perm(xs.filter((_,i)=>i!==j),p.concat(xs[j]));
}

/* Binary: greedy basis normalization and rank-four classification. */
function normal(xs) {
  const map=new Map([[0,0]]);
  return xs.map(x=>{
    if (!map.has(x)) {
      const d=map.size;
      for (const [y,z] of [...map]) map.set(x^y,d^z);
    }
    return map.get(x);
  });
}
const points=seq(16).slice(1);
const types=[...perm(seq(8).slice(1))].filter(p=>normal(p).join()===p.join());
const dot2=(x,y)=>{let z=x&y,n=0;while(z){n^=1;z&=z-1;}return n;};
const hyp=points.map(a=>points.filter(x=>!dot2(a,x)));
const hypAt=seq(16).map(x=>seq(15).filter(k=>hyp[k].includes(x)));
let nodes=0;
const surviving=[];
for (const T of types) {
  const prefixes=hyp.map(points3=>{
    const ans=seq(8).map(()=>new Set());
    for (const a of points3) for (const b of points3) if(a!==b)
    for (const c of points3) if(c!==a&&c!==b&&c!==(a^b)) {
      const f=[0,a,b,a^b,c,a^c,b^c,a^b^c];
      const im=T.map(j=>f[j]);
      for (let k=1;k<=7;k++) ans[k].add(im.slice(0,k).join());
    }
    return ans;
  });
  function visit(p,S) {
    ++nodes;
    if (p.length===15) surviving.push([T.join(''),p]);
    for (const x of points) {
      if(p.includes(x)||(!S.includes(x)&&x!==S.length)) continue;
      if(hypAt[x].some(k=>{
        const proj=p.filter(y=>hyp[k].includes(y)).concat(x);
        return !prefixes[k][proj.length].has(proj.join());
      })) continue;
      visit(p.concat(x),S.includes(x)?S:S.concat(S.map(y=>x^y)));
    }
  }
  visit([],[0]);
}
const explicit=[];
for (const a of [1,-1]) for(const b of [1,-1]) {
  const level=x=>31-Math.clz32(x);
  const w=points.slice().sort((x,y)=>a*(level(x)-level(y))||b*(x-y));
  explicit.push(normal(w).join());
}
assert(types.length===30&&nodes===728,'binary enumeration totals');
assert(surviving.map(x=>x[0]).sort().join(' ')==='1234567 1234576 1247563 1247653','Fano types');
assert(surviving.map(x=>x[1].join()).sort().join(';')===explicit.sort().join(';'),'binary level orders');

/* A strict pair comparison is transitive iff its tournament scores are all distinct. */
function sortedTournament(size,less) {
  const rank=seq(size).map(()=>0);
  for (let x=0;x<size;x++) for(let y=x+1;y<size;y++)
    ++rank[less(x,y)?y:x];
  return new Set(rank).size===size?seq(size).map(i=>rank.indexOf(i)):null;
}
const abstractClasses=new Map();
for(const T of types) {
  const position=T.reduce((a,x,i)=>(a[x]=i,a),[]);
  const reached=new Set();
  for(const p of perm([0,1,2])) {
    const order=sortedTournament(7,(u,v)=>{
      const x=u+1,y=v+1,W=[x,y,x^y].sort((a,b)=>position[a]-position[b]);
      return p.indexOf(W.indexOf(x))<p.indexOf(W.indexOf(y));
    });
    if (order) reached.add(normal(order.map(x=>x+1)).join(''));
  }
  const k=[...reached].sort().join(' ');
  abstractClasses.set(k,(abstractClasses.get(k)||0)+1);
}
const sizes=[...abstractClasses.values()].sort((a,b)=>a-b);
assert(sizes.join()==='2,2,2,2,2,2,2,2,2,4,4,4','binary semigroup classes');
console.log('binary:',types.length,nodes,surviving.map(x=>x[0]).join(' '),abstractClasses.size);

/* Ternary: all 9! plane orders, independent rank-3 check via natural pivot coordinates. */
const dig=seq(27).map(x=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)]);
const add=(x,y)=>dig[x].reduce((s,a,i)=>s+3**i*((a+dig[y][i])%3),0);
const mul=(a,x)=>dig[x].reduce((s,b,i)=>s+3**i*(a*b%3),0);
const first=x=>{assert(x!==0,'line representative');return Math.min(x,mul(2,x));};
function pairCoordinates(x,y) {
  if(x===0||y===0||first(x)===first(y)) {
    const b=first(x||y);
    const c=z=>z===0?0:z===b?1:2;
    return [c(x),c(y)];
  }
  const W=[];
  for(let i=0;i<3;i++) for(let j=0;j<3;j++) W.push(add(mul(i,x),mul(j,y)));
  const a=Math.min(...W.filter(Boolean));
  const b=Math.min(...W.filter(z=>z!==0&&first(z)!==a));
  const pull=[];
  for(let i=0;i<3;i++) for(let j=0;j<3;j++) pull[add(mul(i,a),mul(j,b))]=i+3*j;
  return [pull[x],pull[y]];
}
const pairs=seq(27).map(x=>seq(27).map(y=>x<y?pairCoordinates(x,y):null));
const rows=new Map();
let total=0;
for (const order of perm(seq(9))) {
  ++total;
  const pos=order.reduce((a,x,i)=>(a[x]=i,a),[]);
  const lineOrder=b=>[0,b,mul(2,b)].map((v,i)=>[pos[v],i]).sort((x,y)=>x[0]-y[0]).map(x=>x[1]).join('');
  const key=lineOrder(1);
  if([3,4,5].some(b=>lineOrder(b)!==key)) continue;
  const row=rows.get(key)||[0,0,0];
  rows.set(key,row);
  ++row[0];
  const ans=sortedTournament(27,(x,y)=>{
    const [u,v]=pairs[x][y];return pos[u]<pos[v];
  });
  if (!ans) continue;
  ++row[1];
  if(ans.every((x,i)=>x===add(add(mul(dig[i][0],ans[1]),mul(dig[i][1],ans[3])),mul(dig[i][2],ans[9]))))++row[2];
}
const report=[...rows].sort();
assert(total===362880,'ternary enumeration total');
assert(JSON.stringify(report)===JSON.stringify([
  ['012',[2520,228,1]],['021',[2520,228,1]],['102',[576,144,0]],
  ['120',[2520,228,0]],['201',[576,144,0]],['210',[2520,228,0]]
]),'ternary rule totals');
console.log('ternary:',total,JSON.stringify(report));
