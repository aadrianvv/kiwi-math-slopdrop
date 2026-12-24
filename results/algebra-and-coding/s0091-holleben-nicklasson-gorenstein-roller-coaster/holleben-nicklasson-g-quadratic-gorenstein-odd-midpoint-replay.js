// Independent e=4 adapter replay, standard Node.js or plain JavaScript.
// All reductions are integer monomial/binomial reductions. The raw apolar
// rank calculation uses divided-power contraction, with no derivative factors.

const n=16, X=6, W=14;
const facets=Array.from({length:8},(_,f)=>[f&1,2+((f>>1)&1),4+((f>>2)&1)]);
const F=7, extended=facets.map((S,f)=>S.concat(X+f));
const pairs=[[X+F,1],[3,5]];
const pos=[14,15,...Array.from({length:8},(_,j)=>13-j),0,1,2,3,4,5];
const atom=(...a)=>{const u=Array(n).fill(0);for(const i of a)++u[i];return u;};
const key=u=>u.join(",");
const divides=(a,b)=>a.every((z,i)=>z<=b[i]);
const times=(a,b,c)=>a.map((z,i)=>z+b[i]-c[i]);
function greater(a,b) {for(const i of pos)if(a[i]!==b[i])return a[i]>b[i];return false;}

const raw=[];
for(const S of extended) {
 let terms=[atom(...S)];
 for(let i=0;i<2;i++)if(pairs[i].every(v=>S.includes(v))){
  const m=atom(...pairs[i]),w2=atom(W+i,W+i);
  terms.push(...terms.slice().map(u=>times(u,w2,m)));
 }
 raw.push(...terms);
}
const rules=[],heads=new Set;
function add(a,b=null) {
 if(b&&!greater(a,b))throw Error("wrong leading term");
 const k=key(a);if(heads.has(k))throw Error("duplicate rule");heads.add(k);
 rules.push([a,b]);
}
for(let a=0;a<6;a++)for(let b=a;b<6;b++)
 if(a===b||!facets.some(S=>S.includes(a)&&S.includes(b)))add(atom(a,b));
for(let f=0;f<8;f++){
 for(let g=f;g<8;g++)add(atom(X+f,X+g));
 for(let v=0;v<6;v++)if(!facets[f].includes(v))add(atom(X+f,v));
 for(let g=0;g<f;g++){
  const out=facets[f].filter(v=>!facets[g].includes(v));
  if(out.length!==1)continue;
  const incoming=facets[g].find(v=>!facets[f].includes(v));
  add(atom(X+f,out[0]),atom(X+g,incoming));
 }
}
for(let i=0;i<2;i++){
 add(atom(W+i,W+i),atom(...pairs[i]));
 for(let v=0;v<W;v++)
  if(pairs[i].includes(v)||!extended.some(S=>pairs[i].every(x=>S.includes(x))&&S.includes(v)))
   add(atom(W+i,v));
}

function apolar(u) {
 const z=new Map;
 if(!u)return z;
 for(const f of raw)if(divides(u,f)){
  const s=key(f.map((c,i)=>c-u[i]));
  z.set(s,(z.get(s)||0n)+1n);
 }
 return z;
}
function equal(a,b){
 return a.size===b.size&&[...a].every(([k,c])=>b.get(k)===c);
}
for(const [a,b] of rules)if(!equal(apolar(a),apolar(b)))throw Error("nonapolar rule");

function normal(u) {
 while(u) {
  const r=rules.find(([a])=>divides(a,u));
  if(!r)return key(u);
  u=r[1]?times(u,r[1],r[0]):null;
 }
 return "0";
}
let pairsChecked=0;
for(let i=0;i<rules.length;i++)for(let j=0;j<i;j++){
 const [a,b]=rules[i],[c,d]=rules[j],l=a.map((z,k)=>Math.max(z,c[k]));
 if(normal(b?times(l,b,a):null)!==normal(d?times(l,d,c):null))
  throw Error("nonzero S-pair "+i+"/"+j);
 pairsChecked++;
}

function* degree(d,a=0,u=Array(n).fill(0)){
 if(!d){yield u.slice();return;}
 for(let i=a;i<n;i++){u[i]++;yield* degree(d-1,i,u);u[i]--;}
}
function rankOf(deg){
 const piv=new Map;
 for(const u of degree(deg)){
  const z=apolar(u);
  while(z.size){
   const k=[...z.keys()].sort()[0], c=z.get(k);
   if(!piv.has(k)){
    if(c!==1n&&c!==-1n)throw Error("nonunit pivot "+c);
    if(c===-1n)for(const [q,a] of z)z.set(q,-a);
    piv.set(k,z);break;
   }
   for(const [q,a] of piv.get(k)){
    const t=(z.get(q)||0n)-c*a;
    if(t)z.set(q,t);else z.delete(q);
   }
  }
 }
 return piv.size;
}
const expected=[1,16,31,16,1,0], standard=[], direct=[];
for(let d=0;d<6;d++){
 let nstd=0;
 for(const u of degree(d))if(!rules.some(([l])=>divides(l,u)))nstd++;
 standard.push(nstd);direct.push(rankOf(d));
}
if(String(expected)!==String(standard)||String(expected)!==String(direct))
 throw Error("Hilbert mismatch "+standard+" / "+direct);
console.log({rules:rules.length,pairsChecked,terms:raw.length,standard,direct});
