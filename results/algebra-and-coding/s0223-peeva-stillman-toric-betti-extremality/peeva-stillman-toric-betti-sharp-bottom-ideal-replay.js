// Independent all-field replay for the sharp five-column Peeva–Stillman bottom ideal.
// Run with Node.js. Uses only integer arithmetic and checks all pivots are units.
const A = [0,1,2,6,8];
const lex = [
  ["10001","00110"], ["10100","02000"], ["00102","00030"],
  ["02001","00210"], ["10020","00201"], ["20010","00300"],
  ["02020","00301"], ["12010","00400"], ["04010","00500"],
];
const mixed = [
  ["10100",null], ["10001","00110"], ["20010","00300"], ["10020",null],
  ["00030",null], ["00210",null], ["00400",null], ["00301",null],
];
const parse = x => [...x].map(Number);
const pairs = rules => rules.map(([x,y])=>[parse(x),y===null?null:parse(y)]);
const toricRules=pairs(lex), mixedRules=pairs(mixed);
const zero=()=>A.map(()=>0), key=x=>x.join(",");
const add=(a,b)=>a.map((v,i)=>v+b[i]), sub=(a,b)=>a.map((v,i)=>v-b[i]);
const lcm=(a,b)=>a.map((v,i)=>Math.max(v,b[i]));
const divides=(a,b)=>a.every((v,i)=>v<=b[i]);
const grade=a=>[a.reduce((s,v)=>s+v,0),a.reduce((s,v,i)=>s+A[i]*v,0)];
function reduce(x,rules) {
  while(x!==null) {
    const rule=rules.find(([a])=>divides(a,x));
    if(!rule) break;
    const [a,b]=rule;
    x=b===null?null:add(sub(x,a),b);
  }
  return x;
}
function verifyPairs(rules) {
  let total=0;
  rules.forEach(([a,b],i)=>rules.slice(0,i).forEach(([c,d])=>{
    const f=lcm(a,c);
    const x=b===null?null:reduce(add(sub(f,a),b),rules);
    const y=d===null?null:reduce(add(sub(f,c),d),rules);
    if(JSON.stringify(x)!==JSON.stringify(y)) throw Error("nonzero critical pair");
    total++;
  }));
  return total;
}
// Inclusion–exclusion counts the monomial quotient; all lcm degrees also
// contain the possible Tor degrees by the Taylor resolution and degeneration.
const degrees=new Map();
const addTerm=(m,k,v)=>m.set(k,(m.get(k)||0)+v);
const terms=m=>[...m].filter(([,v])=>v!==0).sort();
function numerator(rules) {
  const num=new Map();
  for(let mask=0;mask<2**rules.length;mask++) {
    let v=zero(),sign=1;
    rules.forEach(([a],i)=>{if(mask&(1<<i)){v=lcm(v,a);sign=-sign;}});
    const g=grade(v);
    degrees.set(key(g),g); addTerm(num,key(g),sign);
  }
  return terms(num);
}
function coinNumerator() {
  const ell=[0];
  for(let w=1;w<=21;w++)
    ell[w]=1+Math.min(...[1,2,6,8].filter(t=>t<=w).map(t=>ell[w-t]));
  for(let w=6;w<14;w++)if(ell[w+8]!==ell[w]+1)throw Error("coin period");
  // The recurrence extends the period to every w>=6. Start with denominator
  // (1-y)(1-y*x^8), then insert the three missing denominator factors.
  let num=new Map();
  for(let w=0;w<14;w++) {
    addTerm(num,key([ell[w],w]),1);
    if(w<6)addTerm(num,key([ell[w]+1,w+8]),-1);
  }
  for(const t of [1,2,6]) {
    const next=new Map(num);
    for(const [k,v] of num) {
      const [n,w]=k.split(",").map(Number);
      addTerm(next,key([n+1,w+t]),-v);
    }
    num=next;
  }
  return terms(num);
}
const pT=verifyPairs(toricRules), pM=verifyPairs(mixedRules);
const hT=numerator(toricRules),hM=numerator(mixedRules),hA=coinNumerator();
if(JSON.stringify(hT)!==JSON.stringify(hA)||JSON.stringify(hM)!==JSON.stringify(hA))
  throw Error("unequal multigraded Hilbert functions");
const memo=new Map();
function norm(n,w) {
  if(n<0||w<0||w>8*n)return null;
  const k=key([n,w]);
  if(memo.has(k))return memo.get(k);
  let ret=null;
  for(let e=0;e<=n;e++)for(let d=0;d<=n-e;d++)for(let c=0;c<=n-e-d;c++) {
    const b=w-8*e-6*d-2*c,a=n-e-d-c-b;
    if(a<0||b<0)continue;
    const v=[a,b,c,d,e];
    if(!mixedRules.some(([u])=>divides(u,v))) {
      if(ret)throw Error("non-unique standard monomial "+k);
      ret=v;
    }
  }
  memo.set(k,ret);return ret;
}
let unitPivots=0;
function rank(M) {
  if(!M.length)return 0;
  let r=0;
  for(let j=0;j<M[0].length&&r<M.length;j++) {
    let i=r; while(i<M.length&&!M[i][j])i++;
    if(i===M.length)continue;
    [M[i],M[r]]=[M[r],M[i]];
    const a=M[r][j];
    if(Math.abs(a)!==1)throw Error("nonunit pivot "+a);
    unitPivots++;
    for(let u=r+1;u<M.length;u++) {
      const b=M[u][j];
      if(b)for(let v=j;v<M[0].length;v++)M[u][v]-=a*b*M[r][v];
    }
    r++;
  }
  return r;
}
const toric=Array(6).fill(0), competitor=Array(6).fill(0);
for(const [n,w] of degrees.values()) {
  const sets=Array.from({length:6},()=>[]);
  for(let mask=0;mask<32;mask++) {
    const ix=A.map((_,j)=>j).filter(j=>mask&(1<<j));
    const z=norm(n-ix.length,w-ix.reduce((s,j)=>s+A[j],0));
    if(z)sets[ix.length].push({mask,ix,z});
  }
  for(const deform of [false,true]) {
    const ranks=Array(7).fill(0), result=deform?competitor:toric;
    for(let i=1;i<=5;i++) {
      const rows=sets[i-1],cols=sets[i],index=new Map(rows.map(({mask},r)=>[mask,r]));
      const M=rows.map(()=>Array(cols.length).fill(0));
      cols.forEach(({mask,ix,z},j)=>ix.forEach((v,k)=>{
        const r=index.get(mask^(1<<v));
        if(r===undefined)return;
        const u=z.slice();u[v]++;
        if(!deform||reduce(u,mixedRules)!==null)M[r][j]=k%2?-1:1;
      }));
      ranks[i]=rank(M);
    }
    for(let i=0;i<=5;i++)result[i]+=sets[i].length-ranks[i]-ranks[i+1];
  }
}
if(key(toric)!=="1,5,8,5,1,0"||key(competitor)!=="1,5,7,4,1,0")
  throw Error("unexpected Betti numbers");
// The last four lower bounds are supported by the signed Hilbert numerators
// and lack of Graver pairs in these four fibers (table in the proof).
const targetBidegrees=[14,16,20,22].map(w=>[6,w]);
for(const [n,w] of targetBidegrees)
  if(new Map(hA).get(key([n,w]))!==-1)throw Error("wrong signed Hilbert coefficient");
const report={toricCriticalPairs:pT,competitorCriticalPairs:pM,
  hilbertNumeratorTerms:hA.length,targetBidegrees,bidegrees:degrees.size,unitPivots,toric,competitor};
typeof console==="undefined"?text(report):console.log(report);
