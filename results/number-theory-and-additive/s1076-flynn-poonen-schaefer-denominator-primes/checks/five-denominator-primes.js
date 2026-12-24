// Independent reconstructed common prefix (from three-prime proof equations and certificate); followed by exact five-prime manuscript block.
const mod=(x,p)=>(x%p+p)%p;
function order(z,p){if(!z)return 0;let r=1,t=z;while(t!==1){t=t*z%p;r++;}return r}
function localTable(p){
 let periods=new Set(),six=[];
 for(let c=0;c<p;c++)for(let x=0;x<p;x++){
 let z=x,orbit=[],u=1;do{orbit.push(z);u=u*2*z%p;z=mod(z*z-c,p)}while(z!==x&&orbit.length<p);
 if(z!==x)continue;let m=orbit.length,r=order(u,p),cand=[m];
 if(r){cand.push(m*r);if(p===3)cand.push(3*m*r)}
 for(let n of cand)periods.add(n);
 if(cand.includes(6))six.push(Array.from({length:6},(_,i)=>orbit[i%m]));
 }return {periods,six};
}
const words=Array.from({length:64},(_,k)=>Array.from({length:6},(_,i)=>(k>>i)&1)).filter(w=>!w[0]&&[1,2,3].every(d=>w.some((z,i)=>z!==w[(i+d)%6])));
if(words.length!==27)throw Error('words');
const pairs=Array.from({length:6},(_,i)=>Array.from({length:5-i},(_,j)=>[i,i+j+1])).flat();
function next(w,i,j){if(w[i]===w[j])return 0;let k=1;while(w[(i+k)%6]===w[(j+k)%6])k++;return k}
const V=words.map(w=>pairs.map(([i,j])=>next(w,i,j)-1));
const Q=[3,5,7,11,13,17,19,23], BL=Q.map(localTable);
const coverage=[];
for(let n=7;n<=34;n++){
  const num=BL.filter(t=>!t.periods.has(n)).length;
  if(num<5) throw Error("insufficient forced primes");
  coverage.push(num);
}
console.log(coverage);
function test(q,roles,expected){
  const M=(q-1)/2;
  let g=2;
  while(order(g,q)!==q-1)g++;
  const log=Array(q).fill(-1);
  for(let j=0,x=1;j<q-1;j++,x=x*g%q)log[x]=j%M;
  const plus=(u,v)=>u.map((x,i)=>mod(x+v[i],M));
  const minus=(u,v)=>u.map((x,i)=>mod(x-v[i],M));
  const pack=v=>v.reduce((s,x)=>M*s+x,0);
  function alphabet(p){
    const step=p==='*'?1:p===0?0:log[p%q];
    if(step<0) throw Error("attempt to use a bad prime");
    const W=new Map();
    for(const v of V)for(let r=0;r<M;r++){
      const w=v.map(x=>mod(r*step*x,M));
      W.set(pack(w),w);
    }
    return ()=>W.values();
  }
  function addSet(S,T){
    const W=new Map();
    for(const x of S())for(const y of T()){
      const z=plus(x,y);W.set(pack(z),z);
    }
    return W;
  }
  const A=alphabet(2), B=alphabet(roles[0]), C=alphabet(roles[1]),
        D=alphabet(roles[2]), E=alphabet(roles[3]);
  const L=addSet(B,C), R=addSet(D,E);
  const targets=localTable(q).six
    .map(a=>pairs.map(([i,j])=>log[(a[i]+a[j])%q]))
    .filter(v=>v.every(x=>x>=0));
  let hits=0;
  for(const v of targets) for(const a of A()) {
    const t=minus(v,a);
    for(const b of L.values()) if(R.has(pack(minus(t,b))))hits++;
  }
  const sizes=[targets.length,[...A()].length,L.size,R.size,hits];
  console.log(q,sizes);
  if(sizes.some((x,i)=>x!==expected[i])||hits!==0)
     throw Error("six-cycle obstruction did not reproduce");
}
test(13,[3,5,'*','*'],[8,136,1540,8829,0]);
test(7,['*','*','*',0],[4,55,1449,55,0]);
test(17,[3,5,7,13],[6,82,17257,4705,0]);
