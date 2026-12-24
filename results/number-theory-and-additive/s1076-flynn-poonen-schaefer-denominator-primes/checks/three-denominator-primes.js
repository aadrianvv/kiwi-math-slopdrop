const mod=(x,p)=>(x%p+p)%p;
function order(z,p) {
  if (z===0) return 0;
  let r=1,t=z;
  while(t!==1){t=t*z%p;r++;}
  return r;
}
const seven=[];
for (const p of [3,5,7,11]) {
  let periods=new Set(), six=[];
  for(let c=0;c<p;c++) for(let x=0;x<p;x++){
    let z=x, orbit=[], u=1;
    do {
      orbit.push(z);
      u=u*2*z%p;
      z=mod(z*z-c,p);
    } while(z!==x && orbit.length<p);
    if(z!==x) continue;
    const m=orbit.length, r=order(u,p);
    const cand=[m];
    if(r) { cand.push(m*r); if(p===3) cand.push(3*m*r); }
    for(const n of cand) if(6<=n&&n<=10) periods.add(n);
    if(cand.includes(6)){
      six.push([c,x,m,r]);
      if(p===7) seven.push(Array.from({length:6},(_,i)=>orbit[i%m]));
    }
  }
  console.log(p,[...periods].sort((a,b)=>a-b),six);
}

function pow7(x,k){
  let z=1;
  for(let i=0;i<mod(k,3);i++) z=z*x%7;
  return z;
}
const words=Array.from({length:64},(_,k)=>Array.from({length:6},(_,i)=>(k>>i)&1))
 .filter(w=>!w[0]&&[1,2,3].every(d=>w.some((z,i)=>z!==w[(i+d)%6])));
if(words.length!==27||seven.length!==4) throw Error("wrong word or cycle enumeration");
const pairs=Array.from({length:6},(_,i)=>Array.from({length:5-i},(_,j)=>[i,i+j+1])).flat();
function next(w,i,j){
  if(w[i]===w[j]) return 0;
  let k=1;
  while(w[(i+k)%6]===w[(j+k)%6]) k++;
  return k;
}
const K=words.map(w=>pairs.map(([i,j])=>next(w,i,j)));
const wants=seven.map(x=>pairs.map(([i,j])=>mod((x[i]+x[j])**2,7)));
const passed=wants.map(()=>Array(15).fill(0));
let total=0, matches=0;
for(const U of K) for(const V of K) for(const W of K)
for(let a=0;a<3;a++) for(let b=0;b<3;b++) for(let e=0;e<3;e++){
 total++;
 for(let i=0;i<wants.length;i++){
  let j=0;
  for(;j<15;j++){
   const u=U[j]===0?1-a:(a-1)*(U[j]-1);
   const z=(pow7(4,u)*pow7(2,b*(V[j]-1))*pow7(4,e*(W[j]-1)))%7;
   if(z!==wants[i][j]) break;
   passed[i][j]++;
  }
  if(j===15) matches++;
 }
}
if(total!==531441||matches!==0) throw Error("certificate did not close");
console.log(total,matches,passed);
