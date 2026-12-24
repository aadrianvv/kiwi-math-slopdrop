// Standalone with Node.js. Exact characteristic-zero minors and modular replay.

const F=[1n]; for (let i=1;i<=12;i++) F[i]=BigInt(i)*F[i-1];
function minor(A){
 let r=0,prev=1n;
 for(let j=0;j<A[0].length&&r<A.length;j++){
  let b=r;while(b<A.length&&A[b][j]===0n)b++;
  if(b===A.length)continue;
  [A[r],A[b]]=[A[b],A[r]];
  let pivot=A[r][j];
  for(let i=r+1;i<A.length;i++){
   for(let c=j+1;c<A[0].length;c++){
    const x=A[i][c]*pivot-A[i][j]*A[r][c];
    if(x%prev!==0n)throw Error("Nonintegral elimination");
    A[i][c]=x/prev;
   }
   A[i][j]=0n;
  }
  prev=pivot;r++;
 }
 if(r!==Math.min(A.length,A[0].length))throw Error("rank fail");return prev<0n?-prev:prev;
}
function factors(z,out){for(let q=2n;q*q<=z;q+=(q===2n?1n:2n))if(z%q===0n){out.add(Number(q));while(z%q===0n)z/=q;}if(z>1n)out.add(Number(z));}
function pm(n,p){let x=n%p;return x<0n?x+p:x;}
function rankP(A,p){
 let r=0;A=A.map(row=>row.map(a=>pm(a,p)));
 for(let j=0;j<A[0].length&&r<A.length;j++){
 let b=r;while(b<A.length&&A[b][j]===0n)b++;
 if(b===A.length)continue;[A[r],A[b]]=[A[b],A[r]];
 for(let i=r+1;i<A.length;i++){const a=A[i][j],c=A[r][j];for(let v=j;v<A[0].length;v++)A[i][v]=pm(c*A[i][v]-a*A[r][v],p);}
 r++;
 }return r;
}
for(const [d,k] of [[2,3],[3,2]]){
 const N=3*(d-1)+d*(k-1),B=Array.from({length:N+1},()=>[]);
 for(let i=0;i<d*k;i++)for(let j=0;j<d*k;j++)for(let l=0;l<d*k;l++)if(Math.floor(i/d)+Math.floor(j/d)+Math.floor(l/d)<k)B[i+j+l].push([i,j,l]);
 const A=[],primes=new Set();let detMax=0n;
 for(let i=0;i<N;i++)for(let j=i+1;j<=N;j++){
  const M=B[j].map(b=>B[i].map(a=>{let e=b.map((x,t)=>x-a[t]);return e.some(x=>x<0)?0n:F[j-i]/e.reduce((x,v)=>x*F[v],1n);}));
  const d0=minor(M.map(r=>r.slice())); if(d0>detMax)detMax=d0;factors(d0,primes);A.push([i,j,M]);
 }
 const failures=[...primes].sort((a,b)=>a-b).map(p=>[p,A.filter(([i,j,M])=>rankP(M,BigInt(p))!==Math.min(M.length,M[0].length)).map(([i,j])=>[i,j])]);
 const expected=d===2?[2,5,7]:[2,3,5,7];
 const bad=failures.filter(([,maps])=>maps.length>0).map(([p])=>p);
 if([...primes].sort((a,b)=>a-b).join(',')!=='2,3,5,7'||bad.join(',')!==expected.join(','))throw Error('Unexpected characteristic list');
 console.log({d,k,candidates:[...primes].sort((a,b)=>a-b),maximumSelectedMinor:String(detMax),failures});
}
