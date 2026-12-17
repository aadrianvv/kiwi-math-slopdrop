// Node.js, no dependencies. Exhaust binary Hankel inputs through n=10, modulus 32.
"use strict";
function detMod(A,m) {
  let n=A.length, pos=0, ans=1;
  while(pos<n){
    let i=pos,j=pos;
    outer: for(i=pos;i<n;i++) for(j=pos;j<n;j++)
      if(A[i][j]&1) break outer;
    if(i===n){
      let next=ans;
      for(let q=pos;q<n;q++) next=(2*next)%m;
      if(!next) return 0;
      const sub=A.slice(pos).map(row=>row.slice(pos).map(v=>v>>1));
      return next*detMod(sub,m/2)%m;
    }
    if(i!==pos){[A[i],A[pos]]=[A[pos],A[i]];ans=(m-ans)%m;}
    if(j!==pos){for(const row of A)[row[j],row[pos]]=[row[pos],row[j]];ans=(m-ans)%m;}
    let v=A[pos][pos], inv=1;
    while((inv*v)%m!==1) inv+=2;
    ans=ans*v%m;
    for(let a=pos+1;a<n;a++){
      let c=A[a][pos]*inv%m;
      for(let b=pos+1;b<n;b++) A[a][b]=(A[a][b]-c*A[pos][b])&(m-1);
    }
    pos++;
  }
  return ans;
}
function bareiss(A){
  A=A.map(r=>r.map(BigInt));
  let d=1n,sgn=1n,n=A.length;
  for(let k=0;k<n-1;k++){
    let j=k;
    while(j<n&&!A[j][k]) j++;
    if(j===n)return 0n;
    if(j!==k){[A[j],A[k]]=[A[k],A[j]];sgn=-sgn;}
    let p=A[k][k];
    for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++)
      A[i][j]=(p*A[i][j]-A[i][k]*A[k][j])/d;
    d=p;
  }
  return sgn*A[n-1][n-1];
}
const expected=[[1,1,1,1,1],[4,4,4,4,4],[16,13,13,13,13],[64,50,50,50,50],[256,182,153,153,153],[1024,716,586,522,522],[4096,2744,1991,1721,1662],[16384,10728,7342,5798,5294],[65536,42116,26321,19111,16067],[262144,166972,100940,68542,52710]];
for(let n=1;n<=10;n++){
  const cnt=Array(5).fill(0),N=2**(2*n-1);
  for(let st=0;st<N;st++){
    const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>(st>>(i+j))&1));
    const d=detMod(A.map(r=>r.slice()),32);
    if(n<=7||st%997===0){
      const e=(bareiss(A)%32n+32n)%32n;
      if(BigInt(d)!==e)throw new Error(JSON.stringify([n,st,d,e.toString()]));
    }
    for(let a=0;a<5;a++)if(!(d%2**(a+1)))cnt[a]++;
  }
  if(cnt.some((v,i)=>v!==expected[n-1][i]))throw new Error("counts at n="+n);
  console.log(n,N,...cnt);
}
