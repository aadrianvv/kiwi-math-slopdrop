const N=8, D=1872, D2=9360, Q=4*D, R=4*D2;
const a=[5*D,1521,3600,2704], b=[5*D,3600,2704,1521];
const c=[-5*D,1404,2496,780];
const ha=[468,...b.slice(1).map(x=>5*x)];
const hb=[468,...a.slice(1).map(x=>5*x)];
const hc=[-468,...c.slice(1).map(x=>-5*x)];
const H=(i,j)=>[1,-1,-1,1][i&j];
const matr=(u,v,w)=>Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>{
  const z=(i>>2)===(j>>2)?((i>>2)?v:u):w;
  return z.reduce((s,zq,q)=>s+zq*H(i&3,q)*H(j&3,q),0);
}));
const G=matr(a,b,c), P=matr(ha,hb,hc);
function check(test){if(!test)throw Error("certificate failed");}
for(let k=1;k<4;k++)check(a[k]>0 && a[k]*b[k]-c[k]*c[k]===D*D);
const W=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>G[i][i]+G[j][j]-2*G[i][j]));
for(let i=0;i<N;i++){
  check(G[i].reduce((u,v)=>u+v,0)===0 && G[i][i]===17185 && P[i][i]===39593);
  check(JSON.stringify(W[i].slice().sort((u,v)=>u-v))===JSON.stringify(W[0].slice().sort((u,v)=>u-v)));
  check(new Set(W[i]).size===8);
  for(let j=0;j<N;j++)check(G[i].reduce((u,v,k)=>u+v*P[k][j],0)===Q*R*((i===j?1:0)-1/N));
}
let visited=0;const orbit=new Set(),aut=[];
function perm(s,t){
  if(s.length===N){
    visited++;
    for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(W[i][j]!==W[s[i]][s[j]])return;
    orbit.add(s[0]);aut.push(s);
  } else for(let i=0;i<t.length;i++)perm([...s,t[i]],t.filter((_,j)=>j!==i));
}
perm([],Array.from({length:N},(_,i)=>i));
check(visited===40320 && orbit.size===4 && aut.length===4);
console.log({visited,aut:aut.length,orbit:[...orbit],squaredDistanceNumerators:W[0].sort((u,v)=>u-v),denominator:Q});

