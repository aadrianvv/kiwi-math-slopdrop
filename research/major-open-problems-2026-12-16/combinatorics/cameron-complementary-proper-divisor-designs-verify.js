// Standalone exact replay of the five finite exceptional cases, no dependencies.
// The order-260 base sequences are the first entry for n=32 in
// J. Seberry's reference tables https://documents.uow.edu.au/~jennie/SEQUENCES/baseseq.html.
"use strict";
const range=n=>Array.from({length:n},(_,i)=>i);
function check(b,s){if(!b)throw Error(s);}
function paley(p){
  const X=range(p+1), sq=new Set(range(p).slice(1).map(x=>x*x%p));
  const chi=x=>{const z=(x+p)%p;return z===0?0:sq.has(z)?1:-1;};
  if(p%4===3) return X.map(i=>X.map(j=>i===p?1:j===p?-1:i===j?1:chi(i-j)));
  const C=(i,j)=>i===j?0:i===p||j===p?1:chi(i-j);
  return range(2*(p+1)).map(u=>range(2*(p+1)).map(v=>{
    const i=u%(p+1),j=v%(p+1), ai=u>=p+1,bj=v>=p+1;
    return ai&&bj ? -C(i,j)-(i===j?1:0):C(i,j)+(i===j?(ai===bj?1:-1):0);
  }));
}
function had260(){
  const base=["++++-+-+--+++--++--+--++-+-++++++","++++-+-+--+++--++--+--++-+-+++++-","++++-+-+++---++-+--+--+++-+-----","++++-+-+++---++-+--+--+++-+-----"].map(s=>[...s].map(c=>c==="+"?1:-1));
  check(base.map(s=>s.length).join(",")==="33,33,32,32","base length");
  for(let t=1;t<=32;t++)
    check(base.reduce((acc,a)=>acc+a.slice(t).reduce((r,x,i)=>r+x*a[i],0),0)===0,"aperiodic autocorrelation");
  const [U,V,W,Z]=base;
  const seq=[[...U,...W],[...U,...W.map(x=>-x)],[...V,...Z],[...V,...Z.map(x=>-x)]];
  const n=65, L=[["A","BR","CR","DR"],["-BR","A","-DtR","CtR"],["-CR","DtR","A","-BtR"],["-DR","-CtR","BtR","A"]];
  return range(4*n).map(i=>range(4*n).map(j=>{
    const loc=L[Math.floor(i/n)][Math.floor(j/n)],x=i%n,y=(loc.includes("R")?n-1-j%n:j%n);
    const alpha="ABCD".indexOf(loc.replace("-","")[0]); 
    const d=loc.includes("t")?x-y:y-x;
    return (loc[0]==="-"?-1:1)*seq[alpha][(d+n)%n];
  }));
}
function verify(H){
  const n=H.length,m=n/4;
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++)
    check(H[i].reduce((s,x,u)=>s+x*H[j][u],0)===(i===j?n:0),"not Hadamard");
  const H0=H.map(R=>R.map((x,j)=>x*H[0][j]));
  const S=range(n).filter(j=>H0[1][j]===1);
  check(S.length===2*m,"half columns");
  let blocks=[];
  for(const R of H0.slice(2))for(const sign of [1,-1])blocks.push(S.map(j=>R[j]===sign?1:0));
  check(new Set(blocks.map(B=>B.join(""))).size===8*m-4,"simple blocks");
  for(const B of blocks)check(B.reduce((s,x)=>s+x,0)===m,"block size");
  for(let i=0;i<2*m;i++)for(let j=0;j<i;j++)
    check(blocks.reduce((s,B)=>s+B[i]*B[j],0)===2*m-2,"pair count");
  let C=1n;
  for(let j=1;j<=m;j++)C=C*BigInt(m+j)/BigInt(j);
  check(C%BigInt(blocks.length)===0n&&C>BigInt(blocks.length),"proper divisor");
  console.log("PASS",m,n,blocks.length,2*m-2);
}
for(const p of [19,17,67,131])verify(paley(p));
verify(had260());
