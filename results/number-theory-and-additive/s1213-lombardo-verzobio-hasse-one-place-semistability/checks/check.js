const data = [
  [5, [[1,0,0,0,0,4,0,0,0,4,1,0,0,0,0,4],[0,4,0,0,0,0,0,1,3,0,0,3,0,1,3,0],[1,0,0,0,0,3,0,0,0,0,3,0,0,0,0,4],[1,0,0,0,0,4,0,0,0,0,4,0,0,0,0,1],[2,0,0,0,0,3,0,0,0,3,2,0,0,0,0,3],[0,0,0,1,0,3,4,0,0,0,2,0,4,0,0,0],[4,0,0,0,0,4,0,0,0,0,4,0,0,0,0,4]], [2,3], 128],
  [7, [[6,1,3,4,3,1,3,2,6,5,3,6,2,0,6,4],[2,6,3,6,3,3,4,5,5,3,6,5,0,3,1,3],[4,0,0,0,0,4,0,0,0,0,4,0,0,0,0,4],[6,0,0,0,0,6,0,0,0,0,6,0,0,0,0,6],[4,0,0,3,2,0,2,5,1,3,2,6,0,2,3,2],[2,5,4,4,0,3,5,4,0,3,3,2,0,0,0,4]], [3,5], 216]
];
const I=[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1];
for (const [p,gens,roots,expected] of data) {
  function product(a,b) {
    return Array.from({length:16},(_,i)=>{
      let r=i>>2,c=i&3,s=0;
      for(let k=0;k<4;k++) s+=a[4*r+k]*b[4*k+c];
      return s%p;
    });
  }
  function rank(a) {
    a=a.slice(); let r=0;
    for(let c=0;c<4;c++) {
      let j=r; while(j<4 && !a[4*j+c]) j++;
      if(j===4) continue;
      for(let t=0;t<4;t++) [a[4*j+t],a[4*r+t]]=[a[4*r+t],a[4*j+t]];
      for(let i=r+1;i<4;i++) {
        let pivot=a[4*r+c], v=a[4*i+c];
        for(let t=0;t<4;t++) a[4*i+t]=(p*p+pivot*a[4*i+t]-v*a[4*r+t])%p;
      }
      r++;
    }
    return r;
  }
  const all=[I], seen=new Set([I.join("")]);
  for(let i=0;i<all.length;i++) for(const b of gens) {
    const c=product(all[i],b), key=c.join("");
    if(!seen.has(key)) { seen.add(key); all.push(c); }
  }
  let matches=0;
  for(const a of all) {
    if(rank(a.map((x,i)=>(p+x-I[i])%p))!==2) continue;
    for(const d of roots)
      if(rank(a.map((x,i)=>(p+x-d*I[i])%p))===2) matches++;
  }
  if(all.length!==expected || matches!==0) throw Error("failed certificate");
  console.log(p, all.length, matches);
}
