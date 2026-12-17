// Exact diagnostics for the terminal five-face site; node terminal-site-replay.js.
const assert = (flag, msg) => { if (!flag) throw new Error(msg); };
const key = (v) => [...v].sort((a,b) => a-b).join(",");
const det = (m) => {
  if (!m.length) return 1n;
  return m[0].reduce((z,x,i) => z + (i % 2 ? -x : x) * det(m.slice(1).map(r=>r.filter((_,j)=>i!==j))),0n);
};
for (let d=2;d<=12;d++) {
  const A=Array.from({length:d-2},(_,i)=>i);
  const a=i=>d-2+i%5;
  const R=Array.from({length:5},(_,i)=>[...A,a(i),a(i+1)]);
  const F=Array.from({length:5},(_,i)=>[...R[i],a(i+2)]);
  const coefficient=(R,F)=>{
    const omit=F.findIndex(x=>!R.includes(x));
    if(omit<0||F.filter((_,j)=>j!==omit).some(x=>!R.includes(x))) return 0n;
    const ids=F.filter((_,j)=>j!==omit).map(x=>R.indexOf(x));
    let p=omit;
    for(let i=0;i<ids.length;i++)for(let j=i+1;j<ids.length;j++)p+=+(ids[i]>ids[j]);
    return p%2?-1n:1n;
  };
  const B=R.map(row=>F.map(col=>coefficient(row,col)));
  assert(det(B)**2n===4n,"Relative determinant");
  assert(B.every(row=>row.reduce((p,x)=>p+x,0n)**2n===4n),"Oriented seam");
  for(let m=1;m<31;m++) {
    const fs=F.filter((_,i)=>m&(1<<i));
    assert(new Set(fs.flat()).size>=fs.length+d-1,"Proper-subfamily bound");
  }
  const n=d+15, privateStars=new Set();
  for(const row of R)for(let u=0;u<n;u++)if(!row.includes(u))privateStars.add(key([...row,u]));
  for(const face of F)assert(privateStars.delete(key(face)),"Required face in star");
  assert(privateStars.size===5*(n-d)-10,"Exact prohibited size");
}
