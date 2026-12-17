function classify(n) {
  const full=(1<<n)-1, h=n>>1;
  let num=0, coincidences=0, witness=null;
  const seen=new Map();
  function rotate(x,k){return ((x<<k)|(x>>>(n-k)))&full}
  function reverse(x){let y=0;for(let i=0;i<n;++i){y=(y<<1)|(x&1);x>>>=1}return y}
  function popcount(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return ((((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24)}
  function pairkey(x,k){let u=[k];for(let j=1;j<=h;j++)u.push(popcount(x&rotate(x,j)));return String.fromCharCode(...u)}
  function tripkey(x) {
    const s=[],b=new Uint8Array((n+1)*(n+1));for(let j=0;j<n;j++)if((x>>>j)&1)s.push(j);
    for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let k=j+1;k<s.length;k++){
      let u=s[j]-s[i],v=s[k]-s[j],w=n+s[i]-s[k];
      const lo=Math.min(u,v,w),mid=n-lo-Math.max(u,v,w); b[(n+1)*lo+mid]++;
    }
    return String.fromCharCode(...b)
  }
  function visit(x,k){
    const y=reverse(x);for(let r=0;r<n;r++)if(rotate(y,r)<x)return;
    ++num;
    const pk=pairkey(x,k), old=seen.get(pk);
    if(old===undefined){seen.set(pk,x);return}
    ++coincidences;
    const tk=tripkey(x);
    if(typeof old==='number') {
      const t0=tripkey(old); if(t0===tk){witness=[old,x];return}
      seen.set(pk,new Map([[t0,old],[tk,x]]));
    } else {
      const y=old.get(tk);
      if(y!==undefined){witness=[y,x];return}
      old.set(tk,x);
    }
  }
  next: for (let x=0;x<=full;++x) {
    if(witness) break;
    const k=popcount(x);
    if(k>h) continue;
    for(let r=1;r<n;r++) if(rotate(x,r)<x) continue next;
    visit(x,k);
  }
  function points(x){return Array.from({length:n},(_,i)=>i).filter(i=>(x>>>i)&1)}
  return {n,num,coincidences,witness:witness&&witness.map(points)}
}
for (const n of [4,6,8,9,10,12,14,15,16,20,22,25]) {
  const r=classify(n);
  if ((r.witness!==null)!==(n===20)) throw Error("unexpected result at "+n);
  console.log(JSON.stringify(r));
}