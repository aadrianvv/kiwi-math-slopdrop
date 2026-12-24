function classify(factors) {
  const n=factors.reduce((a,b)=>a*b), full=(1<<n)-1, h=n>>1, nb=Math.ceil(n/8);
  const a=Array.from({length:n},(_,i)=>factors.map((d)=>([i%d,i=Math.floor(i/d)][0])));
  function idx(q){let j=0;for(let i=factors.length-1;i>=0;i--)j=j*factors[i]+q[i];return j}
  let neg=a.map(q=>idx(q.map((x,j)=>(factors[j]-x)%factors[j])));
  let add=a.map(q=>a.map(r=>idx(q.map((v,j)=>(v+r[j])%factors[j]))));
  const pairSh=[];
  for(let i=1;i<n;i++)if(i<=neg[i])pairSh.push(i);
  const genPerm=inds=>Array.from({length:nb},(_,k)=>{
    let tbl=new Uint32Array(256);
    for(let b=1;b<256;b++){
      let i=31-Math.clz32(b&-b);
      tbl[b]=tbl[b&(b-1)]|((8*k+i<n)?1<<inds[8*k+i]:0);
    }
    return tbl;
  });
  const trs=add.map(genPerm), rev=genPerm(neg);
  function pm(x,m){
    const y=m[0][x&255]|m[1]?.[(x>>>8)&255]|m[2]?.[(x>>>16)&255]|m[3]?.[(x>>>24)&255];
    return y;
  }
  function pc(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return ((((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24)}
  function pairkey(x,k){let u=[k];for(const j of pairSh)u.push(pc(x&pm(x,trs[j])));return String.fromCharCode(...u)}
  let tripIndex=new Int16Array(n*n*n);
  for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)for(let k=j+1;k<n;++k){
    const s=[i,j,k]; let z=n*n;
    for(let p=0;p<3;p++){
      let u=add[neg[s[p]]][s[(p+1)%3]],v=add[neg[s[p]]][s[(p+2)%3]];
      const m=Math.min(u,v), M=Math.max(u,v);z=Math.min(z,m*n+M);
      u=neg[u];v=neg[v];z=Math.min(z,Math.min(u,v)*n+Math.max(u,v));
    }
    tripIndex[(i*n+j)*n+k]=z;
  }
  function tripkey(x) {
    const s=[],b=new Uint8Array(n*n);for(let j=0;j<n;j++)if((x>>>j)&1)s.push(j);
    for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let k=j+1;k<s.length;k++)
      b[tripIndex[(s[i]*n+s[j])*n+s[k]]]++;
    return String.fromCharCode(...b)
  }
  const seen=new Map();
  let num=1,coincidences=0,witness=null;
  next: for(let x=1<<(n-1);x<=full;++x){
    const k=pc(x); if(k>h) continue;
    for(let move=1;move<n;move++)if(((x>>>add[neg[move]][n-1])&1)&&pm(x,trs[move])>x)continue next;
    let y=pm(x,rev);
    for(let move=0;move<n;move++)if(((y>>>add[neg[move]][n-1])&1)&&pm(y,trs[move])>x)continue next;
    ++num;
    const pk=pairkey(x,k), old=seen.get(pk);
    if(old===undefined){seen.set(pk,x);continue}
    ++coincidences;
    const tk=tripkey(x);
    if(typeof old==='number') {
      const t0=tripkey(old); if(t0===tk){witness=[old,x];break}
      seen.set(pk,new Map([[t0,old],[tk,x]]));
    } else {
      const y=old.get(tk);
      if(y!==undefined){witness=[y,x];break}
      old.set(tk,x);
    }
  }
  function points(x){return a.filter((v,i)=>(x>>>i)&1)}
  return {factors,n,num,coincidences,witness:witness&&witness.map(points)}
}

for (const f of [[2,2],[2,2,2],[2,2,2,2],[3,3],[5,5],[4,2],[6,2],[10,2]]) {
  const r=classify(f);
  if(r.witness) throw Error("unexpected collision: "+f);
  console.log(JSON.stringify(r));
}
for (const f of [[4,4],[4,2,2],[8,2]]) {
  const r=classify(f);
  if(!r.witness) throw Error("missing collision: "+f);
  console.log(JSON.stringify(r));
}

