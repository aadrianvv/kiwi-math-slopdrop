# Independent arithmetic test for Caviglia–Sammartano Conjecture 4.1

This verification is not used in the proof. It enumerates all monomial ideals in the finite section of the indicated three-variable shapes, and all strongly stable monomial ideals for the two four-variable shapes. No slice inequality or sign comparison enters. It computes the multigraded tensor Tate complex directly in each prototype cube, using the usual oriented Boolean coboundary signs (equivalent to tensor signs by a diagonal change of basis). Each active coordinate permits increasing its total degree by its cap and its homological degree by two, hence total-series factor (1−z²)^−m for an m-active cube. Beyond degree 2n+2 on each parity, the coefficient sequence is a polynomial of degree <n in half the index. The test verifies coefficientwise nonnegativity until index 6n+3, including exact nonnegative Newton coefficients from 4n+2 and 4n+3 respectively, so checks all homological indices on the listed instances. All masks use at most 16 bits, and integer counts stay far below 2^53 for these shapes.

Counts for **each** characteristic 2 and 3:
* (3,3,3), all 980 ideals; middle colength 13 gives extremal table beginning 5, 12, 23, 36, 53.
* (2,3,3), all 175.
* (3,4,4), all 24696.
* (2,3,3,3), 1250 strongly stable.
* (3,3,3,3), 4816 strongly stable.

```js
// Standalone Node or browser JS: direct Tor cube check, exponents finite.
function audit(e,p,stableOnly=false) {
  const size=e.length, seq=n=>Array.from({length:n},(_,i)=>i), zeros=n=>Array(n).fill(0);
  const vectors=b=>b.reduce((v,m)=>v.flatMap(x=>seq(m).map(j=>x.concat(j))),[[]]);
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const count=x=>x ? 1+count(x&(x-1)):0;
  const lex=(a,b)=>{for(let i=0;i<a.length;i++) if(a[i]!=b[i])return a[i]-b[i];return 0};
  const mon=vectors(e).sort((a,b)=>sum(a)-sum(b)||lex(a,b)), N=mon.length;
  const ids=new Map(mon.map((x,i)=>[String(x),i]));
  const parents=mon.map(a=>a.flatMap((v,i)=>{
    if(!v)return [];
    let b=a.slice();--b[i]; let w=[ids.get(String(b))];
    if(stableOnly) for(let j=i+1;j<size;j++)if(b[j]<e[j]-1){
      ++b[j];w.push(ids.get(String(b)));--b[j];
    }return w
  }));
  function rank(columns){
    const bas=[];let ans=0;
    for(let v of columns) {
      for(let i=0;i<v.length;i++) if(v[i]){
        if(!bas[i]){
          let k=1;while((k*v[i])%p!==1)++k;
          bas[i]=v.map(x=>x*k%p);ans++;break
        }
        let a=v[i];for(let j=i;j<v.length;j++)v[j]=(v[j]+(p-a)*bas[i][j])%p;
      }
    }return ans
  }
  const memo=seq(size+1).map(()=>new Map());
  function cube(m,mask){
    if(memo[m].has(mask))return memo[m].get(mask);
    let L=1<<m, f=zeros(m+1), col=seq(m+1).map(()=>[]);
    for(let w=0;w<L;w++)if((mask>>w)&1){
      let t=m-count(w), d=zeros(L); f[t]++;
      for(let j=0;j<m;j++)if(!(w>>j&1)){
        let w2=w|(1<<j);
        if(!((mask>>w2)&1))throw Error('not an ideal');
        d[w2]=count(w&((1<<j)-1))%2?p-1:1;
      }
      col[t].push(d)
    }
    for(let t=1;t<=m;t++){let r=rank(col[t]);f[t]-=r;f[t-1]-=r}
    memo[m].set(mask,f);return f
  }
  let tests=vectors(e.map(v=>v+1)).map(x=>{
    const m=x.filter(v=>v>0).length, b=x.filter((v,i)=>v===e[i]).length;
    const ids0=seq(1<<m).map(w=>{
      let j=0;return ids.get(String(x.map((v,i)=>v===0?0:
         v===e[i]?(e[i]-1)*(w>>(j++)&1):v-1+(w>>(j++)&1))));
    });
    return {m,b,ids0}
  });
  const M=6*size+4;
  function betti(ideal){
    let parts=seq(size+1).map(()=>zeros(M));
    for(let {m,b,ids0} of tests){
      let mask=0;for(let j=0;j<ids0.length;j++)if(ideal[ids0[j]])mask|=1<<j;
      if(!mask)continue;
      let v=cube(m,mask);for(let t=0;t<=m;t++)parts[m][b+t]+=v[t];
    }
    // A strand with m active axes repeats with factor (1-z^2)^(-m).
    let ans=zeros(M);
    for(let j=size;j>=0;j--){
      for(let t=0;t<M;t++)ans[t]+=parts[j][t];
      if(j)for(let t=2;t<M;t++)ans[t]+=ans[t-2];
    }
    return ans
  }
  let c=seq(N+1).map(d=>betti(seq(N).map(i=>i>=d)));
  let n=0, chosen=zeros(N);
  function visit(i,d){
    if(i===N){
      n++;let f=betti(chosen);let diff=f.map((a,t)=>c[d][t]-a);
      if(Math.min(...diff)<0)throw Error('counterexample: '+chosen);
      // Each strand starts by degree 2*size; on either parity beyond
      // 2*size+2 the coefficients are polynomial of degree < size.
      for(let s=0;s<2;s++){
        let a=seq(size+1).map(j=>diff[4*size+2+s+2*j]);
        while(a.length>1){
          if(a[0]<0)throw Error('negative Newton coefficient');
          a=a.slice(1).map((u,v)=>u-a[v]);
        }
        if(a[0]!==0)throw Error('bad degree');
      }
      return
    }
    if(parents[i].every(j=>!chosen[j])){chosen[i]=0;visit(i+1,d+1)}
    chosen[i]=1;visit(i+1,d)
  }
  visit(0,0);
  return [e,p,stableOnly,n,c[Math.floor(N/2)].slice(0,9)];
}

for (let p of [2,3]) for (let e of [[3,3,3],[2,3,3],[3,4,4],[2,3,3,3],[3,3,3,3]]) {
  console.log(audit(e,p,e.length>3));
}
```
