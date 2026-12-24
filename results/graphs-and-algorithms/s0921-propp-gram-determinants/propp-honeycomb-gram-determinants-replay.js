// Independent arithmetic checks for Propp Problem 26.
function det(a){
  const n=a.length; if(n===0)return 1n;a=a.map(r=>r.slice());let last=1n,sgn=1n;
  for(let k=0;k<n-1;k++){
    let p=k;while(p<n&&a[p][k]===0n)p++;if(p===n)return 0n;
    if(p!==k){[a[p],a[k]]=[a[k],a[p]];sgn=-sgn;}
    const diag=a[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++)
      a[i][j]=(diag*a[i][j]-a[i][k]*a[k][j])/last;
    for(let i=k+1;i<n;i++)a[i][k]=0n;
    last=diag;
  }return sgn*a[n-1][n-1];
}
function choose(n,k){if(k<0||k>n)return 0n;let p=1n;for(let j=1;j<=k;j++)p=p*BigInt(n-j+1)/BigInt(j);return p;}
function fact(n){let out=1n;for(let j=2;j<=n;j++)out*=BigInt(j);return out;}
function direct(al,be,ga,N){
  const layer=n=>{const out=[];for(let i=0;i<al;i++)for(let j=0;j<be;j++){
    const l=n-i-j;if(0<=l&&l<ga)out.push([i,j,l]);
  }return out;}
  const lo=layer(N-2),hi=layer(N-1),keys=new Map(hi.map((x,i)=>[x.toString(),i]));
  const col=lo.map(arr=>new Set(arr.map((_,j)=>{const a=arr.slice();a[j]++;return keys.get(a.toString());}).filter(x=>x!==undefined)));
  return det(col.map(a=>col.map(b=>BigInt([...a].filter(i=>b.has(i)).length))));
}
function formula(al,be,ga,N){
  const b=N-ga,e=al+be-N,f=N-be,h=e-b;
  const M=Array.from({length:e},(_,i)=>Array.from({length:e},(_,j)=>{
    let a=0n;for(let ell=0;ell<ga;ell++)for(let k=Math.max(0,f-ell);k<=Math.min(al-1,N-1-ell);k++)
      a+=choose(ell,f+i-k)*choose(ell,f+j-k);
    return a;
  }));
  const B=Array.from({length:e},(_,i)=>Array.from({length:b},(_,j)=>choose(ga,f+i-j)));
  const block=B.map((row,i)=>M[i].concat(row));for(let j=0;j<b;j++)block.push(B.map(row=>row[j]).concat(Array(b).fill(0n)));
  const bordered=(b&1?-1n:1n)*det(block);
  const W=Array.from({length:e},(_,i)=>{
    const x=f+i;return Array.from({length:h},(_,j)=>(i&1?-1n:1n)*choose(e-1,i)*fact(x)*fact(N-1-x)*BigInt(x)**BigInt(j));
  });
  const G=Array.from({length:h},(_,i)=>Array.from({length:h},(_,j)=>{
    let a=0n;for(let p=0;p<e;p++)for(let q=0;q<e;q++)a+=W[p][i]*M[p][q]*W[q][j];return a;
  }));
  const d0=det(B.slice(0,b)),tail=det(W.slice(b));
  const compressed=d0*d0*det(G)/(tail*tail);
  if(bordered!==compressed)throw Error('kernel mismatch '+[al,be,ga,N,bordered,compressed]);
  return compressed;
}
let checked=0;
for(let a=2;a<=8;a++)for(let b=2;b<=8;b++)for(let c=2;c<=8;c++)for(let N=Math.max(a,b,c)+1;N<Math.min(a+b,a+c,b+c);N++){
  if(2*N>a+b+c)continue;
  const d=direct(a,b,c,N),f=formula(a,b,c,N);
  if(d!==f)throw Error('hexagon mismatch '+[a,b,c,N,d,f]);
  checked++;
}
const ex=direct(7,7,7,10);
if(ex!==2n**8n*3n**3n*7n**6n)throw Error('printed datum '+ex);
const report={checked,printed:String(ex)};
typeof console==='undefined'?text(report):console.log(report);