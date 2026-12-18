// Original exact finite verifier accompanying the structural line-graph rank theorem.
// Replay: node akbari-cameron-line-graph-rank-replay.js
// All determinant, cofactor, form, and graph data are integer and within 2^53.
// Rows in output: rank K, vertex cap, invertible blocks, viable blocks,
// degree-consistent completions, connected completions, max order, and exceptions (n,m,r).
function main(){
function det(A){
  const n=A.length;
  if(n===0)return 1;
  if(n===1)return A[0][0];
  let s=0;
  for(let j=0;j<n;j++)s+=(j%2?-1:1)*A[0][j]*det(A.slice(1).map(row=>row.filter((_,k)=>k!==j)));
  return s;
}
function go(k){
  const B=k+3*((1<<k)-1), top=B-3;
  const bits=Array.from({length:(1<<k)-1},(_,i)=>Array.from({length:k},(_,j)=>((i+1)>>j)&1));
  const pop=a=>a.reduce((x,y)=>x+y,0);
  const A=Array.from({length:k},()=>Array(k).fill(0)), positions=[];
  for(let i=0;i<k;i++)for(let j=i;j<k;j++)positions.push([i,j]);
  let invertible=0, active=0, solved=0, connected=0, maxN=0;
  const bad={},counts={};
  function run(){
    const d=det(A);if(!d)return;invertible++;
    const adj=Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>((i+j)%2?-1:1)*det(A.filter((_,r)=>r!==j).map(row=>row.filter((_,c)=>c!==i)))));
    function form(a,b){let v=0;for(let i=0;i<k;i++)for(let j=0;j<k;j++)v+=a[i]*adj[i][j]*b[j];return v;}
    const deg=A.map((row,i)=>row[i]+2-row.reduce((s,q,j)=>s+(i===j?0:q),0));
    if(deg.some(x=>x<0))return;
    let types=[];
    for(let mask=0;mask<bits.length;mask++){
      const w=bits[mask], num=form(w,w);
      if(num%d!==0 || w.some((a,i)=>a&&deg[i]===0))continue;
      const v=num/d;if(v<-1||v>top||v+2<pop(w))continue;
      types.push({mask,w,v,cap:(v===0?3:v===1?Math.min(3,4-pop(w)):1)});
    }
    if(deg.some((x,i)=>x>types.reduce((s,z)=>s+z.cap*z.w[i],0)))return;
    active++;
    const cross=types.map((x,i)=>types.map((y,j)=>i===j?x.v:((u)=>u===0?0:u===d?1:NaN)(form(x.w,y.w))));
    const m=Array(types.length).fill(0), rem=deg.slice();
    function dfs(i){
      if(i===types.length){
        if(rem.some(x=>x!==0))return;
        for(let h=0;h<types.length;h++)if(m[h]){
          let degree=pop(types[h].w)+(m[h]-1)*types[h].v;
          for(let j=0;j<types.length;j++)if(j!==h&&m[j])degree+=m[j]*cross[h][j];
          if(degree!==types[h].v+2)return;
        }
        solved++;
        const T=Array.from({length:k},(_,i)=>({i,basis:true}));
        for(let j=0;j<types.length;j++)for(let s=0;s<m[j];s++)T.push({i:j,basis:false});
        function edge(u,v){
          if(u.basis&&v.basis)return A[u.i][v.i];
          if(u.basis)return types[v.i].w[u.i];
          if(v.basis)return types[u.i].w[v.i];
          return cross[u.i][v.i];
        }
        const seen=new Set([0]),stack=[0];
        while(stack.length){const j=stack.pop();for(let h=0;h<T.length;h++)if(j!==h&&!seen.has(h)&&edge(T[j],T[h])===1){seen.add(h);stack.push(h);}}
        if(seen.size!==T.length)return;
        connected++;
        const n=T.length,maxdeg=T.map(u=>u.basis?A[u.i][u.i]+2:types[u.i].v+2);
        const e=maxdeg.reduce((a,b)=>a+b,0)/2,r=e-n+k;
        const lab=[n,e,r].join(",");
        counts[lab]=(counts[lab]??0)+1;
        maxN=Math.max(maxN,n);
        if(e>=2*r-1){if(!bad[lab])bad[lab]=[A.map(row=>row.slice()),types.map((z,i)=>[z.mask+1,m[i]]).filter(x=>x[1])];}
        return;
      }
      const t=types[i];
      let cap=t.cap;
      for(let h=0;h<i;h++)if(m[h]&&cross[h][i]!==0&&cross[h][i]!==1)cap=0;
      for(let j=0;j<k;j++)if(t.w[j])cap=Math.min(cap,rem[j]);
      for(let c=0;c<=cap;c++){
        m[i]=c;for(let j=0;j<k;j++)rem[j]-=c*t.w[j];
        if(rem.every((v,j)=>v<=types.slice(i+1).reduce((a,z)=>a+z.cap*z.w[j],0)))dfs(i+1);
        for(let j=0;j<k;j++)rem[j]+=c*t.w[j];
      }
      m[i]=0;
    }
    dfs(0);
  }
  function build(p){if(p===positions.length){run();return;}
    const [i,j]=positions[p];
    for(let a=i===j?-1:0;a<=(i===j?top:1);a++){A[i][j]=A[j][i]=a;build(p+1);}
  }
  build(0);return {k, B, invertible, active, solved, connected, maxN, bad, counts};
}
const out=[go(2),go(3)];
const T=out.map(x=>[x.k,x.B,x.invertible,x.active,x.solved,x.connected,x.maxN,Object.keys(x.bad).sort()]);
const expected=[[2,11,179,13,7,3,4,["4,4,2","4,5,3"]],[3,24,93941,212,129,103,8,["4,3,2"]]];
if(JSON.stringify(T)!==JSON.stringify(expected))throw Error("unexpected replay: "+JSON.stringify(T));
return T;
}
console.log(JSON.stringify(main()));
