// Exact finite diagnostic for the single-release CPC theorem; no dependencies.
// Run: node cpc-rooted-forest-verify.js [max_n=7].
"use strict";
const cap=(typeof process!=="undefined"&&process.argv[2])?Number(process.argv[2]):7;
if(!Number.isInteger(cap)||cap<1||cap>8)throw new Error("use 1 <= max_n <= 8");
const nCk=(a,b)=>{if(b<0||a<b||a<0)return 0n;let q=1n;for(let j=1;j<=Math.min(b,a-b);j++)q=q*BigInt(a-j+1)/BigInt(j);return q;};
function orders(par,mask,callback){
  const cur=[];
  function dfs(remaining){
    if(!remaining){callback(cur);return;}
    for(let x=0;x<par.length;x++)if((remaining>>x&1)&&(par[x]<0||!(remaining>>par[x]&1))){
      cur.push(x);dfs(remaining^(1<<x));cur.pop();
    }
  }
  dfs(mask);
}
function verify(par,tot){
  const n=par.length,all=(1<<n)-1;
  const desc=Array(n).fill(0);
  const ids=[];
  for(let z=0;z<n;z++)for(let x=z;x>=0;x=par[x])desc[x]|=1<<z;
  for(let z=0;z<n;z++)for(let y=par[z];y>=0;y=par[y])for(let x=par[y];x>=0;x=par[x]){
    ids.push({x,y,z,obs:Array((n+1)*(n+1)).fill(0n)});
  }
  tot.forests++;if(!ids.length)return;
  tot.triples+=ids.length;
  orders(par,all,w=>{
    tot.extensions++;
    const pos=Array(n);for(let i=0;i<n;i++)pos[w[i]]=i+1;
    for(const {x,y,z,obs} of ids)obs[(n+1)*(pos[y]-pos[x])+pos[z]-pos[y]]++;
  });
  for(const {x,y,z,obs} of ids){
    let path=[];for(let v=z;;v=par[v]){path.push(v);if(v===x)break;}path.reverse();
    const d=path.indexOf(y),D=path.length-1;
    let pref=Array(n+1).fill(0n);orders(par,all^(desc[x]^(1<<x)),w=>pref[w.indexOf(x)+1]++);
    const counts=Array(D+1),u=Array(D+1),r=Array(D+1);
    let fac=1n;
    const pop=m=>{let c=0;for(;m;m&=m-1)c++;return c;};
    for(let j=0;j<=D;j++){
      const off=desc[path[j]] ^ (1<<path[j]) ^ (j<D?desc[path[j+1]]:0);
      u[j]=pop(off);r[j]=j<D?pop(desc[path[j+1]]):0;
      counts[j]=0n;orders(par,off,()=>counts[j]++);fac*=counts[j];
    }
    const pred=obs.map(()=>0n);
    const t=[];
    function labels(lo){
      const j=t.length;
      if(j===D+1){
        let c=fac*pref[t[0]];
        for(let i=0;i<=D;i++)c*=nCk(n-t[i]-r[i],u[i]);
        pred[(n+1)*(t[d]-t[0])+t[D]-t[d]]+=c;return;
      }
      for(let a=lo;a<=n-D+j;a++){t.push(a);labels(a+1);t.pop();}
    }
    labels(1);
    for(let i=0;i<obs.length;i++)if(obs[i]!==pred[i])throw new Error("formula disagrees: "+JSON.stringify({par,x,y,z,i}));
    for(let a=1;a<=n;a++)for(let b=a+1;b<=n;b++)for(let c=1;c<=n;c++)for(let e=c+1;e<=n;e++){
      if(obs[a*(n+1)+c]*obs[b*(n+1)+e]>obs[a*(n+1)+e]*obs[b*(n+1)+c])
        throw new Error("wrong minor sign: "+JSON.stringify({par,x,y,z,a,b,c,e}));
      tot.minors++;
    }
  }
}
const report=[];
for(let n=1;n<=cap;n++){
  const par=[],tot={n,forests:0,triples:0,extensions:0,minors:0};
  function walk(i){if(i===n){verify(par,tot);return;}for(let j=-1;j<i;j++){par.push(j);walk(i+1);par.pop();}}
  walk(0);report.push(tot);
}
console.log(JSON.stringify(report));
