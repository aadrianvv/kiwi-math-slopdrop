'use strict';
const LIMIT=118819;
const smallest=new Uint32Array(LIMIT+1);
for(let d=2;d<=LIMIT;d++)if(!smallest[d])
  for(let j=d;j<=LIMIT;j+=d)if(!smallest[j])smallest[j]=d;
function factor(n){
  const a=[];
  while(n>1){const p=smallest[n];let d=1;do{n/=p;d*=p;}while(n>1&&smallest[n]===p);a.push([p,d]);}
  return a;
}
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function pow(x,n,p){let a=1;while(n){if(n%2)a=a*x%p;x=x*x%p;n=Math.floor(n/2);}return a;}
const record={};
for(let p=2;p<=LIMIT;p++)if(smallest[p]===p){
  const F=factor(p-1);
  if(F.length<4)continue;
  let g=2;while(F.some(([f])=>pow(g,(p-1)/f,p)===1))g++;
  const mod=x=>((x%p)+p)%p;
  const inverses=Array.from({length:F.length},(_,j)=>j?pow(j,p-2,p):0);
  const roots=new Map(); 
  function generators(d){
    if(!roots.has(d)){
      const list=[],b=pow(g,(p-1)/d,p);
      for(let u=1,v=b;u<d;u++,v=v*b%p)if(gcd(u,d)===1)list.push(v);
      roots.set(d,list);
    }
    return roots.get(d);
  }
  function hasOrder(x,d){
    return x!==0&&pow(x,d,p)===1&&F.every(([f])=>d%f!==0||pow(x,d/f,p)!==1);
  }
  const parts=[F[0][1]];
  function visit(i){
    if(i<F.length){
      for(let j=0;j<parts.length;j++){parts[j]*=F[i][1];visit(i+1);parts[j]/=F[i][1];}
      if(parts.length+(F.length-i)>=4){parts.push(F[i][1]);visit(i+1);parts.pop();}
      return;
    }
    const k=parts.length;
    if(k<4)return;
    const K=record[k]??=(new Array(3)).fill(0);
    K[0]++;
    const O=parts.slice().sort((a,b)=>a-b);
    for(const x of generators(O[0]))for(const y of generators(O[1]))
    for(let i=0;i<k;i++)for(let j=0;j<k;j++)if(i!==j){
      K[1]++;
      const d=mod((y-x)*(j>i?inverses[j-i]:-inverses[i-j]));
      const z=mod(x-i*d),w=Array.from({length:k},(_,a)=>mod(z+a*d));
      const used=new Set([0,1]),truth=new Array(k);truth[i]=O[0];truth[j]=O[1];
      for(let a=0;a<k;a++)if(a!==i&&a!==j){
        const b=O.findIndex((t,b)=>b>=2&&!used.has(b)&&hasOrder(w[a],t));
        if(b<0)break;
        used.add(b);truth[a]=O[b];
      }
      if(used.size===k){
        K[2]++;
        if(p!==LIMIT||k!==4)throw ['unexpected earlier/other length',p,w,truth];
        console.log('solution',p,w,truth);
      }
    }
  }
  visit(1);
}
console.log('summary',JSON.stringify(record));
