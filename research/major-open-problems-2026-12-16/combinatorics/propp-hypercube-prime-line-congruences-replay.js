// Small independent checks for the coordinate-line quotient count, Node or V8.
function quotient(p,d,n){
  const N=p**d;
  const aa=Array.from({length:N},(_,x0)=>Array.from({length:N},(_,y)=>{
    let x=x0,z=0,m=1;for(let i=0;i<d;i++){z+=((x%p+y%p)%p)*m;m*=p;x=Math.floor(x/p);y=Math.floor(y/p);}return z;
  }));
  const bits=Array.from({length:N},(_,i)=>1n<<BigInt(i)),spaces=[{set:1n,coords:[0],dim:0}],seen=new Set([1n]);
  for(let i=0;i<spaces.length;i++){
    const {set,coords,dim}=spaces[i];
    for(let v=1;v<N;v++)if(!(set&bits[v])){
      let m=0n;const c=[];let w=0;
      for(let j=0;j<p;j++,w=aa[w][v])for(const x of coords){
        const y=aa[w][x];m|=bits[y];c.push(y);
      }
      if(!seen.has(m)){seen.add(m);spaces.push({set:m,coords:c,dim:dim+1});}
    }
  }
  function period(S){
    let h=0n;for(let w=0;w<N;w++){let valid=true;
      for(let i=0;i<N;i++)if((S&bits[i])!==0n&&!(S&bits[aa[i][w]])){valid=false;break;}
      if(valid)h|=bits[w];
    }return h;
  }
  function popcount(x){let c=0;while(x){x&=x-1n;c++;}return c;}
  const P=BigInt(p),mu=e=>(e%2?-1n:1n)*P**BigInt(e*(e-1)/2);
  let num=0n;
  const blocks=[];
  function rec(i){
    const k=blocks.length;
    if(i===N){
      const ps=blocks.map(period);
      if(ps.reduce((x,y)=>x&y)!==1n)return;
      let count=0n;
      for(const {set,dim} of spaces){
        const product=ps.reduce((c,H)=>c*BigInt(popcount(H&set)),1n);
        count+=mu(d-dim)*product*P**BigInt(dim*(n-k));
      }
      let assign=1n;for(let j=0;j<k;j++)assign*=BigInt(n-j);
      num+=assign*count;return;
    }
    for(let j=0;j<k;j++){blocks[j]|=bits[i];rec(i+1);blocks[j]^=bits[i];}
    if(k<n){blocks.push(bits[i]);rec(i+1);blocks.pop();}
  }
  rec(0);
  let gl=1n;for(let j=0;j<d;j++)gl*=P**BigInt(d)-P**BigInt(j);
  if(num%gl)throw Error('not integral '+[p,d,n]);
  return num/gl;
}
function series(p,n,s){
  let x=0n;for(let d=0;d<Math.min(n+1,s);d++)x+=quotient(p,d,n);
  return x%BigInt(p)**BigInt(s);
}
function exactLineCovers(p,n){
  const N=p**n,inc=Array.from({length:N},()=>[]);
  for(let j=0;j<n;j++){
    const a=p**j;
    for(let x=0;x<N;x++)if(Math.floor(x/a)%p===0){
      let m=0n;for(let k=0;k<p;k++)m|=1n<<BigInt(x+k*a);
      for(let k=0;k<p;k++)inc[x+k*a].push(m);
    }
  }
  const memo=new Map([[0n,1n]]);
  function go(S){if(memo.has(S))return memo.get(S);
    let i=0;while(!(S&(1n<<BigInt(i))))i++;let total=0n;
    for(const e of inc[i])if((e&S)===e)total+=go(S^e);
    memo.set(S,total);return total;
  }
  return go((1n<<BigInt(N))-1n);
}
const known=[1n,2n,9n,272n,589185n,16332454526976n,391689748492473664721077609089n];
let comparisons=0;
for(let n=1;n<=known.length;n++)for(let s=1;s<=4;s++){
  if(series(2,n,s)!==known[n-1]%2n**BigInt(s))throw Error('binary '+[n,s]);
  comparisons++;
}
for(const p of [3,5])for(let n=1;n<=(p===3?3:2);n++)for(let s=1;s<=2;s++){
  const w=exactLineCovers(p,n);
  if(series(p,n,s)!==w%BigInt(p)**BigInt(s))throw Error('odd '+[p,n,s,w]);
  comparisons++;
}
let stabilization=0;
for(const [p,s] of [[2,4],[3,3],[5,2]]){
  const n0=(p-1)*s*(s+1)/2;
  for(let n=n0;n<n0+2*p;n++){
    const target=BigInt(n)**(BigInt(p)**BigInt(s-1))%(BigInt(p)**BigInt(s));
    if(series(p,n,s)!==target)throw Error('stabilization '+[p,n,s,target]);
    stabilization++;
  }
}
const report={comparisons,stabilization};
typeof console==='undefined'?text(report):console.log(report);