/* Exact auxiliary-chart coordinates and a visible-diagonal dynamic program.
   Run with Node.js. The geometric proof is in the companion manuscript. */
const result = (() => {
function polygon(K) {
  const bits=(K+1n).toString(2);
  const patches=[];
  if(bits[1]==='1')patches.push(1);
  for(const s of bits.slice(2)){patches.push(2);if(s==='1')patches.push(1);}
  const m=1+patches.length,L=BigInt(m+1),D=100n*L*L;
  const c=[0n,10n*D],main=[];
  for(let i=1n;i<=BigInt(m);i++)main.push([100n*L*i,2n*D-100n*i*i]);
  const all=[c,...main],aux=new Map();
  function det(a,b,c){return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);}
  for(let i=0;i<patches.length;i++) if(patches[i]===2){
    let u=main[i][0]+L, v=main[i][1]-D/2n;
    scan:for(;v<=main[i][1]-D/4n;v++){
      const w=[u,v];
      for(let j=0;j<all.length;j++)for(let t=j+1;t<all.length;t++) if(det(all[j],all[t],w)===0n)continue scan;
      aux.set(i,w);all.push(w);break;
    }
    if(!aux.has(i))throw Error('auxiliary choice');
  }
  const arr=[null,c,main[0]];
  for(let i=0;i<patches.length;i++){if(aux.has(i))arr.push(aux.get(i));arr.push(main[i+1]);}
  const n=arr.length,V=Array.from({length:n},()=>Array(n).fill(false));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    V[i][j]=(i===0||arr.slice(i+1,j).every(w=>det(arr[i],arr[j],w)<0n));
  const A=Array.from({length:n},()=>Array(n).fill(0n));
  for(let i=0;i+1<n;i++) A[i][i+1]=1n;
  for(let d=2;d<n;d++)for(let i=0,j=d;j<n;i++,j++){
    if(V[i][j])for(let t=i+1;t<j;t++) A[i][j]+=A[i][t]*A[t][j];
  }
  return {count:A[0][n-1],n,arr};
}
for(let k=1n;k<=500n;k++){
 const x=polygon(k);
 const bits=(k+1n).toString(2);
 if(x.count!==k||x.n!==2*bits.length-2+[...bits].filter(x=>x==='1').length)throw Error('bad k '+k);
}
for(const k of [123456789012345678901234567890n,2n**100n,2n**257n-1n]){
 if(polygon(k).count!==k) throw Error('big k '+k);
}
return [1n,2n,3n,4n,5n,6n,7n,8n,13n,37n,100n,500n].map(k=>[Number(k),polygon(k).n]);
})();
console.log(result);
