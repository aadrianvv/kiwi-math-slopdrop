// Independent arithmetic verification of Propp Problem 27 formulas (Node or V8).
function det(a){
  const n=a.length; if(n===0)return 1n;
  a=a.map(x=>x.slice());let last=1n,sign=1n;
  for(let k=0;k<n-1;k++){
    let p=k;while(p<n&&a[p][k]===0n)p++;if(p===n)return 0n;
    if(p!==k){[a[p],a[k]]=[a[k],a[p]];sign=-sign;}
    const diag=a[k][k];
    for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++)
      a[i][j]=(diag*a[i][j]-a[i][k]*a[k][j])/last;
    for(let i=k+1;i<n;i++)a[i][k]=0n;
    last=diag;
  }return sign*a[n-1][n-1];
}
function gram(m,n,a,b,isFool){
  const A=[], B=[];
  for(let i=0;i<=2*m;i++)for(let j=0;j<=2*n;j++){
    if(isFool){
      if(i%2!==j%2)continue;
      (i%2===1?A:B).push([i,j]);
    }else{
      if(i%2===j%2)continue;
      (i%2===1?A:B).push([i,j]);
    }
  }
  const C=new Map(B.map(([i,j],k)=>[i+','+j,k]));
  const rows=A.map(([i,j])=>{
    let row=new Map();
    for(const dx of [-1,1])for(const dy of [-1,1]){
      const k=C.get((i+dx)+','+(j+dy));
      if(k!==undefined)row.set(k,dx===dy?[BigInt(a),0n]:[0n,BigInt(b)]);
    }
    return row;
  });
  const G=rows.map((r,i)=>rows.map((s,j)=>{
    let re=0n,im=0n;
    for(const [k,[x,y]] of r){
      if(!s.has(k))continue;
      const [u,v]=s.get(k);re+=x*u+y*v;im+=y*u-x*v;
    }
    const [a0,b0]=A[i],[a1,b1]=A[j];
    const g=(((a0+b0-a1-b1)/2)%4+4)%4;
    for(let h=0;h<g;h++)[re,im]=[-im,re];
    if(im!==0n)throw Error('gauge '+i+' '+j);
    return re;
  })); return det(G);
}
function choose(n,k){if(k<0||k>n)return 0n;let p=1n;
  for(let j=1;j<=k;j++)p=p*BigInt(n-j+1)/BigInt(j);return p;}
function toeplitz(m,n,a,b){
  a=BigInt(a);b=BigInt(b);const s=a*a+b*b, ab=a*b;
  const r=m>>1, h=n-m;
  // Scale by s^(2*r), to clear the normalized symbol's denominators.
  const c=delta=>{
    if(delta&1)return 0n;
    const k=Math.abs(delta)/2;
    let out=0n;
    for(let j=k;j<=r;j++)
      out+=choose(m+1,2*j+1)*choose(2*j,j-k)*ab**BigInt(2*j)*s**BigInt(2*(r-j));
    return k&1?-out:out;
  };
  const G=Array.from({length:h},(_,i)=>Array.from({length:h},(_,j)=>c(i-j)));
  return det(G)*s**BigInt(m*(n+1)-2*r*h);
}
let nrect=0;const rectangle=[];
for(let m=1;m<=6;m++)for(let n=m;n<=11;n++)for(const [a,b] of [[1,1],[2,1],[0,2],[3,4]]){
  const direct=gram(m,n,a,b,false),formula=toeplitz(m,n,a,b);
  if(direct!==formula)throw Error('Aztec mismatch '+[m,n,a,b,direct,formula]);
  nrect++;
  if(a===1&&b===1&&n<=6)rectangle.push([m,n,String(direct)]);
}
const foolRoots=[1n,2n,15n,384n,32625n,9085440n,8238791743n,24233379889152n];
for(let n=1;n<=foolRoots.length;n++){
  const direct=gram(n-1,n-1,1,1,true);
  if(direct!==foolRoots[n-1]**2n)throw Error('fool '+[n,direct]);
}
const report={rectangles:nrect,foolDiamonds:foolRoots.length,rectangle};
typeof console==='undefined'?text(report):console.log(report);