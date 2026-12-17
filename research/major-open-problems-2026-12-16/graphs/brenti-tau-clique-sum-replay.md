# Exact replay of the generalized Lah monomial matching model

Save the following as a JavaScript file and run with any modern Node.js. It evaluates the transform by finite differences in the counting variable, inverts each finite unitriangular column independently, and compares with direct matching-mask enumeration. Expected output: `841 5191`.

```js
function L(i,a) {
  const f = Array.from({length:i+1},(_,j)=>{
    let r=1n; for(let k=0;k<i;k++)r*=BigInt(j+a+k); return r;
  }), out=[];
  let fact=1n;
  for(let j=0;j<=i;j++){
    if(j)fact*=BigInt(j);
    out.push(f[0]/fact);
    for(let k=0;k<i-j;k++)f[k]=f[k+1]-f[k];
  }
  return out;
}
function LI(i,a) {
 const residual=Array(i+1).fill(0n), out=Array(i+1).fill(0n); residual[i]=1n;
 for(let k=i;k>=0;k--){
   let b=residual[k], f=L(k,a); out[k]=b;
   for(let j=0;j<=k;j++)residual[j]-=b*f[j];
 }
 return out;
}
function direct(a,b,p,q) {
 let out=Array(p+q+1).fill(0n), P=LI(p,a), Q=LI(q,b);
 for(let i=0;i<=p;i++)for(let j=0;j<=q;j++)if(P[i]&&Q[j]){
  let c=P[i]*Q[j], f=L(i+j,a+b);for(let k=0;k<f.length;k++)out[k]+=c*f[k];
 }
 return out;
}
function byMatch(a,b,p,q) {
 const R=p+Math.max(a-1,0)-(a===0), B=q+Math.max(b-1,0)-(b===0), N=p+q;
 const all=(1<<(R+B+1))-1, otherR=((1<<B)-1)<<R,otherB=(1<<R)-1,omega=1<<(R+B);
 const dp=new Map([[0,1n]]);
 for(let i=0;i<N;i++){
  const dp2=new Map(dp), nbr=omega|(i<p?otherR:otherB);
  for(const [s,v] of dp){
   for(let t=(all^s)&nbr;t;t&=t-1){
    const w=s|(t&-t);dp2.set(w,(dp2.get(w)||0n)+v);
   }
  }
  dp.clear();for(const [s,v] of dp2)dp.set(s,v);
 }
 const out=Array(N+1).fill(0n);
 for(let [s,v] of dp){let k=0;for(;s;s&=s-1)k++;out[N-k]+=v;}
 return out;
}
let cases=0,polynomialCoefficients=0;
for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let p=+(a===0);p<=5;p++)for(let q=+(b===0);q<=5;q++){
 const P=direct(a,b,p,q), M=byMatch(a,b,p,q);
 if(!P.every((x,i)=>x===M[i]))throw Error(JSON.stringify([a,b,p,q]));
 cases++;polynomialCoefficients+=P.length;
}
console.log(cases,polynomialCoefficients);
```
