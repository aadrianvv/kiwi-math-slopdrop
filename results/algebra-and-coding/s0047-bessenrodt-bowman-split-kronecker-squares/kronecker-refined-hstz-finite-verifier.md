# Finite verifier for doubly optimal Kronecker squares

This is the standalone plain verifier. It uses no files or packages when run as [`verify.js`](kronecker-refined-hstz-verify.js) (save under that local name for the commands below). Run `node verify.js 10 16 32` to select degrees, `node verify.js` for the whole range (slow near degree 64), or `node verify.js --fixed 64 13,10,8,7,6,6,4,3,2,2,1,1,1` for the fixed degree-64 witness. The optional final block is a separate direct arithmetic small-degree check; place it immediately after the definition of `solve` and omit the default driver when running it.

The theorem, recurrence, and table of completed checks are in [the finite lemma](kronecker-refined-hstz-finite.md). The recurrence extends [OpenAI, *Universal Tensor Squares for Symmetric Groups*, §7 and Appendix B](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=29) from the ordinary square to the two flip eigenspaces.

[Download the standalone verifier source.](kronecker-refined-hstz-verify.js)

## Optional independent small-degree oracle

```javascript

function independent(n, mod, label, gg, tt, lab){
 const P=BigInt(mod);
 const inv=x=>{let v=1n,e=P-2n;for(;e;e>>=1n,x=x*x%P)if(e&1n)v=v*x%P;return v;};
 const cache=new Map();
 function parts(r,k){
   if(!r)return [[]];
   const s=r+";"+k;
   if(cache.has(s))return cache.get(s);
   let a=[];
   for(let j=Math.min(r,k);j>=1;j--) for(const tail of parts(r-j,j)) a.push([j,...tail]);
   cache.set(s,a);return a;
 }
 const chars=new Map();
 function ch(lam,mu,r){
   if(!r)return 1n;
   const sk=lam.join(',')+':'+mu.join(',');
   if(chars.has(sk))return chars.get(sk);
   const k=mu[0], rem=mu.slice(1);
   let a=0n;
   trial: for(const rho of parts(r-k,r-k)){
     for(let i=0;i<rho.length;i++) if(rho[i]>(lam[i]||0))continue trial;
     let prevL=0,prevR=0,rows=0,died=false;
     for(let i=0;i<lam.length;i++){
       const L=(rho[i]||0)+1,R=lam[i];
       if(L>R){if(rows)died=true;continue;}
       if(died || (rows && Math.min(prevR,R)-Math.max(prevL,L)+1!==1)) continue trial;
       rows++;prevL=L;prevR=R;
     }
     a+=(rows&1?1n:-1n)*ch(rho,rem,r-k);
   }
   chars.set(sk,a);return a;
 }
 function z(mu){
   let a=1n,c=0,j=0;
   for(const k of mu){
     if(k!==j){j=k;c=0;}
     a*=BigInt(k*++c);
   }
   return a;
 }
 const types=parts(n,n);
 const values=types.map(mu=>{
    const sc=mu.flatMap(j=>(j&1)?[j]:[j/2,j/2]).sort((a,b)=>b-a);
    const inverse=inv(z(mu)%P),cv=ch(label,mu,n);
    return [cv*cv*inverse%P,ch(label,sc,n)*inverse%P];
 });
 for(let i=0;i<types.length;i++){
   const target=lab(i);
   let g=0n,t=0n;
   for(let j=0;j<types.length;j++){
     const a=ch(target,types[j],n);g=(g+a*values[j][0])%P;t=(t+a*values[j][1])%P;
   }
   if((g+P)%P!==BigInt(gg[i])||(t+P)%P!==BigInt(tt[i]))throw "independent mismatch n="+n+" target "+target;
 }
 console.log("independent direct shape-difference MN PASS", n, types.length, chars.size);
}
for (const n of [10,11,12,13,14,15,16]) solve(n,{receive:(...args)=>independent(n,...args)});

```
