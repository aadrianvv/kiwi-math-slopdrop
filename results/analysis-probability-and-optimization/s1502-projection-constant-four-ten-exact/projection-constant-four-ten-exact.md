# Exact real four-dimensional relative projection constant in ten coordinates

**Theorem.** For real four-dimensional subspaces of \(\ell_\infty^{10}\), the maximal relative projection constant is
\[
  \boxed{\lambda_{\mathbb R}(4,10)=\frac{21+4\sqrt{29}}{23}
      =1.84959387950\ldots .}
\]
Every maximizing sign model is switching-permutation equivalent to the model \(A_*\) in §2 of the companion *The absolute projection constant in real dimension four needs at least eleven coordinates* (`projection-constant-dimension-four-support.md`). This does not determine \(\lambda_{\mathbb R}(4,11)\) or \(\lambda_{\mathbb R}(4)\). The companion's strict eleven-coordinate lower bound continues unchanged. These are parts of one project.

[Foucart–Skrzypek, Eq. (4) and Table 2](https://foucart.github.io/publi/MaxProjCst_rev.pdf) give the weighted sign formula and print \(1.8496\) as a numerical **lower** estimate for this weighted constant. Their distinct unweighted quantity is \(\mu_{\mathbb R}(4,10)\); a [Machina Mathematica preprint, PC4–5](https://ideosphere.ai/papers/projconst-mn) lists an exact computation of that **unweighted** quantity, \((5+3\sqrt2)/5\). A search for the exact weighted constant and the algebraic value above did not find an earlier equality. This is a priority search, not an assertion that the cited lower estimate was false.

## 1. Weighted models and the small census

Let \(D=\operatorname{diag}(\sqrt{p_i})\) for probability weights \(p_i\). Put \(Q=DAD\), with \(A\) symmetric, every entry in \(\{1,-1\}\), diagonal \(+1\), and let \(s=\sum_{j=1}^4\lambda_j(Q)\) in descending order. The weighted sign formula maximizes \(s\) over \(A,p\). Thus \(\operatorname{tr}Q=\operatorname{tr}(Q^2)=1\). It suffices to prove the bounds for strictly positive weights and use continuity for each fixed \(A\), so nothing is assumed about how zero eigenvalues are counted after padding.

For at most three positive eigenvalues, \(s\le\sqrt3\). For at least four positive but at most four negative eigenvalues and \(s>1\), the negative absolute sum is at least \(s-1\), giving
\[
  1\ge s^2/4+(s-1)^2/4,\qquad
  s\le(1+\sqrt7)/2<183/100.
\]
At \(N=9\), the only unhandled inertia is (4,5,0), listed as (positive, negative, zero). At \(N=10\) the only additional possibilities are (4,5,1), (4,6,0), (5,5,0). For positive weights these are the inertias of \(A\) itself.

Normalize a row and column of \(A\) to \(+1\) by switching, and delete them. The Schur complement is \(-2G\), where \(G\) is the adjacency matrix of the graph of negative entries remaining. Thus the cases \((4,5,0)\) at size nine and \((4,5,1)\) at size ten are exactly \(G\) of inertia \((5,3,0)\) at order eight and \((5,3,1)\) at order nine. The exact census below checks seven graphs of the former kind, 43 of the latter. They reduce further by switch-equivalence to three and nine respective sign matrices. In each, a rational upper dual \(C\) satisfies \(C\succeq 0, C-A\succeq0\). Since \(Q\) has four positive eigenvalues,
\[
  s=\operatorname{tr}Q_+\le \operatorname{tr}(DCD)\le \max_i C_{ii}.
\]
The checks give \(\max C_{ii}<1.81\) in the order-eight graph cases and \(<1.841\) in the order-nine cases. In particular
\[
 \lambda_{\mathbb R}(4,9)\le 183/100,\qquad
 s<(21+4\sqrt{29})/23\quad\text{for (4,5,1) at }N=10.
\]

For census completeness, at each order \(n\) retain only \(G\) with positive and negative eigenvalue counts in \([\max(0,n-4),5]\) and \([\max(0,n-6),3]\), as required by principal interlacing with a target order-nine \((5,3,1)\) graph. Every order-eight \((5,3,0)\) graph extends to one of these by an isolated vertex. Extend each retained graph by one vertex connected to every possible subset of existing vertices. The refinement/individualization canonical key is invariant under relabeling, and the same key explicitly realizes a labeling with the same adjacency matrix. Ordered neighbor-count refinement uses base 16 (counts at most 9), then splits a smallest nonsingleton cell, trying each vertex up to genuine twin transpositions, which preserve the current cells. Minimizing over all such branches yields a well-defined representative key. To pass to switch classes, normalize each possible first row, compute its graph key, and take their minimum; equal minima exhibit a signed relabeling. Characteristic polynomial is computed via Faddeev–Leverrier. The coefficients and all intermediates are exact integers in JavaScript Number: the coefficient of order \(k\) is bounded by \(\binom nk n^k\) by the eigenvalue bound \(|\lambda|\le n\), and the row-sum norm bound on the matrix recurrence is \(2^n n^n\) through step \(n\le9\), with trace and intermediate additions still below \(2^{53}\). As the polynomial is real-rooted, Descartes gives exact counts for positive and negative roots after dropping zeros.

The code's floating Jacobi step merely proposes an integer numerator for \(C\). The checks of symmetry, \(C\succ0\) and \(C-A\succ0\), and the diagonal bound use only integer operations. Sylvester's criterion is checked by fraction-free Bareiss elimination, whose pivots are successive leading principal determinants. No numerical inertia or numerical positive-definiteness test enters the certificate.

## 2. Analytically excluding (5,5,0)

This step avoids enumerating the nonsingular five-positive models. Put \(s_0=184959/100000\), and suppose \(s\ge s_0\) and \(Q\) has five positive and five negative eigenvalues. Write \(t=\lambda_5(Q)>0\) and \(L=2/5\). Then
\[
 1\ge s^2/4+t^2+(s+t-1)^2/5
\]
gives \(t<1/800\), as substituting \(s=s_0,t=1/800\) makes the right side strictly above one and its terms are increasing. Also \(\lambda_4(Q)>L\): otherwise, for \(u=\lambda_4(Q)\in(0,L]\) the squared sum of the four largest is at least \((s-u)^2/3+u^2\), decreasing in \(u\le L<s/4\). Adding \((s-1)^2/5\) and substituting \(s=s_0,u=L\) gives a rational number strictly above one.

For the unweighted model \(A\), we have \(\lambda_5(A)>1/20\). Indeed, \(A/10\) has trace and squared trace both one and five negatives, so the same five-negative Cauchy bound gives \(\sum_{j\le4}\lambda_j(A)\le (40/9)(1+\sqrt{10})<37/2\). If its fifth eigenvalue were at most \(1/20\), the absolute sum of the five negative ones would be \(<35/4\) by trace. AM–GM on the four leading positive eigs and five negatives would then give
\[
 |\det A|<(37/8)^4(7/4)^5/20<512 .
\]
But \(\det A\) is a nonzero multiple of \(2^9=512\), by subtracting the first row from each other row.

Let \(p=\min_i p_i\). The min–max principle on the inverse-\(D\) image of the leading five-dimensional eigenspace of \(A\) gives \(t\ge p\lambda_5(A)\). Thus \(p\ge1/40\) is impossible. If \(0<p\le1/40\), write \(Q\) with the light coordinate first:
\[
 Q=\begin{pmatrix}p&w^\mathsf{T}\\w&B\end{pmatrix},
 \qquad \|w\|^2=p(1-p),\quad B=(1-p)Q',
\]
with \(Q'\) another weighted sign model, now of size nine. For \(j\le4\) take \(\lambda_j(Q)-\varepsilon=\theta>L\). The pivot \(p-\theta<0\) in \(Q-\theta I\) shows that \(B+ww^\mathsf{T}/(\theta-p)\) has at least \(j\) eigenvalues greater than \(\theta\). Increasing the rank-one term to \(ww^\mathsf{T}/(L-p)\) then letting \(\varepsilon\) decrease to zero proves
\[
 \lambda_j(Q)\le\lambda_j(B+ww^\mathsf{T}/(L-p)).
\]
By the Ky Fan variational principle and the nine-coordinate bound from §1, this yields
\[
 s\le(1-p)(183/100)+\frac{p(1-p)}{L-p}
   \le 184925/100000 <s_0 .
\]
The middle expression increases on \([0,1/40]\): its derivative is \(1-183/100+(1-L)L/(L-p)^2\ge1/L-183/100>0\). Its value at \(1/40\) is exactly \(1.84925\). This contradicts the hypothesized \(s\).

The remaining ten-coordinate branch \((4,6,0)\) was computed exactly in §2 and §4 of the companion. Its maximum \((21+4\sqrt{29})/23>s_0\) is achieved at an explicit witness. All other branches are strictly lower, proving the theorem and the assertion about the sign model.

## Appendix. Exact repeat command for the two newly needed rank-nine censuses

Run the following as a single shell command. The bound in the code for the order-nine graph cases is \(1.849\), already sufficient; the tighter \(1.841\) quoted above follows from the reported exact maximum of the checked dual diagonals.

```bash
node - <<'JS'

const pop=new Uint8Array(512);
for(let z=1;z<512;z++) pop[z]=pop[z>>1]+(z&1);
const pow=Array.from({length:37},(_,i)=>2**i);
function decode(key,k){
 const R=new Uint16Array(k+1);
 for(let j=1,bit=0;j<k;j++)for(let i=0;i<j;i++,bit++)
  if(Math.floor(key/pow[bit])%2){R[i]|=1<<j;R[j]|=1<<i}
 return R;
}
function encode(R,per){
 let ans=0;
 for(let j=1,bit=0;j<per.length;j++)for(let i=0;i<j;i++,bit++)
  if(R[per[i]]&(1<<per[j]))ans+=pow[bit];
 return ans;
}
function canonical(R,n){
 function rec(parts){
  for(;;){
   let next=[];
   for(let c of parts){
    if(c.length<=1){next.push(c);continue}
    const vals=[];
    for(const v of c){
     let s=0;for(let j of parts)s=16*s+pop[R[v]&j.mask];
     vals.push([s,v]);
    }
    vals.sort((a,b)=>a[0]-b[0]);let last=-1, curt;
    for(const [s,v] of vals){
     if(s!==last){last=s;curt=[];curt.mask=0;next.push(curt)}
     curt.push(v);curt.mask|=1<<v;
    }
   }
   if(next.length===parts.length)break;
   parts=next;
  }
  if(parts.length===n)return encode(R,parts.map(C=>C[0]));
  let at=-1,len=n+1;
  for(let i=0;i<parts.length;i++) if(parts[i].length>1&&parts[i].length<len){at=i;len=parts[i].length}
  const choice=parts[at], done=[];
  let best=Infinity;
  for(const v of choice){
   if(done.some(w=>((R[v]^R[w])&~((1<<v)|(1<<w)))===0))continue;
   done.push(v);
   const v1=[v],rem=choice.filter(w=>w!==v);
   v1.mask=1<<v;rem.mask=choice.mask&~(1<<v);
   const next=parts.slice(0,at).concat([v1,rem],parts.slice(at+1));
   const score=rec(next);
   if(score<best)best=score;
  }
  return best;
 }
 const full=Array.from({length:n},(_,i)=>i);
 full.mask=(1<<n)-1;
 return rec([full]);
}

function countSigns(R,n){
  let A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>(R[i]>>j)&1));
  let B=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j))),cc=[1];
  for(let k=1;k<=n;k++){
   let M=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
     let z=0; for(let a=0;a<n;a++)if(A[i][a])z+=B[a][j];return z;
   }));
   let v=0;for(let i=0;i<n;i++)v-=M[i][i];
   if(v%k)throw Error('nonintegral char coefficient');
   v/=k;cc.push(v);
   for(let i=0;i<n;i++)M[i][i]+=v;B=M;
  }
  if(B.some(r=>r.some(v=>v!==0)))throw Error('CH');
  let sp=1,sn=1,np=0,nn=0;
  for(let i=1;i<=n;i++)if(cc[i]){
   const ap=Math.sign(cc[i]),an=(i%2?-1:1)*ap;
   if(ap!==sp)np++;if(an!==sn)nn++;
   sp=ap;sn=an;
  }
  return [np,nn];
}
function rootKey(A,j){
 const n=A.length-1, ids=A.map((_,k)=>k).filter(k=>k!==j), R=new Uint16Array(n);
 for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(A[ids[i]][ids[k]]*A[j][ids[i]]*A[j][ids[k]]<0)R[i]|=1<<k;
 return canonical(R,n);
}


const DATA=[{"15062688":[100,98,98,98,98,98,98,98,98],"33069728":[94,94,70,100,100,94,94,100,100],"45390496":[89,100,100,89,89,100,100,100,100]},
{"3805630976":[72,72,100,100,100,100,100,100,100,100],"4067601152":[87,86,86,86,86,100,100,100,100,87],"4076196352":[100,69,69,98,98,98,98,98,98,98],"4076640768":[94,70,71,71,100,100,94,100,94,94],"4190689792":[89,100,71,71,89,100,100,100,89,100],"4201818880":[97,94,77,77,94,98,98,100,100,97],"4263991808":[94,94,67,67,94,100,100,70,100,100],"8419739136":[94,94,49,49,100,100,100,94,94,100],"7883064448":[89,100,100,63,63,100,100,89,100,100]}];
function signMatrix(key,n){
 const R=decode(key,n),A=Array.from({length:n+1},()=>new Array(n+1).fill(1));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)
  if((R[i]>>j)&1)A[i+1][j+1]=-1;
 return A;
}
function switchKey(A){return Math.min(...A.map((_,j)=>rootKey(A,j)))}
const STATS=[];
let cur=[0],C8,C9;
for(let n=2;n<=9;n++){
 const candidates=new Set();
 for(const base of cur){
  const k=n-1,R=decode(base,k);
  for(let m=0;m<2**k;m++){
   const change=m^R[k];
   for(let j=0;j<k;j++)if(change&(1<<j))R[j]^=(1<<k);
   R[k]=m;
   const [np,nn]=countSigns(R,n);
   if(np<Math.max(0,n-4)||np>5||nn<Math.max(0,n-6)||nn>3)continue;
   candidates.add(canonical(R,n));
  }
 }
 cur=[...candidates];STATS.push(cur.length);
 if(n===8)C8=cur.filter(k=>countSigns(decode(k,8),8).join(',')==='5,3');
 if(n===9)C9=cur;
}
// Floating Jacobi rotations only propose a rational certificate.
function propose(A,d){
 const e=d.reduce((s,x)=>s+x*x,0),n=A.length;
 const Q=A.map((r,i)=>r.map((v,j)=>v*d[i]*d[j]/e));
 const U=A.map((r,i)=>r.map((_,j)=>+(i===j)));
 function rotate(v,i,j,c,s){const a=v[i],b=v[j];v[i]=c*a-s*b;v[j]=s*a+c*b}
 for(let iter=0;iter<2000;iter++){
  let i=0,j=1;
  for(let r=0;r<n;r++)for(let k=r+1;k<n;k++)
   if(Math.abs(Q[r][k])>Math.abs(Q[i][j])){i=r;j=k}
  if(Math.abs(Q[i][j])<1e-14)break;
  const t=Math.atan2(2*Q[i][j],Q[j][j]-Q[i][i])/2,c=Math.cos(t),s=Math.sin(t);
  for(let k=0;k<n;k++){rotate(Q[k],i,j,c,s);rotate(U[k],i,j,c,s)}
  for(let k=0;k<n;k++){
   const a=Q[i][k],b=Q[j][k];Q[i][k]=c*a-s*b;Q[j][k]=s*a+c*b;
  }
 }
 return A.map((r,i)=>r.map((_,j)=>BigInt(
  Math.round(1e8*e/(d[i]*d[j])*U[i].reduce((z,u,k)=>z+Math.max(0,Q[k][k])*(u*U[j][k]),0))
  +(i===j?1000:0)
 )));
}
function pd(A){
 if(A.some((r,i)=>r.some((v,j)=>v!==A[j][i])))throw Error('nonsymmetric dual');
 let M=A.map(r=>r.slice()),den=1n,n=M.length;
 for(let k=0;k<n;k++){
   let piv=M[k][k];if(piv<=0n)return false;
   for(let i=k+1;i<n;i++)for(let j=i;j<n;j++){
    const top=piv*M[i][j]-M[i][k]*M[k][j];
    if(top%den)throw Error('nonexact Bareiss');
    M[i][j]=M[j][i]=top/den;
   }
   den=piv;
 }
 return true;
}
let log=[];
for(let m=0;m<2;m++){
 const n=8+m,L=[C8,C9][m],reps=[...new Set(L.map(k=>switchKey(signMatrix(k,n))))];
 if(L.length!==[7,43][m]||reps.length!==Object.keys(DATA[m]).length)
  throw Error('unexpected census');
 let up=0n;
 for(const k of reps){
  const A=signMatrix(k,n),d=DATA[m][k];
  if(!d||d.length!==n+1)throw Error('unknown switch type');
  const C=propose(A,d),S=100000000n,maxdiag=C.reduce((x,r,i)=>x>r[i]?x:r[i],0n);
  const CA=C.map((r,i)=>r.map((v,j)=>v-S*BigInt(A[i][j])));
  if(!pd(C)||!pd(CA)||maxdiag>[183000000n,184900000n][m])throw Error('dual');
  up=up>maxdiag?up:maxdiag;
 }
 log.push({order:n,candidates:L.length,switchTypes:reps.length,dual:maxToString(up)});
}
function maxToString(x){return x.toString()+'/100000000'}
console.log(STATS,log);

JS
```

Expected population sequence: `2, 4, 11, 32, 115, 364, 197, 43`. Terminal check for order eight: 7 graphs, 3 switch classes, largest checked dual diagonal `180841006/100000000`. For order nine: 43 graphs, 9 switch classes, largest checked dual diagonal `184007278/100000000`.
