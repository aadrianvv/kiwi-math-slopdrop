# The absolute projection constant in real dimension four needs at least eleven coordinates

**Theorem (exact finite certificate).** Let \(\lambda(4,N)\) be the maximal relative projection constant of a real 4-dimensional subspace of \(\ell_\infty^N\), and \(\lambda_{\mathbb R}(4)=\sup_N\lambda(4,N)\). Then
\[
 \lambda(4,10)\le \frac49(1+\sqrt{10})<1.85
 \ <\ 1.85008401040534 < \lambda(4,11).
\]
In particular no ambient \(\ell_\infty^N\) with \(N\le10\) attains \(\lambda_{\mathbb R}(4)\). The conjectural stabilization at eleven, and the exact value of \(\lambda_{\mathbb R}(4)\), remain open here.

Use the weighted Seidel formula of Chalmers–Lewicki as stated in [Foucart–Skrzypek, Eq. (4)](https://foucart.github.io/publi/MaxProjCst_rev.pdf):
\[
 \lambda(4,N)=\max_{A,p}\sum_{a=1}^4\lambda_a(Q),\qquad
 Q=\operatorname{diag}(\sqrt p)\, A\,\operatorname{diag}(\sqrt p).
\]
Here \(A\) is real symmetric with all its entries \(\pm1\), diagonal \(+1\), and \(p\) ranges over the probability simplex. Eigenvalues are descending. Their §3/Appendix B published only lower estimates for the weighted quantity (including 1.8496 at \(N=10\)); they already used the reduction to unlabelled graphs for this specific census. The new upper proof needs only an inertia class with two graphs, not numerical optimization of 274668 matrices over the weights. [Deręgowska–Lewandowska, arXiv:2608.08695v2, §3](https://arxiv.org/abs/2608.08695) report the numerical \(N=11\) value about 1.85008 and mention a sign model from Park's design. We give an explicit sign model and a rationally certified lower bound reproducing this numerical candidate. [Lu, arXiv:2612.22504, Corollary 1.4](https://arxiv.org/abs/2612.22504) gives an independent reported stabilization upper bound of 55; no part of that theorem is needed here.

## 1. Only one inertia branch can exceed the nine-coordinate bound

For every \(A,p\), \(\operatorname{tr}Q=1\) and \(\operatorname{tr}(Q^2)=1\). Write \(s=\sum_{a=1}^4\lambda_a(Q)\). If there are at most three positive eigenvalues, \(s\le\sqrt3\). Otherwise, if there are at most five negative eigenvalues and \(s>1\), their total magnitude is at least \(s-1\). By two applications of Cauchy–Schwarz,
\[
 1\ge s^2/4+(s-1)^2/5,
\]
hence \(s\le(4/9)(1+\sqrt{10})\). This handles \(N\le9\), any zero weight at \(N=10\), and every inertia of \(Q\) at \(N=10\) other than \((4,6,0)\), in the order positive, negative, zero. For positive weights this remaining case is exactly the same inertia for \(A\), by congruence.

Switch signs so that the row and column of index 0 are all positive, and regard negative off-diagonal entries on the other nine indices as the edges of a simple graph \(G\). The Schur complement at \(A_{00}=1\) is \(-2\,\operatorname{Adj}(G)\). Thus \(A\) has inertia \((4,6,0)\) exactly when \(G\) has inertia \((6,3,0)\). The exact census in §4 finds only two such graphs up to isomorphism, and **both** arise by choosing the normalized distinguished row in the same 10-by-10 sign matrix \(A_*\). Its negative positions, written as edges, are
\[
\begin{gathered}
 12,13,14,15,23,26,28,37,39,45,47,48,56,59,67,89 .
\end{gathered}
\]
Here \(ij\) denotes the unordered pair \(\{i,j\}\) and all indices are 0-based. The diagonal is positive, as are all omitted positions.

## 2. The exceptional ten-coordinate branch is elementary

For this inertia the top-four sum is the trace of the positive part of \(Q\). For positive weights \(p\) it equals
\[
 \inf\{\sum_i p_i C_{ii}:\ C\succeq 0,\ C\succeq A_*\}.
\]
Indeed \(\operatorname{tr}Q_+=\min\{\operatorname{tr}Y:Y\succeq0,\ Y\succeq Q\}\): the positive spectral projection of \(Q\) gives the lower bound on \(\operatorname{tr}Y\), and \(Y=Q_+\) attains it. Conjugate \(Y\) by \(\operatorname{diag}(1/\sqrt p)\). Thus the objective is concave in \(p\), extending by continuity to zero weights. Average weights over signed permutation symmetries of \(A_*\); two such permutations in image notation are
\[
 (0,1,2,3,5,4,8,9,6,7),\qquad
 (2,3,4,5,0,1,7,8,6,9).
\]
They generate a transitive action on each of \([0,5]\) and \([6,9]\). The signed identities are checked in §4 (the signs are fixed by the image of row 0). It follows that one can take weight \(a\) at each of the first six and weight \(b\) at each of the last four, \(6a+4b=1\).

Write the diagonal blocks of the sign matrix as \(R,T\) and the upper off-diagonal block \(X\). Directly \(RX=XT=2X\), \(X^{\mathsf T}X=2(T+2I)\), and \(T\) has eigenvalues \(2\) three times and \(-2\) once (its negative edges are a matching). The range of \(X\) is the three-dimensional 2-eigenspace of \(R\); the remaining \(R\)-eigenvalues are \(4,-2,-2\): \((1,-1,1,1,1,1)\) has eigenvalue 4, while trace and squared trace on the residual two-dimensional subspace force \(-2,-2\). The off-diagonal block thus gives three identical 2-by-2 spectral contributions with diagonal \(2a,2b\) and off-diagonal \(\sqrt{8ab}\). The remaining positive eigenvalue is \(4a\). With \(x=6a\), the positive trace is
\[
 F(x)=4a+3(a+b+\sqrt{a^2+6ab+b^2})
      =\frac34+\frac{5x}{12}+\frac14\sqrt{9+18x-23x^2}.
\]
Complete the square under the root and maximize the resulting linear functional on a semicircle; the point \(x=(9+30/\sqrt{29})/23\) is admissible. Therefore this inertia branch has exact maximum \((21+4\sqrt{29})/23\), strictly smaller than \((4/9)(1+\sqrt{10})\). Together with §1 this proves the required ten-coordinate upper bound. We do not assert \(\lambda(4,10)=(21+4\sqrt{29})/23\): the other inertia bound is slightly larger.

## 3. Eleven-coordinate lower witness

Take the 11-by-11 sign matrix \(A_{11}\) with row 0 positive, and with negative edges
\[
\begin{gathered}
 12,16,17,25,28,34,35,36,47,48,57,68,\quad
 (1,9),(2,9),(3,9),(4,9),\\
 (5,10),(6,10),(7,10),(8,10),(9,10).
\end{gathered}
\]
The two-digit abbreviations in the first list use indices at most 8. Give the coordinates \(1,\ldots,8\) total weight \(x\) uniformly, coordinates 9 and 10 total weight \(y\) uniformly, and coordinate 0 weight \(z=1-x-y\). The \(8\)-by-\(8\) block is \(J-2A_{\mathrm{ML}}\), where the negative graph is the Möbius ladder (cycle order \(1,6,3,5,2,8,4,7\), plus the four opposite edges). Its row sum is 2. The \((-1,-1,-1,-1,1,1,1,1)\) vector also has eigenvalue 2 and couples exactly to the difference of coordinates 9 and 10; the constant vector couples only to the constants on the three orbits. By the cycle Fourier basis the \(8\)-block has eigenvalue \(2+2\sqrt2\) twice on the complement of both vectors. Thus four eigenvalues of the weighted matrix, whether or not they are the largest four, have sum
\[
 \frac{1+\sqrt2}{2}\,x
  +\frac{x+4y+\sqrt{x^2+56xy+16y^2}}8+\zeta .
\]
The middle term is the positive eigenvalue of the two-dimensional difference block whose diagonal is \(x/4,y\) and off-diagonal \(4\sqrt{(x/8)(y/2)}\). The last term \(\zeta\) is the largest eigenvalue of the three-dimensional constants block with matrix
\[
 \begin{pmatrix}z&\sqrt{xz}&\sqrt{yz}\\
                \sqrt{xz}&x/4&0\\
                \sqrt{yz}&0&0\end{pmatrix}.
\]
Its characteristic polynomial is \(t^3-(z+x/4)t^2-z(3x/4+y)t+xyz/4\).

Take the exact decimals \(x=.78276528,\ y=.10997734\). Exact rational squaring proves \(\sqrt2>1.41421356237309504\) and \(\sqrt{x^2+56xy+16y^2}>2.37214724575844557\). The cubic is negative at \(.45584999712014977\) and tends to \(+\infty\), proving \(\zeta>.45584999712014977\). The sum of these directed bounds is
\[
 \frac{578151253251669396242533}{312500000000000000000000}
 > 1.85008401040534,
\]
and the largest-four sum cannot be smaller. This finishes the separation. In particular approximate weights are not assumed optimal in order to draw a rigorous conclusion.

## 4. Small exact census

The census need not generate all 274668 unlabelled nine-vertex graphs. If a graph with adjacency inertia \((6,3,0)\) exists on nine vertices, each induced graph on \(n\) vertices has \(n_+\) between \(\max(0,n-3)\) and 6, and \(n_-\) between \(\max(0,n-6)\) and 3, by interlacing. Derive the census by extending the eligible graphs by one vertex at a time, keeping just those bounds, then canonicalizing. An isomorphism representative is complete at each step by deleting an arbitrary last vertex from a possible terminal graph. Canonicalization uses equitable partition refinement, individualizing every vertex of a selected nontrivial cell and taking the minimum full adjacency encoding. The only omitted branches are swaps of two exact twins (the transposition is an actual automorphism fixing the other vertices). Equal canonical keys are necessarily isomorphic even aside from invariance of the branching scheme.

For inertia, use exact characteristic coefficients by Faddeev–Leverrier. The adjacency is symmetric, so the positive and negative root counts are the sign variations of \(P(t)\) and \((-1)^nP(-t)\), respectively, with zero coefficients omitted. Indeed after removing a power of \(t\), Descartes gives both upper bounds, and their sum is at most the degree by counting gaps of nonzero coefficient indices. Since all roots are real, equality holds in both. Each operation in this code is exact as a JavaScript integer: adjacency keys have at most 36 bits, and the coefficients and intermediate matrix polynomials have magnitudes at most \(2^9 8^9\) by adjacency operator norm at most 8 and the elementary-symmetric coefficient bounds. Even the trace sum is below \(2^{40}\); the Faddeev divisions are exact integer divisions. No numerical eigensolver or unverified graph catalogue occurs in this census.

It returns the retained counts \(2,4,10,20,41,25,7,2\) at orders 2 through 9 and the final keys \(53038550796,13869346828\), exactly the two keys obtained by normalizing each possible root of \(A_*\).

```javascript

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
function edgesToS(E,n){
 const A=Array.from({length:n},()=>new Array(n).fill(1));
 for(let [i,j] of E)A[i][j]=A[j][i]=-1;
 return A;
}
function rootKey(A,j){
 const n=A.length-1, ids=A.map((_,k)=>k).filter(k=>k!==j), R=new Uint16Array(n);
 for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(A[ids[i]][ids[k]]*A[j][ids[i]]*A[j][ids[k]]<0)R[i]|=1<<k;
 return canonical(R,n);
}
const E10=[[1,2],[1,3],[1,4],[1,5],[2,3],[2,6],[2,8],[3,7],[3,9],[4,5],[4,7],[4,8],[5,6],[5,9],[6,7],[8,9]];
const A10=edgesToS(E10,10);
const keys=new Set(A10.map((_,j)=>rootKey(A10,j)));

let cur=[0], extStats=[];
for(let n=2;n<=9;n++){
 const candidates=new Set();
 for(const base of cur){
  const k=n-1,R=decode(base,k);
  for(let m=0;m<2**k;m++){
   const change=m^R[k];
   for(let j=0;j<k;j++)if(change&(1<<j))R[j]^=(1<<k);
   R[k]=m;
   const [np,nn]=countSigns(R,n);
   if(np<Math.max(0,n-3)||np>6||nn<Math.max(0,n-6)||nn>3)continue;
   candidates.add(canonical(R,n));
  }
 }
 cur=[...candidates];extStats.push([n,cur.length]);
}
if(cur.length!==2||keys.size!==2||cur.some(x=>!keys.has(x)))throw Error('classification');
const perms=[[0,1,2,3,5,4,8,9,6,7],[2,3,4,5,0,1,7,8,6,9]];
for(let p of perms)for(let i=0;i<10;i++)for(let j=0;j<10;j++)
 if(A10[p[i]][p[j]]!==A10[p[0]][p[i]]*A10[p[0]][p[j]]*A10[i][j])throw Error('signed auto');
console.log(extStats,cur,[...keys]);
```
