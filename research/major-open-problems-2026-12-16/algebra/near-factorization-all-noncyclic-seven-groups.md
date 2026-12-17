# No nontrivial near-factorizations of noncyclic 7-groups

Research draft with a finite exact certificate, 17 December 2026; independently checked in draft. This is an extension of the Swan obstruction, not a separate claim about signed units. The order-343 case cannot be disposed of by the Swan modulus or by quotient multiset nonnegativity alone.

**Theorem.** Let \(G\) be any noncyclic finite group of order a power of 7. There are no subsets \(A,B\) of sizes at least two for which multiplication is a bijection \(A\times B\to G\setminus\{1\}\). This covers nonabelian as well as abelian groups. It does not assert that groups of mixed prime order, or noncyclic \(p\)-groups at arbitrary larger \(p\), have no near-factorization.

**Context.** The near-factor problem has the conventions of [de Caen–Gregory–Hughes–Kreher, 1990](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/). Compare [Kreher–Martin–Stinson, §4](https://link.springer.com/article/10.1007/s10801-026-01542-7) for the older abelian-order enumeration through 200, their Theorem 4.4 for the known elementary-abelian quotient congruence, and [Kreher–Li–Stinson](https://link.springer.com/article/10.1007/s10623-026-01825-x) for exact distinctions between multiplicity one and higher multiplicity. Targeted searches located no prior full 7-group theorem. The new step here is eliminating all actual order-343 lifts left by the numerical Swan equation; the purely arithmetic inputs are explicitly credited below.

## 1. Why only order 343 needs a subset argument

Set \(r=|A|,\ t=|B|,\ N=7^s=|G|\); after replacing \((A,B)\) with \((B^{-1},A^{-1})\) if necessary, assume \(r\le t\). We have \(rt=N-1\), \(2\le r\le \sqrt{N-1}\), and \(s\ge2\). The companion Swan theorem gives \(r^6\equiv1\bmod N\) for **every** noncyclic odd prime-power group, not merely elementary abelian ones. The input is [Taylor, §4, Theorem 3, and following remarks](https://www.sciencedirect.com/science/article/pii/0021869378901655), equivalently [Nagasaki, Theorems 1.1–1.3, p. 255](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7629/ojm24_02_02.pdf#page=4). For clarity, the near-factorization gives units \(\bar a,\bar b\) with \(\bar a\bar b=-1\) in \(R=\mathbb Z[G]/(\Sigma_G)\); this is a free abelian finite-rank ring, so the inverse works on both sides. In the pullback description \(\mathbb Z[G]=\{(x,z)\in R\times\mathbb Z : z\equiv\epsilon(x)\bmod N\}\), the Swan ideal \((r,\Sigma_G)\) consists of \((rx,z)\) with \(z\equiv r\epsilon(x)\bmod N\). Right multiplication by \(\bar a^{-1}\) supplies the left module isomorphism \((x,z)\mapsto(rx\bar a^{-1},z)\), so the class of \(r\) vanishes. Taylor's Swan subgroup order \(7^{s-1}\) makes the kernel have order 6.

Consequently \(r^3=1\) or \(-1\pmod N\), since the factors \(r^3-1,r^3+1\) are relatively prime at 7. In the negative case either \(N\mid r+1\) or \(N\mid r^2-r+1\): the two factors have gcd dividing 3. Neither is possible, since both are positive and below \(N\). In the positive case \(N\mid r-1\) or \(N\mid r^2+r+1\). The former is impossible; the latter forces \(N=r^2+r+1\), since \(0<r^2+r+1\le N+r<2N\). Thus \(t=r+1\). The old Nagell–Ljunggren theorem for the length-three repunit, in [Bugeaud–Mihăilescu, p. 177, Theorem NL(ii)](https://journals.msp.org/mscand/article/download/659/658/690#page=1), gives \((r,s)=(18,3)\).

## 2. Four explicit central extensions and their quotient profiles

Write \(Q=\mathbb F_7^2\). Every noncyclic order-343 group has a central subgroup of order 7 with quotient \(Q\). For the elementary abelian group choose any central line; for the other abelian type take the group of seventh powers. In a nonabelian group of order \(7^3\), the center has order 7 (the class equation and cyclic-quotient criterion exclude alternatives), and its quotient is noncyclic of order \(7^2\), hence \(Q\). With a generator of the central kernel and two basis lifts, the elements have normal form \((x,y,z)\) for \(x,y,z\in\{0,\ldots,6\}\), and multiplication is
\[
 (x,y,z)(u,v,w)
   =(x+u,y+v,z+w+c((x,y),(u,v)))\pmod7,
 \qquad c((x,y),(u,v))=\kappa\left\lfloor\frac{x+u}{7}\right\rfloor+\eta yu,
\tag{1}
\]
for some \((\kappa,\eta)\in\{0,1\}^2\). Here normal form orders the first lift before the second, so \(\eta\) is the exponent of the central element produced by moving the second lift past the first. To justify the parameters, the seventh-power map from \(Q\) to the central kernel is linear: all commutator terms are killed by \(7\mid \binom72\). If it is nonzero, choose the second basis vector in its kernel and the seventh power of the first lift as central generator, which gives \(\kappa=1\). Otherwise \(\kappa=0\). Rescaling the second basis vector makes the commutator exponent 1 if nonzero, or \(\eta=0\) if zero. Only the first-coordinate carry remains.

Let \(a,b\) now denote the multiplicity arrays of the projections of \(A,B\) into \(Q\). Then \(a*b=7\mathbf1-\delta_0\). We may assume both projected multisets symmetric. In the quotient ring \(\mathbb Z[Q]/(\Sigma_Q)\) their classes are units. The unit \(\overline{a^\ast}\bar a^{-1}\), with \(*\) inversion, has augmentation residue 1 modulo 49; choose an integral lift of augmentation 1 by adding a multiple of \(\Sigma_Q\). Its Fourier transform has modulus 1 at every nontrivial character (inversion conjugates \(a\), and \(a\) is nonzero at each character), and value 1 at the trivial character. Parseval gives sum of coefficient squares one. The lift is a single group element \(h\) with coefficient \(+1\). Thus \(a^\ast=\delta_h*a\), because the difference is a multiple of \(\Sigma_Q\) of augmentation zero. Similarly obtain \(k\) for \(b\). Since \(a*b\) has its unique exceptional coordinate at zero, \(h+k=0\). Translating the projections by \(h/2,k/2\) makes both symmetric. These translations can be implemented on the actual factors, by replacing \((A,B)\) with \((Ag,g^{-1}B)\) for a lift of \(h/2\); every original product is unchanged. No symmetry of individual nonabelian lifts is assumed.

Write \(a(0)=2a_\circ\), \(b(0)=2b_\circ+1\); each multiset then has nine pairs counted with multiplicity, and \(b\) additionally has the distinguished copy of zero. For each nonzero linear map \(Q\to\mathbb F_7\), the pushed-forward multiplicity arrays convolve to \(49\mathbf1-\delta_0\). Write their pair profiles \(a'=(a_0,a_1,a_2,a_3)\), \(b'=(b_0,b_1,b_2,b_3)\) for \(0,\{\pm1\},\{\pm2\},\{\pm3\}\). The arrays are \((2a_0,a_1,a_2,a_3,a_3,a_2,a_1)\) and \((2b_0+1,b_1,b_2,b_3,b_3,b_2,b_1)\). Each profile sums to nine. Exact testing of the \(220^2\) possibilities (below) gives twelve viable pairs, the simultaneous cyclic rotations of the suffixes in these four:
\[
 \begin{array}{c|c|c|c|c}
 &a'&b'&\Vert a_{\phi}\Vert_2^2&\Vert b_{\phi}\Vert_2^2\\\hline
 1&(0,1,3,5)&(1,2,4,2)&70&57\\
 2&(1,2,3,3)&(1,3,2,3)&48&53\\
 3&(2,1,4,2)&(2,4,2,1)&58&67\\
 4&(2,2,2,3)&(0,2,3,4)&50&59 .
 \end{array}
\tag{2}
\]

Take one form per kernel, giving eight directions. The sum of the eight \(a_0\)'s is \(9+7a_\circ\), since each nonzero pair is in one kernel and a central pair is in every kernel; similarly for \(b\). Thus \(a_\circ,b_\circ\le1\). If \(a_\circ=0\), write \(n_j\) for the multiplicities of the four types in (2). The \(b\) sum gives \(n_3-n_4=1+7b_\circ\). If \(b_\circ=1\), all eight would be type 3, contradicting the \(a\) sum. If \(b_\circ=0\), the \(a\) sum gives \(n_3+n_4-n_1=1\), so \(n_1=2n_4\), and the only vectors are \((0,7,1,0)\) and \((2,3,2,1)\).

Both cases are excluded by the exact Radon identities
\[
 \sum_\phi \|a_\phi\|_2^2=18^2+7\|a\|_2^2,\qquad
 \sum_\phi \|b_\phi\|_2^2=19^2+7\|b\|_2^2.
\tag{3}
\]
Indeed an ordered pair of distinct \(Q\)-coordinates has a unique common-image direction, and identical coordinates have all eight. In case \((0,7,1,0)\), the first identity gives \(\|a\|_2^2=10<18\). In case \((2,3,2,1)\), the second gives \(\|b\|_2^2=15<19\). Both are impossible for nonnegative integer coefficient arrays of the respective masses.

If \(a_\circ=1\), the \(a\) sum forces all eight \(a_0=2\). Then all \(b_0\) are even, so \(b_\circ=1\), all \(b_0=2\), and all eight are type 3. The projected \(a\) consists of origin multiplicity 2 and exactly one antipodal pair per ray. The projected \(b\) consists of origin multiplicity 3 and exactly one pair per ray.

## 3. Complete lift certificate

The exact search first considers the possible projected \(a\) arrays, then eliminates or reconstructs their possible mates. If a ray has mass \(m\), it is a multiset of \(m\) of the three antipodal pairs on that ray. All possible \(a\)'s at the stated radius types are considered; the one-dimensional arrays \(b_\phi\) are uniquely specified by (2) whenever \(a_\phi\) is admissible, and the linear Radon inversion
\[
 b(w)=\frac{\sum_{\phi} b_\phi(\phi w)-19}{7}
\tag{4}
\]
holds by the same incidence count as (3). The search checks the \(3^8\) choices of one pair per ray when \(a_\circ=1\), leaving 63 possible quotient pairs. The arrays in (4) recover the prescribed directional distributions: summing over a fiber of any fixed form, each of the seven other forms contributes its full mass 19, exactly cancelling the subtracted constant. They are genuine multiset possibilities at the quotient stage; it would be incorrect to infer nonexistence from their nonnegativity or from (2) by itself.

For each survivor, let \(I\) and \(J\) be the supports of \(a,b\), each of size 17. For a putative lift, let \(A_s(u),B_s(w)\) be the sums in \(\mathbb F_7\) of the third coordinates of their lifted points in the respective fibers. Because the product uses all elements of each nonzero fiber, and all but \((0,0,0)\) in the zero fiber, the third coordinates of products over any fiber sum to zero in \(\mathbb F_7\). Hence for each \(q\in Q\),
\[
 \sum_{u+w=q} \big(A_s(u)b(w)+a(u)B_s(w)\big)
 =-\sum_{u+w=q}a(u)b(w)c(u,w).
\tag{5}
\]
All sums are modulo 7, with unknowns only on \(I,J\). Gaussian elimination in the certificate gives rank 31 and augmented rank 32 in both models \(\kappa=1\), for all 63 pairs. For \(\kappa=0\) the augmented rank is 31, and any solution of (5) can be brought to the particular solution computed below by three independent symmetries of potential lifts. Opposite central translations of \(A\) and \(B\) give one freedom, and the common automorphisms \((u,z)\mapsto(u,z+\ell(u))\) for linear \(\ell:Q\to\mathbb F_7\) give two more. Their increments belong to the homogeneous kernel by preservation of the target; alternatively the two per-fiber changes sum to \(\ell(q)(7-\delta_{q,0})=0\bmod7\), and opposite translations cancel termwise. These directions are independent by checking \(A_s(0)\) first (\(a(0)=2\)), then the spanning noncentral support of \(a\). Since the nullity is three, the symmetries exhaust the entire solution space modulo this chosen particular solution.

In that normalized solution, each noncentral lifted point in both factors has its third coordinate uniquely specified. In the center, \(A\) needs a two-element subset of \(\mathbb F_7\) of specified sum, and \(B\) a three-element subset of specified sum; these give three and five possibilities respectively (or enumerate all \(2^7\) subsets). Every one of these 15 possibilities is then tested by (1). In neither \(\kappa=0\) model is there a pair occupying 342 group elements; the maxima in the reduced search are 133 with \(\eta=0\) and 309 with \(\eta=1\). They are certificate counters, not claims of globally sharp product-set bounds without the constraints. This proves the theorem.

## 4. Reproducible JavaScript certificate

~~~javascript
// Node.js, exact integer computations (all values safely below 2^53).
const mod = x => (x % 7 + 7) % 7;
const F = [...Array(7).keys()];
const Q = F.flatMap(x => F.map(y=>[x,y]));
const L = F.map(i=>[1,i]).concat([[0,1]]);
const idx = (x,y)=>7*mod(x)+mod(y);
const add = (i,j)=>idx(Q[i][0]+Q[j][0],Q[i][1]+Q[j][1]);
const ab = z=>Math.min(mod(z),7-mod(z));
const phi = ([a,b],[x,y])=>ab(a*y-b*x);
const cmp = (a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(cond){if(!cond)throw Error("certificate mismatch");}

const D = [];
for(const i of F.concat([7,8,9])) for(let j=0;j<=9-i;j++)
  for(let k=0;k<=9-i-j;k++) D.push([i,j,k,9-i-j-k]);
const lift = ([z,a,b,c],e)=>[2*z+e,a,b,c,c,b,a];
const profiles = new Map();
const full = [];
for(const a of D) for(const b of D){
  const u=lift(a,0), v=lift(b,1);
  if(!F.every(t=>F.reduce((cc,j)=>cc+u[j]*v[mod(t-j)],0)===49-(t===0))) continue;
  full.push([a,b]);
  if(a[0]===2&&b[0]===2) profiles.set(a.slice(1).join(","),[5,...b.slice(1)]);
}
const expected = [
 [[0,1,3,5],[1,2,4,2]], [[1,2,3,3],[1,3,2,3]],
 [[2,1,4,2],[2,4,2,1]], [[2,2,2,3],[0,2,3,4]]
].flatMap(([a,b])=>[0,1,2].map(k=>[a,b].map(([z,...v])=>[z,...v.slice(k),...v.slice(0,k)])));
check(full.length===12 && profiles.size===3 &&
      cmp(full.map(x=>JSON.stringify(x)).sort(),expected.map(x=>JSON.stringify(x)).sort()));
check(cmp(profiles.get("1,4,2"),[5,4,2,1]));
check(cmp(profiles.get("4,2,1"),[5,2,1,4]));
check(cmp(profiles.get("2,1,4"),[5,1,4,2]));

function eliminate(rows){
  const M=rows.map(row=>row.map(mod));
  const piv=[];
  for(let j=0;j<M[0].length;j++){
    let k=piv.length,i=M.findIndex((r,i)=>i>=k&&r[j]!==0);
    if(i<0) continue;
    [M[k],M[i]]=[M[i],M[k]];
    const d=F.find(v=>mod(M[k][j]*v)===1);
    for(let a=j;a<M[k].length;a++) M[k][a]=mod(d*M[k][a]);
    for(let a=k+1;a<M.length;a++){
      const z=M[a][j];
      if(z) for(let b=j;b<M[a].length;b++) M[a][b]=mod(M[a][b]-z*M[k][b]);
    }
    piv.push(j);
  }
  return [M,piv];
}
function solution(M,piv,n){
  const x=Array(n).fill(0);
  for(let k=piv.length-1;k>=0;k--){
    const j=piv[k];let z=M[k][n];
    for(let l=j+1;l<n;l++) z-=M[k][l]*x[l];
    x[j]=mod(z);
  }
  return x;
}
const subsets = Array.from({length:128},(_,j)=>F.filter(x=>j>>x&1));
const sum = a=>a.reduce((s,x)=>s+x,0);
let projections=0, counts=[0,0,0,0], maxima=[0,0,0,0];
for(let k=0;k<3**8;k++){
  let code=k;
  const U=L.map(([x,y])=>{const t=1+code%3; code=Math.floor(code/3); return [mod(t*x),mod(t*y)];});
  const BP=L.map(l=>{
    const h=[0,0,0,0];for(const u of U) h[phi(l,u)]++;
    check(h[0]===1);return profiles.get(h.slice(1).join(","));
  });
  if(BP.some(x=>!x))continue;
  projections++;
  const a=Array(49).fill(0);a[0]=2;
  for(const [x,y] of U){a[idx(x,y)]++;a[idx(-x,-y)]++;}
  const b=Q.map(w=>(sum(L.map((l,j)=>BP[j][phi(l,w)]))-19)/7);
  check(b[0]===3 && b.slice(1).every(z=>z===0||z===1) && sum(b)===19);
  const I=Q.map((_,i)=>i).filter(i=>a[i]>0), J=Q.map((_,j)=>j).filter(j=>b[j]>0);
  const n=I.length+J.length, E=Q.map(()=>Array(n).fill(0));
  check(I.length===17&&J.length===17&&n===34&&I[0]===0&&J[0]===0);
  const pairs=I.flatMap((i,h)=>J.map((j,l)=>[i,j,h,l,add(i,j)]));
  for(const [i,j,h,l,v] of pairs){E[v][h]+=b[j];E[v][I.length+l]+=a[i];}
  check(eliminate(E)[1].length===31);
  for(let m=0;m<4;m++){
    const kap=m>>1, eta=m%2;
    const C=(i,j)=>kap*Math.floor((Q[i][0]+Q[j][0])/7)+eta*Q[i][1]*Q[j][0];
    const rhs=Array(49).fill(0);
    for(const [i,j,,,v] of pairs) rhs[v]-=a[i]*b[j]*C(i,j);
    const [M,piv]=eliminate(E.map((r,i)=>r.concat(rhs[i])));
    if(kap){check(piv.length===32&&piv.includes(n));continue;}
    check(piv.length===31&&!piv.includes(n));
    const s=solution(M,piv,n);
    const A0=subsets.filter(X=>X.length===2&&mod(sum(X))===s[0]);
    const B0=subsets.filter(X=>X.length===3&&mod(sum(X))===s[I.length]);
    check(A0.length===3&&B0.length===5);
    for(const X of A0) for(const Y of B0){
      counts[m]++;
      const A=I.map((i,k)=>i===0?X:[s[k]]);
      const B=J.map((j,k)=>j===0?Y:[s[I.length+k]]);
      const h=Array(343).fill(0);
      for(const [i,j,k,l,v] of pairs) for(const z of A[k])for(const w of B[l])
        h[7*v+mod(z+w+C(i,j))]++;
      const occupied=h.filter(z=>z>0).length;
      maxima[m]=Math.max(maxima[m],occupied);
      check(occupied<342);
    }
  }
}
check(projections===63 && cmp(counts,[945,945,0,0]) && cmp(maxima,[133,309,0,0]));
console.log({projections,counts,maxima});
~~~
