# One-place semistability precludes strong local–global isogeny counterexamples for abelian surfaces

**Theorem.** Let \(A/K\) be an abelian surface over a number field and \(\ell\) any prime. Suppose that for almost all primes of good reduction, the reduction of \(A\) admits a cyclic \(\ell\)-isogeny over the residue field. If at one place \(v\mid\ell\), the ramification index \(e(v\mid\ell)\) is \(1\) and \(A\) is semistable at \(v\), then \(A[\ell]\) is reducible as a \(G_K\)-module. For \(\ell=2,3\) the local semistability hypothesis is unnecessary. In particular for \(K=\mathbb Q\) *one need only assume semistability at the tested prime*, even at \(\ell=5\). Reducibility is not a claim that there is always a \(K\)-rational cyclic \(\ell\)-isogeny (the weak counterexample question is distinct).

The target is the second, strong-counterexample part of Question 1.1 of [Lombardo–Verzobio, *On the local-global principle for isogenies of abelian surfaces*, Selecta Math. 30 (2024), article 18](https://doi.org/10.1007/s00029-023-00908-0) (preprint [arXiv:2206.15240](https://arxiv.org/abs/2206.15240)). Their Theorem 6.31 treats globally semistable \(A\) over a field with no nontrivial everywhere-finitely-unramified extension, leaving \(\ell=5\). This proof uses only one local representation, and does not assume the global field has no unramified extensions. An independent proof is useful because the last inertia argument in the published proof of Theorem 6.31 appears to go from generation by all conjugate inertia groups at a single prime to generation by a single cyclic group. In general this inference is invalid (e.g. the \(S_3\) splitting field of \(x^3-x-1\) is tamely ramified only at the finite prime \(23\), because the polynomial discriminant is \(-23\), and every inertia group there is cyclic). We do not infer that their theorem is false; their group-theoretic results are crucial to our argument. Targeted searches for a correction or an exact one-place result found no overlap. This does not prove their uniformity Conjecture 2.2 for arbitrary reduction.

## 1. Local eigenvalue profile

Suppose to the contrary that \(V=A[\ell]\) is irreducible. By Chebotarev every element of the residual image \(G\) has an \(\mathbb F_\ell\)-rational eigenvalue (a local cyclic isogeny is equivalent to an invariant line for Frobenius, as in Lombardo–Verzobio Lemma 1.2). Moreover \(G\) preserves a symplectic similitude form of multiplier \(\chi_\ell\), the mod-\(\ell\) cyclotomic character. Here is a direct argument independent of any prime-to-\(\ell\) principal-polarization assumption: take the alternating \(G_K\)-equivariant Weil pairing on \(T_\ell A\) associated with a \(K\)-rational polarization. Its values lie in \(\mathbb Z_\ell(1)\), and it is nondegenerate over \(\mathbb Q_\ell\). Divide by the maximal common power of \(\ell\) in those values to obtain an integral pairing with nonzero reduction. The radical of that reduction is a \(G\)-submodule of the irreducible \(V\), and thus zero. Its multiplier is still \(\chi_\ell\).

Because \(K_v/\mathbb Q_\ell\) is unramified, \(\chi_\ell(I_v)=\mathbb F_\ell^\times\), by total ramification of the local cyclotomic extension. In particular the multiplier of \(G\) is full. Thus \(G\) is a Hasse subgroup of \(\mathrm{GSp}_4(\mathbb F_\ell)\) in the terminology of the cited paper. For \(\ell>7\), put \(G\) inside a maximal Hasse subgroup, which still has full multiplier, and apply their Theorem 5.5 (also Theorem 4.6 and Remark 4.7 with Theorem A.1). In the first two possibilities the group orders are prime to \(\ell\); in the exceptional case the projective order divides \(2^9 3^2 5^2\), and the scalar kernel order divides \(\ell-1\). Hence \(|G|\) is prime to \(\ell\). The cases \(\ell=5,7\) also have prime-to-\(\ell\) order, by the authors' exhaustive small-field data in §3 below. So in all remaining cases the wild inertia image is trivial and the finite tame inertia image is cyclic. Choose a generator \(g\) of this image and set \(d=\chi_\ell(g)\), a primitive element of \(\mathbb F_\ell^\times\).

By Raynaud's tame-weight theorem in its semistable form ([Lombardo–Verzobio, Theorem 6.4 and Remark 6.5](https://doi.org/10.1007/s00029-023-00908-0)), an irreducible \(I_v\)-constituent of dimension \(r\) has eigencharacters given by the conjugates of a level-\(r\) fundamental character with base-\(\ell\) digits in \(\{0,1\}\), since the ramification index is 1. As \(g\) generates the inertia image, a constituent of dimension \(r>1\) has no rational eigenvalue for \(g\); on a dimension-one constituent the eigenvalue is \(1\) or \(d\). The Hasse property supplies at least one rational eigenvalue; since the spectrum of a multiplier-\(d\) similitude is stable with multiplicities under \(\alpha\mapsto d/\alpha\), both \(1\) and \(d\) occur, equally often. Hence the spectrum is one of
\[
       \{1,1,d,d\},\qquad
       \{1,d,\beta,\beta^\ell\}\quad
          (\beta\in\mathbb F_{\ell^2}\setminus\mathbb F_\ell).           \tag{1}
\]
In the second case the level-two digits must be \(0,1\) in some order, because equal digits give a rational character. Hence \(\beta\) is a primitive element of \(\mathbb F_{\ell^2}^\times\) (fundamental character and its conjugate are surjective, and here \(g\) generates the full finite inertia image). In particular \(g\) has order divisible by \(\ell^2-1\). For every \(\ell\ge5\) the rational spectrum in (1) contains 1 but not \(-1\).

## 2. A generator of the multiplier quotient excludes an irreducible image

Here assume \(\ell>7\). By Lombardo–Verzobio Theorem A.1, \(H=G\cap\mathrm{Sp}_4(\mathbb F_\ell)\) acts reducibly on \(V\). It is normal and \(G=H\langle g\rangle\), because the multiplier of \(g\) is primitive. The \(H\)-action is semisimple by the order bound (or by Clifford's theorem for restriction of an irreducible \(G\)-module). Its distinct isotypic components are permuted transitively by \(g\) since \(V\) is irreducible under \(G\). If there are more than one, their number divides 4, so there are two or four. Multiplying by \(-1\) on alternate isotypic components then conjugates \(g\) to \(-g\), contradicting (1). Thus \(V\) is a sum of copies of a single simple \(H\)-module \(W\).

If \(\dim W=1\), then \(H\) acts by scalars and any rational eigenline of \(g\) is invariant under \(G\), impossible. Since \(H\) acts reducibly the only other option is \(\dim W=2\) with multiplicity two. This \(W\) must be absolutely irreducible: otherwise \(\operatorname{End}_H(W)\cong\mathbb F_{\ell^2}\) and \(W\) is one-dimensional over that endomorphism field; every \(h\in H\) acts by a scalar in this field. By the Hasse property and \(V|_H\cong W\oplus W\), each such scalar is in \(\mathbb F_\ell^\times\), contradicting simplicity of the two-dimensional \(W\) over \(\mathbb F_\ell\). The endomorphism-field assertion follows from Schur's lemma, the finite division-ring theorem, and the standard absolute-irreducibility criterion for simple modules over a finite field.

Write \(V=W\otimes U\) where \(\dim U=2\) and \(H\) acts trivially on \(U\). Since \(g\) normalizes \(H\) and preserves the isomorphism class of \(W\), choose \(M\in\mathrm{GL}(W)\) implementing its conjugation automorphism on the \(H\)-action on \(W\). Then \((M^{-1}\otimes I)g\) belongs to the invertible \(H\)-centralizer \(I\otimes\mathrm{GL}(U)\), by absolute irreducibility. Thus \(g=M\otimes N\). If \(N\) has a rational eigenline \(U_0\), then \(W\otimes U_0\) is invariant under \(H\) and \(g\), impossible. Hence \(N\) has a nonrational pair \(\{n,n^\ell\}\). If \(M\) splits, \(M\otimes N\) has no rational eigenvalue. Otherwise \(M\) has a nonrational pair \(\{m,m^\ell\}\). Since \(g\) has a rational eigenvalue we may label the pairs so \(r=mn\) is rational. The spectrum of \(g\) is then
\[
          \{r,r,r\eta,r/\eta\},\qquad \eta=n^\ell/n\ne1,\quad
               \eta^{\ell+1}=1 .
\]
The two additional eigenvalues are rational only if \(\eta=-1\) (the intersection of the norm-one group with \(\mathbb F_\ell^\times\) is \(\{\pm1\}\)). Thus the rational spectrum is either a single repeated value or a repeated opposite pair. Both contradict (1), which has two distinct nonopposite rational values. This finishes the large-prime argument without any use of ramification at other places.

## 3. Small primes and a short replay

At \(\ell=2,3\) the authors' Remark 3.4 explicitly rules out Hasse groups, even without a full multiplier. For \(\ell=5,7\) the authors' [published small-field MAGMA source](https://github.com/DavideLombardoMath/local-global-surfaces/blob/main/HasseSp4.m#L136) enumerates maximal Hasse subgroups by recursive maximal-subgroup descent, discarding reducible groups (all their subgroups are reducible) and stopping descent once a Hasse group is found. Irreducible proper subgroups of \(\mathrm{GSp}_4\) with the Hasse property are therefore contained in the listed maximal groups, up to conjugacy. The surjective multiplier filter cannot discard a maximal group containing a full-multiplier subgroup. The [output lines 187–225 and 270–303](https://github.com/DavideLombardoMath/local-global-surfaces/blob/main/HasseSubgroupsSp4-100.out#L187) give the unique maximal full-multiplier representatives for 5 and 7, respectively. We use this prior exhaustiveness, not an independent maximal-subgroup classification.

The orders are 128 and 216, respectively; neither is divisible by the corresponding \(\ell^2-1=24,48\), ruling out the nonrational profile in (1). Neither group contains a matrix with rational profile \(\{1,1,d,d\}\) which is a possible **semisimple** inertia generator, for either primitive \(d\), as the standalone replay below shows. Their orders are prime to their field characteristics so semisimplicity indeed applies. It is enough to check \(\operatorname{rank}(g-I)=\operatorname{rank}(g-dI)=2\); two distinct two-dimensional eigenspaces already exhaust the dimension. The replay generates precisely the finite group from the published matrices and checks every element. No symplectic basis or multiplier convention enters the test. Output: \(\ell=5\), 128 elements, 0 matches; \(\ell=7\), 216 elements, 0 matches. This proves the exceptional-prime conclusion, under the same one-place semistability assumption.

```js
const data = [
  [5, [[1,0,0,0,0,4,0,0,0,4,1,0,0,0,0,4],[0,4,0,0,0,0,0,1,3,0,0,3,0,1,3,0],[1,0,0,0,0,3,0,0,0,0,3,0,0,0,0,4],[1,0,0,0,0,4,0,0,0,0,4,0,0,0,0,1],[2,0,0,0,0,3,0,0,0,3,2,0,0,0,0,3],[0,0,0,1,0,3,4,0,0,0,2,0,4,0,0,0],[4,0,0,0,0,4,0,0,0,0,4,0,0,0,0,4]], [2,3], 128],
  [7, [[6,1,3,4,3,1,3,2,6,5,3,6,2,0,6,4],[2,6,3,6,3,3,4,5,5,3,6,5,0,3,1,3],[4,0,0,0,0,4,0,0,0,0,4,0,0,0,0,4],[6,0,0,0,0,6,0,0,0,0,6,0,0,0,0,6],[4,0,0,3,2,0,2,5,1,3,2,6,0,2,3,2],[2,5,4,4,0,3,5,4,0,3,3,2,0,0,0,4]], [3,5], 216]
];
const I=[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1];
for (const [p,gens,roots,expected] of data) {
  function product(a,b) {
    return Array.from({length:16},(_,i)=>{
      let r=i>>2,c=i&3,s=0;
      for(let k=0;k<4;k++) s+=a[4*r+k]*b[4*k+c];
      return s%p;
    });
  }
  function rank(a) {
    a=a.slice(); let r=0;
    for(let c=0;c<4;c++) {
      let j=r; while(j<4 && !a[4*j+c]) j++;
      if(j===4) continue;
      for(let t=0;t<4;t++) [a[4*j+t],a[4*r+t]]=[a[4*r+t],a[4*j+t]];
      for(let i=r+1;i<4;i++) {
        let pivot=a[4*r+c], v=a[4*i+c];
        for(let t=0;t<4;t++) a[4*i+t]=(p*p+pivot*a[4*i+t]-v*a[4*r+t])%p;
      }
      r++;
    }
    return r;
  }
  const all=[I], seen=new Set([I.join("")]);
  for(let i=0;i<all.length;i++) for(const b of gens) {
    const c=product(all[i],b), key=c.join("");
    if(!seen.has(key)) { seen.add(key); all.push(c); }
  }
  let matches=0;
  for(const a of all) {
    if(rank(a.map((x,i)=>(p+x-I[i])%p))!==2) continue;
    for(const d of roots)
      if(rank(a.map((x,i)=>(p+x-d*I[i])%p))===2) matches++;
  }
  if(all.length!==expected || matches!==0) throw Error("failed certificate");
  console.log(p, all.length, matches);
}
```
