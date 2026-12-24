# Exactly which cyclic groups are reconstructed by reflection-symmetrized triple decks

Independently checked research draft, 17 December 2026; priority remains provisional.

For \(A\subseteq\mathbb Z_n\), write \(f=1_A\) and let
\[
 d_A(s,t)=\sum_{x\in\mathbb Z_n}f(x)f(x+s)f(x+t),
 \qquad D_A(s,t)=d_A(s,t)+d_A(-s,-t).
\]
The reflection-symmetrized third deck \(D_A\) deliberately forgets orientation. Let \(R(n)\) be the least deck order that reconstructs *every* subset of \(\mathbb Z_n\) up to translation and inversion, as in Mandereau–Ghisi–Amiot–Andreatta–Agon (2011), §4.2.

**Theorem.** The third deck reconstructs every subset up to these symmetries if and only if
\[
 R(n)\le3
 \quad\Longleftrightarrow\quad
 n\text{ is prime, or }n\in\{1,4,6,8,9,10,12,14,15,16,22,25\}.
 \tag{1}
\]
In particular every composite \(n\ge26\) admits a collision. For each \(n\) not in (1), the proof gives explicit subsets with \(D_A=D_B\) that are neither translates nor reflected translates. This determines the exact third-order threshold, **not** the least sufficient order at every bad \(n\).

## 1. Fourier description

If \(F(k)=\widehat f(k)=\sum_x f(x)e^{-2\pi\mathrm i kx/n}\), then
\[
 \widehat{D_A}(k,l)=2\operatorname{Re}\!\left(F(k)F(l)F(-k-l)\right).
 \tag{2}
\]
Indeed the transform of \(d_A\) is the displayed complex product, by changing variables from \((x,s,t)\) to the three sites; reflection conjugates it since \(f\) is real. This is the known symmetrized bispectrum formula. Equality in (2) at \((0,0)\) gives cardinality; for nonempty sets the tests at \((k,0)\) then give equal \(|F(k)|\). These same tests also show explicitly that the third deck includes the lower-order information. The empty set is recognizable by cardinality.

## 2. Odd primes: a single doubling line fixes orientation and phase

In fact let \(f,g\) be rational-valued functions on \(\mathbb Z_p\) with the same nonzero total mass and equal symmetrized third decks, where a weighted deck uses products of the function values. If either is constant, equality of all Fourier moduli forces both to be the same constant. Otherwise every nonzero Fourier mode is nonzero: a rational polynomial of degree at most \(p-1\) vanishes at a primitive \(p\)-th root only if it is a scalar multiple of \(1+X+\cdots+X^{p-1}\), which would make the function constant.

Write \(F=\widehat f,\ G=\widehat g\) and \(\zeta=e^{-2\pi\mathrm i/p}\). At \((1,1)\) the two complex bispectra have both the same modulus and the same real part. They are either equal or complex conjugate. Replace \(g(x)\) by \(g(-x)\), if necessary, so that
\[
 F(1)^2 F(-2)=G(1)^2G(-2).
\]
For \(k\ne0\), the automorphism \(\sigma_k:\zeta\mapsto\zeta^k\) of \(\mathbb Q(\zeta)\) gives the same complex equality at \((k,k)\), because both functions have rational coefficients. For \(h(k)=G(k)/F(k)\), we have \(|h(k)|=1\) and \(h(-k)=h(k)^{-1}\). The equalities imply \(h(2k)=h(k)^2\) for each \(k\ne0\).

For \(r=\operatorname{ord}_{\mathbb F_p^\times}(2)\), this gives \(h(1)^{2^r-1}=1\). Its order \(m\) is odd. An odd-order root of unity belonging to \(\mathbb Q(\zeta)\) must have order dividing \(p\): if its order is \(m=p^e u\) with \((u,p)=1\) and \(u\) odd, then adjoining a primitive \(m\)-th root to \(\mathbb Q(\zeta)\) would give \(\mathbb Q(\zeta_{\operatorname{lcm}(m,p)})\). Since the extension is already trivial, comparison of cyclotomic degrees gives \(p^{\max(e,1)-1}\varphi(u)=1\), hence \(e\le1,\ u=1\). It follows that \(h(1)=\zeta^j\) for some \(j\). Galois conjugacy then gives \(h(k)=\zeta^{jk}\) for all \(k\ne0\), without needing \(2\) to be a primitive root. The zero modes agree, so inverse Fourier transform gives a translate. Reversing the optional reflection proves the claim. In particular this applies to every subset in odd prime order. For \(p=2\), cardinality alone suffices.

## 3. Two explicit collision mechanisms

**Full fibers and one chiral partial fiber.** Suppose \(n=ab\) with \(a\ge3,\ b\ge6\). Take \(T=\{0,1,3\}\subset\mathbb Z_b\), and set
\[
 A=(1+a\mathbb Z_n)\ \cup\ aT,\qquad
 B=(-1+a\mathbb Z_n)\ \cup\ aT.
 \tag{3}
\]
Here \(a\mathbb Z_n\) is the subgroup of order \(b\); both sets have every point of the displayed nonzero residue fiber, exactly \(aT\) in the zero fiber, and no other points. The special set \(T\) has three distinct cyclic gaps \(1,2,b-3\), so is not a translate of its inverse.

Put \(H=b\mathbb Z_n\) in the frequency group. Off \(H\), the transform of either complete fiber vanishes, and \(F(k)=G(k)=\widehat{1_T}(k\bmod b)\). On \(H\), the partial-fiber contribution is the real number \(|T|\), and moving the complete fiber from residue \(1\) to \(-1\) conjugates the remaining transform. Thus \(G(k)=\overline{F(k)}\) on \(H\). For any zero-sum triple of frequencies, if all three are in \(H\), the two products are conjugate; if all are outside \(H\), they agree outright. Exactly one outside is impossible since \(H\) is a subgroup. If exactly two are outside \(H\), those two frequencies sum to zero modulo \(b\), so their common product is real. Conjugating the third factor then leaves the real part unchanged. This establishes equality in (2).

Any dihedral equivalence between \(A\) and \(B\) must send the unique partial fiber to itself, so its translation term belongs to \(a\mathbb Z_n\). An orientation-preserving map cannot then carry residue \(1\) to \(-1\), as \(a\ge3\). A reflection would require \(T\) to be a translate of its inverse, also impossible.

**Antipodal selectors.** Let \(n=2b\) for odd \(b\ge13\), and identify \(\mathbb Z_n=\mathbb Z_2\times\mathbb Z_b\). For \(C\subset\mathbb Z_b\), take
\[
 S_C=(\{0\}\times C)\,\cup\,(\{1\}\times C^{\mathrm c}).
\]
Its Fourier transform in the even-parity sector is the transform of the constant \(1\), zero except at \(0\) where it is \(b\); the odd sector is \(\widehat{2\,1_C-1}\). In every zero-sum frequency triple the number of odd-parity entries is zero or two. In the first case its complex product is independent of \(C\). In the second it is zero unless the even-parity entry is \((0,0)\), and then it is \(b|\widehat{2\,1_C-1}(k)|^2\). Thus the (even unsymmetrized) third deck of \(S_C\) is determined by the second deck of \(C\). The latter gives \(|C|\) and \(|\widehat{1_C}(k)|\), enough also at \(k=0\).

Now use the homometric pair from Mandereau et al., Theorem 2.10,
\[
 C=\{0,1,2,6,8,11\},\qquad E=\{0,1,6,7,9,11\}.
\]
Their lists of positive integer differences agree with multiplicity (both sorted lists are \(1,1,2,2,3,4,5,5,6,6,7,8,9,10,11\)), so their cyclic second decks agree on reduction modulo \(b\). They are not dihedrally equivalent: \(C\) has three consecutive sites, whereas \(E\) has no three consecutive sites for \(b\ge13\), including across the cyclic seam. A translate or inversion in \(\mathbb Z_2\times\mathbb Z_b\) either preserves the two rows or swaps them; hence equivalence between \(S_C,S_E\) would make \(C\) dihedrally equivalent to \(E\) or \(E^{\mathrm c}\) in \(\mathbb Z_b\). The first is impossible and the second has the wrong size, since both \(C,E\) have six sites and \(b\) is odd. This proves a collision in every such order \(2b\).

## 4. Arithmetic and remaining orders

If \(n\) is odd composite, split \(n=ab\) with \(a\) its smallest prime factor. The first construction applies except for \(9,15,25\). For even \(n=2^s m\) with \(m\) odd, the cases are:
- \(s=1\): the antipodal construction covers \(m\ge13\); \(m=9\) gives \(18=3\cdot6\) in (3). The other possibilities are \(n=2,6,10,14,22\).
- \(s=2\): \(m\ge7\) uses \(a=4,b=m\) in (3); the remaining orders are \(4,12,20\).
- \(s\ge3\): \(m\ge3\) uses \(a=m,b=2^s\), and \(m=1,s\ge5\) uses \(a=4,b=2^{s-2}\), all in (3). The remaining orders are \(8,16\).

The remaining nonprime composite checks are precisely \(4,6,8,9,10,12,14,15,16,20,22,25\). Mandereau et al., Proposition 4.8, gives \(R(20)=4\) and \(R(n)\le3\) for every other order on this list. The code below independently reproduces all of these binary checks, including a direct collision at \(20\). Together with the prime case and the trivial \(n=1\), this proves (1).

## 5. Reproducible finite certificate

The program enumerates every bit mask with at most half the sites, taking the numerically least member of each dihedral orbit. This suffices: for \(f\mapsto1-f\), expanding each threefold product expresses the complement deck using the original deck, cardinality and pair correlations. Thus equal original decks imply equal complement decks, and equivalence of complements implies equivalence of the original sets. Masks with exactly half the sites are all included modulo the dihedral action; no complement quotient is performed.

The key uses \(|A|\), each pair count \(|A\cap(A-j)|\) for \(1\le j\le\lfloor n/2\rfloor\), and a histogram of the sorted three cyclic gaps of each unordered triple. Sorted cyclic gaps characterize a dihedral orbit of three distinct sites because choice of starting site and reversal realize the full permutation group of its three gap positions. For a fixed pattern of distinct offsets the raw symmetrized count is proportional to the histogram entry for that orbit: each subset in the orbit contributes the same number of placements (the stabilizer multiplicity), independent of the ambient set. Repeated offsets are determined by the cardinality and pair counts. Therefore this key is exactly equivalent to equality of the symmetrized third decks. All string keys hold exact small integers, not hashes; a triple class has at most \(2n\) subsets, so the byte histogram is safe at the tested sizes.

Run [the standalone JavaScript verifier](cyclic-reflection-three-deck-verify.js) in Node.js, or run the identical code below. The bit arithmetic is only used for \(n\le25\).

```js
function classify(n) {
  const full=(1<<n)-1, h=n>>1;
  let num=0, coincidences=0, witness=null;
  const seen=new Map();
  function rotate(x,k){return ((x<<k)|(x>>>(n-k)))&full}
  function reverse(x){let y=0;for(let i=0;i<n;++i){y=(y<<1)|(x&1);x>>>=1}return y}
  function popcount(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return ((((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24)}
  function pairkey(x,k){let u=[k];for(let j=1;j<=h;j++)u.push(popcount(x&rotate(x,j)));return String.fromCharCode(...u)}
  function tripkey(x) {
    const s=[],b=new Uint8Array((n+1)*(n+1));for(let j=0;j<n;j++)if((x>>>j)&1)s.push(j);
    for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let k=j+1;k<s.length;k++){
      let u=s[j]-s[i],v=s[k]-s[j],w=n+s[i]-s[k];
      const lo=Math.min(u,v,w),mid=n-lo-Math.max(u,v,w); b[(n+1)*lo+mid]++;
    }
    return String.fromCharCode(...b)
  }
  function visit(x,k){
    const y=reverse(x);for(let r=0;r<n;r++)if(rotate(y,r)<x)return;
    ++num;
    const pk=pairkey(x,k), old=seen.get(pk);
    if(old===undefined){seen.set(pk,x);return}
    ++coincidences;
    const tk=tripkey(x);
    if(typeof old==='number') {
      const t0=tripkey(old); if(t0===tk){witness=[old,x];return}
      seen.set(pk,new Map([[t0,old],[tk,x]]));
    } else {
      const y=old.get(tk);
      if(y!==undefined){witness=[y,x];return}
      old.set(tk,x);
    }
  }
  next: for (let x=0;x<=full;++x) {
    if(witness) break;
    const k=popcount(x);
    if(k>h) continue;
    for(let r=1;r<n;r++) if(rotate(x,r)<x) continue next;
    visit(x,k);
  }
  function points(x){return Array.from({length:n},(_,i)=>i).filter(i=>(x>>>i)&1)}
  return {n,num,coincidences,witness:witness&&witness.map(points)}
}
for (const n of [4,6,8,9,10,12,14,15,16,20,22,25]) {
  const r=classify(n);
  if ((r.witness!==null)!==(n===20)) throw Error("unexpected result at "+n);
  console.log(JSON.stringify(r));
}
```

The positive cases and numbers of qualifying dihedral representatives are respectively
\[
\begin{array}{c|rrrrrrrrrrr}
 n&4&6&8&9&10&12&14&15&16&22&25\\\hline
 \#&4&8&19&23&47&137&410&612&1345&56534&337594 .
\end{array}
\]
For \(20\) the program finds
\(\{0,1,2,3,5,6,8,10,12,15\}\) and
\(\{0,2,3,4,5,7,9,10,13,15\}\).
Both the full bit-mask enumeration and a separate binary-necklace generator reproduced these results.

## 6. Prior work and exact scope

* J. Mandereau, D. Ghisi, E. Amiot, M. Andreatta and C. Agon, [*Discrete phase retrieval in musical structures*](https://doi.org/10.1080/17459737.2011.608820), 2011, §§4.2 and 5, define this reflection-symmetrized reconstruction problem, identify the orientation-choice obstacle in its real Fourier equations, and report the finite table in Proposition 4.8. The proof here determines the complete global sublevel \(R(n)\le3\). Their Lemma 4.6 constructions for the **directed** deck are not dihedral counterexamples: those two sets are related by inversion about the midpoint of the initial interval. Their Theorem 2.10 supplies the ordinary homometric input for our antipodal conversion.
* The directed third-deck classifications by Radcliffe–Scott, Pebody, and [Keleti–Kolountzakis](https://arxiv.org/abs/math/0603415) concern the **complex** triple products. In particular, odd prime powers are on the reconstructible side for those directed binary results, whereas in (1) only the primes and the exceptions \(9,25\) are reconstructible on the odd prime-power family. The sign choice at a single Fourier pair and the rational Galois doubling rigidity address the real-part problem.
* The 2026 [atom-centered structural descriptor paper](https://pubs.aip.org/aip/jcp/article/165/14/144108/3406359/Using-large-language-models-to-probe-the-limits-of) uses exactly the reflection-symmetrized ring decks and gives notable higher-order collisions, citing earlier Collins and Mandereau examples. It does not give the threshold classification (1) in its discussion of ring decks. The recent [cyclic signal sketches](https://arxiv.org/abs/2605.27498) use a different nonlinear invariant and contrast it with the full complex bispectrum. Targeted searches for the dihedral third-deck classification, prime reconstruction from its real part, and all-order classifications did not locate the same result. This is a screened novelty assessment, not an exhaustive priority claim.

See the [all-finite-abelian classification](finite-abelian-reflection-three-deck.md) for the noncyclic cases.

[Domina–Ceriotti (2026), §III.A](https://doi.org/10.1063/5.0354408) study the same reflected data for cyclic groups, with collisions through the seventh deck in selected larger orders, rather than a classification of when order three suffices. The selector lemma is a direct proof in this setting of a known implication: every selector is self-complementary by first-coordinate flip, and [Jan Simon, *Reconstructing Colourings of Finite Groups* (2017), Corollary 3.4](https://publications.rwth-aachen.de/record/698365/files/698365.pdf#page=108) proves that equal second decks then give equal ordinary third decks. The contribution here is its use with the chiral-fiber criterion and the complete third-order classification.

[Edidin–Katz, *The reflection invariant bispectrum*, Theorem 2.6 and Proposition 3.1](https://arxiv.org/abs/2408.09599v4) prove generic reconstruction of real or complex cyclic signals with these invariants. Generic signal recovery does not give the present universal finite-subset classification; their Example 4.5 in particular gives nongeneric real-signal collisions in order five.

See also the [infinite abelian classification](infinite-abelian-reflection-three-deck.md).
