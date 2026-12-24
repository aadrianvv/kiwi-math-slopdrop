# When signed doubling costs nothing in a finite abelian group

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

Let \(G\) be a finite abelian group of order \(n\) and exponent \(M\), and \(1\le m\le n\). Write \(\rho(G,m,2)\) for the smallest size of \(A+A\) among \(m\)-subsets of \(G\), and \(\rho_\pm(G,m,2)\) for the smallest size of the signed two-fold sumset of such an \(A\). The latter allows \(2a,-2a,a+b,-a-b,a-b\), with distinct \(a,b\) in the last three forms. Put
\[
 c_d=\lceil m/d\rceil,\qquad f_d=(2c_d-1)d,\qquad
 E_d=\gcd(M,n/d),\qquad u=\min_{d\mid n} f_d .
\]
Then, for every finite abelian \(G\),
\[
 \boxed{\quad \rho_\pm(G,m,2)=\rho(G,m,2)
 \quad\Longleftrightarrow\quad
 \exists d\mid n:\ f_d=u\ \text{and}\ c_d\le E_d .\quad}
 \tag{1}
\]
Equivalently, the two minima agree exactly when the explicit Bajnok–Matzke upper bound \(u_\pm(G,m,2)\) equals the ordinary minimum. This proves the \(h=2\) case of [Bajnok–Matzke Conjecture 9 (2014 preprint, published 2016), p. 5](https://arxiv.org/pdf/1412.1609#page=5), restated as [Bajnok Conjecture 12, p. 8](https://arxiv.org/pdf/1512.03038v2#page=8), in every elementary rank and gives the equality classification for arbitrary finite abelian groups. Rank two was established by Bajnok–Matzke Theorem 10, and the remaining-rank scope is stated again in [Bajnok’s later Conjecture 17, p. 7](https://arxiv.org/pdf/2211.01893#page=7). The exact value of \(\rho_\pm\) when it is strictly greater than \(\rho\) is not claimed, and neither is the \(h>2\) part of their conjecture. As a corollary, their one-quarter question holds for all finite abelian \(p\)-groups, with an exact exceptional count in the elementary case.

## 1. Reduction to a symmetric critical quotient

The ordinary minimum is \(u\) by the Kneser-based formula of [Eliahou–Kervaire–Plagne](https://doi.org/10.1016/S0022-314X(03)00060-X) for two summands and its diagonal higher-order version due to Plagne, quoted as Theorem 1 in the [Bajnok survey, p. 3](https://arxiv.org/pdf/1512.03038v2#page=3). Let \(A\) attain \(\rho_\pm\) and let \(U=A\cup(-A)\). All nonzero sums in \(U+U\) are valid signed two-fold sums: choosing opposite signs of the same underlying element would give only zero. Conversely zero is valid exactly when \(A\cap(-A)\neq\varnothing\), allowing a repeated element of order at most two. Thus \(2_\pm A=2U\) if the intersection is nonempty, and \(2_\pm A=(2U)\setminus\{0\}\) otherwise.

Assume \(|2_\pm A|=u\). For \(m=1\), the criterion holds with \(d=1\), so suppose \(m\ge2\). Take \(H=\operatorname{Stab}(2U)\), \(d=|H|\), \(Q=G/H\), and \(C\) the image of \(U\), so that \(2C\) is aperiodic and \(|2U|=d|2C|\). If \(A\cap(-A)=\varnothing\), Kneser's theorem gives
\[
 u+1=|2U|\ge d(2\lceil 2m/d\rceil-1),\qquad
 u\le d(2\lceil m/d\rceil-1).
\]
The ceilings must agree, since a strict difference costs at least \(2d>1\). Equal ceilings imply \(2m\le d\): if their common value is \(k\ge2\), then \(2m/d>2(k-1)\ge k\), impossible. Now \(u\le d\), \(u+1\) is a positive multiple of \(d\), and \(d\ge2m\ge4\), so \(u+1=d\). Since \(u\le f_1=2m-1\), we get \(d=2m\). But then \(m\mid n\) and \(u\le f_m=m<2m-1\), a contradiction.

Therefore \(2_\pm A=2U\). Since \(|C|\ge c_d\), Kneser's theorem yields
\[
 u=d|2C|\ge d(2|C|-1)\ge f_d\ge u.
\]
All inequalities are equalities, hence \(f_d=u\), \(|C|=c_d\) and \(|2C|=2c_d-1\). Moreover \(C=-C\) and \(2C\) is aperiodic.

## 2. The critical symmetric quotient is a progression at the minimum

Set \(c=|C|\); if \(c=1\), \(c\le E_d\) is automatic. Choose \(z\in C\) and put \(D=\langle C-C\rangle\), \(B=C-z\subset D\). Thus \(B-B\) generates \(D\), and \(B\) is invariant under the affine reflection \(b\mapsto -2z-b\), which acts within \(D\) since \(-2z\in C-C\). The set \(B+B\) is aperiodic and has size \(2c-1\).

Apply [Kemperman's structure theorem in Lev's formulation, Theorem C and the paragraph following it, pp. 6–7](https://arxiv.org/pdf/math/0508179v2#page=6) (or Lev's Theorem 2 on p. 8). Either \((B,B)\) is elementary, or for a nontrivial proper subgroup \(K<D\) there is a decomposition of each copy into whole \(K\)-cosets and one nonempty part in one \(K\)-coset, with the sum of the two designated cosets uniquely represented in the quotient pair. In the second case \(B\) cannot be \(K\)-periodic, since then \(B+B\) would be periodic. Its unique partially occupied coset is therefore the designated coset for both copies; denote its image by \(b_0\). Reflection preserves this coset, so its centre parameter in \(D/K\) is \(2b_0\), and every quotient element \(b\) of \(B\) has a partner \(2b_0-b\) there. There are at least two occupied quotient cosets since \(B-B\) generates \(D\) and \(K\) is proper. This contradicts the asserted uniqueness at \(2b_0\).

For the elementary types, type I is impossible for \(c>1\), and type III gives a whole nontrivial subgroup coset as \(B+B\), contrary to aperiodicity. Type IV would give a subgroup of order \(2c\) in \(D\), hence \(2cd\mid n\); but then \(cd\mid n\) and \(cd\ge m\), so \(f_{cd}=cd<(2c-1)d=u\), impossible. The remaining type II is an arithmetic progression with distinct terms. Its step has order at least \(c\) in \(G/H\); that order divides both \(M\) and \(n/d\). Consequently \(c_d\le E_d\). This proves necessity in (1).

## 3. Sufficiency and comparison to the printed upper bound

Write \(G\cong \prod_{i=1}^r\mathbf Z/n_i\mathbf Z\), \(n_i\mid n_{i+1}\), so \(M=n_r\) (the trivial group is immediate). For a given \(d\mid n\), the largest attainable quotient exponent at an order-\(d\) subgroup is \(E_d\). Indeed for each prime \(p\) allocate the \(v_p(d)\) subgroup factors among the first \(r-1\) cyclic factors before allocating any remainder to the last one. This puts
\[
 \max\{0,v_p(d)-(v_p(n)-v_p(M))\}
\]
powers of \(p\) in the last subgroup factor, and maximizes the order of its cyclic quotient to \(p^{\min(v_p(M),v_p(n/d))}\). These allocations combine across primes into divisors \(d_i\mid n_i\) with \(\prod_i d_i=d\) and \(M/d_r=E_d\); no quotient exponent can exceed \(E_d\) by Lagrange's theorem. Thus \(c_d\le E_d\) is exactly the condition \(dM\ge d_r m\) in the [Bajnok–Matzke Theorem 5 upper bound](https://arxiv.org/pdf/1412.1608#page=8). That bound proves sufficiency when \(f_d=u\). This also proves the claimed equivalent criterion in terms of \(u_\pm\).

Alternatively, sufficiency for \(h=2\) has a direct centred-progression proof. Choose a quotient whose exponent is \(E=E_d\), and let \(c=c_d\le E\). If \(E\) is even, then \(E\ge2c\): otherwise \(dE\mid n\), \(dE\ge m\), and \(E\le2c-2\) would give \(f_{dE}=dE<f_d\). Hence if \(c\) is even, the doubled quotient has an element \(g\) of order at least \(c\): its exponent is \(E/\gcd(E,2)\). Choose progression starting point \(a\) with \(2a=-(c-1)g\), possible since \(g\) is a double. For odd \(c\), just take \(a=-(c-1)g/2\) with an arbitrary step of order \(E\), interpreting \((c-1)/2\) as an integer. The resulting \(c\)-term progression is symmetric and doubles to at most \(2c-1\) quotient elements. Its full inverse image has size \(cd\ge m\); any \(m\)-subset has signed double set contained in that inverse image's ordinary double set. This gives \(\rho_\pm\le f_d=u\).

## 4. Sharp exceptional count for elementary \(p\)-groups

For odd \(p\), take \(G=(\mathbf Z/p\mathbf Z)^r\). The Bajnok–Matzke Propositions 11–13 identify the condition \(u_\pm=u\) with the sufficient condition in their Theorem 8: choose \(k\) largest with \(p^k\le 2m-1\), then \(q\) largest with \((2q+1)p^k\le 2m-1\); equality holds if and only if \(m\le(q+1)p^k\). Our necessity result makes that equivalence an actual criterion for the signed minimum. If \(k=r\), equality is automatic. If \(0\le k<r\), then \(0\le q\le(p-3)/2\), and in each such range precisely \((p^k-1)/2\) values of \(m\) exceed \((q+1)p^k\) before \((2q+3)p^k\le2m-1\). Consequently the exact number of disagreements is
\[
 \sum_{k=0}^{r-1}\frac{p-1}{2}\frac{p^k-1}{2}
   =\frac{p^r-1-r(p-1)}4.
\]
This recovers the prior rank-two count. For any other abelian group of order \(p^r\), increasing the exponent from \(p\) can only increase the \(E_d\) and therefore cannot increase the exceptional count. For a \(2\)-group, the least power of two at least \(m\) is an ordinary minimizing divisor \(d\ge m\) (every smaller power of two gives \(f_d>d_{\min}\)), hence \(c_d=1\) and there are no disagreements, as also known from Bajnok–Matzke. This proves the \(p\)-group case of [Bajnok Conjecture 13, p. 8](https://arxiv.org/pdf/1512.03038v2#page=8); the proportion approaches \(1/4\) along elementary groups of fixed odd characteristic and growing rank. The mixed-prime counting assertion is not claimed.

**Priority.** The general signed-set identity used in §1 for nonasymmetric inputs appears in [Mistri–Prajapati, Lemma 2.8](https://arxiv.org/pdf/2605.03483#page=6); their field results do not give the equality criterion. The ingredients are the exact ordinary minimum, the original upper-bound family and Kemperman's theorem, all credited above. Bajnok–Matzke prove equality where those upper and lower bounds coincide, and prove the reverse for elementary rank two. The new part is the converse for every finite abelian group and its all-rank elementary exceptional count. Targeted searches for the original conjecture, its converse and signed doubling in arbitrary elementary rank located no exact prior beyond the stated rank-two and sufficient cases; that search does not certify novelty.
