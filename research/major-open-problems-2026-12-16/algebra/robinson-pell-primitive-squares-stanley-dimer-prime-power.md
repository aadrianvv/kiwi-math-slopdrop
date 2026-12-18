# Primitive Pell squares and exact dimer recurrence order at prime-power widths

Proposed proof, not externally refereed. Raphael Robinson asked whether the primitive part of a Pell number can be a square at any further index beyond his examples at 7 and 30; see [R. K. Guy, *Unsolved Problems in Number Theory*, second ed. (1994), A3, printed p. 11](https://djvu.online/file/g74TzX3DZQpfO). We exclude every index \(n\) with \(n/\operatorname{rad}n>\varphi(\operatorname{rad}n)\), in particular every powerful \(n>1\) (each prime divisor occurs at least squared). The result comes from a uniform square gap for a family of cyclotomic polynomials, not from testing terms. We also determine Stanley's exact minimum dimer recurrence order for every \(k\) such that \(k+1\) is a prime power or twice an odd prime power. The Pell and tiling claims use the same primitive parts.

For priority, [Stanley (1985), printed p. 87](https://math.mit.edu/~rstan/pubs/pubfiles/64.pdf#page=7) asked whether his dimer denominator always has simple roots, and reports Lagarias's proof for \(k+1\) an odd prime other than 7. [Guo–Tao (May 2026), Theorems 4 and 6](https://arxiv.org/html/2605.28195v1#S2) refute Stanley's universal assertion at \(k+1\in14\mathbb N\cup30\mathbb N\), construct the order-seven identity used below, and reproduce the odd-prime result. Their §3 questions ask for the complete pattern. We do not claim either the universal refutation or the odd-prime case as new. The new dimer scope is arbitrary prime-power exponents and the \(2p^a\) families, including the exact recurrence-order loss throughout \(2\cdot7^a\). No exact priority for these scopes or the uniform primitive-square bound was found in the checked literature. [Ribenboim (1999), §§2–3](https://publi.math.unideb.hu/paper/1189/download/10_5486_PMD_1999_1987.pdf#page=3) studies square classes of Pell and companion sequences, including the polynomial description of odd-index quotients and the individual square/double-square facts used here. The uniform bound below concerns the primitive parts at arbitrary indices, not just a quotient with prime index.

## 1. An elementary uniform square gap at infinity

Let \(D=2d\ge2\), and suppose \(P(X)=\prod_{i=1}^d(X^2-\lambda_i)\) is an integer polynomial and the \(\lambda_i\) are distinct, nonzero real numbers with \(|\lambda_i|<4\). For integer \(x\ge2\cdot2^{5D/4}\), \(P(x)\) is not a square.

In fact, put \(B(t)=\prod_i(1-\lambda_it)\) and choose its analytic square root \(F(t)=\sum_{j\ge0}a_jt^j\) with \(a_0=1\). Each factor can be square-rooted analytically on a neighborhood of \(|t|\le1/4\), and \(|F|\le 2^{d/2}\) there. Cauchy's estimate gives \(|a_j|\le 2^{d/2}4^j\). Also \(4^ja_j\in\mathbb Z\): expand \((1+(B-1))^{1/2}\), using \(\binom{1/2}{i}=(-1)^{i-1}2^{1-2i}\binom{2i-2}{i-1}/i\) for \(i\ge1\), the last quotient being the Catalan integer; the coefficient of degree \(j\) receives only \(i\le j\). These bounds apply even when some intermediate coefficient is zero.

The polynomial part of \(\sqrt{P(x)}=x^dF(x^{-2})\) at infinity is
\[
 S(x)=x^d\sum_{j=0}^{h}a_j x^{-2j},\qquad h=\lfloor d/2\rfloor.
\]
For integer \(x\), \(S(x)\) has denominator dividing \(4^h\). Write \(\epsilon=4/x^2\le2^{-5d}\). The tail estimate gives
\[
 4^h|\sqrt{P(x)}-S(x)|
 \le \frac{2^{d/2}4^{2h+1}x^{d-2h-2}}{1-\epsilon}<1 .
\]
For odd \(d\), the right side is \(2^{(5/2)d}/(x(1-\epsilon))\le1/(2(1-\epsilon))\). For even \(d\), it is \(4\cdot2^{(5/2)d}/(x^2(1-\epsilon))\le2^{-(5/2)d}/(1-\epsilon)\). In both cases the bound is strict.

The tail is nonzero, a point needed if \(S(x)\) itself is integral. If all \(a_j\) for \(h<j\le d\) vanished, \(B(t)-(\sum_{j\le h}a_jt^j)^2\) would have degree at most \(d\) and vanish to order \(d+1\), impossible since \(B\) has simple roots. Let \(r\) be the first index with \(h<r\le d\) and \(a_r\ne0\). Then \(|a_r|\ge4^{-r}\). The ratio of the sum of the absolute later terms to the absolute \(r\)-th term is at most
\[
 \frac{2^{d/2}4^{2r+1}}{x^2(1-\epsilon)}
 \le \frac{2^{-d/2}}{1-\epsilon}<1.
\]
Thus \(\sqrt{P(x)}\) differs from \(S(x)\) by a nonzero amount smaller than \(4^{-h}\). If \(S(x)\) is integral, no other integer lies that close, and if it is not, its distance to \(\mathbb Z\) is at least \(4^{-h}\). This proves the square gap.

## 2. Robinson's question: every powerful index, and more

Let \(\alpha=1+\sqrt2,\ \beta=1-\sqrt2\), \(U_n=(\alpha^n-\beta^n)/(\alpha-\beta)\) be the Pell sequence, and \(V_n=\alpha^n+\beta^n\) its companion. For \(n>1\) set
\[
 L_n=\prod_{\zeta\ {\rm primitive}\ n{\rm th}}(\alpha-\beta\zeta) .
\]
Pairing inverse roots and using \(\alpha\beta=-1\) shows \(L_n\) is a positive integer; the cyclotomic factorization gives \(U_n=\prod_{d\mid n,\ d>1}L_d\). (In particular \(L_2=2\).) Write \(R=\operatorname{rad}n\), \(m=n/R\). The identity \(\Phi_n(Z)=\Phi_R(Z^m)\) holds: the roots of the right side have exact order \(n\), since each prime \(p\mid R\) must have order exponent exactly \(1+v_p(m)\). By homogeneity, \(L_n\) is \(\Phi_R(A,B)\) for \(A=\alpha^m\), \(B=\beta^m\), where \(\Phi_R\) now means the homogenized polynomial.

For \(R>2\), pair the primitive roots of order \(R\) under inversion. Their factors multiply to
\[
 (A-B\zeta)(A-B\zeta^{-1})=(A+B)^2-AB(2+\zeta+\zeta^{-1}).
\]
Thus \(L_n=P(x)\), \(x=V_m\), where
\[
 P(X)=\prod_{\zeta\ {\rm primitive}\ R{\rm th}\bmod\ {\rm inversion}}
        (X^2-(-1)^m(2+\zeta+\zeta^{-1})).
\]
This polynomial has integer coefficients by Galois symmetry and integrality, degree \(D=\varphi(R)\), and the distinct parameters satisfy \(0<|\lambda_i|<4\): the exceptions \(\zeta=1,-1\) are absent when \(R>2\). If \(m>D\), then
\[
 x=V_m\ \ge\ \alpha^{D+1}-\alpha^{-(D+1)}
   \ >\ 2\alpha^D\ >\ 2\cdot2^{5D/4}.
\]
The middle inequality uses \(\alpha-2=\alpha^{-1}\); the last follows from \(\alpha^4=17+12\sqrt2>32\). Section 1 applies.

If \(R=2\), then \(L_{2^a}=V_{2^{a-1}}\); its 2-adic valuation is exactly one since \(r_j=V_j/2\) satisfies the Pell companion recursion \(r_0=r_1=1,\ r_{j+2}=2r_{j+1}+r_j\), so every \(r_j\) is odd. This excludes all powers of 2 from the square indices, even when \(m=1\). Since every powerful \(n>1\) has \(m\ge R>\varphi(R)\), the promised all-powerful conclusion follows. For a prescribed arbitrary squarefree \(R\) this also leaves only \(n\le R\varphi(R)\) to test (except \(R=2\), already excluded). It is not a solution for all \(n\) with growing radical; e.g. arbitrary squarefree indices remain outside the bound.

## 3. From an odd valuation to the exact dimer order

Set \(n=k+1\), \(\ell=\lfloor k/2\rfloor\), and for \(1\le j\le\ell\) let
\[
 c_j=\cos(j\pi/n)+\sqrt{1+\cos^2(j\pi/n)},\qquad
 D_j=(c_j+c_j^{-1})^2=6+\zeta^j+\zeta^{-j},\quad \zeta=e^{2\pi i/n}.
\]
Let \(d(j)\) be the order of \(\zeta^j\); it is always \(>2\). Write \(b_S=\prod_{j\in S}c_j\) and \(a_S=(-1)^{\ell-|S|}b_S^2/b_{[\ell]}\) for \(S\subseteq[\ell]\).

**Odd-valuation filter.** If \(L_{d(j)}\) has a rational prime divisor \(q\nmid 2n\) of odd valuation, then every multiplicative identity among the \(c_i\) uses \(c_j\) with exponent zero. To see this, first work in \(K_d=\mathbb Q(\zeta_d+\zeta_d^{-1})\), \(d=d(j)\). The norm of \(D_j\) is \(L_d\), because the inverse pairing just used gives \(D_j=(\alpha-\beta\zeta^j)(\alpha-\beta\zeta^{-j})\) and all norm factors correspond to primitive pairs of order \(d\). An odd valuation of that norm supplies a prime of \(K_d\) above \(q\) dividing \(D_j\) to odd order. Extend to \(K=\mathbb Q(\zeta_{2n})\), which is unramified above \(q\) and contains all the cosines involved. At that extended prime the other \(D_i\) are units: equality of the reductions \(\zeta^i+\zeta^{-i}=\zeta^j+\zeta^{-j}\) would force \(\zeta^i=\zeta^{\pm j}\) in residue by the quadratic equation with constant term one. Reduction is injective on the \(n\)-th roots as \(q\nmid n\), and \(i,j\) are different indices strictly between 0 and \(n/2\). The squareclass of \(D_j\) therefore cannot be in the subgroup generated by the other \(D_i\). Elementary multiquadratic Galois theory supplies an automorphism over \(K\) of \(K(\sqrt{D_i}:1\le i\le\ell)\) which changes the sign of \(\sqrt{D_j}\) and fixes all other radicals. It sends \(c_j\) to \(-1/c_j\). Apply it to a proposed product relation, divide by the original and take absolute values. Since \(c_j>1\), its exponent must be zero. This criterion extends the prime-ideal argument used by Guo–Tao for prime width parameters: it only tests odd valuations outside the width parameter, and holds for all \(n\).

We now check those witnesses for the specified families. If \(p\) is odd and \(d=p^a\) or \(d=2p^a\), then \(L_d\) is odd: \(\alpha\equiv\beta\) modulo \(2\) in \(\mathbb Z[\sqrt2]\), they are units, and \(\Phi_{p^a}(1)=p\), \(\Phi_{2p^a}(1)=1\). Also \(p\nmid L_d\). Modulo \(p\), the two homogenized cyclotomic polynomials become \((A-B)^{\varphi(p^a)}\) and \((A+B)^{\varphi(p^a)}\), respectively (the second uses \(\Phi_{2p^a}(Z)=\Phi_{p^a}(-Z)\)). Evaluate at \(\alpha,\beta\); \(\alpha-\beta=2\sqrt2\) and \(\alpha+\beta=2\) are both units modulo odd \(p\). Hence it suffices here that \(L_d\) be nonsquare. For \(a\ge2\) this is §2, because \(d/\operatorname{rad}d=p^{a-1}>\varphi(\operatorname{rad}d)=p-1\). For \(d=p\), \(L_d=U_p\) and Ljunggren's classical result gives nonsquareness except at \(p=7\). For \(d=2p\), \(L_d=U_{2p}/(U_2U_p)=V_p/2\), not a square: the associated Pell sequence has \(V_j=2\square\) only at \(j=1\), the classical fact recorded as [Ribenboim §2.7](https://publi.math.unideb.hu/paper/1189/download/10_5486_PMD_1999_1987.pdf#page=6).

If \(n=2^a\) and \(d=d(j)=2^b>2\), then \(L_d=V_{2^{b-1}}\) has 2-adic valuation one and \(V_{2^{b-1}}/2\) is not a square by the same associated-Pell result; hence there is an odd prime of odd valuation, outside \(2n\). The degenerate \(n=2\) has no \(D_j\) and needs no check. Thus when \(n=p^a\) or \(n=2p^a\) with \(p\) odd, or \(n=2^a\), every index is filtered out except the three \(d(j)=7\) indices when \(p=7\).

In the exceptional core, the three values are \(u=c_{n/7}>v=c_{2n/7}>w=c_{3n/7}>1\). [Guo–Tao identity (4)](https://arxiv.org/html/2605.28195v1#S2.E4) gives \(u=vw\). Among disjoint subsets of these three, this is the only nontrivial product equality (strictly decreasing values exclude singleton coincidences, and all three exceed one). Every equality \(b_S=b_T\) therefore either is trivial or comes from \(n\) divisible by 7 within our families, \(S,T\) agree off the three indices and the core subsets are the singleton \(\{u\}\) and pair \(\{v,w\}\). In particular their cardinalities differ by one, and there are exactly seven distinct core subset products.

For the recurrence conclusion, [Stanley, equations (2)–(5), printed pp. 82–83](https://math.mit.edu/~rstan/pubs/pubfiles/64.pdf#page=2) gives the standard Kasteleyn–Temperley–Fisher expansion. For a varying length \(t\), when \(kt\) is even the count equals
\[
 \prod_{j=1}^\ell
 \frac{c_j^{\,t+1}-(-1/c_j)^{t+1}}{c_j+c_j^{-1}}
 =\sum_{S\subseteq[\ell]}
  \frac{|a_S|}{\prod_j(c_j+c_j^{-1})}\,a_S^t.
\]
All coefficients are positive. If \(k\) is even, this holds at every \(t\). Distinct \(a_S\) are exactly distinct signed bases; equality occurs only for \(b_S=b_T\) with equal parity of cardinality. Thus even the exceptional 7-core never creates a collision for \(n=7^a\). If \(k\) is odd, insert the factor \((1+(-1)^t)/2\) in this expansion to enforce zero at odd \(t\). The bases are then the two signs of each distinct \(|a_S|\), with positive coefficients. The degree of the reduced denominator, or minimum constant-coefficient recurrence order, is the number of distinct bases: multiplying a geometric-series term by \(1-a x\) gives its nonzero residue, unchanged in sign on merging equal \(a\). This holds over \(\mathbb Q\) as well as over \(\mathbb C\) because the counting generating function is rational over \(\mathbb Q\) (or the set of distinct bases of the integer polynomial \(Q_k\) is Galois stable).

Consequently the minimum order is \(2^{\lfloor n/2\rfloor}\) in all the stated families except \(n=2\cdot7^a,\ a\ge1\), where it is exactly
\[
   2\cdot 7\cdot 2^{\ell-3}
   =\frac78\,2^{\lfloor n/2\rfloor}.
\]
In the latter case the upper-bound loss is well beyond an example of a repeated root: every collapse is one of the order-seven copies above, so each fiber has multiplicity one or two. If \(n\) is an odd prime power \(p^a\) with \(p\ne7\), the same separate witnesses make all squareclasses independent; independent sign changes act transitively on the \(2^\ell\) distinct bases, so \(Q_k\) is also irreducible over \(\mathbb Q\), extending Lagarias's odd-prime irreducibility statement. For arbitrary \(n\) the odd-valuation filter remains valid, but we do not assert that the primitive square problem, or all dimer root collisions, is determined by these arguments.
