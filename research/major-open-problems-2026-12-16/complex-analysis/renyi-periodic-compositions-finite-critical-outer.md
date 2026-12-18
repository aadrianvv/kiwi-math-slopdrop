# Periodic compositions: Gross's finite-critical conjecture and the finite-order outer case

Research manuscript. Independently checked internally; not externally refereed. Full answer to Gross's 1968 finite-critical conjecture and two scoped classifications for the older Rényi question. No claim for arbitrary pairs of entire factors.

## 1. Statements and primary comparison

**Theorem 1.** Let \(f,g\) be nonconstant entire functions, assume \(f\) has finite order and \(f'\) has finitely many zeros, and let \(T\ne0\) be a period of \(F=f\circ g\). Then either \(g\) is periodic, or necessarily
\[
f(w)=a+B e^{\alpha w},\qquad B\alpha\ne0,\qquad
g(z+T)=g(z)+\frac{2\pi i k}{\alpha}
\]
for an integer \(k\ne0\). Conversely, a periodic \(g\) makes the composite periodic, and the second alternative makes \(T\) a period. In the first alternative \(g\) need not have period \(T\).

**Theorem 2 (growth-free regular-image case).** Let \(g\) be nonconstant entire and \(f\) nonconstant meromorphic on the plane, with local degree one at every point of \(g(\mathbb C)\). If \(f\circ g\) has period \(T\ne0\), then \(g\) is periodic, or \(g(z+T)-g(z)\) is a nonzero constant and a period of \(f\). The conclusion in the regular-image case only requires that the two differences \(g(z+T)-g(z)\) and \(g(z+2T)-g(z)\) have no zeros when \(g\) is not periodic.

[Alfréd and Catherine Rényi (1965), primary collected-paper scan](https://lib.ysu.am/disciplines_bk/0d01f77d87e64b58dd7286adf86caa97.pdf#page=326), [journal DOI](https://doi.org/10.1007/BF02806397), began the problem. [Eremenko's exact formulation, p. 1](https://www.math.purdue.edu/~eremenko/dvi/periodic.pdf#page=1), lists periodic, matching additive shift, and two quadratic alternatives, and reports the unpublished announced Gaida proof and the lost Gleizer real-case proof. We give the exact periodic/additive alternatives in the two scoped cases above; Theorem 1 also forces the exact outer shape. The polynomial-outer subcase is classical.

**Theorem 3 (Gross's 1968 conjecture, strengthened).** Let \(f,g\) be nonconstant entire and let \(T\ne0\) be a period of \(F=f\circ g\). Suppose that for each \(a\) there are only finitely many \(w\) such that \(f(w)=a\) and \(f'(w)=0\), and for each \(z\) there are infinitely many \(n\ge0\) such that \(g'(z+nT)\ne0\). Then \(g\) is periodic, or \(g(z+T)-g(z)\) is a nonzero constant and a period of \(f\). In the latter case \(F'\), \(g'\), and \(f'\) never vanish. In particular this applies when both derivatives have finitely many zeros, with no growth hypotheses on either function.

**Gross's exact target.** [Gross (1968), Theorem 4, p. 1267, and the conjecture on p. 1268](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D882BF07E5E1DBEF3D6C20AFB4CD477D/S0008414X00052615a.pdf/on_the_periodicity_of_compositions_of_entire_functions_ii.pdf#page=3) assumes \(F\) has period 1 and both \(f'\) and \(g'\) have at most finitely many zeros, together with a class restriction \(\mathcal F\) on \(g\): for some positive integer \(n_0\), the intersections \(\{g(z+in_0)=g(z)\}\cap\{g(z)=a\}\) are finite for every \(a\in\mathbb C\) and \(i=1,2\). The conclusion is \(g(z)=(az+b)P_2(z)+P_1(z)\) with \(P_1,P_2\) having a common integral period and \(P_2\) zero-free. On the next page he conjectures that the conclusion holds without \(g\in\mathcal F\). Theorem 3 proves it: the additive alternative has \(P_2=1\) and \(P_1\) 1-periodic. In the periodic alternative, any period of \(g\) is a period of the nonconstant entire \(F\) as is 1. These periods are commensurate (a nonconstant entire function has a discrete period group and cannot be doubly periodic), so \(g\) has an integral period and again we can take \(P_2=1\).

**The additive branch cannot be dropped.** [Theorems 1–2 of the same 1968 paper, pp. 1265–1266](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D882BF07E5E1DBEF3D6C20AFB4CD477D/S0008414X00052615a.pdf/on_the_periodicity_of_compositions_of_entire_functions_ii.pdf#page=2) print the stronger restricted conclusion “periodic or linear” when \(f'\) is zero-free and \(g'\) has finitely many zeros. The additive case rules that wording out: let
\[
 f(w)=e^{2\pi i w},\qquad
 g(z)=z+\sum_{j\ge1}\frac{e^{2\pi i jz}}{2\pi i j\,j!}.
\]
The series and its derivative converge locally uniformly; \(g'=e^{e^{2\pi i z}}\) is zero-free, \(g(z+1)=g(z)+1\), and \(f\circ g\) has period 1. Any period \(p\) of \(g\) must be one of \(g'\); equality of its exponentials forces \((e^{2\pi i p}-1)e^{2\pi iz}\) to be a constant in \(2\pi i\mathbb Z\), hence \(p\in\mathbb Z\). No nonzero integer is a period of \(g\). Thus \(g\) is neither periodic nor linear. This is within the additive-periodic form of Gross's 1966 introduction and within the actual conclusion of his 1968 Theorem 4, not a counterexample to his p. 1268 conjecture.

**Other prior and scope.** [Gross (1966), Lemmas 1–2 and Theorem 4, pp. 725–727](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/155E5DCCBE2F5D59D4A64A81F736C940/S0008414X00040682a.pdf/on-the-periodicity-of-compositions-of-entire-functions.pdf#page=3) obtains zero-free differences in the regular nonperiodic case and a broader form (3) for \(g\); his Theorems 8–9 concern finite lower order of the *composite*. [Urabe (1978), §2 equations (2)–(7), and §5, pp. 117–118](https://projecteuclid.org/journals/journal-of-mathematics-of-kyoto-university/volume-18/issue-1/Uniqueness-of-the-factorization-under-composition-of-certain-entire-functions/10.1215/kjm/1250522632.pdf#page=23) already uses the same Picard ratio and both case eliminations for zero-free differences in the derivative/self-composition setting. Theorem 2 is recorded as a reusable variant of that argument, not a separate new result. [Bado (2026)](https://doi.org/10.14419/fqvz8389) proves matching periodic/translation alternatives assuming the period descends through \(g\) to a conformal automorphism of its image; no descent is assumed here. Gross–Yang (1972), [DOI 10.1007/BF02843792](https://doi.org/10.1007/BF02843792), was located by its summary, not checked in full. Focused searches did not locate the finite-critical one-sided theorem or the removal of Gross's \(\mathcal F\) restriction above. The unrestricted Rényi conjecture is not claimed.

## 2. Escaping translated branches

Assume \(g\) is not periodic and write \(g_n(z)=g(z+nT)\), \(n\in\mathbb Z\). They are distinct entire functions satisfying \(f\circ g_n=F\). Fix \(w\in\mathbb C\) and \(z_*\) with \(F(z_*)=f(w)\). At most \(\deg_w f\) of these branches can take the value \(w\) at \(z_*\): choose a local coordinate \(\psi\) at \(w\) with \(f-f(w)=\psi^{\deg_w f}\). Two local roots of \(F-f(w)\) with the same leading root of unity agree, since distinct holomorphic roots differ by a constant root of unity on a punctured disk; equality of germs would give equality of translates. In the meromorphic setting one can apply a local target coordinate if \(f(w)=\infty\).

For a fixed \(z\), the values \(g_n(z)\) lie in the discrete set \(f^{-1}(F(z))\) and each finite value is hit only finitely often. Thus \(g_n(z)\to\infty\) as \(n\to+\infty\). Fix a bounded disk \(D\). For each of any three prescribed finite values \(w_i\), the points \(z\in\overline D\) with \(F(z)=f(w_i)\) are finite in number. The germ count shows \(g_n\) omits all three \(w_i\) on \(D\) for all large \(n\). Montel's theorem for meromorphic maps omitting three values and the pointwise escape imply
\[
g_n\longrightarrow\infty \quad\text{locally uniformly in the spherical metric.}\tag{1}
\]
In particular, on each compact set the minimum modulus tends to infinity. A polynomial \(f\) is already excluded by the pointwise escape in its finite fibers.

## 3. A Stokes chamber forces an omitted value

By Cauchy's derivative estimate \(f'\) has finite order, and Hadamard factorization gives \(f'(w)=P(w)e^{Q(w)}\) with \(P\) a nonzero polynomial and \(Q\) a polynomial. Since \(f\) is not polynomial, \(d=\deg Q\ge1\). Put \(\beta=(\deg P-d+1)/d\). Fix \(0<\delta<\pi/4\).

Use the branch of argument in \((0,2\pi)\) and consider \(\delta\le\arg\zeta\le2\pi-\delta\) at large modulus. The \(d\) inverse branches \(w_j(\zeta)\) of \(Q\) are analytic there (in the larger cut wedge with angles \(\delta/2,2\pi-\delta/2\)). Indeed, the equation in \(u=\zeta^{-1/d}\) and \(v=uw\) has \(d\) distinct simple roots \(v=c_j\ne0\) at \(u=0\). Thus \(w_j(\zeta)=c_j\zeta^{1/d}(1+O(|\zeta|^{-1/d}))\), with a convergent expansion in \(u\). Define
\[
A_j(\zeta)=P(w_j(\zeta))/Q'(w_j(\zeta)).
\]
The same expansion gives \(A_j(\zeta)=C_j\zeta^\beta(1+O(|\zeta|^{-1/d}))\), \(C_j\ne0\), and \(A'_j(\zeta)=O(|\zeta|^{\beta-1})\). All estimates are uniform on the closed wedge.

The horizontal ray \(\zeta-s\), \(s\ge0\), stays in those angles, and \(|\zeta-s|\ge c_\delta(|\zeta|+s)\); for \(|\zeta|\) sufficiently large it stays in the domain of the inverse branches. By integrating the derivative \(e^\zeta A_j(\zeta)\),
\[
 f(w_j(\zeta))-a_j=e^\zeta\int_0^\infty e^{-s}A_j(\zeta-s)\,ds
                 =e^\zeta A_j(\zeta)(1+O_\delta(|\zeta|^{-1})).\tag{2}
\]
Here \(a_j=\lim_{r\to\infty} f(w_j(-r))\), which exists by exponential decay of the derivative. For each fixed \(\zeta\), the limit at the left end of its horizontal line is the same: compare with the negative real axis along a vertical segment of fixed length as the real part tends to \(-\infty\). To see the uniform relative error, apply the derivative bound along this horizontal ray, divide by \(|A_j(\zeta)|\gtrsim|\zeta|^\beta\), and use \(\int_0^\infty e^{-s}s(1+s)^{|\beta-1|}\,ds<\infty\). In particular \(f(w_j(\zeta))\ne a_j\) throughout the stated closed wedge for \(|\zeta|\) sufficiently large.

On the complementary cone \(|\arg\zeta|\le\delta\) take the inverse branches there instead. Integrating radially from a fixed large radius to \(r=|\zeta|\) and integrating by parts gives
\[
 f(w_j(\zeta))=e^\zeta A_j(\zeta)(1+O_\delta(r^{-1})).
\]
Indeed the lower endpoint and primitive at that endpoint are bounded uniformly in the angle. In the derivative remainder the first part up to \(r/2\) is bounded by a polynomial in \(r\) times \(e^{(r/2)\cos(\arg\zeta)}\), and the part from \(r/2\) to \(r\) is \(O_\delta(r^{\beta-1}e^{r\cos(\arg\zeta)})\). This proves \(|f(w)|\to\infty\) uniformly on this positive-\(Q\) cone at large \(|w|\).

Consequently, any set on which \(f\) is bounded, once restricted to large \(|w|\), lies in the union of the \(d\) disjoint chambers \(w_j(\{\delta\le\arg\zeta\le2\pi-\delta,\ |\zeta|>R\})\). They lie in mutually separated fixed angular sectors at infinity, each of opening less than \(2\pi\). In fact the leading terms \(c_j\zeta^{1/d}\) range over arcs of opening \((2\pi-2\delta)/d\) whose gaps are \(2\delta/d\), and the uniform relative error allows enlargement of each by \(\delta/(2d)\) on both sides. On any closed disk containing \(z_0,z_0+T\), (1), boundedness of \(f(g_n(z))=F(z)\), and connectedness put \(g_n\) in a single chamber for all large \(n\). Since \(g_n(z_0+T)=g_{n+1}(z_0)\), this chamber index is fixed for all sufficiently large \(n\). Larger disks give the same eventual index. Formula (2) now shows \(F(z)\ne a_j\) at every \(z\) by taking \(n\) sufficiently large for a disk containing \(z\). Write \(a=a_j\).

## 4. The omitted value finishes the rigidity

By Picard, \(g\) omits at most one point. Since \(F\ne a\) everywhere, \(f-a\) has either no zero or a single distinct zero \(b\) omitted by \(g\). By finite-order Hadamard factorization,
\[
 f(w)-a=(w-b)^m e^{Q_1(w)}\tag{3}
\]
with \(m\ge0\) and \(Q_1\) a nonconstant polynomial (otherwise \(f\) is polynomial). When \(m=0\) the choice of \(b\) is immaterial.

We use [Urabe (1978), Theorem 2 and its proof, pp. 100–103](https://projecteuclid.org/journals/journal-of-mathematics-of-kyoto-university/volume-18/issue-1/Uniqueness-of-the-factorization-under-composition-of-certain-entire-functions/10.1215/kjm/1250522632.pdf#page=6), also restated as [Urabe (1986), Theorem B, p. 179](https://scispace.com/pdf/on-factorization-of-certain-entire-and-meromorphic-functions-2bwr9celyz.pdf#page=3): if a nonconstant entire \(V\) has \(V(z+T)-V(z)=C\ne0\) and factors \(V=W\circ h\) into two nonlinear entire factors, then \(h(z+T)-h(z)=B\) is a nonzero constant. This last conclusion already holds when \(h\) is affine. Whenever it holds, open mapping gives \(W(s+B)-W(s)=C\) identically.

If \(m=0\), take \(V=Q_1\circ g\). Since \(e^V=F-a\) is periodic, \(V(z+T)-V(z)=2\pi i k\) for a constant integer \(k\). It is not zero: by (1) and polynomial growth at infinity, \(|V(z+nT)|\to\infty\). If \(Q_1\) were nonlinear, the cited theorem (or affinity of \(g\)) gives a nonzero constant increment of \(g\), and then a nonzero constant increment of \(Q_1\), impossible for a polynomial of degree at least two. Thus \(Q_1(w)=\alpha w+\gamma\) and (3) gives the stated exact form, with \(B=e^\gamma\).

If \(m>0\), write \(g=b+e^h\) for an entire \(h\). Along the infinite connected chain of segments \([z_0+nT,z_0+(n+1)T]\) for large \(n\), the values of \(g-b\) stay in a single fixed angular sector of opening less than \(2\pi\): use the chamber of §3, and slightly enlarge its angular sector to allow translation by \(-b\) at large radius. There \(h=\log_{\rm sector}(g-b)+2\pi i\ell\) with one fixed integer \(\ell\) on the chain. In particular \(h(z_0+nT)=O(1+\log|g_n(z_0)|)\). Now
\[
 V(z)=m h(z)+Q_1(g(z))=W(h(z)),\qquad W(s)=m s+Q_1(b+e^s)
\]
satisfies \(e^V=F-a\) and again \(V(z+T)-V(z)=2\pi i k\ne0\), because at \(z_0+nT\) the polynomial dominates the logarithmic term. The entire \(W\) is nonlinear; the theorem (or affinity of \(h\)) gives \(h(z+T)-h(z)=B\ne0\). It follows that \(W(s+B)-W(s)=2\pi i k\). Taking \(s\) real to \(-\infty\) yields \(mB=2\pi i k\), whence \(g(z+mT)=g(z)\), a contradiction. This completes Theorem 1.

## 5. Growth-free regular-image argument (after Gross and Urabe)

Under the hypotheses of Theorem 2, assume \(g\) is not periodic. If \(g(z+nT)=g(z)\) at any \(z\) for any nonzero integer \(n\), local univalence of \(f\) at that value makes the two germs equal because their composites coincide; by identity this gives periodicity of \(g\). In particular, \(d(z)=g(z+T)-g(z)\) and \(d(z+T)+d(z)\) have no zeros. The ratio \(d(z+T)/d(z)\) is entire and omits \(0,-1\), hence is a constant \(\lambda\ne0,-1\).

If \(\lambda\ne1\), for all integers \(n\) we have \(g(z+nT)=g(z)+d(z)(\lambda^n-1)/(\lambda-1)\). If \(\lambda\) is a root of unity, this gives a period of \(g\). Otherwise for fixed \(z\) these are distinct and have a finite accumulation point (take one sign of \(n\) when \(|\lambda|\ne1\); when \(|\lambda|=1\) they lie on a compact circle). They cannot all belong to the discrete fiber \(f^{-1}(F(z))\), even if \(F(z)=\infty\). Thus \(\lambda=1\) and \(g(z+nT)=g(z)+n\,d(z)\) with \(d\) periodic of period \(T\).

Suppose \(d\) is nonconstant and choose \(z_0\) with \(d'(z_0)\ne0\). The analytic implicit function theorem at \((z_0,0)\) in
\[
 d(w)-d(z_0)+\varepsilon(g(w)-g(z_0)-d(z_0))=0
\]
gives \(w(\varepsilon)=z_0+\varepsilon d(z_0)/d'(z_0)+O(\varepsilon^2)\). At \(\varepsilon=1/n\), this gives \(g(w(1/n)+nT)=g(z_0+(n+1)T)\), so \(F(w(1/n))=F(z_0)\). These points approach \(z_0\) while differing from it, contradicting discreteness of the meromorphic fiber. Hence \(d=K\ne0\) is constant, and \(f(s+K)=f(s)\) on the open image of \(g\), therefore on the plane.

## 6. No growth hypothesis when critical collisions are finite

Suppose the hypotheses of Theorem 3 hold and \(g\) is not periodic. For each \(z\), (1) implies that \(g(z+nT)\) eventually avoids the finite set \(\{w:f(w)=F(z),\, f'(w)=0\}\), since all those translates have common \(f\)-value \(F(z)\). By assumption \(g'(z+nT)\ne0\) for arbitrarily large \(n\), hence
\[
 F'(z)=F'(z+nT)=f'(g(z+nT))g'(z+nT)\ne0
\]
for such an \(n\). This proves \(F'\ne0\) everywhere, so also \(g'\ne0\) everywhere and \(f'\ne0\) on the image of \(g\). Apply Theorem 2 to get the matching additive periods. Under the finite-critical-fiber hypothesis, \(f'\) cannot vanish even outside this image: any critical point of the periodic \(f\) would produce infinitely many distinct critical points at that same \(f\)-value by translation through a nonzero period. This proves Theorem 3, hence the precise 1968 conjecture as explained in §1.

For completeness, if an entire \(f\) has finitely many critical points and some iterate is periodic, then \(f\) is periodic, with no growth hypothesis. Otherwise choose the smallest \(k\ge2\) with \(F=f^{\circ k}\) periodic of period \(T\). For each \(1\le j<k\), the inner factor \(f^{\circ j}\) of \(F=f^{\circ(k-j)}\circ f^{\circ j}\) is nonperiodic, so \(f^{\circ j}(z+nT)\to\infty\) for each \(z\) by §2. The same trivial escape holds for \(j=0\), the identity. Thus all the factors of
\[
 F'(z+nT)=\prod_{j=0}^{k-1} f'\big(f^{\circ j}(z+nT)\big)
\]
are nonzero for all sufficiently large \(n\), and periodicity implies \(F'(z)\ne0\). Theorem 2 for the outer \(f\) and inner \(f^{\circ(k-1)}\) then forces \(f\) periodic, a contradiction. This concerns the 1966 Gross iterate question (see [his 1968 opening](https://doi.org/10.4153/CJM-1968-123-4)). The derivative-zero-free second iterate was already proved by [Urabe (1978), Corollary 11](https://projecteuclid.org/journals/journal-of-mathematics-of-kyoto-university/volume-18/issue-1/Uniqueness-of-the-factorization-under-composition-of-certain-entire-functions/10.1215/kjm/1250522632.pdf#page=24), who credits Gross; [Li–Qiao (2019)](https://doi.org/10.1360/N012019-00034) also treats the second-iterate problem. No independent novelty for this corollary is asserted.
