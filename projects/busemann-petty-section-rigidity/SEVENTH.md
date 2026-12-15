# A sharp polar intersection inequality and Busemann surface area in large dimension

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r461.md). This is not peer review or formal verification.

Proposed proof, pending independent review. This companion uses [G: the full section moment](SECTION-ESTIMATES.md), including its dependence on [H: the large-dimensional fifth problem](FIFTH.md). These are other proposed proofs. The entropy argument here requires no transport stability input.

## 1. Statement

Let \(K=-K\subset\mathbb R^n\) be a convex body, \(A_K(u)=|K\cap u^\perp|_{n-1}\), \(IK\) its intersection body with radial function \(A_K\), \(S_K\) the ordinary surface area measure, and \(\kappa_n\) the volume of the Euclidean unit ball. Write \(L^\circ\) for polarity about zero.

**Theorem.** For all sufficiently large \(n\) one has
\[
 \boxed{\quad |K|^{n-1}|(IK)^\circ|\ \ge\
                              (\kappa_n/\kappa_{n-1})^n ,\quad}
 \tag{1}
\]
and consequently
\[
 \boxed{\quad \beta(K)=\kappa_{n-1}\int\frac{dS_K(u)}{A_K(u)}
                      \ \ge\ n\kappa_n .\quad}
 \tag{2}
\]
In both cases equality holds precisely for ellipsoids. Here \(\beta\) is Busemann surface area of the unit sphere in the norm with unit ball \(K\).

The first inequality is the proposed strengthening of Busemann's intersection inequality attributed to A. C. Thompson, *Minkowski Geometry*, Problem 7.4.3, p. 245, by [Mustafaev (2006), p. 8](https://emis.de/ft/14341#page=8). The implication to (2) by mixed volumes is classical; see his Theorem 5.7. Mustafaev gives a **counterexample to (1) in dimension three** using the rhombic dodecahedron. That is a counterexample to the polar inequality, distinct from the separate [three-dimensional counterexample to the Busemann-area minimum](THREE.md). We do not assert (1) for all dimensions. Inequality (2) gives the exact minimum in [Busemann–Petty (1956), Problem 7](https://doi.org/10.7146/math.scand.a-10457), with the factor \(\kappa_{n-1}\) included, for all sufficiently large dimensions. In particular this is not a proof of the entire \(n>3\) conjecture concerning (2) recorded on [p. 2 of Mustafaev](https://emis.de/ft/14341#page=2).

In fact both intersection inequalities have a common first-order logarithmic deficit, uniformly even arbitrarily close to ellipsoids. Define
\[
 \begin{split}
 {\cal P}&=\log\!\left[(\kappa_{n-1}/\kappa_n)^n |K|^{n-1}|(IK)^\circ|\right],\\
 {\cal C}&=\log\frac{\kappa_{n-1}^n |K|^{n-1}}{\kappa_n^{n-2}|IK|}.
 \end{split}
\]
The latter is the classical Busemann deficit. Both are invariant under invertible linear maps since \(I(TK)=|\det T|T^{-\mathsf T}IK\).

Put \(K\) in isotropic position, meaning that a uniform point has covariance \(I_n\), and let \(\sigma\) be uniform spherical probability. With \(r_0=(|K|/\kappa_n)^{1/n}\), put
\[
 f=(\rho_K/r_0)^n,\qquad \alpha=1-1/n,\qquad
 m=\int f^\alpha\,d\sigma,\qquad D=-n\log m,\qquad
 \eta^2=\int(\sqrt f-1)^2\,d\sigma.
\]
Here \(f\,d\sigma\) is the angular law of a uniform point and \(D\) its Rényi divergence of order \(\alpha\) from \(\sigma\). These quantities are unambiguous up to rotation. We prove the uniform bounds
\[
          D-C n^{-1/25}\eta^2\ \le\ {\cal P}
                       \ \le\ {\cal C}\ \le\ D,\qquad
          \eta^2\le D .
 \tag{3}
\]
In particular both deficits are \((1+o(1))D\) for nonellipsoids, and the error estimate does not require a lower cutoff on \(D\).

## 2. A relative section estimate

Write
\[
 J=IK/|K|,\qquad p=A_K/|K|,\qquad\bar p=\int p\,d\sigma,
 \qquad \epsilon=\|\Delta p\|_{L^2(\sigma)},\qquad
 t=\tfrac12\int|f-1|\,d\sigma .
\]
As in G, \(c\le p\le C\) by isotropy and log-concavity of marginal densities. Polar integration gives
\[
   \frac p{\bar p}=\frac{R f^\alpha}{m},\qquad
   \bar p=\frac{\kappa_{n-1}}{\kappa_n r_0}m,\qquad
   \Pi_2 f^\beta=0,\quad \beta=1+2/n ,
 \tag{4}
\]
where \(R\) is equatorial probability averaging and \(\Pi_2\) is the spherical harmonic projection to degree two. The last identity follows by integrating trace-free quadratic forms in \(K\). Also \(t\) is total variation of the uniform laws on \(K\) and \(r_0 B_2^n\). We have
\[
           t^2\le\eta^2\le 2t,\qquad
           D\ge-2\log\int\sqrt f\,d\sigma\ge\eta^2.
 \tag{5}
\]
The first two comparisons are Cauchy–Schwarz and the scalar square-root inequality. For the other two use \(m\le(\int\sqrt f)^{2/n}\) by Hölder and \(-\log x\ge1-x\).

We claim uniformly
\[
                        \epsilon^2\le C n^{-1/25}\eta^2 .
 \tag{6}
\]
If \(t\ge n^{-1/100}\), use \(\epsilon^2\le C n^{-1/16}\log(en)\) by G (2), which gives (6) since \(1/16-2/100>1/25\). If \(e^{-n^{1/100}}\le t<n^{-1/100}\), G (3) gives \(\epsilon\le C t\,n^{-2/5}\), again sufficient. The estimate is uniform over this range by applying G (3) to arbitrary such sequences. When \(t=0\) the body is a ball.

For \(0<t<e^{-n^{1/100}}\) we supply the remaining estimate. This truncation works at the square-root distance in (5). By the radius and volume bounds of G §2, \(f\le M=(Cn)^n\). Split
\[
  F_0=(f^\alpha-1)\mathbf1_{\{f\le2\}},\qquad
  F_1=(f^\alpha-1)\mathbf1_{\{f>2\}} .
\]
Then
\[
 \|F_0\|_2\le C\eta,\qquad \|F_1\|_1\le C\eta^2,\qquad
 \|F_1\|_\infty\le M .
\]
Indeed on \(0\le x\le2\), \(|x^\alpha-1|\le C|\sqrt x-1|\), and on \(x>2\), \(x\le C(\sqrt x-1)^2\). On the first range we also have
\[
         |x^\alpha-x^\beta|\le(C/n)|\sqrt x-1|
\]
by the mean value theorem in the exponent, since \(x^a\log x\) is bounded by \(C|\sqrt x-1|\) in absolute value for \(1/2\le a\le2\), extending at zero. As \(\int_{\{f>2\}} |f^\beta-1|\,d\sigma\le C M^{2/n}\eta^2\), (4) gives
\[
           \|\Pi_2 F_0\|_2\le C(n^{-1}\eta+n^3\eta^2).
\]
Here the projection norm \(L^1\to L^2\) is at most the square root of the degree-two dimension, hence \(O(n)\), by the constant diagonal of its reproducing kernel. The multiplier of \(\Delta R\) is bounded in degree two, vanishes at zero and is \(O(1/n)\) on all even degrees at least four for large \(n\), by H §8. Thus
\[
         \|\Delta R F_0\|_2\le C(n^{-1}\eta+n^3\eta^2).
\]

For \(F_1\) use H §4: the quadratic form of \(\Delta R\) has kernel bounded by \(C n^2(1-z^2)^{-9/2}\) in absolute value, where \(z=\langle u,v\rangle\). The factor after \(C n^2\) has bounded \(L^q(\sigma\otimes\sigma)\) norm for \(q=n/20\): in the scalar product density \(O(\sqrt n)(1-z^2)^{(n-3)/2}\), subtracting \(9q/2\) from the exponent leaves at least \(n/5\) for large \(n\). Therefore by Hölder, with \(q'=q/(q-1)\),
\[
   \|\Delta R F_1\|_2\le C n\|F_1\|_{q'}
             \le C n M^{20/n}(C\eta^2)^{1-20/n}
             \le C n^{21}\eta^{2-40/n}.
\]
Since \(m\ge\int\min(f,1)=1-t\), (4) now implies
\[
          \epsilon\le C(n^{-1}\eta+n^{21}\eta^{2-40/n}).
\]
In this regime \(\eta^2\le 2e^{-n^{1/100}}\), proving (6).

## 3. Volume comparison and the minimum

By G §3, including the integrated support-to-volume estimate H (11),
\[
                 |J^\circ|\ge (1-C\epsilon^2)\kappa_n/\bar p^{\,n}.
\]
Indeed \(h_{J^\circ}=1/p\), so the estimate there with mean support \(\int 1/p\) gives this by Jensen. We also have \(|J|=\kappa_n\int p^n\,d\sigma\ge\kappa_n\bar p^{\,n}\), and \(|J||J^\circ|\le\kappa_n^2\) by Blaschke–Santaló. Using (4) we obtain
\[
 \begin{split}
    {\cal P}&=D+\log(\bar p^{\,n}|J^\circ|/\kappa_n),\\
    {\cal C}&=D-\log(|J|/(\kappa_n\bar p^{\,n})).
 \end{split}
\]
Thus (6) and (5) prove (3). For sufficiently large \(n\) a nonball in isotropic position has \(\eta>0\), so \({\cal P}>0\), proving (1) with strictness.

Finally \(1/A_K=h_{(IK)^\circ}\) by convexity of the intersection body. Minkowski's first inequality gives
\[
  \beta(K)=\kappa_{n-1}\int h_{(IK)^\circ}\,dS_K
    \ \ge\ n\kappa_{n-1}|K|^{(n-1)/n}|(IK)^\circ|^{1/n}
       =n\kappa_n e^{{\cal P}/n}.
\]
This proves the lower bound and strictness in (2). Both (1) and (2) are equalities on the ball and hence on every ellipsoid: the surface element and the section area at the corresponding normal acquire the same factor \(|\det T|\,|T^{-\mathsf T}u|\) under any invertible \(T\).
