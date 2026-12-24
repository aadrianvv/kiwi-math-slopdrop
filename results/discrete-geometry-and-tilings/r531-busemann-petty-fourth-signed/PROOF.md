# The fourth Busemann–Petty minimax problem under signed permutations

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r531.md). This is not peer review or formal verification.

Research manuscript. [Proof and literature review](../../../review/reports/r531.md).

## 1. Result

For an origin-symmetric convex body in \(\mathbb R^n\) put
\[
 A_K(u)=|K\cap u^\perp|_{n-1},\qquad
 M(K)=|K|^{-(n-1)/n}\max_{|u|=1}A_K(u).
\]
[Busemann and Petty (1956), Problem 4, p. 90](https://journals.msp.org/mscand/article/download/2869/2868/2900#page=3) ask for the body minimizing \(M(K)^n\). The problem is not the usual comparison of two bodies in their Problem 1, nor the affine-invariant cone-volume minimax in Problem 6. [Zhang (1999), p. 541](https://emis.muni.cz/journals/Annals/149_2/zhang_g.pdf#page=7) gives the Euclidean ball minimax in dimension four; our comparison is in the large-dimension limit under signed-permutation symmetry.

Let \(\mathcal D_n\) consist of the origin-symmetric bodies which in some linear coordinates are invariant under permutations and changes of an even number of coordinate signs. This includes all linear images of 1-symmetric bodies (invariant under all signed permutations). Write \(m_n=\inf_{\mathcal D_n} M(K)\). Define the type \(D\) permutahedron and constants
\[
 L_n=\operatorname{conv}\{\text{signed permutations of }(0,1,\ldots,n-1)\},\qquad
 V_n=|L_n|,\qquad b_n=\frac{V_n^{1/n}}{\sqrt2(n-1)}.
\]

**Theorem.** For \(n\ge3\), in the invariant coordinates the section normal to \(e_1-e_2\), normalized by \(|K|^{(n-1)/n}\), is at least \(b_n\), with equality precisely at positive dilates of \(L_n\). Moreover
\[
 b_n<m_n\le M(L_n)
       = b_n\left(1+\frac{1+o(1)}{4n^2}\right).
 \tag{1}
\]
In particular, putting \(C=2^{-1/4}\sqrt{2\pi e}/\Gamma(1/4)\), the minimax quantity in the original normalization satisfies
\[
 \boxed{\quad m_n^n\sim C\, 2^{n/2}\,n^{-1/4}.\quad}
 \tag{2}
\]
In fact \(m_n^n=b_n^n(1+O(1/n))\) with \(b_n\) explicit. The same conclusions apply if only the full signed-permutation class is used.

Thus in the original objective there is an unbounded improvement factor over the cube, and even over the best choice of \(\ell_p^n\) ball with \(p\) depending on \(n\). The example provides an upper bound in the unrestricted problem, but the matching lower bound here requires symmetry. We do not determine the exact finite-dimensional minimizer or claim that \(L_n\) itself minimizes the maximum. The \(1/(4n^2)\) correction in (1) concerns the explicit polytope \(L_n\), not the true optimum \(m_n\).

## 2. Exact diagonal-section inequality

First take \(K\) in invariant coordinates. Each of the \(n(n-1)\) unit normals \(u=(e_i\pm e_j)/\sqrt2\), \(i<j\), defines a reflection preserving \(K\), and they belong to a single orbit up to signs. Thus all the corresponding orthogonal projections onto \(u^\perp\) are central sections of the same area \(A_D(K)\). By rearrangement,
\[
 h_{L_n}(x)=\sum_{i<j}\max(|x_i|,|x_j|)
           =\tfrac12\sum_{i<j}(|x_i+x_j|+|x_i-x_j|).
\]
Equivalently \(L_n\) is the Minkowski sum of the centered segments with generating vectors \(e_i\pm e_j\). The derivative at zero of \(|K+tL_n|\) is therefore \(\sqrt2\,n(n-1) A_D(K)\), by the mixed-volume formula for a segment. Minkowski's first inequality gives
\[
 \sqrt2\,n(n-1)A_D(K)\ \ge\ n |K|^{1-1/n} V_n^{1/n},
 \tag{3}
\]
and the equality assertion follows by centeredness.

No linear change of coordinates can improve \(M(K)\). Indeed, for \(|\det T|=1\), the image under \(T\) of a section with unit normal \(u\) has area multiplied by \(|T^{-t}u|\). The mean of \(vv^t\) on any unit-vector orbit of the symmetry group is \(I/n\), by even sign flips and permutations. Thus the mean of \(|T^{-t}v|^2\) on an orbit of maximizing normals is at least one by arithmetic-geometric means. General invertible \(T\) reduce to this case by homogeneity.

The infimum is attained in invariant coordinates: after fixing circumradius one, the orbit of a point of norm one and its negatives have convex hull containing \(n^{-1/2}B_2^n\) by the same second-moment identity. Use Blaschke selection and continuity (Hausdorff convergence with a common inner ball gives multiplicative inclusions). So strictness in (1) will follow once we prove that some section of \(L_n\) exceeds the diagonal one.

## 3. The scale

We use the known type \(D\) volume formula, not a new enumeration. With \(T(z)=ze^{T(z)}, T(0)=0\),
\[
 V_n=n![z^n]\,\frac{\exp(-T(2z)/2)}{\sqrt{1-T(2z)}}.
 \tag{4}
\]
Indeed the integral Coxeter zonotope is a translate of \(L_n\). Substitute \(x=z/t\) and let \(t\) tend to infinity coefficientwise in [Ardila–Beck–McWhirter, Theorem 5.2](https://arxiv.org/pdf/2004.02952#page=11), using that the top Ehrhart coefficient is volume and \(W(-z)=-T(z)\).

At \(z=1/(2e)\), \(1-T(2z)=\sqrt{2(1-2ez)}+O(1-2ez)\), by inversion of \(w e^{-w}\) at \(w=1\). This is a slit-neighborhood expansion; there are no other dominant singularities since the Taylor series of \(T\) has strictly positive coefficients of every positive degree, converges absolutely at \(1/e\) with sum one (Lagrange inversion and Stirling), and the inverse is regular away from \(w=1\). The standard singularity transfer theorem and Stirling now give
\[
 V_n\sim c(2n)^n n^{-1/4},\qquad c=2^{-1/4}\sqrt{2\pi/e}/\Gamma(1/4).
 \tag{5}
\]
This and (1) imply (2), since \(C=ec\).

For comparison, for \(1\le p<\infty\) one has
\[
 \frac{M(B_p^n)}{\sqrt2}
 \ \ge\ 2^{-1/p}\,\frac{\Gamma(1+n/p)^{1-1/n}}{\Gamma(1+(n-1)/p)}
 \ \ge\ e^{-O(1/n)}
 \tag{6}
\]
uniformly in \(p\). The first bound is just the diagonal section by combining the two equal coordinates. For the second write \(s=n/p\). By convexity of log gamma, \(n\) times the log of the middle expression is bounded below by
\(s\psi(1+(1-1/n)s)-\log\Gamma(1+s)-s\log 2\), with \(\psi\) the digamma. For \(n\ge4\) replace \(1-1/n\) by \(3/4\); the resulting function of \(s\ge0\) is bounded below, since by Stirling its linear growth coefficient is \(1+\log(3/4)-\log 2>0\). The cube has \(M=\sqrt2\) by Ball's theorem. The linear-image observation in §2 applies to these comparisons too.

## 4. Localization of large sections

We need the following comparison, only at \(o(1)\) resolution. If \(X_n\) is uniform on \(L_n/(2n)\) and \(Y_n\) on the unit-volume cube \([-1/2,1/2]^n\), they can be coupled so that
\[
 \sup_{|u|=1}\mathbb E|\langle u,X_n-Y_n\rangle|^2=o(1).
 \tag{7}
\]
Indeed, the fraction of the cube occupied by \(L_n/(2n)\) is \(\sim c n^{-1/4}\) by (5). The sorted absolute coordinates of \(Y_n\) are uniformly close in probability to \(i/(2n)\), \(1\le i\le n\), with exponentially small failure probability for each fixed positive tolerance (apply binomial concentration on a finite grid). Conditioning on the subbody preserves this convergence, so the sorted absolute coordinates of \(X_n\) have the same property. Take separate sorted samples, then use identical independent uniform permutations and coordinate signs to restore the two original laws. By the signs and permutation, the left side of (7) equals the expected mean squared spacing between the two lists, which tends to zero by boundedness.

The unit-direction density values at zero for \(X_n,Y_n\) thus differ by \(o(1)\) uniformly. Here are details to avoid assuming a local limit theorem. The even log-concave one-dimensional densities have variance bounded above and below uniformly, by (7) and the cube variance \(1/12\). Hence their heights \(H\) at zero are bounded above: at \(1/H\) such a density is at most \(H/2\) by integration, giving an exponential tail beyond it by log-concavity, so variance is \(O(H^{-2})\). Also each density stays at least \(H/2\) on a fixed neighborhood of zero: dropping to \(H/2\) at a smaller positive distance \(a\) would by the same tail estimate give total integral \(O(aH)\). Log-concavity between zero and a common positive endpoint then makes averages on \([-\eta,\eta]\) differ from \(H\) by \(O(\eta)\). For fixed \(\eta>0\) the two averages agree up to \(o(1)\), by (7) and bounded density. Now let \(\eta\downarrow0\). These densities at zero are exactly the central section areas divided by the respective body volumes.

By (3)–(5) the diagonal value for \(X_n\) tends to \(\sqrt2\). A maximizing direction of \(L_n\) must consequently give a section of the unit cube of area at least \(\sqrt2-o(1)\). By the stability of Ball's theorem, [Melbourne–Roberto, Theorem 2](https://arxiv.org/pdf/2109.03946#page=1), we can write that direction up to signed permutations as
\[
 u=(p,-q,v),\quad p\ge q\ge0,\quad
 s=p+q\longrightarrow\sqrt2,\qquad d=p-q\longrightarrow0,
 \qquad r=|v|\longrightarrow0 .
 \tag{8}
\]

We also record a uniform one-sided tail fact. For \(Z\) uniform on \(L_m\), every fixed \(0<\eta<1\) and all sufficiently large \(m\),
\[
 \mathbb P(\langle a,Z\rangle\ge(1-\eta)m)\ge c_\eta>0
              \qquad (|a|=1).
 \tag{9}
\]
In fact \(W=\langle a,Z\rangle/m\) has variance tending uniformly to \(1/3\) by (7), and fourth moment at most three by conditioning on the absolute coordinates and using independent signs, since each scaled coordinate has magnitude at most one. The conditional second moment on \(|W|\le1-\eta\) is at most \((1-\eta)^2/3\) by even unimodality. Thus by Cauchy–Schwarz a fixed positive probability must lie outside this interval, giving (9) by symmetry.

## 5. The corner scale

For fixed last \(n-2\) coordinates \(z\) in the projection of \(L_n\), its first two coordinates have the fiber
\[
 |x|,|y|\le a,\qquad |x|+|y|\le b.
\]
To see this, put \(R_j=j n-j(j+1)/2\), \(S_k=\) sum of the \(k\) largest absolute coordinates of \(z\), including \(S_0=0\). The inequalities of \(L_n\) bound the sum of the \(j\) largest absolute coordinates by \(R_j\); equivalence follows from summation by parts against any decreasing nonnegative vector and the support function. Thus \(S_k\le R_k\) and we take
\[
 a=\min_{0\le k\le n-2}(R_{k+1}-S_k),
 \qquad b=\min_{0\le k\le n-2}(R_{k+2}-S_k).
\]
We have \(b\ge a\) and \(2a-b\ge1\), the latter by using a minimizing \(k\) for \(a\) in the formula for \(b\) and \(2R_{k+1}-R_{k+2}=R_k+1\).
On the whole inner range \(z\in L_{n-2}\) we have exactly
\[
     a=n-1,\qquad b=2n-3,\qquad 2a-b=1 ,
 \tag{10}
\]
by substituting \(S_k\le R_k-2k\).

With the notation in (8), \(s>0\), put \(w=\langle v,z\rangle\). In coordinates \(t=x+y,\ \xi=x-y\), the fiber becomes \(|t|,|\xi|\le b,\ |t|+|\xi|\le 2a\). The central section imposes \(\xi=-(dt+2w)/s\). If \(\ell(z)\) is the length of the subset of \([-b,b]\) satisfying these constraints, then by the Jacobian \(1/2\) and normal-coordinate coefficient \(s/2\),
\[
 A_{L_n}(u)=\frac1s\int\ell(z)\,dz,\qquad
 \frac{A_{L_n}(u)}{A_D(L_n)}
       =\frac{\sqrt2}{s}\left(1-\frac{\int(2b-\ell(z))\,dz}{\int 2b\,dz}\right),
 \qquad
 \int 2b\,dz=\sqrt2\, A_D(L_n)=\frac{V_n}{n-1}.
 \tag{11}
\]
All integrals here are over the projection.

Take \(d=0,\ v=r e_1\) in the last \(n-2\) coordinates, \(2r(n-1)=s\). Then \(|\xi|\le1\le 2a-b\) everywhere (also \(b\ge1\)), so there is no loss in (11). This gives the ratio
\[
 \frac{\sqrt2}{s}=\sqrt{1+\frac{1}{2(n-1)^2}},
 \tag{12}
\]
strictly above one and proving strictness in (1).

Conversely, for any sequence of maximizing directions as in (8), we claim
\[
 \limsup n(d+r)\le1/\sqrt2.
 \tag{13}
\]
If not, take a subsequence with \(n(d+r)\ge (1+\varepsilon)/\sqrt2\) for fixed \(\varepsilon>0\). On a fixed positive fraction of \(L_{n-2}\) we have \(w\ge r(1-\eta)(n-2)\) for any fixed small \(\eta>0\) by (9), trivially also if \(r=0\). Taking \(\eta\) sufficiently small in terms of \(\varepsilon\), on this set
\[
 db+2w-s\ \ge\ c_\varepsilon n(d+r).
\]
Indeed \(b=2n-3\) and \(s\le\sqrt2\). At \(t=b\) the constraint \(|t|+|\xi|\le 2a\) fails by this excess divided by \(s\), by (10). It continues to fail throughout an interval of length \(\min\{b,(db+2w-s)/(s+d)\}\) up to endpoints. Thus (5) and (11) give
\[
 \frac{\int(2b-\ell(z))\,dz}{\int 2b\,dz}
      \ \ge\ c'_\varepsilon n(d+r)\frac{(n-1)V_{n-2}}{V_n}
      \ \ge\ c''_\varepsilon(d+r).
\]
But \(\sqrt2/s=(1-r^2-d^2/2)^{-1/2}=1+O((d+r)^2)\), so (8) now makes the ratio in (11) less than one, a contradiction. This proves (13). Consequently (11) bounds the maximizing ratio by
\[
 1+\tfrac12 r^2+\tfrac14 d^2+O((d+r)^4)\ \le\
 1+\frac{1+o(1)}{4n^2}.
\]
Together with (12) this proves (1). In particular, while the diagonal section is exactly the right lower-bound functional, it is not a largest section of its own extremizer.
