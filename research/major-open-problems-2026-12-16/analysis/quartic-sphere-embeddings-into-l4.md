# Non-surjective sphere isometries into Hilbert-valued L⁴

**Theorem.** Let \(X\) be a real normed space, of arbitrary dimension, such that \(P(x)=\|x\|^4\) is a continuous homogeneous quartic polynomial (the diagonal of a symmetric continuous four-linear form). Let \(H\) be any real Hilbert space and \(Y=L^4(\mu;H)\) the Bochner space, with no finiteness assumption on the measure. Every distance-preserving map \(f:S_X\to S_Y\) extends uniquely to a real-linear isometric embedding \(X\to Y\), whether or not \(f\) is onto. This includes real or complex \(L^4\) targets, with the latter viewed as real. In particular a sphere embedding is possible exactly when a linear embedding is.

For finite-dimensional quartic \(X\), there is such an embedding into some Hilbert-valued \(L^4\) sphere if and only if \(P\) is a finite sum of squares of positive-semidefinite real quadratic forms. For scalar real \(L^4\), the corresponding criterion is a finite sum of fourth powers of real linear forms. For example, the unit sphere of the real \(2\times2\) Schatten-4 matrices has no isometric embedding, even nonlinear, into the unit sphere of any Hilbert-valued \(L^4\) space.

This is a **non-surjective**, quartic theorem, not a new solution of ordinary Tingley's problem. [The September 2026 Tingley theorem](https://github.com/openai/math/tree/main/preprints/A-positive-solution-to-Tingleys-problem-September-23-2026) and [its Lean scope](https://github.com/openai/math/blob/main/lean/docs/322.md) require surjectivity onto the target sphere. One cannot apply them to the present image by calling it the sphere of the linear span: that is part of what needs proof. Earlier [Tan's \(L^p\) sphere isometry theorem](https://www.researchgate.net/publication/227257840_Extension_of_isometries_on_the_unit_sphere_of_Lp_spaces) also states a surjective extension result for its \(p>1\) regimes. A targeted search did not locate the above nonsurjective Hilbert-valued quartic scope. No claim for general \(p\), arbitrary target norms, or embeddings of metric spheres not into the target unit sphere.

**Earlier nonsurjective results.** [Yang, J. Math. Anal. Appl. 323 (2006), 985–992](https://doi.org/10.1016/j.jmaa.2005.11.013) already proves linear extension from scalar Lᵖ source spheres into Hilbert-valued Lᵖ target spheres at the same exponent (in particular the same-exponent classical finite ℓᵖ cases). His work extends results of Ding and Wang on the into-extension question. The scope here concerns general polynomial source norms, not a new proof of Yang's same-Lᵖ case.

## 1. The quadratic feature of the radial extension

The zero space is trivial. The Bochner \(L^4(\mu;H)\) norm is strictly convex, so \(\|f(x)-f(-x)\|_Y=2\) forces \(f(-x)=-f(x)\). Define \(F(0)=0\) and \(F(x)=\|x\|f(x/\|x\|)\). Then \(F\) is homogeneous over \(\mathbb R\) and norm preserving, not yet known to be additive. It is 3-Lipschitz: for \(a=\|x\|\ge b=\|y\|>0\), splitting the difference at \(b f(x/a)\) bounds it by
\[
 a-b+\|(b/a)x-y\|\le \|x-y\|+2(a-b)\le3\|x-y\|.
\]

Let \(A\) be the symmetric four-linear form of \(P\). Scalar polarization gives
\[
 P(x+y)+P(x-y)-2P(x)-2P(y)=12A(x,x,y,y).
\]
For real Hilbert vectors \(z,w\), the same left side for their fourth powers equals \(4\|z\|^2\|w\|^2+8\langle z,w\rangle^2\). Write \(\mathcal S_2(H)\) for the real Hilbert space of Hilbert–Schmidt operators and \(z\otimes z\) for the positive rank-one operator \(h\mapsto\langle z,h\rangle z\). Set
\[
 \Theta(x)=\big(\|F(x)\|_H^2,\ \sqrt2\,F(x)\otimes F(x)\big)
       \in L^2(\mu;\mathbb R\oplus\mathcal S_2(H)),
\]
where these are pointwise expressions. They are strongly measurable by continuity of both quadratic operations and have finite \(L^2\) norm. For unit \(x,y\), the identities for \(x-y\) and \(x+y\) are available from the sphere isometry and oddness. Applying the preceding formulas and then homogeneity separately in \(x,y\) gives
\[
          \langle\Theta(x),\Theta(y)\rangle=3A(x,x,y,y)
          \qquad(x,y\in X).                                      \tag{1}
\]

On any two-dimensional subspace \(E=\operatorname{span}(e_1,e_2)\), (1) implies that \(\Theta\) is a Hilbert-space-valued quadratic polynomial. Explicitly for \(x=x_1e_1+x_2e_2\), the candidate is
\[
 x_1^2\Theta(e_1)+x_2^2\Theta(e_2)
       +x_1x_2[\Theta(e_1+e_2)-\Theta(e_1)-\Theta(e_2)].
\]
Its difference from \(\Theta(x)\) lies in the linear span of \(\Theta(E)\) and is orthogonal to every \(\Theta(y)\), \(y\in E\), by (1), so is zero. In particular \(F(x)\otimes F(x)\) is a homogeneous quadratic \(\mathcal S_2(H)\)-valued \(L^2\)-polynomial on \(E\).

## 2. Simultaneous pointwise continuity on a slice

Parameterize the coordinate circle of \(E\) by \(x(\theta)=e_1\cos\theta+e_2\sin\theta\). (It need not be the norm-unit circle.) The map \(\theta\mapsto F(x(\theta))\) is Lipschitz as an \(L^4(\mu;H)\)-valued periodic function. Choose representatives of its values at the countably many dyadic circular parameters. At level \(j\), the pointwise maximum \(D_j\) of the \(2^j\) Hilbert distances between consecutive dyadic samples satisfies
\[
       \|D_j\|_{L^4}\le C (2^j\,2^{-4j})^{1/4}=C2^{-3j/4}.
\]
Thus \(\sum_jD_j<\infty\) almost everywhere by Minkowski and monotone convergence, without assuming that \(\mu\) is finite. The piecewise-linear Hilbert interpolants on successive dyadic grids have pointwise uniform successive difference bounded by \(D_{j+1}\), so they converge uniformly in \(\theta\) on a common full-measure set. Denote the continuous limit by \(g_\omega(\theta)\). At each fixed \(\theta\), these interpolants also converge in \(L^4\) to \(F(x(\theta))\) by the Lipschitz estimate; the pointwise limit represents this value (alternatively, the uniform tail is bounded in \(L^4\) by the tails of \(\sum_jD_j\)).

The odd antipodal relation holds on the entire circle for almost every \(\omega\), by first taking it at the countably many dyadic pairs and then using continuity. Fix representatives of the three matrix-polynomial coefficients from §1. On the same full-measure set the identities
\[
             g_\omega(\theta)\otimes g_\omega(\theta)
                        =Q_\omega(x(\theta))
\]
hold first at the dyadic parameters and then everywhere by continuity; \(Q_\omega\) is the corresponding homogeneous quadratic matrix polynomial. Extend \(g_\omega\) to \(E\) by positive radial homogeneity in the coordinate Euclidean radius and set \(g_\omega(0)=0\). At each fixed \(x\) it represents \(F(x)\); simultaneously as a function of \(x\), it is continuous and odd with \(g_\omega(x)\otimes g_\omega(x)=Q_\omega(x)\).

## 3. Binary quadratic rank-one rigidity

Fix one such fiber and omit \(\omega\). If \(Q=0\), then \(g=0\). Otherwise pick \(w\in H\) so \(a(x)=\langle Q(x)w,w\rangle\) is a nonzero quadratic. It is nonnegative and homogeneous in two variables. For every \(v\in H\) the rank-one identities give
\[
          a(x)\langle Q(x)v,v\rangle=\langle Q(x)w,v\rangle^2 .
          \tag{2}
\]

If \(a\) is positive definite it is irreducible over \(\mathbb R[x_1,x_2]\). Thus \(a\mid\langle Q(\cdot)w,v\rangle\) for every \(v\), so that scalar quadratic is a constant multiple of \(a\). Evaluating at any fixed \(x_0\ne0\) shows \(Q(x)w=a(x)c\) with the fixed \(c=Q(x_0)w/a(x_0)\) and \(\langle c,w\rangle=1\). Because \(Q\) has rank one and \(a(x)>0\) off the origin, \(Q(x)=a(x)c\otimes c\). Hence the circle map \(g\) lies everywhere in the fixed line \(\mathbb Rc\) and never vanishes. This contradicts continuity and oddness on the connected circle.

The remaining case is \(a=\ell^2\) with a real nonzero linear \(\ell\). The vector quadratic \(Q(x)w\) vanishes on the line \(\ell=0\), because \(\langle g(x),w\rangle^2=a(x)\), and so factors as \(\ell(x)L(x)\) for a Hilbert-valued linear \(L\) (expand in coordinates with first coordinate \(\ell\)). On \(\ell\ne0\) the rank-one formula is \(Q=L\otimes L\), and it extends by continuity everywhere. On the circle away from \(\ker L\), \(g(x)\) is \(L(x)\) or \(-L(x)\) with locally constant sign. If \(L\) has rank two, that circle is connected. If \(L\) has rank one, the two complementary arcs are antipodal, and oddness forces the same sign on both. Thus \(g=L\) or \(g=-L\) globally, including the zero set.

It follows that for each \(E\) the \(L^4\)-valued \(F\) is linear on \(E\); the separate full-measure sets for different planes do not matter, since for each pair of vectors the equality of their \(L^4\) classes is obtained in its own span. One-dimensional spans already follow from real homogeneity. Thus \(F\) is linear and norm preserving, and uniqueness follows by homogeneity.

## 4. Finite-dimensional criterion and Schatten example

If \(T:X\to L^4(\mu;H)\) is the linear embedding and \(X=\mathbb R^d\) in fixed coordinates, choose representatives of \(Te_1,\ldots,Te_d\) and write \(q_\omega(x)=\|\sum_i x_i Te_i(\omega)\|_H^2\), a PSD quadratic. Then \(P(x)=\int q_\omega(x)^2\,d\mu\). With \(\beta(\omega)=\operatorname{tr}q_\omega=\sum_i\|Te_i(\omega)\|_H^2\), one has \(\beta^2\in L^1\), and outside \(\beta=0\) the forms \(q_\omega/\beta\) belong to the compact trace-one PSD set. Integrating their squares with weight \(\beta^2\) gives a finite positive combination of such squared forms by the compact convex-hull theorem and Carathéodory in the finite-dimensional coefficient space. In the scalar real case the normalized PSD forms have rank one, a compact subclass. Conversely a finite sum of PSD squares defines the linear embedding into a finite \(\ell_4\)-sum of Euclidean blocks by taking the positive square roots of the quadratic matrices (into scalar \(\ell_4\) for fourth powers of linear forms). The number of blocks can be bounded by one plus the dimension of the quartic coefficient space.

For real \(2\times2\) matrices with coordinates \(a,b,c,d\) by rows, the quartic Schatten norm is
\[
             P=(a^2+b^2+c^2+d^2)^2-2(ad-bc)^2.
\]
There are no \(a^2d^2\) or \(b^2c^2\) terms, but the coefficient of \(abcd\) is \(4\). If \(P=\sum_k q_k^2\) with \(q_k(x)=x^TA_kx\), \(A_k\succeq0\), the coefficient of \(a^2d^2\) in each summand is \(2(A_k)_{aa}(A_k)_{dd}+4(A_k)_{ad}^2\ge0\). Their sum is zero, so in each \(A_k\) at least one of the corresponding diagonal entries vanishes, and the whole row and column for that coordinate vanish by positive semidefiniteness. The same holds for the pair \(b,c\). Thus each \(q_k\) omits at least one of \(a,d\) and at least one of \(b,c\), and its square cannot contribute any \(abcd\). Contradiction. The obstruction extends to larger real or complex Schatten-4 matrix spaces by restricting to the real \(2\times2\) corner, always viewing complex spaces as real here.