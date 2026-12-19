# Exact orthogonal duality for model sets, and a period obstruction in codimension one

Let \(M\subset\mathbb R^d\times\mathbb R^m\) be a full lattice whose first projection is injective on \(M\) and whose second projection is dense. Put \(D=1/\operatorname{covol}(M)\). For a bounded measurable \(W\subset\mathbb R^m\) with \(|W|>0\) and \(|\partial W|=0\), write
\[
  \Lambda_W=\{x:(x,y)\in M,\ y\in W\}.
\]
Suppose \(\Lambda_W\) is an orthogonal exponential spectrum for a bounded measurable set \(A\subset\mathbb R^d\) of positive measure. Then \(W\) is spectral and, more precisely, for Haar-almost every shift of the dual lattice \(M^*\), the second-coordinate projection cut out by the first-coordinate density-point window of \(A\) is a spectrum of \(W\). The cut projection has no repeated projected points. The key is an exact reciprocity of two Fourier-zero conditions, valid for arbitrary bounded measurable \(A,W\) at the critical mass, irrespective of regularity of either window.

**Codimension one.** If \(m=1\), put \(V=\operatorname{span}_{\mathbb R}\{u:(u,0)\in M^*\}\). Then \(V\ne\mathbb R^d\) and the horizontal vectors in \(M\) with first coordinate in \(V^\perp\) form a full lattice in \(V^\perp\times\{0\}\). In particular \(\Lambda_W\) has at least \(d-\dim V\ge1\) independent translational periods. Thus a totally aperiodic Euclidean regular model set with one-dimensional internal space cannot be an orthogonal exponential spectrum for any bounded measurable set. The lower bound on the number of periods is sharp for every possible \(1\le\dim V\le d-1\). There is no claim of periodicity for arbitrary non-model-set spectra, nor of an obstruction to exponential Riesz bases.

**Prior scope.** [Richard–Schumacher, Theorems 1.9 and 7.1](https://arxiv.org/pdf/1809.10750) establish model-set duality between stable sampling and interpolation, with density and diffraction tools. This does not formulate the exact orthogonal critical-mass and horizontal-period conclusions, and the complete schemes in their duality theorem are injective and dense on both coordinates. Our reciprocity is at exact Bessel equality and allows the reciprocal projection to be noninjective globally. [Grepstad–Lev, *Multi-tiling and Riesz bases*](https://arxiv.org/abs/1212.4679) use one-dimensional-window quasicrystals for Riesz bases; those are not generally orthogonal. We use [Iosevich–Kolountzakis, Theorem 1.5](https://msp.org/apde/2013/6-4/apde-v6-n4-p03-s.pdf#page=5) for one-dimensional spectral periodicity. The result does not settle the more general nowhere-dense spectral-set problem.

## 1. Exact reciprocal Fourier conditions

Use \(\widehat f(\xi)=\int e^{-2\pi i x\cdot\xi}f(x)\,dx\) and \(g_C=1_C*1_{-C}\). Write \(C^\sharp\) for the points of Lebesgue density one of \(C\), a bounded Borel representative of \(C\) modulo null sets. Two such density points have difference in \(\{g_C>0\}\): in a small ball about the first point, both \(C\) and the translate of \(C\) taking the second point to the first have relative measure greater than \(1/2\).

The two conditions are
\[
 \widehat{1_A}(x)g_W(y)=0\quad((x,y)\in M\setminus\{0\}),\qquad
 g_A(u)\widehat{1_W}(v)=0\quad((u,v)\in M^*\setminus\{0\}).
 \tag{1}
\]
Assume the critical relation \(|A|=D|W|\). Each condition implies the other. The first guarantees that cutting any shift \(M+z\) by the internal window \(W^\sharp\) gives orthogonal frequencies for \(A\). The second guarantees that cutting any shift \(M^*+z'\) by the physical window \(A^\sharp\) gives orthogonal frequencies for \(W\). Indeed, in each case differences of window coordinates have positive overlap, and then the other component is a Fourier zero. In the reciprocal case a repeated projected coordinate would give \(v=0\), which is incompatible with \(\widehat{1_W}(0)>0\) and \(g_A(u)>0\). Thus the sums over accepted lattice points count the frequencies without multiplicity.

In the first case, for any fixed \(\xi\in\mathbb R^d\), the periodized nonnegative function
\[
 (P_M F_\xi)(z)=\sum_{(x,y)\in M+z}F_\xi(x,y),\qquad
 F_\xi(x,y)=|\widehat{1_A}(\xi-x)|^2\,1_{W^\sharp}(y),
\]
is bounded by \(|A|^2\) by Bessel's inequality applied to \(e_\xi\) in \(L^2(A)\). Its Haar probability integral over the torus is \(D\int F_\xi=D|A||W|=|A|^2\), by unfolding a lattice fundamental domain and Plancherel. Consequently it equals \(|A|^2\) a.e. At \(\xi=0\), its nonzero Fourier coefficients on \(\mathbb R^{d+m}/M\) vanish; unfolding their integrals gives precisely \(D g_A(u)\widehat{1_W}(v)=0\) at every nonzero dual vector. Here \(F_0\in L^1\), and \(\widehat{|\widehat{1_A}|^2}=g_A\), since the latter is even. This proves the second condition. The identical argument for \(M^*\), with the two coordinate roles interchanged and lattice density \(1/D\), proves the reverse implication.

Equality in every Bessel test from a countable dense set of \(\xi\)'s holds for almost every single shift simultaneously. For one of those shifts, equality means that \(e_\xi\) belongs to the closed span of the orthogonal family for every tested \(\xi\). The tested exponentials have dense span in \(L^2(A)\) by continuity and uniqueness of the Fourier transform on \(L^1\) (use the bounded support and Cauchy–Schwarz). The same holds for \(W\) on the dual side. This proves exact spectrality for almost every shift on each side.

## 2. Why a single regular model-set spectrum gives the premises

The standard model-set density formula ([Richard–Schumacher, Facts 6.1–6.2](https://link.springer.com/article/10.1007/s00041-020-09742-w#Sec15)) gives uniform density \(D|W|\) for \(\Lambda_W\). Since \(\Lambda_W\) is a spectrum, Parseval gives \(\sum_{\lambda\in\Lambda_W}|\widehat{1_A}(\xi-\lambda)|^2=|A|^2\) for every \(\xi\). Average over a ball of radius \(R\). Tonelli writes the average as
\[
 \int_{\mathbb R^d}|\widehat{1_A}(s)|^2\,
   \frac{\#(\Lambda_W\cap(B_R-s))}{|B_R|}\,ds.
\]
Use the uniform density, or use convergence pointwise in \(s\) and the uniform counting bound from separation, then Plancherel. The limit is \(|A|D|W|\), giving the critical relation.

If \((x,y)\in M\setminus\{0\}\) and \(g_W(y)>0\), then \(W\cap(W+y)\) agrees up to null sets with a nonempty open set \(\operatorname{int}(W)\cap(\operatorname{int}(W)+y)\). Density of the internal projection supplies a lattice point with second coordinate in that open set. Subtracting \((x,y)\) gives a second accepted lattice point. Their first coordinates are distinct by injectivity, and orthogonality gives \(\widehat{1_A}(x)=0\). This is the first condition of (1). In particular, if boundary membership is chosen in any manner, the argument still uses only the interior, and the density formula is unchanged. For irregular windows the Fourier conditions in §1 are still valid as a sufficient criterion, but one exceptional shift of an arbitrary measurable window is not asserted to force them.

## 3. In one internal dimension, a reciprocal period forces horizontal rationality

Assume \(m=1\). Fix one dual shift from §1 whose cut projection is an orthogonal spectrum \(\Gamma\) of \(W\). By [Iosevich–Kolountzakis, Theorem 1.5](https://msp.org/apde/2013/6-4/apde-v6-n4-p03-s.pdf#page=5), \(\Gamma=\Gamma+\tau\) for some \(\tau>0\). Fix \(v_0\in\Gamma\), lift each \(v_0+j\tau\), \(j\ge0\), to \((u_j,v_0+j\tau)\in M^*+z'\) with \(u_j\in A^\sharp\), and put \(K=\{u:(u,0)\in M^*\}\). If \(a=u_1-u_0\), then \((a,\tau)\in M^*\), and for all \(j\)
\[
      (u_j-u_0)-j a\in K.
\]
Projection onto \(V^\perp\), \(V=\operatorname{span}_{\mathbb R}K\), and boundedness of \(A^\sharp\) give \(a\in V\). The lattice \(M^*\cap(V\times\mathbb R)\) therefore contains \(\dim V\) independent horizontal vectors from \(K\) and the extra vector \((a,\tau)\), and is full rank in that subspace.

Recall the elementary rational orthogonal-complement rule for a lattice: if \(U\) is spanned by vectors of \(M^*\), then \(U^\perp\cap M\) spans \(U^\perp\). Write \(M=C\mathbb Z^{d+m}\), \(M^*=C^{-\mathsf T}\mathbb Z^{d+m}\); the conditions for \(Cz\in U^\perp\) are integer linear equations on \(z\), whose real kernel has a rational basis. Clearing denominators supplies a full-rank lattice. If \(V=\mathbb R^d\), apply the rule to the entire horizontal space using \(K\); \(M\) would contain a nonzero vertical vector, contrary to injectivity of its first projection. Thus \(V\ne\mathbb R^d\). Applying the rule instead to \(U=V\times\mathbb R\) proves the claimed lattice of horizontal periods in \(V^\perp\).

In fact the whole period group of \(\Lambda_W\) is exactly \(\{p:(p,0)\in M\}\). Each such vector is a period. Conversely, for a period \(p\) choose a point of the nonempty model set and subtract its lift from the lift of its \(p\)-translate, obtaining the unique \((p,t)\in M\). Iterating the period, injectivity forces the internal coordinates of the lifts to progress by \(t\), and boundedness of \(W\) implies \(t=0\).

## 4. Sharpness of the rank bound

Let \(1\le p<d\) and \(v=d-p\), with physical coordinates \((x,q)\in\mathbb R^p\times\mathbb R^v\). Take
\[
 M=\{(a+k\alpha,q;\, k+q\cdot\beta):a\in\mathbb Z^p,\ q\in\mathbb Z^v,\ k\in\mathbb Z\},
\]
where \(1,\alpha_1,\ldots,\alpha_p\) and separately \(1,\beta_1,\ldots,\beta_v\) are rationally independent. This is a full lattice (the triangular parameter map has determinant of modulus one), its first projection is injective, and its internal projection is dense. Its horizontal vectors have \(q=k=0\), so the period group has rank \(p\). A horizontal vector \((u,w;0)\in M^*\) has \(u\in\mathbb Z^p,\ w\in\mathbb Z^v,\ u\cdot\alpha\in\mathbb Z\), so \(u=0\) and \(\dim V=v\).

The internal window \(W=[0,1)\) takes exactly one integer \(k(q)\) for each \(q\). Thus \(\Lambda_W\) is the union, over all \(q\in\mathbb Z^v\), of \((\mathbb Z^p+k(q)\alpha)\times\{q\}\). For each \(q\) the translated lattice is a spectrum of \([0,1)^p\), and the \(q\)'s are the usual spectrum of \([0,1)^v\). Tensoring in each mutually orthogonal \(q\)-subspace proves that \(\Lambda_W\) is a spectrum of the unit \(d\)-cube. This meets the period rank \(d-\dim V\) exactly.