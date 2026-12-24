# The centroid is an admissible pole for every proper spherical convex body

**Exact question.** Besau–Hack–Pivovarov–Schuster, *Spherical centroid bodies* (2019 preprint [arXiv:1902.10614](https://arxiv.org/abs/1902.10614); *Amer. J. Math.* 145(2), 2023, [doi:10.1353/ajm.2023.0012](https://doi.org/10.1353/ajm.2023.0012)), [final author PDF, §5, first concluding remark](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-bes-hack-piv-schus-FINAL.pdf#page=25), explicitly ask whether \(c_s(K)\in-\operatorname{int}K^*\) for every proper \(K\subset S^n\) when \(n\ge3\). **Yes, in all dimensions, without a boundary assumption.** This makes \(w=c_s(K)\) an intrinsic admissible choice in their construction (5.3) for nonsymmetric bodies. It is not a proof of their separate same-spherical-volume or nonpolar inequalities (5.4)–(5.6).

## 1. Radial moment formula

Let \(K\subset S^n\) be compact and geodesically convex, have positive spherical volume, and be contained in some open hemisphere. Use unnormalized spherical area \(d\sigma_n\), set \(G=\int_K y\,d\sigma_n(y)\), and let \(K^*=\{u\in S^n:u\cdot y\le0\ \forall y\in K\}\). For each \(x\in K\), use spherical polar coordinates \(y=x\cos t+u\sin t\), \(u\in S^n\cap x^\perp\), \(0<t<\pi\). For each direction \(u\), the fiber is the interval from \(0\) to \(T_x(u)\), since the minimizing geodesic from \(x\) to a point of \(K\) belongs to \(K\). The radial endpoint is measurable (in fact upper semicontinuous by compactness, since \(-x\notin K\)) and \(T_x(u)<\pi\). Thus
\[
 x\cdot G=\int_{S^n\cap x^\perp}\int_0^{T_x(u)}
 \cos t\,\sin^{n-1}t\,dt\,d\sigma_{n-1}(u)
 =\frac1n\int_{S^n\cap x^\perp}\sin^n(T_x(u))\,d\sigma_{n-1}(u)>0.
\]
Strictness follows because \(T_x>0\) on a set of directions of positive measure, as follows from the same polar volume formula with the nonnegative Jacobian alone. For \(n=1\) the angular integral is over two points with counting measure. Positivity on compact \(K\) gives \(\min_{x\in K}x\cdot G>0\), so an open neighborhood of \(c_s(K)=G/|G|\) lies in \(-K^*\), as claimed. The identity only uses that \(K\) is radial along the shorter geodesics from \(x\), not global convexity, for the inequality at this \(x\).

The properness boundary can be stated exactly. Suppose more generally that \(K=C\cap S^n\) for a closed full-dimensional convex cone \(C\ne\mathbb R^{n+1}\), and put \(L=C\cap(-C)\). Then
\[
 G\ne0,\qquad K\subset\{x:x\cdot G\ge0\},\qquad
 K\cap G^\perp=L\cap S^n .
\]
Indeed a nonzero weak separating vector is strictly positive on a positive-volume part of \(K\), yielding \(G\ne0\). For \(x\in K\setminus L\) the preceding radial integration applies unchanged, since \(-x\notin K\). For unit \(x\in L\), the reflection \(y\mapsto y-2(x\cdot y)x\) preserves \(C\) and area on the sphere, giving \(x\cdot G=0\). As a consequence \(G\) belongs to the relative interior of the Euclidean positive dual cone: orthogonal projection along \(L\) maps \(C\) onto \(C\cap L^\perp\), and on the compact spherical slice of the latter the dot product is uniformly positive. In particular open-hemisphere admissibility is lost precisely at antipodal lineality.

## 2. Canonical choice in the stated centroid-body construction

Put \(c=c_s(K)\) for proper \(K\), let \(P\) be orthogonal projection onto \(c^\perp\), and write \(g_c(y)=P(y)/(c\cdot y)\). The preceding theorem makes \(A=g_c(K)\) a compact convex body. The weighted centroid body in (5.3) has support function
\[
 h_Z(u)
  =\frac{\int_A|u\cdot a|(1+|a|^2)^{-(n+2)/2}\,da}
              {\int_A(1+|a|^2)^{-(n+2)/2}\,da}
  =\frac{\int_K|u\cdot y|\,d\sigma_n(y)}{|G|}\qquad (u\in c^\perp).
\]
Here the weighted density is that of the pushforward of \((c\cdot y)d\sigma_n(y)\); the denominator becomes \(c\cdot G=|G|\), and the factor \(c\cdot y\) cancels the one from \(g_c\) in the numerator. In the same way, the weighted mean of \(A\) is \(PG/|G|=0\). Consequently \(g_c^{-1}(Z)\) is a canonical, orthogonally equivariant choice in (5.3). If \(K\) is centrally symmetric, its symmetry center is \(c\) and this is the authors' original operator. Their weighted-volume comparison after (5.3) already holds for any admissible \(w\); choosing \(w=c\) is the new admissibility consequence, not a new isoperimetric estimate.

**Priority fence.** Basit–Hoehner–Lángi–Ledford, [*Steiner symmetrization on the sphere*, §4 Lemma 4.4](https://arxiv.org/html/2406.10614v2#S4.Thmlemma4.4), explicitly prove the centroid-hemisphere conclusion for piecewise-smooth convex disks in \(S^2\), using a boundary normal integral. That planar result is prior. The radial argument above handles arbitrary dimension and boundary, in particular the \(n\ge3\) case asked in the AJM paper. [Myroshnychenko–Ryabogin–Tatarko–Yaskin, *The Spherical Grünbaum Inequality*, §§1–3](https://arxiv.org/html/2607.16924v1) use the same normalized first moment and prove a different sharp halfspace-mass bound, with coordinates based on an arbitrary containing hemisphere. The [Gao–Hug–Schneider center, as reproduced by Besau–Werner, Theorem 2.2](https://arxiv.org/html/2411.01631#S2.Thmtheorem2.2), centers the *unweighted* gnomonic image and is defined by a different moment equation from \(c_s(K)\).
