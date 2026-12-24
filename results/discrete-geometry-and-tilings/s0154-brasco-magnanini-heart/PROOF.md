# The affine hull of a convex body's heart is its common mirror plane

[Brasco–Magnanini, *The Heart of a Convex Body*, Remark 2.5, arXiv v1 (2012), PDF p. 4](https://arxiv.org/pdf/1202.5223v1#page=4) ([published 2013 chapter](https://doi.org/10.1007/978-88-470-2841-8_4), [author revision](https://cvgmt.sns.it/media/doc/paper/1772/bramag_final.pdf#page=4)) conjecture that if the heart has codimension \(m\), then the body admits \(m\) independent reflection normals. Their Theorem 2.4 gives the elementary reverse inequality and guarantees at least one such symmetry for a deficient heart. We give the exact affine hull, with no smoothness or strict convexity hypothesis.

**Theorem.** Let \(K\subset\mathbb R^n\) be a compact convex body with nonempty interior and centroid \(c\). Let \(W\) be the linear span of the normals of all its reflecting hyperplanes, with \(W=\{0\}\) if it has none. Then
\[
 \operatorname{aff}\heartsuit(K)=c+W^\perp,\qquad
 c\in\operatorname{relint}\heartsuit(K).
\]
More precisely, if \(a(u)=\mathcal R_K(u)-u\cdot c\) is the centroid-normalized maximal folding level, there exists a constant \(\kappa(K)>0\) such that
\[
 a(u)\ \ge\ \kappa(K)|P_{W^\perp}u|\qquad (u\in S^{n-1}).          \tag{1}
\]
Thus the codimension is exactly the dimension of the span of the mirror normals.

## 1. Folding controls all finite moments of the reflection defect

Translate \(c\) to the origin. Every reflection preserving \(K\) also fixes its centroid, by change of variables, so all its reflecting hyperplanes pass through \(0\). Denote reflection through \(u^\perp\) by \(s_u=I-2u u^T\).

In the fibers \(y+\mathbb R u\), \(y\in \pi_{u^\perp}K\), write the chord as a closed interval with length \(\ell(y)\) and midpoint parameter \(m(y)\). The folding level of \(K\) in direction \(u\) is exactly \(a(u)=\sup_y m(y)\). Indeed reflection of the part of a chord above height \(\lambda\) remains on that chord if \(\lambda\ge m(y)\); if \(\lambda<m(y)\), its upper endpoint reflects below the lower endpoint. This also describes tangent singleton fibers. The normalized centroid identity is \(\int\ell(y)m(y)\,dy=0\), so \(a(u)\ge0\) and
\[
 \int\ell(y)|m(y)|\,dy=2\int\ell(y)m(y)_+\,dy\le 2a(u)|K|.          \tag{2}
\]
Fix a centered ball containing \(K\), hence every reflected copy. For any function \(\phi\) Lipschitz on this ball, recenter each chord in the two moment integrals:
\[
\begin{aligned}
 \left|\int_K \phi(x)\,dx-\int_{s_u K}\phi(x)\,dx\right|
 &\le \int_{u^\perp}\int_{-\ell(y)/2}^{\ell(y)/2}
       |\phi(y+(t+m(y))u)-\phi(y+(t-m(y))u)|\,dt\,dy\\
 &\le 2\operatorname{Lip}(\phi)\int\ell(y)|m(y)|\,dy
 \le 4|K|\operatorname{Lip}(\phi)a(u).                           \tag{3}
\end{aligned}
\]
Both points in each difference belong to the fixed ball, since they are in \(K\) and \(s_uK\), respectively. If \(a(u)=0\), (3) implies that the two measures agree, hence the two closed full-dimensional convex bodies agree. Conversely symmetry centers every chord, giving \(a(u)=0\). This recovers the authors' Proposition 2.3 and quantitatively controls the defect even when their folding function is discontinuous.

## 2. A finite set of moments detects the symmetry group with a linear error bound

Let \(G=\{g\in O(n):gK=K\}\), a closed subgroup. For an integer \(N\), let \(M_N\) be the linear functional \(\phi\mapsto\int_K\phi\) on real polynomials of degree at most \(N\), regarded as a vector in a finite-dimensional orthogonal-group representation under pushforward; write \(G_N=\operatorname{Stab}(M_N)\). If \(g\in\bigcap_N G_N\), polynomials are uniformly dense in the continuous functions on the fixed centered ball, so the uniform measures of \(gK,K\) agree and \(gK=K\). Therefore \(\bigcap_N G_N=G\).

The decreasing chain of compact Lie subgroups \(G_N\) stabilizes. By the closed subgroup theorem, their dimensions eventually stop decreasing. Thereafter their nested identity components have the same dimension and are equal (the respective Lie algebras agree, hence the connected subgroups they generate agree). The remaining inclusions take place between subgroups of the finite component group of the first term in this constant-dimension part of the chain. There can be only finitely many strict inclusions. Fix \(N\) for which \(G_N=G\), and write \(M=M_N\).

For a fixed Euclidean norm on the representation space and Frobenius distance on matrices there is \(\eta>0\) with
\[
 \|gM-M\|\ \ge\ \eta\,\operatorname{dist}(g,G)\qquad(g\in O(n)).     \tag{4}
\]
Indeed the orbit map factors to a smooth injective map on \(O(n)/G\). Its differential at the identity coset has zero kernel: an infinitesimal generator \(X\) annihilates \(M\) exactly when \(\exp(tX)\) fixes \(M\) for all \(t\), i.e. \(X\) is in the Lie algebra of \(G\). In the complementary exponential chart \(X\mapsto \exp(X)G\), its Taylor expansion therefore yields \(\|\exp(X)M-M\|\ge b|X|\) for small \(X\), with \(b>0\). Right multiplication by \(h\in G\) does not change either side of (4), and \(\operatorname{dist}(\exp(X),G)\le\|\exp(X)-I\|\le B|X|\). This proves (4) near \(G\); away from \(G\) use compactness and the strictly positive numerator. If the orbit has dimension zero, the near-\(G\) assertion is vacuous off \(G\) and the compactness argument still applies.

Applying (3) to a finite basis of polynomials of degree at most \(N\) bounds \(\|s_u M-M\|\le A\,a(u)\) for a fixed finite \(A>0\). Combining with (4) gives
\[
 a(u)\ \ge\ \eta'\operatorname{dist}(s_u,G)                        \tag{5}
\]
for a \(K\)-dependent \(\eta'>0\).

## 3. Only the actual mirror normals can reduce dimension

The set of unit normals \(u\) with \(s_u\in G\) is invariant under \(G\), since \(s_{gu}=g s_u g^{-1}\). Hence \(G\) preserves its span \(W\) and the orthogonal complement \(W^\perp\). Write \(u=v+w\) according to this decomposition. The \(W^\perp\)-to-\(W\) block of \(s_u\) has norm \(2|v||w|\), whereas that block vanishes for every member of \(G\). Thus for \(|v|\ge1/2\),
\[
 \operatorname{dist}(s_u,G)\ge 2|v||w|\ge |w|.
\]
On the compact set \(|v|\le1/2\) there are no reflection normals of \(G\), since all those normals belong to \(W\). So the distance to \(G\) there has a positive lower bound, which also bounds a positive multiple of \(|w|\) since \(|w|\le1\). If \(W=\{0\}\) this second argument covers the whole sphere; if \(W=\mathbb R^n\), the asserted bound in terms of \(w\) is trivial. This proves (1).

In the centroid normalization the heart is \(K\cap\bigcap_{u\in S^{n-1}}\{x:x\cdot u\le a(u)\}\). Every actual reflection normal gives two opposite constraints with level zero, so the heart lies in \(W^\perp\). Conversely, (1) shows that any \(x\in W^\perp\) with \(|x|\le\kappa(K)\) satisfies all the folding constraints. Shrinking the radius to place the ball in \(K\) is possible because the centroid of a convex body is interior. This gives a relative neighborhood of \(0\) in the heart and completes the proof, including the singleton case \(W=\mathbb R^n\).

**Priority and limits.** The original folding–centroid inequality, its equality case and the direction from symmetries to the affine constraints are credited to the authors. The new ingredient is that a near-fold at the centroid controls a finite moment orbit linearly, precluding any extra affine constraints. A targeted search of the original paper, subsequent citations by exact remark/topic, and the live campaign index found no matching resolution. This does not address the separate planar supremum problem for the area of the heart.
