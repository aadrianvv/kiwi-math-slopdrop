# The critical small-hull sector for uniform Poisson wall sampling in every dimension

Let \(K\subset\mathbb R^d\), \(d\ge3\), be a full-dimensional polytope, put \(A=\mathcal H^{d-1}(\partial K)\) and \(\mu=A^{-1}\mathcal H^{d-1}|_{\partial K}\), and let \(Q_n\) be the hull of a Poisson sample of intensity \(n\mu\). Write \(V=V_{d-1}\), \(V(\varnothing)=0\), \(D(P)=A/2-V(P)\), \(U(P)=\mu(\partial K\setminus P)\), \(X_n=nD(Q_n)\), and \(\theta_0=2/A\). The macroscopic endpoint \(\theta_0\) follows as in the [domain proposition](random-polytope-wall-surface-upper-moment-domain.md), or directly using \(2D(P)\le AU(P)\) and the empty sample above the endpoint.

**Companion theorem.** For a sufficiently small fixed \(\delta_1>0\) the critical moment restricted to \(V(Q_n)\le\delta_1\) satisfies
\[
  \frac{n^{d-1}}{(d-1)!}
  \ \le\ \mathbb E[e^{\theta_0 X_n};V(Q_n)\le\delta_1]
  \ \le\ C n^{d-1}.
  \tag{1}
\]
Put \(M=(\log n)^{d-2}\), and let \(T_n/M\to\infty\), \(T_n/n\to0\). If \(Z_n=\mathbb E e^{\theta_0X_n}\) and \(Z_n^{\rm cut}=\mathbb E[e^{\theta_0X_n};X_n\le T_n]\), then
\[
 \frac{\log Z_n}{M}
 =\max\left\{\frac{\log Z_n^{\rm cut}}{M},
             \frac{(d-1)\log n}{M}\right\}+o(1).
 \tag{2}
\]
In particular for \(d\ge4\) the normalized untruncated and truncated log moments differ by \(o(1)\). This does **not** assert the existence or value of the truncated pressure in \(d\ge4\). For \(d=3\) it recovers the sector comparison of the [critical pressure theorem](random-polytope-wall-surface-poisson-critical.md). No fixed-size endpoint is considered.

## 1. Small-area geometry uniformly over all aspect ratios

Let \(a(P)=\mathcal H^{d-1}(P\cap\partial K)\). Choose \(o\in\operatorname{int}K\), \(R=\max_{x\in K}|x-o|\), and \(b=R^{-1}\min_H\operatorname{dist}(o,H)>0\), where \(H\) runs through supporting facet planes. The field \(z(x)=(x-o)/R\) has norm at most one on \(K\). For a full-dimensional \(P\subset K\), its outward flux along its old boundary is at least \(b\,a(P)\). Its remaining boundary has area \(2V(P)-a(P)\) and flux at least minus this area. The divergence theorem and isoperimetry give
\[
 (1+b)a(P)\le 2V(P)+d\,\operatorname{Vol}_d(P)/R
              \le 2V(P)+C V(P)^{d/(d-1)} .
\]
When \(\dim P=d-1\), one has \(a(P)\le V(P)\), and when \(\dim P\le d-2\) both sides vanish. Therefore \(a(P)\le (2-c)V(P)\) for \(V(P)\le\delta_1\), with some fixed \(c,\delta_1>0\).

Consider a bin \(s\le V(Q_n)<(1+\eta)s\) with \(s>0\), \(0<\eta<1\), and at least \(d-1\) sampled points. Almost surely all subcollections of \(d-1\) distinct sampled points are affinely independent: expose one point at a time conditionally on the finite sample size, and use that any affine subspace of dimension at most \(d-2\) has zero \(\mu\)-mass. Take one sample anchor \(x_1\) and then greedily choose \(x_{i+1}\) at maximum distance \(L_i\) from \(S_i=\operatorname{aff}(x_1,\ldots,x_i)\), for \(1\le i\le d-2\). The \(L_i\) are positive and nonincreasing because the spans increase. In the corresponding Gram–Schmidt unit directions, each of the first \(d-2\) axial coordinates relative to \(x_1\) has absolute value at most \(L_i\). Also
\[
 \mathcal H^{d-1}(\operatorname{conv}(x_1,\ldots,x_{d-1},y))
   =\frac{(\prod_{i=1}^{d-2} L_i)\,\operatorname{dist}(y,S_{d-1})}
          {(d-1)!}
   \le V(Q_n)
\]
for every sampled \(y\). Maximum distance to \(S_{d-1}\) is at most \(L_{d-2}\) as well. Choose any measurable orthonormal basis of the remaining two-dimensional space. The samples all belong to an orthobox with the first \(d-2\) half-widths \(L_i\) and the last two equal to
\[
 w=\min\{L_{d-2},(d-1)!(1+\eta)s/\textstyle\prod_i L_i\}.
\]
Thus the product of its \(d-1\) largest half-widths is \((\prod_i L_i)w\le (d-1)!(1+\eta)s\), including arbitrarily anisotropic configurations.

Orthogonally project this box onto any supporting facet plane. Its projection is a translate of a zonotope with \(d\) generators, namely the orthogonal projections of the \(d\) scaled axis vectors. Choose \(d-1\) among those generators maximizing the absolute determinant in the plane; they span since the positive-width box is full-dimensional. By Cramer's rule, each omitted generator has all coefficients of modulus at most one in the chosen basis. The projected box thus lies in a fixed-factor enlargement of the parallelotope from the chosen generators. The latter's volume is at most the product of the chosen axis lengths before projection, hence at most the product of the \(d-1\) largest widths. We have an enclosing parallelotope of \((d-1)\)-area \(O_d(s)\), measurable in the pinned tuple \(x_1,\ldots,x_{d-1}\) and the bin. It contains every point of \(Q_n\) on this facet.

Normalize each parallelotope affinely to a unit \((d-1)\)-cube, and cover a convex subset there by all closed mesh-\(1/k\) cells it meets. The cover lies within distance \(\sqrt{d-1}/k\) of the set. The parallel-body formula for convex sets, and intrinsic-volume monotonicity inside the unit cube, give a uniform \(O_d(k^{-1})\) excess volume; this also holds for lower-dimensional or empty sets. Undo the normalization and intersect with the actual facet. There are finitely many facets, so for any \(\varepsilon>0\) there is a deterministic family of at most \(C_\varepsilon\) possible covering wall unions \(B\) for the actual wall patches, with one choice satisfying
\[
             \mu(B)\le A^{-1}a(Q_n)+\varepsilon s .
\]
Choose fixed small \(\eta,\varepsilon>0\). For \(V(Q_n)\le\delta_1\) in the bin, the small-area gap ensures that some covering choice has \(\mu(B)\le(\theta_0-\gamma)s\), with fixed \(\gamma>0\).

## 2. Pinned tuples and critical moments

The critical moment on this bin is \(e^n\mathbb E[e^{-\theta_0 nV(Q_n)};\text{bin},V(Q_n)\le\delta_1]\). Sum over the existence of an ordered anchor tuple, and apply the \((d-1)\)-point Mecke identity. For each fixed tuple, retain only the deterministic net choices with \(\mu(B)\le(\theta_0-\gamma)s\); the remaining Poisson process must be contained in one of them, so its probability is at most \(C_\varepsilon e^{-n+n(\theta_0-\gamma)s}\). Whether the pinned points themselves lie in the chosen union need not be imposed for this upper bound. The compensated bin contribution is therefore at most \(C_\varepsilon n^{d-1}e^{-\gamma ns}\). At \(V\le1/n\), the same orthobox construction uses widths capped by \((d-1)!/(n\prod_iL_i)\); the ungridded enclosing parallelotopes on the walls have total mass \(O(1/n)\), enough for an \(O(n^{d-1})\) bound. Samples of size less than \(d-1\) contribute just \(\sum_{j=0}^{d-2}n^j/j!\). Sum the geometric bins with \(s=(1+\eta)^j/n\); their exponential factors sum uniformly. Exactly \(d-1\) sampled points have \(V=0\) and contribute \(n^{d-1}/(d-1)!\). This proves (1).

## 3. Separating intermediate and near-full hulls

On any compact middle band \(\delta_1\le V(P)\le A/2-\delta_2\), the gap \(U(P)-\theta_0D(P)=(2V(P)-a(P))/A\) has a uniform positive lower bound. Indeed \(a(P)\) is upper semicontinuous in Hausdorff distance by reverse Fatou; a planar-in-its-span \((d-1)\)-body has \(a(P)\le V(P)\), and a proper full-dimensional subset of \(K\) has positive new boundary area inside \(\operatorname{int} K\). Nonempty compact convex subsets in the band form a Hausdorff-compact family. Use the [wall vacancy grid](random-polytope-wall-surface-tails.md) with at most \(e^{C_\epsilon M}\) inner empty unions of mass at least \((1-\epsilon)U(P)-C_\epsilon n^{-2}\). Summing tilt times vacancy over these deterministic options, the fixed gap beats the \(O(\epsilon n)+O(M)\) error and the middle band contributes \(e^{-\Omega(n)}\).

For small \(U\), subtract the flux integral of \(z\) on \(P\) from that on \(K\). As in the vacancy-grid paper, \(U\) small implies full dimension, Hausdorff distance \(O(U^{1/(d-1)})\), and missing volume \(O(U^{d/(d-1)})\) by radial integration. Therefore
\[
 2D(P)\le (1-b)A U(P)+O(U(P)^{d/(d-1)}).
\]
Fix a \(\rho_0<A/2\) strictly above \((1-b)A/2\). For \(D(P)\le\delta_2\) with \(\delta_2\) sufficiently small this implies \(D(P)\le\rho_0 U(P)\) uniformly: for \(U\) outside the small-\(U\) regime it follows from the fixed positive lower bound on \(U\). The vacancy grid then gives \(\Pr(X_n>t,D(Q_n)\le\delta_2)\le\exp(CM-\theta_1t)\), with some \(\theta_1>\theta_0\). Integrating this restricted tail, the portion \(T_n<X_n\le n\delta_2\) contributes \(o(1)\). For large \(n\), \(X_n\le T_n\) lies entirely in the near-full regime. Thus \(Z_n=Z_n^{\rm cut}+\Theta(n^{d-1})\), giving (2) by the elementary two-term log-sum bound. For \(d\ge4\), \(\log n=o(M)\) and \(Z_n^{\rm cut}\ge 1-o(1)\): use \(X_n\le nAU(Q_n)/2\) and the same vacancy grid to see \(\Pr(X_n>T_n)=o(1)\). This proves the claimed difference without an existence assertion for either pressure. \(\square\)

**Scope and provenance.** This is the same critical-sector mechanism as the three-dimensional endpoint, replacing its farthest pair by a greedy simplex and its thin rectangles by projected parallelotopes. It is not a separate literature-priority claim.