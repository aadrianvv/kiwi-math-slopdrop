# Random sections between any two nested convex bodies

This is a same-package extension of the [1968 Melzak Problem 6 spherical result](melzak-star-body-random-section-connectivity.md). It drops both spherical shapes, and imposes no smoothness or strict convexity on either body. It does not assert equality of the prescribed and actual kernels at any finite stage.

**Theorem.** Let \(C\subset\operatorname{int} T\) be compact convex bodies in \(\mathbb R^d\), and let \(2\le k<d\). Write \(\mu\) for motion-invariant measure on affine \(k\)-planes and \(m(Q)=\mu\{H:H\cap Q\ne\varnothing\}\). Among compact \(K\) satisfying \(C\subset\ker K\) and \(K\subset T\), the infimum of either the connected or the simply connected section probability conditional on hitting \(K\) is \(m(C)/m(T)\). The maximum \(1\) is realized by \(K=T\). More strongly, there are finite increasing tip sets \(Q_j\subset\partial T\) such that
\[
 K_j=\bigcup_{q\in Q_j}\operatorname{conv}(C\cup\{q\})
 \quad\longrightarrow\quad T,\qquad
 \ker K_j\quad\longrightarrow\quad C
 \tag{1}
\]
in Hausdorff distance, and the number of components of \(K_j\cap H\) tends to infinity for \(\mu\)-almost every \(H\) meeting \(T\) and missing \(C\).

The lower bound holds also for the inner measure of the numerator if a general topological event is not assumed measurable. Both events in the finite-union examples are measurable: the nerve of the finite compact convex section family determines its homotopy type by the closed-convex nerve theorem, e.g. [Bauer–Kerber–Roll–Rolle, Expositiones Mathematicae 41 (2023), Theorem 3.9](https://doi.org/10.1016/j.exmath.2023.04.005). Every intersection in the nerve is detected by whether \(H\) hits a specified compact set, a closed condition in the affine Grassmannian.

## 1. Isolation with an arbitrary outer boundary

The universal lower bound follows from contractibility of every section hitting \(C\), and \(m(K)\le m(T)\). For sharpness let \(q_1,q_2,\ldots\) be independent points on \(\partial T\) with normalized \((d-1)\)-dimensional surface measure \(\sigma_T\), and use the first \(N\) tips. They are almost surely distinct. Write
\[
 G_q=\operatorname{conv}(C\cup\{q\}),\qquad
 H=y+L,\quad y\in L^\perp,\quad \pi=\operatorname{proj}_{L^\perp}.
\]
Fix \(H\) with \(y\in\operatorname{int}\pi T\setminus\pi C\). For each \(L\), the omitted set \(y\in\partial\pi T\) has zero Lebesgue measure in \(L^\perp\). Let \(r=d-k\). Strict separation provides a unit \(u\in L^\perp\) with \(u\cdot y>h_C(u)\). Fix a small \(r\)-dimensional ball \(U\subset\pi(\operatorname{int} C)\) and let
\[
 D_\epsilon=y+\epsilon(y-U).
\]
A tip is eligible when \(\pi q\in D_\epsilon\). If \(\pi q=y+\epsilon(y-w)\), \(w\in U\), choose \(c\in\operatorname{int}C\) with \(\pi c=w\). Then \((q+\epsilon c)/(1+\epsilon)\) is an interior point of \(G_q\) projecting to \(y\). For any \(x=(1-b)q+bz\in G_q\cap H\), \(z\in C\),
\[
 b=\frac{u\cdot q-u\cdot y}{u\cdot q-u\cdot z}
 \le\frac{\epsilon\sup_{w\in U}u\cdot(y-w)}{u\cdot y-h_C(u)}
 =O_H(\epsilon).
\]
Thus \(|x-q|\le c_H\epsilon\). Let \(\delta>0\) satisfy \(C+\delta B\subset T\), where \(B\) is the unit ball. Choose any unit outer support normal \(v\) of \(T\) at \(q\). If \(x=(1-b')q'+b'z'\in G_{q'}\) also, then
\[
 \delta b'\le h_T(v)-v\cdot x = v\cdot(q-x)\le c_H\epsilon,
\]
using \(v\cdot q'\le h_T(v)\) and \(v\cdot z'\le h_T(v)-\delta\). Consequently \(|q-q'|\le c'_H\epsilon\). As in the spherical case, a tip with no such neighbor yields an entire component of the section, disjoint from the finitely many other compact sections.

Two surface measure facts suffice. First,
\[
 \sigma_T\big(\partial T\cap B(q,a)\big)\le C_T a^{d-1}
 \quad(q\in\partial T).
 \tag{2}
\]
Indeed this patch lies in the boundary of \(T\cap\overline B(q,a)\). Metric projection onto this latter convex set is \(1\)-Lipschitz and sends the radius-\(a\) sphere onto a set containing its boundary: start from a boundary point, follow an outward normal ray to the sphere, and project back. Thus its boundary area is no greater than the sphere area. Second, writing \(p_H(\epsilon)=\sigma_T(\pi q\in D_\epsilon)\),
\[
 p_H(\epsilon)\ge c_H\epsilon^r. \tag{3}
\]
Since \(\pi(\operatorname{int}T)=\operatorname{int}\pi T\), choose \(x_0\in\operatorname{int}T\) projecting to \(y\). Pick a unit \(e\in L\). In the decomposition \(e^\perp=L^\perp\oplus (L\cap e^\perp)\), the orthogonal projection of an interior ball about \(x_0\) contains \(D_\epsilon\) times a fixed \((k-1)\)-ball for small \(\epsilon\) (translated in the second factor). Every line parallel to \(e\) through that product hits \(T\), and its upper endpoint gives a point of \(\partial T\) whose \(\pi\)-projection is in \(D_\epsilon\). The orthogonal projection onto \(e^\perp\) is \(1\)-Lipschitz, so the area of the eligible patch is at least the volume of that product. This proves (3) without any curvature or density statement for the projected surface measure.

Take \(1/(d-1)<\gamma<1/r\) and \(\epsilon=N^{-\gamma}\). The eligible count \(A_N\) is binomial of mean \(N p_H(\epsilon)\). By (2) and independence the expected number of ordered eligible-near-neighbor pairs is at most \(C_H N^2 p_H(\epsilon)\epsilon^{d-1}\). Chebyshev and Markov therefore give probability at most
\[
 C_H\big(N^{-1+\gamma r}+N^{1-\gamma(d-1)}\big)
\]
that there are fewer than \(N p_H(\epsilon)/4\) isolated eligible tips. Both powers are negative. Along \(N=2^j\), this is summable for each fixed \(H\); Borel–Cantelli and (3) give divergence of the component count. The constants may depend on \(H\); no uniformity is needed, since Fubini gives the conclusion for \(\mu\)-almost every \(H\) for almost every infinite tip sequence. Measurability can also be read directly from the finite intersection graphs for the component counts. With \(Q_j=\{q_1,\ldots,q_{2^j}\}\), dominated convergence gives \(m(K_j)\to m(T)\) and numerator tending to \(m(C)\) for either property. This proves the probability claim.

## 2. The two Hausdorff limits

Surface area has full support on \(\partial T\): radial projection from an interior point is a Lipschitz homeomorphism from \(\partial T\) to the unit sphere, so every relatively open patch has positive area. It follows almost surely that the infinite tip sequence is dense in \(\partial T\). Taking segments from one point of \(C\) to these tips gives \(K_j\to T\). We prove \(\ker K_j\to C\) for every such dense sequence.

Fix a unit \(n\). The plane \(P=\{x:n\cdot x=h_C(n)\}\) meets \(\operatorname{int}T\) because it contains a point of \(C\). Choose \(q\in P\cap\partial T\). Then \(q\notin C\), and a vector \(w\in n^\perp\) strictly separates \(q\) from the compact face \(F=C\cap P\), so \(w\cdot q>\sup_{z\in F}w\cdot z\). For sufficiently small \(a>0\),
\[
 (n+aw)\cdot q-h_C(n+aw)>0,\qquad
 (n-aw)\cdot q-h_C(n-aw)<0.
 \tag{4}
\]
For the second inequality test any point of \(F\). For the first, the right directional derivative of \(h_C\) at \(n\) in direction \(w\) is \(\max_F w\cdot z\): maximizers for \(n+aw\) approach \(F\) by compactness, giving the upper derivative bound, and a maximizer in \(F\) gives the lower bound. Both strict signs persist on a relatively open neighborhood of \(q\) in \(\partial T\). This neighborhood contains a sampled tip \(q_i\). By continuity in the normal, an intermediate \(n'\) on the segment between \(n-aw\) and \(n+aw\) satisfies \(n'\cdot q_i=h_C(n')\). By taking \(a\) arbitrarily small, such normals arise arbitrarily close to \(n\).

For every finite tip set containing \(q_i\), the tangent half-space \(n'\cdot x\le h_C(n')\) contains its star kernel. Indeed \(G_{q_i}\) is supported by that plane and contains a segment there from a support point of \(C\) to \(q_i\). Each \(G_{q_\ell}\) for \(\ell\ne i\) misses \(q_i\): every point of \(G_{q_\ell}\) other than \(q_\ell\) is in \(\operatorname{int}T\) because \(C\subset\operatorname{int}T\). So near \(q_i\) only \(G_{q_i}\) remains. From a point on the support segment close to \(q_i\), a line toward any candidate star center violating the half-space leaves the body immediately. This argument is valid anew for each finite set, regardless of how small that neighborhood becomes.

Now any \(x\in T\setminus C\) is strictly separated from \(C\) by some unit \(n\), and also by \(n'\) sufficiently close to \(n\). Thus a neighborhood of \(x\) is excluded from all star kernels after a fixed finite index. Cover \(T\setminus(C+\eta\,\operatorname{int}B)\) for fixed \(\eta>0\) by finitely many such neighborhoods, then let \(\eta\downarrow0\). Since every kernel contains \(C\), this proves the second limit in (1).

**Scope.** The exact sharp centered inradius/circumradius statements belong to the spherical theorem. Here the inclusions are prescribed and the kernels converge to \(C\), but we do not say that each finite kernel equals \(C\). Melzak's [1959 CMB paper, Theorem 3](https://doi.org/10.4153/CMB-1959-023-6) already realizes a prescribed kernel in an almost-ball-shaped body; it does not analyze connectivity or produce the almost-every-plane topological behavior above. No random-line claim.
