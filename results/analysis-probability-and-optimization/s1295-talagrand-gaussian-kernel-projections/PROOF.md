# A sharp Gaussian interior margin for projections onto subgaussian kernels

Research draft, 18 December 2026. This is a robust and non-Haar companion to [Talagrand's *My favorite problems*, Problem 4.9, p. 10](https://michel.talagrand.net/Korea15.pdf#page=10), **not** a fresh solution of the original Haar-proportion question. That question, on arbitrary measurable sets and without a margin, was already answered by [Frédéric Ouimet, September 2026, Theorem 3.1](https://www.researchgate.net/doi/10.13140/RG.2.2.15725.76003), who also proved the necessity of square-root codimension and the exponential order of the exceptional proportion (§5). The statement below is specifically for convex sets and adds a quantitative distance from the projected boundary and allows discrete, non-Haar kernel laws. Ouimet uses a hyperplane-by-hyperplane mass gain and Haar flags. The distinct proof here controls the Gaussian widths of the separating normals at a random point, then uses a random-matrix deviation bound. The centered-inradius estimates for symmetric Gaussian linear images in [*Quantitative characterization of Gaussian small ball probabilities*, Theorem 1.10](https://arxiv.org/abs/2611.17071) concern a different observable and do not impose mass for Gaussian-distributed centers within an orthogonal projection.

## 1. Statement

Write \(\gamma_V\) for the standard Gaussian in a Euclidean space \(V\), and \(B_V\) for its closed unit ball. Suppose \(A\subset\mathbb R^n\) is convex with \(\gamma_n(A)\ge1/2\). It need not be bounded, symmetric, or closed. Let \(M\) be a \(k\times n\) random matrix, \(1\le k<n\), whose rows are independent, centered and isotropic, and have vector \(\psi_2\)-norm at most \(K\), i.e. uniformly \(\|\langle M_i,u\rangle\|_{\psi_2}\le K\) for unit \(u\). They need not be identically distributed. Let \(W=\ker M\), \(P_W\) be orthogonal projection, and
\[
D_r(W)=\{y\in W:y+r B_W\subset\operatorname{int}_W(P_WA)\}.
\]
There are \(c_K,C_K>0\) such that for \(0<\varepsilon<1/2\) and \(k\ge C_K\sqrt{n\log(2/\varepsilon)}\),
\[
 \Pr\!\left\{\gamma_W\big(D_{\,c_K k/\sqrt n}(W)\big)\le1-\varepsilon\right\}
 \ \le\ (2/\varepsilon)e^{-c_K k}.
 \tag{1}
\]
In particular, a ball of radius of order \(k/\sqrt n\), not just its center, lies in the projection for at least \(90\%\) of Gaussian centers, with exponentially high probability at the square-root scale. Gaussian rows give the Haar case, while independent Rademacher entries give a finite-support kernel law. Rank deficiency is allowed; \(k\) is the number of rows, not an asserted exact rank.

## 2. The separating mesh at a Gaussian point

Put \(h_A(u)=\sup_{a\in A}\langle u,a\rangle\), with \(+\infty\) allowed. Since \(A\) has nonempty interior, for each \(W\) the closure of \(P_WA\) has the same relative interior as \(P_WA\). This standard convex fact also follows by approximating vertices of any small simplex inside the closure by points of the convex set. We will use supporting inequalities for the closed convex projection without requiring the projection itself to be closed.

For \(r\ge0\), \(x\in\mathbb R^n\), define the compact (possibly empty) spherical mesh
\[
 T_r(x)=\{u\in S^{n-1}: h_A(u)\le\langle u,x\rangle+r\}.
\]
The support function is lower semicontinuous, so this mesh has closed graph in \((x,u)\). If \(T_r(x)\cap W=\varnothing\), lower semicontinuity and compactness of \(S^{n-1}\cap W\) give a uniform strict margin above \(r\) in \(h_A(u)-\langle u,x\rangle\) on this sphere (including the case of infinite minimum). The support halfspace characterization then gives \(P_Wx\in D_r(W)\). Define
\[
 w_+(T)=\mathbb E_H\max\{0,\sup_{u\in T}\langle H,u\rangle\},
 \qquad H\sim\gamma_n,
\]
with value zero for the empty mesh. Its integrand for \(T=T_r(x)\) is jointly upper semicontinuous: a sequence of nonnegative maximizing values with positive limiting upper bound admits a converging subsequence of maximizing unit vectors, and the graph is closed. It is dominated by \(\|H\|\), so the width is measurable. For the projected event, \((x,W)\mapsto\operatorname{dist}(P_Wx,\overline{P_WA})\) is Borel by taking an infimum over a fixed countable dense subset of \(A\). The assertion \(P_Wx\in D_r(W)\) is the countable union over \(j\ge1\) of closed-ball inclusions into \(\overline{P_WA}\) at radius \(r+1/j\). Such an inclusion is tested by this distance function on \(P_W x+(r+1/j)P_W v\) for a fixed countable dense set of \(v\) in \(B_{\mathbb R^n}\). The kernel projector is a Borel function of the matrix, for instance by the limit of δ(MᵀM+δI)⁻¹ as δ decreases to zero. Thus the event and the conditional masses used below are measurable even when the rank varies.

For any \(t>0\), \(h\in\mathbb R^n\), the supporting inequalities for \(A\) give
\[
 t\max\{0,\sup_{u\in T_r(x)}\langle h,u\rangle\}
       \le \operatorname{dist}(x+th,A)+r.
 \tag{2}
\]
Indeed the distance is at least \(\langle u,x+th\rangle-h_A(u)\) for every unit \(u\) and is nonnegative. Let \(G,H\) be independent standard Gaussians, independent of \(M\), and set \(F_t(x)=\mathbb E_H\operatorname{dist}(x+tH,A)\). The function \(F_t\) is \(1\)-Lipschitz. Also \(\operatorname{dist}(G,A)=0\) with probability at least \(1/2\); the Gaussian Poincaré inequality gives its variance at most 1, and hence its expectation at most \(\sqrt2\). Using \(G+tH\stackrel d=\sqrt{1+t^2}\,G\), and then Lipschitzness,
\[
 \mathbb E F_t(G)\le \sqrt2+\tfrac12t^2\sqrt n,\qquad
 \Pr\{F_t(G)>\mathbb E F_t(G)+u\}\le e^{-u^2/2}\quad(u\ge0).
 \tag{3}
\]
The second assertion is Gaussian concentration for a 1-Lipschitz function.

## 3. From mesh avoidance to the Gaussian margin

We use [Liaw–Mehrabian–Plan–Vershynin, Theorem 1.4, arXiv:1603.00897v2, p. 3](https://arxiv.org/pdf/1603.00897v2#page=3). For any deterministic nonempty compact \(T\subset S^{n-1}\) and \(v\ge0\), with probability at least \(1-e^{-v^2}\),
\[
 \sup_{u\in T}\left|\|Mu\|-\sqrt{k}\right|
      \le B K^2\big(w(T)+v\big),\qquad
 w(T)=\mathbb E_H\sup_{u\in T}\langle H,u\rangle,
\]
where \(B\) is absolute. (For Gaussian rows alone, [Gordon (1988), Corollary 3.4](https://doi.org/10.1007/BFb0081737) likewise gives the mesh-avoidance step.) In particular pick \(a=a_K>0\) with \(a\le1/8\) and \(2BK^2a\le1/2\). If \(w_+(T)\le a\sqrt{k}\), take \(v=a\sqrt{k}\) to get
\[
 \Pr\{\ker M\cap T\ne\varnothing\}\le e^{-a^2k},
 \tag{4}
\]
also trivially valid for the empty mesh.

Use \(t=a\sqrt{k/n}\), \(r=a^2k/(4\sqrt n)\). From (2)–(3), the exceptional set of ambient Gaussian centers
\[
 B=\{x:w_+(T_r(x))>a\sqrt k\}
\]
has \(\gamma_n(B)\le\varepsilon/2\) as soon as \(a^2 k/(4\sqrt n)-\sqrt2\ge \sqrt{2\log(2/\varepsilon)}\). Indeed \(ta\sqrt k-\mathbb E F_t(G)-r\) is at least \(a^2k/(4\sqrt n)-\sqrt2\). This is ensured by the stated codimension bound for large enough \(C_K\).

Condition on \(G=x\notin B\) and apply (4) to \(T_r(x)\). The expected (over \(M\)) ambient Gaussian mass of good centers whose projections miss \(D_r(W)\) is at most \(e^{-a^2k}\). The ambient bad-center set has the same mass bound \(\varepsilon/2\) for **every** realized \(W\), because \(G\) is independent of \(M\). Also \(P_WG\sim\gamma_W\) for each fixed \(W\). Consequently, if the missing projected mass is at least \(\varepsilon\), the good centers must account for at least \(\varepsilon/2\) of it. Markov on just this good-center contribution proves (1), reducing \(c_K\) if necessary.

There is also a deterministic incidence-cover interpretation of this last step: on every bad subspace the mesh-incidence indicators \(1_{\{W\cap T_r(x)\ne\varnothing\}}\) of the good centers integrate to at least \(\varepsilon/2\) with respect to \(\gamma_n(dx)\), and every such mesh has \(w_+\le a\sqrt k\). Thus this argument applies to any subspace law with a uniform bound on avoidance failure for these meshes, independently of the matrix realization.

## 4. The radius order cannot be increased

Take \(A=B_{\mathbb R^n}(0,R_n)\) with \(\gamma_n(A)=3/4\). For every \(m\)-dimensional \(W\), \(D_r(W)\) is the open ball of radius \(R_n-r\) when positive. For each fixed \(p\in(0,1)\), the \(p\)-quantile of the norm of a standard Gaussian in dimension \(d\) is \(\sqrt d+O_p(1)\) uniformly in \(d\ge1\), for example by Chebyshev for its chi-square. Hence \(\gamma_W(D_r(W))\ge9/10\) requires
\[
 r\le\sqrt n-\sqrt m+O(1)\le k/\sqrt n+O(1)
 \qquad(m\ge n-k).
\]
This shows the optimal order of the *margin* uniformly in \(A\) for \(k\ge C\sqrt n\). It does not claim an optimal leading constant. The already-known ordinary no-margin Haar sharpness is Ouimet's, as credited above.