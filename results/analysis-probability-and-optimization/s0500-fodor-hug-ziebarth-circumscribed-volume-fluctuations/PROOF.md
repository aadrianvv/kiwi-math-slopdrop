# Exact variance and Gaussian fluctuations of smooth circumscribed random volumes

Research candidate, 19 Dec 2026. A companion to the large-volume correction for Poisson hyperplane cells. In the exact fixed-count isotropic model of [Fodor, Hug and Ziebarth, The volume of random polytopes circumscribed around a convex body (2016), Theorems 1.1–1.3](https://arxiv.org/pdf/1409.8105#page=2), their results include the mean equivalent, variance upper order, and a strong law. Under \(C^2_+\) regularity we obtain the positive variance equivalent and the Gaussian law, also with anisotropic sampling and for intensifying Poisson \(K\)-cells. There is also an exact local covariance for angularly weighted volumes.

**Theorem.** Let \(K\subset\mathbb R^d\), \(d\ge2\), be \(C^2_+\), with the origin interior. Write \(h\) for its support function, \(\kappa(x)\) for its Gauss curvature, and \(\nu(x)\) for its boundary normal. Parametrize the halfspaces containing \(K\) by
\[
  H^-(u,a)=\{x:x\cdot u\le h(u)+a\},\qquad u\in S^{d-1},\quad a>0.
\]
Use either of these models:
* The uncapped intersection \(T_n\) of the halfspaces of a Poisson process with intensity \(n f(u)\,d\mathcal H^{d-1}(u)\,da\), where \(f>0\) is continuous.
* The intersection \(T_n\) of \(K+B^d\) with \(n\) independent halfspaces, whose probability density \(q(u,a)\) on \(S^{d-1}\times(0,1)\) with respect to the same product measure is continuous on the closed strip and positive at \(a=0\). Set \(f(u)=q(u,0)\). The same results hold for its Poissonized version with intensity \(n q\) and the same cap \(K+B^d\).

For a continuous test \(g\) on \(S^{d-1}\), let
\(V_g(T)=\int_{T\setminus K}g(\nu(x_K(y/|y|)))\,dy\),
where \(x_K(w)\) is the intersection of \(\partial K\) with the ray of direction \(w\). In particular \(V_1\) is the excess volume. Put \(p=(d+3)/(d+1)\). For finitely many tests the vector of centered \(V_g(T_n)\), multiplied by \(n^{p/2}\), converges to a centered Gaussian vector with covariance form
\[
 \mathcal V(g_1,g_2)=
   v_d\int_{\partial K}
   g_1(\nu(x))g_2(\nu(x))\,f(\nu(x))^{-p}
   \kappa(x)^{-(d+2)/(d+1)}\,d\mathcal H^{d-1}(x).
 \tag{1}
\]
The covariance multiplied by \(n^p\) converges to the same form. In particular the variance is equivalent to \(n^{-p}\mathcal V(1,1)>0\). The universal constant \(v_d\) is the integrated covariance of the explicitly specified envelope in §2. For the matched Blaschke density \(f(u)=\gamma \det(\nabla^2_S h+h I)/S(K)\), the volume variance coefficient simplifies to
\[
 v_d (S(K)/\gamma)^p \int_{\partial K}\kappa(x)^{1/(d+1)}\,d\mathcal H^{d-1}(x).
 \tag{2}
\]
The centering here is the true expectation, not its first equivalent.

## 1. Radial excess at boundary scale

Set \(m=d-1\), \(\epsilon=n^{-1/(d+1)}\), and \(A(u)=\nabla^2_S h(u)+h(u)I\). Let \(x(u)\) be the boundary point with normal \(u\), put \(w(u)=x(u)/|x(u)|\), and \(c(u)=u\cdot w(u)>0\). The normal and radial parametrizations are bi-Lipschitz by the \(C^2_+\) hypothesis and compactness. Write
\[
 M_n(u)=c(u)\epsilon^{-2}\big[\rho_{T_n}(w(u))-\rho_K(w(u))\big].
\]
In either Poisson model, an excess threshold \(z\) in the unscaled radial coordinate is tested by emptiness of the set of normals \(v\) and offsets
\[
 0<a< [z\,v\cdot w(u)-(h(v)-x(u)\cdot v)]_+ .
 \tag{3}
\]
In the capped model an additional deterministic cutoff occurs at the radial bound of \(K+B^d\), and does not affect sufficiently small \(z\). The nonnegative support gap in (3) is uniformly comparable to \(\operatorname{dist}(u,v)^2\); near \(u\) its Hessian is \(A(u)\), and away from \(u\) use compactness and its unique zero. Thus the normals involved at clearance \(z\) are within \(C\sqrt z\) of \(u\). For small \(z\), the mean intensity in (3) is comparable to \(n z^{(d+1)/2}\), by the upper bound and by integrating a smaller normal cap where the permitted offset length is at least \(c z\). A fixed positive normal cap gives the tail \(\exp(-c n z)\) beyond a small fixed clearance in the uncapped model. In the capped model the tail is \(O(e^{-c n})\) beyond that clearance, and vanishes beyond a fixed deterministic clearance. All fixed moments of \(M_n\) are therefore bounded uniformly. More precisely, for each fixed power \(j>0\) and \(1\le T\le\eta\epsilon^{-2}\) with a small fixed \(\eta\),
\[
 \mathbb E[(1+M_n(u)^j)\mathbf1_{\{M_n(u)>T\}}]
 \le C_j e^{-c_j T^{(d+1)/2}} .
 \tag{4}
\]
This follows by integrating the tail up to \(\eta\epsilon^{-2}\) and then using the larger-clearance bound, whose contribution is \(O(e^{-c'n})\). The truncated score \(\min(M_n(u),T)\) depends only on the process within angular distance \(C\epsilon\sqrt T\) of \(u\).

The normal area identities are \(d\mathcal H^{d-1}(x(u))=(\det A(u))\,d\mathcal H^{d-1}(u)\), and \(d\mathcal H^{d-1}(x_K(w))=\rho_K(w)^{d-1}(u\cdot w)^{-1}d\mathcal H^{d-1}(w)\). Polar integration of \(V_g\), followed by the binomial expansion and \(x(u)\cdot u=h(u)\), gives the exact formula
\[
 \epsilon^{-2}V_g(T_n)=\int g(u)\det A(u)\,P_{n,u}(M_n(u))\,d\mathcal H^{d-1}(u),
 \quad
 P_{n,u}(x)=\sum_{j=1}^d\frac{\binom dj}{d}
        \left(\frac{\epsilon^2}{h(u)}\right)^{j-1}x^j.
 \tag{5}
\]
Its first coefficient is one and later coefficients vanish uniformly as \(n\to\infty\).

## 2. Two-point law and exact covariance

Fix a normal \(u\) and tangent vector \(v\), and let \(u'=\exp_u(\epsilon v)\). In local coordinates for proposed normals \(\exp_u(\epsilon z)\), use normalized offset \(b=a/\epsilon^2\). The Poisson intensity in these variables tends to \(f(u)\,dz\,db\), since \(n\epsilon^{m+2}=1\). In the threshold set (3) at \(u'\), divide its upper limit by \(\epsilon^2\). The gap expands uniformly for bounded \(z,v\) to \(\tfrac12(z-v)\cdot A(u)(z-v)\), and the ratio of \(v_{\rm normal}\cdot w(u')\) to \(c(u')\) tends uniformly to one. The threshold set thus limits to
\[
 C_u(v,t)=\{(z,b):0<b<t-\tfrac12(z-v)\cdot A(u)(z-v)\}.
\]
It is bounded for fixed \(v,t\). The same expansion at \(u\), and the exact joint void formula obtained by taking the union of the two test sets, show joint convergence of \(M_n(u),M_n(u')\) to \(U_u(0),U_u(v)\), respectively, where
\[
 U_u(v)=\inf_{(z,b)\in \Pi_u} \{b+\tfrac12(z-v)\cdot A(u)(z-v)\},
\]
and \(\Pi_u\) is Poisson on \(\mathbb R^m\times\mathbb R_+\) of intensity \(f(u)\,dz\,db\). Boundaries of the limiting test sets have zero Lebesgue measure. Uniform moments in (4) yield convergence of second mixed moments, also with \(P_{n,u}\) and \(P_{n,u'}\) applied as in (5).

For domination at separation \(R=\operatorname{dist}(u,u')/\epsilon\), truncate both variables at \(T=\delta R^2\), for \(\delta>0\) so small that their two angular dependency neighborhoods are disjoint and \(T\le\eta\epsilon^{-2}\) for all \(R\le\pi/\epsilon\). When \(T\ge1\) the truncated variables are independent; (4), uniform polynomial coefficients, and Cauchy–Schwarz bound the covariance of the untruncated polynomial scores by \(C e^{-c R^{d+1}}\). Bounded \(R\) uses the uniform second moments. In integrating the covariance of (5), change the second normal to \(\exp_u(\epsilon v)\); the angular Jacobian divided by \(\epsilon^m\) tends to one and is bounded by one on the injectivity ball. Dominated convergence therefore gives the limit covariance of the normalized volume probes:
\[
 \lim_{n\to\infty}\epsilon^{-(m+4)}
 \operatorname{Cov}(V_{g_1}(T_n),V_{g_2}(T_n))
 =
 \int g_1(u)g_2(u)\det A(u)^2
    \int_{\mathbb R^m}\operatorname{Cov}(U_u(0),U_u(v))\,dv\,d\mathcal H^{d-1}(u).
 \tag{6}
\]
Here \(\epsilon^{-(m+4)}=n^p\).

Let \(U_*(v)\) be the envelope with the identity quadratic form and unit intensity on \(\mathbb R^m\times\mathbb R_+\), and let \(v_d=\int\operatorname{Cov}(U_*(0),U_*(v))\,dv\). The same angular-distance truncation for the fixed paraboloid proves integrability. This constant is positive: the covariance of the envelopes is the integral over their two positive thresholds of the covariance of the two void indicators. The latter is \(e^{-|C_1|-|C_2|}(e^{|C_1\cap C_2|}-1)\), nonnegative and strictly positive on a set of thresholds of positive measure for each finite \(v\).

The transform \(z\mapsto A(u)^{1/2}z\) changes the intensity to \(F=f(u)/\sqrt{\det A(u)}\). Then the transform \((z,b)\mapsto(F^{1/(d+1)}z,F^{2/(d+1)}b)\) gives unit intensity and preserves the paraboloid relation up to the factor \(F^{2/(d+1)}\). Thus the inner covariance integral in (6) is \(v_d(\det A(u))^{-1/2} F^{-p}\). Substituting \(d\mathcal H^{d-1}(x)=(\det A(u))\,d\mathcal H^{d-1}(u)\) and \(\kappa(x)=(\det A(u))^{-1}\) yields (1); the matched density reduces it to (2).

## 3. Gaussian limit in the Poisson models

Truncate the score \(M_n\) at \(T=\log n\). The \(L^2\) error of the integral in (5) is smaller than every power of \(n^{-1}\) by (4) and the integral Cauchy–Schwarz inequality, so centering and normalization are unaffected. Partition the sphere into nearest-center cells at a maximal \(\epsilon\)-separated set. There are \(O(\epsilon^{-m})\) cells, each of diameter \(O(\epsilon)\) and area \(O(\epsilon^m)\). The truncation makes the centered integral over each cell depend only on a normal neighborhood of radius \(O(\sqrt{\log n}\,\epsilon)\), so a dependency graph of maximum degree \(O((1+\sqrt{\log n})^m)\) follows from packing. Each centered block is bounded by \(O(\epsilon^m(\log n)^d)\) by (5). For any fixed \(r\ge3\), the \(r\)th cumulant of their sum is bounded by \(C_r\) times the number of connected \(r\)-tuples in the dependency graph (repeated entries allowed) times the \(r\)th power of the block bound. After division by \(\epsilon^{mr/2}\), this is \(O_r(\epsilon^{m(r/2-1)}\operatorname{polylog} n)=o(1)\). The second cumulant converges by (6) and the truncation bound. The Gaussian moment method proves convergence for each linear combination of tests, hence joint convergence.

## 4. Fixed-count \(L^2\) transfer

Use a common independent sequence of halfspaces of density \(q\), and an independent Poisson \(N\) of mean \(n\). Let \(b_n=\lceil\sqrt n\log n\rceil\). The event \(|N-n|>b_n\) has superpolynomially small probability; all volumes here are capped. Otherwise the volume difference is bounded in absolute value by the decrease \(\Delta\) between using \(n-b_n\) and \(n+b_n\) halfspaces, multiplied by \(\|g\|_\infty\) for a weighted probe.

For a point \(y\in(K+B^d)\setminus K\), let \(C_y\) be its excluding set of halfspaces and \(p_y=q(C_y)\). Put \(z_y=|y|-\rho_K(y/|y|)\) and \(u_y\) the normal at the corresponding radial boundary point. Near the boundary \(p_y\asymp z_y^{(d+1)/2}\) by (3), and that set has normals within \(C\sqrt{z_y}\) of \(u_y\); away from the boundary \(p_y\ge c>0\). With \(b=2b_n\) fresh halfspaces, avoidance by the old sample and a union bound over either one or two fresh indices give
\[
 \mathbb E\Delta^2\le
 \iint e^{-c n(p_y+p_{y'})}
 \big[b\,q(C_y\cap C_{y'})+b^2p_y p_{y'}\big]\,dy\,dy' .
 \tag{7}
\]
Indeed the old sample must avoid \(C_y\cup C_{y'}\), of mass at least \((p_y+p_{y'})/2\), and the two fresh hits can use the same or distinct indices. The \(dy\) volume in a fixed radial collar has bounded density in \((u_y,z_y)\) coordinates, by the radial and Gauss maps. Writing \(\alpha=2/(d+1)\), substitution \(z_y=n^{-\alpha}t\) bounds \(\int p_y e^{-cn p_y}\,dy\) by \(C n^{-1-\alpha}\), so the second contribution in (7) is \(O(b^2 n^{-2-2\alpha})\).

For the first contribution, both clearances may be taken sufficiently small after an exponentially small error. Overlap requires
\(\operatorname{dist}(u_y,u_{y'})\le C(\sqrt{z_y}+\sqrt{z_{y'}})\), and its mass is at most \(\min(p_y,p_{y'})\). After substituting the two normalized clearances \(t,t'\) as above, the permitted second angular region has area at most \(C n^{-m/(d+1)}(\sqrt t+\sqrt{t'})^m\); the overlap mass is at most \(C n^{-1}\min(t,t')^{(d+1)/2}\). The remaining polynomial factors are integrable against \(e^{-c(t^{(d+1)/2}+t'^{(d+1)/2})}\). Including both clearance Jacobians gives \(O(b n^{-2-\alpha})\), since \(m/(d+1)=1-\alpha\). Both terms in (7) are \(o(n^{-1-\alpha})\) at the chosen \(b\). Thus \(n^{p/2}(V_g(T_N)-V_g(T_n))\to0\) in \(L^2\), also after centering. This transfers (1) and the Gaussian vector law exactly at fixed count.

**Priority and scope.** The isotropic fixed-count model here is Fodor–Hug–Ziebarth's \(K^{(n)}\cap K_1\) with \(q=1/\mathcal H^{d-1}(S^{d-1})\); they give the variance upper order, including their more general weighted statements (see Theorems 1.2 and 4.2). Fodor–Hug–Ziebarth already use polarity to turn the circumscribed weighted-volume problem into an inscribed weighted mean-width functional. For a ball, the support-defect and mean-width limit theory of [Calka–Schreiber–Yukich, arXiv:0912.4339](https://arxiv.org/abs/0912.4339) is close prior and leads to the spherical calculation by polar Taylor expansion. The general smooth-body, anisotropic covariance and exact fixed-count transfer are the focus here. The weighted *volume* central limit theorem for inscribed polytopes in [Besau–Thäle, arXiv:1909.05607, Theorem 2.1](https://arxiv.org/pdf/1909.05607#page=8) is adjacent but does not directly transfer to this circumscribed **volume** by polarity: the volume of a polar is an integral of negative powers of the original body's support function. [Hug–Schneider 2024, Chapter 15](https://link.springer.com/chapter/10.1007/978-3-031-54104-9_15) contains the prescribed-\(K\)-cell mean volume asymptotic. The claims here are the exact variances and covariance form and the ensuing fluctuation limits; no bound for nonsmooth curvature or arbitrary anisotropy is claimed.
