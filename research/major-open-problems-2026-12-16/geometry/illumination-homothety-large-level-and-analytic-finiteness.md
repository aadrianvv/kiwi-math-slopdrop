# Repeated homothetic illumination: large planar levels and finiteness for analytic support

For a convex body \(K\subset\mathbf R^d\), \(d\ge2\), write \(K^\delta=\{x:J_K(x)\le\delta\}\), where \(J_K(x)=|\operatorname{conv}(K\cup\{x\})|-|K|\) and \(\delta>0\). A homothetic level means \(K^\delta=z+\mu K\) for some \(z\in\mathbf R^d,\mu>0\), with no shared-center assumption.

**Theorem.** (i) In the plane, if \(K\) has homothetic levels for an unbounded sequence of \(\delta\), then \(K\) is an ellipse, without any regularity assumptions. Thus each nonellipse has no homothetic levels above a body-dependent threshold. (ii) In any dimension, a convex body with real-analytic support function is either an ellipsoid or has only finitely many homothetic levels. Strict positivity of curvature is not assumed. (iii) In any dimension, with no regularity assumptions, all levels are homothetic if and only if \(K\) is an ellipsoid.

This is a repeated-level result for the illumination arm of [Werner–Ye, generalized homothety conjecture, §4](https://arxiv.org/pdf/0911.0642#page=15) and [Horváth–Lángi, Question 1](https://link.springer.com/article/10.1007/s10711-022-00673-y). It does not decide the general single-level problem. [Jerónimo–Castro (2015), Theorem 1](https://ems.press/content/serial-article-files/45535#page=3) proves the planar all-level theorem for strictly convex \(C^1\) bodies with fixed center. [Stancu (2009), Corollary 3.3](https://doi.org/10.4153/CMB-2009-049-0) and [Werner–Ye, Theorem 4(i)](https://arxiv.org/pdf/0911.0642#page=16) already exclude sufficiently small homothetic levels in the \(C^2_+\) class; the smooth small-level regime is not claimed as new here. The large-level planar exclusion and analytic finiteness are the distinct scopes here. In dimensions \(d\ge3\), the unrestricted-body all-level implication also follows from [Zhang's November 2026 polar projection theorem](https://arxiv.org/abs/2611.17926) and the large-level limit in §1; §3 gives a separate direct argument. Zhang's theorem excludes the planar case. The excluded minimal homothetic-hull sublevel is tautological; the transfer to nonminimal sublevels of \(G_{K,\lambda}\) for \(0\le\lambda<1\) is Horváth–Lángi's Lemma 2.

## 1. Hinge formula and large-level normalization

Translate an interior point of \(K\) to \(0\), and write \(h=h_K>0\) and \(S=S_K\) for its support function and surface-area measure. We use
\[
 J_K(x)=\frac1d\int_{S^{d-1}}(x\cdot n-h(n))_+\,dS(n).
 \tag{1}
\]
For a polytope this is the sum of the pyramid volumes over facets visible from \(x\), with disjoint interiors. For an arbitrary convex body pass to inscribed polytopes converging in Hausdorff distance, using weak continuity of surface-area measures, uniform convergence of the support functions, and volume continuity for the convex hulls.

The difference between (1) and \(L(x)=d^{-1}\int (x\cdot n)_+\,dS(n)\) is uniformly bounded in absolute value by \(d^{-1}\int h\,dS=|K|\), and \(J_K\le L\). Since \(\int n\,dS(n)=0\), Cauchy's projection formula gives \(L(tu)=t b_K(u)/d\) for \(t\ge0\), where \(b_K(u)=|K|_{u^\perp}\) denotes the \((d-1)\)-volume of the orthogonal projection. It is positive in every direction. Thus the unit sublevel \(D=\{L\le1\}\) is centrally symmetric, and
\[
 \delta D\subset K^\delta\subset(\delta+|K|)D .
 \tag{2}
\]
Consequently \(\delta^{-1}K^\delta\to D\). If \(K^{\delta_j}=z_j+\mu_jK\) with \(\delta_j\to\infty\), volume convergence gives \(\mu_j/\delta_j\to (|D|/|K|)^{1/d}>0\); the vectors \(z_j/\delta_j\) are bounded since \(0\in K\). Along a convergent subsequence, \(D\) is a positive homothet of \(K\), so \(K\) is centrally symmetric. Recenter its symmetry at \(0\). Then \(J_K\) is even by (1), so all its homothetic levels have \(z_j=0\) by uniqueness of the center of symmetry. Moreover if \(r(u)\) is the radial function of \(K\), the same limit gives
\[
 r(u)b_K(u)/d=C \quad\text{for all }u\in S^{d-1}
 \tag{3}
\]
for a constant \(C>0\).

For later use, \(K^\delta\) depends continuously on \(\delta>0\) in Hausdorff distance, and \(K^\delta\to K\) as \(\delta\downarrow0\). In fact \(J_K\) is continuous and coercive by (1)–(2), is zero exactly on \(K\), and increases strictly on each ray once it is positive: for \(q>1\), \((q a-h)_+\ge q(a-h)_+\) since \(h>0\), so \(J_K(qx)\ge q J_K(x)\). This also ensures \(\partial K^\delta=\{J_K=\delta\}\) for every \(\delta>0\).

## 2. Arbitrary planar body: the curvature measure from the next term

Assume now \(d=2\) and there is an unbounded homothetic sequence. Let \(R\) denote rotation by \(\pi/2\). By symmetry and (3), \(r(Rn)h(n)=C\). Pairing \(n\) and \(-n\) in (1), and using \((a-b)_+=a-b+(b-a)_+\), gives the exact identity
\[
 J_K(t r(u)u)=tC-\frac{|K|}{2}+E_t(u),\qquad
 E_t(u)=\frac14\int(h(n)-t r(u)|u\cdot n|)_+\,dS(n).
 \tag{4}
\]
In particular \(E_{\mu_j}\) is constant in \(u\) along the homothetic sequence \(\mu_j\to\infty\).

We claim, as weak convergence of finite measures on the circle, that
\[
 tE_t(u)\,d\theta(u)\ \longrightarrow\ \frac{1}{2C}R_*(h^3\,dS).
 \tag{5}
\]
Indeed, for each fixed \(n\) the positive part in (4) is supported on two arcs of length \(O_K(t^{-1})\) around \(\pm Rn\), since \(r\) is bounded away from zero. For any continuous test \(\varphi\), set \(u\) at angular displacement \(s/t\) from a center \(u_0=\pm Rn\). Then \(t|u\cdot n|\to |s|\) and \(r(u)\to r(u_0)\), while the rescaled integration interval is uniformly bounded. That arc's limit is \(\varphi(u_0)\int_{\mathbf R}(h(n)-r(u_0)|s|)_+ds=\varphi(u_0)h(n)^2/r(u_0)\). Apply Fubini and dominated convergence with the uniform bounds; symmetry \(r(-u)=r(u)\), \(S(-A)=S(A)\) and (3) give (5). This reasoning does not assume absolute continuity of \(S\).

Since the left side in (5) is a constant multiple of \(d\theta\) at \(t=\mu_j\), its nonzero limit has the same property. Hence \(h^3\,dS=a\,d\theta\), some \(a>0\). The planar identity \(dS=(h+h'')\,d\theta\) in distributions follows by smooth support approximation (or the usual support parametrization). Thus \(h''=a h^{-3}-h\) distributionally. The right side is continuous, so integrating twice shows that \(h\) is \(C^2\) and satisfies the equation pointwise. Choose the positive definite matrix \(M\) with \(M_{11}=h(0)^2\), \(M_{12}=h(0)h'(0)\), and \(M_{22}=(a+M_{12}^2)/M_{11}\). Its elliptical support function \(g(\theta)=\sqrt{(\cos\theta,\sin\theta)M(\cos\theta,\sin\theta)^T}\) satisfies \(g+g''=(\det M)g^{-3}\) by differentiation and matches \(h,h'\) at zero. ODE uniqueness on the positive half-line gives \(h=g\).

## 3. All levels in every dimension: a quadratic statistic

If all levels are homothetic, §1 fixes the common center at \(0\). For any \(t>1\), choose \(p\in\partial K\) and set \(\delta=J_K(tp)>0\); the unique centered homothetic level through \(tp\) has factor \(t\). Hence \(J_K(tp)\) is independent of \(p\in\partial K\) for every \(t\ge1\). For \(a=p\cdot n/h(n)\le1\), direct integration gives
\[
 \int_1^\infty(ta-1)_+\frac{dt}{t^3}=\tfrac12(a_+)^2 .
\]
Apply Tonelli to (1) and use symmetry in \(n\). The result is that \(p^TMp\) is constant on \(\partial K\), where \(M=\int nn^T h(n)^{-1}\,dS(n)\). This matrix is positive definite: in any nonzero direction Cauchy's positive projection integral implies \(\int |p\cdot n|\,dS>0\), hence \(\int (p\cdot n)^2h^{-1}\,dS>0\). The boundary, and thus the body by radial parametrization, is an ellipsoid. Conversely, for a ball all positive levels are concentric balls by rotational invariance, and invertible affine images preserve the construction after rescaling \(\delta\) by the absolute determinant.

## 4. Analytic-support bodies have no accumulation of exceptions

Suppose \(h\) is real analytic. Put \(A(n)=\nabla_{S^{d-1}}^2h(n)+h(n)I\) on the tangent space, and \(f(n)=\det A(n)\). The support Hessian \(A\) is positive semidefinite and \(dS=f\,d\sigma\). The density formula, standard for positive definite \(A\), extends by adding \(\varepsilon B_2^d\) and taking limits. The analytic function \(f\) is nonnegative, with positive integral, so its positive set is open dense. On that set \(p(n)=h(n)n+\nabla h(n)\) is a regular positively curved boundary point (the positive definite derivative \(A(n)\) gives the inverse Gauss map locally). At every direction, differentiability of \(h\) gives the unique point \(p(n)\) supporting there.

**Analytic dependence.** For \(x\notin K\) the horizon \(F_x(n)=x\cdot n-h(n)=0\) is transverse on the sphere: a vanishing tangential derivative there would give \(x=p(n)\in K\). Consequently (1) is real analytic locally in \(x\notin K\). Likewise, for fixed \(p\in\partial K\), the function
\[
 G_p(s)=\frac1d\int(p\cdot n-s h(n))_+ f(n)\,d\sigma(n)
 \tag{6}
\]
is real analytic locally at each \(0\le s<1\): at \(s=0\) the horizon is an equator, and at \(0<s<1\) the same transversality follows from \(p/s\notin K\). Here is a justification of the integrations across the moving positive part. At a fixed parameter, take a collar of its compact regular horizon, with transverse coordinate equal to the fixed defining function (e.g. use the flow of its analytic gradient divided by its squared length). The varying zero is an analytic graph in this coordinate by the analytic implicit function theorem. Integrate the analytic integrand and analytic Jacobian from the graph to the positive collar end. Compactness gives uniform complex parameter neighborhoods on finitely many charts; one may use fixed partition weights on the horizon, independent of transverse coordinate and parameter. Off the collar the sign is fixed. The resulting integrals of analytic functions over a fixed compact base are analytic. In particular \(\nabla J_K(x)\ne0\) off \(K\), since its scalar product with \(x\) is \(d^{-1}\int_{\{F_x>0\}} x\cdot n\,dS(n)>0\) by \(h>0\) and \(J_K(x)>0\).

**No accumulation at infinity unless ellipsoidal.** If the homothetic levels are unbounded, §1 implies central symmetry and fixes the center. For \(s_j=1/\mu_j\to0\), \(G_p(s_j)=s_j\,J_K(\mu_j p)\) is independent of \(p\). By (6) and the real-analytic identity theorem all \(G_p\) agree on \([0,1)\). Hence \(J_K(tp)\) is independent of \(p\) for every \(t>1\); the argument in §3 applies.

**No interior accumulation unless ellipsoidal.** The set of homothetic levels is closed in \((0,\infty)\): the ratios of fixed widths determine \(\mu\), coordinate support differences determine \(z\), and support functions are continuous with the level. Suppose distinct homothetic levels accumulate at \(\delta_0>0\), itself then homothetic. Pick \(d+1\) good directions \(n_i\) with the vectors \((h(n_i),n_i)\) linearly independent. They exist since good directions are dense and an identity \(a h(n)+b\cdot n=0\) on the sphere, with \(h>0\), must have \(a=0,b=0\). At these directions \(K^{\delta_0}\) has a unique, positively curved support point by homothety. Near \(\delta_0\) the support function of \(K^\delta\) in each \(n_i\) is analytic: solve \(\nabla J_K(x)=v n_i,\ J_K(x)=\delta\) for \(x,v\) by the bordered implicit function theorem. Its linearization is invertible because the Hessian of \(J_K\) on \(n_i^\perp\) is positive definite (it gives the second fundamental form up to the positive gradient magnitude). Any support points of nearby levels tend to the unique one at \(\delta_0\) by compactness, so the analytic solution actually gives the support points.

Solve \(h_{K^\delta}(n_i)=\mu(\delta)h(n_i)+z(\delta)\cdot n_i\) for analytic \(\mu,z\) near \(\delta_0\). They agree with the actual coefficients at the accumulating levels. For each \(p\in\partial K\), \(J_K(z(\delta)+\mu(\delta)p)-\delta\) is analytic on a common neighborhood of \(\delta_0\), since the candidate boundary at \(\delta_0\) has positive distance from \(K\). Its zeros accumulate there, so it vanishes throughout the neighborhood. Thus the candidate body's boundary lies in \(\partial K^\delta\), and both bodies coincide (compare their intersections with rays from a common interior point of the candidate). Every interior accumulation point is therefore interior to the homothetic-level set. Any nonempty interval of homothetic levels then extends to all of \((0,\infty)\): a finite positive endpoint of a maximal such interval would itself be an accumulation point and could not be an endpoint. By §3 this case is ellipsoidal.

**No accumulation at zero unless ellipsoidal.** For a homothety \(K^{\delta_j}=\mu_j K+z_j\supset\operatorname{int}(K)\) with strict containment \(K\subset\operatorname{int}K^{\delta_j}\), widths give \(\mu_j=1+\varepsilon_j>1\), and its center \(y_j=-z_j/\varepsilon_j\) belongs to \(\operatorname{int}K\) because \(h(n)-y_j\cdot n>0\) in every direction. If \(\delta_j\downarrow0\), §1 implies \(\varepsilon_j\to0\), and we can suppose \(y_j\to y\in K\). Fix \(n\) with \(f(n)>0\) and write \(p=p(n)\) and \(x_j=p+\varepsilon_j(p-y_j)\in\partial K^{\delta_j}\). The function \(h(n')-p\cdot n'\) has its only zero at \(n\): if two distinct normals supported at \(p\), so would their whole short geodesic arc, contradicting positive definiteness of its Hessian \(A(n)\) at \(n\). Antipodal normals at \(p\) are impossible for full-dimensional \(K\). Hence the integral in (1) is localized to \(n'\) near \(n\). In a normal chart with tangent variable \(\xi\), that function is \(\xi^TA(n)\xi/2+o(|\xi|^2)\); positive definiteness and the \(O(\varepsilon_j)\) displacement localize further to \(|\xi|\le C_n\sqrt{\varepsilon_j}\). Substituting \(\xi=\sqrt{\varepsilon_j}\eta\) and applying dominated convergence gives
\[
 \frac{\delta_j}{\varepsilon_j^{(d+1)/2}}\ \longrightarrow\
 c_d\,\sqrt{f(n)}\,\big(h(n)-y\cdot n\big)^{(d+1)/2}.
 \tag{7}
\]
Indeed the limit integral is \(f(n)/d\) times \(\int_{\mathbf R^{d-1}}(h(n)-y\cdot n-\eta^TA(n)\eta/2)_+\,d\eta\); its determinant factor is \(f(n)^{-1/2}\). At a good direction with positive \(h(n)-y\cdot n\), which exists by denseness and positive width, (7) gives a positive limit independent of \(n\). By continuity, \(f(n)(h(n)-y\cdot n)^{d+1}\) is a positive constant on the entire sphere. In particular \(y\in\operatorname{int}K\) and \(f>0\); \([K-y]\) obeys [Petty's constant centroaffine curvature criterion, as recalled in Stancu Lemma 2.6](https://doi.org/10.4153/CMB-2009-049-0), so it is an ellipsoid.

If a nonellipsoid with analytic support had infinitely many homothetic levels, a subsequence would accumulate at zero, infinity, or inside \((0,\infty)\); all three cases have now been excluded. Targeted searches for large illumination homothety and analytic finite exceptional levels found the cited planar all-level and small-level precedents, but no exact prior for these scopes.
