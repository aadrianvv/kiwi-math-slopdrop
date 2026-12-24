# Spatial random-hull volume fluctuations: affine-surface-area white noise

Research proof, 19 December 2026. A spatial companion to the existing random-hull affine-area covariance and Gaussian-approximation results, not another solution of Van Vu's scalar CLT question.

Let \(K\subset\mathbb R^d\), \(d\ge2\), be any volume-one convex body with \(0\in\operatorname{int}K\). For \(x\ne0\) let \(p(x)\) be its radial boundary anchor. For either a fixed-size or a Poisson-mean-\(n\) uniform hull \(P_n\subset K\), and bounded real Borel \(g\) on \(\partial K\), set
\[
 X_n(g)=\int_{K\setminus P_n} g(p(x))\,dx,\qquad
 \nu_K(dp)=\kappa_K(p)^{1/(d+1)}\,d\mathcal H^{d-1}(p),\qquad \gamma=\frac{d+3}{d+1}.
\]
**Theorem.** There is a dimension-only constant \(v_d\in(0,\infty)\) such that, for every such \(K\) and \(g,h\),
\[
 n^\gamma\operatorname{Cov}\big(X_n(g),X_n(h)\big)\ \longrightarrow\ 
 v_d\int_{\partial K}gh\,d\nu_K. \tag{1}
\]
The centered fields \(n^{\gamma/2}(X_n-\mathbb E X_n)\) converge in finite-dimensional distributions to Gaussian white noise of control measure \(v_d\nu_K\), meaning a centered Gaussian family on bounded Borel tests with covariance (1). In particular \(\operatorname{Var}|P_n|\sim v_d\,\Omega(K)n^{-\gamma}\) whenever \(\Omega(K)=\nu_K(\partial K)>0\). When \(\Omega(K)=0\), (1) gives a zero limit at this scaling; it does not assert a standardized CLT or determine the smaller variance order. For volume \(V\ne1\), the same statements hold with \(n\) in the normalization replaced by \(n/V\).

[Calka–Schreiber–Yukich 2013, §§7–8 and Theorem 8.1](https://arxiv.org/pdf/0912.4339#page=55) already give exact variance and Brownian sheet limits for radial defect volumes in the Poisson ball, and use the paraboloid limit geometry. [Calka–Yukich 2014, Theorems 1.1–1.2 and 2.1](https://www.lehigh.edu/~jey0/CY1.pdf#page=2) give affine-surface-area variance limits for face measures of smooth positively curved bodies. [Pardon 2011](https://doi.org/10.1214/10-AOP568) gives the standardized scalar volume CLT for every planar body. On this repository's main branch, [R285, Theorem 1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/PROOF.md) already gives the unweighted volume/face-vector covariance limit for every fixed convex body in both models, including the zero-affine-area case. Thus the scalar constant $v_d$ here equals its missing-volume diagonal entry $(\Gamma_d)_{00}$ (compare volume-one balls); the scalar equivalent is not new. [R551, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md) already gives the standardized scalar volume CLT for uniform samples in every convex body by a stronger joint approximation. The new scope in (1) is spatial covariance and Gaussian finite-dimensional limits for arbitrary bounded radial boundary tests, without a boundary regularity hypothesis, in both sampling models. The limiting independence of disjoint macroscopic regions is part of this spatial conclusion; this note does not claim process-level tightness. We use [R191 §§2–4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) and the localized variance and fixed-count coupling of the companion (an alternate scalar proof in its narrower class), rather than assuming smooth-body stabilization uniformly on the nonsmooth boundary.

## 1. Good boundary sets and exponential covariance bounds

We use the sets \(E_j\) of the companion §3: points \(p\) having an inner tangent ball of radius \(j^{-1}\) and containing tangent ball of radius \(j\) coaxial with the inward normal. They increase, with \(\nu_K(\partial K\setminus E_j)\downarrow0\). On fixed \(E_j\), its cap localization implies the following strengthening of the support bound. Let the notation \(x=(1-\ell)p\), \(p\in E_j\), and let \(C=K\cap\{z:u\cdot z\ge b\}\) be any cap of volume \(\le t\) containing \(x\). For sufficiently small \(t\), one has \(|u-\nu(p)|\le C_{K,j}t^{1/(d+1)}\), \(|z-p|\le C_{K,j}t^{1/(d+1)}\) for \(z\in C\), and
\[
 0\le \nu(p)\cdot(p-z)\le C_{K,j}t^{2/(d+1)}. \tag{2}
\]
Indeed \(u\cdot p-b\) is at most the inner-ball cap height, hence \(O(t^{2/(d+1)})\); then use \(u\cdot z\ge b\) and bound the angle error by \(|u-\nu||p-z|\). Thus the union of all such caps has volume \(O_{K,j}(t)\). For \(t\) bounded away from zero the same estimate holds by \(|K|=1\). In R191 notation, \(V_t(x)\le C_{K,j}t\).

Write \(I_n(x)=1_{\{x\notin P_n\}}\) in the Poisson model, and \(I_n^{(\le t)}(x)\) for the existence of an open sample-free cap of volume \(\le t\) strictly containing \(x\) on its outer side. With \(A\ge1\),
\[
 \mathbb P\big(I_n(x)\ne I_n^{(\le A/n)}(x)\big)\le C_{K,j}e^{-c_{K,j} A}
 \quad (A/n\le1),\qquad
 \mathbb P(I_n((1-\ell)p)=1)\le C_{K,j}e^{-c_{K,j}n\ell^{(d+1)/2}}. \tag{3}
\]
For the first bound, if the full-dimensional hull misses \(x\) but no small-cap test holds, at least one visible facet has cap volume \(>A/n\). For each dyadic cap band \((t/2,t]\), Mecke's formula for the defining \(d\)-tuples, the barycenter bound R191 (7), and independence of the remaining process show that the expected count of these visible facets is at most
\[
 C_d n^d t^{d-1}V_t(x)e^{-nt/2}\le C_{K,j}(nt)^d e^{-nt/2}.
\]
Sum bands. The event that the hull is not full dimensional is bounded by \(C_d(1+n)^d e^{-n}\), which is absorbed on this range. For the second estimate, every cap containing \(x\) has volume at least \(c_{K,j}\ell^{(d+1)/2}\) by companion (5) for small caps, and by decreasing the constant for larger caps; apply the same visible-facet bound. In either estimate an exponential with argument below a fixed constant is interpreted as the trivial bound up to the prefactor.

If \(p,q\in E_j\), then \(I_n^{(\le t)}((1-\ell)p)\) and \(I_n^{(\le t)}((1-m)q)\) depend on disjoint Poisson neighborhoods whenever \(t=\min(t_0,c|p-q|^{d+1})\) for suitably small constants, by (5) of the companion. This \(t\) is bounded below by \(c'|p-q|^{d+1}\) since \(K\) is bounded. Truncate both variables and use (3) and independence, or use the second bound in (3) for either point separately. Combining these three bounds with the minimum yields
\[
 \big|\operatorname{Cov}\big(I_n((1-\ell)p),I_n((1-m)q)\big)\big|
 \le C_{K,j}\exp\left[-c_{K,j}n\left(\ell^{(d+1)/2}+m^{(d+1)/2}+|p-q|^{d+1}\right)\right]. \tag{4}
\]

## 2. The local two-point limit at a single Alexandrov point

Fix a positively curved Alexandrov point \(p\in E_j\) and use coordinates \((y,z)\) tangent and inward normal at \(p\). The boundary near \(p\) is a graph \(z=f(y)=\tfrac12 y^\top Q y+o(|y|^2)\), \(Q>0\). Put \(a_n=n^{-1/(d+1)}\), and use coordinates rescaled by \(y\mapsto y/a_n,\ z\mapsto z/a_n^2\). The scaled bodies converge locally in Lebesgue measure to \(\mathcal E_Q=\{(y,z):z\ge\tfrac12y^\top Q y\}\), by the graph expansion and the positive local vertical thickness. The rescaled Poisson process has intensity one on its rescaled domain, since \(a_n^{d+1}=1/n\). Couple it with the unit intensity Poisson process \(\mathcal P_Q\) on \(\mathcal E_Q\) by using a single whole-space unit process and restricting to both domains. On each fixed compact box the restrictions then agree with probability tending to one.

For a point \((y,z)\) define the limiting missing indicator
\[
 I_Q(y,z)=1\Big\{\exists \beta\in\mathbb R^{d-1}:\ 
 z< \inf_{(w,H)\in\mathcal P_Q}\big[H-\beta\cdot(w-y)\big]\Big\}, \tag{5}
\]
so the separator is a plane of lower-hull type. We show that whenever the rescaled coordinates of two original query points in \(K\) converge to finite \((y,z)\), \((y',z')\), their \(I_n\) jointly converge to the pair in (5).

First restrict slopes to \(|\beta|\le B_*\), both in the rescaled original model and in (5). The bounded-slope height is the maximum over that slope ball of the displayed infimum. For both processes all relevant minima are attained in a deterministic compact box with arbitrarily high probability, uniformly for large \(n\). To see this, the containing tangent ball gives the global rescaled bound \(H\ge c_j |w|^2\), as does \(\mathcal E_Q\). Fix a deterministic finite box, with positive vertical thickness arbitrarily large, above the paraboloid over \(|w|\le1\); it is in both scaled domains for large \(n\), and is nonempty with probability as close to one as wanted. A point in it gives a uniform upper bound for the infima over all allowed slopes, for bounded query base coordinate. The coercive quadratic bound and the positive coefficient of \(H\) ensure that every point outside a sufficiently larger deterministic box has value exceeding this upper bound. On this larger box the processes couple, and the bounded-slope height is \(B_*\)-Lipschitz in the query base coordinate when the box contains points. There is no atom at a prescribed finite height. For the limit, restrict to a deterministic box and condition on any positive finite number of points. Their joint coordinates have a Lebesgue density; adding the same scalar to all vertical coordinates adds that scalar to every bounded-slope height. Fubini along this scalar coordinate gives the no-atom claim for the finite-box statistic. For the full statistic the same follows by exhausting boxes, since almost surely some finite box suffices. Thus bounded-slope indicators at either query converge jointly.

We next show that dropping the bounded-slope restriction changes the original indicators with arbitrarily small probability, taking \(B_*\) large after fixing a bound on the two rescaled queries. This requires a cap estimate even when the moving query belongs to a radial ray based at a point outside \(E_j\). Write \(x_n=p+a_n y-a_n^2 z\nu(p)\) with \(|y|,|z|\le M\) (using the fixed tangent coordinates) and use the two tangent balls at \(p\). For any cap of volume \(t\) containing \(x_n\), signed height in the inner ball of radius \(r=j^{-1}\) satisfies
\[
 C_j t^{2/(d+1)}\ge H_{\rm in}
 \ge \tfrac r2 |u-\nu(p)|^2-M a_n |u-\nu(p)|-M a_n^2
\]
for small \(t\). If \(t\ge1/n\), completing the square gives \(|u-\nu|\le C_{K,j,M}t^{1/(d+1)}\) and the outer cap has height \(O(t^{2/(d+1)})\). Repeating (2), such caps are all contained in a tangential-radius \(O(t^{1/(d+1)})\), normal-height \(O(t^{2/(d+1)})\) neighborhood at \(p\). Hence \(V_t(x_n)\le Ct\) for \(t\ge1/n\), treating larger \(t\) by the total volume. The same Mecke proof as (3) gives error at most \(C e^{-c A}\) for replacing \(I_n\) by its small-cap version \(I_n^{(\le A/n)}\), for each \(A\ge1\) and large \(n\). Every such small cap, including sizes below \(1/n\), has \(|u-\nu|\le C(1+A^{1/(d+1)})a_n\) by the displayed inequality. Its separating plane is of lower-hull type, with bounded rescaled slope at most \(C'(1+A^{1/(d+1)})\) because its normal component tends to one. Thus the original bounded-slope test for such \(B_*\) contains the small-cap test and is contained in the full missing event. In (5) the bounded-slope tests increase to the full one. Letting \(B_*\to\infty\), using the exponential error via \(A\to\infty\), completes the claimed joint convergence, including the covariance convergence.

## 3. Integrating covariance over two moving anchors

Fix \(j\) and let \(g_j=g1_{E_j}\). Fubini gives the variance of \(X_n(g_j)\) as the integral of the indicator covariance weighted by \(g_j(p)g_j(q)\), with \(x=(1-\ell)p,\ x'=(1-m)q\). In radial coordinates,
\[
 dx=\langle p,\nu(p)\rangle(1-\ell)^{d-1}d\ell\,d\mathcal H^{d-1}(p)
\]
and likewise for \(x'\). At almost every \(p\) in \(E_j\) the Alexandrov Hessian exists and is positive definite, by the containing tangent ball, and \(p\) is a differentiation point of \(g_j\) relative to surface measure. Near such \(p\), write \(q=p+y-f_p(y)\nu(p)\) in tangent graph coordinates. The two balls imply a uniform chart radius for fixed \(j\): the inner ball guarantees vertical fibre thickness and a lower graph defined over \(|y|\le j^{-1}/4\); its upper surface cannot meet a sufficiently small neighborhood of \(p\). The graph has bounded slope on a smaller chart by convexity and the uniform upper bound from the lower graph of the inner ball. At this \(p\), \(\nabla f_p\to0\) uniformly wherever defined as \(y\to0\), because the convex graph is differentiable at zero. Thus in \(q=q(a_n v)\) coordinates, \(d\mathcal H^{d-1}(q)=a_n^{d-1}(1+o(1))\,dv\) locally. Its normal converges to \(\nu(p)\).

Take \(\ell=a_n^2 s,\ m=a_n^2 t\), and write \(b_p=\langle p,\nu(p)\rangle>0\). The two rescaled queries tend respectively to \((0,b_p s)\) and \((v,\tfrac12 v^\top Qv+b_p t)\); all radial tangential displacements are \(O(a_n)\) in the scaled coordinates. Including both radial Jacobians and the second graph Jacobian gives overall factor \(a_n^{d+3}=n^{-\gamma}\) times a factor tending to \(b_p^2\).

For rigor with noncontinuous tests, on any bounded \((v,s,t)\) box we may replace \(g_j(q(a_n v))\) by \(g_j(p)\) with an error tending to zero in the \(dv\,ds\,dt\) integrals, since the functions are bounded, the covariance is bounded by one, and
\[
 \int_{|v|\le M}\big|g_j(q(a_n v))-g_j(p)\big|\,dv\longrightarrow0
\]
by differentiation in a bi-Lipschitz surface chart. The pointwise covariance limit of §2 on this box applies whether or not \(q(a_n v)\in E_j\). Outside bounded boxes the *original weighted integrand* has \(p,q\in E_j\) when nonzero, so (4) gives the integrable majorant \(C\exp[-c(s^{(d+1)/2}+t^{(d+1)/2}+|v|^{d+1})]\). Contributions from outside the fixed-radius chart are exponentially small uniformly in \(p\), using the positive chart radius and bounded total surface area. Boundary area of a ball of radius \(b\) is bounded by \(C_d b^{d-1}\), by the convexity and surface-area monotonicity argument from the companion §4. Hence there is also a uniform bound after normalization in the outer \(p\)-integral. The limiting covariance kernel in the identity paraboloid has the same integrable bound: apply (4) and the local limit to the smooth ball at a fixed point, where all radial anchors lie in one \(E_j\) for large \(j\), and then use the unimodular paraboloid transform below. These estimates justify first the boxed limit and then exhaustion of the boxes, followed by dominated convergence in \(p\).

After changing \(b_p s,b_p t\) to \(s,t\) in the limiting integral, the factor \(b_p^2\) cancels. Denote the unit-Hessian version of the remaining universal integral by
\[
 v_d=\int_0^\infty\!\int_0^\infty\!\int_{\mathbb R^{d-1}}
 \operatorname{Cov}\big(I_I(0,s), I_I(v,\tfrac12 |v|^2+t)\big)\,dv\,dt\,ds .
\]
For \(Q\), transform \((v,z)\mapsto(Bv,cz)\), where \(B^\top B=cQ\) and \(c=(\det Q)^{-1/(d+1)}\). Its full determinant is \(c\det B=1\), so the intensity-one model becomes \(\mathcal P_I\), preserving affine separation of lower-hull type. In the covariance integral the three variables transform as \((v,s,t)\mapsto(Bv,cs,ct)\); their joint determinant is \(c^2\det B=c\), giving the original integral \(c^{-1}v_d=\kappa_K(p)^{1/(d+1)}v_d\). We have proved
\[
 n^\gamma\operatorname{Var}X_n(g_j)\ \longrightarrow\ v_d\int_{E_j}g^2\,d\nu_K. \tag{6}
\]
Finiteness follows from the bounds just given. Positivity follows by applying (6) to \(g=1\) in the volume-one ball, whose whole boundary lies in \(E_j\) for some \(j\), and using the variance lower bound from the companion §1.

## 4. Exhaustion, Gaussian limits, and fixed-size sampling

The proof of companion (2), with weight \(g\) supported on any \(F\), applies with prefactor \(\|g\|_\infty^2\): in each add-one step the absolute weighted change is at most \(\|g\|_\infty\) times the newly gained volume in the corresponding rays. Thus by its (1),
\[
 \limsup_n n^\gamma\operatorname{Var}X_n(g1_F)
 \le C_d\|g\|_\infty^2
       \big(A_*^{2+2/(d+1)}\nu_K(F)+e^{-c_d A_*}\Omega(K)\big).
\]
Using \(F=\partial K\setminus E_j\), first choose a large fixed \(A_*\), then let \(j\) grow. This shows that the centered \(n^{\gamma/2}X_n(g)\) differs in \(L^2\) from its restriction to \(E_j\) by a quantity tending to zero in upper limit. It also covers \(\Omega(K)=0\), when the full centered variables tend to zero in \(L^2\). Hence (6) yields the full variance limit, and polarization yields (1).

For fixed \(j\) the same bounded-degree cube decomposition and cumulant estimate as in companion §4 apply to \(X_n(g_j)\), the only change being the summand bound \(C\|g\|_\infty t_n\). The large-cutoff event gives an arbitrarily small inverse-polynomial \(L^2\) error; (6) gives a variance limit on \(n^\gamma\) scale. It follows that the centered \(n^{\gamma/2}X_n(g_j)\) tends to a centered Gaussian of the variance in (6), including the degenerate case by \(L^2\). The preceding exhaustion gives the full one-test limit. Cramér–Wold for finite linear combinations of bounded Borel tests yields the finite-dimensional statement.

Finally the weighted discrepancy in the nested fixed-count/Poisson coupling is bounded by \(\|g\|_\infty\) times its unweighted volume gain. By companion §5 its squared expectation is \(o(n^{-1}w(1/n))\), hence \(o(n^{-\gamma})\) because \(n^{2/(d+1)}w(1/n)\) converges to a finite multiple of \(\Omega(K)\). The variance limits, centered laws and covariance polarization transfer. This completes the proof.
