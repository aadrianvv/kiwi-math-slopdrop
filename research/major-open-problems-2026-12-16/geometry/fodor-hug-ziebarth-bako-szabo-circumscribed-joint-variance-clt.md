# Exact covariance and joint Gaussian limits for circumscribed random polytopes

Research proof, 19 December 2026.

[Fodor–Hug–Ziebarth, Theorem 1.2](https://arxiv.org/pdf/1409.8105#page=2) and [Bakó-Szabó–Fodor (2024), Theorem 1.4](https://publicatio.bibl.u-szeged.hu/35063/1/Mathematika-2024-BakoSzabo-Onthevarianceofthemeanwidthofrandompolytopescircumscribedaroundaconvexbody.pdf#page=4) give the sharp-scale *upper bounds* for volume and mean-width variance, respectively, in their clipped circumscribed model. Here we give exact nonzero variance limits, the joint covariance, and spatial Gaussian limits for these two functionals, under the rolling/sliding assumptions of the 2024 paper. The sphere-paraboloid limit geometry goes back to work including [Calka–Schreiber–Yukich (2013)](https://arxiv.org/abs/0912.4339) for inscribed Poisson hulls of a ball. No general statement for the other intrinsic volumes is made.

Let \(K\subset\mathbb R^d\), \(d\ge2\), admit an interior rolling ball and a containing tangent ball at every boundary point, with fixed radii \(r_*,R_*>0\) (the second condition is that \(K\) slides freely in a ball). Write \(\nu(p)\) for its outer unit normal, \(\kappa(p)\) for its generalized Gaussian curvature, \(dS(p)\) for boundary area and \(\omega_d=|S^{d-1}|\). A random cut is the halfspace
\[
 x\cdot u\le h_K(u)+s,\qquad s\ge0.
\]
Assume its probability distribution on \((u,s)\) has density \(\beta(u,s)\) relative to surface area \(d\sigma(u)\,ds\) on some uniform collar \(0\le s\le s_0\), continuous there with \(\beta(u,0)>0\). Put \(\beta(p)=\beta(\nu(p),0)\). This includes uniform directions \(d\sigma/\omega_d\) and uniform \(s\in[0,1]\), the two cited papers' standard model. Away from the collar only nonnegative offsets are required. Clip the intersection after sampling to a fixed compact convex \(Q\) containing \(K\) in its interior, for example \(Q=K+B\). Let \(K_n\) result from \(n\) independent cuts, or from a Poisson number of mean \(n\) of them.

For bounded Borel \(g\) on \(\partial K\), define
\[
 \begin{split}
 Z_{1,n}(g)&=\int_{K_n\setminus K}g(\pi_K x)\,dx,\\
 Z_{2,n}(g)&=\frac{2}{\omega_d}\int_{S^{d-1}}
                 g(p_K(u))\,[h_{K_n}(u)-h_K(u)]\,d\sigma(u).
 \end{split}
\]
Here \(\pi_K\) is nearest-point projection and \(p_K\) is the inverse normal map. For \(g=1\) these are volume and mean-width excess. Put \(\gamma=(d+3)/(d+1)\), \(w_1=1\), \(w_2(p)=2\kappa(p)/\omega_d\).

**Theorem.** A universal finite symmetric matrix \(\Gamma=(\Gamma_{ij})_{1\le i,j\le2}\), with \(\Gamma_{11},\Gamma_{22}>0\), is given below. In either sampling model,
\[
 n^\gamma\operatorname{Cov}\big(Z_{i,n}(g),Z_{j,n}(h)\big)
 \ \longrightarrow\
 \Gamma_{ij}\int_{\partial K} g(p)h(p)w_i(p)w_j(p)\,
       \beta(p)^{-\gamma}\kappa(p)^{-(d+2)/(d+1)}\,dS(p). \tag{1}
\]
The centered fields \(n^{\gamma/2}(Z_{i,n}-\mathbb E Z_{i,n})\) converge in all finite-dimensional distributions to the centered Gaussian family with covariance (1). In particular both scalar variances have exact strictly positive equivalents and both standardized scalar laws converge to the standard normal.

## 1. A local shield for both observables

The tangent balls give, uniformly in \(p\) and \(u\),
\[
 r_*(1-u\cdot\nu(p))\le h_K(u)-p\cdot u
                         \le R_*(1-u\cdot\nu(p)).                 \tag{2}
\]
The inner ball gives uniqueness of the normal, and the containing ball gives strict convexity. The corresponding normals are the same. In the sliding-ball formulation, first take the unique support point of the containing ball of given normal; strict convexity of the ball forces the supported face of \(K\) to be a singleton, giving the tangent containing ball at that point. Adding the two lower inequalities from (2) at \(p,q\) shows \(|\nu(p)-\nu(q)|\le |p-q|/r_*\). The containing balls show
\((\nu(p)-\nu(q))\cdot(p-q)\ge |p-q|^2/R_*\), so the inverse normal map is Lipschitz as well. Hence local boundary graphs are \(C^{1,1}\), have a quadratic Alexandrov expansion at area-a.e. point, and their curvature matrices there have eigenvalues in a fixed positive bounded interval. The Gauss area formula gives \(d\sigma=\kappa\,dS\). Outside \(K\), \((p,t)\mapsto p+t\nu(p)\), \(t>0\), is injective and onto by nearest projection; on bounded strips its Jacobian is \(J(p,t)=\prod_{\ell=1}^{d-1}(1+t\kappa_\ell(p))=1+O(t)\) a.e.

At \(p\) use tangential/outward coordinates \((y,z)\) and represent a close normal by \((v,1)/\sqrt{1+|v|^2}\). For a small radius \(r\), choose \(2(d-1)\) small disjoint slope balls of radius \(\eta r\) about \(v=\pm r e_\ell\) and offsets \(0\le s\le r^2\), with \(\eta>0\) fixed sufficiently small. A shield is the occurrence of a cut in every one of these sets. In the Poisson model its failure probability is at most \(C e^{-c n r^{d+1}}\), uniformly in \(p\); the same estimate holds in the fixed-size model by the empty-set estimate \((1-z)^n\le e^{-nz}\). Indeed each set has sampling mass at least \(c r^{d+1}\) and the uniform density is positive on the collar. On the shield the selected inequalities are
\(z+v_\ell\cdot y\le C r^2\) by (2), and \(\max_\ell v_\ell\cdot y\ge c r|y|\). Thus the support in direction \(\nu(p)\) can only be attained with \(0\le z\le C r^2\), \(|y|\le C r\). The radial normal extent \(\sup\{t:p+t\nu(p)\in K_n\}\) is at most \(C r^2\) too.

Every cut capable of affecting this box has normal within angle \(C'r\) of \(\nu(p)\) and offset at most \(C'r^2\). In fact for \(\theta=\angle(u,\nu(p))\), (2) bounds the possible excess above the supporting plane of \(K\) by
\(C r\sin\theta+C r^2-r_*(1-\cos\theta)\). It is nonpositive for \(\theta>C'r\) and at most \(C'r^2\) otherwise. Enlarge the constants to include the shield sets themselves. Thus on the shield both observables at \(p\) are determined by cuts in this deterministic slope/offset neighborhood. For small enough \(r\), the region of possible maximizers and normal endpoints lies inside \(Q\), uniformly in \(p\).

Let \(Y_{1,n}(p)=\int_0^{a_n(p)}J(p,t)\,dt\) for the normal extent \(a_n(p)\), and \(Y_{2,n}(p)=h_{K_n}(\nu(p))-h_K(\nu(p))\). Then \(Z_{i,n}(g)=\int g\,w_iY_{i,n}\,dS\) exactly. Write \(a=n^{-1/(d+1)}\). The shield gives all fixed moments of \(a^{-2}Y_{i,n}(p)\) uniformly bounded, by integrating its upper tail \(C e^{-c n r^{d+1}}\) at size \(C r^2\); beyond a fixed small \(r\), use the fixed clipping bound and \(C e^{-cn}\). For Poisson covariance set the localized score to zero when its shield fails. For two anchors choose the shield radii to be small constant multiples of \(\min(|p-q|,r_0)\), so their neighborhoods in normal space are disjoint by the bi-Lipschitz normal map. The localized scores are independent. Using their bounded rescaled fourth moments and the failure probability in Cauchy–Schwarz bounds the covariance error, and gives
\[
 \big|\operatorname{Cov}(a^{-2}Y_{i,n}(p),a^{-2}Y_{j,n}(q))\big|
           \le C\exp[-cn|p-q|^{d+1}].                         \tag{2a}
\]
Here boundedness of \(K\) allows a changed constant in the exponent beyond \(r_0\).

## 2. A joint paraboloid limit for the two local scores

At a fixed good point \(p\) let the boundary graph have expansion
\(z=-\frac12 y^T H y+o(|y|^2)\), \(H>0\). For \(v\to0\), the supporting intercept in the unnormalized normal \((v,1)\) is
\(\frac12 v^T H^{-1}v+o(|v|^2)\). Indeed it is the supremum of \(v\cdot y+z(y)\); the containing tangent ball bounds its maximizing \(|y|\) by \(C|v|\) (equivalently use (2) and the bi-Lipschitz inverse normal map), so the graph expansion applies uniformly. At neighboring points \(q=p+(a y,-a^2 y^THy/2+o(a^2))\), their normals are \((a H y+o(a),1+O(a^2))\). This differentiability of the graph gradient at a quadratic Alexandrov point also follows by taking finite difference bounds of the rescaled convex graph at \(y\pm\epsilon e_\ell\), then letting \(\epsilon\downarrow0\).

In the rescaling \((y_\mathrm{physical},z_\mathrm{physical})=(a y,a^2 z)\), use cut parameters \((v_\mathrm{physical},s_\mathrm{physical})=(a v,a^2 t)\). On compact sets their marked Poisson intensities converge in density to \(\beta(p)\,dv\,dt\) on \(\mathbb R^{d-1}\times[0,\infty)\), since \(n a^{d+1}=1\), the sphere-chart Jacobian tends to one, and \(\beta\) is continuous. The scaled inequalities converge uniformly on bounded boxes to
\[
 z\le \tfrac12 v^TH^{-1}v+t-v\cdot y .
\]
For the limiting process let \(F(y)\) be the lower envelope of these planes. The normalized normal-extent and support scores at \(q\) converge jointly to
\[
 A_H(y)=F(y)+\tfrac12 y^T H y,\qquad
 B_H(y)=\sup_{z\in\mathbb R^{d-1}}\bigl[F(z)+(Hy)\cdot z\bigr]-\tfrac12 y^T H y.
 \tag{3}
\]
At \(p\) use \(y=0\). For the normal extent the tilted ray from \(q\) is asymptotically vertical in the scaled coordinates and starts at the displayed boundary height. Its normal Jacobian tends to one. For the support computation tilt the scaled objective by the tangential normal \(aHy+o(a)\); the second term subtracts the rescaled support of \(K\).

To justify these statements, first take shields of radius \(aL\) at the finitely many queried anchors, and then let \(L\) be large. The omission probability is \(O(e^{-cL^{d+1}})\) in both the original and the limiting Poisson processes. For an anchor \(q\) at distance \(O(a)\) from \(p\), all the shield and determining cut neighborhoods fit into one fixed scaled parameter box about \(p\), and all candidate maximizers or endpoints into one scaled spatial box. On this parameter box a common dominating Poisson process couples the point lists with probability tending to one, by the density convergence. On successful shields the finite plane envelopes converge uniformly on the spatial box. Taking a bounded maximum is continuous for the support score. The endpoint along the nearly vertical ray is the minimum of the quotients obtained from the finite inequalities; their coefficients of the ray parameter tend to one, so it is continuous too. The limiting shields have the same box implication by the quadratic support bound; letting \(L\to\infty\) proves the joint limit at \(p,q\). The moment bounds of §1 then give joint covariance convergence.

For unit intensity and \(H=I\) write
\[
 A(y)=\inf_{(v,t)\in\mathcal P}\big[t+|v-y|^2/2\big],\qquad
 B(y)=\sup_z\big[A(z)-|z-y|^2/2\big],
\]
where \(\mathcal P\) is the unit intensity marked process. This pair of fields is stationary in \(y\). Let \(A_1=A,\ A_2=B\), and define
\[
      \Gamma_{ij}=\int_{\mathbb R^{d-1}}\operatorname{Cov}(A_i(0),A_j(y))\,dy .
 \tag{4}
\]
These integrals are absolutely convergent: either apply the same shields directly to the limiting envelopes, or use (2a) and the local limits at a smooth ball. Both scores are decreasing in the Poisson set, so Poisson association gives nonnegative covariance (first on finite truncations and then by the moment bounds). Each score has positive variance at zero: the event \(A(0)>b\) has strictly positive probability for \(b>0\) by the finite-volume void formula, and \(B(0)\ge A(0)\). Conversely a successful shield at sufficiently small radius forces both scores below \(b/2\), with strictly positive probability. The sample fields are continuous locally, and continuous in \(L^2\) by localization and the uniform moment bounds. Indeed for any bounded set of tilts a finite set of slopes whose convex hull strictly contains that set supplies a common coercive bound for the maximizers in (3); once the maximizer domain is compact, finite caps of the locally finite process compute the envelopes there because of the quadratic growth in the slope. Thus the scalar covariance integrals are positive on a neighborhood of zero. Stationarity gives symmetry of the matrix in (4).

## 3. Curvature normalization and Poisson Gaussian limit

In (3) transform \(\tilde v=cH^{-1/2}v\), \(\tilde t=c^2 t\), \(\tilde y=cH^{1/2}y\), with \(c=(\beta(p)\sqrt{\kappa(p)})^{1/(d+1)}\). The mark change has Jacobian \(c^{d+1}/\sqrt{\kappa(p)}=\beta(p)\), so the process becomes the unit-intensity identity-Hessian model. Both scores are \(c^{-2}\) times their unit counterparts. Changing \(y\) has Jacobian \(c^{d-1}\sqrt{\kappa(p)}\), so the integrated local covariance is
\[
 c^{-(d+3)}\kappa(p)^{-1/2}\Gamma_{ij}
      =\beta(p)^{-\gamma}\kappa(p)^{-(d+2)/(d+1)}\Gamma_{ij}.
\]
In the variance integral, \(q\) in tangential graph coordinates \(a y\) contributes \(a^{d-1}(1+o(1))dy\) on bounded boxes, and the two physical scores contribute \(a^4\), giving exactly \(n^{-\gamma}\). For bounded Borel weights \(g_iw_i\), replace the weight at a moving \(q\) by its value at \(p\) inside bounded \(y\)-boxes at its surface differentiation points; bounded covariance and the bi-Lipschitz chart give vanishing \(L^1\) replacement error. Outside bounded boxes (2a) gives an integrable exponential majorant, uniformly in \(p\). The fixed-radius chart and uniform upper bound \(C\ell^{d-1}\) on boundary area in a ball of radius \(\ell\) follow from the rolling/sliding bounds and bounded-slope local tangent graphs. Consequently the remaining integrals are uniformly bounded, and dominated convergence proves (1).

For the Gaussian limit choose \(r=(L_0\log n/n)^{1/(d+1)}\) with \(L_0\) large. Partition the boundary by the inverse Gauss map of a Voronoi partition of a maximal \(r\)-separated spherical net. There are \(O(r^{-(d-1)})\) cells, each of area \(O(r^{d-1})\), and the \(Cr\) enlargements in normal space have bounded overlap and bounded-degree intersection graph. Integrate the localized shield scores over each boundary cell. They depend on the Poisson process only within those enlarged normal neighborhoods, are bounded by \(C r^{d+1}\) per cell for each bounded test, and summing them changes the centered original observable by \(o(n^{-\gamma/2})\) in \(L^2\): the scores are uniformly bounded by clipping and their pointwise failure probability is \(O(n^{-A})\) for arbitrarily large fixed \(A\). After multiplying by \(n^{\gamma/2}\), the dependency-graph bound for every fixed cumulant of order \(k\ge3\) is
\(O_k(r^{-(d-1)}(n^{\gamma/2}r^{d+1})^k)=o(1)\). This bound follows by expanding the cumulant over ordered vertex tuples: disconnected tuples have zero cumulant; the count of connected tuples of fixed length is linear in graph size at bounded degree; each cumulant is bounded by a constant times the product of the uniform summand bounds. The limiting variances are (1); the normal law is moment determinate, and a zero-variance linear combination converges by \(L^2\). Apply this to any finite linear combination and use Cramér–Wold.

## 4. Fixed sample sizes

Couple a Poisson count \(N\) of mean \(n\), independent of one i.i.d. list, to the fixed list length \(n\). Except for superpolynomially small probability, \(k=|N-n|\le\sqrt n\log n\). Conditional on \(N\) take the first \(\min(N,n)\) cuts as baseline. With failure \(O(n^{-A})\) for arbitrary \(A\), their cell lies in \(K+\delta B\), where \(\delta=C_A(\log n/n)^{2/(d+1)}\). To see this, cover the sphere by angular \(r\)-caps of a separated net and require a cut within each cap with offset at most \(r^2\); the empty-set probabilities and a union bound suffice. For any exterior point in the baseline cell, the cut near the normal of its projection to \(K\) then bounds its projection distance by \(C r^2\), by the upper support-gap bound in (2). The number of baseline cuts is at least \(n/2\) on the good count event.

An extra cut is potentially effective only if its offset is at most \(\delta\). It removes volume at most \(C\delta^{(d+1)/2}\) and changes the integrated support excess by at most that order. Indeed at any cut point \(x\) in the baseline cell, its projection \(p\) to \(K\) is within \(\delta\) of \(x\) and is within \(C\sqrt\delta\) of the supporting point \(p_K(u)\) of the cutting direction: \(h_K(u)-p\cdot u\le\delta\) and the containing tangent ball at \(p_K(u)\) bounds this gap below by \(|p-p_K(u)|^2/(2R_*)\). So the potentially removed volume is in a collar of thickness \(\delta\) over that patch. If the support changes in a direction \(v\), a former maximizing point cut away has \(x\cdot v\ge h_K(v)\); the same argument places \(p\) within \(C\sqrt\delta\) of \(p_K(v)\). Therefore \(v\) is within angular distance \(C\sqrt\delta\) of \(u\) by the Lipschitz normal map. The support loss is bounded by \(\delta\), proving the claim for mean width. Bounded weights multiply these estimates by their suprema.

The extra effective candidates are bounded by a binomial count of \(k\) independent cuts with probability \(O(\delta)\) each, conditional on \(N\) and the baseline. Consequently for either score the squared coupling discrepancy is at most
\[
 C\,\delta^{d+1}\left(k\delta+(k\delta)^2\right)+O(n^{-A})
      =o(n^{-\gamma})
\]
after taking expectation, since \(k\le\sqrt n\log n\) on the good event and scores are bounded by clipping. The variance and Gaussian limits transfer by \(L^2\). \(\square\)
