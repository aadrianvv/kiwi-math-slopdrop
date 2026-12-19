# Short chords detect square-integrable curvature: the fixed-displacement covariogram \(\Gamma\)-limit

**Research draft, 19 December 2026.** The smooth cubic term itself is classical: [Rataj, *On set covariance and three-point test sets* (2004), §5, Theorem 3 and following remark](https://dml.cz/bitstream/handle/10338.dmlcz/127877/CzechMathJ_54-2004-1_18.pdf#page=10) computes the directional term for \(C^3\) convex bodies with positive Gauss curvature (with a planar \(C^2\) qualification). [Gates, *Some properties of chord length distributions* (1987)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/some-properties-of-chord-length-distributions/18E6841B11BC963386D3990EC634E3B9) treats the smooth/polygon short-chord distinction. The three-dimensional isotropic smooth term is also the classical Kirste–Porod curvature term; see [Porod, *General Theory*, §§2.1–2.2](https://neutrons2.ornl.gov/conf/nxs2008/Reference%20Mtrls/Porod_General_Theory.pdf#page=15). [Muratov–Novaga–Simon, Theorem 2.4](https://arxiv.org/pdf/2508.18894#page=5) obtain an elastica \(\Gamma\)-limit for a two-dimensional screened interaction integrated over all displacements, with a critical perimeter coefficient, in the \(L^1\) topology on sets. The statements below concern a **single displacement length**, all convex bodies and dimensions, pointwise divergence outside the precise Sobolev class, and the sharp Hausdorff liminf without boundary smoothness. No claim about nonconvex sets or degenerate Hausdorff limits is made.

Write \(m=d-1\ge1\), \(\omega_m=|B^m|\), \(s_{d-1}=|S^{d-1}|\), and take ordinary sphere area (counting measure on \(S^0\)). Let \(K\subset\mathbb R^d\) be a compact convex body with nonempty interior. Define
\[
 B_h(K)=\frac{\omega_m}{s_{d-1}}\,\mathrm{Per}(K)h-|K|+\frac1{s_{d-1}}\int_{S^{d-1}}|K\cap(K+hu)|\,du.
\]
Let \(\mathcal E(K)=+\infty\) unless the boundary is locally a convex Lipschitz graph with local \(W^{2,2}\) graph functions. In that class put
\[
 \mathcal E(K)=\frac{1}{24s_{d-1}}\int_{\partial K}\int_{S(T_x\partial K)}
                       \mathrm{II}_x(e,e)^2\,de\,d\mathcal H^m(x). \tag{1}
\]
Here \(\mathrm{II}\) is the a.e. second fundamental form, given by the weak Hessian in those graph charts. The inner integral equals \(\frac{|S^{m-1}|}{m(m+2)}((\operatorname{tr}\mathrm{II})^2+2|\mathrm{II}|^2)\); in the plane \(\mathcal E(K)=(24\pi)^{-1}\int\kappa^2ds\). The definition is chart-invariant: on overlapping Lipschitz graph charts the base change is bi-Lipschitz and the new gradient is a smooth function of the old gradient on the range where both normal components are bounded away from zero. The Sobolev chain rule and bi-Lipschitz composition preserve its \(W^{1,2}\) class.

**Theorem.** For every such \(K\), \(h^{-3}B_h(K)\to\mathcal E(K)\) as \(h\downarrow0\), with the limit interpreted as \(+\infty\) as required. If \(K_j\to K\) in Hausdorff distance and \(h_j\downarrow0\), then \(\liminf_j h_j^{-3}B_{h_j}(K_j)\ge\mathcal E(K)\). The constant sequence \(K_j=K\) is a recovery sequence, so these assertions give the \(\Gamma\)-limit on full-dimensional convex bodies.

For isotropic lines conditioned to hit \(K\), the probability of chord length less than \(h\), divided by \(h^2\), tends to \(3s_{d-1}\mathcal E(K)/(\omega_m\mathrm{Per}(K))\), likewise allowing \(+\infty\). In particular, bounded quadratic near-zero chord probability is equivalent to the local \(W^{2,2}\) boundary condition. No separate \(C^1\) condition is needed in higher dimensions.

## 1. Exact secant formula and graphs

On each line in direction \(u\) with transverse location \(z\), the overlap lost under \(hu\) has length \(\min(h,\ell(u,z))\), where \(\ell\) is the chord length. Cauchy's projection formula gives mean projection volume \(\omega_m\mathrm{Per}(K)/s_{d-1}\). Thus \(B_h\) is the integral of \((h-\ell)_+\) on the hitting lines, with measure \(du\,dz/s_{d-1}\). This also proves \(B_h\ge0\). Oriented lines correspond a.e. to ordered secant endpoints \(p,q\) with \(c=q-p\). Their change of variables gives
\[
 B_h(K)=\frac1{s_{d-1}}\int_{\partial K\times\partial K}
 (h-|c|)_+\frac{|(n_p\cdot c)(n_q\cdot c)|}{|c|^{d+1}}\,d\mathcal H^m(p)d\mathcal H^m(q). \tag{2}
\]
Indeed at \(u=c/|c|\) the two endpoint variations have transverse components \(a,b\), the directional variation is \((b-a)/|c|\), and the transverse line-location variation is \(a-(p\cdot u)(b-a)/|c|\) in a moving orthonormal line chart. The determinant on the two transverse components is \(|c|^{-m}\). The tangent-to-transverse Jacobians are \(|n_p\cdot u|,|n_q\cdot u|\). Apply the area formula off the diagonal in boundary Lipschitz charts. For each \(u\), tangent lines are on the boundary of the projection, hence negligible. A line through the interior has exactly two endpoints; if a boundary chord lies in a support plane, the Jacobian vanishes at differentiable endpoints. There is no factor \(1/2\): both the endpoint pairs and the lines are oriented.

Represent a boundary patch by \(p(x)=(x,f(x))\), \(x\) in an open base ball \(U\subset\mathbb R^m\), using the lower convex graph. For \(q=p(x+rv)\), \(v\in S^{m-1}\), \(r>0\), let
\[
 g(x,r,v)=\sqrt{1+\left(\frac{f(x+rv)-f(x)}r\right)^2}.
\]
Along a.e. parallel line, let \(\mu_v\) denote the one-dimensional second derivative measure of the convex slice (the slice notation suppresses its transverse coordinate). Define two opposite triangular averages
\[
 A_r\mu_v(x)=r^{-2}\int_0^r(r-t)\,d\mu_v(x+tv),\qquad
 C_r\mu_v(x)=r^{-2}\int_0^r t\,d\mu_v(x+tv).
\]
The graph-normal secant numerators in (2), after cancellation of the graph area factors, are \(f(x+rv)-f(x)-r\partial_v f(x)=r^2 A_r\mu_v(x)\) and \(r\partial_v f(x+rv)-f(x+rv)+f(x)=r^2 C_r\mu_v(x)\). Hence the normalized graph pair integral in the chart is
\[
 \frac1{s_{d-1}}\int dx\,dv\int_0^\infty
   \frac{r(h-rg(x,r,v))_+}{h^3g(x,r,v)^{d+1}}\,
              A_r\mu_v(x)C_r\mu_v(x)\,dr, \tag{3}
\]
restricted to the selected endpoints. The powers follow from \(r^4\) in the two numerators, \(r^{d+1}\) in the denominator and \(r^{d-2}\,dr\) in the base polar coordinates. The slices, integrated in the transverse coordinate, are exactly the positive distribution \(D_{vv}f\) by Fubini against a smooth test function. Their line masses are bounded by twice the Lipschitz constant on \(U\), since the directional slope is monotone. These observations also justify the identities when the second derivatives have singular parts.

For use with varying bodies, each fixed patch about a boundary point may be chosen so the same base ball works for all nearby \(K_j\), their lower graphs have a common Lipschitz bound on smaller base balls, and \(f_j\to f\) locally uniformly. To see this, choose the vertical direction from the point toward an interior ball. A fixed sufficiently small vertical interior point and a ball about it belong to all large \(K_j\). Therefore a fixed open base disk has all vertical upper endpoints uniformly separated above the boundary point. The lower endpoints define convex graphs; their bounded heights on the base disk imply a common local Lipschitz bound. Hausdorff convergence gives the pointwise lower bound on limit heights, while strictly interior vertical points just above each lower endpoint give the upper bound. This proves local uniform convergence. At a differentiable boundary point the vertical direction may instead be its inward normal: otherwise separating supports for points arbitrarily close along that ray would converge to the unique outward normal, which has strictly negative dot product with the ray, a contradiction. Subgradients of the limit graph in a sufficiently small patch about that point are then arbitrarily small. For the approximants the same conclusion, with arbitrarily small extra slack, holds on an even smaller patch: a derivative of a convex function is trapped by the two secants to points at a fixed distance in each base direction, and local uniform convergence applies.

## 2. A positive flat kernel, including singular derivatives

Fix a direction \(v\) and a cutoff \(\chi\in C_c^\infty(U)\), \(0\le\chi\le1\). Extend \(\nu_v=\chi D_{vv}f\) as zero on \(\mathbb R^m\). Its slices have uniformly bounded masses and bounded transverse support. With \(A_r,C_r\) acting on these slices, put
\[
 \mathcal Q_H(\nu_v)=H^{-3}\int_0^H r(H-r)\int_{\mathbb R^m}
                          A_r\nu_v(x)C_r\nu_v(x)\,dx\,dr.
\]
With the Fourier convention \(e^{-i\xi\cdot x}\), its exact formula is
\[
 \mathcal Q_H(\nu_v)=\frac1{(2\pi)^m}\int_{\mathbb R^m}
          \big|\widehat\nu_v(\xi)\big|^2\,M(H\xi\cdot v)\,d\xi,\qquad
 M(t)=\frac{1-(\sin(t/2)/(t/2))^2}{2t^2},\quad M(0)=\frac1{24}. \tag{4}
\]
In fact the two directional Fourier multipliers at \(w=r\xi\cdot v\) are \(e^{iw/2}(S(w)/2+iS'(w))\) and \(e^{iw/2}(S(w)/2-iS'(w))\), respectively, with \(S(w)=\sin(w/2)/(w/2)\). The real part of their product with the second conjugated is \(S^2/4-(S')^2\). The identity \(S''+2S'/w+S/4=0\), followed by integration by parts, gives
\[
 \int_0^t w(1-w/t)\{S^2/4-(S')^2\}\,dw
 =-\int_0^t SS'\,dw=(1-S(t)^2)/2.
\]
This yields (4); symmetry handles negative \(t\). Even for measures the two averages are in \(L^2(\mathbb R^m)\) with squared norms \(O(r^{-1})\), by the uniform slice mass bound and the triangular kernel's \(L^2\) norm. Therefore Cauchy–Schwarz and Plancherel justify all exchanges, including the integration in \(r\). In particular all \(\mathcal Q_H\) are nonnegative on the Fourier side. If \(f_j\to f\) locally uniformly and \(H_j\downarrow0\), then \(\widehat{\chi D_{vv}f_j}(\xi)\to\widehat{\chi D_{vv}f}(\xi)\) at every \(\xi,v\), by distributional testing. Fatou in \((\xi,v)\) and Plancherel give
\[
 \liminf_j\int_{S^{m-1}}\mathcal Q_{H_j}(\chi D_{vv}f_j)\,dv
 \ \ge\ \frac1{24}\int_{S^{m-1}}\|\chi D_{vv}f\|_2^2\,dv, \tag{5}
\]
with \(+\infty\) for any measure whose Fourier transform is not in \(L^2\). Conversely, a finite right side gives \(L^2\) densities for almost every \(v\); one can choose \(m(m+1)/2\) such directions with \(vv^{\mathsf T}\) spanning the symmetric matrices. Indeed no nonzero quadratic form vanishes on a full sphere-measure set. Thus \(\chi D^2 f\) has all entries in \(L^2\).

If \(G=\sqrt{1+\mathrm{Lip}(f_j)^2}\) is bounded by the same value throughout the chart, \(1\le g\le G\). In (3), restrict to small \(r\) where \(x\) lies within \(h\) of \(\operatorname{supp}\chi\) and both endpoints stay in the chart. The two averages for \(\chi D_{vv} f_j\) are at most the uncut graph averages, and their product is zero unless \(x\) lies within \(r\) of the cutoff support. Restricting to this product and using \((h-rg)_+\ge (h-rG)_+\) proves the lower bound
\[
 \frac{G^{-d-3}}{s_{d-1}}\int_{S^{m-1}}
             \mathcal Q_{h/G}(\chi D_{vv} f_j)\,dv \tag{6}
\]
on the chart contribution. The extra \(G^{-2}\), beyond \(G^{-d-1}\), comes from \(h^{-3}(h-rG)=G^{-2}(h/G)^{-3}(h/G-r)\). We will use (6) on disjoint first-endpoint patches, without assigning pairs to a chart twice.

## 3. Pointwise coefficient

Suppose first that \(\partial K\) has the stated \(W^{2,2}\) regularity, and use a finite partition of unity in the first endpoint in (2), supported in smaller graph patches. For \(h\) small the other endpoint of each contributing chord is in the same graph patch. In (3) write \(r=ht\), \(0\le t\le1\). If the Hessian is \(D^2 f=J(x)\), both triangular averages converge to \(v^{\mathsf T}J(x)v/2\) in \(L^2(dx\,dv)\) as \(r\downarrow0\), on compact subsets of the base. Indeed the averages are convolutions of \(v^{\mathsf T}Jv\) along \(v\), and translation continuity in \(L^2\) of the entries of \(J\), extended off a larger compact subset, is uniform for translations of length at most \(r\). Thus the products converge in \(L^1\) and their \(L^1\) norms are bounded uniformly in \(0<r\le h\). At every differentiability point \(g(x,ht,v)\to g_0(x,v)=\sqrt{1+(\nabla f(x)\cdot v)^2}\), and the remaining factors are bounded. Dominated convergence with the limiting product, plus the \(L^1\) product error, yields the weighted chart limit
\[
 \frac1{24s_{d-1}}\int dx\,dv\,\frac{(v^{\mathsf T}J(x)v)^2}{g_0(x,v)^{d+3}},
\]
with the same first-endpoint weight. Here the \(t\)-integral is \(\int_0^{1/g_0}t(1-tg_0)\,dt=1/(6g_0^2)\). To read the invariant expression, let \(T_xv=(v,\nabla f(x)\cdot v)\) and \(W=\sqrt{1+|\nabla f(x)|^2}\). Then \(e=T_xv/g_0\) is a unit tangent, \(de=Wg_0^{-m}dv\), surface area is \(Wdx\), and \(\mathrm{II}(e,e)=v^{\mathsf T}J(x)v/(Wg_0^2)\). This proves (1).

## 4. Sharp varying-body liminf and the chord tail

Take a subsequence realizing a finite liminf for \(K_j\to K\). Equations (5)–(6) first give \(D^2 f\in L^2_{\mathrm{loc}}\) in every fixed graph chart of \(K\), using cutoffs equal to one on chosen compact sub-balls. This uses only bounded slopes, including at a possible nonsmooth limit. Thus a limit outside the Sobolev class necessarily has infinite liminf. In the Sobolev case, fix \(\epsilon>0\). At every differentiable boundary point there is an arbitrarily small graph patch, in its own normal orientation, on which the limit and all large approximants have slopes at most \(\epsilon\), by §1. These patches cover the boundary up to a surface-null set. With respect to the finite energy measure in (1), choose finitely many disjoint compact subsets of these patches covering all but \(\epsilon\) of the energy: take a countable subcover, assign each point to the first patch containing it, truncate and approximate the resulting disjoint Borel pieces from within by compact sets. The compact sets have positive pairwise distances, so choose disjoint ambient open neighborhoods in their patches and cutoffs \(\chi\) equal to one on their projected compact sets and supported within these neighborhoods along the graphs. All first endpoints contributing to the cutoff bounds (6) then stay in those disjoint neighborhoods for sufficiently small \(h_j\). Summing (5)–(6) on those patches gives at least
\[
 (1+\epsilon^2)^{-(d+3)/2}\bigl(\mathcal E(K)-\epsilon\bigr),
\]
since the intrinsic integrand in each limit chart is the corresponding flat Hessian square times \(g_0^{-(d+3)}\le1\). Let \(\epsilon\downarrow0\). This proves the claimed liminf and, with §3, the pointwise assertion and recovery sequence.

Finally let \(a=\omega_m\mathrm{Per}(K)/s_{d-1}\) and \(F(h)\) be the conditional chord CDF under the invariant line measure. The exact shortfall formula gives \(B_h/a=\int_0^h F(t)\,dt\). For finite cubic coefficient, upper and lower difference quotients at \(h,(1\pm\delta)h\) bound \(F(h)\) by monotonicity, first using the cubic asymptotic and then taking \(\delta\downarrow0\); the coefficient is \(3\mathcal E(K)/a\). For infinite cubic coefficient use \(F(h)\ge B_h/(ah)\). Thus no smoothness, curvature sign refinement, or prior expansion of the chord density needs to be assumed.
