# The exact Hausdorff closure of multifocal ellipsoids

Research draft, 18 December 2026.

A **multifocal ellipsoid** here is a compact sublevel body \(\{x:\sum_{j=1}^m |x-y_j|\le C\}\) with \(C>\min_x\sum_j |x-y_j|\); its boundary is the corresponding multifocal ellipse or ellipsoid. Repetition of foci is allowed and does not change the Hausdorff closure. We characterize this closure for full-dimensional convex bodies in every \(\mathbb R^d,\ d\ge2\), and show that the signed variant can approximate every convex body by compact star-shaped sublevel bodies with embedded sphere boundaries.

**Source and scope.** Erdős and Vincze, *J. Appl. Probab.* 19A (1982), pp. 89–96, specifically [the last paragraph of p. 96](https://users.renyi.hu/~p_erdos/1982-18.pdf#page=8), ask which closed convex planar curves are Hausdorff limits of multifocal ellipses. The abstract also expressly states the characterization as open. Their §§2–3 prove fixed-number mixed finite/escaping and escaping-only results, and approximability of several distance integrals. Croft–Falconer–Guy, [*Unsolved Problems in Geometry*, Problem A32, pp. 42–43](https://link.springer.com/book/10.1007/978-1-4612-0963-8) ([indexed text](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html)), ask the unrestricted planar characterization, compare signed distance sums, and ask for the three-dimensional counterpart. The theorem below permits an unbounded number of foci simultaneously spreading at arbitrary rates and gives a criterion from \(\partial K\) alone. It does not re-claim the earlier negative result for an equilateral triangle or the fixed-number limits. Varga–Vincze [2008](https://doi.org/10.1016/j.exmath.2007.06.003) give curvature estimates and another triangle obstruction, not this general closure.

## 1. Exact criterion and the compact set of focus positions

Choose a continuous \(\chi:[0,\infty)\to[0,1]\) with \(\chi=0\) on \([0,1]\) and \(\chi=1\) on \([2,\infty)\). Let \(X=\overline{\mathbb R^d}^{\,\mathrm{rad}}=\mathbb R^d\sqcup S^{d-1}_\infty\) be the closed ball obtained by sending \(y\) to \(y/(1+|y|)\). For finite \(y\) and for an infinity direction \(u\), define
\[
G_y(x)=(1+|y|)\big(|x-y|-|y|+\chi(|y|)\langle x,y/|y|\rangle\big),\qquad
G_{\infty u}(x)=\frac12\big(|x|^2-\langle x,u\rangle^2\big).
\tag{1}
\]
The cutoff term is zero at \(y=0\). These convex kernels are continuous in \((x,y)\) on \(\mathbb R^d\times X\). In fact
\[
|x-Ru|-R=-\langle x,u\rangle+\frac{|x|^2-\langle x,u\rangle^2}{2R}+O_M(R^{-2})
\]
uniformly for \(|x|\le M\) and \(|u|=1\), as follows by Taylor expansion of the square root for \(R>2M\).

**Theorem 1.** For a full-dimensional convex body \(K\), the following are equivalent.

1. \(K\) is a Hausdorff limit of multifocal ellipsoids (equivalently their boundaries converge to \(\partial K\)).
2. There are a probability measure \(\nu\) on \(X\), a vector \(b\), and \(c\in\mathbb R\) such that \(K=\{F\le c\}\), where
\[
F(x)=\langle b,x\rangle+\int_X G_y(x)\,d\nu(y).
\tag{2}
\]
Equivalently, the same \(F\) can be required just to be constant \(c\) on \(\partial K\).
3. Zero belongs to the closed convex hull of the functions \(G_y|_{\partial K}\) modulo restrictions of affine functions, in \(C(\partial K)/\operatorname{Aff}(\partial K)\). Equivalently, there is no finite real signed measure \(\sigma\) on \(\partial K\) with \(\int1\,d\sigma=0,\ \int x\,d\sigma=0\) for which both
\[
\int_{\partial K}|x-y|\,d\sigma(x)>0\quad(y\in\mathbb R^d),
\qquad
\int_{\partial K} (|x|^2-\langle u,x\rangle^2)\,d\sigma(x)>0\quad(u\in S^{d-1})
\tag{3}
\]
hold simultaneously.

In uncompactified terms, (2) is a linear function plus a renormalized distance integral against a positive measure \(\mu\) satisfying \(\int (1+|y|)^{-1}d\mu(y)<\infty\), plus \(\tfrac12 x^\top Qx\). The allowable quadratic matrices are precisely
\[
Q\succeq0,\qquad (d-1)\lambda_{\max}(Q)\le\operatorname{tr}Q .
\tag{4}
\]
The distance measure and quadratic matrix cannot both be zero; after a common positive rescaling this gives (2).

**Necessity.** Translate coordinates so that \(0\in\operatorname{int}K\). For any approximating sequence \(K_j\), its convexity and Hausdorff convergence imply \(rB\subset K_j\subset RB\) for fixed positive \(r<R\) and all large \(j\), with the sphere of radius \(R\) strictly outside. This follows from uniform convergence of support functions (increase \(R\) if necessary). For the foci \(y_{ji}\) of \(K_j\), subtract \(\sum_i|y_{ji}|\) from its defining potential, and divide by \(a_j=\sum_i(1+|y_{ji}|)^{-1}\). The result is
\[
F_j(x)=\langle b_j,x\rangle+\Phi_j(x),\qquad
\Phi_j(x)=\int_XG_y(x)d\nu_j(y),\qquad
\nu_j=a_j^{-1}\sum_i(1+|y_{ji}|)^{-1}\delta_{y_{ji}},
\]
where \(b_j=-a_j^{-1}\sum_i\chi(|y_{ji}|)y_{ji}/|y_{ji}|\) with the same zero convention. Write \(c_j\) for its corresponding level. Since \(X\) is compact, \(|\Phi_j(x)|\le M_R:=\max_{|x|\le R,y\in X}|G_y(x)|\) for \(|x|\le R\). When \(b_j\ne0\), evaluate \(F_j\) at \(r b_j/|b_j|\) inside and at \(-R b_j/|b_j|\) outside. This gives \(r|b_j|-M_R\le c_j<-R|b_j|+M_R\), hence bounded \(b_j,c_j\); if \(b_j=0\) the same bounds without the strict lower terms follow by any two such points. After taking a subsequence, \(b_j\to b,c_j\to c,\nu_j\Rightarrow\nu\). Uniform continuity on compact product sets gives locally uniform convergence \(F_j\to F\) in (2), using a finite net of \(x\)'s for each compact set.

A potential (2) cannot be affine on any open ball. Indeed for each ball center \(x_0\) and radius \(\rho>0\), the spherical mean of \(G_y(x_0+\rho u)-G_y(x_0)\) is strictly positive for every \(y\in X\). For finite \(y\), pair antipodal \(u,-u\) and use the strict triangle inequality except in the parallel direction to \(x_0-y\); at \(y=x_0\) all pairs have a strict midpoint gap. For infinity the mean is \(\rho^2(d-1)/(2d)>0\). Integrate this positive mean against the probability \(\nu\); the linear contribution vanishes.

For an interior point of \(K\), membership in \(K_j\) holds eventually by a ball around it and support-function convergence; an exterior point is eventually outside by Hausdorff convergence. Thus \(F\le c\) on \(K\), and \(F\ge c\) outside. Equality at an interior point would force \(F\) constant on a ball by convexity and reflection about that point, which is impossible. If an exterior point had \(F=c\), its segment to any strictly interior point would contain exterior points where \(F<c\), also impossible. This proves \(K=\{F\le c\}\) and \(\partial K=\{F=c\}\). The same argument shows that if (2) is constant \(c\) on \(\partial K\) then it is strictly below \(c\) inside (by convexity and no affine ball), and above \(c\) outside (extend an interior-to-boundary segment).

**Sufficiency.** For \(\nu\) in (2), approximate its measure by finite positive sums of masses on \(X\), weakly. Their potentials converge locally uniformly. Each finite atom term \(mG_y\) is a positively weighted \(|x-y|-|y|\) plus a linear term. An infinity term \(m G_{\infty u}\) is a locally uniform limit of the positive two-focus contributions
\[
\frac{mR}{2}\big(|x-Ru|+|x+Ru|-2R\big),\qquad R\to\infty.
\]
The remaining linear term \(\langle\beta,x\rangle\) at each finite stage is approximated by the single positive focus \(|\beta|(|x+R\beta/|\beta||-R)\), or omitted for \(\beta=0\). Take \(R\) large enough for the required accuracy on each growing compact set; \(\beta\) need not stay bounded across stages. Thus there are finite positively weighted distance sums minus constants converging locally uniformly to \(F\). Approximate the weights by positive rationals, using \(\big||x-y|-|y|\big|\le|x|\), and multiply each inequality by a common denominator. This gives ordinary unweighted multifocal sublevel inequalities at the chosen level \(c\), after shifting their constants. Distinct foci, if required, are obtained by arbitrarily small perturbations of repetitions and the resulting potentials retain the convergence.

The sublevels of these approximants converge to \(K\): fix a large sphere beyond \(K\) with a positive gap \(F-c\), and a point \(x_0\in\operatorname{int}K\) with \(F(x_0)<c\). Local uniform convergence preserves both strict signs there; convexity implies no sublevel point can lie beyond the sphere. Within it, each compact subset of the exterior is eventually excluded, and each slightly shrunken homothetic copy of \(K\) about \(x_0\) is eventually included by the strict interior inequality. The same shrunken and expanded homothetic sandwiches imply Hausdorff convergence of their boundaries, by taking intersecting points on each ray from \(x_0\). Conversely boundary convergence implies body convergence by taking convex hulls. The levels are above the minimum for all sufficiently large indices by the strict sign at \(x_0\).

**Matrix and dual forms.** The finite part of \(\nu\) gives \(d\mu=(1+|y|)d\nu\); its boundary part gives \(Q=\int (I-uu^\top)d\nu_\infty(u)\). In particular \(\operatorname{tr}Q=(d-1)\nu_\infty(S^{d-1})\), and (4) follows. Conversely if \(m=\operatorname{tr}Q/(d-1)\), then \(mI-Q\) is positive semidefinite of trace \(m\), hence a sum of positive rank-one projectors of total weight \(m\). Taking complementary projectors represents \(Q\) as asserted. The restrictions of (1) to \(\partial K\) form a compact parametrized family in the sup norm. Probability averages equal its closed convex hull, also after taking the quotient by affine restrictions: approximate measures by finite ones for one inclusion and take a weakly convergent subsequence of finite probability measures for the other. Hahn–Banach separation of a point outside this compact convex set gives a continuous linear functional strictly positive on all generators. Lift to \(C(\partial K)\) and use the Riesz representation theorem; the lifted functional annihilates affine functions, so positivity on the generators is exactly (3). This proves the equivalent criterion without any approximating sequence.

**Flat pieces.** In any dimension \(d\ge2\), a body in this closure can have nontrivial boundary segments on at most one line. For a segment with direction \(e\) and line \(L\), equality in its midpoint convexity inequality implies that \(\mu\) is supported on \(L\) outside the segment's relative interior, and \(Qe=0\). Indeed the Jensen deficits in the integral are nonnegative, with equality for a finite focus exactly at the indicated collinear positions; \(Qe=0\) follows from positive semidefiniteness. If \(Q\ne0\), its projector representation forces all its infinity directions parallel to \(e\), hence its kernel is just the line in direction \(e\). Two different lines carrying segments would then be parallel and force \(\mu=0\); but a quadratic-plus-affine with \(Qe=0\) has an unbounded nonempty strict sublevel along \(e\). If \(Q=0\), two different lines force \(\mu\) to be supported at their intersection, if any. A single finite focus gives \(F(x)=m|x-y|+\beta\cdot x+\text{constant}\); a bounded sublevel above its minimum requires \(|\beta|<m\) by following the ray through \(y\) in direction \(-\beta\) (for equality the ray stays at the global minimum). A flat segment would have to be collinear with \(y\), by strict midpoint convexity for any other chord. Along each ray from \(y\) the slope is strictly positive, so no such boundary segment exists. The planar one-segment obstruction has the above 1982 antecedent.

## 2. The signed variant is universal, even with one embedded boundary

**Theorem 2.** For every full-dimensional convex body \(K\subset\mathbb R^d\), \(d\ge2\), there are compact star-shaped bodies \(K_j\) with one embedded topological sphere as boundary such that both bodies and boundaries converge to \(K,\partial K\), and each boundary is exactly an entire signed multifocal level
\[
\sum_{i=1}^{m_j}|x-p_{ji}|-\sum_{i=1}^{m_j}|x-q_{ji}|=c_j .
\tag{5}
\]
The approximants need not themselves be convex. In particular when \(d=2\) the approximation is by single closed curves, not by selecting pieces of a level with uncontrolled other components.

For \(y,z\in\mathbb R^d\) put \(D_{y,z}(x)=|x-y-z|-|x-y|-|x-z|+|x|\). It belongs to \(C_0(\mathbb R^d)\) because the constant and directional affine terms in the large-\(|x|\) expansion cancel, leaving \(O_{y,z}(1/|x|)\). The real span of these functions is dense in \(C_0\). Otherwise a nonzero finite real signed measure \(\sigma\) annihilates all of them, and the continuous function \(f(y)=\int(|x-y|-|x|)d\sigma(x)\) is additive, hence linear. For every Schwartz function \(\psi\) whose Fourier transform is compactly supported away from zero,
\[
0=\int f(y)\psi(y)dy
=\int_{\mathbb R^d} (|\cdot|*\psi)(x)d\sigma(x).
\]
Fubini is justified by \(\big||x-y|-|x|\big|\le |y|\), and the subtraction cancels for \(\int\psi=0\). The Fourier multiplier of \(|\cdot|\) off zero is a nonzero constant times \(|\xi|^{-d-1}\). This follows directly from \(|x|=c_d\int(1-\cos(x\cdot\xi))|\xi|^{-d-1}d\xi\), whose normalization follows by scaling and rotational symmetry; the integral is finite both near zero and infinity. Testing this formula against \(\psi\) leaves the smooth multiplier on the Fourier support away from zero (for each fixed convolution point Fubini follows from integrability against \(1+|y|\)). Thus the displayed identity makes \(\widehat\sigma\) vanish off zero by division by that multiplier, and continuity makes it vanish everywhere. This contradicts \(\sigma\ne0\) and proves density.

We also need a Lipschitz approximation on top of uniform approximation, to ensure a unique radial crossing. If \(h\in C_c^\infty(\mathbb R^d)\), first fix a compact smooth approximate identity \(\eta\) so that \(h*\eta\) approximates \(h\) in \(C^1\). Uniformly approximate \(h\) by a finite combination \(U\) of the \(D_{y,z}\). Then \(U*\eta\) approximates \(h*\eta\) in sup norm and gradient sup norm, with error bounded by \(\|U-h\|_\infty(\|\eta\|_1+\|\nabla\eta\|_1)\). Approximate \(U*\eta\) by a finite quadrature combination of translates of \(U\), taking cells of diameter at most \(a\) in the support of \(\eta\) and weights equal to their \(\eta\)-masses. This converges in sup norm and in the essential sup norm of the weak gradient: for each individual distance term, gradient differences for translated foci at distance more than \(\sqrt a\) from \(x\) are \(O(\sqrt a)\) by the unit-vector derivative bound; quadrature cells meeting the remaining ball have total \(\eta\)-mass \(O((\sqrt a+a)^d)\), uniformly in \(x\), and gradient differences there are bounded by two. Function values converge uniformly by the distance Lipschitz bound. A translated \(D_{y,z}\) still has two positive and two negative unit focus terms. These bounded functions and bounded gradients also allow the final finite coefficients to be rounded to rationals. In particular \(h\) is approximable by rational signed combinations in sup norm and Lipschitz seminorm, the latter bounded by the essential supremum of the weak gradient (e.g. smooth by convolution and pass to the limit).

Translate so \(0\in\operatorname{int}K\), and let \(R(\omega)>0\) be a smooth uniform approximation on \(S^{d-1}\) to its continuous radial function. Choose a smooth increasing truncation \(\psi\) with \(\psi(s)=s\) near zero, negative for \(s<0\), positive for \(s>0\), and constant \(-1,1\) outside a small symmetric interval of radius less than \(\min R/2\). Then \(F(x)=\psi(|x|-R(x/|x|))\) is smooth everywhere, is \(1\) outside a compact set, and has radial derivative one in a uniform neighborhood of the radial surface \(R\). Approximate \(F-1\) as in the preceding paragraph by rational coefficients and add 1 to get \(F_j\) uniformly close and with \(\operatorname{Lip}(F_j-F)<1/2\). Uniform closeness implies strict signs outside a shrinking radial neighborhood and preserves the signs on its two edges. In this neighborhood \(F_j\) is strictly increasing along rays, since \(F\) increases with slope one. The unique crossing radius is continuous by continuity of \(F_j\) and uniqueness, and converges uniformly to \(R\) as the approximation errors tend to zero. Thus the entire zero set is a single radial sphere and the negative sublevel is the compact star-shaped body it encloses. Multiply by a common denominator of the finitely many rational coefficients of the signed-distance combination; balancing each difference block gives equal positive and negative focus counts, and the constant term moves to the right-hand side of (5). Taking the approximation to the original radial body successively finer proves the claim.
