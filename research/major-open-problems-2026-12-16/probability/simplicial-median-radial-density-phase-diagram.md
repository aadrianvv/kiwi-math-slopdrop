# Closed simplicial medians at singular or vanishing radial centers

Research proof, 18 December 2026. Same project as the [smooth spherical result](arcones-chen-gine-planar-simplicial-median-and-deza-expected-maximum.md). Independently checked within the project; not externally refereed.

## 1. The phase diagram

Fix \(d\ge2\), and let the observations have a radial probability density \(f(y)=F(|y|)\) in \(\mathbb R^d\). Suppose \(f\) is \(C^2\) off the origin, \(f,Df,D^2f\) are integrable outside a neighborhood of the origin, and for some \(c>0\) and \(\alpha>1\),
\[
 F(r)\sim c r^{\alpha-d},\qquad
 |F^{(j)}(r)|\le C r^{\alpha-d-j}\quad(0<r<r_0,\ j=0,1,2).
\]
Write \(D_n(x)\) for the proportion of all distinct-index simplices whose **closed** convex hull contains \(x\), \(M_n=\max_x D_n(x)\), and let \(\widehat x_n\) be any measurable maximizer. Put \(m=d+1\) and
\[
 k=(d-1)\mathbb E|X|^{-1},\quad
 c_d=\frac{2^{-d}\Gamma(d/2)^2}{\pi\Gamma((d+1)/2)^2},
 \quad A=m k^2c_d,\quad L=m d k c_d,\quad
 B=m(1-2^{-d}),\quad \lambda_d=m d c_d/2.
\]
Here \(0<k<\infty\). Let \(G\sim N(0,I_d/d)\), \(Y=(d/k)G\), and \(J_0=A|Y|^2/2\), which has law \(\lambda_d\chi^2_d\). The joint limits of
\(\left(\sqrt n\,\widehat x_n,\ n(M_n-D_n(0))\right)\) are as follows:

* If \(\alpha>2\), the limit is \((Y,J_0)\), and the probability that any maximizer is an observation tends to zero.
* If \(1<\alpha<2\), the limit is \((Y,J_0+B)\), and with probability tending to one **every** maximizer is an observation.
* If \(\alpha=2\), independently of \(Y\) let \(\Pi\) be a Poisson point process with intensity \(\nu(dz)=c|z|^{2-d}\,dz\). Let \(Z_*(Y)\) be its nearest point to \(Y\), and \(R_*=\left|Z_*(Y)-Y\right|\). The limit is
\[
 \left(
   \begin{cases}Z_*(Y),& A R_*^2/2<B,\\Y,& A R_*^2/2>B,\end{cases}
   \quad J_0+(B-A R_*^2/2)_+
 \right).
\]
In this case the limiting probability that the selected maximizer is an observation is
\(\mathbb E[1-e^{-\nu(B(Y,\sqrt{2B/A}))}]\), strictly between zero and one, and the limiting location is **nonnormal in every \(d\ge2\)**.

The gains in all three regimes are uniformly integrable, so
\(\mathbb E M_n=2^{-d}+n^{-1}\mathbb E J+o(n^{-1})\) with \(J\) the indicated limiting gain. For critical \(\alpha=2\) and \(d>2\) the Poisson displacement from \(Y\) is in general not independent of \(Y\). All statements transfer by nondegenerate affine transformations with the usual transformed location.

This concerns the ambient, closed-inclusion empirical median and the deepest closed count. The target context is [Arcones–Chen–Giné (1994), §3](https://doi.org/10.1214/aos/1176325637) (their open-simplex normality theorem and the closed convention issue), and [Deza–Huang–Stephen–Terlaky (2006), Question 5.5](https://www.sfu.ca/~tstephen/Papers/csd.pdf#page=17), not the median constrained to sample points. For smooth positive planar densities the \(\alpha=2,d=2\) law agrees with the linked spherical baseline. The new features are the density-controlled threshold in every dimension, higher-dimensional critical nonnormality outside the smooth-density hypotheses, and the additional gain in the dense-center regime. [Jentsch–Nagy–Wendler, arXiv:2608.11131](https://arxiv.org/html/2608.11131v1) concern fixed-query depth, not this maximization. No assertion is made for \(\alpha\le1\).

## 2. \(L^1\) angular expansion when pointwise angular densities can blow up

Choose \(0<\delta<\min(1,\alpha-1,\alpha/2)\). The radial bounds imply
\[
 \|f(\cdot+x)-f-Df\cdot x\|_1\le C |x|^{1+\delta}.                 \tag{1}
\]
Indeed for \(r=|x|\), the integral over \(|y|\le2r\) is at most \(C r^\alpha\), bounding the translated \(f\) by its mass inside \(3r\) and the derivative term by \(r\int_{|y|\le2r}|Df(y)|\,dy\). Outside that ball, Taylor with integral remainder bounds it by \(C r^2\int_{|w|\ge r}|D^2 f(w)|\,dw\). The latter integral is \(O(1+r^{\alpha-2})\) when \(\alpha\ne2\), and \(O(1+\log(1/r))\) when \(\alpha=2\). In particular no linewise bound at a direction through the origin is presumed.

Let \(p_x\) be the density of the direction of \(X-x\) relative to uniform probability \(\sigma\) on \(S^{d-1}\). Pushforward contracts the total variation of signed densities, so (1), in polar coordinates, gives
\[
             \|p_x-1+k(x\cdot u)\|_{L^1(\sigma)}\le C |x|^{1+\delta}. \tag{2}
\]
The derivative uses \(\int_0^\infty r^{d-1}F'(r)\,dr=-(d-1)\int_0^\infty r^{d-2}F(r)\,dr\); the boundary term vanishes at zero by \(\alpha>1\), and at infinity because \(r^{d-1}F(r)\) and its derivative are integrable there.

As in the baseline, for one fixed direction and \(d\) independent uniform directions the origin-containment probability is \(2^{-d}\). For two fixed unit directions \(u,v\) and \(d-1\) independent uniform directions the probability is
\(K(u,v)=2^{-(d-1)}\arccos(u\cdot v)/\pi\) away from collinear pairs. To see the latter, the other unoriented lines span an isotropic hyperplane; opposite signs of the normal coordinates have probability \(\arccos(u\cdot v)/\pi\), and then one of the \(2^{d-1}\) choices of line orientations works. Integrating \(v K(u,v)\) against \(\sigma\) gives \(-c_d u\) (spherical first-coordinate integration by parts as in the baseline). Write \(\rho(x)=\mathbb E D_n(x)\), and \(J(x,u)\) for the containment probability with one fixed direction \(u\) and \(d\) independent directions of density \(p_x\). Expanding the products of their angular measures in (2) now yields
\[
 \rho(x)=2^{-d}-A|x|^2/2+O(|x|^{2+\delta}),\qquad
 \sup_u|J(x,u)-2^{-d}-d k c_d\,x\cdot u|=O(|x|^{1+\delta}).        \tag{3}
\]
Every one-factor term for the first formula is exactly zero because \(p_x-1\) has total mass zero and the fixed one-direction conditional is constant; the two-factor terms are \(\binom{d+1}{2}(-k^2 c_d/d)|x|^2\). Products of signed corrections are bounded in total variation, so bounded containment suffices in both formulas even if \(p_x\) is unbounded. The centered population depth is strictly maximal at zero: by the [equality condition of Wagner–Welzl, Corollary 3.7](https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=12), any other maximizer would have every hyperplane through it bisect the measure; the perpendicular hyperplane through any \(x\ne0\) fails that condition by positivity near zero. Continuity by dominated convergence and \(\rho(x)\le mP(|X|\ge|x|)\) imply a strict population gap outside every fixed neighborhood.

## 3. Empirical compensation uniformly through the cusp

Let \(u_y=y/|y|\) off zero and assign an arbitrary unit direction at zero. The first Hoeffding projection is \(H_x(y)=J(x,u_{y-x})\) if \(y\ne x\), and \(H_x(x)=1\). Put \(H_x^\circ(y)=J(x,u_{y-x})\) everywhere (using the arbitrary direction at \(y=x\)). Thus \(P(H_x-H_x^\circ)=0\), and almost surely for every \(x\) the empirical first-projection difference is exactly
\[
 m P_n(H_x-H_x^\circ)=\frac mn(1-H_x^\circ(x)){\bf1}_{\{x\in\{X_i\}\}}.       \tag{4}
\]
This is bounded by \(m/n\) and, after multiplying by \(n\), the mark's amplitude tends uniformly to \(B\) as \(x\to0\).

Define \(S_x(y)=H_x^\circ(y)-2^{-d}-d k c_d\,x\cdot u_y\). From (3) and the elementary bound on the difference of the two unit directions,
\[
 \sup_{|x|\le r}|S_x(y)|
 \le E_r(y):=C\left(r^{1+\delta}+r\min(1,r/|y|)\right),             \tag{5}
\]
where the last minimum is one at zero. Here \(E_r\le C'r\) and \(P E_r^2\le C' r^{2+2\delta}\): integrate the square of \(\min(1,r/s)\) against the radial mass \(O(s^{\alpha-1})\,ds\) for \(s\le r_0\). The resulting powers are \(r^\alpha\) for \(\alpha<2\), \(r^2\log(e/r)\) for \(\alpha=2\), and \(r^2\) for \(\alpha>2\); all are \(O(r^{2\delta})\).

The class \(\{S_x\}\) has bounded envelope on a fixed ball of parameter values and uniform polynomial \(L^2(Q)\) covering numbers. The unmodified projection \(H_x\) inherits this from the VC class of simplex memberships by Jensen and use of \(Q\otimes P^{m-1}\), while modifying it adds a uniformly bounded weighted-singleton class. For the latter a cover uses the zero function and indices at atoms of \(Q\)-mass at least a constant times the squared radius; there are polynomially many. The linear directional term has finite-dimensional polynomial covering by an ordinary bounded Euclidean net. The ensuing entropy bound remains uniform on every smaller ball.

Here are details of the rate that is needed for maxima, not just a central limit theorem at fixed points. Conditionally on the data, the normalized symmetrized first projection has subgaussian increments in the metric \(L^2(P_n)\). With zero in the class, set \(\Delta=(P_n E_r^2)^{1/2}\). Dyadic metric nets of radii \(2^{-j}\Delta\) and the union bound on subgaussian tails give conditional \(L^q\) supremum at most \(C_q\Delta\sqrt{\log(e/\Delta)}\) for bounded small \(\Delta\). This follows by summing \(2^{-j}\Delta\) times the square root of the log covering number plus \(q\). The random metric is on a finite support, so the net limit poses no measurability difficulty; Borel parameterizations also give universally measurable suprema. Since \(E_r^2\le C r^2\) and its mean is at most \(C r^{2+2\delta}\), Bernstein gives
\(\Pr(\Delta>C' r^{1+\delta})\le e^{-c n r^{2\delta}}\) for a sufficiently large constant \(C'\). On the exceptional event the deterministic bound \(\Delta\le C r\) applies. Therefore symmetrization and \(r\ge n^{-1/2}\) give, uniformly for small \(r\) and fixed finite \(q\),
\[
 \left\|\sup_{|x|\le r}|(P_n-P)S_x|\right\|_q
 \le C_q n^{-1/2} r^{1+\delta}\sqrt{\log(e/r)}.                       \tag{6}
\]
Indeed the extra exceptional factor is \(r^{-\delta}e^{-c n r^{2\delta}/q}\), uniformly bounded under \(r\ge n^{-1/2}\) since \(\delta<1\).

The canonical \(j\ge2\) Hoeffding remainder \(R_n\) obeys the bounds of §3 of the spherical baseline without any smoothness of \(f\): the proof uses only VC entropy, canonical split-sample chaos, and almost-sure absence of a simplex facet containing the fixed origin. In particular \(\|\sup_x|R_n(x)|\|_q=O(n^{-1})\) and \(n\|\sup_{|x|\le r}|R_n(x)-R_n(0)|\|_q=o_{r\downarrow0}(1)\) uniformly in \(n\ge2m\). The global bound \(\|\sup_x|D_n(x)-\rho(x)|\|_q=O(n^{-1/2})\) likewise uses only entropy and absolute continuity.

Consequently with \(G_n=\sqrt n\,P_n u_X\), for each fixed \(K\) there is the following expansion uniformly over \(|y|\le K\):
\[
 n(D_n(y/\sqrt n)-D_n(0))
  = L G_n\cdot y-A|y|^2/2+B{\bf1}_{\{y\in\{\sqrt n X_i\}\}}
        +o_{\Pr}(1).                                                \tag{7}
\]
Here (6) with \(r=\max(1,K)/\sqrt n\) vanishes after multiplication by \(n\); (3), (4) and the canonical increment estimate supply the other terms.

For localization and expectation, the global bound with \(q>2\) first places **all** maximizers in a fixed small ball outside probability \(o(n^{-1})\). Choose the ball so \(\rho(x)-\rho(0)\le-a|x|^2\) in it. Use shells \(r_j/2\le |x|\le r_j\) with \(r_j=2^j/\sqrt n\), taking the last shell up to that fixed radius. The moment bound (6) divided by \(r_j^2\) is at most \(C_q n^{-\delta/2}2^{-j(1-\delta)}\sqrt{\log(en)}\). Thus the probability that the projection error times \(m\) exceeds \(a|x|^2/2\) on any shell is \(O_q(n^{-q\delta/2}(\log(en))^{q/2})=o(n^{-1})\) with \(q\delta/2>1\). On \(|x|\le n^{-1/2}\) the same moment bound makes \(n m\sup |(P_n-P)S_x|\) at most one outside another such event. We obtain the bound
\[
 -\tfrac a2 |x|^2+L |G_n||x|/\sqrt n +m/n+2\sup_z |R_n(z)|
\]
on the shells for the improvement over zero. Since a maximizer has nonnegative improvement, this proves tightness of the root-\(n\) locations. It also bounds the scaled deepest gain on the good event, including its innermost ball, by \(C(1+|G_n|^2+n\sup|R_n|)\), with uniformly bounded moments of fixed order. On the bad event the gain is at most \(n\) and its expectation is \(o(1)\). This proves the asserted uniform integrability.

## 4. The three limiting mark configurations

The unmarked quadratic in (7) is \(A|Y_n|^2/2-A|y-Y_n|^2/2\), with \(Y_n=(d/k)G_n\Rightarrow Y\) by the angular CLT. On any fixed compact ball, the expected number of marks is \(O(n^{1-\alpha/2})\), so with \(\alpha>2\) there are no marks there with high probability. For \(\alpha<2\), each ball in a fixed finite interior covering net of a compact ball has sampling probability at least \(c_{\mathrm{net}}n^{-\alpha/2}\) in the root-\(n\) coordinates (integrate \(F\) on its dilation); all these balls have a mark with probability tending to one. Every compact is thus filled with marks to arbitrarily small fixed mesh in probability. On this event the best marked quadratic approaches its peak plus \(B>0\), while unmarked values are at most the peak plus the uniform error. Thus all true maximizers are marks with probability tending to one and approach \(Y_n\); the unmarked peak alone governs the sparse case. The localization handles the complement of a large compact.

If \(\alpha=2\), the rescaled intensities \(n^{1-d/2} f(z/\sqrt n)\,dz\) converge on compacts to \(\nu(dz)=c|z|^{2-d}\,dz\), by the integrable domination \(C|z|^{2-d}\). The joint Laplace–Fourier transform with \(G_n\) factors asymptotically as in the smooth baseline: the test-function correction in a fixed compact is on a set of probability \(O(n^{-1})\), where the angular CLT exponential differs from one by \(O(n^{-1/2})\). Thus the limiting Poisson process is independent of \(Y\). Its intensity is diffuse and locally finite with infinite total mass, so nearest points are unique and finite almost surely, and the squared distances do not hit the threshold \(2B/A\). On a deterministic compact ball, the convergence matches the finite lists of marks away from its boundary, and (7) vanishes uniformly there. Strict quadratic separation, strict nearest-point margin and the strict threshold then imply the asserted joint argmax and gain limits, and the asserted point-membership probabilities. In the unmarked-winning regime one can choose points arbitrarily close to \(Y_n\) avoiding the finite sample points to achieve the unmarked peak to \(o(1)\). Large compact radii suffice by tightness and the fixed distance threshold. This proves the phase diagram and the expansion for \(\mathbb E M_n\), since \(\mathbb E D_n(0)=2^{-d}\).

For nonnormality at criticality, denote the limiting location by \(W\), and put \(\epsilon=\sqrt{2B/A}/10>0\), \(\sigma^2=d/k^2\). The bounded displacement \(|W-Y|\le10\epsilon\) shows
\(\lim_{R\to\infty}R^{-2}\log P(|W|\ge R)=-1/(2\sigma^2)\). By rotation invariance and finite moments, if \(W\) were Gaussian it would have to have exactly the law of \(Y\). But whenever \(|Y|\in[R-3\epsilon,R-2\epsilon]\), require one mark in the ball of radius \(\epsilon/4\) centered at \(Y+4\epsilon\,Y/|Y|\) and no other mark in \(B(Y,10\epsilon)\). Its conditional probability is the intensity of the small ball times \(e^{-\nu(B(Y,10\epsilon))}\), at least \(C R^{2-d}\) for all sufficiently large \(R\). This mark is nearest, wins, and has norm greater than \(R\). Thus
\[
 \frac{P(|W|\ge R)}{P(|Y|\ge R)}
 \ \ge C R^{2-d}
 \frac{P(R-3\epsilon\le|Y|\le R-2\epsilon)}{P(|Y|\ge R)}
 \ \longrightarrow\ \infty .
\]
The last ratio before multiplication grows at least as a positive power of \(R\) times \(\exp(2\epsilon R/\sigma^2)\), by the explicit radial Gaussian density. This contradicts the proposed Gaussian law in every dimension.