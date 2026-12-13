# The regular octagon is not a Turán domain

*Proposed negative answer to Kolountzakis, [Orthogonal Fourier analysis on domains, Question 2](https://eigen-space.org/mk/ps/fuglede.pdf#page=25).*

For $K=-K$ a compact convex body with nonempty interior in the plane, let $U=\operatorname{int}(2K)$. Denote by $T(U)$ the supremum of $\int f$ over continuous positive definite $f$ supported in $U$, $f(0)=1$. By dilating, the same supremum is obtained if support in $2K$ is allowed.

**Theorem.** For the regular octagon $K$ centered at the origin,
$$
T(U)>|K|=\tfrac14|U|.
$$

The regular octagon is explicitly singled out in [1, Question 2] and [2, §1]. The argument below concerns the continuous problem, not its finite-group or lattice variants. It uses no numerical tests. In contrast with a single-direction perturbation, we exploit a compatibility condition between different directions forced by the open spectral gap along each side.

Write $z_y(\xi)=e^{-2\pi i y\cdot\xi}$ and use this sign for Fourier transformation. Put $g=\widehat{1_K}$. The autocorrelation of $1_K$, normalized at zero, gives $T(U)\ge |K|$. Suppose equality holds.

## 1. A necessary quadrature measure

There is then a positive translation-bounded measure $\mu$ supported on $\{0\}\cup\{g=0\}$ such that
$$
\widehat\mu=\delta_0\quad\text{in }U \tag{1}
$$
as distributions. We include the proof so that no dual attainment assumption is needed.

Let $E$ be the real vector space of real-valued continuous integrable functions $F$ on the frequency plane with Fourier support in $2K$. The functional
$$
\mathcal L(F)=\int F-\frac{F(0)}{|K|}
$$
is positive on $E$: for $F\ge0$ use the inverse transform of its even part as a positive definite test function, normalizing if nonzero. Moreover $|g|^2\in E$ and $\mathcal L(|g|^2)=0$ by Plancherel.

Every compactly supported continuous function is bounded in absolute value by some nonnegative member of $E$. In fact $E$ contains a positive weight $w\gg(1+|\xi|)^{-4}$, for instance
$$
w(\xi)=\prod_{k=1}^2\left[\operatorname{sinc}(\eta\xi_k)^2+
\operatorname{sinc}(\eta\xi_k-1/2)^2\right],
\quad \operatorname{sinc}(t)=\frac{\sin\pi t}{\pi t},
$$
using the continuous extension at zero and a small $\eta>0$. The Fourier support lies in $[-\eta,\eta]^2$; the lower bound follows from $\sin^2+\cos^2=1$.

On $E+C_c(\mathbb R^2;\mathbb R)$ take the sublinear functional
$$
p(X)=\inf\{\mathcal L(Y):Y\in E,\ Y\ge X\}.
$$
The majorants for both $X$ and $-X$ show that it is finite, and it agrees with $\mathcal L$ on $E$. Hahn–Banach extends $\mathcal L$ to a functional dominated by $p$, necessarily positive by testing $-X$ for $X\ge0$. Its restriction to $C_c$ gives a positive Radon measure $\sigma$. By nonnegative compact cutoffs, $\int F\,d\sigma\le\mathcal L(F)$ for $0\le F\in E$, so $\sigma$ is supported on the zeros of $g$. Equality of the extended functional with integration against $\sigma$ holds on every Schwartz function in $E$: after compact cutoff, the remainder is bounded in absolute value by $o(1)w$ in the pointwise order, and both functionals are finite on $w$.

Put $\mu=\sigma+|K|^{-1}\delta_0$. Then $\int F\,d\mu=\int F$ for Schwartz tests with Fourier support in $2K$, also complex tests by taking real and imaginary parts. Taking all translates of a nonnegative Schwartz test positive near zero with Fourier support in $U$ proves translation boundedness (uniform mass on unit balls). Such a test is obtained by squaring the absolute value of the transform of a small smooth bump with nonzero integral. Thus $\mu$ is tempered and the asserted identity on tests yields (1).

## 2. Homogeneous moments and their halfspace supports

Take the vertices $v_j=(\cos(j\theta),\sin(j\theta))$ with $\theta=\pi/4$ and indices modulo $8$. Write $y_j=v_j+v_{j+1}$ and $Z_j=2v_j$. Use the finite list of offsets consisting of:
* zero and all $v_j-v_i$;
* the $Z_j-Z_{j+1}$;
* negatives of all these offsets.

This includes $y_j,Z_j$ since $v_{i+4}=-v_i$. Each $y_j$ is in the relative interior of one side of $2K$, with unit outward normal $\nu_j$.

Choose $\psi\ge0$ even Schwartz with integral one and $\widehat\psi$ supported in a sufficiently small ball about zero. This is possible by squaring a transform as above. Define
$$
\phi_y(\xi)=\int z_y(\zeta)\psi(\xi-\zeta)\,d\mu(\zeta).
$$
Then $\phi_0=1$, $|\phi_y|\le1$ and
$$
\widehat{\phi_y}(\eta)=\widehat\psi(\eta)\widehat\mu(\eta+y).
$$
By (1), $\phi_y=0$ at every nonzero listed offset $y\in U$, taking the support ball small enough to stay inside $U$ after translation by such $y$ and to avoid zero there. For $y=y_j$ the ball translated to $y_j$ meets only its one side, and avoids zero; thus
$$
\operatorname{supp}\widehat{\phi_{y_j}}
 \subset\{\eta:\eta\cdot\nu_j\ge0\}. \tag{2}
$$

Pass to simultaneous weak-star limits in $L^\infty(\mathbb R^2)$ along a sequence $R\to\infty$ of
$$
\frac1{\log R}\int_1^R\phi_y(r\xi)\,\frac{dr}{r},
$$
calling them $m_y$. Compactness follows by the uniform bound and separability of $L^1$. These limits are homogeneous of degree zero: scaling $\xi$ by any fixed positive factor changes the averages in sup norm by $O(1/\log R)$. Equivalently, in log-polar coordinates the limit is translation invariant in the first variable and hence independent of it almost everywhere, as follows also by taking its distributional derivative there. We use the notation $m_y$ for the resulting angular functions as well. The bound by one and the zero and unit identities persist. Most importantly,
$$
\operatorname{supp}\widehat{m_{y_j}}\subset\{\eta:\eta\cdot\nu_j\ge0\}, \tag{3}
$$
because each positive dilation preserves the halfspace support (2), and weak-star convergence implies convergence as tempered distributions.

For each adjacent pair $Z_j,Z_{j+1}$ we have
$$
|m_{Z_j}|^2+|m_{Z_{j+1}}|^2\le1\quad\text{a.e.} \tag{4}
$$
Indeed $|Z_j-Z_{j+1}|=4\sin(\pi/8)<2\cos(\pi/8)$, the inradius of $2K$. Hence the two characters are orthonormal under the probability $\psi(\xi-\zeta)d\mu(\zeta)$ for each $\xi$, and their scalar products with $1$ obey Bessel's inequality. The bound by the Euclidean unit ball persists under averages and weak-star limits (test countably many dense linear functionals).

## 3. Equations at the vertices

Let $e_j=v_{j+1}-v_j$, $\ell_j(\xi)=e_j\cdot\xi$ and
$$
a_j(\xi)=\frac{\det(e_{j-1},e_j)}{\ell_{j-1}(\xi)\ell_j(\xi)}.
$$
Away from the finitely many lines $\ell_i=0$, the polygon Fourier formula is
$$
4\pi^2 g(\xi)=\sum_i a_i(\xi)z_{v_i}(\xi). \tag{5}
$$
For example integrating $\operatorname{div}_x(\xi e^{-2\pi i x\cdot\xi})$ over $K$ gives $4\pi^2|\xi|^2g(\xi)$ as the sum of
$\frac{\xi\cdot(e_{i,2},-e_{i,1})}{\xi\cdot e_i}(z_{v_i}(\xi)-z_{v_{i+1}}(\xi))$ over all edges. Collecting terms proves (5).

For each $j$,
$$
\sum_i a_i(\xi)m_{v_j-v_i}(\xi)=0\quad\text{a.e.} \tag{6}
$$
Here are details of the limiting step. On any compact set of $\xi$ avoiding the exceptional lines,
$$
4\pi^2r^2\int z_{v_j}(\zeta)\overline{g(\zeta)}
                 \psi(r\xi-\zeta)\,d\mu(\zeta)\ \longrightarrow\ 0
$$
uniformly, since only the atom at zero contributes. In the region $|\zeta-r\xi|\le\sqrt r$, insert the conjugate of (5). The rescaled coefficients $r^2a_i(\zeta)=a_i(\zeta/r)$ differ from $a_i(\xi)$ by $O(r^{-1/2})$, and the window has mass one. The complementary region is negligible to any fixed polynomial order by translation boundedness, Schwartz decay, and boundedness of $g$. Therefore $\sum_i a_i(\xi)\phi_{v_j-v_i}(r\xi)\to0$ locally uniformly off the exceptional lines. Taking the logarithmic averages and weak-star limits gives (6).

Only $i=j$ and $i=j+4,j+4\pm1$ contribute in (6). In fact $v_j-v_i$ is on the boundary of $2K$ if and only if $v_j,-v_i$ share a supporting line. Since $a_{i+4}=a_i$, dividing by $a_j$ gives
$$
1+m_{Z_j}+r_j m_{y_j}+r_{j-1}^{-1}m_{y_{j-1}}=0,\qquad
r_j=\frac{a_{j+1}}{a_j}=\frac{\ell_{j-1}}{\ell_{j+1}}. \tag{7}
$$
Each of $r_jm_{y_j}$ and $r_j^{-1}m_{y_j}$ is essentially bounded. Indeed in (7) the two possible pole lines are $\ell_{j+1}=0$ and $\ell_{j-2}=0$, which are distinct. Near either pole on the circle, the other coefficient is bounded, so (7) bounds the singular term. Apply this also at $j+1$.

Use orthonormal coordinates $(t,n)$ along $e_j/|e_j|$ and $\nu_j$ in the $\xi$-plane. The directions of $e_{j-1},e_{j+1}$ differ from that of $e_j$ by $\mp\pi/4$, so
$$
r_j=\frac{t+n}{t-n},\qquad
r_j+r_j^{-1}=\frac{2(t^2+n^2)}{t^2-n^2}. \tag{8}
$$
In particular $m_{y_j}(t,n)/(t^2-n^2)=O((t^2+n^2)^{-1})$ almost everywhere.

## 4. Cancellation from the side

We prove
$$
\int_{S^1}(r_j+r_j^{-1})m_{y_j}\,d\theta'=0 \tag{9}
$$
with ordinary angular measure. This step uses the full halfspace support, not merely pointwise bounded moments.

Write $m=m_{y_j}$. Take a nonnegative smooth function $\chi$ supported in $(1,2)$, not identically zero. For $\epsilon>0$ the function
$$
F_\epsilon(t,n)=
\frac{\chi(|t|)m(t,n)}{(n-t+\mathrm i\epsilon)(n+t+\mathrm i\epsilon)}
$$
has distributional Fourier support in $\{\eta_n\ge0\}$. To verify this directly, multiplication by $\chi(|t|)$ does not change the normal Fourier support, as it is a superposition of tangential modulations. Each reciprocal factor has the representation
$$
\frac1{u+\mathrm i\epsilon}
=-\mathrm i\int_0^\infty e^{-\epsilon v}e^{\mathrm i vu}\,dv,
\qquad u=n\pm t .
$$
All these modulations shift the normal Fourier coordinate by $v/(2\pi)\ge0$. The integrals are absolutely convergent against Schwartz tests, proving the support assertion from (3).

By (8) the functions $F_\epsilon$ are dominated almost everywhere by $C\chi(|t|)/(t^2+n^2)$, an integrable function. Thus $F_\epsilon\to \chi(|t|)m(t,n)/(n^2-t^2)$ in $L^1$. Their continuous Fourier transforms vanish at zero by halfspace support and continuity from $\eta_n<0$, so the limiting integral is zero. In polar coordinates $(t,n)=\rho(\cos\theta',\sin\theta')$, homogeneity and
$$
\int_0^\infty\chi(\rho|\cos\theta'|)\frac{d\rho}\rho
 =\int_0^\infty\chi(u)\frac{du}{u}>0
$$
for almost every $\theta'$ now give (9) by (8).

Finally sum (7) over all eight vertices and integrate over the circle. Each side contributes (9), leaving
$$
\sum_{j=0}^7\int_{S^1}(1+\operatorname{Re}m_{Z_j})\,d\theta'=0 .
$$
Every integrand is nonnegative, so all $m_{Z_j}=-1$ almost everywhere. This contradicts (4), proving the theorem. $\square$

## Sources

1. M. N. Kolountzakis, [Orthogonal Fourier analysis on domains](https://eigen-space.org/mk/ps/fuglede.pdf#page=25), Question 2, p. 25.
2. M. N. Kolountzakis, N. Lev and M. Matolcsi, [The Turán and Delsarte problems and their duals](https://arxiv.org/pdf/2510.10172#page=2), §1. The proof here includes its own necessary duality argument.
3. M. N. Kolountzakis and Sz. Gy. Révész, [On a problem of Turán about positive definite functions](https://arxiv.org/pdf/math/0204086#page=2), §0.

4. L. Eriksson, [Anisotropic Delsarte Separation for the Regular Octagon, All-Dimensions Discrete Turan Equality for Radius-2 Lee Balls, and Certified Sublattice Turan Bounds](https://airr.science/papers/ARR-2026-5NDWACFBKS97ES1R/), December 2026. Its continuous octagon results bound the different Delsarte problem from below and the Turán problem from above, and explicitly leave the continuous Turán half-volume formula open; its strict Turán counterexample concerns 32 lattice points.
