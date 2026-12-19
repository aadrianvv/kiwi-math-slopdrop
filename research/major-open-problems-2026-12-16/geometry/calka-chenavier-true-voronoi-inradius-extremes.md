# The true inradius of a Poisson–Voronoi cell: exact tail, moving center, and spatial maximum

The usual Poisson–Voronoi extreme-radius theorem of [Calka–Chenavier (2014), Theorem 1](https://arxiv.org/pdf/1304.0170#page=2) centers the inscribed ball at the nucleus. [Calka–Schreiber (2005)](https://arxiv.org/pdf/math/0507463#page=2) use this same center in their conditional shape results. Here the ball can be centered anywhere in the cell. The two statistics have different tails by a polynomial factor, hence different \(\log\log n\) terms in their extremes. The new result is for the typical cell and the spatial extremes of this actual largest inscribed ball; it is not the previously known centered inradius, nor the real inradius of a typical *stationary hyperplane*-mosaic cell (which is exponential).

**Theorem.** For the typical homogeneous Poisson–Voronoi cell in each fixed \(d\ge2\), with nucleus 0 and spatial intensity \(\lambda>0\), let \(R\) and \(C\) be its true inradius and incenter. Put \(\tau=2^d\lambda v_d\) where \(v_d\) is the Euclidean unit-ball volume. Then
\[
 \Pr(\tau R^d>z)\sim A_d z^{d/2}e^{-z},\qquad
 A_d=\frac{(2\pi d^2/(d-1))^{d/2}}{2^d d!}\,
       \frac{\Gamma(d/2)^d}{\sqrt\pi\,\Gamma((d+1)/2)^{d-1}} . \tag{1}
\]
In particular \(A_2=2\). Conditional on \(R\ge r\), as \(r\to\infty\),
\[
 \bigl(\tau d r^{d-1}(R-r),\,r^{d/2-1}C\bigr)
 \ \Longrightarrow\ \bigl(E,N\bigr) \tag{2}
\]
with independent \(E\sim\mathrm{Exp}(1)\) and \(N\sim\mathcal N(0,[\tau(d-1)]^{-1}I_d)\). This holds jointly and independently of the conditional outer-extreme process of [the annulus companion](calka-schreiber-large-inradius-extremal-shape.md), measured from the true incenter with the scales there.

For the spatial maximum \(R_{\max,n}\) over all cells whose nuclei are in \(W_n=(n/\lambda)^{1/d}W\), where \(W\) is any bounded Borel window of volume one, one has
\[
 \tau R_{\max,n}^d-\log n-\tfrac d2\log\log n-\log A_d
 \ \Longrightarrow\ G, \qquad \Pr(G\le x)=e^{-e^{-x}}. \tag{3}
\]
The high scores, together with the rescaled nucleus locations in \(W\), converge to a Poisson process of intensity \(dx\,e^{-u}du\) on \(W\times\mathbb R\) (tested above any fixed lower score).

### 1. Laplace formula at the moving incenter

The same argument first works for the radial halfspace process with intensity \(\gamma p^{\alpha-1}dp\,f(u)d\sigma(u)\), \(\alpha>1\), where \(d\sigma\) is spherical area and \(f>0\) is an even continuous probability density. Its cell comprises halfspaces \(y\cdot u\le p\); for Voronoi use \(\alpha=d,\ \gamma=\tau d,\ f=1/|S^{d-1}|\), by polar coordinates of the bisectors. Let \(\Sigma=\int uu^\top f(u)d\sigma(u)\) and
\[
 I_f=\int_{0\in\operatorname{int}\operatorname{conv}(u_1,\ldots,u_{d+1})}
           |\det[(1,u_i^\top)]_{i=1}^{d+1}|\prod_i f(u_i)d\sigma(u_i).
\]
The joint density of \((R,C)=(q,c)\), \(q>0\), is
\[
 \frac{\gamma^{d+1}}{(d+1)!}
    \exp\!\left[-\frac\gamma\alpha\int(q+c\cdot u)_+^\alpha f(u)d\sigma(u)\right]
    \int_{\rm pos} |\det[(1,u_i^\top)]|\,\prod_i (q+c\cdot u_i)_+^{\alpha-1}
                           f(u_i)d\sigma(u_i). \tag{4}
\]
Here “pos” is the condition defining \(I_f\), and the outside residual process given this contact tuple is Poisson on \(p\ge\max(0,q+c\cdot u)\). Indeed the radius maximizes \(\min_i(p_i-c\cdot u_i)\); the cell is bounded almost surely by finitely many surrounding directions. The active normals have 0 in their convex hull by the minimum/subgradient criterion. By absolute continuity they include at least \(d+1\) members (any fewer are linearly independent), and at most \(d+1\) can be tangent at the same ball because offsets have joint densities; the \(d+1\) normals affinely span. Positive spanning also makes the optimum unique, since any displacement worsens one active inequality. Conversely a positive-spanning tuple with all other halfspaces avoiding the open ball determines its largest ball. Change each ordered contact tuple's offsets by \(p_i=q+c\cdot u_i\), with the determinant in (4), use the Poisson factorial formula and void probability, and divide by \((d+1)!\). This proves the density and residual law.

Write \(c=q^{1-\alpha/2}w\). Evenness cancels the linear term in the exponent, and uniformly on compact \(w\)-sets its void exponent is
\[
 \frac\gamma\alpha q^\alpha +\frac{\gamma(\alpha-1)}2 w^\top\Sigma w+o(1).
\]
For domination, \(G(v)=\int(1+v\cdot u)_+^\alpha f(u)d\sigma-1\) is positive for \(v\ne0\) by strict Jensen on a band where \(1+v\cdot u>0\) and symmetry. It is at least \(c|v|^2\) near zero, and at least \(c'|v|^\alpha\) for large \(v\) by a fixed forward cap. Compactness covers the intermediate band. At \(v=q^{-\alpha/2}w\), \(q^\alpha G(v)\) therefore dominates a fixed positive multiple of \(\min(|w|^2,|w|^\alpha)\) for \(q\ge1\): when \(\alpha\ge2\) the quadratic bound suffices everywhere, and when \(1<\alpha<2\) the large-\(v\) factor is \(q^{\alpha-\alpha^2/2}|w|^\alpha\ge |w|^\alpha\). The remaining product after factoring \(q^{(\alpha-1)(d+1)}\) is bounded by a fixed power of \(1+|w|\). Dominated convergence in (4) proves
\[
 f_R(q)\sim K\ q^{\alpha(d/2+1)-1}e^{-\gamma q^\alpha/\alpha},\quad
 K=\frac{\gamma^{d+1}}{(d+1)!}I_f
       \frac{(2\pi)^{d/2}}{[\gamma(\alpha-1)]^{d/2}\sqrt{\det\Sigma}} .
\]
It also proves that \(q^{\alpha/2-1}C\) conditional on \(R=q\) tends to the Gaussian with inverse covariance \(\gamma(\alpha-1)\Sigma\). Integrating the density gives \(\Pr(R>r)\sim (K/\gamma)r^{\alpha d/2} e^{-\gamma r^\alpha/\alpha}\) (substitute \(z=\gamma q^\alpha/\alpha\)). The same density and conditional convergence give independence of this Gaussian and the overshoot \(\gamma r^{\alpha-1}(R-r)\) at \(R\ge r\). For isotropy \(\Sigma=I_d/d\). Averaging over the independent signs of \(d+1\) generic uniform directions, exactly two of the \(2^{d+1}\) signs make their unique linear dependence positive; then the augmented determinant equals the sum of absolute \(d\)-minors. Thus
\[
 I_f=(d+1)2^{-d}\mathbb E|\det(U_1,\ldots,U_d)|
    =(d+1)2^{-d}\frac{\Gamma(d/2)^d}{\sqrt\pi\,\Gamma((d+1)/2)^{d-1}},
\]
where the second identity follows by successive orthogonal projections, taking the half moments of \(\mathrm{Beta}(j/2,(d-j)/2)\), \(1\le j<d\), along with the first unit-length column. Substituting \(\alpha=d,\gamma=\tau d\) proves (1)–(2).

For the claimed joint shape, conditioned on \(q,c\) and the contact normals, shift the cell by \(-c\). On the relevant new shell \(q\le p'\le q+s\) the exterior process has intensity \(\gamma(p'+c\cdot u)^{\alpha-1}f(u)\) instead of \(\gamma(p')^{\alpha-1}f(u)\). For bounded \(q^{\alpha/2-1}|c|\) their ratio is \(1+O(q^{-\alpha/2})\) uniformly in the shell, so the error times the logarithmic mean in the annulus companion is \(o(1)\). Every conditional block-tail and omitted-strip estimate there is uniform under this squeeze and with the \(d+1\) appended tangent planes. The conditional limits therefore do not depend on the rescaled inner center or the overshoot, proving their joint independence in the limit. The outer enclosing center in that companion is measured relative to \(C\), not the nucleus.

### 2. Spatial extremes for the true ball

For \(x\) fixed let \(r=r_n(x)\) solve \(\tau r^d=\log n+\frac d2\log\log n+\log A_d+x\). The mean number of nuclei in \(W_n\) whose true inradius is at least \(r\) tends to \(e^{-x}\), by the typical-cell formula. Fix small \(\epsilon>0\) depending only on \(d\). Except on an event of probability \(o(1)\) we may replace each exceedance by the local condition that there is a feasible ball of radius \(r\) within \(\epsilon r\) of the nucleus: the expected number of missed exceedances is bounded by \(n\Pr(R\ge r,\ |C|>\epsilon r)=o(1)\), using (2) and (1). The event depends only on other nuclei at distances at most \(2(1+\epsilon)r\). It forces no other nucleus within \(a=2(1-\epsilon)r\), since a closer halfspace would cut every candidate ball. These observations apply also under any finite multi-point Palm conditioning, using the inserted nuclei as additional constraints.

Use the factorial moment formula for \(\ell\) tested nuclei, \(\ell\) fixed. Link two if within \(4(1+\epsilon)r\); distinct connected components have disjoint local dependency neighborhoods. A singleton component contributes its one-point exceedance probability \((1+o(1))e^{-x}/n\). A nonsingleton component contributes zero if any inserted pair is closer than \(a\); otherwise two of its nuclei already force a void of the union of their radius-\(a\) balls. For separation at least \(a\) this union has volume at least \((1+c_d')v_d a^d\) with \(c_d'>0\), by a fixed translated subball in the part outside the first ball. Choose \(\epsilon\) so \((1+c_d')(1-\epsilon)^d>1+\delta\). The probability cost for this component is then at most \(n^{-1-\delta+o(1)}\). Multiplying over components is valid by disjoint Poisson neighborhoods; inserted nuclei from a different component are outside all its dependency sets. The position volume of \(\ell\) tuples with \(j\) components is at most \(C_\ell n^j r^{d(\ell-j)}\), using a spanning tree in each component and at most \(O(n)\) volume for its first vertex. Since \(r^d=O(\log n)\), every configuration with a nonsingleton component has negligible total contribution. The tuples of entirely isolated nuclei occupy a \(1-o(1)\) fraction of \(W_n^\ell\) and give limiting moments \((e^{-x})^\ell\). Thus the number of exceedances converges to \(\mathrm{Poisson}(e^{-x})\), proving (3).

For spatial labels and height intervals, use finitely many disjoint rescaled location/score bins, and the same mixed factorial moments. For a finite list of thresholds restrict candidate centers to the one common ball of radius \(\epsilon\min_x r_n(x)\), so the local radius events are nested. Use the common locality radius based on the largest \(r_n(x)\), and common void radius \(2(1-\epsilon)\min_x r_n(x)\); all are \(1+o(1)\) times their counterparts for a single threshold. Local bin probabilities are differences of one-point tails at their endpoints, with the same \(o(1/n)\) replacement errors since all ratios of radii tend to one. The nonsingleton bound is unchanged; singleton contributions give the product Poisson intensity for the bins. This proves the asserted location–score process.
