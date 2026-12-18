# Sharp lower tail and simplex law for the Palm-typical Poisson–Voronoi cell

## 1. Exact scope

Let \(C=C_1\) be the cell at the added origin of a unit-rate Poisson process in \(\mathbb R^d\) (the Palm-typical cell, not the volume-biased zero cell), and \(V=|C|\). For every \(d\ge1\),
\[
 \mathbb P(V\le v)\sim c_d v^{d+1}\quad(v\downarrow0),\qquad
 c_d=
 \frac{2^{d(d+1)+1}\pi^{(d^2-1)/2}(d!)^{d+1}}
      {(d+1)!\,[d(d+1)]!}
       \prod_{j=2}^{d}\frac{\Gamma((j+d+1)/2)}{\Gamma(j/2)}.                  \tag{1}
\]
In particular \(c_1=2\) (known), \(c_2=8\pi^2/45\). The conditional law of the rescaled cell \(v^{-1/d}C\) given \(V\le v\) converges in total variation to an explicit law of simplices containing the origin in their interiors, characterized in §§2–3. In particular its probability of having exactly \(d+1\) facets tends to one under this conditioning. At Poisson intensity \(\rho>0\) replace \(v\) in the CDF formula by \(\rho v\).

[Chenavier's 2013 thesis, §4.1, Proposition 4.1.1 and Conjecture 1](https://www-lmpa.univ-littoral.fr/~chenavier/these.pdf#page=111) already proved the asymptotic for the **three-facet contribution only** in the plane, with unevaluated integral \(I_3\) and numerical estimate \(I_3\approx10.57\). Our formula evaluates \(I_3=6c_2=16\pi^2/15\), proves that all other facets contribute lower order, and treats all dimensions. The separate minimum over a growing window is not part of this manuscript.

Shi–Xia, [*Exact Scale–Shape Factorization of the Typical Poisson–Voronoi Cell Volume in Arbitrary Dimension*, v2, §3.2, (38)–(40)](https://arxiv.org/html/2607.20680v2#S3.SS2), isolate the simplex mechanism but their lower-tail density conclusion assumes a critical negative moment and a separate higher-facet summability hypothesis. Xia–Shi–Liu–Wen, [2026 survey §VI.A and Remark 3, p. 20](https://arxiv.org/pdf/2608.13615#page=20), explicitly list unconditional lower-tail asymptotics as open. Here we bypass the shape-factor summability issue by a deterministic product inequality and integrate the surviving simplex in slack coordinates. Calka–d'Errico–Enriquez [arXiv:2511.11189](https://arxiv.org/abs/2511.11189) study the large **circumradius** tail, not the small-volume tail. No claim on a full PDF or on finite-\(v\) Gamma fit is made here.

## 2. Uniform localization and limit law

For \(\nu>0\) let \(C_\nu\) be the Palm cell at intensity \(\nu\). Write \(m=d+1\), \(\kappa_d=|B^d|\), and let \(R_1<\cdots<R_m\) be the first \(m\) distances to other nuclei from 0, with unit directions \(u_i\). Its defining halfspaces have form \(x\cdot u\le R/2\). There is a deterministic inequality
\[
 |C_\nu|\ \ge\ \frac{1}{2^d d!}\,\prod_{i=2}^{d+1}R_i.                    \tag{2}
\]
Indeed choose an orthonormal basis backwards. A nonzero \(e_d\) with \(u_j\cdot e_d\le0\) for \(1\le j\le d\) exists: if these normals are linearly dependent take a common perpendicular, else solve the linear equations \(u_j\cdot e_d=-1\) and normalize. With \(e_{i+1},\dots,e_d\) already chosen, take a unit \(e_i\) perpendicular to them and to \(u_1,\dots,u_{i-1}\), at most \(d-1\) homogeneous constraints, and choose its sign so \(u_i\cdot e_i\le0\). Then \((R_{i+1}/2)e_i\) lies in every halfspace: those up to \(i\) permit the ray and all others have offset at least \(R_{i+1}/2\). The right simplex with these \(d\) vertices and 0 gives (2). The same deterministic bound holds for the intersection of just the first \(m\) halfspaces.

Scaling yields \(v^{-1/d} C_1\stackrel{\mathrm{law}}=C_v\). Hence it suffices to study \(\nu^{-m}\mathbb P(C_\nu\in\,\cdot,\ |C_\nu|\le1)\) as \(\nu\downarrow0\). For the first \(m\) ordered nuclei \(\mathbf y=(y_1,\ldots,y_m)\), their joint density is
\[
  \nu^m e^{-\nu\kappa_d|y_m|^d}\,\mathbf1\{|y_1|<\cdots<|y_m|\}\,d\mathbf y.
                                                                            \tag{3}
\]
The conditional remaining process is an independent rate-\(\nu\) Poisson process outside the ball of radius \(|y_m|\); these are the standard ordered first arrivals of the marked radial Poisson process \(\kappa_d|y|^d\), whose angular marks are uniform. With \(T_i=\kappa_d |y_i|^d\), the product condition in (2) gives an integrating region
\[
 \mathcal D=\{0<T_1<\cdots<T_m,\quad \prod_{i=2}^m T_i\le \kappa_d^d(2^d d!)^d\}.
\]
It has finite Lebesgue measure in the radial coordinates (angular probability integrates to one). Integrate out \(T_1\) to leave a factor \(T_2\). Put \(b=\log T_2\), \(\log T_i=b+z_i\) for \(i=3,\dots,m\), with \(0<z_3<\cdots<z_m\), and let \(S=\sum_{i=3}^m z_i\). The integrand with Jacobian is \(e^{(d+1)b+S}\) and the constraint is \(db+S\le\log(\kappa_d^d(2^d d!)^d)\). Integrating \(b\) yields a constant times \(e^{-S/d}\), which is integrable even without the ordering on the positive \(z_i\). Thus there is a \(\nu\)-uniform integrable envelope across arbitrarily long and skinny configurations. In particular, no a priori comparability of neighbor distances is assumed.

For fixed first nuclei let
\[
 P(\mathbf y)=\bigcap_{i=1}^m\{x:x\cdot u_i\le |y_i|/2\}.
\]
It is full-dimensional because all offsets are positive. If its volume is at most 1, it is bounded: an unbounded such polyhedron contains a ball about 0 and has a nonzero recession ray, giving infinite volume. A bounded \(P\) is exactly the entire cell when no additional nucleus lies within a ball of radius \(2\sup_{P}|x|\); conditional probability of this absence tends to 1 as \(\nu\to0\). If \(|P|>1\) (possibly infinite), choose a finite radius \(s>|y_m|\) such that \(|P\cap B(0,s/2)|>1\). Absence of additional nuclei within \(B(0,s)\), again with conditional probability tending to one, now forces \(|C_\nu|>1\). Therefore for almost every \(\mathbf y\) the conditional finite measure of the small-volume event converges in total variation to \(\mathbf1_{\{|P(\mathbf y)|\le1\}}\delta_{P(\mathbf y)}\), interpreted as zero if \(P\) is unbounded. By (2) it vanishes off \(\mathcal D\), so dominated convergence in (3) gives the asserted total variation convergence of finite measures, with limiting measure
\[
 \frac{1}{m!}\int_{(\mathbb R^d)^m}
       \mathbf1_{\{|P(\mathbf y)|\le1\}}\delta_{P(\mathbf y)}\,d\mathbf y .   \tag{4}
\]
The order was removed by symmetry. Its finite mass is positive by a neighborhood of small regularly spaced simplex nuclei. Dividing by that mass gives the conditional limit. Generically \(m\) hyperplanes bounding a full-dimensional polytope give a simplex, also directly seen in §3.

## 3. Exact prefactor and sampling the limiting simplex

For iid uniform spherical directions \(u_1,\dots,u_m\), let \(a_i\) be the absolute determinant of the \(d\) normals other than \(u_i\) (almost surely all nonzero; for \(d=1\) they equal 1). The polyhedron is bounded exactly when the normals positively span, or equivalently when their kernel line has all coordinates of the same sign. For these directions, \(a=(a_1,\dots,a_m)\) is a positive kernel vector. Write \(t_i=|y_i|/2\). In the nonnegative slack coordinates \(s_i=a_i(t_i-u_i\cdot x)\) omit coordinate \(m\); then \(s_i\ge0\) and \(\sum_{i<m}s_i\le \sum_i a_i t_i\). The Jacobian of the affine change in the retained \(d\) coordinates is \(a_m\prod_{i<m}a_i=\prod_i a_i\). Thus
\[
 |P|=\frac{(\sum_i a_i t_i)^d}{d!\prod_i a_i}.
\]
With \(B=(d!\prod_i a_i)^{1/d}\), the radial change \(z_i=a_i t_i/B\) gives
\[
 \int_{\sum_i a_i t_i\le B}\prod_i t_i^{d-1}dt_i
  =\frac{(d!)^{m}\Gamma(d)^m}{\Gamma(dm+1)}\prod_i a_i.                     \tag{5}
\]
Here each direction has sphere area measure and the factor \(2^{dm}\) arises from \(r_i=2t_i\). Conditional directions in (4) therefore have density proportional to \(\mathbf1_{\{\mathrm{positive\ span}\}}\prod_i a_i\) relative to iid normalized sphere measure. Independently sample \((z_1,\dots,z_m,1-\sum_i z_i)\) with Dirichlet parameters \((d,\dots,d,1)\), put \(t_i=B z_i/a_i\), and intersect \(x\cdot u_i\le t_i\). This samples the limiting oriented cell exactly, with unordered nuclei (or randomly labeled for the sampling recipe). Its volume is \((\sum_i z_i)^d\), which has CDF \(w^{d+1}\) for \(0\le w\le1\), and is independent of the cell divided by its own volume to the power \(1/d\), by Dirichlet factorization.

In the angular integral, averaging signs of the directions leaves the \(a_i\) fixed and makes the kernel line positive in exactly \(2\) of \(2^m\) choices; the indicator therefore contributes \(2^{-d}\). For completeness, evaluate the remaining \(\mathbb E\prod a_i\) by Gaussian cofactors. Multiply each spherical column \(u_i\) by an independent \(\chi_d\) variable \(L_i\), producing a Gaussian \(d\times m\) matrix \(G\). Its absolute cofactors have product \((\prod_i a_i)\prod_i L_i^d\). Their Euclidean vector norm is \(\sqrt{\det GG^{\mathsf T}}\), whose square is a product of independent \(\chi_j^2\) variables for \(2\le j\le m\), by Gram–Schmidt on rows. Conditional on the row Gram matrix, orthogonal invariance makes its normalized cofactor **line** Haar in \(\mathbb R^m\); the squared coordinates are Dirichlet \((1/2,\dots,1/2)\). Thus the expected product of absolute coordinates is \(\Gamma(m/2)/(\Gamma(m)\pi^{m/2})\). Dividing this times the expected \(m\)-th power of the norm by \((\mathbb E\chi_d^d)^m\), the powers of \(2\) cancel and one obtains
\[
 \mathbb E\prod_i a_i
 = \left(\frac{\Gamma(d/2)}{\sqrt\pi\,\Gamma(d)}\right)^m
      \prod_{j=2}^d\frac{\Gamma((j+m)/2)}{\Gamma(j/2)}.
\]
Combining this with \(2^{-d}\), \(2^{dm}\), the sphere areas \([2\pi^{d/2}/\Gamma(d/2)]^m\), (5), and the \(1/m!\) in (4) gives (1). The cofactor calculation is the all-exponents-one instance of the same method used in the separate circumball / critical Delaunay note.