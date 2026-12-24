# Exact circumball-containment probabilities and all critical Poisson–Delaunay intensities

## 1. Questions and results

For \(m\ge2\) independent uniform points in a convex body \(K\subset\mathbb R^d\), let \(P_{d,m}(K)\) be the probability that their *smallest enclosing Euclidean ball* is contained in \(K\). Bauer–Schneider, [Adv. Appl. Probab. 27 (1995), 64–73](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/extremal-problems-for-geometric-probabilities-involving-convex-bodies/B5D1F872D1D54BD510EBFB411B4F25D5), proved that a ball uniquely maximizes this probability. Schneider's [Handbook chapter §12.2.1, p. 12](https://home.mathematik.uni-freiburg.de/rschnei/Handbook.Schneider.pdf#page=12) asks for the value in dimensions \(d>2\); Schneider–Weil, [*Stochastic and Integral Geometry* (2008), pp. 369–371](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=371), make the exceptions \(m=2\) and \(d=2\) explicit and identify the missing origin-containing spherical simplex moments. We give a finite gamma sum in every dimension and sample size. Our same calculation evaluates all diagonal critical-simplex intensities in Edelsbrunner–Nikitenko–Reitzner's [2017 Poisson–Delaunay theory, (21), (32)–(34), §6](https://arxiv.org/pdf/1607.05915), which already derived the integral reduction, the two-successful-signs and signed-cone reductions (Lemma 7, Corollary 8 and (32)), the dimension-one cases and explicit low-dimensional values (ambient dimension up to four; no claim of novelty for those angular values). We do not evaluate their off-diagonal visibility strata or general total face intensities.

Use \(\kappa_d=\pi^{d/2}/\Gamma(1+d/2)\), \(\omega_q=q\kappa_q\), \(b_{d,q}=\prod_{j=1}^q\omega_{d-j+1}/\omega_j\), and \(\mathrm B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)\). Write \(D(U)=q!\operatorname{vol}_q\operatorname{conv}(u_0,\ldots,u_q)\) for independent uniform \(u_i\in S^{q-1}\subset\mathbb R^q\). Set
\[
 A_{q,p}=\mathbb E[D(U)^p\,\mathbf 1\{0\in\operatorname{conv}(u_0,\ldots,u_q)\}].
\]
Then, for any integers \(q\ge1,p\ge1\), with an empty product equal to one,
\[
 A_{q,p}=\frac{1}{2^q}\left(\prod_{j=2}^q \frac{\Gamma((j+p)/2)}{\Gamma(j/2)}\right)
 \sum_{\substack{e_0,\ldots,e_q\ge0\\\sum e_i=p}}
 \frac{p!}{\prod_i e_i!}\prod_{i=0}^q
 \frac{\Gamma((1+e_i)/2)\Gamma(q/2)}
 {\Gamma(1/2)\Gamma((q+p-e_i)/2)}.                                           \tag{1}
\]
In particular, for the unit ball \(B^d\),
\[
 \max_K P_{d,m}(K)
  =P_{d,m}(B^d)
  = \mathrm B(d(m-1),d+1)
    \sum_{q=1}^{\min(d,m-1)}\binom{m}{q+1}
    b_{d,q}\,\omega_q^{q+1}\,\kappa_d^{-q}\,A_{q,d-q+1}.                    \tag{2}
\]
The new work is the joint absolute-cofactor moment evaluation in arbitrary orders and dimensions, which gives (1); the extraction of (2) from it follows the Bauer–Schneider decomposition, which we spell out below with all constants.

## 2. Gaussian cofactor calculation

Let \(U=(u_0,\ldots,u_q)\) be the \(q\times(q+1)\) matrix. Almost surely every maximal minor is nonzero, including in \(q=1\) where \(u_i=\pm1\). Let \(c_i=(-1)^i\det U_{\widehat i}\) and \(a_i=|c_i|\). The vector \(c\) spans \(\ker U\), and expansion along the affine row of ones gives \(D(U)=|\sum c_i|\). The origin lies in the simplex exactly when the coefficients of this kernel line can all be chosen positive. Under independent sign flips \(u_i\mapsto\varepsilon_i u_i\) the kernel line changes to the line of \((\varepsilon_i c_i)_i\), and the \(a_i\) do not change. In exactly two of the \(2^{q+1}\) choices all its coordinates have the same sign, and then \(D(U)=\sum_i a_i\). Averaging over signs yields
\[
 A_{q,p}=2^{-q}\mathbb E\big(\sum_i a_i\big)^p.                              \tag{3}
\]

To evaluate the multinomial expansion, take \(G=U\operatorname{diag}(R_0,\ldots,R_q)\), where \(R_i\) are independent \(\chi_q\) variables, independent of \(U\). This is a standard iid Gaussian matrix. Its unsigned cofactors \(b_i\) obey \(b_i=a_i\prod_{j\ne i} R_j\). Thus for any \(e_i\) summing to \(p\),
\[
 \mathbb E\prod_i b_i^{e_i}
   = \mathbb E\prod_i a_i^{e_i}\prod_i
          2^{(p-e_i)/2}\frac{\Gamma((q+p-e_i)/2)}{\Gamma(q/2)}.               \tag{4}
\]
On the other hand, Cauchy–Binet gives \(\sum b_i^2=\det(GG^{\mathsf T})\). The squared coordinates of the normalized cofactor vector are those of a Haar unit vector in \(\mathbb R^{q+1}\), independent of \(\det(GG^{\mathsf T})\): condition on the row Gram matrix and use right orthogonal invariance and uniqueness of the invariant distribution on kernel lines. Their law is Dirichlet with all parameters \(1/2\), as is seen by normalizing iid squared standard normals. Gram–Schmidt on the independent Gaussian rows gives \(\det(GG^{\mathsf T})\stackrel{\rm law}=\prod_{j=2}^{q+1}\chi_j^2\) with independent factors (the remaining orthogonal dimensions are \(q+1,q,\ldots,2\)). Therefore
\[
 \mathbb E\prod_i b_i^{e_i}
 = 2^{qp/2}
 \left(\prod_{j=2}^{q+1}\frac{\Gamma((j+p)/2)}{\Gamma(j/2)}\right)
 \frac{\Gamma((q+1)/2)}{\Gamma((q+1+p)/2)}
 \prod_i\frac{\Gamma((1+e_i)/2)}{\Gamma(1/2)}.                                \tag{5}
\]
Divide (5) by the radial factors in (4). The powers of two cancel, as does the \(j=q+1\) factor against the Dirichlet normalization. Substitution in (3) proves (1).

## 3. Geometry and normalization

A finite set of points on a sphere has that sphere's ball as its smallest enclosing ball exactly when their convex hull contains the center. For sufficiency, a positive barycentric average of squared distances from any other center is \(r^2+|\Delta z|^2\); for necessity move the center a little toward the points along a strict separating direction. For an absolutely continuous sample, the smallest ball has \(q+1\) boundary points for some \(1\le q\le\min(d,m-1)\), affinely independent, and all other points strictly inside: apply Carathéodory to the center in the boundary hull, choose a minimal support of at most \(d+1\), and condition on that support; any extra point lying on its fixed sphere is null. Thus support subsets contribute disjointly almost surely.

Choose the \(q+1\) labeled support points in \(\binom m{q+1}\) ways. The affine Blaschke–Petkantschin formula ([Schneider–Weil, Theorem 7.2.7 and (7.8)](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=279)) passes to affine \(q\)-planes (invariant measure obtained by Haar probability on the direction and Lebesgue measure on its perpendicular offsets), with factor \(b_{d,q}(q!\operatorname{vol}_q S)^{d-q}\). In such a plane write the points \(z+r u_i\). The spherical change of coordinates has Jacobian \(r^{q^2-1}D(U)\) for spherical *area* measure in the \(u_i\): each block gives \(q-1\) tangential derivatives with factor \(r\), and the remaining normal derivatives in \((z,r)\) have rows \((u_i^{\mathsf T},1)\). The map is bijective on affinely independent tuples, whose in-plane circumcenter and radius are uniquely defined; for \(q=1\) the two sphere points have counting measure. Multiplying the two Jacobians gives \(b_{d,q}r^{dq-1}D(U)^{d-q+1}\). Integrating the remaining \(m-q-1\) interior points gives \((\kappa_d r^d)^{m-q-1}\) on the stated containment event. Integrating the affine-plane offset and then its center coordinate is simply integration over \(z\in\mathbb R^d\), after which the direction measure has total one. Under the event \(z+rB^d\subset B^d\), the center integral gives \(\kappa_d(1-r)^d\) for \(0<r<1\); the radial power is \(d(m-1)-1\). Dividing by \(\kappa_d^m\) yields (2).

As checks, \(A_{1,p}=2^{p-1}\) gives the known \(P_{d,2}(B^d)=2^d/\binom{2d}{d}\), and \(A_{2,1}=3/(2\pi)\) in (2) yields the known \(P_{2,m}(B^2)=m/(2m-1)\). Also \(A_{2,2}=3/8+6/\pi^2\) gives \(P_{3,3}(B^3)=1/4+3\pi^2/448\), whose spherical coefficient is independently recoverable from the three-dimensional Delaunay calculations of Edelsbrunner–Nikitenko–Reitzner.

## 4. Same moments for Poisson–Delaunay critical simplices

For a unit-rate Poisson process in \(\mathbb R^d\), a \(q\)-simplex is critical for the radius function precisely when its in-plane circumcenter is in the simplex and the ambient ball with that center and circumradius is empty of other points (the exact standard criterion in Edelsbrunner–Nikitenko–Reitzner, their critical interval characterization and (21)). Count once per unordered \(q+1\) tuple. The Mecke integral has the same two Jacobians as above, a center factor equal to the volume of the observation window, and the independent remaining-process void factor \(e^{-\kappa_d r^d}\). The total number per unit volume is
\[
 C_{q,q}^d=
   \frac{b_{d,q}\omega_q^{q+1}}{d(q+1)!\kappa_d^q}\,
       \Gamma(q)\,A_{q,d-q+1}, \qquad 1\le q\le d.                          \tag{6}
\]
This agrees with their (21), (32)–(34). At Poisson intensity \(\rho>0\) the intensity in (6) is multiplied by \(\rho\); imposing an upper circumradius cutoff \(R>0\) also multiplies it by \(\gamma(q,\rho \kappa_d R^d)/\Gamma(q)\), already their size-distribution factor. This is an explicit evaluation of their diagonal constants only, not a computation of all Poisson–Delaunay \(f\)-vectors.