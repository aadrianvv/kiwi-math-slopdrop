# The ball uniquely maximizes containment of a random circumsphere in every section dimension

**Theorem.** Let \(2\le m\le d\), and sample \(m+1\) independent uniform points from a convex body \(K\subset\mathbb R^d\). They almost surely span an affine \(m\)-flat \(F\) and a unique Euclidean \((m-1)\)-sphere in \(F\). The probability \(p_{d,m}(K)\) that this entire sphere lies in \(K\) is maximized, among all convex bodies, **only by Euclidean balls**. In the case \(m=1\) the event is automatic (the sphere is just the two points), so uniqueness would be false.

[Affentranger, *Random spheres in a convex body*, Arch. Math. **55** (1990), 74–81](https://doi.org/10.1007/BF01199118) introduced this exact probability for all \(2\le m\le d\). His Theorem 1 and Corollary 1 prove the extremal statement for \(m=d\), also reprinted as [Schneider–Weil, Theorem 8.6.10](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=372). His Theorem 2 gives the explicit probability for a ball in the lower-dimensional cases, but does not compare the ball with general \(K\) there. The new comparison is \(2\le m<d\), by composing the two complementary section inequalities with the common affine Blaschke–Petkantschin change of variables. This concerns the full sphere contained in the sampling body, not the distribution of its radius without containment or an empty sphere among additional points. It also differs from [Bauer–Schneider (1995)](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/extremal-problems-for-geometric-probabilities-involving-convex-bodies/B5D1F872D1D54BD510EBFB411B4F25D5), reprinted as [Schneider–Weil, Theorem 8.6.9](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=369), which treats the smallest **ambient** enclosing ball, generally not bounded by the sphere through all sampled points. Schneider–Weil’s note 8 explicitly distinguishes the events and records Affentranger’s lower-dimensional exact values only for a ball.

## 1. The acceptance numerator

For a compact convex \(m\)-body \(A\) in its affine space, write \(d_A(z)\) for its in-plane distance to its boundary. Use invariant affine-flat measure \(dF\), i.e. probability Haar measure for the linear direction and Lebesgue measure for the orthogonal displacement, and intrinsic \(m\)-volume \(|\,\cdot\,|_m\). The following formula holds with a positive constant depending only on \(d,m\):
\[
 |K|_d^{m+1}p_{d,m}(K)
 =c_{d,m}\int_{A(d,m)}
   \int_{K\cap F} d_{K\cap F}(z)^{md}\,dz\,dF.                    \tag{1}
\]
As usual set the integrand zero for lower-dimensional sections, whose conditional \(m\)-volume vanishes. Indeed affine Blaschke–Petkantschin represents the original integral by an integral over \(F\) and \(m+1\) points in \(F\), with weight \(c\,\Delta(x_0,\dots,x_m)^{d-m}\), \(\Delta\) their intrinsic simplex volume. In \(F\), write \(x_i=z+r u_i\), with center \(z\), radius \(r>0\), unit vectors \(u_i\). Miles' spherical change of variables in *dimension \(m\)* has Jacobian \(m!\,\Delta(u_0,\dots,u_m)\,r^{m^2-1}\) against \(dz\,dr\) and unit spherical measures (see Affentranger §2 and his combination of both changes in §4). The affine determinant contributes \(r^{m(d-m)}\Delta(u)^{d-m}\). Thus the full radial power is \(r^{md-1}\); the remaining angular integral of \(\Delta(u)^{d-m+1}\) is finite and positive. For a convex section, the whole sphere lies in it exactly when the whole in-plane ball does, i.e. \(z\in K\cap F\) and \(r\le d_{K\cap F}(z)\). Integrating the radius proves (1).

## 2. Two sharp section inequalities with complementary exponents

Let \(A\) be a convex \(m\)-body and put \(R=(|A|_m/\kappa_m)^{1/m}\), with \(\kappa_m\) the volume of the Euclidean unit \(m\)-ball. Its inner parallel set \(A_{-r}:=\{z:z+rB^m\subset A\}\) satisfies \(A_{-r}+rB^m\subset A\); Brunn–Minkowski gives \(|A_{-r}|_m\le\kappa_m(R-r)_+^m\) (empty for \(r>R\)). Layer cake yields
\[
  \int_A d_A(z)^{md}\,dz\ \le\ b_{d,m}|A|_m^{d+1},
\]
with \(b_{d,m}\) chosen by equality for \(m\)-balls. It is strict if \(A\) is not a ball: then its attained inradius is less than \(R\), since containment of a radius-\(R\) ball with equal volume would force equality of the bodies. The layer integrand therefore has a strictly positive missing interval relative to the comparison ball. This is the classical boundary-distance-moment bound of Bol/Bauer–Schneider, reproduced as (8.62) in Schneider–Weil.

For the other direction of comparison, apply affine Blaschke–Petkantschin to the *unrestricted* integral \(|K|_d^{m+1}\):
\[
 |K|_d^{m+1}
 =c'_{d,m}\int_{A(d,m)}\int_{(K\cap F)^{m+1}}
       \Delta(x_0,\ldots,x_m)^{d-m}\,d\mathbf x\,dF .
\]
By the random simplex moment inequality of [Groemer (1974), *On the mean value of the volume of a random polytope in a convex set*](https://link.springer.com/article/10.1007/BF01238645), the inner integral is at least \(b'_{d,m}|K\cap F|_m^{d+1}\), with \(b'_{d,m}\) chosen by equality at \(m\)-balls. Here \(d-m\ge1\) in the new range and the exponent \(d+1\) is \(m+1+(d-m)\); if \(m=d\) the underlying moment is zero-order and this step is tautological. One only needs the ball comparison in Groemer's inequality, not its equality case: under Steiner symmetrization, condition on the \(m+1\) point projections, so the determinant is affine in the vertical coordinates. The symmetrized height offsets are jointly symmetric, and the average of an even convex power after any vertical shift is minimized at shift zero. Iteration toward a ball gives the same inequality.

Thus \(\int |K\cap F|_m^{d+1}dF\le |K|_d^{m+1}/(c'_{d,m}b'_{d,m})\) with equality for balls. This is precisely the section-volume inequality in [Schneider (1985), Theorem 1](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/inequalities-for-random-flats-meeting-a-convex-body/4B74C56ADA001BED13D7E22973FEDB75), also (8.56) of Schneider–Weil; the calculation above is included for clarity. Combining the two inequalities with (1), and observing that *every* section of a ball is a ball, gives \(p_{d,m}(K)\le p_{d,m}(B^d)\).

## 3. Equality forces a ball

An equality body must have \(m\)-ball sections for almost every affine \(m\)-flat meeting its interior, by the strictness in the first section inequality. In fact this holds for every such flat: the invariant flat measure has full support, and the sections vary continuously in Hausdorff distance near an interior-meeting flat. To see the lower half of continuity, contract the section toward a fixed interior point on the flat, then project that compact strictly interior contraction onto the nearby flats. The upper half is immediate by compactness. Limits of balls in moving flats are balls in the limiting flat (nondegenerate here).

Put an interior point at the origin. Every two-dimensional plane through it therefore meets \(K\) in a disk, by embedding that plane in some interior-meeting \(m\)-flat. Write \(\rho(u)>0\) for the radial function. In each such disk \(E\) with center \(c_E\) and radius \(R_E\), the two radial endpoints solve the quadratic along their line: \(\rho(u)\rho(-u)=R_E^2-|c_E|^2\) and \(\rho(u)-\rho(-u)=2c_E\cdot u\). Any two unit directions lie in a common plane, so the product is one global positive constant, and the homogeneous extension of the half-difference is linear on every plane, hence globally a linear functional \(c\cdot u\). Solving that quadratic recovers a single Euclidean ball with center \(c\). This proves strict uniqueness in every claimed dimension.
