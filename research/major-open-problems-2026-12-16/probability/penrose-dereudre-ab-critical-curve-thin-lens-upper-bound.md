# An alternative good-cube proof of the continuum AB critical upper bound

This is an alternative proof of the same exponent already established in the [earlier campaign manuscript](penrose-continuum-ab-lens-threshold-upper-bound.md), not a new improvement over that result. The private-layer construction below avoids dependence between the good-cube tests.

In the Poisson AB model in \(\mathbb R^d\), \(d\ge2\), independent Poisson \(A,B\) populations have intensities \(\lambda,\mu\) and an \(A\)-\(B\) edge is present at distance at most \(r>0\). Let \(\mu_c(r,\lambda)\) be the critical \(B\) intensity and let \(\lambda_c=\lambda_c(2r)\) be the ordinary Gilbert critical intensity at connection distance \(2r\). [Penrose (2014), Theorem 1.1(ii)](https://arxiv.org/pdf/1405.2717#page=3) gives an upper bound of order \(\delta^{-2d}\log(1/\delta)\) at \(\lambda=\lambda_c+\delta\). [Dereudre–Penrose (2018), (1.1)–(1.2)](https://arxiv.org/pdf/1712.04737#page=2) records that bound and supplies the logarithmic lower bound. We improve the upper exponent to
\[
           \boxed{\quad \mu_c(r,\lambda_c+\delta)
             \le C_{d,r}\,\delta^{-(d+1)/2}\log(1/\delta)
                   \quad (0<\delta<\delta_0(d,r)).\quad}              \tag{1}
\]
This does not identify the sharp exponent or settle a complementary lower bound. The improvement uses the full near-tangency lens volume and a spatially independent good-cube thinning, rather than a separate auxiliary success assigned to each neighboring fine-grid pair.

## 1. Private good cubes

Let \(\lambda=\lambda_c+\delta\), \(\nu=\lambda_c+\delta/2\), and \(h=r\delta/[4d(\lambda_c+1)]\). For all small \(\delta\), the ordinary Gilbert graph of intensity \(\nu\) at connection distance \(2r-h\) percolates: by exact dilation it suffices that \(\nu(1-h/(2r))^d>\lambda_c\), which holds by Bernoulli's inequality.

Partition \(\mathbb R^d\) into half-open unit cubes \(Q_z\) indexed by \(z\in\mathbb Z^d\). Choose a fixed number \(J=J(d,r)\) of periodic colors (residues modulo a large integer) such that same-color cubes have disjoint fixed enlargements \(Q_z+B(0,r+1)\). Split the \(B\) Poisson process independently by these colors into \(J\) independent homogeneous processes of intensity \(\mu/J\); for each cube use only its color's layer inside its enlargement. Tests in different cubes are then exactly independent, including overlapping enlarged cubes of different colors. All this is independent of \(A\).

The deterministic list of tests for \(Q_z\) is as follows. Round \(x\in Q_z\) and \(y\in Q_z+B(0,2r)\) to a global lattice whose mesh gives Euclidean rounding error at most \(h/20\); call the rounded locations \(u,v\). Test every such possible pair with \(\|u-v\|\le2r-9h/10\). There are at most \(C_{d,r}h^{-2d}\) tests. For each, the lens
\[
           L(u,v)= B(u,r-h/10)\cap B(v,r-h/10)
\]
lies in the enlargement of \(Q_z\), and is contained in the true lens \(B(x,r)\cap B(y,r)\) for any endpoints producing this pair. It has volume at least \(c_{d,r}h^{(d+1)/2}\). For example take a cylinder centered at \((u+v)/2\), of axial half-length \(h/10\) and perpendicular radius \(c\sqrt{rh}\) for small absolute \(c\): the axial coordinate relative to either center is at most \(r-7h/20\), so the squared norm is at most \((r-h/10)^2\) for all sufficiently small \(h/r\). Take an arbitrary axis if the centers coincide.

Call \(Q_z\) good when every tested lens contains a point of its private layer. For all \(x\in Q_z\) and all \(y\) with \(\|x-y\|\le2r-h\), the rounded pair was tested; consequently the true \(x,y\) lens contains a \(B\)-point whenever \(Q_z\) is good. Tests within a cube need not be independent. Their union bound gives
\[
 q:=\inf_z\Pr(Q_z\text{ good})\ge
          1-C h^{-2d}\exp[-c \mu h^{(d+1)/2}].                        \tag{2}
\]
For \(\mu=C'_{d,r} h^{-(d+1)/2}\log(1/h)\) with large enough \(C'_{d,r}\), the error in (2) is at most \(h^2\).

## 2. A Poisson subset without a microscopic independence assumption

Discard all \(A\)-points in bad cubes. The retained configurations are independent by cube. In each cube the count \(Z\) is a Poisson(\(\lambda\)) count gated by its independent good indicator. For integers \(k\ge1\),
\[
 \frac{\Pr(\mathrm{Pois}(\nu)\ge k)}
      {\Pr(\mathrm{Pois}(\lambda)\ge k)}
 \ \le\ \frac{1-e^{-\nu}}{1-e^{-\lambda}},
\]
since the ratio on the left is the conditional expectation, on a Poisson(\(\lambda\)) upper tail, of the decreasing likelihood ratio \(e^{\lambda-\nu}(\nu/\lambda)^j\). Since \(\lambda-\nu=\delta/2\), the ratio on the right is \(1-c_{d,r}\delta+O_{d,r}(\delta^2)\) with a positive coefficient. Thus the good probability in (2) is large enough that \(Z\) stochastically dominates Poisson(\(\nu\)) for small \(\delta\). Couple the counts monotonically, independently by cubes; conditional on the original counts and good indicators, locations are independent and uniform. A uniformly chosen subset of the coupled smaller size therefore gives a homogeneous Poisson process of intensity \(\nu\) contained in the un-discarded \(A\)-points. This subset need not be independent of \(B\), and that is not used.

Its Gilbert graph at range \(2r-h\) percolates almost surely by its marginal law. Each edge of this graph can be replaced by two AB edges through a witness in its lens (one endpoint lies in a good cube). Thus its infinitely many distinct \(A\)-vertices lie in one AB component. This proves (1).

**Priority.** The original proof establishes finiteness of \(\mu_c\) above \(\lambda_c(2r)\) and the exponent \(2d\), and the later lower bound and critical nonpercolation for finite \(\mu\) are prior. This is only an improved quantitative upper branch. A companion treats [Penrose's distinct finite-volume AB connectivity question](penrose-ab-random-geometric-connectivity-all-dimensions.md).