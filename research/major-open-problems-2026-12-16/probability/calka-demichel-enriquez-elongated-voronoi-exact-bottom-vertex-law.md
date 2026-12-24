# The exact bottom-vertex law of the elongated Poisson–Voronoi menhir

In [Calka–Demichel–Enriquez, Adv. Math. 410 (2022), Thm. 1.1(ii) p. 5 and Proposition 4.5 p. 32](https://arxiv.org/pdf/2203.10806#page=32), the ratio of height to cubed lateral displacement at successive vertices of the planar limiting menhir is shown to have a limiting distribution; their proof describes it via a pair of perpetuities. We identify its law explicitly and give an all-dimensional empirical version. We use the [whole-cell Palm limit](calka-demichel-enriquez-elongated-voronoi-all-dimensional-menhir.md) and its [logarithmic vertex-count companion](calka-demichel-enriquez-elongated-voronoi-all-dimensional-vertex-count.md); the existence of the individual planar branch limits comes from the original paper.

Write \(m=d-1,\ c=\kappa_m/(m+2)\). Center the limiting menhir at its bottom and denote by \((y,t)\) a vertex with \(t>0\). Its mark is \(G=c|y|^{d+1}/t\). Count vertices in \(e^{-J}\le t\le1\) and let \(J\to\infty\). Almost surely their empirical mark distribution tends weakly to \(\mathrm{Gamma}(d,1)\); the empirical joint law of \(G\) and \(y/|y|\) tends to the product with the uniform spherical law. In particular for **each** of the two branches in dimension two, at the successive vertices as numbered by the original paper,
\[
                 \frac{t_n}{|y_n|^3}\ \Longrightarrow\ \frac{2}{3G},
                     \qquad G\sim\mathrm{Gamma}(2,1). \tag{1}
\]
For signed Cartesian abscissae, the left-hand ratio \(t_n/y_n^3\) has the negative of this limit and the right-hand ratio has the positive limit. The common positive law is for lateral distances. This is a coordinate convention, not a change to the convergence argument. In the [display defining the left Cartesian abscissa, p. 3](https://arxiv.org/pdf/2203.10806#page=3), its two last terms are \(-B_n^\ell-H_n^\ell\sum_{k<n}(B_k^\ell-B_{k+1}^\ell)/H_{k+1}^\ell\). Hence the increment of \(X_n^\ell/H_n^\ell\) is \(-B_n^\ell(1/H_{n+1}^\ell-1/H_n^\ell)\); the positive increment displayed in the [derivation of (113), p. 32](https://arxiv.org/pdf/2203.10806#page=32) corresponds to the reflected abscissa.

## 1. Exact local equality with a zero-depth Poisson cell

Under the limiting highest-point Palm law, let \((v_i,z_i)\) be the chosen site in the raw, horizontally rescaled half-space. After subtracting its horizontal location, the comparisons with other sites \((v,z)\) are
\[
 |w|^2-2w\cdot y+2t r\ge0,\qquad w=v-v_i,\quad r=z-z_i.
\]
Let \(\Pi_+\) be the raw independent Poisson process above depth \(z_i\), horizontally shifted by \(v_i\) and depth-shifted by \(z_i\), **before** the Palm-bowl deletion. Conditional on the contact tuple it has unit intensity on \(\mathbb R^m\times(0,\infty)\), so compare the translated menhir to the exact ideal cell defined by these inequalities for \((w,r)\in\Pi_+\).

The two cells agree on a random neighborhood of \((0,0)\) at \(t\ge0\). The deeper sites removed by the Palm bowl form a finite set and are at nonzero horizontal distance from the origin. The other contact sites are finite with distinct projections. The remaining competitors of relative depth \(r\le0\) have a positive horizontal gap from zero, because their absolute depths are bounded by \(z_i\), there are finitely many in each bounded horizontal window, and none has horizontal projection zero. Choose \(\eta>0\) smaller than these three gaps. For \(|y|\le\eta/4\), any discrepant or additional site of \(r\ge0\) has \(|w|^2-2w\cdot y\ge |w|^2/2>0\). For any of the shallow sites the same strictness persists at \(0\le t\le\eta^2/[8(1+z_i)]\), since \(r\ge-z_i\). All other inequalities are identical. Thus the agreement is exact, not just convergence in a further blow-up.

The entire sufficiently low sections agree: for the menhir, compactness and its singleton bottom force its horizontal diameter to tend to zero; for the ideal cell, sections for \(0\le t\le1\) are nested, bounded by the fixed-height guard, and intersect at the singleton \(y=0\) by density of Poisson projections. Its diameter also tends to zero. Consequently all vertices in the sufficiently low log-height bands of the two cells are the same. In the ideal representation one can also see the shape directly as the epigraph at \(t>0\) of
\[
 T(y)=\sup_{(w,r)\in\Pi_+}\frac{(2w\cdot y-|w|^2)_+}{2r},
 \qquad \mathbb P(T(y)\le t\mid\hbox{contact tuple})
            =\exp(-c|y|^{d+1}/t)
\]
for the ideal cell; this marginal is from the Poisson void mass and is not the vertex-sampled distribution in (1).

## 2. Vertex Palm mark and the two planar branch limits

In the ideal-cell Mecke calculation of the vertex-count companion, at \((y,t)\) write \(y=R e\) and the \(d\) other contacts as \(w_i=R(e+u_i)\). The part of the mean vertex measure depending on \(R,t\) is proportional to \(R^{d(d+1)-1}t^{-d-1}\exp(-cR^{d+1}/t)\,dR\,dt\), independently of the direction and normalized contact shape (in a frame adapted to the direction). At \(G=cR^{d+1}/t\) the resulting product is proportional to \(G^{d-1}e^{-G}\,dG\,dt/t\). The spherical direction is uniform. As in the count theorem, the marks and counts in integer log-height bands are a stationary ergodic sequence under anisotropic dilation, with finite first moments. Apply the ergodic theorem to counts, and to sums of a countable convergence-determining set of bounded mark test functions. Their ratio gives the claimed almost-sure empirical limits, and exact local agreement transfers them to the menhir.

In the plane each sign of \(y\) has half the positive ideal mean intensity, and the same Gamma mark by reflection symmetry. On each near-bottom branch \(t\) strictly decreases along its successive vertices as one travels toward the bottom: the two endpoints of each positive-height horizontal section trace the separate branches, and no ideal edge is horizontal because its competitor has nonzero horizontal projection. Hence the empirical law among the first \(n\) successive vertices on either branch also converges almost surely to the stated law. To pass from integer bands to arbitrary \(n\), the count up to band \(J\) is \((L_2/2+o(1))J\) by ergodicity, so one last incomplete band contains \(o(J)\) vertices. The original paper's limiting menhir is the same random closed set in distribution by uniqueness of the Hausdorff limit. The existence of the distributional limit of each magnitude \(t_n/|y_n|^3\) follows from their Theorem 1.1(ii) (equivalently Proposition 4.5 with the reflected abscissa on the left). Expectations of bounded continuous tests of that limit must equal the limits of their Cesàro averages. The empirically identified law and bounded convergence then yield exactly (1).
