# Voronoi volume estimation can be worse than point counting at arbitrarily high intensity

19 December 2026. Research manuscript; independent check requested.

[Heveling–Reitzner (2009), printed p. 722](https://projecteuclid.org/journals/annals-of-applied-probability/volume-19/issue-2/PoissonVoronoi-approximation/10.1214/08-AAP561.pdf#page=4) ask whether the greater precision of Poisson–Voronoi volume estimation over normalized point counting persists for arbitrary stationary point processes, mentioning random lattices. It does not. This is their volume-estimator question, not the separate Hausdorff question in the next paragraph.

For each fixed \(d\ge2\) there is a stationary, translation-ergodic, hard-core process \(X\) with bounded covering radius and a fixed convex body \(K\) for which the opposite strict variance comparison holds at arbitrarily high intensities of dilates \(X/R\). There are two versions:

1. For the unit cube, at every odd positive integer \(R=n\), the count estimate is exactly 1 almost surely, while the Voronoi estimate is \(1\pm1/(64n)\) with equal probabilities.
2. One can instead take \(K\) to be a fixed ellipsoid. There is a sequence \(R\to\infty\) along which the difference of the variances, Voronoi minus count, is at least \(c_d R^{-d-1}\).

Both estimates are unbiased, so variance, mean squared error, and the ordering by relative standard deviation agree. A genuine random translate (or random rotation and translate) of a single lattice of deterministic covolume gives exact equality: each Voronoi cell has the same volume, that covolume. No assertion here contradicts the Poisson estimate.

## 1. The periodic pattern and the exact cube law

In the plane place two sites per period on each row \(y=j\), \(j\in\mathbb Z\): use horizontal offsets \(0,1/4\) modulo 1 on even rows, and \(0,1/2\) on odd rows. In higher dimensions take the product with \(\mathbb Z^{d-2}\). Randomize by a uniform translate on the period torus, with periods \(1,2,1,\ldots,1\). This law is stationary and ergodic under all translations since translations act transitively on the phase torus; it is hard-core and has a bounded covering radius. Its intensity before rescaling is exactly 2. A product site's Voronoi cell is the product of its planar cell and the corresponding \((d-2)\)-dimensional unit cube, by separate minimization of squared distance. It suffices to calculate the planar row masses.

Let \(D_j(x)\) be the horizontal distance to a site in row \(j\). For \(j\le y\le j+1\), only these adjacent rows can be nearest: at least one of them supplies distance \(\le\sqrt{1/4+1/4}<1\), while all other rows have vertical distance at least 1. Equality of the two squared distances takes place on the graph
\[
 b_j(x)=j+\tfrac12+\tfrac12(D_{j+1}(x)^2-D_j(x)^2),
\]
which lies between the two rows. Therefore the sum of the areas of the two row-\(j\) Voronoi cells in one horizontal period is
\[
 W_j=\int_0^1(b_j-b_{j-1})\,dx=1+\tfrac12(m_{j-1}+m_{j+1}-2m_j),
 \qquad m_j=\int_0^1 D_j(x)^2\,dx.
\]
To identify this as the sum of the whole cells of one period, integrate the periodically repeated cells in the strip and sum their translates; each representative cell is integrated exactly once. A horizontal gap of length \(a\) contributes \(a^3/12\) to \(m_j\). Hence \(m_{\rm even}=7/192\), \(m_{\rm odd}=1/48\), and \(W_j=1-(-1)^j/64\).

For the process \(X/n\), select nuclei in the unit cube by selecting nuclei of \(X\) in the \(n\)-cube and scaling. Outside the zero-probability boundary placements, each row met in the plane contains exactly \(n\) periods of each site type and the height interval selects exactly \(n\) consecutive rows. There are exactly \(2n^d\) nuclei total, so the normalized count is 1. Voronoi cells partition space up to null sets; thus the rescaled union volume is the sum of their individual volumes, namely
\[
 \widehat V_{\rm Vor}=\frac1n\sum_{\text{selected consecutive }j} W_j.
\]
For odd \(n\) their parity imbalance is one with either sign, equally likely by the uniform vertical phase modulo 2. The variance is \(1/(4096n^2)\), whereas count variance is zero. Even \(n\) need not be included (in this example both then vanish).

## 2. The same effect for smooth ellipsoids

Here is a general convenient way to compare this example on other windows. In one fixed period cell \(\Lambda=\operatorname{diag}(1,2,1,\dots,1)\mathbb Z^d\), consider the periodic positive measures
\[
 \mu_C=\tfrac12\sum_{x\in X_0}\delta_x,\qquad
 \mu_V=\sum_{x\in X_0}|{\rm Vor}_{X_0}(x)|\delta_x
\]
for the unshifted pattern \(X_0\). Each has mean density one. Let \(c_C(\xi),c_V(\xi)\) be their Fourier coefficients on the flat torus, normalized by period-cell volume. In particular \(|c_C|,|c_V|\le1\). For a bounded window \(A\), the estimate in a random phase is the integral of the indicator of \(A\) against the corresponding shifted periodic measure. It is a bounded function of phase; its coefficient at \(\xi\in\Lambda^*\) up to conjugation is \(c_\bullet(\xi)\widehat{\mathbf1_A}(\xi)\). This follows by the finite periodization of the indicator and Fubini, and the constant coefficient is \(|A|\). Parseval now gives, on the **fixed** window \(K\) for \(X/R\),
\[
 \operatorname{Var}(\widehat V_{\rm Vor})-\operatorname{Var}(\widehat V_{\rm count})
 =R^{-2d}\!\!\sum_{\xi\in\Lambda^*,\ \xi\ne0}
       \big(|c_V(\xi)|^2-|c_C(\xi)|^2\big)
       \left|\widehat{\mathbf1_{RK}}(\xi)\right|^2 .
\tag{3}
\]
The factor \(R^{-2d}\) applies to both estimators, because both the inverse intensity and every cell volume scale by \(R^{-d}\).

Split a frequency as \(\xi=(h,\ell/2)\), with \(h\in\mathbb Z^{d-1}\) in the axes other than the row-height axis. On the purely vertical frequencies the linear forms on the two row types see only row masses. Thus \(c_V=c_C\) for \(h=0,\ell\) even, and \(c_C=0,\ |c_V|=1/64\) for \(h=0,\ell\) odd. All their contributions to (3) are nonnegative.

Let \(S\) be multiplication by \(L\ge1\) on the \(d-1\) nonvertical axes and by 1 vertically, and take \(K=S B^d\). Then \(R^{-d}\widehat{\mathbf1_{RK}}(\xi)=L^{d-1}\widehat{\mathbf1_{B^d}}(RS\xi)\). We use the usual transform with \(e^{-2\pi i x\cdot\xi}\). The standard Fourier–Bessel formula and the [large-argument Bessel expansion, DLMF §10.17(i)](https://dlmf.nist.gov/10.17#i) give
\[
 \widehat{\mathbf1_{B^d}}(\xi)
 =a_d |\xi|^{-(d+1)/2}\cos\!\left(2\pi|\xi|-\frac{(d+1)\pi}4\right)
 +O_d(|\xi|^{-(d+3)/2}),\qquad a_d>0,
\]
as well as the corresponding absolute upper bound \(C_d|\xi|^{-(d+1)/2}\) for \(|\xi|\ge1\). Take an unbounded sequence of \(R\) for which the cosine at vertical frequency \(1/2\) is 1. That frequency alone contributes at least \(c_d L^{2(d-1)}R^{-d-1}\) eventually. The total possible negative contribution, confined to \(h\ne0\), is at most
\[
 C_d L^{2(d-1)}R^{-d-1}
 \sum_{h\in\mathbb Z^{d-1}\setminus0}\sum_{\ell\in\mathbb Z}
       (L^2|h|^2+\ell^2/4)^{-(d+1)/2}
 \ \le C'_d L^{2(d-1)}R^{-d-1} L^{-d}.
\]
Indeed the inner sum is bounded by the value at zero plus twice the integral on the positive half-line, hence by \(C_d(L|h|)^{-d}\); the sum of \(|h|^{-d}\) in dimension \(d-1\) converges. Fix \(L\) large enough to make this less than half the vertical contribution. This gives the claimed strict opposite variance comparison on a smooth strictly positively curved body at arbitrarily high intensity.
