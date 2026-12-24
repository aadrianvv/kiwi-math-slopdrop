# Exactly when planar boundary polygons have Gaussian area fluctuations

This is a companion to [the turning-measure theorem](reitzner-planar-boundary-polygons-turning-measure-fluctuations.md) for planar convex bodies sampled on the boundary with positive continuous arclength density, with no corner atoms. The companion proves centered linearization and the variance order in the sampling clock; it establishes the Gaussian limit with square-integrable curvature. Here the normalization is the **actual variance**, so singular curvature can be Gaussian. The companion [power-cusp examples](reitzner-planar-boundary-polygons-curvature-cusp-transition.md) illustrate a separate explicit limit-law transition. No universal form of a non-Gaussian limit is asserted.

Let \(\nu\) be the positive atomless weighted turning measure in that clock on \(\mathbb T=\mathbb R/\mathbb Z\), let \(D_n\) be the missing area, and use either exactly \(n\) samples or a Poisson sample of mean \(n\). Write \(a_i=\nu([i/n,(i+1)/n))\), \(S_n^2=\sum_{i=0}^{n-1}a_i^2\), and \(M_n=\max_i a_i\). Then
\[
  \frac{D_n-\mathbb E D_n}{\sqrt{\operatorname{Var}D_n}}\ \Rightarrow\ N(0,1)
  \quad\Longleftrightarrow\quad M_n/S_n\longrightarrow0.
\tag{1}
\]
Changing the partition origin has no effect on the criterion: each cell intersects at most two of the other grid's cells, and the same comparison works in reverse. The same-cell lower bound and the same-or-adjacent-cell upper bound give \(S_n^2\le\mathcal R_\nu(1/n)\le 3S_n^2\), where \(\mathcal R_\nu\) is the circular two-point mass at distance at most \(1/n\) (boundary coincidences are null). In particular \(S_n>0\).

## 1. Reduction and short-range cumulants

Let \(L_n(t),R_n(t)\) be the left and right nearest sample distances on the clock circle (set both to 1 if there are no samples). Put \(Y_n(t)=n^2 L_n(t)R_n(t)\) and \(P_n=\int(Y_n-\mathbb EY_n)\,d\nu\). The companion's equations (5)–(7) show that the variance of the centered area minus \(P_n/(2n^2)\) is \(o(n^{-4}S_n^2)\), and \(\operatorname{Var}P_n\asymp S_n^2\) in both models. It is enough to prove (1) for \(P_n\).

First use the Poisson model, and put \(X_i=\int_{[i/n,(i+1)/n)}(Y_n-\mathbb E Y_n)\,d\nu\). For \(h\ge0\), define \(X_i^{[h]}\) by capping **each rescaled gap** \(nL_n,nR_n\) at \(h\), integrating and centering. This variable depends only on the part of the Poisson configuration within circular distance \(h/n\) of its cell. At each point a rescaled gap has upper tail at most \(e^{-s}\) for \(0\le s<n\) and vanishes above \(n\). Hölder's inequality and integration of these tails bound the product moments uniformly and bound its \(L^p\) tail-error moment by \(C_p e^{-c_p h}\) after truncating either factor. Minkowski and centering give, for every fixed \(p<\infty\),
\[
 \|X_i\|_p+\|X_i^{[h]}\|_p\le C_p a_i,\qquad
 \|X_i-X_i^{[h]}\|_p\le C_p a_i e^{-c_p h}.
\tag{2}
\]

Take a tuple of \(k\ge2\) distinct or repeated cell indices. Let \(d_*\) be the largest circular integer distance between any two indices. Order the distinct occupied indices cyclically and cut at the two largest gaps between successive indices. The largest gap can first be omitted to obtain an interval of span \(s\ge d_*\); the second largest gap has length at least \(s/(k-1)\) since the remaining gaps sum to \(s\). If the second gap is bounded, \(d_*\) is bounded in terms of \(k\), and direct Hölder in the moment–cumulant formula suffices. Otherwise choose \(h\) a fixed fraction of that second gap, allowing a full cell at each end. The two cyclic groups are separated by gaps greater than \(2h+1\) at both cuts. Capped variables from the two groups are independent, so their joint cumulant is zero. Multilinearity, the finite moment–cumulant formula, and (2) give, including the all-identical tuple by the direct bound,
\[
  |\operatorname{cum}(X_{i_1},\ldots,X_{i_k})|
       \le C_k e^{-c_k d_*}\prod_{\ell=1}^k a_{i_\ell}.
\tag{3}
\]
This is a weighted short-range estimate; compare [Féray's weighted dependency graphs](https://arxiv.org/abs/1605.03836) for general context. Use \(\prod_\ell a_{i_\ell}\le k^{-1}\sum_\ell a_{i_\ell}^k\). At any one fixed index, summing \(e^{-c_k d_*}\) over the other indices is bounded in \(n\): at radius \(r\), there are at most \((2r+1)^{k-1}\) choices. Thus for \(k\ge3\),
\[
 |\operatorname{cum}_k(P_n)|\le C_k\sum_i a_i^k
     \le C_k S_n^2 M_n^{k-2}.
\]
Center and divide by the true standard deviation, which is comparable to \(S_n\). If \(M_n/S_n\to0\), all fixed cumulants of order at least three vanish, while the first two are zero and one. The moment–cumulant formula, tightness from the variance bound and the fact the Gaussian is determined by its moments give the asserted CLT.

## 2. A single heavy cell precludes a Gaussian

Suppose along a subsequence some cell \(I\) has \(\nu(I)\ge\eta S_n\) for fixed \(\eta>0\). For any fixed \(h>1\) and all sufficiently large \(n\), delete all Poisson samples from the arc consisting of \(I\) extended by \(h/n\) at each end. This deletion has the law of the unmodified Poisson process conditional on the arc being empty, an event of probability \(e^{-(2h+1)}\); the outside configuration retains its unconditional law. At every \(t\in I\) in the deleted configuration \(Y_n(t)\ge h^2\). The unconditional mean is bounded uniformly in \(t,n\) by the gap moments in (2), and **retain that same centering** in the deleted configuration. Off \(I\) deleting sites can only increase \(Y_n\), including the empty convention. The unconditional variance of the centered integral off \(I\) is at most \(C S_n^2\): the Poisson kernel bound in the companion, the restricted positive measure \(\nu|_{I^c}\le\nu\), and the summable exponential bound on cell-to-cell distances give this at once (the exponentially small error is absorbed since \(S_n^2\ge\nu(\mathbb T)^2/n\)). With unconditional probability at least \(3/4\) this integral is at least \(-C' S_n\). Under deletion the corresponding bound still holds in the common coupling. Hence in the original law,
\[
 \Pr\!\left(P_n/\sqrt{\operatorname{Var}P_n}\ge c\eta h^2-C''\right)
 \ \ge\ (3/4)e^{-(2h+1)}
\]
for each sufficiently large fixed \(h\), with constants uniform in \(n,h\) along the subsequence. A Gaussian limit would satisfy this by continuity at the indicated threshold after sending \(n\to\infty\) for each fixed \(h\), impossible since its tail there is \(e^{-\Omega_\eta(h^4)}\) as \(h\to\infty\). This proves necessity in the Poisson model.

## 3. Fixed count and examples

If \(\nu=g\,dt\) with \(g\in L^2\), then \(M_n=o(n^{-1/2})\) by Cauchy–Schwarz and uniform absolute continuity of the integral of \(g^2\); \(S_n\ge\nu(\mathbb T)n^{-1/2}\). The criterion holds and the companion's fixed-count CLT applies. Otherwise \(n S_n^2\to\infty\), by the approximate-identity argument in its §3 and the cell correlation comparison. To transfer in this case, on one iid sequence of samples couple \(J_n=\frac12\int LR\,d\nu\) at deterministic count \(n\) to \(J_N\) for independent \(N\sim\mathrm{Poisson}(n)\). Conditional on \(N=k\), monotonicity of the gaps gives \(\mathbb E|J_k-J_n|=|\mathbb E J_k-\mathbb E J_n|\), with the sample-count means \(\nu(\mathbb T)/[2(k+1)(k+2)]\) apart from the bounded zero-count exception. The exponential Poisson tail outside \([n/2,2n]\) and the mean-value bound within it give \(\mathbb E|J_N-J_n|=O(n^{-5/2})=o(n^{-2}S_n)\). The same holds for the centered difference up to a factor two. Formula (7) of the companion gives asymptotically equal variances for the two \(J\)'s: their rescaled covariance differs by \(O(n^{-1})\) uniformly, which is \(o(S_n^2)\). The deterministic and Poisson variance-normalized laws therefore have the same limits by Slutsky's theorem. The centered linearization transfers the equivalence to \(D_n\).

For example, for an atomless Ahlfors-\(\alpha\) regular curvature measure with \(0<\alpha<1\), one has \(M_n=O(n^{-\alpha})\) and \(S_n^2\asymp n^{-\alpha}\) by its two-point mass. It is Gaussian at the larger variance order \(n^{-4-\alpha}\), despite singular curvature. A single curvature-density cusp comparable to \(|t|^{-\beta}\), \(1/2<\beta<1\), bounded off that neighborhood, has \(M_n\asymp S_n\asymp n^{\beta-1}\) and is not Gaussian at its own variance scale. At \(\beta=1/2\), direct comparison of grid cell masses gives \(S_n^2\asymp n^{-1}\log n\) and \(M_n=O(n^{-1/2})\), hence Gaussian with variance order \(n^{-5}\log n\). These measures can be realized by repeating a positive turning measure of mass \(\pi/2\) in each of four equal arclength intervals, and integrating its continuous unit tangent. The resulting curve closes by quarter-turn cancellation; the positively turning closed curve bounds a convex body. Uniform arclength sampling makes the clock linear. The symmetric cusp construction gives four comparable cusps and the same criterion; the single-cusp construction is in the power-cusp companion.
