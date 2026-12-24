# A \(C^1\) non-Gaussian regime and the critical Gaussian law for inscribed polygons

**Same package** as the [all-body planar boundary-turning theorem](reitzner-planar-boundary-polygons-turning-measure-fluctuations.md), which credits the smooth and circle prior. Here curvature is absolutely continuous, there are no corners, and sampling density is positive continuous as there. Write \(g(t)=\kappa(s(t))/\rho(s(t))^3\) for the turning weight in the unit sampling clock. Suppose \(g\) is bounded off every neighborhood of \(0\) and for \(0<\beta<1\)
\[
 \lim_{t\downarrow0}t^\beta g(t)=c_+,\qquad
 \lim_{t\uparrow0}|t|^\beta g(t)=c_-,\qquad c_\pm\ge0,\quad c_++c_->0.
\]
Write \(k_\beta(x)=c_+x^{-\beta}\) for \(x>0\) and \(c_-|x|^{-\beta}\) for \(x<0\). Let \(Y(x)\) be the product of left and right gaps of a unit-rate Poisson process on the real line. All centering below is by the true mean. In both fixed-count and Poisson sampling, for the missed area \(D_n\):

* For \(\beta<1/2\), the \(n^{5/2}\) Gaussian law and variance of the companion apply.
* For \(\beta=1/2\), \(n^5\operatorname{Var}D_n/\log n\to(7/2)(c_+^2+c_-^2)\), and \(n^{5/2}(D_n-\mathbb ED_n)/\sqrt{\log n}\) converges to the normal with that variance.
* For \(1/2<\beta<1\), \(n^{3-\beta}(D_n-\mathbb ED_n)\) converges in law, with convergent second moments, to
\[
 V_\beta=\frac12\int_{\mathbb R} k_\beta(x)(Y(x)-1)\,dx, \tag{1}
\]
where the integral is the \(L^2\) limit of truncations at infinity. Its variance is finite and strictly positive. For all sufficiently large \(T\), \(\mathbb P(V_\beta\ge cT^{3-\beta})\ge e^{-2T}/2\) for a fixed \(c>0\), so the limit is not Gaussian.

These cases occur on strictly convex \(C^1\) boundaries smooth off a single cusp of curvature. This is a scope beyond the known smooth CLTs, not a claim that arbitrary singular curvature has no Gaussian limit on another scale.

## 1. Reduction and the supercritical local law

Use \(J_n=\frac1{2n^2}\int_{\mathbb T}g(t)Y_n(t)dt\) and the covariance \(C(u)=\operatorname{Cov}(Y(0),Y(u))\) of the companion. Its §2 centered add-one error is \(o(n^{-4}\mathcal R_\nu(1/n))\) in variance, hence negligible compared to \(\operatorname{Var}J_n\) by §3. It suffices to prove the assertions for \(J_n\).

In the Poisson model, scaling the clock by \(n\) gives the unit-rate circular process of circumference \(n\). With \(x=nt\), the centered linear score multiplied by \(n^{3-\beta}\) becomes half the integral of
\[
 g_n(x)(Y_n(x/n)-\mathbb E Y_n(x/n)),\qquad
 g_n(x)=n^{-\beta}g(x/n),\quad |x|\le n/2 .
\]
On every compact \(x\)-window, couple this process to the line process by taking identical sites in \([-n/2,n/2]\); sites in both margins guarantee identical gaps on the window, with failure exponentially small. The mean tends to 1, the gaps have uniformly bounded moments, and \(g_n\) is dominated by \(C|x|^{-\beta}\) near zero and converges to \(k_\beta\). Thus every compact integral converges in \(L^2\). For \(\beta>1/2\), the tails have variance at most \(C R^{1-2\beta}+o(1)\) on \(|x|>R\), since the Poisson covariance is \(C(d_{\mathrm{circle}})+O(e^{-cn})\) in these coordinates, the convolution \(L^2\) bound applies, and \(\int_{R<|x|\le n/2}g_n^2\le C R^{1-2\beta}+O(n^{1-2\beta})\). The exponentially small covariance error is integrable over this interval even with the \(L^1\) weight. This yields (1) with convergent variance. Finiteness near 0 uses \(L^1\) of \(k_\beta\) there and bounded covariance. The positive kernel \(C\), with \(C(0)=3\), gives positive variance.

Condition the line process to have no points in \([-T,T]\), with probability \(e^{-2T}\). Its conditional law can be coupled to an unrestricted process by deleting all points there. For each fixed finite integral over \(|x|>T/2\) with nonnegative weight, this can only increase the integrand \(Y-1\). Passing to the \(L^2\) tail (and, if needed, an a.s. subsequence also valid on the positive-probability conditioning event) proves the same stochastic comparison for the improper tail integral. Unconditionally that tail has variance \(O(T^{1-2\beta})\), so conditionally it is at least \(-1\) with probability tending to one. In \([-T/2,T/2]\) on the void event \(Y(x)\ge T^2/4\). Its weighted integral is at least \(cT^{3-\beta}\), yielding the stated lower bound, which exceeds any Gaussian tail of this order.

## 2. Critical logarithmic normality

For \(\beta=1/2\), in the rescaled Poisson process the score is the same integral with \(g_n\), now normalized by \(2\sqrt{\log n}\). The part \(|x|<1\) has bounded variance by its \(L^1\) weight and the bounded covariance. For arbitrary \(\epsilon>0\), on \(1\le |x|\le\delta n\) with small fixed \(\delta>0\), \(g_n\) differs from \(k_{1/2}\) by at most \(\epsilon |x|^{-1/2}\); on \(|x|>\delta n\) the squared \(L^2\) mass of \(g_n\) is bounded depending on \(\delta\). Convolution against \(C\) therefore permits replacing \(g_n\) by \(k_{1/2}\) on \(1\le|x|\le\delta n\), with a limiting normalized \(L^2\) error \(O(\epsilon)\). One may further discard \(|x|<(\log n)^A\) for a fixed \(A>1\), since its variance is \(O(\log\log n)\). Take \(\delta<1/4\), so the remaining support couples to the whole line beyond exponentially small probability; gap moments and the polynomial total weight control that exception in \(L^2\).

Let \(a_n\) be that truncated model weight. Its squared \(L^2\) norm is \((c_+^2+c_-^2)(\log n+O(\log\log n))\); for every fixed \(h\) its difference in \(L^2\) under translation by \(h\) is \(O_h(1)\), by the decay of its derivative on each branch and the two cutoff strips. Hence \(\int a_n(x)a_n(x+h)dx/\log n\to c_+^2+c_-^2\). Dominated convergence against \(C\) and \(\int C=14\) give the announced variance after the factor \(1/4\).

For normality clip each gap at \(R=B\log n\) with \(B\) large. Uniform gap tails and the total \(L^1\) weight \(O(\sqrt n)\) bound the \(L^2\) error by \(C\sqrt n e^{-cR}\). Split the clipped and centered integral into unit intervals. Scores depend only on the line process within distance \(R+1\), and their \(L^p\) norms are bounded by \(C_p |j|^{-1/2}\) for interval index \(j\) in the surviving range. For a fixed \(q\ge3\), only connected index tuples can have a nonzero joint cumulant; the joint cumulant bound is \(C_q\prod |j_i|^{-1/2}\) by the moment formula. By AM–GM and anchored enumeration of connected tuples of length \(q\), the absolute sum is bounded by
\[
 C_q R^{q-1}\sum_{|j|\ge(\log n)^A-1}|j|^{-q/2}
 =O\big((\log n)^{q-1+A(1-q/2)}\big).
\]
After division by \((\log n)^{q/2}\) this tends to zero, since the exponent becomes \((1-A)(q/2-1)\). The variance limit and vanishing higher fixed cumulants give the Gaussian limit by moments. Finally let \(\epsilon\downarrow0\) in the approximation above.

## 3. Fixed-count transfer and realization

Couple the linear score for \(n\) sites to that for independent Poisson \(N\) of mean \(n\) by a shared i.i.d. list. \(J_k\) is nonincreasing under extra sites, because the weight is nonnegative and both directed gap lengths can only decrease. Its exact conditional mean for \(k\ge1\) is \((\int g)/(2(k+1)(k+2))\). Thus \(\mathbb E|J_N-J_n|=O(n^{-5/2})\), including the exponentially unlikely small counts. This transfers both limiting laws and their centering, as the normalizations here are \(o(n^{5/2})\). The uniform covariance formula of the companion changes the variance by only \(O(n^{-5})\), negligible in the two regimes, giving convergence of second moments also for the fixed-count model. Its centered add-one estimate passes these statements to \(D_n\).

For concrete examples take arclength period one and let \(k(s)\) be a nonnegative integrable smooth-off-zero circular function with the prescribed one-sided power cusp. Start with \(\theta'(s)=2\pi+\varepsilon(k(s)-\int k)+a\cos(2\pi s)+b\sin(2\pi s)\). The closure map \(\int_0^1 e^{i\theta(s)}ds\in\mathbb C\), with \(\theta(0)=0\), has derivatives \(-1/(4\pi)\), \(-i/(4\pi)\) in \(a,b\) at \((\varepsilon,a,b)=0\). The implicit-function theorem gives \(a,b=O(\varepsilon)\) making it zero. For positive sufficiently small \(\varepsilon\), \(\theta'>0\) and the total turn is \(2\pi\). Integrating the unit tangent yields a closed \(C^1\) curve with strictly increasing tangent angle; it is embedded and strictly convex, since its projection onto any given normal strictly increases on one open semicircle of tangent directions and strictly decreases on the other, giving unique supports. Uniform arclength sampling realizes the required cusp classes.
