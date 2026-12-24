# Random inscribed planar polygons: the turning-measure limit and the exact \(L^2\) fluctuation threshold

**Research draft, 19 December 2026.** [Schütt–Werner (2000)](https://www.sciencedirect.com/science/article/abs/pii/S0764444200016852) and [Reitzner (2002)](https://doi.org/10.1090/S0002-9947-02-02962-8) treat smooth boundary-sampling means; [Böröczky–Reitzner (2004)](https://www.renyi.hu/~carlos/randomapprox.pdf#page=1) is the corresponding circumscribed-model companion. [Reitzner–Schütt–Werner](https://link.springer.com/article/10.1007/s00454-022-00460-2) give polytope mean orders; compare the separate [polytope tangent-law result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/reitzner-schuett-werner-boundary-polytope-volume-tangent-law.md). Prior Gaussian results include [Bélisle’s circle spacing theorem (2011)](https://www.sciencedirect.com/science/article/abs/pii/S0167715210003317), [Richardson–Vu–Wu (2007), smooth Poisson](https://dmtcs.episciences.org/articles/3459), [Thäle (2018), smooth fixed count](https://doi.org/10.1007/s00454-017-9862-2), [Turchi–Wespi (2018), smooth intrinsic volumes](https://arxiv.org/abs/1706.02944), and [Besau–Rosen–Thäle, Theorem 1.15, positive-curvature weighted CLT](https://arxiv.org/pdf/2005.10502). The new conclusions here concern every planar convex body, including singular continuous curvature and infinitely many corners, an exact curvature-class threshold and variance orders, and the sharp \(L^2\) endpoint Gaussian theorem without a pointwise curvature condition. No claim concerns interior samples or higher-dimensional boundaries.

Let \(K\) be a compact planar convex body with nonempty interior, \(\gamma(s)\) its periodic positively oriented arclength boundary, and \(\sigma=d\theta\) its turning measure of mass \(2\pi\), where \(\theta\) is the lifted tangent angle. Let \(\sigma_0\) be its nonatomic part and let the atoms at \(s_i\) have masses \(\alpha_i\in(0,\pi)\) (exterior corner angles). Take i.i.d. samples on \(\partial K\) with a positive continuous probability density \(\rho(s)\) relative to arclength. The sample size is either \(n\) or independent Poisson of mean \(n\). Let \(D_n=|K|-|\operatorname{conv}(\text{sample})|\). All limiting moments asserted below are for fixed finite orders.

**Theorem A (first law, with arbitrary corners).** For both models, \(n^2D_n\) converges in law and moments to
\[
 \frac12\int \rho^{-2}\,d\sigma_0+\frac12\sum_i \rho(s_i)^{-2}\sin\alpha_i\,E_iE'_i, \tag{1}
\]
where the displayed exponential variables are all independent of mean one. The convergence holds for the whole random measure of missing area, each cap between successive sites attributed to any point of its boundary arc: the deterministic measure is \(\rho^{-2}d\sigma_0/2\), and the sum places its indicated weights at the corners. With corners the variance is therefore asymptotic to \(3n^{-4}\sum_i \rho(s_i)^{-4}\sin^2\alpha_i/4\). Without corners the first limit is deterministic.

Use the sampling clock \(t=\int_0^s\rho(u)du\), a coordinate on \(\mathbb T=\mathbb R/\mathbb Z\), set \(w(t)=ds/dt\), and let \(\nu=w^2\sigma\) in this coordinate (push forward \(\rho^{-2}\sigma\)). Put \(\mathcal R_\nu(r)=(\nu\otimes\nu)\{(t,u):d_{\mathbb T}(t,u)\le r\}\).

**Theorem B (all cornerless variance orders and exact Gaussian endpoint).** For a cornerless \(K\), in both models
\[
 \operatorname{Var}D_n\asymp n^{-4}\mathcal R_\nu(1/n). \tag{2}
\]
The sequence \(n^5\operatorname{Var}D_n\) is bounded exactly when \(\sigma=\kappa(s)ds\) with \(\kappa\in L^2(ds)\), equivalently the arclength boundary is \(W^{2,2}\); otherwise it tends to \(+\infty\). In the \(L^2\) case let \(g(t)=\kappa(s(t))w(t)^3\). Then
\[
 n^{5/2}(D_n-\mathbb E D_n)\ \Rightarrow\ N(0,v),\qquad
 n^5\operatorname{Var}D_n\to v,\qquad
 v=\frac14\begin{cases}
 14\int_{\mathbb T}g^2-4(\int_{\mathbb T}g)^2,&\text{fixed count},\\
 14\int_{\mathbb T}g^2,&\text{Poisson}.
 \end{cases} \tag{3}
\]
In arclength, \(\int g=\int\kappa/\rho^2\,ds\) and \(\int g^2=\int\kappa^2/\rho^5\,ds\). Both constants are strictly positive. The CLT uses the **true mean**, not just the leading expression from (1).

## 1. Exact cap formula and first law

In lifted arclength a gap \((l,r)\) between successive sample points contributes
\[
 \frac12\int_{l<u<v<r}\sin(\theta(v)-\theta(u))\,du\,dv. \tag{4}
\]
Indeed the signed area between an arc and its chord is \(\frac12\int_l^r\det(\gamma(v)-\gamma(l),\gamma'(v))dv\), and the determinant is the integral of the sine of the tangent difference. Convexity identifies the sum over gaps with missing area. The formula is valid with flat arcs and corners, by absolute continuity of \(\gamma\). Degenerate sample hulls do not change the area identity, and in the Poisson model fewer than two sites can be handled arbitrarily in bounded gap expressions at exponentially negligible cost.

Let \(\sigma^\sharp=\sigma_0+\sum_i\sin\alpha_i\,\delta_{s_i}\). With \(L_s(a),R_s(a)\) the arclength distances from \(a\) to its two surrounding samples, the difference between \(D_n\) and \(\frac12\int L_sR_s\,d\sigma^\sharp\) is \(o(n^{-2})\) in every fixed \(L^p\). Here is a bound covering countably many corners and singular continuous turning. Fix \(\eta>0\) and retain the finite set of atoms larger than \(\eta\). At sufficiently small gap length \(\delta\), a gap contains at most one retained atom, all other intervals of length \(\le\delta\) have nonretained mass at most \(2\eta\), and the total nonretained mass within \(\delta\) of the retained sites is at most \(\eta\). The interval mass assertion follows by taking convergent midpoints if it fails as \(\delta\downarrow0\). For any \((u,v)\) not containing a retained atom, \(|\sin\sigma((u,v))-\sigma^\sharp((u,v))|\le C\eta^2\sigma((u,v))\), since both the sine remainder and the sum of small-atom remainders have that bound. If a retained atom is inside, the discrepancy is at most twice the nonretained mass of \((u,v)\), by the Lipschitz bound on sine. All that mass is within distance \(\delta\) of a retained site. Integrating in (4) and using Fubini bounds the absolute error by \(C\int L_sR_s\,d\zeta\), where \(\zeta\) has mass \(O(\eta)\). These estimates are also valid with bounded signed test weights at the cap's attributed position. For either sampling model \(n^2L_s(a)R_s(a)\) has bounded moments uniformly in fixed \(a\) and \(n\): each clock spacing has tail \(e^{-nz}\) up to the circle length (or is bounded by the exponential in the fixed-count model), and \(\rho\) is bounded below. A gap longer than \(\delta\) has exponentially small probability by an elementary fixed clock grid and an empty-interval bound. Therefore the scaled error has limiting \(L^p\) norm \(O(\eta)\), proving the claim by \(\eta\downarrow0\).

In the clock, \(L_s(a)R_s(a)=L(a)R(a)w(a)^2\) up to relative error \(o(1)\) uniformly when the largest gap tends to zero, by continuity and positivity of \(w\). Test weights at the attributed location may likewise be moved to \(a\) with a uniformly vanishing error. For any finite list of distinct anchors \(a\), their pairs \((nL(a),nR(a))\) converge jointly to independent exponential pairs, by the joint void probability for small intervals around distinct anchors. In the fixed-count model it is \((1-z/n)^n\) for disjoint intervals of total scaled length \(z\); in the Poisson model it is \(e^{-z}\). The same uniform moments apply. The contribution from any fixed nonatomic measure has vanishing variance after scaling, by dominated convergence of its two-anchor covariance off the diagonal, and its mean has the stated limit. Uniform higher moments give convergence in every fixed \(L^p\) for this difference. The tail of the atomic sum is uniformly small in \(L^p\) by its total mass, and each finite list has the above independent limit. This proves (1), including moments. For the random measure, these arguments apply to every finite family of continuous tests; tight total mass on the compact boundary gives the claimed weak-law convergence of finite measures.

## 2. Centered linearization at the true variance scale

Assume now \(\sigma\) has no atoms. In either model write
\[
 J_n=\frac12\int_{\mathbb T}L(a)R(a)\,d\nu(a),\qquad Y_n(a)=n^2L(a)R(a).
\]
We prove
\[
 \operatorname{Var}(D_n-J_n)=o\bigl(n^{-4}\mathcal R_\nu(1/n)\bigr). \tag{5}
\]
The add-one reduction in (4) at a site \(x\) in a gap \(I\) uses only the pairs \(u<x<v\) in that gap. Replacing the sine by the turning difference has add-one error bounded by \(C\,|I|^2\sigma(I)\,m_\sigma(|I|)^2\), where \(m_\sigma(\delta)=\sup\{\sigma(I):|I|\le\delta\}\to0\) in the clock. In passing from \(L_sR_s\) to \(w(a)^2LR\), use the add-one change, not the uncentered product error. For an anchor on the left of \(x\) in a gap \((l,r)\), the reduction of \(L_sR_s\) is exactly \((\int_l^a w)(\int_x^r w)\), to be compared with \(w(a)^2(a-l)(r-x)\). The right anchors behave symmetrically. The relative error is \(O(\omega_w(|I|))\), so the total residual add-one is bounded by \(C|I|^2\nu(I)\epsilon(|I|)\) for bounded \(\epsilon(\delta)\downarrow0\).

Poisson Poincaré bounds the centered variance by \(n\int \mathbb E[(\Delta_x(D_n-J_n))^2]dx\). In the fixed-count model the same bound up to a constant follows from Efron–Stein by comparing both replacements to their common sample of \(n-1\) sites. In either case the insertion gap at \(x\) has \(\mathbb P(|I|>r)\le C e^{-cnr}\) apart from the harmless small-count convention, by its two directed spacing tails. In the dyadic range \(|I|\le r=2^k/n\), with previous scale exceeded when \(k\ge1\), use \(\nu(I)\le\nu([x-r,x+r])\) and
\[
 \int_{\mathbb T}\nu([x-r,x+r])^2 dx\le 2r\,\mathcal R_\nu(2r).
\]
If \(r\) is larger than a fixed circle length the same inequality remains an upper bound upon interpreting the arc as the whole circle. Also \(\mathcal R_\nu(Cr)\le C'(1+C)\mathcal R_\nu(r)\) for \(C\ge1\): partition the circle into comparable half-\(r\) intervals, use that \(\sum\nu(I_j)^2\le\mathcal R_\nu(r)\), and bound the near-cell products by sums of squares. Thus the bound divided by \(n^{-4}\mathcal R_\nu(1/n)\) is dominated by a summable dyadic series with term \(C2^{6k}e^{-c'2^k}\epsilon(2^k/n)^2\) (using a constant for \(k=0\)); it tends to zero. This proves (5).

## 3. Exact covariance kernel, atomless variance orders

For a unit-rate Poisson process on \(\mathbb R\), let \(Y(t)\) be the product of its left and right gaps at \(t\), and let \(C(t)=\operatorname{Cov}(Y(0),Y(t))\). Integrate the four directed gap tails. If \(I\) is an interval centered in the sense of extending assigned lengths on either side of 0, and \(J\) extends assigned lengths on either side of \(t\), the integrand is
\[
 e^{-|I|-|J|}(e^{|I\cap J|}-1).
\]
Consequently \(C\) is continuous, nonnegative, exponentially bounded, and \(C(0)=3\). Exponential decay holds because an overlap forces \(|I|+|J|\ge |t|\), and the void term is bounded by \(e^{-(|I|+|J|)/2}\). For fixed lengths \(b\le c\), integrating the overlap factor in the translation offset gives \((c-b)(e^b-1)+2(e^b-1-b)\): there is a constant full-overlap interval and two linear ramps. The choices of left and right lengths at each anchor contribute factors \(b,c\). Hence
\[
 \int_{\mathbb R} C(t)dt
 =2\int_0^\infty\!\int_b^\infty b c e^{-b-c}\{(c-b)(e^b-1)+2(e^b-1-b)\}\,dc\,db=14. \tag{6}
\]
For example, after putting \(c=b+x\), the inner integration leaves \(2\int_0^\infty b e^{-2b}[(3b+4)(e^b-1)-2b(b+1)]db=14\).

Uniformly in circle anchors \(a,b\), with \(d=d_{\mathbb T}(a,b)\), the covariance of \(Y_n\) in the Poisson model is \(C(nd)+O(e^{-c n})\), and in the fixed-count model it is
\[
 C(nd)-4/n+O(n^{-1}e^{-c n d}+n^{-2}). \tag{7}
\]
To see this, integrate the same four void tails in intervals with scaled lengths \(b,c\) and overlap \(o\). If either scaled length exceeds \(n/8\), the contribution of the actual or line-model integrand is exponentially small, including the convention when loops cover the circle. Otherwise the overlap is exactly that of line lifts at nearest circular separation, because the two lengths sum to less than \(n/4\). In the Poisson model the void law is exactly exponential. For fixed count use, uniformly for \(0\le z\le n/4\),
\[
 (1-z/n)^n=e^{-z}(1-z^2/(2n))+O(e^{-c z}(1+z)^4/n^2).
\]
This follows from the usual logarithm expansion with cubically controlled remainder and \(|e^{-x}-1+x|\le x^2/2\) for \(x\ge0\). The joint and product void terms then have order \(1/n\) correction \(-bce^{-b-c}/n\) when the intervals are disjoint. The correction difference on overlaps is \(O(n^{-1}(1+b+c)^2e^{-c'(b+c)})\), and there \(b+c\ge nd\), yielding the first error in (7) on integration. Integrating the disjoint-form correction over all four nonnegative lengths gives \(-4/n\), since \(\int_0^\infty b^2e^{-b}db=2\). This proves the claimed uniform formula, with all integrations absolutely controlled.

If \(\nu=g\,dt\) with \(g\in L^2\), the positive approximate identity \(n C(nd)\) of total mass tending to 14 gives the variance constants in (3) for \(J_n\). For all positive finite \(\nu\), the nonnegative \(C(nd)\) integral is comparable to \(\mathcal R_\nu(1/n)\) by continuity at zero, exponential decay and the preceding dyadic correlation bound. If \(\nu\) does not have an \(L^2\) density, \(n\mathcal R_\nu(1/n)\to\infty\): a bounded subsequence would bound in \(L^2\) convolution with the uniform probability on a length-\(1/n\) interval (its squared norm is at most \(n\mathcal R_\nu(1/n)\)), whose weak limit as measures is \(\nu\). In that case the \(-4/n\) term and the errors in (7) are negligible. In the \(L^2\) case, \(14\int g^2-4(\int g)^2\ge10\int g^2>0\), and the correlation integral is of order \(1/n\). This proves (2) and the variance parts of (3) for \(J_n\). The residual (5) transfers both by Cauchy–Schwarz. The weighted clock change with \(w\) bounded strictly above and below preserves the \(L^2\) density criterion. The equivalence with arclength \(W^{2,2}\) follows by differentiating \(T(s)=(\cos\theta(s),\sin\theta(s))\) when \(d\theta=\kappa ds\), and conversely by locally lifting the continuous \(W^{1,2}\) unit tangent to its angle.

## 4. Gaussian limits at the criterion

The planar argument can use only uniform exponential spacings; no differentiability threshold for the original curve or density is introduced. First take \(g\in C^\infty(\mathbb T)\) in the linear \(J_n\) with fixed count. Start at the first labelled sample \(U\), uniform and independent of the cyclic spacings. In cyclic order these spacings are \(E_i/T_n\) for independent mean-one exponentials, \(T_k=\sum_{i\le k}E_i\); the positions are \(U+T_{i-1}/T_n\) modulo one. On a gap the integral of \(LR\) is its cubed length divided by six. Replacing \(g\) there by its value at the left endpoint has error \(O_p(\sum_i(E_i/T_n)^4)=O_p(n^{-3})\). Thus with \(Z_i=E_i^3-6E_i\) and \(G=\int g\),
\[
 J_n=\frac1{12T_n^3}\sum_i g(U+T_{i-1}/T_n)Z_i+\frac{G}{2T_n^2}+O_p(n^{-3}), \tag{8}
\]
where the error also uses the Lipschitz Riemann sum for the weights times the gaps. In the centered \(Z_i\) sum, \(g(U+T_{i-1}/T_n)\) can be replaced by \(g(U+(i-1)/n)\) at cost \(o_p(\sqrt n)\). Indeed the maximum location difference is \(O_p(n^{-1/2})\), so expanding \(g\) gives quadratic-remainder sum \(O_p(1)\). Also
\[
 T_{i-1}/T_n-(i-1)/n
 = (T_{i-1}-(i-1))/n-\tfrac{i-1}{n}(T_n/n-1)+O_p(n^{-1})
\]
uniformly. The first linear term after multiplication by the deterministic (conditional on \(U\)) \(g'\) and \(Z_i\) sums to \(O_p(1)\) by the martingale second moment \(\sum_i O(i/n^2)=O(1)\). The second term is \(O_p(1)\) by the product of \(O_p(n^{-1/2})\) and a weighted sum of centered independent variables of size \(O_p(\sqrt n)\). The uniform remainder is again \(O_p(1)\).

In the linear model \(\mathbb E J_n=G/[2(n+1)(n+2)]\), by the two-sided gap tail at a fixed point. Taylor expansion in (8) therefore gives
\[
 n^{5/2}(J_n-\mathbb E J_n)
 =\frac1{\sqrt n}\sum_i\left[\frac1{12}g(U+(i-1)/n)Z_i-G(E_i-1)\right]+o_p(1).
\]
The conditional independent triangular-array CLT applies uniformly in \(U\); bounded weights give Lindeberg, and Riemann sums converge uniformly. Here \(\mathbb E Z_i^2=504\), \(\mathbb E Z_i(E_i-1)=12\), so the limiting variance is \((14\int g^2-4G^2)/4\). For arbitrary \(g\in L^2\) approximate in \(L^2\) by smooth functions. Formula (7), with the exponential bound on \(C\), gives \(n^5\operatorname{Var}(J_n[g-g_*])\le C\|g-g_*\|_2^2\) by the convolution bound and Cauchy–Schwarz; the same bound holds in the Poisson model. This transfers the fixed-count CLT.

For Poissonization of the linear law, condition on the independent Poisson count \(N\) and use the exact fixed-count means, up to the exponentially small small-count convention. The fixed-count standardized centered variable at \(N\) has the same limiting normal and is jointly asymptotically independent of \((N-n)/\sqrt n\), by conditioning and convergence of its conditional characteristic functions as \(N\to\infty\). The change in its conditional mean at scale \(n^{5/2}\) contributes \(-G(N-n)/\sqrt n+o_p(1)\); the expectation difference after subtracting the Poisson mean is \(O(n^{-3})\) by Poisson concentration and Taylor expansion of the exact fixed-count mean. Adding this independent Gaussian shifts the variance to \(14\int g^2/4\). Finally (5) implies that the centered true area and centered linear term differ by \(o_{L^2}(n^{-5/2})\) in the \(L^2\) case, completing (3).
