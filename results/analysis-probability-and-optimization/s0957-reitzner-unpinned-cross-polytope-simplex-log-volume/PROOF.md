# Reitzner’s random simplex question: Gaussian log-volume in the cross-polytope and every \(\ell_p\) ball

**Scope and priority.** [Reitzner, Oberwolfach Report 10/2017, printed p.520](https://publications.mfo.de/bitstream/handle/mfo/3574/OWR_2017_10.pdf?isAllowed=y&sequence=1#page=22) asks for central limit theorems for the volumes of the simplices spanned by \(d+1\) independent uniform points in the Euclidean ball, the coordinate simplex, the cube, and the cross-polytope. The [Besau–Grote report in the same issue, pp.522–524](https://publications.mfo.de/bitstream/handle/mfo/3574/OWR_2017_10.pdf?isAllowed=y&sequence=1#page=24) formulates the *logarithmic* cube question and the random-row replacement reduction. [Alonso-Gutiérrez–Besau–Grote–Kabluchko–Reitzner–Thäle–Vritsiou–Werner](https://arxiv.org/pdf/1906.02471), Theorem 1.1(i) and §2.2, already solved the cube (and symmetric independent coordinates), including their row correction. Their Theorem 1.3 and Corollary 1.4 for radial measures on \(\ell_p\) balls use simplices pinned at zero; their Schechtman–Zinn/Barthe–Guédon–Mendelson–Naor representation is also used below. [Grote–Kabluchko–Thäle, Corollary 3.7](https://arxiv.org/pdf/1708.00471#page=15) and [Remark 3.9](https://arxiv.org/pdf/1708.00471#page=16) already give the Euclidean case, including nonexistence of a nontrivial ordinary-volume limit in almost full dimension. The new assertion here is the **unpinned cross-polytope and general \(\ell_p\)-radial case**. The noncentrally symmetric simplex population \(T^d\) is not asserted here. No claims are made about algorithms or matrix problems outside this real geometric volume application.

**Theorem.** Take any real sequences \(1\le p=p_d<\infty\) and \(\theta=\theta_d\ge0\). For \(\theta>0\) draw \(d+1\) independent points in the unit \(\ell_p^d\) ball with density proportional to \((1-\|x\|_p^p)^{\theta-1}\); at \(\theta=0\) use the cone probability on its unit sphere. Write \(V_d\) for the \(d\)-volume of their convex hull and set
\[
a=\frac d p+\theta,\qquad
\sigma_p^2=\frac{\Gamma(3/p)}{\Gamma(1/p)},\qquad
\mu_d=-\tfrac12\log(d!)+d\log\sigma_p-\frac d p\log a .
\]
Then \((\log V_d-\mu_d)/\sqrt{\tfrac12\log d}\Rightarrow N(0,1)\). On the \(\theta=0\) boundary the convention \(\log0=-\infty\) is harmless: \(\Pr(V_d=0)\to0\). For **none** of these sequences is there a nondegenerate finite weak limit of \(b_d(V_d-c_d)\), for any deterministic \(b_d\ne0,c_d\). For the literal uniform cross-polytope \(p=\theta=1\),
\[
\mu_d=-\tfrac12\log(d!)+\tfrac d2\log 2-d\log(d+1).
\]
Thus the log-volume form holds and the ordinary-volume form fails. The population cube also has no nondegenerate affine normalization, as an immediate consequence of the already published cube log-CLT. Neither a limiting variance for the unlogged volumes nor a convergence rate is claimed.

## 1. Independent representation and the weighted extra row

Write \(n=d+1\). Take a \(d\times n\) array \(G\) with independent entries having density \(e^{-|u|^p}/[2\Gamma(1+1/p)]\); its column vectors are \(G_j\). Independently take \(S_j\sim\Gamma(\theta,1)\), interpreted as zero at \(\theta=0\), and define \(U_j=\sum_i|G_{ij}|^p+S_j\), \(R_j=U_j^{1/p}\), and \(r=a^{1/p}\). Independently for each column, \(\sum_i|G_{ij}|^p\sim\Gamma(d/p,1)\), by the one-dimensional power change of variables, and its direction \(G_j/\|G_j\|_p\) is independent of this norm with cone law by scaling along cones. The beta–gamma identity makes \(\|G_j/R_j\|_p^p\) have law \(\operatorname{Beta}(d/p,\theta)\) if \(\theta>0\), giving precisely the stated Lebesgue density under radial integration. Thus the vertices can be taken as \(X_j=G_j/R_j\); the \(U_j\) are independent \(\Gamma(a,1)\).

The augmented frame has the exact volume identity
\[
d!\,V_d=\frac{\left|\det\binom{G}{R^T}\right|}{\prod_{j=1}^n R_j}.
\tag{1}
\]
The continuous coordinates give \(\operatorname{rank}G=d\) almost surely. For any measurable unit vector \(v\) spanning its normal line and any extra row \(Y^T\), the absolute augmented determinant equals the same \(d\)-dimensional row parallelepiped volume times \(|v\cdot Y|\). This is the cofactor linear functional, or the pyramid base-times-height equality. Choose \(Y\) to have independent \(N(0,\sigma_p^2)\) entries, independent of everything else. Given \((G,S)\), \(v\cdot Y/\sigma_p\) is exactly standard normal; no independence from the completed determinant is needed. The augmentation \(\binom G{Y^T}/\sigma_p\) satisfies [Nguyen–Vu, law of the determinant, Theorem 1.1](https://arxiv.org/pdf/1112.0752#page=3): entries independent (they need not have identical laws), centered, variance one and with uniform subexponential bounds. Indeed
\[
\sigma_p^2=\frac{\Gamma(1+3/p)}{3\Gamma(1+1/p)}
\]
stays bounded above and away from zero, all \(p\ge1\). The standardized densities have a bounded prefactor and are bounded by \(C e^{-c|u|}\) outside a fixed compact interval, since \(x^p\ge x\) for \(x\ge1\). Hence if \(D=\det\binom G{Y^T}\), the theorem gives
\[
\frac{\log|D|-n\log\sigma_p-\frac12\log(d!)}
{\sqrt{\frac12\log n}}\Rightarrow N(0,1).
\tag{2}
\]

## 2. The dependent height is of order \(r\)

Uniform radial concentration follows directly from \(\Pr(U_j/a\gtreqless t)\le e^{-a(t-1-\log t)}\) on the appropriate side of \(1\). For \(t=e^{\pm p\epsilon}\), convexity of \(x\mapsto e^{\pm x}-1\mp x\), vanishing at zero, gives \(t-1-\log t\ge p(e^{\pm\epsilon}-1\mp\epsilon)\). As \(ap\ge d\), a union bound shows \(\max_j|R_j/r-1|=o_P(1)\), without boundedness assumptions on \(p\) or \(\theta\).

We use \(\|v\|_\infty=o_P(1)\). For fixed \(p\) this is directly [Alonso-Gutiérrez et al., Lemma 2.3](https://arxiv.org/pdf/1906.02471#page=8), the subexponential normal-vector bound based on [Nguyen–Vu’s normal-vector theorem](https://arxiv.org/abs/1604.04897). To make uniformity for varying \(p\) explicit, the following softer argument suffices. Normalize the columns by \(\sigma_p\) for this paragraph. For any fixed small \(\eta>0\), with probability tending to one at least \(c\eta n\) singular values of this rectangular array are at most \(\eta\sqrt n\). This is the square-aspect [Marčenko–Pastur law](https://www.mathnet.ru/eng/msb4101), whose singular-value density is bounded below near zero. To apply the ordinary fixed-law version along varying \(p\), pass in any subsequence to \(p\to p_*\in[1,\infty]\). The standardized atom laws converge in distribution and second moment to the corresponding atom at \(p_*\) (the limit at infinity is variance-one uniform on a symmetric interval). The density formula and uniform tail above verify this convergence. Couple each entry to that fixed law by its quantile on a common uniform variable; the mean squared difference tends to zero by uniform integrability. The sum of squared singular-value differences is at most the squared Frobenius difference (apply Hoffman–Wielandt to the symmetric dilation). After normalization by \(dn\) this error tends to zero in probability, transferring the empirical singular-value limit. This proves the claimed probability statement on the full sequence.

After deleting column \(i\), let \(H_i\) be the remaining matrix and \(P_i\) a measurable orthogonal projection onto its bottom \(m=\lfloor c\eta n\rfloor\) left singular vectors. The quadratic form \(H_iH_i^T\) is at most the undeleted one, so simultaneously \(\|P_iH_i\|\le\eta\sqrt n\) on the stated singular-value event. The deleted column \(g_i\) is independent of \(P_i\). Truncate its normalized entries at \(C\log n\), still centered by symmetry, with variance \(1-o(1)\) uniformly. By [Rudelson–Vershynin, Hanson–Wright Theorem 1.1](https://arxiv.org/abs/1306.2872), conditionally on any rank \(m\) projection, the probability of squared projection norm below \(m/2\) is at most \(2\exp[-c'm/\log^4 n]\) for large \(n\), since the projection has squared Frobenius norm \(m\) and operator norm \(1\). The union bound over columns and the uniform exponential entry tail let us use the untruncated columns simultaneously with high probability. The null relation then gives \(|v_i|\sqrt{m/2}\le\|P_iH_i v_{-i}\|\le\eta\sqrt n\) for every \(i\). Let \(n\) tend to infinity and then \(\eta\) decrease to zero; this proves \(\|v\|_\infty=o_P(1)\).

Now independently flip the sign of each *entire* column by independent fair signs \(\varepsilon_j\). This leaves the joint law of \((G,R)\) invariant and changes the normal line to the one spanned by \((\varepsilon_jv_j)_j\). Consequently \(|v\cdot R|/r\) has the law of \(|\sum_j \varepsilon_j v_j R_j/r|\). Conditional on \((G,R)\), the sum of squared coefficients tends to one in probability and the maximum coefficient tends to zero. For each fixed characteristic-function argument, the product of the cosines therefore converges in probability to the Gaussian characteristic function and, being bounded, converges in expectation. Thus \(|v\cdot R|/r\Rightarrow|N(0,1)|\). In particular zero has vanishing probability and
\[
\log|v\cdot R|=\log r+O_P(1),\qquad
\log|v\cdot Y|=\log\sigma_p+O_P(1).
\tag{3}
\]
This sign argument retains the dependence of the extra row on the original columns, which is exactly the issue not covered by the independent-coordinate or pinned statements.

## 3. Radial normalization and the meaning of the CLT

For the gamma columns,
\[
\mathbb E\sum_j\log R_j=\frac n p\psi(a),\qquad
\operatorname{Var}\sum_j\log R_j=\frac n {p^2}\psi_1(a).
\]
Here \(0\le \log a-\psi(a)\le 1/a\) and \(\psi_1(a)\le a^{-1}+a^{-2}\), e.g. by comparing the digamma harmonic sum and trigamma square-sum with their decreasing-function integrals. Since \(a\ge d/p\), the variance and the difference between the mean and \(n\log r\) are bounded uniformly in \(p,\theta\). Thus the sum is \(n\log r+O_P(1)\). Equations (1) and (3) yield
\[
\log V_d=\log|D|-\log(d!)-d\log r-\log\sigma_p+O_P(1).
\]
Inserting (2) proves the asserted logarithmic limit, since \(\log n/\log d\to1\).

For completeness, whenever \((\log W_d-\mu_d)/s_d\Rightarrow N(0,1)\) with \(s_d\to\infty\) and \(W_d\ge0\), the fixed \(u\)-quantile satisfies \(\log Q_d(u)=\mu_d+s_d(\Phi^{-1}(u)+o(1))\), since \(\Phi\) is continuous and strictly increasing. For fixed \(0<u_1<u_2<u_3<1\), this gives \(Q_d(u_1)/Q_d(u_2)\to0\) and \(Q_d(u_2)/Q_d(u_3)\to0\). The ratio of lower to upper successive quantile gaps tends to zero. If an affine normalization with positive slopes converged to a finite nondegenerate law, choose three continuity points of its quantile function with the first two quantiles distinct. Their normalized lower gap then has a positive limit while the upper gap is bounded, a contradiction. A subsequence with a constant slope sign deals with arbitrary nonzero slopes by reflection if necessary. This argument also applies to the already known unpinned cube and Euclidean ball logarithmic CLTs; no novelty is claimed for those populations.

The coordinate-simplex population is different: its volume fraction equals \(|\det E|/\prod_j \sum_iE_{ij}\) for independent mean-one exponential barycentric coordinates. The centered Nguyen–Vu theorem used here does not apply to this numerator. Girko’s [1997 noncentral determinant statement](https://www.mathnet.ru/eng/tvp1712) would imply the corresponding volume conclusion, but [Nguyen–Vu’s introduction](https://arxiv.org/pdf/1112.0752#page=2) identifies an unverified step in that paper's proof. No reliance on that step or answer for \(T^d\) is needed here.
