# Uniform odd-index counterexamples to the \(j\)-Santaló bounds

**Target and scope.** Kalantzopoulos–Saroglou, [*On a \(j\)-Santaló conjecture*](https://arxiv.org/pdf/2203.14815#page=3), Conjectures 1.3 and 1.5 (2022 preprint; [Geom. Dedicata 217 (2023), 91](https://doi.org/10.1007/s10711-023-00832-9)), ask for sharp product bounds for origin-symmetric convex bodies and even functions. In their fixed coordinates set
\[
 N=\binom{k}{j},\qquad S_j(x_1,\ldots,x_k)=\sum_{\ell=1}^n\sum_{\substack{T\subset[k]\\ |T|=j}}\prod_{i\in T}x_i(\ell),\qquad E_j=S_j/N.
\]
The products are signed, not absolute-valued, and the quantifiers cover all \(x_i\) in the respective bodies, not just one orthant. The geometric conjecture says \(E_j\le1\) on \(\prod_i K_i\) implies \(\prod_i |K_i|\le |B_j^n|^k\). The functional hypothesis is \(\prod_i f_i(x_i)\le\rho(S_j(x_1,\ldots,x_k))\) for decreasing \(\rho:\mathbb R\to[0,\infty]\), and the conjectured bound is \(\prod_i\int f_i\le(\int \rho(N\|x\|_j^j)^{1/k}\,dx)^k\).

**Priority.** The universal geometric conjecture was already refuted by [MattGaiser, Left to Solve, merged 2 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/137597). Its [Lean-checked witness](https://lefttosolve.com/p/arxiv-2203.14815) takes \((n,j,k)=(2,3,4)\) and four explicit rational centrally symmetric polygons; together with the original geometric/functional relation this also gives a negative functional instance. The result below is a uniform strengthening, not a new first refutation: it covers every odd intermediate index in every dimension \(n\ge2\), identical inputs, a stronger gauge condition and a dimension-exponential gap, with a smooth strictly decreasing comparison function.

**Theorem.** For every odd \(3\le j<k\) and every \(n\ge2\), both conjectures are false, even with all inputs identical. In fact there are origin-symmetric convex bodies \(K\supsetneq B_j^n\), arbitrarily Hausdorff-close to \(B_j^n\), satisfying the stronger bound
\[
 E_j(x_1,\ldots,x_k)\ \le\ \frac1k\sum_{i=1}^{k}p_K(x_i)^j \qquad(x_i\in\mathbb R^n),                      \tag{1}
\]
where \(p_K\) is the gauge of \(K\). For fixed \((j,k)\), a constant \(\varepsilon>0\) independent of dimension can be chosen so that the volume ratio is at least \(\tfrac12(1+\varepsilon)^n\) for all sufficiently large \(n\). The convex bodies witnessing the strict volume violation may also be chosen smooth with everywhere positive curvature. The functional violation uses positive, log-concave even functions and the single smooth strictly decreasing choice \(\rho(t)=e^{-t/N}\).

## 1. A strict scalar equality condition

For \(r\in\mathbb R^k\) write
\[
 D(r)=k^{-1}\sum_i |r_i|^j-N^{-1}\sum_{|T|=j}\prod_{i\in T}r_i .
\]
Then \(D\ge0\): bound each product by its absolute value and use \(\prod_{i\in T}|r_i|\le j^{-1}\sum_{i\in T}|r_i|^j\), then average. If \(r\ne0\) and equality holds, all coordinate magnitudes agree, because each pair occurs in some \(j\)-subset. Thus every magnitude is positive and every \(j\)-subset sign product is \(+1\). Comparing two subsets differing by one index shows that all signs agree (their common \(j-1\) indices exist because \(j<k\)). Since \(j\) is odd, this common sign is \(+\). Conversely, the positive constant tuple has equality.

Consequently, by compactness, there is \(c>0\) depending only on \(j,k\) such that, if any coordinate of \(r\) is nonpositive,
\[
 D(r)\ge c\,k^{-1}\sum_i|r_i|^j.                                                    \tag{2}
\]
Indeed minimize on \(k^{-1}\sum |r_i|^j=1\) and use homogeneity, including at the zero vector. There is also \(\eta>0\) depending only on \(j,k\) such that \(N^{-1}\sum_{|T|=j}\prod_{i\in T}a_i\le1-\eta\) whenever the \(a_i\ge0\) satisfy \(k^{-1}\sum a_i^j=1\) and some \(a_i^j\le1/2\). This is the same compactness argument: equality requires all \(a_i=1\).

## 2. Simultaneous outward perturbation in every dimension

Let \(B=B_j^n\), and let \(A\subset\partial B\) consist of all \(v\) with both \(\sum_{\ell:v(\ell)>0}|v(\ell)|^j\ge1/4\) and \(\sum_{\ell:v(\ell)<0}|v(\ell)|^j\ge1/4\). It is compact, invariant under \(v\mapsto-v\), and has nonempty relative interior for \(n\ge2\) by choosing two opposite-sign coordinates with equal magnitude. Choose \(\varepsilon>0\) with
\[
 (1+\varepsilon)^j-1<\min\{\eta,c/(8k)\}.
\]
Define \(K=\operatorname{conv}(B\cup(1+\varepsilon)A)\), which lies between \(B\) and \((1+\varepsilon)B\).

We prove \(E_j(a_1y_1,\ldots,a_ky_k)\le k^{-1}\sum_i a_i^j\) for every \(y_i\in K\) and \(a_i\ge0\). By homogeneity normalize \(k^{-1}\sum_i a_i^j=1\) if the weights are not all zero. With the \(a_i\) fixed, \(E_j\) is affine in each \(y_i\) separately, so only \(y_i\in B\cup(1+\varepsilon)A\) need be checked. Write \(y_i=s_iv_i\) with \(v_i\in B\), \(s_i=1\) or \(1+\varepsilon\), and \(v_i\in A\) on every enlarged slot. Without enlarged slots, summing \(D\ge0\) over coordinates gives the desired bound.

Otherwise take an enlarged slot \(i_0\). Before multiplying by the \(s_i\), if \(a_{i_0}^j\le1/2\) then Hölder bounds each signed \(T\)-summand in the vector expression by \(\prod_{i\in T}a_i\), giving \(E_j(a_i v_i)\le1-\eta\). If \(a_{i_0}^j>1/2\), apply (2) to \(r=(a_i v_i(\ell))_i\) at each coordinate where \(v_{i_0}(\ell)<0\), and \(D\ge0\) elsewhere. The total deficit from \(k^{-1}\sum_i a_i^j\|v_i\|_j^j\le1\) is at least \((c/k)a_{i_0}^j/4>c/(8k)\). Finally, multiplying by the \(s_i\) changes each \(T\)-summand by at most \(((1+\varepsilon)^j-1)\prod_{i\in T}a_i\) in absolute value, again by Hölder. Their normalized average is at most \((1+\varepsilon)^j-1\) by AM–GM. Hence no enlarged tuple exceeds 1. Set \(a_i=p_K(x_i)\), with \(y_i=x_i/a_i\) if \(a_i>0\) and \(y_i=0\) otherwise. This proves (1).

The enlargement gains positive volume, since a relatively open set of rays in \(A\) reaches radius \(1+\varepsilon\). More precisely, if \(\mu_n\) is the cone probability on \(\partial B\) (normalized volume of rays inside \(B\)), then
\[
 |K|/|B|\ge1+\big((1+\varepsilon)^n-1\big)\mu_n(A).
\]
For iid coordinates \(Z_\ell\) of density proportional to \(e^{-|s|^j}\), the direction \(Z/\|Z\|_j\) has law \(\mu_n\), since a density depending only on the norm preserves the cone distribution. By the law of large numbers the fraction of total \(\sum_\ell |Z_\ell|^j\) contributed by each sign tends to \(1/2\). Thus \(\mu_n(A)\to1\), and the asserted exponential lower bound follows. Taking smaller positive \(\varepsilon\) proves arbitrary Hausdorff proximity for each \(n\).

If desired, approximate \(K\) from inside in Hausdorff metric by origin-symmetric \(C^\infty_+\) bodies \(K'\) (smooth its support by rotational convolution, add a small ball, and use a homothety tending to the identity to fit inside \(K\)). The homothety is possible since \(K\) has positive inradius and the approximant converges uniformly in support. Polarity is hereditary, and (1) is hereditary as \(p_{K'}\ge p_K\). Continuity of volume keeps \(|K'|>|B|\).

## 3. Smooth positive comparison function, and prior boundary

Take all \(f_i(x)=e^{-p_K(x)^j/k}\), which are even, integrable, positive and log-concave. By (1), their product is at most \(e^{-E_j(x_1,\ldots,x_k)}=\rho(S_j(x_1,\ldots,x_k))\) for \(\rho(t)=e^{-t/N}\). By layer cake and homogeneity of \(p_K\), the ratio \(\int e^{-p_K(x)^j/k}\,dx/\int e^{-\|x\|_j^j/k}\,dx\) is \(|K|/|B|>1\). This is precisely the strict opposite of the proposed functional bound. If smooth input functions are desired, convolve the convex exponent \(p_K^j/k\) with a smooth compactly supported even probability mollifier. Jensen enlarges the exponent, preserving the pointwise hypothesis; convergence and domination preserve the strict integral inequality for sufficiently small mollifier scale.

The original Theorems 1.6–1.7 settle \(j=k\) in the affirmative in the full symmetric class, and every \(j\) in the unconditional class; Lemma/Corollary 2.3–2.4 treat absolute-coordinate variants positively. These statements are not contradicted. For \(j=2\), the different [Chen–Li–Xi–Xu theorem](https://arxiv.org/abs/2606.30579) proves the symmetric case. In the present argument \(j=k\) invalidates the one-index comparison of signs, and if \(j\) is even the diagonal equal slot can have either sign in each coordinate: no negative-mass gap is available. We make no claim for even \(4\le j<k\). In dimension one, every origin-symmetric convex body is unconditional, so \(n\ge2\) is necessary. The authors' explicit correction removes \(j=1\), not the odd intermediate indices; we found no previous all-odd strengthening of the single certified case cited above.
