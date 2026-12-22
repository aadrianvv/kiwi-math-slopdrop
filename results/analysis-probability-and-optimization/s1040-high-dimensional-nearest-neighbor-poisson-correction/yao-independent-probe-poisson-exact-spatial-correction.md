# The exact independent-probe Poisson correction in a high-dimensional Voronoi cell

19 December 2026. Companion to [the same-process nearest-neighbour correction](PROOF.md), not a separate problem. Independent check requested.

Insert a nucleus at zero in a unit-intensity Poisson process in \(\mathbb R^d\). Independently sample probe points of a fixed intensity \(\rho>0\) and retain those in the nucleus's Voronoi cell. Write \(\Xi_{\rho,d}\) for the retained process in radial-volume and angular marks \(\mathbf x=(s,u)\), \(s=\kappa_d|x|^d\). Put \(\mu(ds,du)=e^{-s}ds\,\sigma_{d-1}(du)\), and let \(\mathsf P_{\rho,d}\) be the Poisson law with intensity \(\rho\mu\). For the underlying spatial location \(x\) of each mark define \(D_x=B(x,|x|)\), and put
\[
 I(\mathbf x,\mathbf y)=|D_x\cap D_y|,\qquad
 v_d=\iint I\,d\mu^2,\qquad
 A_d(\mathbf x)=\rho\int I(\mathbf x,\mathbf y)\,d\mu(\mathbf y).
\]
On a finite configuration let
\[
 H_{\rho,d}(\eta)=\sum_{\{\mathbf x,\mathbf y\}\subset\eta}I(\mathbf x,\mathbf y)
         -\sum_{\mathbf x\in\eta}A_d(\mathbf x)+\rho^2 v_d/2.
\tag{1}
\]
Then the full spatial law has the signed total variation expansion
\[
 {\cal L}(\Xi_{\rho,d})=(1+H_{\rho,d})\,\mathsf P_{\rho,d}
                                    +o_{\rm var}(v_d),\qquad
 v_d\sim \frac{3\sqrt{6\pi}}{16\sqrt d}\left(\frac4{3\sqrt3}\right)^d .
\tag{2}
\]
In particular, with \(\pi_{\rho,j}=e^{-\rho}\rho^j/j!\),
\[
 \mathbb P(|\Xi_{\rho,d}|=j)=\pi_{\rho,j}
         +\tfrac12 v_d \pi_{\rho,j}\big[(j-\rho)^2-j\big]
         +o_{\ell^1}(v_d).
\tag{3}
\]
Consequently the count TV distance is asymptotic to
\(\tfrac14 v_d\,\mathbb E|(\mathcal N_\rho-\rho)^2-\mathcal N_\rho|\),
\(\mathcal N_\rho\sim\operatorname{Po}(\rho)\). The full spatial TV distance is asymptotic to
\[
 \frac{v_d}{2}\left[
    \frac{\rho^2}{2}
    +\mathbb E\left|\frac{\rho^2}{2}-
                   \frac{\rho}{\Gamma(3/2)}\sum_{s\in\Pi_\rho}\sqrt{s}\right|
                \right],
\tag{4}
\]
where \(\Pi_\rho\) is Poisson on \((0,\infty)\) with intensity \(\rho e^{-s}ds\). The radial marginal has the fixed signed correction obtained in (1) by replacing \(I/v_d\) by \(\sqrt{st}/\Gamma(3/2)^2\).

**Exact prior and scope.** [Yao (2014), Theorem 1](https://staff.stat.sinica.edu.tw/yao/file/1-s2.0-S0167715214001904-main.pdf#page=2) proves the sharp **order** of the count TV distance in precisely this independent-probe model. The scalar variance prefactor and two-radius cap asymptotics used here are also already in [the high-dimensional Voronoi-volume companion, equations (6)–(7)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/alishahi-sharifitabar-yao-voronoi-volume-functional-clt.md). What is new here is the signed full spatial law, the exact TV constants and radial correction. The preceding one-process proof has the opposite sign and a strictly larger scale, from direct pair exclusion. The probe intensity \(\rho\) here is fixed as \(d\to\infty\).

## 1. Factorial density and the pair-overlap correction

Mecke for the probes, then independent Poisson void for the other nuclei, gives the factorial density relative to \((\rho\mu)^k\)
\[
                 m_k=\exp\left(\sum_i s_i-\left|\bigcup_i D_i\right|\right).
\]
There is no exclusion between probes. Write \(U=\sum_i s_i-|\bigcup_i D_i|\), \(P=\sum_{i<j}|D_i\cap D_j|\), and \(Q=\sum_{i<j<l}|D_i\cap D_j\cap D_l|\). Union inclusion–exclusion gives \(0\le P-U\le Q\); hence
\[
                        |e^U-1-P|\le Q+\tfrac12P^2e^P.
\tag{5}
\]
Control this initially on angular arrays with every dot product \(\le9/10\). The common-radius midpoint-ball inequality of the same-process proof gives \(P\le (k-1)(19/20)^{d/2}\sum_i s_i\) there. Thus the exponential in (5), combined with \(e^{-\sum_i s_i}\), is bounded by the exponential density factor of rate \(z=1-(k-1)(19/20)^{d/2}\). Uniformly for \(k\le d\), the changes of variable in all \(s_i\) (and the at most second-degree volume factors) cost at most \(z^{-k-2}=1+o(1)\).

The angular mean of the square of a pair overlap is bounded by
\[
 C\sqrt d\,(27/64)^{d/2}\max(s_i,s_j)^2.
\]
Indeed its squared midpoint-ball fraction is at most \(((1+q)/2)^d\), and multiplying by the dot-product density gives the base \(\sup_{-1\le q\le1}(1-q^2)((1+q)/2)^2=27/64\). Mixed products of overlaps are bounded by Cauchy–Schwarz after integrating with the exponential radial weights.

For a triple, enlarge all radii to the largest along their rays (the tangent balls are nested along a fixed ray). The intersection is contained in the tangent ball with center the mean of the three enlarged centers, by averaging their three quadratic membership inequalities. Its fraction of the largest volume is at most \((\mathbf1^{\mathsf T}G\mathbf1/9)^{d/2}\), where \(G\) is the Gram matrix of the three unit directions. Their off-diagonal entries have density proportional to \((\det G)^{(d-4)/2}\) on \(G>0\), with normalizer \(O(d^{3/2})\). For example take the first dot product \(a\), of density \(c_d(1-a^2)^{(d-3)/2}\), and then the first two orthogonal coordinates \((x,y)\) of the third point, of density \((d-2)(1-x^2-y^2)^{(d-4)/2}/(2\pi)\). Switching from \(y\) to the second–third dot product divides by \(\sqrt{1-a^2}\), giving the determinant density. To maximize \(\det G\,(\mathbf1^{\mathsf T}G\mathbf1/9)\), symmetrize by permuting the three indices: the logarithm is concave, so its maximum is attained in the equal-correlation class. At common correlation \(q\) it is \((1-q)^2(1+2q)^2/3\), maximized at \(q=1/4\) with value \(27/64\). The additional powers beyond exponent \((d-4)/2\) are bounded by 1. The angular mean of a triple overlap is therefore at most \(C d^{3/2}(27/64)^{d/2}\max_i s_i\).

On exceptional arrays the angular probability is at most \(C k^2\sqrt d(19/100)^{d/2}\) by the spherical cap bound. Directly integrating \(m_ke^{-\sum s_i}\) over radii costs at most \(\int e^{-\max_i s_i}\prod ds_i=k!\); integrating \(1+P\) there costs \(O(1+k^2)\), since every intersection is at most the larger of its volumes. Combining both angular regions gives the uniform bound
\[
 \|m_k-1-P\|_{L^1(\mu^k)}
 \le C\big[
   (1+k^4)d^{3/2}(27/64)^{d/2}
   +(1+k^2)(k!+1+k^2)\sqrt d(19/100)^{d/2}
       \big]\qquad(k\le d).
\tag{6}
\]
Moreover \(\int m_k d\mu^k\le 1+o(1)+Ck^2 k!\sqrt d(19/100)^{d/2}\) for \(k\le d\), by the same good-array union bound and exceptional-array bound, not by using (6) to approximate large moments.

## 2. Janossy inversion at an admissible truncation

Apply the same measured Bonferroni inversion as in §2 of the same-process proof, now with cutoff \(K=\lfloor d/\log d\rfloor\) and reference intensity \(\rho\mu\). Its summed remainder is bounded by \(2^K \rho^K\int m_Kd\mu^K/K!\). The first term is \(\exp(-d+o(d))\); in the exceptional term the \(K!\) cancels and the factor \((2\rho)^K\) is only subexponential in \(d\). The actual count tail is bounded by \(\rho^K\int m_Kd\mu^K/K!\) as well. In the truncated substituted series the \(L^1\) errors (6) sum with weights \((2\rho)^k/k!\). For the first term this has a finite total polynomial moment, and for the second it is at most polynomial in \(K,d\) times \((1+2\rho)^K(19/100)^{d/2}\). Both are \(o(v_d)\); their exponential bases are strictly smaller than \(4/(3\sqrt3)\). The substituted \(1+P\) infinite series can be restored at \(o(v_d)\), since its integrated moments under \(\mu^k\) are \(1+\binom k2 v_d\) and the weights have factorial tails. The signed target's own count tail is also \(o(v_d)\) by this same bound or by (1).

Summing the corrected infinite Janossy series gives \(e^{-\rho}(1+H_{\rho,d})\) relative to \((\rho\mu)^\ell/\ell!\). Indeed a pair of existing marks has coefficient \(e^{-\rho}\), a single extra mark contributes a negative intensity integral, and two extra marks contribute their positive integrated pair kernel divided by 2. This proves (2)'s signed law. Given count \(j\) under \(\mathsf P_{\rho,d}\), positions are iid \(\mu\), and the conditional mean of (1) is \(v_d[\binom j2-\rho j+\rho^2/2]\). This proves (3) and its TV consequence.

## 3. Exact scale, radial projection, and spatial distance

Let \(h_{d,s}(z)\) denote the directional fraction of tangent balls of volume \(s\) containing \(z\). By Fubini, the direction-averaged \(I\) at radial marks \(s,t\) is \(\int h_{d,s}h_{d,t}\,dz\). Equations (6)–(7) of the [Voronoi-volume companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/alishahi-sharifitabar-yao-voronoi-volume-functional-clt.md#2-a-single-cap-saddle-for-the-linear-projection) show that \(J_d=\int h_{d,1}^2\sim3\sqrt6(4/(3\sqrt3))^d/(4\sqrt{\pi d})\), and \(\|h_{d,s}-\sqrt{s}h_{d,1}\|_2=o(\sqrt{J_d})\) for every fixed \(s>0\), with \(\|h_{d,s}\|_2^2=s J_d\) exactly. Thus the angular mean of \(I/J_d\) tends to \(\sqrt{st}\), with dominating bound \(\sqrt{st}\) by Cauchy–Schwarz. This gives \(v_d\sim \Gamma(3/2)^2 J_d\) and convergence of the angular mean of \(I/v_d\) in \(L^1(e^{-s-t}dsdt)\) to the stated fixed radial kernel. Conditional on the radii, the comparison angles are iid uniform, so averaging (1) gives the radial assertion in signed total variation as well.

To compute the absolute correction for the full positions, evaluate (1) under \(\mathsf P_{\rho,d}\). Write \(L=\sum I\), \(A=\sum A_d\), and \(\delta=\rho^2v_d/2=EL\). Under these laws \(L/v_d\to0\) in probability: there are only a Poisson(\(\rho\)) number of marks with iid exponential radial volumes, their maximum can be bounded with arbitrarily high probability, and for a fixed number of marks all their dot products are \(\le1/10\) with probability tending to one. On that set a pair overlap is bounded by the common-radius midpoint estimate with base \(\sqrt{11/20}<4/(3\sqrt3)\). On the other hand \(A/v_d\) converges in \(L^1\) in the fixed comparison radial law to \((\rho/\Gamma(3/2))\sum_{s\in\Pi_\rho}\sqrt{s}\), by the \(L^1\) row-kernel convergence and Campbell. In particular \((\delta-A)/v_d\) is uniformly integrable. The elementary discrepancy between \(|L+\delta-A|\) and \(L+|\delta-A|\) is bounded by \(2\min(L,|\delta-A|)\); after rescaling its expectation tends to zero by probability convergence of the first factor and uniform integrability of the second. Since \(EL/v_d=\rho^2/2\), this proves (4) from (2). All constants compare the laws on the same spatial mark space in each dimension.
