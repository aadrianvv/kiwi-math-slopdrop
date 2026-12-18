# Sharp hitting-content tails and the large-content shape of planar Poisson line cells

**Scope and primary prior.** This is a companion to *Sharp sidedness and limit shape for anisotropic Poisson line cells*. Bonnet–Calka–Reitzner, [Adv. Math. 324 (2018), p. 206, Thm. 1.4](https://arxiv.org/pdf/1608.07979#page=4), give two-sided bounds \(\exp(-s+c_\pm s^{1/3})\) for the typical planar cell, where \(s\) is their intensity times \(\Phi\)-content. They discuss the open associated limit shape for genuinely spread directions on the same page; their Thm. 1.6 covers a different, finite-direction case. Hug–Schneider, [*Poisson Hyperplane Tessellations* (2024), Ch. 12](https://doi.org/10.1007/978-3-031-54104-9_12), §12.4, last discussion before Theorem 12.4.5, explicitly says the large-hitting-functional shape is not clear and gives the finite-support distinction. We prove the exact tails and the deterministic normalized shape for both typical and zero cells in the plane with strictly positive \(C^1\) directional density. For isotropic lines this is the **perimeter** regime, not the distinct large-area or large-inradius regime.

## The theorem

Use the definitions of \(T,M,\xi,K_*,\mathcal H\) of the sidedness manuscript: \(a\) is the \(\pi\)-periodic density in the unoriented coordinates \([0,\pi)\times\mathbb R\), \(b=(1+\partial_\theta^2)^{-1}a>0\), \(q=\sqrt{a/b}\), \(T=\int_0^{2\pi}q\), \(M=\int_0^{2\pi}q(v/b)(v/b)^\top/T\), and \(\mathcal H\) is the mean number of lines hitting the given body (the unnormalized hitting functional). Also \(K_*\) has surface area measure \(q/(Tb)\,d\theta\) and \(\mathcal H(K_*)=1\). Set
\[
 C_*=\frac{2}{3\pi\xi\sqrt{\det M}},\quad
 B_*=\frac{C_*T}{4\sqrt{3\pi}},\quad
 a_s=(T^2s/4)^{1/3}.
\]
Then
\[
 \begin{split}
 P(\mathcal H(Z)>s)&\sim B_* s^{-5/2}e^{-s+3a_s},\\
 P(\mathcal H(Z_0)>s)&\sim \xi |K_*| B_* s^{-1/2}e^{-s+3a_s}.
 \end{split} \tag{1}
\]
For either cell \(V\in\{Z,Z_0\}\), given \(\mathcal H(V)>s\), the joint limit of
\[
 \left(\frac{N(V)-a_s}{\sqrt{a_s/3}},\ \mathcal H(V)-s,\ 
      \frac{V-\operatorname{st}(V)}{\mathcal H(V)}\right)
 \tag{2}
\]
is an independent standard normal and rate-one exponential, together with the deterministic shape \(K_*\).

For \(a\equiv\lambda\), \(s=\lambda\) times perimeter threshold, \(a_s=(\pi^2s)^{1/3}\). The two prefactors \(B_*\) and \(\xi|K_*|B_*\) in (1) are respectively \(2/(3\sqrt3\,\pi^{3/2})\) and \(1/(6\sqrt3\,\pi^{3/2})\).

## Proof

The companion showed \(p_n=P(N(Z)=n)\sim C_*T^{2n}/[n(2n)!]\) and \(p_n^0=P(N(Z_0)=n)\sim \xi|K_*|n^2p_n\). At fixed \(n\), the respective size laws are Gamma(shape \(n-2\), rate 1) and Gamma(shape \(n\), rate 1), independent of normalized shape. This gamma decomposition is the classical complementary theorem, obtained for the typical cell by [Bonnet–Calka–Reitzner, Thm. 2.2](https://arxiv.org/pdf/1608.07979#page=10) and explained for both cells by [Hug–Schneider, Ch. 13](https://doi.org/10.1007/978-3-031-54104-9_13); in the companion it is also immediate from the closing cone and area bias. We now sharpen the method of multiplying the gamma law by the sidedness probabilities used in BCR §5.2.

For integer shape \(k\), the size tail is \(e^{-s}\sum_{j=0}^{k-1}s^j/j!\). If \(n\le s/2\), it is between its top summand and twice that summand, for both choices of \(k\). Uniformly for \(n=O(a_s)\), the ratio to the top summand tends to 1. The summed contribution of \(n>s/2\), even using only the bound 1 on their size tails, is \(O(e^{-c s\log s})\) by the sidedness equivalents and the factorial. Put \(a=a_s\). Using Stirling, the typical cell's \(n\)-th summand divided by \(e^{-s}\) is, uniformly for \(n=a+O(a^{3/5})\),
\[
 p_n\frac{s^{n-3}}{(n-3)!}(1+o(1))
   =\frac{C_*}{2\pi\sqrt2}\,s^{-3} n\,
       \exp\{\psi_a(n)\}(1+o(1)),\qquad
 \psi_a(n)=3n(1+\log(a/n)).
\]
Indeed \(n(n-1)(n-2)/n=(n-1)(n-2)\) comes from replacing \((n-3)!\) with \(n!\), and \((2n)!n!\sim2\pi\sqrt2\,n\,4^nn^{3n}e^{-3n}\). The analogous zero-cell top summand divided by this typical one is
\[
 \frac{p_n^0}{p_n}\frac{s^2}{(n-1)(n-2)}
       \sim \xi|K_*|s^2
\]
uniformly on the same central window.

To localize, for \(3\le n\le s/2\) both summands after removing \(e^{-s}\) have upper bounds \(Cs^B\exp\{\psi_a(n)\}\) with some fixed \(B\): use the preceding factor-2 bound, the sidedness bounds with a constant enlarged to cover small \(n\), and Stirling inequalities. On \([a/2,2a]\), the difference \(3a-\psi_a(n)\) is at least \(c(n-a)^2/a\), and outside that interval at least \(ca\) by monotonicity on each side. Thus \(|n-a|>a^{3/5}\) contributes negligibly. On the central window,
\[
 \psi_a(n)=3a-\frac{3(n-a)^2}{2a}+O(a^{-1/5}).
\]
Gaussian Riemann sums give factor \(\sqrt{2\pi a/3}\) upon summation, together with \(n\sim a\) in the prefactor. Thus the coefficient for the typical cell is \(C_*a^{3/2}s^{-3}/(2\sqrt{3\pi})=B_*s^{-5/2}\); multiplication by \(\xi|K_*|s^2\) gives the zero cell. This proves (1). Truncating the same Riemann sums at \(n\le a_s+x\sqrt{a_s/3}\) gives the normal law in (2). Replacing \(s\) by \(s+y\) for fixed \(y\ge0\) changes that normal cutoff by \(o(1)\) in standardized coordinates and gives a tail ratio \(e^{-y}\) from (1); hence the overshoot and normal limit are independent. The shape limit follows because \(N\to\infty\) under this conditioning and, at each \(N=n\), size is independent of normalized shape and the companion already proves the latter converges in probability. This includes both cell laws.

**Why this can differ from the large-area limit.** For the zero cell, [Hug–Reitzner–Schneider (2004), Theorem 1 and the Blaschke-body definition](https://projecteuclid.org/journals/annals-of-probability/volume-32/issue-1B/The-limit-shape-of-the-zero-cell-in-a-stationary/10.1214/aop/1079021474.pdf#page=4) give the known volume-conditioned shape with area measure proportional to \(a\,d\theta\), i.e. planar support function proportional to \(b\). The two shapes are homothetic exactly when \(a b^3\) is constant, equivalently when that Blaschke body is an ellipse. To see the equivalence, \(b''+b=C b^{-3}\) has unique positive solutions for its initial data, and \(b(\theta)=\sqrt{u(\theta)^\top Q u(\theta)}\) solves it for \(\det Q=C\). Choose the positive definite \(Q\) with \(Q_{11}=b(0)^2\), \(Q_{12}=b(0)b'(0)\), and \(Q_{22}=(C+Q_{12}^2)/Q_{11}\) to match the initial values. Conversely this support function always satisfies \(b''+b=(\det Q)b^{-3}\). Thus large content and large area need not select the same shape.

**Related work checked.** Calka's 2003 fixed-sidedness integrals and the 1971 complementary theorem are antecedents, not sharp equivalents. Chenavier–Hemsley [2016](https://doi.org/10.1017/apr.2016.14) treat spatial order statistics for the inradius. Kanel-Belov–Golafshan–Malev–Yavich [2024, DOI 10.1134/S1064562424701801](https://www.mathnet.ru/php/archive.phtml?jrnid=danma&option_lang=eng&paperid=495&wshow=paper) study unconditional perimeter/area distribution through kinetic and Laplace equations; the [Russian original, pp. 71–78, Theorems 1–3 and equations (9)–(14)](https://danmathras.ru/index.php?attachment_id=46572&dispatch=attachments.getfile#page=1) gives kinetic and Laplace distribution formulas, not equivalents (1), conditional facet-count/overshoot laws (2), or a shape limit. [Miles (1995)](https://doi.org/10.1017/S0001867800026938) gives earlier heuristics for the large-perimeter regime. No claim is made to be first to express the unconditional perimeter distribution. Equations (1)–(2) and the hitting-conditioned shape are the precise claims.
