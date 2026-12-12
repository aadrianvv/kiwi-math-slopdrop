# The other two cases of Kabluchko and Seidel's pairing conjecture

In the notation of [Kabluchko and Seidel, §4](https://arxiv.org/abs/1807.02140v1), let $z$ run over the roots, with multiplicity, and let $c(z)$ be a nearest critical point with measurable tie breaking. Set $R(z)=1/[n(z-c(z))]$, assigning any value at a multiple root.

## Characteristic polynomials

For $n\times n$ matrices with independent identically distributed centered entries of variance one and finite moments of all orders, either real, or complex with independent symmetric components each of variance $1/2$, let the roots be the eigenvalues after dividing the matrix by $\sqrt n$. Then
$$
 \frac1n\sum_z\delta_{(z,R(z))}\longrightarrow\mathcal L(U,\bar U)
$$
weakly in probability for $U$ uniform on the unit disk, giving the characteristic-polynomial case of Conjecture 4.1 under these assumptions.

We use two known inputs. The circular law gives weak convergence in probability of the empirical roots to the uniform disk. At any fixed nonreal interior center $u$, smooth compactly supported tests of the first and second factorial moment measures in coordinates $\sqrt n(z-u)$ converge to those of the complex Ginibre process by [Maltsev and Osman, Theorem 2.2, (2.18)](https://arxiv.org/abs/2310.11429v5) or [Osman, Theorem 2.2, (2.15)](https://arxiv.org/abs/2402.04071v3) and conjugation in the real case. The limiting intensities are $1/\pi$ and $(1-e^{-|x-y|^2})/\pi^2$. For real matrices the complex bulk here is away from the real axis. We use tests on the whole microscopic window, including both sides of the center.

For $0<\epsilon<1$ call a root bad if another index lies within $\epsilon/\sqrt n$. The expected fraction of bad roots tends to zero as $n\to\infty$ followed by $\epsilon\downarrow0$. To see this, one may take any sequence $\epsilon=\epsilon_n\downarrow0$ and use a diagonal argument. Write $a_n(u)$ for the expected root count in $|z-u|<1/\sqrt n$. At almost every $u$ in the unit disk, $a_n(u)\to1$ by smooth approximation. Its integral against uniform disk probability is at most one by the area of each window, hence convergence holds in $L^1$ by truncating at one. Write $b_n(u)$ for the expected bad root count in the same window. For fixed nonreal $u$ in the interior, $b_n(u)\to0$ by bounding with the expected number of ordered distinct-index pairs in the scaled disk of radius two at distance at most any fixed $\eta>0$, then sending $\eta$ to zero using smooth majorants and the second intensity. As $b_n\le a_n$, its integral tends to zero. This integral counts each bad root at distance at least $1/\sqrt n$ inside the disk with weight exactly $1/n$ in expectation. Remaining roots have negligible expected fraction by the circular law.

For fixed $K$ and a uniformly sampled root $Z$, we now have, in probability,
$$
 \sup_{|t|\le K}\left|\frac1n\sum_{z\ne Z}\frac1{Z+t/n-z}-\bar Z\right|\to0,
$$
omitting the selected index and taking the supremum to be infinite if there is a pole. Fix $\epsilon$ and restrict to good centers $Z$. For every root $z$, good or bad, the number of good centers at distance in $(s/2,s]$ from it is $O(ns^2/\epsilon^2)$ for $s\ge\epsilon/\sqrt n$ by packing. Smaller shells are empty. For large $n$ the shift by $t/n$ reduces these distances by at most a factor two. Summing over dyadic shells up to $r$, we obtain
$$
 \frac1n\sum_{\text{good } Z}\frac1n
 \sum_{0<|z-Z|\le r}\sup_{|t|\le K}|Z+t/n-z|^{-1}
 \le C r/\epsilon^2.
$$
The remaining smoothly truncated kernel converges by the circular law uniformly in the center on compact sets by a finite net, and shifting by $t/n$ changes that kernel by $o(1)$. The limiting disk Cauchy transform is $\bar Z$ for $|Z|\le1$ by angular integration and the smooth cutoff costs $O(r)$ there. The probability of $|Z|>1$ tends to zero. Markov's inequality, sending $r$ and then $\epsilon$ to zero after $n\to\infty$, proves the claim.

On $|Z|>2/K$ the critical equation in this disk is one plus $t$ times the displayed sum including its $1/n$ factor equal to zero. By Rouché comparison with $1+t\bar Z$ there is exactly one solution, necessarily the nearest critical point. Its negative reciprocal equals the displayed normalized sum there. Increasing $K$ gives $R(Z)-\bar Z\to0$ in probability. Markov's inequality and the circular law give the asserted empirical convergence.

## Independent uniform roots

Here Conjectures 4.1 and 4.2 are immediate consequences of [O'Rourke and Williams, Theorem 2.9](https://arxiv.org/abs/1810.06781v1), and we make no novelty claim for this case. Condition on the first two roots at distinct nonzero interior points. The theorem with two prescribed roots and sample size parameter $n-1$ applies, with disk Cauchy transform $\bar z$ and density $1/\pi$. Its unique critical points in the indicated disks are nearest, and (10) gives independent standard circular Gaussian limits for
$$
 |z|^2\sqrt{n/\log n}\left(n(z-c(z))-1/\bar z\right)
$$
at these points, since the sign and unit phases preserve the limits. Integration over the first two roots gives joint convergence to independent marked copies. By exchangeability the variance of each bounded continuous empirical test integral tends to zero, proving Conjecture 4.2 and also 4.1 by continuous mapping.
