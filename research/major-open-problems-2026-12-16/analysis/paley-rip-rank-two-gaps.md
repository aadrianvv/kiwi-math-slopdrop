# Paley near-isometry beyond the square-root scale on rank-two progressions

Independently proof-checked research note, 17 December 2026. Structured supports only. Patch margin: \(\epsilon\) fixed, \(p\to\infty\).

**Theorem.** For primes \(p\equiv1\bmod4\), let \(\Phi_p\) be the standard Paley equiangular tight frame with columns indexed by \(\mathbb F_p\cup\{\infty\}\), unit diagonal and finite Gram off-diagonal entries \(p^{-1/2}\chi(x-y)\), where \(\chi\) is the Legendre symbol. Let \(P=\{b+a_1i_1+a_2i_2:0\le i_j<H_j\}\) be any proper rank-at-most-two generalized arithmetic progression in \(\mathbb F_p\); proper means the displayed coordinate map is injective. For \(0<\epsilon<1/52\) and \(|P|\le p^{27/52-\epsilon}\), every \(S\subset P\cup\{\infty\}\) satisfies
\[
 \|\Phi_{p,S}^*\Phi_{p,S}-I\|\ll_\epsilon p^{-\epsilon/2}.
\]
The strides need not be small or commensurate over the integers and \(P-P\) need not itself be proper. This does not treat arbitrary supports at any scale above \(\sqrt p\).

## 1. Uniform twisted box estimate
Write \(e(u)=\exp(2\pi i u)\). Let \(I=\prod_{j=1}^2\{0,\ldots,H_j-1\}\), with \(A=\{a_0+a\cdot x:x\in I\}\) proper, \(a=|A|\). For every \(\theta\in\mathbb R^2\) and every nontrivial multiplicative character \(\chi\) modulo \(p\), extended by \(\chi(0)=0\), we have
\[
 \left|\sum_{x\in I}\chi(a_0+a_1x_1+a_2x_2)e(\theta_1x_1+\theta_2x_2)\right|
 \ll_\epsilon p^{1/2-\epsilon/2}
 \quad (a\le p^{27/52-\epsilon}).                            \tag{1}
\]
Here and in the argument \(a\cdot x\) abbreviates \(a_1x_1+a_2x_2\), not the dot product with the cardinality \(a\).

For \(a\le p^{9/20}\) use the trivial bound. Otherwise take \(T=\lfloor p^{1/12}\rfloor\), \(\beta=1/52-\epsilon/2\), and \(U=\prod_j\{0,\ldots,\lfloor H_j/(2Tp^\beta)\rfloor\}\) minus the origin. Put \(B=\{a\cdot y:y\in U\}\), \(b_0=|B|\). For sufficiently large \(p\), the coordinate box for \(U\) is a sub-box of \(I\) and the properness of \(I\) implies \(U\to B\) injective with \(0\notin B\). The floor bounds and \(a>p^{9/20}\) imply, with absolute constants,
\[
 b_0\gg \frac a{T^2 p^{2\beta}},\qquad
 b_0\ll \frac a{T p^\beta}<\sqrt p .                         \tag{2}
\]
For the lower bound use \(\lfloor x\rfloor+1\ge x\) and subtract one; the product lower bound grows as a positive power. For the upper bound at least one \(H_j\ge\sqrt a>p^{9/40}\gg Tp^\beta\), so use \(\lfloor H_j/(2Tp^\beta)\rfloor+1\ll H_j/(Tp^\beta)\) on that coordinate; the other factor is at most \(H_{3-j}\).

Translate the coordinate summation box by \(ty\), \(1\le t\le T\). Its symmetric difference with the original box is \(\ll a\sum_j|ty_j|/H_j\ll a p^{-\beta}\). The original sum can therefore be replaced at this error by the average of
\(\sum_{x\in I}\chi(a_0+a\cdot x+t a\cdot y)e(\theta\cdot x+t\theta\cdot y)\).
Multiplicativity, the triangle inequality, and allowing the real phase of each \((x,y)\) to vary arbitrarily give
\[
 |S|\ll a p^{-\beta}+\frac1{b_0T}\sum_{u\in\mathbb F_p}\nu(u)M(u),\qquad
 \nu(u)=\#\{(x,y)\in I\times U:(a_0+a\cdot x)/(a\cdot y)=u\},\quad
 M(u)=\sup_{\omega\in\mathbb R}\Big|\sum_{t=1}^T\chi(u+t)e(t\omega)\Big|.       \tag{3}
\]
In particular no assumption on a Fourier character being a finite-field phase is used.

For each \(u\), the supremum defining \(M(u)\) is at most twice the maximum over a common equally spaced grid of \(C T\) phases. One elementary proof: the degree-\(T\) polynomial with these coefficients is bounded by \(M(u)\max(1,|z|^T)\) by the maximum-modulus principle inside the unit disc and by applying it to its reversed polynomial outside. Cauchy's derivative estimate at each point on the unit circle using radius \(1/T\) bounds the angular derivative by \(2\pi eT M(u)\). Choose \(C\) sufficiently large and compare to the nearest grid point. At each fixed phase, expand the \(2r\)-th moment, sum over \(u\), and use the standard Weil multiplicative-character bound on the rational function \(\prod_{j\le r}(u+t_j)/\prod_{r<j\le 2r}(u+t_j)\), with zero terms omitted as in the actual character product. If a distinct \(t_j\) occurs only once, the rational function is not a power of the order of \(\chi\), so the sum over \(u\) is \(O_r(\sqrt p)\) (deleting the finitely many canceled zeros only changes the \(O_r(1)\) term). The remaining tuples have at most \(r\) distinct values and number \(O_r(T^r)\), and have trivial sum \(\le p\); fixed phase coefficients have modulus one. Thus
\[
 \sum_u M(u)^{2r}\ll_r T\big(T^{2r}\sqrt p+ T^r p\big),\qquad
 T^{-1}\Big(\sum_u M(u)^{12}\Big)^{1/12}\ll p^{1/24+1/144}.                 \tag{4}
\]
These are the usual Burgess moments, with the explicit extra \(T\) paying for the continuum of possible twists.

Hölder with exponents \(r/(r-1),2r,2r\) applied to \(\nu^{1-1/r}\nu^{1/r}M\) gives
\[
 \sum\nu M\le (ab_0)^{1-1/r}(\sum\nu^2)^{1/(2r)}(\sum M^{2r})^{1/(2r)} .
\]
For \(u\ne0\), \(\sum\nu(u)^2\le\sqrt{E_\times(A\setminus\{0\})E_\times(B)}\) by expressing pairs of quotients as ratios between pairs inside each set and using Cauchy–Schwarz. If \(0\in A\), its extra contribution \(b_0^2\le ab_0\) is bounded by \(\sqrt{E_\times(A)E_\times(B)}\) from the diagonal energies, so is harmless. Alsetri–Shao Theorem 1.2 bounds the two energies by \(O((a^2+a^4/p)\log p)\) and \(O((b_0^2+b_0^4/p)\log p)\). Use its monotonicity on the deleted sets; the containing sets are GAPs. With \(r=6\), (2)–(4) now yield
\[
 \frac{|S|}{\sqrt p}\ll \frac a{\sqrt p}p^{-\beta}
  +(\log p)^{1/12} a^{5/6}(1+a^2/p)^{1/24}p^{-7/16+\beta/6}.              \tag{5}
\]
In the first term the exponent is at most \(-\epsilon/2\). For \(a\le \sqrt p\), the exponent of the second, excluding logs, is at most \(-1/48+\beta/6\le -\epsilon\). For \(a=p^{1/2+\gamma}\ge\sqrt p\), it is \(-1/48+(11/12)\gamma+\beta/6\le-\epsilon\), since \(\gamma\le 1/52-\epsilon\). Absorbing the logarithm proves (1).

The [integrated phase-moment companion](paley-rip-rank-two-phase-moment.md) improves the cutoff to \(p^{34/65-\epsilon}\) on the same structured supports.

## 2. Toeplitz application
Identify the finite frame columns in \(P\) with the integer box \(I\). The Gram error restricted to \(P\) is a corner of convolution on \(\ell^2(\mathbb Z^2)\) with finite kernel
\[
 k(d)=p^{-1/2}\chi(a_1d_1+a_2d_2)\,1_{\{|d_j|\le H_j-1,\ j=1,2\}} .
\]
Here \(\chi(0)=0\), which removes the diagonal. The convolution norm is the supremum absolute value of its Fourier multiplier over \(\mathbb R^2/\mathbb Z^2\) by Plancherel, hence bounds every principal subframe. The difference box splits into at most four boxes by splitting each interval into \([-(H_j-1),-1]\) and \([0,H_j-1]\), ignoring empties. Each small box has lengths at most \(H_j\), so is proper under the same strides by translation into \(I\), even if distinct boxes overlap after evaluation modulo the prime. Apply (1) separately to each. Restoring \(\infty\) adds a Hermitian off-diagonal arrow matrix of norm \(\sqrt{|S\setminus\{\infty\}|/p}\), negligible. The same proof allows a fixed finite union of translates of \(P\): partition the finite indices disjointly by translate; every cross-block Gram error is a rectangular corner of a convolution with an extra fixed field shift in \(\chi\), and (1) was uniform in this shift. The multiplicative loss in the union bound is at most the number of translates.

## 3. Exact relation to sources and level
- Bandeira–Fickus–Mixon–Wong, [The road to deterministic matrices with the restricted isometry property](https://arxiv.org/abs/1202.1234), puts forward the Paley frame RIP direction. [Bandeira et al., Randomstrasse101: Open Problems of 2025, Entry 11](https://arxiv.org/html/2603.29571v1) restates the all-support prime problem. The theorem here does not answer it. Existing conditional all-support proofs (Bandeira–Mixon–Moreira and Satake) require substantially stronger Paley discrepancy assumptions.
- [Alsetri–Shao, arXiv:2509.07765](https://arxiv.org/html/2509.07765), Theorem 1.2, supplies the optimal multiplicative-energy estimate. Its Theorem 1.1 uses unweighted Burgess shifts and does not by itself control a Toeplitz operator norm. The proof above adds all-real linear coefficient phases, rather than only fixed additive characters of the field. [Shao, BLMS 2013](https://doi.org/10.1112/blms/bds115) has a general GAP character bound at the square-root scale with logarithmic losses, and treats polynomial exponential sums separately. [Heath-Brown–Pierce, arXiv:1404.1677](https://arxiv.org/html/1404.1677) has mixed character sums on ordinary intervals, not a simultaneous rank-two progression result.
- Limited targeted search did not identify this exact structured Paley isometry or the twist proof above; this is a brief analytic-number-theory corollary from a new energy theorem, not a major solution to the Paley conjecture. No matching item found in the Kiwi ranking or Davis comparator. Honest scope below their named full-solve highlights.
