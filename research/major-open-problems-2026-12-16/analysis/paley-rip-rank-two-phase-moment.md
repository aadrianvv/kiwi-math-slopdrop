# Integrated phase moments give the rank-two Paley cutoff 34/65

Independently proof-checked companion to the [rank-two Paley manuscript](paley-rip-rank-two-gaps.md). Same Paley Gram norm for every subset of one proper rank-at-most-two GAP of size at most p^(34/65−ε) (or a fixed finite union of its translates), with O_ε(p^(−ε/2)) error, for fixed 0<ε<3/130. Still structured supports only. The base rank-two Burgess input is Alsetri–Shao, arXiv:2509.07765v2 Theorem 1.2. The two manuscripts form one scoped result.

Use Finite's notation: box A of cardinality a, small translation box B minus zero of cardinality b, T shifts and shrink factor p^β, ratio occupancy ν(u), character polynomial F_u(ω)=∑_{t=1}^T χ(u+t)e(tω), and M(u)=sup_ω|F_u(ω)|. The angular derivative estimate is |F'_u|≤2πeT M(u) from Cauchy's inequality on the unit circle (degree T). Around any maximum point, an arc of length ≫1/T has |F_u|≥M(u)/2. Thus for fixed r
\[
  \sum_u M(u)^{2r}\ll_r T\int_0^1\sum_u |F_u(\omega)|^{2r}\,d\omega .
\]
This replaces the phase-grid step while keeping the *same* uniform all-real supremum. Exactly, the integral is
\[
 \sum_{\substack{t_1,\ldots,t_{2r}\in[T]\\
                  t_1+\cdots+t_r=t_{r+1}+\cdots+t_{2r}}}
   \ \sum_{u\in\mathbb F_p}\prod_{i=1}^{r}\chi(u+t_i)
                              \prod_{i=r+1}^{2r}\overline{\chi(u+t_i)}.
\]
Indeed the phase integrates to the indicator of the displayed equality of integers. There are at most T^(2r−1) tuples obeying it. Tuples in which every value occurs at least twice still number O_r(T^r), simply ignoring the extra equality. For any remaining tuple there is a simple root or pole of the rational function which is not an order-of-χ power; Weil applies, with canceled zeros costing O_r(1) total. Hence
\[
 \sum_u M(u)^{2r}\ll_r T^{2r}\sqrt p+T^{r+1}p .
\]
Take r=6 and T=floor(p^(1/10)) so these terms balance up to constants. Then
\[
 T^{-1}\big(\sum_u M(u)^{12}\big)^{1/12}\ll p^{1/24}.
\]
Put β=3/130−ε/2. As in the original, trivial for a≤p^(9/20); otherwise b≫a T^(−2)p^(−2β) and b≪a T^(−1)p^(−β)<√p. Both apply at the new parameters (largest side ≥p^(9/40); the net lower bound tends to infinity). Alsetri–Shao energies, the same Holder exponents and the shift error therefore give
\[
 \frac{|S|}{\sqrt p}\ll_\epsilon 
       \frac a{\sqrt p}p^{-\beta}
       +(\log p)^{1/12}a^{5/6}(1+a^2/p)^{1/24}p^{-53/120+\beta/6}.
\]
In fact the second power before using b≤ or ≥ is a^(11/12) b^(−1/12) p^(−1/2+1/24), and the b lower bound contributes a^(−1/12)T^(1/6)p^(β/6). The constant exponent is −1/2+1/24+1/60=−53/120. For a=p^(1/2+γ) the first exponent is γ−β≤−ε/2. The second exponent excluding logs is at most
\[
       -1/40+(11/12)\max(\gamma,0)+\beta/6
       \le -1/40+(11/12)(3/130-\epsilon)+(3/130-\epsilon/2)/6
       =-\epsilon .
\]
The remaining Toeplitz multiplier proof is unchanged. For inactive length-one coordinates, replace their strides by any nonzero residue if necessary to match Alsetri–Shao's use of the term GAP. For B's multiplicative energy use the larger proper box B∪{0}, whose cardinality is b+1.

Prior: checked the exact Alsetri–Shao hypotheses; unweighted Thm1.1 does not directly give the all-real phase supremum. Chang's fixed-doubling bilinear result (Theorem 6 in her [paper](https://math.ucr.edu/~mcc/paper/131%20DL5.pdf#page=21)) is close qualitative context, not a numeric rank-two Toeplitz bound of this scope. Pierce's multidimensional mixed character bounds [arXiv:1404.6994v2](https://arxiv.org/abs/1404.6994) concern a product of Dirichlet characters in independent coordinates, not one character of a modular linear form with arbitrary strides (Heath-Brown–Pierce cover the usual rank-one case). No quantitative prior rank-two cutoff beyond 34/65 surfaced in targeted primary search; not an exhaustive priority claim.
