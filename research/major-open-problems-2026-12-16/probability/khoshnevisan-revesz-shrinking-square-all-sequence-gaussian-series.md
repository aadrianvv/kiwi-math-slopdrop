# Arbitrary shrinking squares: an exact Gaussian block-series criterion

**Research companion, 19 December 2026.** The [first-order result](./khoshnevisan-revesz-shrinking-square-zero-free-threshold.md) determines the critical leading scale for [Khoshnevisan–Révész 2010, §4 Question 4, (4.5), final-author PDF p. 18](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=18). Here is an exact deterministic **series of finite Gaussian block-union probabilities** for any sequence, including oscillating sequences. It is not a reduction to a scalar one-term persistence asymptotic or an evaluation of the series for the exact critical scaling.

Let \(L_N=\log(1/\epsilon_N)\to\infty\), and use \(A_{N,L}\), the sheet coupling, and the stationary field \(U\) of the first-order result. All logarithms are natural. Set \(w_m=32\sqrt{\log(m+2)}\) for integer \(m\ge1\). Retain as candidate horizons the integers
\[
 {\cal N}_m=\{N:m\le\log N<m+1,\ 1\le L_N\le w_m\}.
\]
It is legitimate to discard the others: \(L_N<1\) only finitely often, and the first-order result implies almost surely \(A_{N,L_N}\) occurs only finitely often if \(L_N>w_{\lfloor\log N\rfloor}\). For the numerical cutoff, on a spacing-8 lattice the row sum of off-diagonal covariances of \(U\) is at most \(((1+e^{-4})/(1-e^{-4}))^2-1<1/10\). The covariance matrix for \(v\) sampled sites has eigenvalues in \([9/10,11/10]\), and bounding its density by a multiple of the independent \(N(0,11/10)\) density shows that its positive orthant probability is at most \((\sqrt{11}/6)^v\le(2/3)^v\). Thus \(\theta\ge\log(3/2)/64\) and \(\theta^{-1/2}<16\).

Here are fully specified finite Gaussian probabilities, using only the deterministic input sequence. Put \(n_m=\lceil e^{m+1}\rceil\), \(M_m=\lfloor n_m^{3/4}\rfloor\), \(\delta_m=e^{-m/100}\). In the interval \([m-w_m-1,m+1]\) take a mesh of width \(\le\delta_m\) with \(O((1+w_m)/\delta_m)\) points, for example equal spacing with the two endpoints included. Exponentiate the mesh points and round to the nearest positive even integer (break ties downward), removing repeats. Call this list \(P_m\). For \(N\in{\cal N}_m\) set
\[
 J_{N,m}=P_m\cap [Ne^{-L_N},\,N-M_m].
\]
For large \(m\) these lists are nonempty. On a Gaussian vector indexed by all distinct pairs of grid points \((i,j)\) used by the candidates in unit bands \(2^k\le m<2^{k+1}\), assign centered covariance
\[
 {\rm Cov}(Z_{ij},Z_{i'j'})
    =\frac{\min(i,i')\min(j,j')}{\sqrt{ij\,i'j'}} .
\]
Let \(q_k\) be the probability that **at least one** of those candidates \(N\) has all its entries on \(J_{N,m}^2\) nonnegative or all nonpositive (zero if there are no candidates). This is a union of finitely many explicitly defined Gaussian orthant events. Finitely many small \(m\) for which a grid is empty may be omitted.

**Theorem.** For every deterministic \(\epsilon_N\to0\), the squares of Question 4 contain a zero for every sufficiently large \(N\) almost surely **if and only if** \(\sum_{k\ge1} q_k<\infty\). If the series diverges then almost surely infinitely many of the original squares have no zero. The use of a block **union**, rather than a sum of the probabilities at its individual horizons, is part of the criterion.

## 1. Simultaneous comparison within a log-time unit band

For candidates \(N\in{\cal N}_m\), let \(Q_N=[\log N-L_N,\log N]^2\) and \(D_m=[m-w_m-1,m+1]^2\). For \(z\in\mathbb R\), let \(K_m(z)\) be the event that there exists such an \(N\) on whose whole \(Q_N\) either \(U\ge z\) or \(-U\ge z\). A crucial summable bound is, for every \(v>0\),
\[
 \Pr(K_m(-v)\setminus K_m(v))\le C (1+w_m)\,v . \tag{1}
\]
To see this for the positive sign, regress \(U\) on the standardized integral \(G_m\) of \(U\) over \(D_m\). As in the first-order result its coefficient \(a(x)\ge c/(w_m+2)\) everywhere on \(D_m\). Given the independent continuous residual \(R\), the event that **some** candidate square has \(U\ge z\) reads
\[
  G_m\ \ge\ \min_{N\in{\cal N}_m}\ \sup_{x\in Q_N}\frac{z-R(x)}{a(x)} .
\]
This cutoff moves by at most \(C(1+w_m)|z-z'|\), independently of the size of the candidate family. Use the bounded normal density, and do the same for the negative sign; if there are no candidates the statement is immediate.

Let \(G_m^{\rm grid}\) be the Gaussian union event actually defining \(q_k\) on this unit band, using \(Z_{ij}=U(\log i,\log j)\). Each full square has a grid \(J_{N,m}^2\) inside it; this grid is a \(2\delta_m\)-net in log coordinates for large \(m\), uniformly in \(N\). Indeed logarithmic rounding errors are \(O(e^{-m+w_m})\), and deleting the top band of width \(M_m\) in physical coordinates loses at most \(O(e^{-m/4})\) in log coordinates. Choosing the first and last nodes inside the remaining interval loses at most another mesh step at each endpoint (or an \(O(e^{-m+w_m})\) rounding error). Increase the absolute net constant if necessary. The modulus estimate of the first-order result, on the **enclosing** square \(D_m\), shows that \(K_m(0)\subseteq G_m^{\rm grid}\subseteq K_m(-v_m)\) except on a summable failure event, where \(v_m=C_2\delta_m^{1/4}\) uses a sufficiently large absolute constant.

Now use the uniform whole-array coupling and the robust exact-crossing lemma of the first-order result at the single horizon \(n_m\), not separately at each \(N\). With summably high probability all the Gaussian grid values of this unit band have normalized magnitude \(>3n_m^{-1/16+1/100}\): the union bound uses only \(O((1+w_m)^2\delta_m^{-2})\) standard normal variables. The physical grid is in \([n_m^{99/100},n_m]^2\) for large \(m\), since \(w_m=O(\sqrt{\log m})\). Thus opposite grid signs for any given candidate imply a robust lattice crossing at even starting coordinate \(\le N-M_m\), which by the lemma gives an exact zero within that very square. Consequently the lattice union \({\cal A}_m=\{\exists N\in{\cal N}_m:\ A_{N,L_N}\}\) implies \(G_m^{\rm grid}\) on these events. Conversely \(K_m(v_m)\) implies \({\cal A}_m\) on the whole-array approximation event: at the winning candidate all sheet values at lattice sites have constant sign and magnitude at least \(n_m^{99/100}v_m\), much greater than the approximation error \(O(\sqrt{n_m}(\log n_m)^{3/2})\). By (1),
\[
 \sum_m \left[\Pr({\cal A}_m\mathbin{\triangle}K_m(0))
               +\Pr(G_m^{\rm grid}\mathbin{\triangle}K_m(0))\right]<\infty . \tag{2}
\]
No uniform union over the exponentially many integer horizons themselves is needed; the same mesh and the same conditional regression scalar work simultaneously for all their cuts.

## 2. Decoupling whole dyadic log-time blocks

In log block \(2^k\le m<2^{k+1}\), put \(a_k=\exp(2^{k-1})\), \(b_k=\exp(2^{k+1})\), and replace \(B(s,t)\) by the fresh sheet
\[
 B^{(k)}(s,t)=\mathcal W((a_k,s]\times(a_k,t])\qquad(a_k\le s,t\le b_k).
\]
Here \(\mathcal W\) is the white noise of the coupled Brownian sheet. For even \(k\) these sheets depend on disjoint rectangles \((a_k,b_k]^2\), and the same is true within the odd \(k\)'s. They need not be independent between parity families. The logarithmic domains \(D_m\) lie above \(\log a_k\) and below \(\log b_k\) for large \(k\). Normalize \(B^{(k)}\) by \(\sqrt{st}\), just as for \(U\); this positive normalization does not change sign.

Put \(u_k=\exp(-2^{k-3})\). In each unit band, the probability of normalized discarded field larger than \(u_k\) anywhere in \(D_m\) is at most
\[
 8\exp\left[-c\,u_k^2\exp(m-2w_m-3)/a_k\right]. \tag{3}
\]
Indeed \(B(s,t)-B^{(k)}(s,t)=\mathcal W([0,a_k]\times[0,t])+\mathcal W((a_k,s]\times[0,a_k])\); the two one-coordinate Brownian suprema have variance clocks bounded by \(a_ke^{m+1}\), and \(\sqrt{st}\ge e^{m-w_m-1}\) on \(D_m\). The reflection bounds give (3). At the bottom of the block the exponent inside the outer exponential is at least \(c\exp(2^{k-2}-O(\sqrt{k}))\), so the sum of (3) over all unit bands and all blocks is finite.

Let \(H_k\) be the event that some candidate's square in this block is of constant sign for the fresh field. When the discarded field is at most \(u_k\) in normalized value on each \(D_m\), the occurrence of \(H_k\) is between the block unions of \(K_m(u_k)\) and \(K_m(-u_k)\). By (1) the probability of the difference from \(\bigcup_m K_m(0)\) is at most \(C 2^k(1+\sqrt{k})u_k\) plus the block sum of (3), a summable sequence. Combining with (2) gives
\[
 \sum_k\left|\Pr(H_k)-q_k\right|<\infty,\qquad
 \sum_k \Pr\!\left(H_k\mathbin{\triangle}
        \bigcup_{2^k\le m<2^{k+1}}{\cal A}_m\right)<\infty .
\]
If \(\sum q_k<\infty\), first Borel–Cantelli gives only finitely many empty-square blocks. If \(\sum q_k=\infty\), at least one parity of \(k\) gives a divergent sum of the fresh event probabilities. On that parity the events are independent, so second Borel–Cantelli gives infinitely many empty-square blocks. This proves the literal all-sequence criterion and incorporates the summably accurate finite Gaussian definition of the terms.

**Scope and prior.** The Gaussian persistence and lattice-sheet approximation inputs are the ones credited in the first-order proof; neither is an independent criterion for a prescribed arbitrary sequence of moving square cuts. The series here retains all block-level correlations and does not claim that a series of individual persistence probabilities, or a scalar integral in \(L_N\), suffices. No direct same-criterion priority was located for the named Question 4.
