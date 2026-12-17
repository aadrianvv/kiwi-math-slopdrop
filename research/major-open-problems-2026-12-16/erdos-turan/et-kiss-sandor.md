# The zero-sum representation-filter problem of Kiss and Sándor

This note gives a negative answer to [Kiss and Sándor, arXiv:1804.07560, Problem 1](https://arxiv.org/pdf/1804.07560#page=3), as stated in the preprint; the paper appeared in [Acta Math. Hungar.](https://doi.org/10.1007/s10474-018-0890-z). The exact question is cited to the available preprint text. Priority check provisional. It is not a solution to Erdős–Turán on additive bases.

Write \(\mathbb N_0=\{0,1,\ldots\}\), extend every indicator of a subset of \(\mathbb N_0\) by zero to the left, and let \(R_A=1_A*1_A\) count **ordered** pairs, including diagonals. For a nonzero integer vector \(\lambda=(\lambda_0,\ldots,\lambda_d)\) write
\[
 D_\lambda(A)=\limsup_{n\to\infty}
    \frac{|\{0\le m\le n:(\lambda*1_A)(m)\ne0\}|}{\sqrt n},
 \qquad
 E_\lambda(A)=\limsup_{n\to\infty}|(\lambda*R_A)(n)|.
\]
For \(\sum_i\lambda_i=0\) the problem asks whether there is \(C_\lambda>0\) with \(E_\lambda(A)\ge C_\lambda D_\lambda(A)^{3/2}\) for all \(A\). The answer is **no**, for every such nonzero filter. In fact no exponent strictly larger than one works. Together with their Theorem 3 the optimal pure power is one.

**Theorem.** For every \(d\ge1\) and every sufficiently large integer \(L\) there is a single infinite set \(A_L\subset\mathbb N_0\) such that simultaneously for all nonzero integer filters supported in \([0,d]\) and having zero sum,
\[
  \sqrt L\ll_d D_\lambda(A_L)\ll \sqrt L,\qquad
  \|\lambda*R_{A_L}\|_\infty\ll d\|\lambda\|_1\sqrt{L\log L}.
\]
In particular \(E_\lambda(A_L)\ll_{\lambda}D_\lambda(A_L)\sqrt{\log D_\lambda(A_L)}\) while \(D_\lambda(A_L)\to\infty\).

The elementary point is to **dilate the Sidon centers** by the full sum-block length before adding the random digit set. The proof of Theorem 4 of Kiss and Sándor already uses random digits, Sidon centers with nearby points removed, and the convolution identity. In the present construction the normalized digit count loses a square root of the block length, but the filtered representation bound saves a full factor of the block length because each output consults just one center sum.

## 1. Centers

We recall a self-contained construction of an infinite Sidon set \(S\subset\mathbb N_0\) with
\[
 0<s_*:=\limsup_{x\to\infty}|S\cap[0,x]|/\sqrt x<\infty .
\]
For every odd prime \(p\),
\[
 T_p=\{2pi+(i^2\bmod p):0\le i<p\}\subset[0,2p^2)
\]
is Sidon. Indeed equality of sums forces equality of the integer index sums (the low digits add to less than \(2p\)), then equality of sums of squares modulo \(p\), so the two index pairs have the same unordered roots modulo \(p\). Given a finite Sidon set \(S_0\), take \(p\) arbitrarily large with \(\max S_0<p^2\) and \(|S_0|^2/p\) arbitrarily small. For each positive difference in \(S_0\), at most one pair of \(T_p\) realizes it; remove one endpoint of each such pair. The remaining \(T'_p\) has at least \(p-|S_0|^2\) sites. Adjoin \(4p^2+T'_p\) to \(S_0\). Old-old, old-new, and new-new sums lie in disjoint ranges; mixed sums have no collision because positive differences are disjoint. Iterating from \(\{0\}\) with \(|S_0|^2/p\to0\) gives \(s_*\ge1/\sqrt6\) by evaluation at \(6p^2\), and \(s_*\le\sqrt2\) by distinct positive differences.

## 2. Random digits

Choose \(X\subset\{0,\ldots,L-1\}\) by independent fair bits. Put \(\Delta R_X(k)=R_X(k)-R_X(k-1)\). The expectation of \(R_X(k)\) is a quarter of the number of ordered pairs in the full interval summing to \(k\), plus a quarter of the diagonal indicator. In particular \(|\mathbb E\Delta R_X(k)|\le1/2\). Changing a single bit alters each \(R_X(k)\) by at most two and hence each \(\Delta R_X(k)\) by at most four. The bounded differences inequality gives
\[
 \Pr\{|\Delta R_X(k)-\mathbb E\Delta R_X(k)|>u\}
        \le2\exp(-u^2/(8L)).
\]
Taking \(u=8\sqrt{L\log L}\) and a union bound over the at most \(2L\) sites shows that \(\|\Delta R_X\|_\infty\le 9\sqrt{L\log L}\) with probability tending to one.

Partition into disjoint windows of length \(2d+1\), dropping a short remainder. Each independently has exactly the middle bit set with probability \(2^{-(2d+1)}\). With probability tending to one there are at least \(c_d L\) such windows for a constant \(c_d>0\). Choose \(X\) satisfying both properties. Each isolated middle bit at \(b\) contributes a nonzero output at \(b+i\) for any chosen index \(i\) with \(\lambda_i\ne0\), since the entire filter window lies within that isolated window. Thus
\[
 b_\lambda:=|\operatorname{supp}(\lambda*1_X)|\in[c_d L,L+d].
\]
Also \(\sum_i\lambda_i=0\) gives
\[
 \|\lambda*R_X\|_\infty
 =\left\|\sum_i\lambda_i(R_X(\,\cdot-i)-R_X)\right\|_\infty
 \le9d\|\lambda\|_1\sqrt{L\log L}.
\]

## 3. Carry-free amplification

Take \(Q=3L\) and \(A_L=QS+X\). Digits are unique. As \(L>d\), both \(\lambda*1_X\) and \(\lambda*R_X\) are supported in \([0,Q-1]\). For each \(m\ge0\), \(0\le t<Q\), the convolution identities are exactly
\[
 (\lambda*1_{A_L})(Qm+t)=1_S(m)(\lambda*1_X)(t),\qquad
 (\lambda*R_{A_L})(Qm+t)=R_S(m)(\lambda*R_X)(t).
\]
Since \(R_S(m)\le2\) the second proves the desired uniform upper bound. Up to at most one incomplete block the first counts \(b_\lambda\) outputs per site of \(S\). Hence \(D_\lambda(A_L)= b_\lambda s_*/\sqrt Q\). This proves the theorem.

**Related result.** [Yan and Chen, Publ. Math. Debrecen 95 (2019), Theorem 1](https://publi.math.unideb.hu/paper/2314/download/10_5486_PMD_2019_8388.pdf#page=2) give an upper example of quadratic size in \(D_\lambda\), matching the opposite estimate up to constants when the coefficient sum is nonzero. The distinction here is the zero-sum problem and the power strictly below \(3/2\).
