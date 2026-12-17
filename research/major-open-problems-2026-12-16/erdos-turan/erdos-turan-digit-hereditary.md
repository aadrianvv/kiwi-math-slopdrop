# Strong Erdős–Turán for bases controlled by their low digits
Research draft, 17 December 2026. Ordered representations with repetitions allowed. This is an exact scoped integer theorem, not the unrestricted conjecture.

## 1. Statement and the scale inequality

Fix an integer \(p\ge2\) and a nonempty \(A\subseteq\mathbb N_0\). Write \(A_j=A\cap[0,p^j-1]\) and \(\pi_j\) for reduction modulo \(p^j\). Assume there is \(L\ge1\) such that
\[
                 |\pi_j(A)|\le L|A_j|\qquad(j\ge1).                 \tag{D}
\]
It is enough for (D) to hold eventually, by starting the sums below at one fixed large level. In particular, (D) holds with \(L=1\) if \(a\bmod p^j\in A\) for all \(a\in A,j\ge1\); call this low-digit truncation closure. It involves no finite automaton, stationarity, digit-position product, or uniform constraint on carries.

Put \(r_A(n)=|\{(a,b)\in A^2:a+b=n\}|\), \(G_m=\max_{0\le n\le2p^m-2}r_A(n)\), \(\kappa_p=(1-p^{-1/2})^{-2}\), and \(K=2\kappa_p L^2\). If \(A\) is an asymptotic basis of order 2, or merely \(|A\cap[0,x]|\gg_A\sqrt{x}\), then
\[
       G_m\ge \frac{m}{K\log m+O_A(1)},\qquad
       \limsup_{n\to\infty}\frac{r_A(n)}{\log n}\ge\frac1{K\log p}.       \tag{1}
\]
With only (D) and the uniform bound \(r_A\le G\) one instead gets the stronger density obstruction
\[
 |A\cap[0,x]|\ll_{p,G,L} x^{\,1/2-\delta},\quad
 \delta=\frac{-\log(1-1/(KG))}{2\log p}>0.                               \tag{2}
\]
For eventually valid (D) the implied constant here may also depend on its starting scale.

Here is the Fourier calculation, included to make the note independent. In the terminal group \(\mathbb Z/p^m\mathbb Z\), let \(B=A_m\) and let \(\mu\) be its uniform probability. The character sets \(D_j\) factoring through \(\pi_j\) are nested and have cardinality \(p^j\). Write \(b_i=\sum_{\gamma\in D_i\setminus D_{i-1}}|\widehat\mu(\gamma)|^4\) with \(D_{-1}=\varnothing\). Parseval on the level-\(j\) group followed by Cauchy gives
\[
 p^{j/2}/|\pi_j(B)|
 \le p^{-j/2}\sum_{\gamma\in D_j}|\widehat\mu(\gamma)|^2
 \le \sum_{i=0}^j p^{-(j-i)/2}\sqrt{b_i}.
\]
The latter one-sided convolution has \(\ell^2\) norm at most \((1-p^{-1/2})^{-1}\) by the sum of the norms of the shifts. Parseval for \(\mu*\mu\) thus gives
\[
 \sum_{j=0}^m\frac{p^j}{|\pi_j(B)|^2}
    \le \kappa_p\,\frac{p^m\sum_z r_B(z)^2}{|B|^4}.
\]
Here \(r_B\) is cyclic. Each terminal residue has at most two ordinary lift sums in \([0,2p^m-2]\); hence \(r_B\le2G_m\), and the right-hand side is at most \(2\kappa_pG_m p^m/|A_m|^2\). The lower bound \(|\pi_j(B)|\le|\pi_j(A)|\le L|A_j|\) on the reciprocal expression uses (D); it is the only step requiring a link between scales.

For \(j\ge1\) put \(a_j=|A_j|^2/p^j\), put \(a_0=1\) (trivial quotient, even when \(0\notin A\)), and write \(S_m=\sum_{j=0}^m a_j^{-1}\). In particular \(S_0=1\). Condition (D) ensures \(A_j\ne\varnothing\); if one assumes it only from \(j_0\) onward, start \(S_m\) at \(j_0\) and use that first positive term instead of 1. The previous estimate gives
\[
               a_mS_m\le KG_m,\qquad
        \frac{S_m-S_{m-1}}{S_m}\ge\frac1{KG_m}.                         \tag{3}
\]
So \(G_m\ge1\), and on telescoping \(-\log(1-u)\ge u\),
\[
     \sum_{j=1}^m G_j^{-1}\le K\log S_m.                                \tag{4}
\]
Under the density hypothesis \(a_j\) is bounded below by a positive constant for all large \(j\). For a basis covering every \(n\ge N_0\), already \(|A_j|^2\ge p^j-N_0\) by nonnegative summands. Thus \(\log S_m\le\log m+O_A(1)\). As \(G_m\) is nondecreasing, \(m/G_m\le\sum_{j\le m}G_j^{-1}\), proving the first part of (1). If eventually \(G_m\le c m\) for some \(c<1/K\), the left-hand side of (4) is at least \(c^{-1}\log m-O_A(1)\), contradiction. Therefore \(\limsup_m G_m/m\ge1/K\). Choose maximizing integers \(n_m\le2p^m-2\) along such a subsequence. They tend to infinity because \(G_m\) is unbounded, and \(\log n_m\le m\log p+\log2\). This proves the limsup in (1).

If \(G_m\le G\) always, (3) yields \(S_m\ge S_{m-1}(1-1/(KG))^{-1}\), hence \(a_m\le KG(1-1/(KG))^m\). This proves (2) first along the powers and then for all \(x\) by monotonicity. The same calculation works for a nested divisibility chain \(q_j\), with adjacent ratios \(\ge2\) and \(\kappa_2\) in place of \(\kappa_p\). A bound per level holds without an upper bound on \(q_j\); deriving a bound per \(\log n\) requires \(\log q_j=O(j)\).

For density-comparable representation upper and lower profiles, the unsimplified Fourier energy is useful as well. In particular there is no truncation-closed basis with \(r_A(n)\asymp \log n\) eventually: then \(|A_m|^2/p^m\asymp m\) by summing integer counts on \([p^m/2,p^m-1]\) from below and all counts through \(2p^m-2\) from above, and \(G_m=O(m)\). This contradicts (3) since \(S_m\gg\log m\). A bound \(O(\log n)\) without the matching pointwise lower profile is not ruled out by this last argument. More generally, if \(L\) is replaced by \(L_j\ge1\), the proof with \(S_m=\sum_j(L_j^2 a_j)^{-1}\) gives \(\sum_{j\le m}(L_j^2 G_j)^{-1}\le 2\kappa_p\log S_m+O_A(1)\). None of these results verifies (D) for an arbitrary integer basis.

## 2. Prior-scope checks

Nešetřil and Serra's [On a conjecture of Erdős and Turán for additive basis](https://kam.mff.cuni.cz/kamserie/clanky/2008/s891.pdf), §4, applies to \(d\)-bounded support sets, namely an upper bound on the size of the union of digit supports of two representations in terms of the support size of their sum. This is a different condition, and it does not imply a logarithmic lower bound by their theorem. For example the trivially truncation-closed \(A=\mathbb N_0\) is not \(d\)-bounded, as seen from \(1+(d^k-1)=d^k\).

[Jain–Pham–Sawhney–Zakharov, An explicit economical additive basis](https://doi.org/10.1017/S096354832510014X), Combin. Probab. Comput. 34 (2025), 815–820, uses increasing mixed base radices with selected digit sets, not (D) along the fixed power chain. Its general subpolynomial cap is not contradicted. The same is true of the recent sublogarithmic full-basis construction claimed by Asaka Astronage [Hexagon:2612.00888v1](https://hexagonmath.org/2612.00888v1), which is not needed here. Single-cyclic bounded bases in Tang–Chen (2006) choose separate noncoherent models, and do not supply a coherent tower. No exact earlier form of (1) or (2) was located in targeted searches, so priority remains provisional.
