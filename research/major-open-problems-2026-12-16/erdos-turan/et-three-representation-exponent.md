# An infinite three-representation set of exponent \(\sqrt{12}-3\)

**Theorem.** There is an infinite set \(A\) of positive integers for which every integer has at most three representations as \(a+b\) with \(a,b\in A,\ a\le b\), and
\[
           |A\cap[1,x]|=x^{\alpha+o(1)},\qquad
           \alpha=\sqrt{12}-3=0.4641016\ldots ,
\]
throughout the tail, not just at a subsequence of cutoffs.

The starting points are [Cilleruelo's discrete logarithm construction](https://arxiv.org/abs/1209.0326) and [Davis's two-representation construction](https://itsdavis.com/solved-conjectures/results/erdos-158-two-representations/power/). We use Davis's rounded triangular shifts, sphere restriction, and deletion scheme. Four representations need three independent high-position tests. A sphere excludes collinear triples but not coplanar quadruples. We split discrete logs into very small chunks and choose CRT primes at random: a persistent rank defect then forces a bounded-height multiplicative congruence. A divisor estimate pays for the **missing third test**, even conditioned on the low-product list.

This is a density result for \(B_2[3]\), not a new result at multiplicity two, not a basis, and not a solution of either the square-root lower-limit problem or the Erdős–Turán conjecture. The inherited two-representation exponent of Davis is \(\sqrt6-2=0.4494897\ldots\). [Pliego, arXiv:2405.04154v2](https://arxiv.org/abs/2405.04154v2), gives \(3/7\) at multiplicity three **with an additional three-term coverage property not asserted here**. Square-root size on recurring scales, as in Cilleruelo–Trujillo, is a different question. A targeted search for the specific exponent and thick infinite generalized Sidon constructions did not locate the present bound; priority remains provisional.

## 1. Moduli, raw digits, and block sizes

Use natural logarithms. Independently for each \(i\ge1\) choose a prime \(q_i\) uniformly among the primes in \((2^i,2^{i+1})\). By the prime number theorem each particular choice has probability \(O(i 2^{-i})\), with an absolute constant (the intervals are nonempty by Bertrand). Put
\[
 X_k=2^{k(k+1)/2},\qquad Q_k=\prod_{i\le k}q_i,\qquad
 \rho_k=\frac{k^2}{(\log(k+3))^{1/4}},\qquad U_k=X_k^\alpha e^{-\rho_k}.
\]
Here \(X_k\le Q_k\le 2^k X_k\), and \(U_k/U_{k-1}\to\infty\) since \(\rho_k-\rho_{k-1}=o(k)\). Start at a fixed large \(k_0\) so the prime intervals \((U_k/2,U_k]\) are disjoint, increasing, and \(U_k/2>2^{k+1}\).

Choose a primitive root \(g_i\) deterministically from \(q_i\). For a candidate prime \(p\in(U_k/2,U_k]\) and \(i\le k\), write its discrete logarithm \(0\le \log_{g_i}p\le q_i-2\) in
\[
 b_i=\max(2,\lfloor(\log(i+3))^{1/4}\rfloor),\qquad
 m_i=\left\lceil\frac{(i+1)\log2}{\log b_i}\right\rceil
\]
using radix \(b_i\) and exactly \(m_i\) digits (zero padding allowed). This fits since \(b_i^{m_i}\ge2^{i+1}\). Concatenate the groups of digits in increasing \(i\), least significant first within each group. Denote the raw word through group \(j\le k\) by \(v_j(p)\). All group lengths and radices are deterministic.

Set \(t=t(k)=\min\{j:X_j\ge\sqrt{X_k}\}\). The prefix \(v_t(p)\) distinguishes the candidates by CRT since \(Q_t\ge\sqrt{X_k}>U_k\). Keep a largest class \(\mathcal P_k\) having the same squared Euclidean norm of \(v_t(p)\), breaking ties deterministically. There are at most \(1+\sum_{i\le k}m_i b_i^2=O(k^2\sqrt{\log(k+3)})\) possible norms squared. Therefore for some fixed \(D>0\) and all large \(k\),
\[
                       |\mathcal P_k|\ge U_k k^{-D}                 \tag{1}
\]
uniformly over the moduli. Any three different retained prefixes through \(t\) are noncollinear, since a line meets a sphere in at most two points.

## 2. Encoding and the low-product test

At every individual digit position in group \(i\), use \(M_i=4b_i\) and place radix \(4M_i\). Independently of the moduli choose an independent uniform vector \(\theta\) in the unit torus of dimension the number of earlier positions, one row per position, shared across all blocks. For the raw digit \(u\) at that position and its vector \(v\) of **all preceding raw digits**, encode the digit as
\[
                    M_i+\big((2u+\lfloor M_i\theta\cdot v\rfloor)
                                    \bmod M_i\big),
\]
taking least nonnegative residues and representatives of \(\theta\) in the unit cube. These digits through group \(k\) give the integer \(a(p)\). Write \(W_k=\prod_{i\le k}(16b_i)^{m_i}\). Then \(W_k/4\le a(p)<W_k\) and
\[
                      \log W_k=\log X_k+o(k^2).                  \tag{2}
\]
Indeed \(m_i\log b_i=(i+1)\log2+O(\log b_i)\), \(\sum_{i\le k}m_i=o(k^2)\) because \(b_i\to\infty\), and \(\sum_{i\le k}\log b_i=o(k^2)\).

No sum carries between positions. Zero, one and two active summands are distinguished by the digit ranges \(\{0\},[M_i,2M_i),[2M_i,4M_i)\). The sum thus determines the two block lengths \(k\ge l\). Individual codes in a block are distinct by the first differing raw digit, where the shifts agree.

If two sums agree, the underlying raw digit sums agree through group \(l\). Indeed, inducting on positions, the earlier raw vector sums already agree. The two floor sums then differ by at most one; agreement of encoded sums modulo the even number \(M_i\) makes that difference even, hence zero. The doubled raw digit sums agree modulo \(M_i\) and both lie in \([0,4b_i)\). Thus the digit sums agree, giving equal discrete-log sums at every common group. Hence the prime products are congruent modulo \(Q_l\). When \(k=l\), products are less than \(Q_k\) since \(2\alpha<1\), so unique factorization gives only one unordered representation, including diagonal cases.

For \(k>l\) abbreviate
\[
                  X=X_k,\quad Y=X_l,\quad U=U_k,\quad V=U_l.
\]
Condition on **only the moduli through \(l\)**. List all ordered \(s\)-tuples of candidate pairs \((p_a,w_a)\) of the two lengths with products congruent modulo \(Q_l\), requiring all \(p_a\) distinct and all \(w_a\) distinct. Do **not** condition on retention in the longer block. Distinct representations require these distinctness conditions, and products determine the pairs. For \(s\ge2\) the list is empty unless \(Y\le UV\). Otherwise the number of tuples is bounded by
\[
                      2^s (UV)^s/Y^{s-1},                         \tag{3}
\]
since even before the primality restrictions there are at most \(Q_l(2UV/Q_l)^s\) tuples when \(Q_l\le UV\), and none otherwise.

## 3. Paying for rank-deficient high groups

If \(s\) representations coincide, the high digits of all their \(p_a\)'s agree in every group \(l<i\le k\). Fix the moduli for the moment. At any position where the \(s-1\) preceding raw-prefix differences relative to \(p_1\) have rank at least \(r\), take \(r\) independent differences. Their dot products with the new row \(\theta\) are uniform jointly modulo one: every nonconstant Fourier character pulls back to a nonconstant character. For each of them agreement of the digits forces this dot product modulo one to be within \(1/M_i\) of the prescribed number \(-2(u_a-u_1)/M_i\), by subtracting floors. Thus the necessary probability is at most \((2/M_i)^r\). All ranks are determined by raw words, and the rows are independent. If the differences have rank at least \(r\) through group \(i-1\), the entire group \(i\) costs at most
\[
                     (2/M_i)^{rm_i}\le 2^{-ir}.                  \tag{4}
\]

Consider \(l\ge t\), \(s=4\), and one fixed tuple on the low list. Let \(d_j\) be the rank of the three differences of \(v_j(p_a)\) relative to \(v_j(p_1)\). We need only tuples with \(d_l\ge2\) by the sphere test. For \(l\le j\le k\),
\[
 \Pr(d_j=2\mid q_1,\dots,q_l)
             \ \le\ \exp\big(O(k^2/\sqrt{\log k})\big)\,Y/X_j.    \tag{5}
\]
To prove this choose two independent coordinate rows of the three-column difference matrix through \(j\). Their cross product supplies a nonzero integer dependence among the columns with coefficients bounded by \(2b_k^2\). Thus there is a nonzero vector \(c\in\mathbb Z^4\) with \(\sum c_a=0\), \(|c_a|\le6b_k^2\), and \(\sum c_a v_j(p_a)=0\). Combining chunks back into logarithms gives
\[
     Q_j\ \big|\ Z_c=\prod_{c_a>0}p_a^{c_a}-\prod_{c_a<0}p_a^{-c_a}.
\]
This integer is nonzero by distinct primality, and \(\log(2+|Z_c|)=O(k^2\sqrt{\log k})\). Its divisor count is at most \(\exp(O(k^2/\sqrt{\log k}))\): for instance primes up to \(k\) cost \(O(k\log k)\) in logarithmic divisor count by the trivial exponent bound, while for primes larger than \(k\) their total exponent is at most \(\log|Z_c|/\log k\). The number of possible coefficient vectors is only \((12b_k^2+1)^4\). For each \(c\) the product of the new primes \(q_{l+1}\cdots q_j\) must divide \(Z_c\), and each possible product determines its prime tuple by the disjoint intervals. Each such tuple has probability at most \(\exp(O(k\log k))Y/X_j\). A union bound proves (5). In particular no independence of several simultaneous multiplicative congruences is being assumed.

Now average (4) over the still random moduli. If \(d_l=3\), the high-digit cost is at most \((Y/X)^3\). Otherwise let \(j\) be the last index of rank two. The rank is nondecreasing, so the high positions cost at most
\[
             (Y/X)^3 X_{\min(k,j+1)}/Y
\]
by using rank two through group \(\min(k,j+1)\), then rank three thereafter. By (5) and \(X_{\min(k,j+1)}/X_j\le2^{k+1}\), summing over \(j\) bounds the conditional probability of a retained quadruple collision by
\[
                    \exp(O(k^2/\sqrt{\log k}))\,(Y/X)^3.          \tag{6}
\]
Here (5) is a bound for an event in the moduli alone, then (4) applies conditionally for each realization of all those moduli. Longer-block retention may be dropped after using its necessary condition \(d_l\ge2\).

## 4. Counting and deletion

For each \(k>l\ge k_0\), let \(Z_{kl}\) count actual ordered quadruples of distinct representations from retained candidates when \(l\ge t\). When \(l<t\), instead count actual ordered **triples**; this stronger deletion handles the shorter overlap.

For \(l\ge t\), (3) and (6) imply
\[
 \frac{\mathbb E Z_{kl}}{U}
       \le 16 \exp(O(k^2/\sqrt{\log k}))\,U^3 V^4/X^3.
\]
In the nonempty case \(Y\le UV\le (XY)^\alpha\), so \(Y\le X^{\alpha/(1-\alpha)}\). Since \(3\alpha-3+4\alpha^2/(1-\alpha)=0\) by \(\alpha^2+6\alpha=3\), this is at most \(\exp(-2\rho_k)\) for all large \(k\), uniformly in \(l\).

For \(l<t\), three retained larger primes have difference rank two through \(t\). Even dropping all high tests before group \(t+1\), (4) gives probability at most \((X_t/X)^2\) for any eligible triple, uniformly conditional on the moduli. Because \(X_t\le2^k\sqrt X\), (3) gives
\[
 \frac{\mathbb E Z_{kl}}{U}
       \le 8U^2 V^3 Y^{-2}(X_t/X)^2
       \le 8\cdot4^k X^{2\alpha-1}Y^{3\alpha-2}.
\]
Both powers are negative, which gives exponential decay in \(k^2\).

Consequently \(\sum_k\sum_{k_0\le l<k} k^D\mathbb E Z_{kl}/U_k<\infty\). Fix a realization for which the corresponding nonnegative series without expectations is finite. In block \(k\) delete all its summands involved on the larger side of any counted collision, at most \(4\sum_l Z_{kl}\) deletions. By (1) at least half the retained block survives for all sufficiently large \(k\). The digit markers exclude collisions between different length pairs; the equal-length case was already unique. All four-representation collisions have therefore been destroyed, without introducing any new ones.

Since each new group multiplies the radix product by at least 32, no block after \(k+1\) can contribute at \(x<W_{k+1}\). For \(W_k\le x<W_{k+1}\), the surviving count is at least \(U_k k^{-D}/2\) and at most \(\sum_{i\le k+1} U_i\le 2U_{k+1}\) for all large \(k\). By (2), \(\log x\sim\log X_k\) and \(\log U_{k+1}\sim\log U_k\sim\alpha\log X_k\). This proves the claimed all-cutoff exponent.
