# Peres's lacunary-cosine conjecture: global points of increase have probability of order \(1/\log n\)

[Yuval Peres, *Points of Increase for Random Walks*, Israel J. Math. 95 (1996), 341–347, final conjecture, author PDF p.6](https://www.math.stonybrook.edu/~bishop/classes/math331.F18/Projects/PointsOfIncrease.pdf#page=6) asks for the Lebesgue measure of angles such that the partial sums of \(\cos(2^j\theta)\) have a global point of increase. It is of order \(1/\log n\), as conjectured. The argument works with every fixed integer base \(b\ge2\): for \(\theta\) uniform on \([0,2\pi]\), set
\[
 S_0=0,\qquad S_k=\sum_{j=1}^k\cos(b^j\theta).
\]
Call \(j\in\{0,\ldots,n\}\) an up-cut if \(S_i\le S_j\) for \(i<j\) and \(S_i\ge S_j\) for \(i>j\). There are \(0<c_b<C_b<\infty\) such that, for \(n\ge2\),
\[
 \frac{c_b}{\log n}\ \le\ {\mathbb P}(\text{an up-cut exists})\
             \le\frac{C_b}{\log n}.
\]
All values \(S_i,S_j\), \(i\ne j\), are distinct almost surely, since their difference is a nonzero trigonometric polynomial, so strict up-cuts give the same probability. Discarding either or both endpoints does not change the large-\(n\) order. This concerns Peres's dependent-increment conjecture, not the already known independent-increment order, and does not assert an exact leading constant or an exact cluster distribution.

The inputs about buffered survival are the integrated conditioned limit theorems of [Grama–Quint–Xiao](https://arxiv.org/pdf/2110.09838#page=4), not a claim that their open pointwise asymptotic follows. The new steps are uniform block comparison at zero buffer, two-ended bridges, and first-cut conditioning for the inverse-branch chain. Targeted searches on the literal conjecture did not reveal a previous solution.

## 1. Reverse the sequence and reset its blocks

Write \(F(u)=\pi^{-1}\arccos(\cos(b\pi u))\) for the folded \(b\)-fold map on \([0,1]\), and \(\phi(u)=\cos(\pi u)\). Define its inverse branches by
\[
 g_a(u)=\begin{cases}(a+u)/b,&a\text{ even},\\(a+1-u)/b,&a\text{ odd},\end{cases}
 \quad 0\le a\le b-1.
\]
Let \(U_0\) be uniform and \(U_i=g_{A_i}(U_{i-1})\), where \(A_i\) are independent uniform branch labels, independent of \(U_0\). Each \(U_i\) is uniform, and \(F(U_i)=U_{i-1}\). Thus the outputs \(X_i=\phi(U_i)\), read in reverse order for \(1\le i\le n\), have the law of Peres's input sequence: under uniform \(\theta\), \(\pi^{-1}\arccos(\cos\theta)\) is uniform and \(F\) models multiplication of the angle by \(b\). The shift from index 0 to 1 changes no distribution. Reversing increments sends an up-cut \(j\) to \(n-j\), because the reversed path is \(S_n-S_{n-i}\). We henceforth analyze the inverse-branch chain in its generation order; subscripts \(x\) on probabilities indicate an arbitrary deterministic start \(U_0=x\).

A fixed block of \(m\) branch labels can be evaluated from any two starts. Since the branches contract by \(b^{-1}\),
\[
        \sum_{i=1}^{m}|\phi(U_i)-\phi(\widetilde U_i)|
                 \le \frac{\pi}{b-1}\le\pi.                      \tag{1}
\]
This bounds the discrepancy of *every* partial sum of the block, in either reading direction. Evaluating several disjoint branch blocks afresh from a fixed state, or from independent new uniform states, makes their reset paths independent. Their discrepancy from the actual concatenated path is still bounded by (1) **within each** block, irrespective of how its actual start was chosen.

For deterministic or uniform starts, the generated increments are martingale differences bounded by 1. In fact the multiset \(\{\phi(g_a(u))\}_a\) consists of the \(b\) roots, with multiplicity at the endpoints, of \(T_b(v)=\cos(\pi u)\), equivalently the \(b\) real parts of the complex roots of \(z^b=e^{i\pi u}\). Averaging their first and second powers gives conditional mean zero and conditional second moment \(1/2\) if \(b>2\), or \((1+\phi(u))/2\) if \(b=2\). (The identities follow first at interior \(u\) and then by continuity.) In particular Azuma's maximal inequality gives
\[
 {\mathbb P}_x\!\left(\max_{j\le m}\left|\sum_{i=1}^j X_i\right|>t\right)
                    \le 2\exp[-t^2/(2m)].                     \tag{2}
\]
The same bound with \(t\) replaced by \(t/2\) controls the maximum of absolute reversed partial sums, since each is a difference of two forward sums. The martingale functional CLT also applies to the generated path from any fixed start, with limiting Brownian variance \(1/2\): in the \(b=2\) case the quadratic-variation discrepancy from \(j/2\) is \((\sum_{i=1}^j X_i+\phi(U_0)-\phi(U_j))/2\), uniformly \(o_{\mathbb P}(m)\) for \(j\le m\) by (2). The Lindeberg condition follows from bounded increments.

## 2. Buffered and unbuffered survival in either direction

Let \(Z_j\) denote the partial sums of a block of length \(m\), in the designated reading direction (generated order or reverse), starting the walk value at zero. For every fixed \(H\ge0\), uniformly for all starts \(x\) and in both directions,
\[
 {\mathbb P}_x(Z_j\ge-H\text{ for }j\le m)\ \le C_H(m+1)^{-1/2}. \tag{3}
\]
For stationary blocks there are also constants \(H,a_0,A_0>0\), \(D_0<\infty\), and \(c>0\), common to both directions, for which
\[
 \mathbb P\bigl(Z_j\ge-H\text{ for }j\le m,\quad
 a_0\sqrt m\le Z_m\le A_0\sqrt m,\quad
 \max_{j\le m}Z_j\le D_0\sqrt m\bigr)\ \ge c/\sqrt m           \tag{4}
\]
for all large \(m\).

Here are the source and the uniformity details. Code \(F\) by the full two-sided Bernoulli shift on \(b\) symbols: the point \(u\) is the limit of \(g_{A_0}\circ\cdots\circ g_{A_{k-1}}(0)\), and applying \(F\) shifts this code. The function \(\phi(u)\) is Hölder, centered, and not a coboundary (the all-zero fixed code has value 1; equivalently the stationary asymptotic variance is \(1/2\) by the martingale difference identity in the opposite direction). The uniform Bernoulli law is a Gibbs law for constant potential on this mixing shift. Apply Grama–Quint–Xiao to this observable in the shift and its inverse, using their [Corollaries 1.4 and 1.6](https://arxiv.org/pdf/2110.09838#page=4) and [Theorem 3.1, (3.2)](https://arxiv.org/pdf/2110.09838#page=16) in the two presentations. In each direction the integral over any fixed buffer interval of survival probability is \(O(m^{-1/2})\); a fixed interval far enough to the right has a positive harmonic integral, since \(V(t)\ge\max(t-c,0)\). For such an interval, the integrated probability with endpoint in a fixed positive interval times \(\sqrt m\) is also bounded below by \(c/\sqrt m\), by the Rayleigh factor. The integrated upper estimate over \([H+1,H+2]\) bounds survival at \(H\) by monotonicity. For the lower bound choose \(H\) as the right endpoint of a common interval with positive harmonic integral and again use monotonicity, this time with the endpoint event unchanged. This gives (4) without the maximum condition in both stationary directions, and gives (3) for stationary starts. Comparison with an independent uniform start on the same labels by (1) proves (3) for arbitrary \(x\), increasing the buffer by at most \(\pi\).

To impose the upper maximum in (4), for a stationary block with chosen reading order let \(t_j=\lfloor 2^{-j}m\rfloor\) until it becomes zero. Let \(D_j\) be the largest absolute partial sum within the segment after \(t_{j+1}\) and through \(t_j\), measured from that segment's start in the chosen reading. If \(\max Z_k>D\sqrt m\), some \(D_j>c_0 D\sqrt m\,2^{-j/4}\) for \(c_0=1-2^{-1/4}\), since any partial sum is bounded above by \(\sum_jD_j\). Survival to \(m\) requires survival to the prefix endpoint \(t_{j+1}\). Reset this prefix and the indicated segment from deterministic starts, using their disjoint label sets, even when the reading order is reversed. By (1), the survival implication on the reset prefix uses buffer \(H+\pi\), and the reset \(D_j\) differs from the actual one by at most \(\pi\). For all sufficiently large fixed \(D\), the displayed threshold exceeds \(2\pi\) for every nonempty segment and \(m\ge1\). Equations (2)–(3) and independence of the reset blocks give
\[
 \begin{split}
 \mathbb P(\min_{k\le m}Z_k\ge-H,\ \max_{k\le m}Z_k>D\sqrt m)
 &\le C_H\sum_{j\ge0}(t_{j+1}+1)^{-1/2}
                  \exp[-c_1D^2\,2^{j/2}]\\
 &\le \frac{C'_H}{\sqrt m}\sum_{j\ge0}
                  2^{j/2}\exp[-c_1D^2\,2^{j/2}].
 \end{split}
\]
Only the nonempty segments are included in the first sum; use their length at most \(m2^{-j}\) and \(t_{j+1}+1>m2^{-j-1}\). The last series tends to zero as \(D\to\infty\). Subtracting from the preceding stationary lower bound proves (4).

Finally, an all-zero word of \(K\) successive branch labels gives nonnegative generated increments and total at least \((K-1)/\sqrt2\) from *every* start, because \(g_0(u)=u/b\). Choose \(K\) fixed with this total \(>H+\pi+1\). For forward survival place the word first; for reverse survival place it last (and read it backward). The remaining labels satisfy the stationary buffered event (4) with probability at least \(c/\sqrt m\) after furnishing an independent uniform reset start, and (1) transfers that event to the actual block behind the buffer. This proves uniformly for both directions and all starts
\[
        {\mathbb P}_x(Z_j\ge0\text{ for }j\le m)
                      \asymp (m+1)^{-1/2}.                    \tag{5}
\]
For bounded \(m\) the all-zero word itself gives a uniform positive lower bound. Partial sums inside the padding word are nonnegative in either reading. We use only weak inequalities in these uniform estimates, so there is no exceptional boundary start.

## 3. Uniform probability of a two-ended bridge

Let \(q_m(x)\) denote the forward probability in (5), and \(B_m(x)\) the probability that a generated block started from \(x\) has every partial sum between its initial value 0 and its terminal value. Then
\[
 B_m(x)\le C/(m+1)\quad(m\ge0),\qquad
 B_m(x)\ge c/m\quad(m\text{ sufficiently large}),             \tag{6}
\]
uniformly in \(x\). For the upper bound split into halves. The first must survive forward; condition on its full history and use (3) in reverse for the last half, starting from the actual state at the split. Multiply the two upper bounds; use the trivial bound for \(m\le1\).

For the lower bound split into three consecutive blocks of lengths \(m/3+O(1)\). In the first block use the first-\(K\) zero-label pad and then the forward stationary event (4) on the remaining reset block. In the last block use the last-\(K\) zero-label pad and the reverse stationary event (4) on the preceding reset block, read backward. The reset starts for these two events are independent auxiliary uniforms. Each event including its pad has probability at least \(c/\sqrt m\), and the two events use disjoint label sets and independent auxiliary seeds. By (1) the actual outer paths are nonnegative when read from the corresponding outer ends, each total is at least \(a\sqrt m\) for some \(a>0\), and their partial sums in these readings have maxima at most \(D\sqrt m\) for some finite \(D\); these constants absorb the fixed pads and bounded reset errors.

Let the middle length be \(L\). From a deterministic reset start, the middle path has probability bounded below of lying within \(\delta\sqrt m\) of the line \(j\mapsto J(j/L)\sqrt m\), \(0\le j\le L\), for each fixed \(J,\delta>0\). This follows from the functional CLT of §1, \(L/m\to1/3\), and full support of Brownian motion in the space of continuous paths starting at zero. This event uses only the middle labels and is independent of the two outer events. Taking \(J=2D+1\) and \(0<\delta<a/10\), the actual middle partial sums \(W_j\) lie within \(2\delta\sqrt m\) of that line for large \(m\) by (1).

Let \(A\) and \(B\) be the two outer totals and \(T=A+W_L+B\) the total height. It exceeds \(D\sqrt m\). The prefix stays in \([0,D\sqrt m]\) and the suffix stays in \([T-D\sqrt m,T]\) by the two outer events. Along the middle block, \(A+W_j\ge A-2\delta\sqrt m>0\) and \(W_j-W_L\le4\delta\sqrt m<B\), so the heights also stay in \([0,T]\). This proves the bridge on the intersection of the three independent reset/padding events. Its probability is at least \(c/m\), uniformly for the actual initial state. The extra auxiliary uniforms do not alter the law of the actual walk; they only witness events implying the required inequalities. This completes (6).

## 4. First-cut conditioning

In the generated order write \(N_n\) for the number of cuts including both endpoints. For a fixed \(j\), the prefix must have its maximum at \(j\), an event of probability \(\asymp(j+1)^{-1/2}\) by (5) in reverse. Conditional on the full prefix, the future is a fresh block from \(U_j\); its forward survival probability is \(q_{n-j}(U_j)\), uniformly \(\asymp(n-j+1)^{-1/2}\). Consequently
\[
        \mathbb P(j\text{ is a cut})\asymp
          [(j+1)(n-j+1)]^{-1/2},\qquad \mathbb EN_n\asymp1.   \tag{7}
\]
The constants are independent of \(n,j\).

Conditional on the first cut being at \(j\) and on the generating prefix through \(j\), the future has exactly the law of a forward meander of length \(m=n-j\) started at \(U_j\), i.e. its generated block conditioned to have nonnegative partial sums. Indeed, once \(j\) is a cut, an earlier cut of the prefix remains a global cut because all values after \(j\) are at least \(S_j\). Thus the requirement excluding earlier cuts is entirely a prefix event, and the Markov property applies to the future.

For a meander of length \(m\) started at \(x\), the conditional probability of an additional cut at displacement \(\ell\ge1\) is
\[
 \frac{\mathbb E_x[
       \mathbf1_{\{\text{first }\ell\text{ increments form a bridge}\}}\,
                       q_{m-\ell}(U_\ell)]}{q_m(x)} .
\]
This is an exact Markov splitting at \(\ell\). By (5)–(6) its value is at most \(C(\ell+1)^{-1}\sqrt{(m+1)/(m-\ell+1)}\), with a corresponding lower bound for sufficiently large \(\ell\). The sum over \(\ell\le m/2\) has harmonic size \(\log(m+2)\), and the remaining upper sum is \(O(1)\). Uniformly in \(m,x\), the conditional expected number of cuts including the first is therefore \(\asymp\log(m+2)\).

Together with the lower expectation in (7) and the upper conditional mean, this gives \(\mathbb P(N_n>0)\gtrsim 1/\log n\). Conversely, on first cuts with remaining length \(m\ge n^{1/2}\), the lower conditional mean is \(\gtrsim\log n\), so (7) bounds their probability by \(C/\log n\). The remaining first cuts have probability bounded by the expected number of cuts in the last \(\lceil n^{1/2}\rceil\) time steps, \(O(n^{-1/4})\) by (7). This proves the other bound. Each endpoint contributes only \(O(n^{-1/2})\); the conversion from normalized angular probability to Lebesgue measure is the fixed factor \(2\pi\).