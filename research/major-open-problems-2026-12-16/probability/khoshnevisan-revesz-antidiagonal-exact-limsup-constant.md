# The antidiagonal maximum has exact almost-sure constant one

Research draft, 19 December 2026. In the two-parameter symmetric sign walk \(S(i,j)=\sum_{u\le i,v\le j}X_{u,v}\) of [Khoshnevisan–Révész 2010, §4 Question 2 and (4.2)](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=17), let \(D_N=\#\{1\le i<N:S(i,N-i)=0\}\). Then
\[
                     \boxed{\quad
   \limsup_{N\to\infty}\frac{D_N\log\log N}{\log N}=1
                     \quad\text{almost surely.}\quad}                \tag{1}
\]
The possible deterministic axis term does not affect (1). In particular the requested exponent \(\limsup\log D_N/\log\log N\) equals 1. The authors state the exponent upper bound; their question does not propose a normalized constant. The lower bound 1 in (1) is already established in the [same-project triangle reservoir proof](./khoshnevisan-revesz-antidiagonal-triangle-reservoir-and-factorial-upper.md), independently of the separate same-project four-cycle proof. This short companion gives the exact upper constant in place of the earlier factorial upper constant 2. It also uses the quantitative occupation argument of the [positive antidiagonal sheet local-time companion](./khoshnevisan-revesz-antidiagonal-local-time-positive.md), a different clause of the source. No further-order term or typical-count law is asserted here.

## 1. Only a bounded number of exact zeros need be removed

Use positive integers \(n\) on the dyadic sequence, all \(N\in[n,2n]\), and a common integer \(\Delta=\lfloor n^\beta\rfloor\) with \(3/4<\beta<1\). Given any fixed number \(k\) of positions \(0<i_1<\cdots<i_k<N\), write \(i_0=0,i_{k+1}=N\), \(g_j=i_{j+1}-i_j\). The complete-graph Fourier estimate from the preceding triangle companion (its §2) gives, with \(C_k\) depending only on \(k\),
\[
 \Pr\big(S(i_\ell,N-i_\ell)=0,\ 1\le\ell\le k\big)
           \le C_k N^{-(k-1)/2}\prod_{j=0}^k g_j^{-1/2}.             \tag{2}
\]
Recall the reason: the row/column bands have \(g_a g_b\) signs contributing to exactly the selected sums \(a+1,\ldots,b\). Cumulative Fourier angles give the product of \(|\cos(\phi_a-\phi_b)|^{g_ag_b}\) over all \(a<b\); choosing a weighted circular medoid bounds the integral by \(C^kN^{-k/2}\big(\sum\sqrt{g_j}\big)\prod g_j^{-1/2}\). The bound does not require checking parity for the chosen positions, as disallowed parities only make the probability zero.

If we prescribe \(r\le k\) of the gaps to be at most \(\Delta\), the sum of (2) over positive compositions of \(N\) has upper bound \(C_k(\Delta/N)^{r/2}\). Indeed each short gap contributes \(\sum_{g\le\Delta}g^{-1/2}\le2\sqrt\Delta\). The remaining \(k+1-r\ge1\) gaps sum to a number in \([N-r\Delta,N]\); their weighted composition count is at most \(C_k N^{(k-1-r)/2}\). For two or more gaps this follows from the coefficients of \(C z(1-z)^{-1/2}\) (as in the companion); for one gap it is just the inverse square root of that number.

Choose a fixed integer \(r\) with \(r(1-\beta)/2>1\). If at least \(r\) exact zeros lie at \(i<\Delta\), take \(r\) of them; the first \(r\) gaps are short, so this event has probability at most \(C_r(\Delta/N)^{r/2}\). The reflected endpoint \(N-i<\Delta\) is identical. If the increasing list of all exact zero indices has at least \(r\) adjacent gaps \(<\Delta\), retain the endpoints of \(r\) chosen short adjacent gaps. The new list has \(k\in[r+1,2r]\) positions, and those \(r\) gaps are still consecutive in that list. Sum over the finitely many \(k\) and gap patterns and use the same bound. The union over \(N\in[n,2n]\) is \(O(n^{1-r(1-\beta)/2})\), summable on the dyadic sequence. Consequently almost surely eventually, on every tested antidiagonal, deleting at most \(3r\) zeros suffices to leave only sites with \(i,N-i\ge\Delta\) and mutual gaps at least \(\Delta\). To see this last spacing assertion, from each maximal component of the original sorted list joined by short adjacent gaps retain just one index; the number removed is at most the original number of short gaps.

## 2. Uniform thick-band bound

For every fixed \(a>0\), the probabilities of the following bad events are summable over dyadic \(n\):
\[
        \max_{n\le N\le2n}\#\{1\le i<N: |S(i,N-i)|\le\Delta\}
                                      >\Delta(\log n)^a.             \tag{3}
\]
Any fixed positive factor in front of the threshold has the same property. Here is a quantitative derivation using the sheet on the scale of this block. By [Khoshnevisan–Révész–Shi 2005, equation (3.7), author PDF p. 8](https://www.math.utah.edu/~davar/PPT/ARCHIVES/crossings.pdf#page=8), the full rectangular sign walk can be coupled to an ordinary Brownian sheet \(B\) with
\[
 \Pr\!\left(\max_{i,j\le2n}|S(i,j)-B(i,j)|>\Delta\right)
 \le C n^2\exp[-c\Delta^2/(n\log^2(2n)+\Delta\log(2n))].
\]
This is their independent-row KMT coupling and is more than sufficient for summability. Write \(W(s,t)=B(ns,nt)/n\), a standard sheet in law on \([0,2]^2\), \(h=\Delta/n\). Its \(1/4\)-Hölder norm and supremum have moments of every finite order. For example, for a large fixed moment exponent \(p\), the \(L^p\) maximum grid-neighbor increment at dyadic mesh \(2^{-j}\) in parameter dimension two is \(\le C_p 2^{(2/p-1/2)j}\) by Gaussian increments and counting. The weighted dyadic sum with weight \(2^{j/4}\) controls the modulus and has finite \(L^p\) norm for \(p>8\); taking larger \(p\) gives all lower moments. Thus the probability that the modulus over distances \(2/n\) exceeds \(h\) is summable (use \(\beta>3/4\)).

For \(t\in[1,2]\) and \(v\in[0,1]\), put \(Y_t(v)=W(tv,t(1-v))/t\). If a sign count hit is in the band, then throughout the interval of length \(1/n\) following its index \(i/n\) on the continuous antidiagonal, the absolute value of \(W(s,t-s)\) is at most \(3h\), on the two preceding good events. These intervals are disjoint for distinct indices. For a fixed nonnegative smooth \(g\) with compact support and \(g\ge\mathbf1_{[-3,3]}\), the ratio of the band count at \(N\) to \(\Delta\) is therefore at most \(2\sup_{t\in[1,2]}F_h(t)\), where
\[
                             F_h(t)=h^{-1}\int_0^1 g(Y_t(v)/h)\,dv .
\]

We use the following uniform moment refinement of the sheet local-time companion:
\[
                       \left\|\sup_t F_h(t)\right\|_{p}\le C_{p,g}
                         \quad(0<h<h_0)                             \tag{4}
\]
for arbitrarily large even \(p\). Indeed, by §§1–2 of that companion the fixed-parameter local times \(J(t)\) at zero have a continuous version, uniform fixed-parameter \(L^p\) norms, increment norm at most \(C_p|t-t'|^{1/10}\), and \(\|F_h(t)-(\int g)J(t)\|_p\le C_{p,g}\sqrt h\). These estimates come from the Brownian-bridge Tanaka local time on two bounded-drift halves and the \(L^p\) modulus of \(Y_t\). The dyadic chaining bound for \(J\) uses \(\sum_j 2^{(1/p-1/10)j}<\infty\), so its supremum has finite \(L^p\) norm for \(p>10\). On a mesh of width \(h^{12}\) the \(L^p\) norm of the maximum smoothing error is at most \(C h^{1/2-12/p}\). Off that mesh, the \(1/4\)-Hölder modulus of the sheet and the Lipschitz rescaling of its time parameter give a smoothing increment bounded by \(C_g h^{-2}h^{3}K\), where \(K\) has finite \(L^p\) norm by the preceding Gaussian argument. This proves (4) for \(p>24\), with no asymptotic dependence on the particular \(n\)-scale sheet realization. Apply Markov to (4) with \(a p>1\). Along dyadic \(n\), this error and the coupling/modulus errors sum, proving (3).

## 3. First-bad filtration test and the sharp upper constant

For any of the \(N\) in the current block, let \(J_N=\{i:\Delta\le i\le N-\Delta\}\) and reveal the signs in \(\mathcal F_{N-\Delta}=\sigma(X_{u,v}:u+v\le N-\Delta)\). For \(i\in J_N\), its remaining triangle \(T_i\) has precisely \(\Delta(\Delta+1)/2\) signs. Two such triangles are disjoint if their indices differ by at least \(\Delta\). Conditional on \(\mathcal F_{N-\Delta}\), let \(q_i\) be the exact-zero probability at \(i\) and put \(Q_N=\sum_{i\in J_N}q_i\). Also let \(B_N^0\) be the band count restricted to \(J_N\) and \(\mu_N=\mathbb E(B_N^0\mid\mathcal F_{N-\Delta})\).

For every possible translated base sum, the conditional band probability is at least \(c\Delta q_i\). To see this, if the absolute target for the triangle is at least \(\Delta\) and has an attainable exact mass, use the \(\gtrsim\Delta\) parity-allowed values within \(\Delta\) in the direction toward zero. Their masses are at least the exact mass by binomial unimodality. If the absolute target is smaller than \(\Delta\), the band includes one of the half-bands from zero to \(\pm\Delta\), which has positive uniformly bounded-below probability because the triangle variance is of order \(\Delta^2\). The exact mass is at most \(C/\Delta\). If the target is impossible, \(q_i=0\) and the claim is immediate. Therefore \(\mu_N\ge c\Delta Q_N\). Moreover
\[
             \operatorname{Var}(B_N^0\mid\mathcal F_{N-\Delta})
                                    \le (2\Delta+1)\mu_N.
\]
Use conditional independence at distance \(\ge\Delta\), and bound the covariance of any overlapping pair by its first indicator's conditional mean. On \(Q_N>(\log n)^a\), Chebyshev gives conditional probability at least \(1/2\), for all large \(n\), of \(B_N^0\ge(c/2)\Delta(\log n)^a\).

Avoid a union loss on this comparison. For the **first** \(N\in[n,2n]\) with \(Q_N>(\log n)^a\), the event that the selected index is exactly \(N\) is \(\mathcal F_{N-\Delta}\)-measurable, since all preceding base sigma fields are included. Summing the conditional inequality over this first selection yields
\[
 \Pr\!\left(\max_{n\le N\le2n}Q_N>(\log n)^a\right)
 \le 2\Pr\!\left(\max_{n\le N\le2n}B_N^0\ge(c/2)\Delta(\log n)^a\right).
\]
In particular these probabilities are summable by (3). No simultaneous independence between different antidiagonals is required.

For a fixed \(N\), conditional on its base filtration every \(\Delta\)-separated choice of \(k\) test indices has joint exact-zero probability equal to the product of its \(q_i\)'s. Summing over these choices is bounded by \(Q_N^k/k!\), by expanding the power and dropping the separation constraint in the deterministic sum. Thus the probability of \(k\) separated zeros at any \(N\in[n,2n]\) on the event that its own \(Q_N\le(\log n)^a\) is at most \(2n(\log n)^{ak}/k!\). Choose \(k=\lceil(1+\varepsilon)\log n/\log\log n\rceil\) and \(a>0\) so small that \((1-a)(1+\varepsilon)>1\). Stirling gives \(2n(\log n)^{ak}/k!=O(n^{-c_\varepsilon})\) for a positive \(c_\varepsilon\), summable along dyadic \(n\). Apply Borel–Cantelli also to the preceding estimate for \(Q_N\) and use the bounded deletions from §1. Almost surely for all large \(n\), every \(N\in[n,2n]\) has \(D_N\le k+3r\). The dyadic normalizations agree uniformly on each block; send rational \(\varepsilon\downarrow0\) to get the upper constant 1 in (1).
