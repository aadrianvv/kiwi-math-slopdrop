# The exact lower envelope of occupation in a local-time-iterated random walk

**Research draft, 19 December 2026.** Csáki, Csörgő, Földes and Révész studied this walk in [*On the occupation time of an iterated process having no local time*, Stochastic Processes and their Applications 70 (1997), 199–217](https://doi.org/10.1016/S0304-4149(97)00058-6). In the [coauthors' Révész memorial survey, §2, equation (2.7), author PDF p. 13](https://arxiv.org/pdf/2310.16163#page=13), they explicitly recall their conjecture that their lower bound \(\beta\) for the normalized liminf of maximal occupation is actually an equality. We prove that equality. More generally the full ranked occupation sequence is uniformly close, pathwise and at every time, to the ranked excursion lengths of the clock walk. The classical exact lower envelopes for the sums of the largest \(k\) clock excursions therefore transfer to the sums of the \(k\) largest occupations.

## 1. Statement

Let \(S_1,S_2\) be independent ordinary simple symmetric walks on \(\mathbb Z\), started from zero. The clock \(\xi_2(j)=\#\{1\le i\le j:S_2(i)=0\}\) does not count time zero, and \(R(j)=S_1(\xi_2(j-1))\) for \(j\ge1\). Write \(O(x,n)=\#\{1\le j\le n:R(j)=x\}\). Let \(O_{(1)}(n)\ge O_{(2)}(n)\ge\cdots\) be the ranked site occupations, and \(T_{(1)}(n)\ge T_{(2)}(n)\ge\cdots\) the ranked lengths of the \(S_2\) excursions in \([0,n]\), including the **truncated current excursion**, both lists padded with zeros.

**Theorem.** For every \(\varepsilon>0\), almost surely
\[
  \sup_{j\ge1}|O_{(j)}(n)-T_{(j)}(n)|
                     =O(n^{3/4+\varepsilon}),\qquad
  \sum_{j\ge1}|O_{(j)}(n)-T_{(j)}(n)|
                     =O(n^{7/8+\varepsilon}).
 \tag{1}
\]
In particular, for every fixed \(k\ge1\),
\[
  \liminf_{n\to\infty}\frac{\log\log n}{n}
                    \sum_{j=1}^k O_{(j)}(n)=k\beta
                    \quad\text{a.s.},\qquad
  \sum_{\ell=1}^\infty\frac{\beta^\ell}{\ell!(2\ell-1)}=1.
 \tag{2}
\]
Here \(\beta\) is the unique positive root (approximately \(0.85403\)). At \(k=1\), this is exactly the conjectured equality in their (2.7). The sharp constants for the excursion lengths, not occupations, are due to [Csáki–Erdős–Révész (1985), Theorems 1–2 and (1.5)–(1.6)](https://link.springer.com/content/pdf/10.1007/BF00532646.pdf#page=3). No optimality for the two error exponents in (1) is claimed.

## 2. A pathwise comparison for dyadic numbers of slots

Let \(0=\rho_0<\rho_1<\rho_2<\cdots\) be the return epochs of \(S_2\), with iid durations \(D_i=\rho_i-\rho_{i-1}\), \(i\ge1\). The one-dimensional first-return law gives constants \(c,C>0\) such that \(c t^{-1/2}\le\Pr(D_1>t)\le C t^{-1/2}\) for \(t\ge1\) (for example \(\Pr(D_1>2m)=\binom{2m}{m}4^{-m}\)). For \(k\in\{\rho_{i-1}+1,\ldots,\rho_i\}\), \(\xi_2(k-1)=i-1\); thus the label of the \(i\)-th excursion slot is \(Y_i=S_1(i-1)\) throughout. The label walk is independent of every duration. This also verifies the occupation identity directly with the time convention of the conjecture; compare the authors' analogous representation in [Csáki–Földes–Shi, *Our joint work with Miklós Csörgő*, §3.2, (3.13)](https://www.math.csi.cuny.edu/~foldes/pdf/Ourjointwork.pdf#page=13).

Fix \(0<\eta<1/4\). For the first \(M\) slots, with \(M=2^m\) dyadic, set \(A=M^{3/2+\eta}\) and call a slot large when its **full** \(D_i>A\). The probability of any same-label pair of large slots is at most
\[
  \Pr(D_1>A)^2
    \sum_{1\le i<j\le M}\Pr(S_1(j-i)=0)
 \le C A^{-1} \sum_{d=1}^{M-1}(M-d)d^{-1/2}
 \le C M^{-\eta}.
 \tag{3}
\]
The return bound includes parity zeros. This is summable over dyadic \(M\); eventually all large labels are distinct.

Write \(Z_i=D_i\mathbf1_{\{D_i\le A\}}\) and \(N_M(x)=\sum_{i=1}^M\mathbf1_{\{Y_i=x\}}\). Almost surely eventually \(\sup_x N_M(x)\le C_0\sqrt M\log M\) on this mesh. Indeed after a first hit of \(x\), all the \(h-1\) interreturn durations must each be at most \(M\) to reach \(h\) visits by \(M\). The tail bound above applies to \(S_1\) too, so \(\Pr(N_M(x)\ge h)\le(1-c/\sqrt M)^{h-1}\). Union over \(|x|\le M\) and choose \(h=\lceil C_0\sqrt M\log M\rceil\) with \(C_0\) large.

Since \(\mathbb EZ_i\le\mathbb E(D_i\wedge A)\le C\sqrt A\), convexity on \([0,1]\) gives \(\mathbb E e^{Z_i/A}\le1+C/\sqrt A\). Conditionally on the label path with the above multiplicity bound, for each \(x\) the moment of \(\exp(A^{-1}\sum_{Y_i=x}Z_i)\) is at most \(\exp(C N_M(x)/\sqrt A)\le2\) for large \(M\). Exponential Markov and a union over the at most \(2M+1\) labels show that \(\sup_x\sum_{Y_i=x}Z_i\le C_1 A\log M\) eventually almost surely on the dyadic mesh: the probabilities of label-path exceptions were already summable, and on the complementary event the conditional bound is summable. The same moment over all slots shows
\[
   \Pr\!\left(\sum_{i=1}^M Z_i>C_2M\sqrt A\right)
       \le \exp(-c_1M/\sqrt A)
\]
for \(C_2\) large, which is summable since \(M/\sqrt A=M^{1/4-\eta/2}\). Thus we have simultaneously eventual bounds on each site's small-slot mass and on the total small-slot mass.

## 3. Every physical horizon, including the unfinished excursion

For a given \(n\), set \(q=\max\{j:\rho_j\le n\}\) and include slots \(1,\ldots,q+1\), with observed masses \(W_i=D_i\) for \(i\le q\) and \(W_{q+1}=n-\rho_q\) (which may be zero). Take \(M\) to be the least dyadic integer at least \(q+1\), with the preceding cutoff \(A\). Call an observed slot large according to its **full** \(D_i\), not according to \(W_i\). Thus a possibly short unfinished piece of a large slot is still included with the large slots, with its correct observed mass. Small-slot observed masses are bounded by \(Z_i\), and every large-slot label is different from the other large-slot labels by (3). The ranked list \(B\) of observed large-slot masses (with zeros appended) is therefore also exactly the ranked list of site masses after deleting the small slots.

Adding the small observed masses to sites raises every coordinate before rearrangement by at most \(C_1 A\log M\), so raises every decreasing order statistic by at most that amount. Adding the small observed slots to the raw list is the same as putting these values into slots previously set to zero; thus its decreasing order statistics rise by at most \(A\). Both assertions use monotonicity and the 1-Lipschitz property of finite decreasing rearrangement in the sup norm, with zeros padded. Both finished ranked lists coordinatewise dominate \(B\); each has total increment \(\sum_{D_i\le A}W_i\le C_2 M\sqrt A\) relative to \(B\). Hence the two norms of the difference are bounded respectively by \(C_1 A\log M+A\) and \(2C_2M\sqrt A\). These comparisons hold simultaneously at every physical horizon with this dyadic slot bound, irrespective of how much of the last excursion has elapsed.

For any \(\zeta>0\), \(\rho_q\ge q^{2-\zeta}\) eventually almost surely. For example, on a dyadic mesh the chance that none of the first \(m\) durations exceeds \(m^{2-\zeta/2}\) is at most \(\exp(-c m^{\zeta/4})\); use monotonicity and the power margin between consecutive mesh points. Thus \(n\ge\rho_q\ge q^{2-\zeta}\) eventually. Since \(M<2(q+1)\), the two error bounds are \(O(M^{3/2+\eta}\log M)\) and \(O(M^{7/4+\eta/2})\); by taking \(\eta,\zeta\) sufficiently small this proves (1), simultaneously for all \(\varepsilon>0\) by a countable intersection. Finally for any fixed \(k\), multiplying the sup-norm error by \(k\log\log n/n\) gives \(o(1)\). The classical ranked excursion envelope in Theorem 2 of Csáki–Erdős–Révész uses exactly the terminal truncated length used here, so gives (2).
