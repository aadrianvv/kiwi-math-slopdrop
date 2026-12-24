# Two-parameter walk antidiagonals: disjoint triangle proof of the lower limit, and a factorial upper bound

Research companion, 19 December 2026. [Khoshnevisan–Révész, *Zeros of a two-parameter random walk*, §4 Question 2 and (4.2), author-final PDF p. 17](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=17) asked if the almost-sure limsup of \(\log D_N/\log\log N\) is strictly between zero and infinity, and state there that \(D_N\le(\log N)^{1+o(1)}\). Here is an independent lower proof, deliberately distinct from the [four-cycle reservoir proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/khoshnevisan-revesz-antidiagonal-discrete-maximum.md) in the same project, together with a factorial-moment upper estimate. These are one result package, not two closures.

Let \(X_{u,v}\) be independent fair signs on \(\mathbb Z_{>0}^2\), \(S(i,j)=\sum_{u\le i,v\le j}X_{u,v}\), and \(D_N=\#\{1\le i<N:S(i,N-i)=0\}\). Including the deterministic boundary term at \(i=N\) has no effect on the claims. Almost surely
\[
  1\ \le\ \limsup_N\frac{D_N\log\log N}{\log N}\ \le\ 2,\qquad
                   \limsup_N\frac{\log D_N}{\log\log N}=1 .
\]
The lower normalized bound also holds simultaneously at every even integer level using only interior even-even sites. We use \(\log0=-\infty\). No exact normalized constant between 1 and 2 or continuum-count identification is claimed.

## 1. Predictable top-triangle reservoirs

Fix \(0<\kappa<1\) and \(0<\beta<\min(1/3,1-\kappa)\). In the block of even antidiagonals \(N\in[n,2n]\), let \(\Delta=\lfloor n^\beta\rfloor\) and test \(\asymp n/\Delta\) of those even \(N\), spaced by at least \(\Delta\) and at most \(\Delta+2\). The deterministic filtration \(\mathcal F_s\) reveals all signs at \(u+v\le s\). Before test \(N\), expose only \(\mathcal F_{N-\Delta}\); it contains the completed previous tests. For even \(i\) in \([N/4,3N/4]\), let \(S_i^0\) be the sum over its rectangle restricted to \(u+v\le N-\Delta\). Its complementary corner is the set \(T_i\) of pairs with nonnegative deficits \(i-u,(N-i)-v\) whose sum is \(<\Delta\), so \(|T_i|=\Delta(\Delta+1)/2\). We call \(i\) eligible if \(|S_i^0|\le\Delta\).

The number \(H_N\) of eligible sites has expected value of order \(\Delta\). For each \(i\) this uses the binomial mass \(\asymp n^{-1}\) throughout the admissible-parity band \([-\Delta,\Delta]\) of a sum of \(\asymp n^2\) signs. For distinct \(i,i+g\) in the interior, condition on the signs in the first truncated rectangle. The second has a unique part of at least \(cng\) independent fresh signs: it contains the \(g\) rows indexed \(u\in(i,i+g]\), taking \(v\le (N-i-g)-\Delta\), which is at least \(cn\). Its conditional band probability is at most \(C\Delta/\sqrt{ng}\) by the binomial atom bound, uniformly in the conditional translation. The joint eligible probability is consequently at most
\[
                            C\frac{\Delta^2}{n^{3/2}\sqrt g}.
\]
Summation in \(g\le n\) gives \(\mathbb E H_N^2=O(\Delta^2)\); summation restricted to \(g<\Delta\) bounds the expected number of close eligible pairs by \(C\Delta^{5/2}/\sqrt n=o(\Delta)\). Paley–Zygmund, then Markov for the close pairs, show with probability at least a fixed \(c_0>0\) that a deterministic selection rule from the eligible sites retains at least \(c_1\Delta\) sites with all gaps \(\ge\Delta\): delete one endpoint per remaining close pair. Call this the good-reservoir event \(G_N\); it is \(\mathcal F_{N-\Delta}\)-measurable.

On \(G_N\) retain precisely \(\lfloor c_1\Delta\rfloor\) such sites. Their triangles have disjoint row ranges and are independent of \(\mathcal F_{N-\Delta}\). For every even \(m\) with \(|m|\le\Delta\), each \(S_i^0+\sum_{T_i}X\) hits \(m\) with conditional probability at least \(c_2/\Delta\): the translated level has size at most \(2\Delta\), and its parity agrees with the triangle size because \(i,N-i\) are both even. The binomial atom lower bound for sums of \(\asymp\Delta^2\) signs at bounded standard-deviation multiples applies uniformly. Therefore, conditional on the pretest filtration at a good reservoir, at least \(k=\lceil \kappa\log n/\log\log n\rceil\) of these points hit \(m\) with probability at least
\[
                 q_n \ge c_3(c_4/k)^k=n^{-\kappa+o(1)}
\]
where the displayed order is for the explicit lower bound. This uses a single binomial mass of \(k\) successes among \(\lfloor c_1\Delta\rfloor\) independent Bernoulli variables of parameter \(c_2/\Delta\).

Let \(L\asymp n/\Delta\) be the number of tests. Since each is good with probability at least \(c_0\), the total number \(G\le L\) of good tests exceeds \(c_0L/2\) with probability at least a fixed positive constant; take the mean and use boundedness. No independence of the reservoir events is needed. For any one \(m\), let \(A_\ell\) be the event of no successful test through index \(\ell\), and \(G_\ell\) the cumulative number of good tests. The nonnegative process \(\mathbf1_{A_\ell}(1-q_n)^{-G_\ell}\) is a supermartingale in the after-test filtration: condition first on the intermediate pretest filtration, where both the previous information and the new good flag are known, and multiply the conditional failure bound by \((1-q_n)^{-1}\) only on good tests. Thus
\[
                  \Pr(A_L,\ G\ge c_0L/2)\le(1-q_n)^{c_0L/2}.
\]
Since \(Lq_n\ge n^{1-\beta-\kappa+o(1)}\), this failure bound remains \(o(1)\) after union over all even levels \(|m|\le\Delta\). With uniformly positive probability a block therefore contains, for every such level, an antidiagonal having at least \(k\) visits at that level in the even-even interior.

Apply this on dyadic blocks. The probability of infinitely many of these simultaneous block events is at least the uniform lower bound, by continuity of probability for the decreasing sequence of unions of all blocks past each index. Let \(D_N^{\circ}(m)\) count only the even-even interior \([N/4,3N/4]\) at level \(m\). The event that the normalized limsup of \(D_N^\circ(m)\) is at least \(\kappa\) for **every** fixed even integer \(m\) has positive probability by the block events, where the normalizing ratios at \(N\in[n,2n]\) and \(n\) tend uniformly to one. This event is invariant under every finite change of the sign array: for sufficiently large \(N\), all the tested interior rectangles contain the changed entries, so their levels merely translate by the same even integer. Equivalently replace the entries in any finite square by fixed signs without changing the event. Kolmogorov's tail zero-one law promotes its probability to one. Send rational \(\kappa\uparrow1\).

## 2. A complete-graph Fourier bound for the upper tail

Take \(k\) selected antidiagonal coordinates \(0<i_1<\cdots<i_k<N\); put \(i_0=0,i_{k+1}=N\), \(g_a=i_{a+1}-i_a\) for \(0\le a\le k\). Set \(j_r=N-i_r\). A cell in row band \((i_{r-1},i_r]\), column band \((j_{s+1},j_s]\), with \(1\le r\le s\le k\), contributes to precisely the selected sums numbered \(r,\dots,s\). There are \(g_{r-1}g_s\) cells of that type. For other types the sign does not contribute to any selected sum. Apply Fourier inversion, take the absolute value of the integrand, and use cumulative angles \(\phi_s=\theta_1+\cdots+\theta_s\), \(\phi_0=0\). This triangular map preserves torus Haar measure, and \(|\cos|\) has period \(\pi\), so the probability of any specified values of all \(k\) sums is bounded by the normalized \(\pi\)-torus integral of
\[
                      \prod_{0\le a<b\le k}
                                 |\cos(\phi_a-\phi_b)|^{g_a g_b}.
\]
Write \(d_\pi\) for circular distance and \(E=\sum_{a<b}g_a g_b d_\pi(\phi_a,\phi_b)^2\); the integrand is at most \(e^{-cE}\). Set \(B_j=\sum_i g_i d_\pi(\phi_i,\phi_j)^2\). Since \(\sum_j g_jB_j=2E\) and \(\sum_jg_j=N\), \(E\ge (N/2)\min_j B_j\). Hence the integrand is bounded by the sum over \(j\) of \(e^{-cNB_j/2}\). For a fixed \(j\), integrate every other unfixed angle conditional on \(\phi_j\), using \(\int e^{-c N g d_\pi(\phi,\psi)^2/2}\,d\phi\le C/\sqrt{Ng}\) in normalized Haar measure. If \(j\ne0\), integrate \(\phi_j\) last against the same factor from fixed \(\phi_0=0\); if \(j=0\) simply integrate the \(k\) independent factors. This bounds the entire selected-event probability by
\[
 C^k N^{-k/2}\left(\sum_{j=0}^k\sqrt{g_j}\right)
                 \prod_{j=0}^k g_j^{-1/2}
 \ \le\ C^k\sqrt{k+1}\,N^{-(k-1)/2}\prod_{j=0}^k g_j^{-1/2}.
\]

Sum over all positive compositions \(g_0+\cdots+g_k=N\). Coefficientwise, \(\sum_{g\ge1}g^{-1/2}z^g\) is at most \(Cz(1-z)^{-1/2}\), by the central binomial coefficients. The composition sum is at most
\[
 C^{k+1}\frac{\Gamma(N-(k+1)/2)}
                   {\Gamma((k+1)/2)\Gamma(N-k)}
        \le \frac{C^{k+1}N^{(k-1)/2}}{\Gamma((k+1)/2)}
                  \quad(1\le k<N).
\]
For the last inequality, a gamma ratio with positive increment is bounded by the upper argument to that power, integrating the digamma bound \(\psi(x)\le\log x\) (Jensen for a unit-rate gamma variable). Thus
\[
              \mathbb E\binom{D_N}{k}
                   \le \frac{C^k\sqrt{k+1}}{\Gamma((k+1)/2)} .
\]
This also holds for counts at any fixed level other than zero. With \(k=\lceil (2+\varepsilon)\log N/\log\log N\rceil\), Stirling's formula and the factorial Markov bound give a summable upper bound for \(D_N\ge k\). Borel–Cantelli and countable \(\varepsilon\downarrow0\) prove the upper normalized limsup claimed above.
