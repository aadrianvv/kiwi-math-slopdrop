# The \(k\)-cover conjecture fails on a sticky directed cycle

[Chan–Ding–Li, *Learning and Testing Irreducible Markov Chains via the \(k\)-cover Time*, ALT 2021, §5, p. 17](https://proceedings.mlr.press/v132/chan21a/chan21a.pdf#page=17) conjecture \(t_{\mathrm{cov}}^{(k)}=\Theta(t_{\mathrm{cov}}+k/\pi_*)\) for all finite irreducible chains, where \(\pi_*\) is the smallest stationary mass and the constants are absolute. Their Theorems 13 and 19 give the comparable lower bound and the reversible result; Theorem 22 allows a logarithmic loss for arbitrary irreducible chains. We disprove the conjecture even on an aperiodic, transitive chain with uniform stationary law. The proof gives the exact leading slowdown for a specific family; the [universal companion](chan-ding-li-k-cover-sharp-universal-loss.md) obtains matching order for the worst loss. Targeted searches for this conjecture and for the directed-cycle multiple-cover example located no earlier answer.

**Theorem.** On the directed cycle of \(n\ge3\) sites, at each step remain put with probability \(1-1/n\) and advance one site with probability \(1/n\). For \(k=n\), from every start,
\[
 \frac{\tau_{\mathrm{cov}}^{(n)}}{n^2\log n/\log\log n}\longrightarrow 1
 \quad\text{in probability},\qquad
 t_{\mathrm{cov}}^{(n)}\sim n^2\frac{\log n}{\log\log n}.
\]
In this family \(\pi_*=1/n\), \(t_{\mathrm{cov}}=n(n-1)+O(1)\). In particular
\[
  \frac{t_{\mathrm{cov}}^{(n)}}{t_{\mathrm{cov}}+n/\pi_*}
  \sim \frac{\log n}{2\log\log n}.
\]
Thus no uniform \((\log n)^{1-\varepsilon}\) loss, with fixed \(\varepsilon>0\), can replace the logarithmic loss in the general upper bound.

## 1. The minimum lap count is a maximum of independent binomials

More generally let the advancement probability be \(p\in(0,1]\). Count observations starting with the initial state for now. At each site preassign an infinite independent sequence of Bernoulli\((p)\) flags, using the next flag on each observation of that site to decide whether to advance after this observation. This exactly generates the Markov chain. Fix a start and number sites \(1,\ldots,n\) in order from it. Write \(G_{i,j}\) for the number of observations at site \(i\) during lap \(j\), including the observation whose flag advances to the next site. These are mutually independent geometric random variables on \(1,2,\ldots\), of mean \(1/p\).

Let \(L_j=\sum_i G_{i,j}\) and \(W_m=\sum_{j=1}^m L_j\), \(W_0=0\). The first \(W_m\) observations, at times \(0,\ldots,W_m-1\), are exactly the first \(m\) full laps. Site \(i\) first accumulates \(k\) observations on the lap
\[
 M_i=1+B_i,\qquad
 B_i=\#\{\text{advance flags among the first \(k-1\) observations at site \(i\)}\}.
\]
In particular the \(B_i\) are independent \(\operatorname{Bin}(k-1,p)\). With \(M=\max_i M_i\), the observation index (time zero included) at which all counts reach \(k\) satisfies
\[
                   W_{M-1}\le \tau_{\mathrm{cov}}^{(k)}\le W_M-1.                 \tag{1}
\]
Yes, \(M\) and the lap lengths are dependent. The predictable fact needed for the clock is that \(\{M\ge j\}\) depends only on the first \(j-1\) laps: it is the event that not all counts have reached \(k\) by then. Consequently, since \(M\le k\),
\[
                                 E W_M=\frac n p\, E M.                         \tag{2}
\]
Their §2.2 counts observations \(X_1,\ldots,X_t\) instead. Conditional on \(X_1\) our calculation then applies with clock shifted by one, and by rotation its law does not depend on \(X_1\). This changes the displayed started-at-time-zero expectation by exactly one, with no change to the result. For \(k=1\) with time-zero counting, arrival for the first time at the last site takes \(n-1\) independent geometric holds, so \(t_{\mathrm{cov}}=(n-1)/p\).

## 2. Maximal binomial and physical clock at \(p=1/n,\ k=n\)

Write \(B\sim\operatorname{Bin}(n-1,1/n)\), \(b_n=\log n/\log\log n\). For \(r\to\infty\), \(r=o(\sqrt n)\), the binomial mass at \(r\) is \((1+o(1)) e^{-1}/r!\) by the elementary product formula. Successive mass ratios above \(r\) are at most \(1/(r+1)\), so in this range \(\Pr(B\ge r)\sim e^{-1}/r!\). For every integer \(r\ge1\) we also have \(\Pr(B\ge r)\le E\binom Br\le1/r!\).

Thus at \(r_\pm=\lfloor(1\pm\varepsilon)b_n\rfloor\) with fixed \(0<\varepsilon<1\), Stirling's formula gives \(n\Pr(B\ge r_-)\to\infty\) and \(n/r_+!\to0\). Independence and the union bound show \(M/b_n\to1\) in probability. The upper expectation tail is at most \(n\sum_{r>r_+}1/r!=o(1)\), so \(E M\sim b_n\) as well.

For the removed last lap in (1), at \(p=1/n\) the geometric moment \(E e^{G_{i,j}/(2n)}\) is bounded by an absolute \(C\) (use \((1-p)e^{p/2}\le e^{-p/2}\)). Hence
\[
 \Pr\bigl(\max_{j\le n}L_j>t\bigr)\le n C^n e^{-t/(2n)},\qquad
 E L_M\le E\max_{j\le n}L_j=O(n^2)
\]
by integrating with the right side truncated at one. Combining (1)–(2) gives the mean asymptotic. For the probability assertion, take \(J=\lceil2b_n\rceil\). The centered partial sums \(W_j-n^2j\) have variance at \(J\) of order \(Jn^3\). The \(L^2\) maximal inequality gives \(\max_{j\le J}|W_j/n^2-j|=o_P(1)\), and \(M\le J\) with probability tending to one. Inserting these estimates in (1) proves the stated convergence. There is no assertion that the last partially used lap is independent of \(M\).

## 3. A complementary elementary upper bound

One can keep the logarithmic factor off the \(k/\pi_*\) term for all finite irreducible chains:
\[
                 t_{\mathrm{cov}}^{(k)}
                 \le C\bigl(k/\pi_*+t_{\mathrm{cov}}\log(n+1)\bigr).             \tag{3}
\]
Here is a direct refinement of the return-time argument in their §5.1, rather than a second conjecture resolution. Start counts at time zero. Set \(H=1+t_{\mathrm{cov}}\); every hitting time has mean at most \(t_{\mathrm{cov}}\) from any state, and from state \(i\) the first positive return \(R\) has mean \(1/\pi_i\le H\). For \(D\) a hitting time or such a return time, at any integer \(r\ge0\), on survival past \(r\), its remaining mean conditional on the chain through time \(r\) is at most \(H\). At \(r=0\) this uses the mean just stated, and for \(r\ge1\) the remaining time is a hit. For \(m=\lceil2H\rceil\) it follows that \(\Pr(D>r+jm)\le2^{-j}\Pr(D>r)\). The discrete tail-sum identity therefore gives, for \(0<\lambda\le c/H\),
\[
 \begin{split}
 E(e^{\lambda D}-1)
   &=(e^\lambda-1)\sum_{r\ge0}e^{\lambda r}\Pr(D>r)\\
   &\le C\lambda\sum_{r=0}^{m-1}\Pr(D>r)
   \le C\lambda E D,
 \end{split}
\]
since \(e^{\lambda m}/2\) is bounded strictly below one. From any start, the time of the \(k\)-th observation of \(i\) is a first hit plus \(k-1\) independent return times by the strong Markov property. Its moment generating function is thus at most \(\exp(C\lambda[H+k/\pi_*])\). A union and integration bound with \(\lambda=c/H\) gives (3); \(H\le2t_{\mathrm{cov}}\) if \(n\ge2\), and the singleton is immediate. The exact universal order beyond (3) is determined in the companion.