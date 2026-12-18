# Finite offspring variance suffices for all Brownian-CRT cover-time moments

**Status.** Proof checked independently internally; not externally refereed. This is the finite-variance conjecture in Problem 3 on printed p. 8 of [Andriopoulos–Croydon–Margarint–Ménard, *On the cover time of Brownian motion on the Brownian continuum random tree*](https://arxiv.org/pdf/2410.03922v2#page=8) (first posted October 2024; revised May 2026). Their Example 1 and Corollary 1.3 already give the cover-time weak limit under finite variance, but Corollary 1.4 and Corollary 1.5(c) impose an exponential offspring moment for moment convergence. Their §7 places that assumption in a covering estimate via the contour. The different bound here uses heights of fringe subtrees and depth residue classes. A targeted search for a finite-variance resolution, conditioned-tree cover moments and the fringe-height argument did not locate the same theorem. This does not claim priority for their weak limits, the fringe mean formula or the height bounds. The separate Aldous CRT **mean constant** problem is not needed here.

## 1. Exact statement

Let \(\xi\) be a nonconstant nonnegative integer offspring law with \(\mathbb E\xi=1\) and \(0<\sigma^2=\operatorname{Var}\xi<\infty\). Let \(T_n\) be its Galton–Watson tree conditioned to have \(n\) vertices, along admissible sizes. Write \(\tau_n\) for the cover time of simple random walk from the root, and \(\tau_n^+\) for the time to cover and then return to the root. Use unit holding means for the constant-speed continuous-time version. In either version, for every real \(p>0\),
\[
 \begin{split}
 \mathbb E(\sigma n^{-3/2}\tau_n)^p
     &\longrightarrow \mathbb E(\tau_{\mathrm{cov}}(\mathcal T))^p,\\
 \mathbb E(\sigma n^{-3/2}\tau_n^+)^p
     &\longrightarrow \mathbb E(\tau_{\mathrm{cov}}^+(\mathcal T))^p ,
 \end{split}                                                     \tag{1}
\]
where the expectations on both sides are annealed, on the right in the exact ACMM normalization of the Brownian CRT \(\mathcal T\). Parentheses on a random time inside an expectation in (1) mean its \(p\)th moment, not the \(p\)th power of its mean. Both limits are finite. For the continuous-time rate-one-per-edge walk the same statements hold with \(2\sigma n^{-3/2}\) instead.

In fact there are \(c,C>0\), depending only on the offspring law, such that, uniformly in admissible \(n\) and \(s\ge1\), in all three walk clocks,
\[
 \mathbb P\big(\tau_n^+>s n^{3/2}\big)\le C\exp(-c s^{2/5}).       \tag{2}
\]
No optimality of the tail exponent is asserted.

## 2. The fringe cover estimate

Use graph distance on a finite rooted tree \(T\). For \(r\ge1\) integer, let \(A_r(T)\) count vertices whose descendant fringe has height at least \(r\). Then the closed-ball covering number satisfies
\[
 N(T,d,2r)\ \le\ 1+\frac{A_r(T)}r.                               \tag{3}
\]
Indeed, for each residue \(j\) modulo \(r\), take the root and all vertices counted in \(A_r(T)\) whose depth belongs to \(j\). Every vertex of depth \(<2r\) is covered by the root. A vertex of depth \(\ell\ge2r\) has an ancestor of depth in \([\ell-2r+1,\ell-r]\) in the chosen residue, and this ancestor is counted in \(A_r(T)\) since that vertex lies at depth at least \(r\) below it. It is at distance at most \(2r\). Minimize the number of chosen vertices over residues.

Let \(T\) be the unconditioned Galton–Watson tree, let \(S_k=\xi_1+\cdots+\xi_k\), and set \(S_0=0\). For every \(1\le k\le n\), the expected number of vertices of \(T_n\) whose fringe has size \(k\) and height at least \(r\) is
\[
 n\,\mathbb P\{|T|=k,\ H(T)\ge r\}\,
       \frac{\mathbb P(S_{n-k}=n-k)}{\mathbb P(S_n=n-1)} .          \tag{4}
\]
This is [Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned Galton–Watson trees*, Lemma 5.1, equation (5.2)](https://arxiv.org/pdf/1312.1211#page=16), using the bounded toll function indicated by the event. For clarity, the cyclic lemma gives the same formula with no aperiodicity assumption: the offspring word of \(T_n\), rotated by an independent uniform location, has the law of \((\xi_i)_{i=1}^n\) given \(S_n=n-1\). A valid tree block starting at a vertex ends at the first relative Lukasiewicz level \(-1\); in the unrotated tree this is the end of that vertex's fringe, so no improper wrapping is counted. A first block of length \(k\) of the stated kind contributes the unconditioned tree probability in (4), and on that event its offspring sum is \(k-1\), independently of the remaining coordinates. The cyclic lemma likewise gives \(\mathbb P(|T|=k)=\mathbb P(S_k=k-1)/k\).

The lattice local CLT, using the maximal span and only admissible \(n\) for the denominator, gives constants with
\[
 \frac{\mathbb P(S_{n-k}=n-k)}{\mathbb P(S_n=n-1)}
       \le C\sqrt{\frac{n}{n-k+1}},
 \qquad \mathbb P(|T|=k)\le C k^{-3/2}.                            \tag{5}
\]
For \(n-k=0\) use \(S_0=0\). The numerator bound is the uniform local-CLT upper bound, also valid at impossible residues where it vanishes. The denominator is bounded below by \(c/\sqrt n\) at every sufficiently large admissible \(n\) because \(n-1\) is one away from its mean \(n\) and in its lattice. Any finitely many smaller admissible \(n\) can be absorbed by the constants.

The unconditioned survival probability \(\mathbb P(H(T)\ge r)\) is at most \(C/r\). In fact it decreases to zero by nondegenerate critical extinction and, if \(q_r=\mathbb P(H(T)\ge r)\), the offspring pgf Taylor expansion yields \(q_{r+1}=q_r-\sigma^2q_r^2/2+o(q_r^2)\); the reciprocal increments are eventually bounded below by a strictly positive constant. Summing (4) and (5) for \(k\le n/2\), and then using \(\mathbb P(|T|=k)\le C k^{-3/2}\) for \(n/2<k\le n\), gives
\[
 \begin{split}
 n^{-1}\mathbb E A_r(T_n)
 &\le C \mathbb P(H(T)\ge r)
     +C n^{-1}\sum_{j=0}^{\lfloor n/2\rfloor}(j+1)^{-1/2}\\
 &\le C(r^{-1}+n^{-1/2}). 
 \end{split}
\]
In particular \(\mathbb E A_r(T_n)\le Cn/r\) for \(1\le r\le\sqrt n\). Put \(\tilde d=n^{-1/2}d\) and \(N_{n,k}=N(T_n,\tilde d,2^{-k})\) for integers \(k\ge0\). We get
\[
                   \mathbb E N_{n,k}\le C4^k.                    \tag{6}
\]
If \(2^{-k}\sqrt n\ge 2\), apply (3) with \(r=\lfloor 2^{-k}\sqrt n/2\rfloor\ge2^{-k}\sqrt n/4\). Otherwise \(N_{n,k}\le n<4\cdot4^k\). This covers all scales including below a mesh edge.

Fix \(b>\log4\). The variable \(Q_n=\sup_{k\ge0}(\log N_{n,k}-bk)_+\) has a uniform exponential tail,
\[
 \mathbb P(Q_n>s)\le Ce^{-s}\sum_{k\ge0}(4e^{-b})^k\le C'e^{-s}.    \tag{7}
\]
This is an exponential bound for the uniform *logarithmic* entropy excess, not a claimed exponential tail for the raw cover size on its mean scale.

## 3. Quenched cover times and uniform integrability

On a fixed \(n\)-vertex tree \(T_n\), let \(t_{\mathrm{cov}}\) be the maximal quenched expected discrete-time cover time over all starting vertices. For \(n\ge2\), by [Ding–Lee–Peres, *Cover times, blanket times, and majorizing measures*, Theorems 1.2–1.3](https://arxiv.org/pdf/1004.4371#page=4),
\[
 t_{\mathrm{cov}}\le C(n-1)\left(\mathbb E_\eta\max_{v\in T_n}\eta_v\right)^2,
\]
where the Gaussian free field \(\eta\) is anchored at the root and its canonical distance is \(\sqrt{d}\), since resistance equals graph distance on a unit-edge tree. Write \(D_n=\operatorname{diam}(T_n,d)/\sqrt n\). Dudley's entropy inequality for this finite Gaussian process gives
\[
 n^{-1/4}\mathbb E_\eta\max_v\eta_v
 \le C\int_0^{\sqrt{D_n}}\!\sqrt{\log N(T_n,\tilde d,u^2)}\,du .
\]
For \(0<u\le1\) use the next smaller dyadic graph radius, giving an integrand at most \(C\sqrt{Q_n+1+|\log u|}\) by (7)'s defining variable. Its integral on \((0,1]\) is at most \(C\sqrt{1+Q_n}\). For \(u\ge1\) the integrand is at most \(\sqrt{\log N_{n,0}}\le\sqrt{Q_n}\), so the whole bound is \(C(1+\sqrt{D_n})\sqrt{1+Q_n}\). Consequently
\[
            t_{\mathrm{cov}}/n^{3/2}
                 \le C(1+D_n)(1+Q_n).                            \tag{8}
\]
The diameter is at most twice the height. By [Addario-Berry–Devroye–Janson, *Sub-Gaussian tail bounds for the width and height of conditioned Galton–Watson trees*, Theorem 1.2](https://arxiv.org/pdf/1011.4121#page=3),
\(\mathbb P(D_n>u)\le C e^{-cu^2}\) under the exact finite-variance assumptions. Combining with (7) in (8), without any independence, yields
\[
           \mathbb P(t_{\mathrm{cov}}>w n^{3/2})
                    \le C e^{-c w^{2/3}}\qquad(w\ge1).            \tag{9}
\]
Use thresholds of constant multiples of \(w^{1/3}\) and \(w^{2/3}\) for the two factors, adjusting constants on bounded \(w\).

For each fixed tree, from any vertex and with any past, covering the whole graph afresh and then returning to the target root has mean at most \(2 t_{\mathrm{cov}}\): the last expected hitting time is at most \(t_{\mathrm{cov}}\) since any fresh cover includes that root. The time still needed for the original goal is bounded by the fresh stopping time on the future path. In continuous time the unit-mean holding clocks give identical first means for the discrete and constant-speed walk, and using the same jump chain and dividing each holding time by its current vertex degree gives the rate-one-per-edge walk. In all three clocks, Markov's inequality and the strong Markov property at successive blocks of length \(4t_{\mathrm{cov}}\) (round up in discrete time) imply
\[
                 \mathbb P(\tau_n^+>x\mid T_n)
                         \le C e^{-c x/t_{\mathrm{cov}}}.
\]
Rounding costs only a universal factor since \(t_{\mathrm{cov}}\ge1\) for \(n\ge2\); the isolated-root case has zero cover time. Combine with (9) at \(w=s^{3/5}\) to get (2), and the same bound for \(\tau_n\le\tau_n^+\).

Finally, ACMM's [Example 1 and Corollary 1.3](https://arxiv.org/pdf/2410.03922v2#page=6), and [Corollary 1.5(b)](https://arxiv.org/pdf/2410.03922v2#page=8), give the stated weak limits under finite variance. Their resistance scaling is \(a_n=\sqrt n/(2\sigma)\), and conductance and counting mass scalings are \(2n\) and \(n\) respectively, so the time scaling divisors are \(n^{3/2}/\sigma\) for discrete/constant speed and \(n^{3/2}/(2\sigma)\) for variable speed. Bound (2) gives uniform integrability of every positive power of either normalized time, yielding (1). This resolves their finite-variance moment question and extends the corresponding cover-and-return statement, without any higher moment assumption on the offspring.
