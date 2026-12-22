# Distinct planar favourites: a logarithmic lower bound and a tilted upper bound

Let \(S\) be the simple nearest-neighbour walk on \(\mathbb Z^2\), started at 0. Put \(L_n(x)=\sum_{j=0}^n1_{\{S_j=x\}}\), \(M_n=\max_xL_n(x)\), \(K_n=\{x:L_n(x)=M_n\}\), and \(A_n=|\bigcup_{j\le n}K_j|\). Write \(L=\log(n+2)\). For every \(\varepsilon>0\),
\[
 \liminf_{n\to\infty}\frac{\mathbb E A_n}{\log n}\ge1,\qquad
 \mathbb E A_n=O_\varepsilon(L^{13/10+\varepsilon}),\qquad
 \Pr(|K_n|\ge2)=O_\varepsilon(L^{-7/10+\varepsilon}).
 \tag{1}
\]
There are a deterministic \(c>0\) and, for every \(\varepsilon>0\), an almost surely finite random upper constant such that almost surely eventually
\[
 c\,\frac{\log n}{\log\log n}\le A_n\le O_\varepsilon((\log n)^{13/10+\varepsilon}).
 \tag{2}
\]
The lower and upper logarithmic exponents do not yet match.

**Scope and priority.** The [Erdős–Révész 1999 problem, booklet Problem 6.78, printed p. 12 / PDF p. 8](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf#page=8), recorded as [Erdős Problem #1166](https://www.erdosproblems.com/1166), asked for any almost-sure polylogarithmic upper bound. [Hao–Li–Okada–Zheng, Theorem 1.1](https://arxiv.org/pdf/2409.00995#page=2) and the classical maximal-local-time upper bound already imply the original answer \(O((\log n)^2)\). The [earlier companion](erdos-revesz-planar-favourite-count.md) improves that exponent to \(3/2+o(1)\), and its deterministic-time tie exponent is \(-1/2\). We reuse its fair-order exposure; the new upper mechanism tilts the endpoint local time before testing the binomial tail. The lower bound instead uses the strong Markov property at first-ever-favourite times. No same-scope prior for these bounds was found in the targeted search. The proof uses the published Hao–Li–Okada–Zheng lower-deviation bound, not a sharp second-order conjecture or a preliminary claim about it.

## 1. Stopping-time lower bounds

Let \(\tau_i\) be the time when the \(i\)-th distinct ever-favourite site first becomes a favourite, in chronological order, with time 0 counted and infinite values permitted. At most one new favourite can appear at any step, namely \(S_{\tau_i}\), so these are stopping times. Every strict increase of \(M_n\) is by one at a site which was already a favourite (possibly tied) just before that step. Therefore
\[
 M_n-1\le \sum_{i:\tau_i\le n}\bigl[L_n(S_{\tau_i})-L_{\tau_i}(S_{\tau_i})\bigr].
 \tag{3}
\]
Let \(G_n=\sum_{j=0}^n\Pr(S_j=0)=\pi^{-1}\log(n+2)+O(1)\). For example \(\Pr(S_{2k}=0)=\binom{2k}{k}^2/4^{2k}\) by the two independent rotated sign coordinates. By the strong Markov property, the conditional expectation of each summand in (3) on \(\tau_i\le n\) is \(G_{n-\tau_i}-1\le G_n\). Thus \(\mathbb E(M_n-1)\le G_n\mathbb E A_n\). [Dembo–Peres–Rosen–Zeitouni, Theorem 1.1](https://projecteuclid.org/journals/acta-mathematica/volume-186/issue-2/Thick-points-for-planar-Brownian-motion-and-the-Erd%C5%91s-Taylor/10.1007/BF02401841.full) gives \(M_n/(\log n)^2\to1/\pi\) a.s. Nonnegativity and Fatou yield the first assertion of (1).

Here is a reusable moment bound. For \(j\ge1\) and any deterministic \(x\), expand \({L_n(x)\choose j}\) into strictly ordered visit times. Apply the Markov property and bound each time-gap sum by \(G_n\); the initial sum \(\sum_{t\le n}\Pr_0(S_t=x)\) is also at most \(G_n\), by first hitting \(x\). For all sufficiently large \(n\), put
\[
 \lambda_n=\log\!\left(1+\frac{1-1/L}{G_n}\right)=\frac{\pi}{L}+O(L^{-2}).
\]
The positive binomial expansion gives
\[
 \sup_x\mathbb E e^{\lambda_n L_n(x)}\le
 \sum_{j\ge0}[(e^{\lambda_n}-1)G_n]^j=L .
 \tag{4}
\]
In particular a fixed sufficiently large \(C_0\) gives \(\Pr(M_n>C_0L^2)=O(n^{-12})\) by a union over the \(O(n^2)\) deterministically accessible sites; integration of the same exponential tail also gives \(\mathbb E M_n=O(L^2)\).

The chance that, for some \(\tau_i\le n\), the post-\(\tau_i\) count at its site exceeds \(C_1L\log L\) is at most \(\mathbb E A_n\) times \(L e^{-\lambda_n C_1L\log L}\), by the conditional Markov property and (4) for a fresh walk. The earlier companion's upper bound \(\mathbb E A_n=O(L^{3/2})\) (or the independently proved upper bound below) allows \(C_1\) to be chosen so this is \(O(L^{-2})\). Borel–Cantelli at \(n=2^j\), (3), and the maximal-local-time limit imply \(A_{2^j}\ge c\log(2^j)/\log\log(2^j)\) eventually a.s. Monotonicity of \(A_n\) interpolates. Neither lower bound asserts that the favourite set at a single time has logarithmic size.

## 2. Transfer a tie to a strict win under tilted screening

Fix \(0<\delta<2/5\). Write \(a=3/5+\delta\), \(w=L^{a/2}\), and
\[
 m_*=\pi^{-1}(\log n)^2-(\log n)^{8/5+\delta}.
\]
[Hao–Li–Okada–Zheng, Proposition 1.3 and Appendix A](https://doi.org/10.1007/s00440-025-01441-1) give
\(\Pr(M_n<m_*)\le C_\delta\exp[-\exp((\log n)^{3/5})]\), negligible even compared with \(n^{-12}\).

Use the fair-order exposure in the earlier companion, recalled here to specify what is conditioned on. For either offset modulo two, expose the unordered pair of increments in each complete two-step block and any leftover steps. The block starts, endpoints and \(S_n\) are fixed; each pair of distinct increments has an independent fair order. For each of the four increments \(d\) choose a different increment \(e(d)\). At a block start \(z\), the required label \(\{d,e(d)\}\) has unconditional probability \(1/8\) at each departure. One can preassign independent stacks of labels by the order block starts are first encountered; the next label at each start is fresh, and the exposed process uses the partial sums of these pairs. Chernoff and a union over at most \(n+1\) encounter indices, over departure counts up to \(n+1\), and over the two offsets and four labels show that, except with \(O(n^2e^{-c L^2})\) probability, every sufficiently heavily visited start has at least \(1/16\) of each required label. Here the visit threshold is a sufficiently small fixed multiple of \(L^2\). A site \(x\) with \(L_n(x)\ge m_*\) has at least \(m_*/2-O(1)\) midpoint visits in one of the offsets. At least one quarter of those arrive by the same increment \(d\), so the start \(z=x-d\) supplies a batch of \(\{d,e(d)\}\) of size at least \(c_0L^2\) for a fixed \(c_0>0\). On \(M_n\le C_0L^2\), every batch size is at most \(C_0L^2\), since each block in a batch starts at the same site.

For each offset and candidate \(x\), choose the largest of the four batches at \(z=x-d\), with deterministic tie breaking from the exposed data. The argument also allows \(x=S_n\), an exposed site. Consider eligible batch sizes \(c_0L^2\le m\le C_0L^2\) and fix all order coins outside the batch. The remaining randomness replaces occupation at \(x\) and at \(x'=z+e(d)\ne x\) by \(b_0+B\) and \(b_1-B\), where \(B\sim\operatorname{Bin}(m,1/2)\). All other occupations are fixed. If \(x\) ties for the maximum at \(B=v\), then every \(B>v\) makes it the unique favourite. In particular there is at most one tied value.

For \(|v-m/2|\le K\sqrt m\,w\) and fixed \(K\), the successive binomial mass ratios through the next \(\lfloor \sqrt m/w\rfloor\) terms are at least \(1-C_Kw/\sqrt m\). These terms lie in the binomial range since \(w/\sqrt m\to0\). Their masses are each at least a constant multiple of the mass at \(v\), by multiplication of the ratios. Consequently the central tied mass is bounded by
\[
 C_K L^{-1+a/2}\Pr(B>v).
 \tag{5}
\]
Neither the maximum event nor batch balance is imposed in the conditional law; the maximum and label-stack estimates were used only to require that some suitable exposed batch exists whenever a favourite is counted outside a negligible event.

For the bad window, on \(L_n(x)\ge m_*\) insert \(e^{\lambda_n L_n(x)-\lambda_n m_*}\). Conditional tilting of the remaining coins by \(e^{\lambda_n L_n(x)}=e^{\lambda_n(b_0+B)}\) gives exactly \(\operatorname{Bin}(m,p_{\lambda_n})\), \(p_\lambda=e^\lambda/(1+e^\lambda)\). Its mean differs from \(m/2\) by \(O(m/L)=O(\sqrt m)\) uniformly over the allowed sizes, so Hoeffding bounds the tilted bad-window probability by \(2\exp(-cK^2 L^a)\) for \(n\) large. Multiplying back by the conditional exponential moment and averaging costs \(\mathbb E e^{\lambda_n L_n(x)}\), without conditioning on a maximum event. For deterministic \(x\) this is at most \(L\) by (4). For \(x=S_n\) the same bound follows by reversing the \(n\) independent increments, since \(L_n(S_n)\) then has the same law as \(L_n(0)\). Finally \(\lambda_n m_*\ge \log(n+2)-C L^a\). Choose \(K\) large enough to obtain, uniformly for either deterministic \(x\) or that exposed endpoint,
\[
 \Pr(L_n(x)\ge m_*,\ c_0L^2\le m\le C_0L^2,\ |B-m/2|>K\sqrt m\,w)
 \le C (n+2)^{-1} L\,e^{-2L^a}.
 \tag{6}
\]
The endpoint estimate uses no union over sites.

Average (5) over outside coins. For the probability of any tie, sum over sites within the deterministic ball of radius \(C\sqrt{nL}\); the probability the walk visits outside it is \(O(n^{-12})\) by the bounded-step maximal inequality, with large enough \(C\). In each offset the strict-win events over distinct \(x\) are disjoint, and the \(O(nL)\) sites multiply (6) only to \(O(L^2e^{-2L^a})\). Combine the two offsets by a union bound. This proves \(\Pr(|K_n|\ge2)=O_\delta(L^{-1+a/2})\).

For ties at \(S_n\), average the same comparison with the exposed choice \(x=S_n\). Its strict win is exactly \(M_n-M_{n-1}=1\). With the summable error from (6) and the other exceptional events,
\[
 \Pr(S_n\in K_n,\ |K_n|\ge2)
 \le C_\delta L^{-1+a/2}\mathbb E(M_n-M_{n-1})+b_n,
 \qquad \sum_n b_n<\infty.
 \tag{7}
\]
A new favourite after time 0 must first appear by tying the preceding maximum at the current site. Apply (7), sum over times and use Abel summation with \(\mathbb E M_n=O(L^2)\), obtaining \(\mathbb E A_n=O_\delta(L^{1+a/2})\). Take \(\delta>0\) small for the stated \(\varepsilon\) in (1). Markov and Borel–Cantelli on \(n_j=\lceil\exp(2^j)\rceil\) yield the a.s. upper bound with an arbitrarily small extra positive logarithmic power, which can be absorbed by starting with smaller \(\varepsilon\). Bounded consecutive ratios of \(\log n_j\) and monotonicity extend it to all \(n\).
