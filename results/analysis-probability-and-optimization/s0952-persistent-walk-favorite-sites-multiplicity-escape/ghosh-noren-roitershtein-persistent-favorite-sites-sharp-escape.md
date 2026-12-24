# Favorite sites of a symmetric persistent walk: transience and the sharp logarithmic threshold

For \(0<\lambda<1\), let \(S_0=0\) and \(S_n=\sum_{j=1}^n D_j\), where \(D_1\) is symmetric on \(\{\pm1\}\) and the sign chain has probability \(\lambda\) of keeping its current sign. Let \(\mathcal F_n\) be the sites maximizing \(N_n(x)=\sum_{j=0}^n1_{\{S_j=x\}}\), and \(r_n^-=\min_{x\in\mathcal F_n}|x|\), \(r_n^+=\max_{x\in\mathcal F_n}|x|\). Almost surely,
\[
 \liminf_{n\to\infty}\frac{r_n^-}{\sqrt n/(\log n)^\gamma}=\infty
       \quad(\gamma>1),\qquad
 \liminf_{n\to\infty}\frac{r_n^+}{\sqrt n/\log n}=0 .
\tag{1}
\]
In particular every favorite site escapes from every fixed finite set, and the conclusion holds for either selection of a favorite on a tie. The number of favorites becomes one and becomes two infinitely often. No new assertion about three simultaneous favorites is made.

This answers the literal favorite-site transience conjecture of [Ghosh–Noren–Roitershtein, *Favorite sites of a persistent random walk*, JMAA 501 (2021), Introduction](https://pmc.ncbi.nlm.nih.gov/articles/PMC8057711/#S1), first circulated in 2018, which cites the absence of a local-time strong invariance principle for the directional model. They study \(\lambda>1/2\) and prove that four favorites occur only finitely often. Counting the optional initial visit changes the local-time field by at most one uniformly; the proof below uses strict gaps tending to infinity, so gives the same conclusions under their convention. The Brownian and simple random-walk sharp escape inputs are prior [Bass, arXiv:1303.2040v5 (2023), Theorem 5.1](https://arxiv.org/pdf/1303.2040v5#page=14) and [Lifshits–Shi, Ann. Probab. 32 (2004), §4 and Lemma 2.2](https://doi.org/10.1214/aop/1078415831). The contribution is the persistent-walk local-time coupling and transfer, not their already known independent-increment case. Targeted searches did not locate this coupling or transience for the 2021 persistent model.

## 1. Embed the corrected position, but take local time at the physical sites

Put \(a=(2\lambda-1)/(2(1-\lambda))\) and \(b=1+2a=\lambda/(1-\lambda)>0\). Start with an independent symmetric \(D_0\) and Brownian motion \(B\) whose initial location is \(x_0=aD_0\), with standard increments independent of \(D_0\). Set \(\sigma_0=0\), \(S_0=0\). Given \(B_{\sigma_j}=S_j+aD_j\), use the first Brownian exit at \(\sigma_{j+1}\) from the interval whose endpoints are \(B_{\sigma_j}+D_j\) and \(B_{\sigma_j}-bD_j\). Define \(D_{j+1}=D_j\) at the first endpoint and \(D_{j+1}=-D_j\) at the second, and set \(S_{j+1}=S_j+D_{j+1}\). Brownian gambler's ruin gives first-endpoint probability \(b/(1+b)=\lambda\) conditionally on the entire past. The two endpoint identities preserve \(B_{\sigma_{j+1}}=S_{j+1}+aD_{j+1}\). In particular \((S_j,D_j)_{j\ge1}\) has the required law, and the center is not usually \(S_j\). The elapsed durations are i.i.d.: reflection makes the two conditional interval exit-time laws identical. They have mean \(b\) by the Brownian square martingale and a finite exponential moment by iterating a fixed-time exit probability from a bounded interval. Consequently
\[
  \sigma_n/n\to b,\qquad |\sigma_n-bn|\le n^{1/2+\eta}
              \quad\text{eventually a.s. for every }\eta>0,
\tag{2}
\]
the latter by the exponential moment and a Chernoff bound.

Fix integer \(x\) and let \(L_t^x\) be Brownian occupation-density local time, normalized as in Tanaka's formula for \(|B_t-x|\). Define
\[
 u_x(s,d)=
 \begin{cases}
 |s-x|+a d\,\operatorname{sgn}(s-x),&s\ne x,\\
 -a,&s=x.
 \end{cases}
\]
Its one-step conditional drift is exactly \(b1_{\{s=x\}}\). Indeed, on either half-line away from \(x\) it is a linear function of the corrected martingale \(S+aD\). At the only possible transition from that half-line to \(x\), the arriving sign is toward \(x\), and the same linear continuation gives \(-a\); thus the martingale drift is still zero there. At \(x\) each next position has \(u_x=1+a\), giving drift \(1+2a=b\).

Set \(e_x(s,d)=u_x(s,d)-|s+ad-x|\). This is uniformly bounded in \(x,s,d\), and is zero for \(|s-x|>|a|\). Conditional on \(\mathcal G_j=\sigma(D_0,B_{t\wedge\sigma_j}:t\ge0)\) with its usual augmentation, Brownian Tanaka and the discrete drift show that
\[
 Y_{j+1,x}= e_x(S_{j+1},D_{j+1})-e_x(S_j,D_j)
      +L_{\sigma_{j+1}}^x-L_{\sigma_j}^x-b1_{\{S_j=x\}}
\tag{3}
\]
has conditional mean zero. One may stop Brownian Tanaka here since the Brownian stochastic integral has bounded integrand and the elapsed time has finite conditional mean. For a fixed integer \(w>|a|+\max(1,b)+2\), (3) is zero when \(|S_j-x|>w\): both error terms vanish, and the Brownian path in the step cannot reach \(x\). Moreover the Brownian local-time increment in any one step has a uniformly bounded conditional exponential moment at a fixed positive parameter depending only on \(\lambda\). If its interval does not hit \(x\) it is zero; otherwise use the strong Markov property at the first hit of \(x\). Brownian local time at the starting point up to exit from a bounded interval is exponential (memorylessness follows by stopping at its inverse local times), with mean bounded by the interval length, by the Tanaka expectation at exit. Endpoints have zero accumulated local time up to their first hit. Together with the bounded \(e_x\) terms, this gives deterministic \(c,C>0\) for which
\[
 \mathbb E[e^{\theta Y_{j+1,x}}\mid\mathcal G_j]
      \le \exp\big(C\theta^2 1_{\{|S_j-x|\le w\}}\big),
        \qquad |\theta|\le c.
\tag{4}
\]

## 2. Uniform local-time coupling

Set \(A_n(x)=\sum_{j<n}1_{\{|S_j-x|\le w\}}\) and \(M_n(x)=\sum_{j<n}Y_{j+1,x}\). The exponential supermartingale from (4) shows
\[
 \mathbb P(|M_n(x)|>u,\ A_n(x)\le v)
     \le 2\exp[-c'\min(u^2/v,u)]\qquad(v\ge1).
\]
Use dyadic upper bounds \(v\le2n\) for \(A_n(x)\ge1\) and \(u=K(\sqrt{v\log n}+\log n)\), with \(K\) a sufficiently large constant. The sum of the resulting failure probabilities over \(n\), the \(O(n)\) candidate sites \(|x|\le n+w\), and the \(O(\log n)\) dyadic values is finite. Outside these sites (3) vanishes deterministically, and if \(A_n(x)=0\), \(M_n(x)=0\). Thus eventually a.s.
\[
 \sup_x|M_n(x)|\le C'\big(\sqrt{N^*_n\log n}+\log n\big),
      \qquad N_n^*=\max_xN_n(x),
\tag{5}
\]
using \(A_n(x)\le(2w+1)N_n^*\). Telescoping (3), and adding the possible last visit to pass from times \(j<n\) to \(j\le n\), now gives
\[
 \sup_{x\in\mathbb Z}|bN_n(x)-L^x_{\sigma_n}|
   \le C''\big(1+\sqrt{N_n^*\log n}+\log n\big).
\tag{6}
\]
In particular this does not assume any discrete local-time bound: it gives \(N_n^*=O(L^*_{\sigma_n}+\log n)\) by absorbing the square root into \(bN_n^*/2\).

For every \(\eta>0\), \(L_t^*=\sup_y L^y_t=O(t^{1/2+\eta})\) a.s. One elementary verification uses \(t=2^m\), \(r=2^{m(1/2+\eta/2)}\). The local time at \(x_0\) at time \(t\) is stochastically \(|\mathcal N(0,t)|\), so eventually it is less than \(r\) at those times. At inverse local time \(T_r\) at \(x_0\), each spatial half of \(L\) is a squared Bessel process of dimension zero started at \(r\). The probability that either half has supremum at least \(h>r\) is at most \(2r/h\) by the nonnegative martingale maximum inequality. Take \(h=2^{m(1/2+\eta)}\) and apply Borel–Cantelli, then monotonicity between dyadic times. This fact and (2), (6) prove
\[
 \sup_x|bN_n(x)-L^x_{\sigma_n}|=O(n^{1/4+\epsilon})
 \quad\text{a.s. for each }\epsilon>0 .
\tag{7}
\]

The same coupling works at deterministic Brownian times \(bn\), and indeed uniformly over
\[
 t\in [bn-n^{1/2+\eta},\,bn+n^{1/2+\eta}]
\tag{8}
\]
when \(0<\eta<2\epsilon\) and \(n\) is large. To verify this, fix an integer site and condition at the deterministic left endpoint of (8). Its entire local-time increment over (8) is stochastically bounded by \(|\mathcal N(0,2n^{1/2+\eta})|\) by stopping at the first hit of that site, then using Lévy's identity and monotonicity. A union bound over the \(O_\lambda(n)\) sites with \(|x|\le (2+b)n\), and the Gaussian bound on the Brownian range up to the right endpoint, show that the maximum change in (8) is \(O(n^{1/4+\epsilon})\) a.s. (the error probability for each site is \(O(e^{-c n^{2\epsilon-\eta}})\)). By (2), (8) contains \(\sigma_n\) eventually. Hence (7) holds with any \(t\) in (8) in place of \(\sigma_n\). The initial visit convention affects any of these estimates by only a fixed constant.

## 3. Transfer of both halves of the escape threshold

Use also the classical Brownian spatial approximation
\[
 \sup_{|x-y|\le1}|L^x_t-L^y_t|=o(t^{1/4+\epsilon})\quad\text{a.s.}
\tag{9}
\]
for each \(\epsilon>0\) (Bass–Griffin, cited as Lifshits–Shi Fact 3.2 and used in Bass's §6). This permits comparison of the real supremum and a nearest integer site. For the lower escape bound, at Brownian time \(t=bn\) Bass's Theorem 5.1 supplies, for every \(\gamma'>1\), a gap at least \(c\sqrt t/(\log t)^\rho\) between \(L_t^*\) and its maximum over \(|x-x_0|\le\sqrt t/(\log t)^{\gamma'}\), eventually almost surely, with \(\rho\) finite. By (7)–(9) the error in using the integer field \(bN_n\) is negligible compared with this gap. Given \(\gamma>1\), use \(1<\gamma'<\gamma\); for every fixed \(c_0\), the physical window \(|x|\le c_0\sqrt n/(\log n)^\gamma\) lies in the Brownian window eventually, since \(x_0\) is fixed. All such windows therefore eventually contain no favorite; use a countable dense set of \(\gamma'\) and integer \(c_0\). This proves the first assertion of (1).

For the upper escape at \(\gamma=1\), we spell out the gap rather than applying a Brownian argmax theorem to the perturbed field. Let \(T_r\) be inverse Brownian local time at \(x_0\), \(r_k=k^{4k}\), and \(s_k=r_k-r_{k-1}\). For every fixed \(\xi>0\) set \(\alpha_k=\xi/\log r_k\) (discard a finite initial segment). The Brownian path blocks from \(T_{r_{k-1}}\) to \(T_{r_k}\) are independent Brownian paths stopped at their inverse local times \(s_k\), since each starts at \(x_0\). For the local time of the \(k\)-th block, [Lifshits–Shi Lemma 2.2](https://doi.org/10.1214/aop/1078415831) gives probability at least \(c\alpha_k\) that the inside supremum on \(|x-x_0|\le \alpha_k\sqrt{T_{r_k}-T_{r_{k-1}}}\) exceeds the outside supremum by \(\sqrt{\alpha_k}\,s_k\). The events occur infinitely often by independence and \(\sum_k1/(k\log k)=\infty\).

The old path cannot erase the gap. The Ray–Knight maximum bound used above and Borel–Cantelli give \(L^*_{T_{r_{k-1}}}\le r_{k-1}k^2\) eventually. This is \(o(\sqrt{\alpha_k}s_k)\) because \(r_k/r_{k-1}\ge k^4\) and \(\log r_k=4k\log k\). Also \(T_{r_k}\le r_k^3\) eventually: \(T_r\) has the first-passage-time law of Brownian motion to \(r\), by Lévy's identity, so \(\mathbb P(T_r>r^3)=O(r^{-1/2})\), summable here. Take \(n_k=\lfloor T_{r_k}/b\rfloor\) and \(\epsilon<1/12\). The \(O(n_k^{1/4+\epsilon})\) error of (7)–(9), now at \(t=T_{r_k}\) by (8), is likewise \(o(\sqrt{\alpha_k}s_k)\). Rounding a real inside maximizer at this time to an integer enlarges the inside interval by at most one; the outside supremum for the enlarged interval only decreases. We conclude that infinitely often all discrete favorites satisfy
\[
  |x|\le |x_0|+1+\alpha_k\sqrt{T_{r_k}} .
\]
Since \(T_{r_k}/n_k\to b\) and \(\log n_k\le (3+o(1))\log r_k\), the liminf at \(\gamma=1\) is at most \(3\sqrt b\,\xi\) for every fixed \(\xi>0\). Taking a countable sequence \(\xi\downarrow0\) completes (1). The analogous assertions for all \(\gamma<1\) follow immediately.

Finally, Brownian unbounded oscillation and the bounded displacement within each embedding interval show that \(S_n\) oscillates to both signs without bound. Being nearest-neighbor, it visits every site infinitely often, so \(N_n^*\) increases without bound. An increase makes the favorite set a singleton. While the favorite set is a singleton, its site cannot change in one step without first entering a two-site tie, because only one count increases by one. Transience of all favorites and the infinite max increases force infinitely many entries to two-site ties, and after each such tie a future increase creates a singleton. This proves the two stated recurrence-of-cardinality conclusions, with or without the initial visit, without using the previous upper bound on the number of favorites.
