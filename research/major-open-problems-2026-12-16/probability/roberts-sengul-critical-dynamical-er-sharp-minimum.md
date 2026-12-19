# The sharp minimum in critical dynamical Erdős–Rényi

Let \(G_n(t)\) be the stationary critical dynamical Erdős–Rényi graph with independent rate-one resampling of each edge to Bernoulli \(1/n\), and let \(L_n(t)\) be its largest component order. Define \(z_*>0\) by
\[
 \int_0^1 (e^{z_*x}-1)x^{-3/2}\,dx=2,\qquad
 C_*=\frac{2e^{z_*}}{3\sqrt{2\pi}}.
\]
Then
\[
 \frac{\inf_{0\le t\le1}L_n(t)}{n^{2/3}(\log n)^{-2/3}}
 \xrightarrow{\mathbb P} (3C_*)^{2/3}
 =\left(\frac{2e^{z_*}}{\sqrt{2\pi}}\right)^{2/3}
 \simeq 1.520178156 .
 \tag{1}
\]
This determines the leading behavior asked for by [Roberts–Şengül (2018), fourth question, preprint p. 2](https://arxiv.org/pdf/1610.06000#page=2), sharpening the separately proved two-sided order. [Bhamidi–Budhiraja–Ray (2026), §1](https://arxiv.org/pdf/2612.07606#page=3) prove the sharp dynamical **maximum** and explicitly leave the minimum untreated; their Lubetzky–Peled common-core method and sampled good-state argument are central inputs here. The [Fernley–Kolesnik–Roberts (2026) large-component exceptional-time laws](https://arxiv.org/abs/2612.13603) are also distinct. [Pittel (2001), Corollary 2](https://www.sciencedirect.com/science/article/pii/S0095895600920331) already gives the sequential static small-maximum asymptotics. [De Ambroggio, Theorem 1.1](https://arxiv.org/pdf/2406.12451#page=3) gives a moving-window one-sided bound on the same exponential scale for unweighted graphs. The new input is the sharp **uniform two-sided** moving left-tail exponent, including deterministic weighted cores. We do not interchange the two limits in Pittel's result.

## 1. Brownian block rate, with endpoint buffers

For a path \(f\) beginning at zero on \([0,H]\), write \(I_f(s)=\inf_{0\le v\le s}f(v)\), \(D_f(s)=f(s)-I_f(s)\), and let \(M_H(f)\) be the supremum of lengths of the intervals of strict positivity of \(D_f\), measured after restricting the path to \([0,H]\). In particular a terminal excursion is counted only to \(H\). We apply this also to paths with finitely many upward jumps and no downward jumps, where positivity intervals may be half-open.

Let \(B^u_s=B_s-us\) for standard Brownian motion and \(u\ge0\). For \(b>0\) put
\[
 \nu_u(dx)=\frac{e^{-u^2x/2}}{\sqrt{2\pi}\,x^{3/2}}\,dx,\quad
 \kappa_b(u)=\nu_u((b,\infty)),\quad
 \Psi_{u,b}(z)=\int_0^b (e^{zx}-1)\nu_u(dx).
\]
There is a unique \(\lambda_b(u)>0\) with \(\Psi_{u,b}(\lambda_b(u))=\kappa_b(u)\), since \(\Psi_{u,b}\) increases continuously from 0 to infinity. Define
\[
 p_H(u,b)=\mathbb P(M_H(B^u)\le b),\qquad
 \widetilde p_H(u,b,d,\delta)
 =\mathbb P\!\left(M_H(B^u)<b,\ \inf_{[0,\delta]}B^u<-d,\ D_{B^u}(H)<d/2\right),
 \quad 0<\delta<b,\ d>0.
 \tag{2}
\]
For each \(u\ge0\), both log probabilities divided by \(H\) converge as \(H\to\infty\) to \(-\lambda_b(u)\). For fixed \(b,d,\delta\) the convergence also holds under integration over every compact \(u\)-interval.

Here is the proof. The first-passage process \(S_\ell=\inf\{s:B^u_s<-\ell\}\), in its right-continuous inverse convention, has transform \(\mathbb E e^{-z S_\ell}=\exp[-\ell(\sqrt{u^2+2z}-u)]\) by the Brownian exponential martingale, and stationary independent increments by strong Markov at each deterministic level. Its Lévy measure is \(\nu_u\), by differentiating the Laplace exponent, with zero drift. Its jumps are the excursions above the running infimum, indexed by the level of that infimum. Indeed flats of the running infimum give exactly the inverse jumps; almost surely a nontrivial flat cannot contain an interior reflected zero (the first hit of the old infimum from a preceding rational time with positive reflected height is followed immediately by lower values). Thus the first \(>b\) excursion starts at \(\tau=S^{\le b}_{E}\), where \(E\) is exponential of rate \(\kappa_b(u)\), independent of the subordinator retaining only jumps \(\le b\). Here there is almost surely no simultaneous short jump at \(E\). If \(\tau>H\) the censored maximum is at most \(b\); if \(\tau<H-b\) it exceeds \(b\). The moment generating function of \(\tau\) is \(\kappa_b(u)/(\kappa_b(u)-\Psi_{u,b}(z))\) for \(0<z<\lambda_b(u)\). This yields the upper exponential rate for \(p_H\) and for \(\widetilde p_H\).

For the lower rate, first hit \(-2d\) by \(\delta/2\), an event of fixed positive probability. This finishes at a record, and all excursions to this point are shorter than \(b\). Start a fresh \(B^u\) there. Write \(\lambda=\lambda_b(u)\), \(v=\int_0^b x e^{\lambda x}\nu_u(dx)>0\), and take the deterministic local-time level \(\ell=(H-2\sqrt H)/v\). The short-jump subordinator under exponential tilt has Lévy measure \(e^{\lambda x}\nu_u(dx)\) on \((0,b]\); for \(J_H=[H-3\sqrt H,H-\sqrt H]\), cancellation of the tilt's compensator with the no-long-jump probability gives
\[
 \mathbb P(E>\ell,\ S_\ell\in J_H)
   =\mathbb E^\lambda[{\bf1}_{\{S_\ell^{\le b}\in J_H\}}e^{-\lambda S_\ell^{\le b}}]
   \ \ge\ c(u,b)e^{-\lambda H}
 \tag{3}
\]
for large \(H\). The last assertion is the ordinary CLT for the tilted subordinator, with mean rate \(v\) and positive finite variance rate (all its jumps are bounded). For deterministic \(\ell\), \(S_\ell\) is almost surely the first hit of \(-\ell\), a stopping time at a record. The no-long-jump condition up to \(\ell\) is measurable there, not a condition on increments after that stopping time; there is almost surely no jump at the fixed local-time level. There are also no jumps of size exactly \(b\). Thus the finite part before the stop contains only excursions shorter than \(b\).

At the stop in (3) the leftover physical duration, even accounting for the initial hit, is positive and \(O(\sqrt H)\). Starting at that fresh record, in blocks of lengths between \(h/2\) and \(h\) with fixed \(h<b/8\), require the Brownian increments on each block to stay within \(e<d/4\) of a line of fixed sufficiently large negative slope. This has a fixed positive probability per block, uniformly in those lengths: use a tube of that width for duration \(h\) to bound each shorter-tube marginal. The additional drift \(-u\) helps. The terminal drop exceeds the preceding terminal gap, each block therefore contains a global zero, and each terminal reflected gap is at most \(2e\). Hence excursion lengths are bounded by \(2h<b\) and the final gap is less than \(d/2\). Conditional on the stop, the chosen decomposition depends only on the remaining duration there, and Brownian increments are fresh. This filler costs at most an \(e^{-O(\sqrt H)}\) factor. This proves the matching lower rate for the strict buffered event. The same prefixed-hit and tube construction throughout \([0,H]\) bounds \(-H^{-1}\log\widetilde p_H\) on compact \(u\)-intervals for all large \(H\) (the initial hit has a uniform positive probability, already at \(u=0\)); dominated convergence gives the integrated claim.

The rate obeys
\[
 \lambda_b(u)=b^{-1}\lambda_1(u\sqrt b),\qquad
 \int_0^\infty\lambda_b(u)\,du=b^{-3/2}\int_0^\infty\lambda_1(u)\,du .
 \tag{4}
\]
The root is continuous by strict monotonicity and continuity of the integrals. For \(u\ge1\), \(\kappa_1(u)\le C e^{-u^2/2}/u^2\) whereas \(\Psi_{u,1}'(0)\ge c/u\) by integrating on \((0,u^{-2})\); hence \(\lambda_1(u)\le C e^{-u^2/2}/u\). In particular the integral in (4) is finite and positive.

## 2. Uniform block approximation for weighted graphs

Suppose \(N\le n\), \(x_i>0\) for \(1\le i\le N\), \(\sigma_k=\sum_i x_i^k,\ m=\sigma_2,\ w=\max_i x_i/m\). Fix \(\eta,\Lambda,K>0\), and assume
\[
 |q-m^{-1}|\le\Lambda,\qquad |\sigma_3/m^3-1|\le n^{-\eta},\qquad
 m+w\le n^{-\eta},\qquad a=K(\log n)^{-2/3}.
 \tag{5}
\]
In the independent-edge graph with probabilities \(1-e^{-q x_i x_j}\), let \(W_{\max}\) be the maximum total component weight. We prove
\[
 a^{3/2}\log\mathbb P(W_{\max}\le a)\ \longrightarrow\ 
 -\int_0^\infty\lambda_1(u)\,du
 \tag{6}
\]
uniformly over (5).

By [Limic's simultaneous breadth-first walk, fixed-\(q\) Proposition 1 on PDF p. 28](https://arxiv.org/pdf/1812.04436#page=28), set \(\xi_i\) to independent exponentials of rates \(q x_i\) and \(X(t)=m^{-1}(\sum_i x_i{\bf1}_{\{\xi_i\le t\}}-t)\). The full excursions above its running infimum have lengths distributed as component weights. Put \(S_k(t)=\sum_{\xi_i>t}x_i^k\). Then \(X\) has predictable drift \(d(t)=(qS_2(t)-1)/m\) and martingale predictable variance rate \(v(t)=qS_3(t)/m^2\), with left-limit versions at jumps. The drift is nonincreasing, and the compensated martingale jumps are bounded by \(w\).

Up to any fixed polynomial in \(\log n\), uniformly outside a set of probability \(\exp(-n^{c_\eta})\), the current states are healthy in the sense that
\[
 d(t)=q-m^{-1}-t+o(1),\qquad v(t)=1+o(1),
 \tag{7}
\]
with deterministic \(o(1)\) bounds tending to 0 as a power of \(n\). To check this, \(\mathbb E d(t)=q-m^{-1}-(q^2\sigma_3/m)t+O((q^3\sigma_4/m)t^2)\), where the coefficients are \(1+O(n^{-\eta})\) and \(O(w)\), respectively. Independence gives \({\rm Var}(d(t))\le Ctw^2\) and summand ranges \(\le Cw^2\). Bernstein on a mesh of width \(n^{-\eta/4}\) then monotone interpolation gives the first assertion. Also \(v(0)=1+O(n^{-\eta})\), and the loss of \(v\) at the terminal horizon has expectation \(O(wt)\), summand ranges \(O(w^3)\); Bernstein and monotonicity give the second assertion. The constants can depend on the fixed parameters of (5).

For fixed \(H,U\), at a healthy start \(t\) with \(u=t\sqrt a\in[0,U]\), the conditional law of \((X(t+as)-X(t))/\sqrt a\), \(0\le s\le H\), approaches \(B^u\) in the following uniform sense: along any sequence of healthy histories with \(t\sqrt a\to u\), the conditional laws converge in Skorokhod topology to \(B^u\). To see this, remaining clocks are memoryless. The martingale jumps divided by \(\sqrt a\) tend uniformly to zero. The conditional mean proportion of \(S_3(t)\) lost over the block is at most \(q Ha\max x_i=O(Haw)\). The predictable quadratic variation after rescaling thus converges in probability uniformly to \(s\), and the martingale functional CLT applies. The rescaled integrated drift is \(-us+o_{\mathbb P}(1)\) uniformly: its initial rate after scaling is \(\sqrt a\,d(t)=-u+o(1)\), and conditionally \(\mathbb E[d(t)-d(t+v)\mid\mathcal F_t]\le (q^2/m)S_3(t)v\le Cv\). The rescaled integrated error due to this rate change is \(O_H(a^{3/2})\) in expectation. No condition on future healthy states is imposed in this convergence.

The probability tests in (2) are continuity sets for the Brownian limit at fixed \(H>b\), \(H>\delta\). For \(M_H\), uniform convergence immediately gives the liminf inequality by compact subintervals of positive excursions. For the upper inequality, take a subsequential limit of the two ends of long positivity intervals of the approximants. Each has constant running infimum on its interior, so the limit running infimum is constant on the limiting interval. Its interior contains no Brownian reflected zero almost surely: Brownian has no monotone interval, so before any such zero in the interior there is a rational time of positive reflected height; first hitting its past infimum from that time is followed immediately by lower values by strong Markov. The open limiting interval is therefore itself within one excursion. This proves continuity when the limit is Brownian (Skorokhod convergence to a continuous path implies uniform convergence). There are almost surely no completed excursions of length exactly \(b\) by the diffuseness of the Lévy measure in §1, and a terminal censored excursion of length \(b\) requires a reflected zero at the deterministic positive time \(H-b\), a zero-probability event by time reversal and the continuous Brownian supremum distribution. The other threshold tests in (2) are continuous functionals with atomless threshold values by the same supremum fact, including for the drifted Brownian law by absolute continuity. The probabilities in (2) are continuous in \(u\) by finite-horizon drift absolute continuity in total variation. Compactness of \([0,U]\) now gives uniform conditional convergence of the two block probabilities to their respective values in (2): a sequence violating uniformity would have a subsequence \(t\sqrt a\to u\) as just treated.

## 3. Product bounds and seams

Fix \(H,U\) (later sent to infinity), and set \(J=\lfloor U/(H a^{3/2})\rfloor\), \(t_j=jHa\). For the upper bound in (6), if every global excursion has length \(\le a\), every block \([t_j,t_{j+1}]\) passes the test \(M_H\le1\) on its rescaled, locally restarted path. The local running infimum is at least the global one, so local positivity intervals are subintervals of global positivity intervals after censoring. Iterating conditional probabilities on healthy starts gives
\[
 \limsup_{n\to\infty}a^{3/2}\log\mathbb P(W_{\max}\le a)
 \ \le\ \frac{1}{H}\int_0^U \log p_H(u,1)\,du .
 \tag{8}
\]
For clarity, impose only the current healthy-state check at each step, assigning rejection for this upper estimate at a bad start, and add the probability of any bad start afterwards. It is exponentially small in a power of \(n\). The product of block probabilities is at most \(\prod_{j<J}(p_H(t_j\sqrt a,1)+o(1))\), with uniformly bounded log errors \(o(1)\) since at fixed \(H,U\) the probabilities are uniformly positive. The Riemann spacing is \(Ha^{3/2}\); \(a^{-3/2}\) has order \(\log n\), so the bad-start probability does not affect (8). Now send \(H\to\infty\) and then \(U\to\infty\).

For the lower bound fix \(0<\delta<1/10\), \(b=1-2\delta\), \(d>0\). In each of the \(J\) main blocks impose the buffered test in (2). The induction at block boundaries is that the global terminal gap is \(<d\sqrt a/2\) and the age of its terminal unfinished excursion is \(\le ba\), taking age zero at a reflected zero. Both hold at time zero. The downward drop to less than \(-d\sqrt a\) relative to the block start forces a genuine new global record before \(\delta a\), since there are no downward jumps. More explicitly, once the new local infimum is below the entering global infimum the two running infima agree, and a downward crossing gives an actual common zero. An incoming excursion can extend by at most \(\delta a\), giving total length at most \((b+\delta)a<a\); after that record the locally and globally reflected paths agree. All newly completed excursions then have length \(<ba\), including those beginning before the drop but after the first actual reset; the buffered endpoint guarantees the age and gap for the next block. This reasoning uses actual zeros and works also if a previous infimum was only approached at an upward jump's left limit.

To finish, take \(h=\delta a/4\), \(t_*=JHa\), and let \(T_0\) be the first \(t_*+jh\) at or above \(\sqrt{K_0\log n/a}\) for a fixed sufficiently large \(K_0\). From \(t_*\) through the block beginning at \(T_0\), at every healthy \(h\)-block beginning \(t\) require the absolute compensated martingale increment supremum to be \(<th/20\). Since \(d(t)\le-t/2\) and decreases, the terminal drop is at least \(9th/20\), and the endpoint is within \(th/10\) of its own block infimum. For sufficiently large fixed \(U\), the very first such drop beats the inherited \(d\sqrt a/2\) gap (as \(t_*\sqrt a\to U\)), so the length across this interface is \(\le ba+h<a\). Each following block contains a new record by the same drop-gap comparison, so the tail excursions up to a record in the last block have length at most \(2h<a\).

The two-sign Freedman bound for each late block gives failure probability at most \(2\exp(-ct^2h)\), since the predictable quadratic variation is \(\le2h\) and \(wt=o(1)\). These failures are individually at most \(1/2\) for sufficiently large \(U\) at fixed \(\delta,d\). Their sum, times \(a^{3/2}\), is at most
\[
 C_\delta\int_{U/2}^\infty e^{-c_\delta u^2}\,du+o(1),
 \tag{9}
\]
using spacing \(h\sqrt a\) in \(u\). To iterate the conditional probabilities for the joint main and late tests, declare artificial success at a bad starting state, then subtract the probability in (7) for any such start. The product is of polynomial order in \(n\), since the main log-probabilities are bounded at fixed \(H,U\), and (9) holds.

Let \(\zeta\) be the first hit of the pre-\(T_0\) running infimum after \(T_0\), allowing \(\zeta=T_0\) if already at it. On the favorable blocks this is a stopping time at zero reflected height no later than \(T_0+h\), all preceding excursions have length \(\le a\), and \(qS_2(\zeta)\le1-mT_0/2,\ qS_3(\zeta)\le2m^2\). The conjunction of these stopped statements is measurable at \(\zeta\) and contains the favorable good-block event; in particular the remaining clocks are not conditioned on the outcome of an unfinished portion of any block. They are conditionally independent and memoryless. From the stopped state, dominate the future component of any remaining vertex by a multitype Poisson branching process: a parent of weight \(v\) gets independent Poisson offspring of each remaining weight type \(x_i\) with mean \(q v x_i\). Sequential graph exploration ignoring repeated vertex labels is dominated by this process. With \(\theta=c_0T_0/m\) for sufficiently small absolute \(c_0>0\), the active-mass increment transform for a parent of weight \(v\) is
\[
 \exp\!\left\{v\left[q\sum_{\xi_i>\zeta}x_i(e^{\theta x_i}-1)-\theta\right]\right\}
 \le \exp(-c_1 v T_0^2).
\]
Indeed \(\theta\max x_i=o(1)\), so the linear term in the bracket is at most \(-\theta mT_0/2\) and the quadratic remainder at most \(C\theta^2m^2\). The exponential of \(\theta\) times active mass plus \(c_1 T_0^2\) times processed mass is a supermartingale. Stop at exhaustion or processed mass at least \(a\); by optional stopping on finite step truncations a branching mass of at least \(a\) has probability at most \(\exp(\theta x_i-c_1T_0^2a)\) from type \(i\). Union over \(N\le n\) roots is \(o(1)\) for \(K_0>2/c_1\). This is a uniform conditional bound at the stopped state, so the completing factor \(1-o(1)\) does not change the rate.

It follows that
\[
 \liminf_{n\to\infty}a^{3/2}\log\mathbb P(W_{\max}\le a)
 \ \ge\ \frac1H\int_0^U\log\widetilde p_H(u,b,d,\delta)\,du
       -C_\delta\int_{U/2}^\infty e^{-c_\delta u^2}\,du .
 \tag{10}
\]
Send \(H\to\infty\), \(U\to\infty\) at fixed \(\delta,d\), then \(\delta\downarrow0\) using (4). This and (8) prove (6). The same block argument for \(B_t-t^2/2\) itself gives the corresponding small-excursion logarithmic rate: the block error after rescaling is the deterministic \(O_H(a^{3/2})\), and the late independent Brownian blocks can be continued to infinity with precisely the summable bound (9), without a branching remainder. Hence by [Aldous (1997), Corollary 2](https://projecteuclid.org/journals/annals-of-probability/volume-25/issue-2/Brownian-excursions-critical-random-graphs-and-the-multiplicative-coalescent/10.1214/aop/1024404421.pdf) the constant is also the sequential static logarithmic rate from Pittel; it is the moving result (6) that is needed here.

## 4. Evaluation of the rate and the dynamical minimum

Write \(F(z)=\int_0^1(e^{zx}-1)x^{-3/2}\,dx\), \(G(z)=\int_0^1(e^{zx}-1-zx)x^{-5/2}\,dx\), and \(c=\sqrt{2\pi}\). The root equation gives \(F(z(u))=2-cu\) for \(z(u)=\lambda_1(u)-u^2/2\) and \(z(0)=z_*\), by integrating the difference from \(x=0\) to infinity of \(e^{-u^2x/2}-1\). Since \(G'=F\), integration by parts on \(u\in[0,U]\) gives
\[
 \int_0^U\lambda_1(u)\,du
 =z(U)U+\frac{U^3}{6}
  +\frac{2(z_*-z(U))-G(z_*)+G(z(U))}{c}.
\]
Putting \(z(U)=-r\), the above equation implies \(U=\sqrt{2r}+O(e^{-r})\), and integration over \((0,\infty)\) followed by subtraction of the tail over \((1,\infty)\) gives \(G(-r)=4\sqrt\pi\,r^{3/2}/3-2r+2/3+o(1)\). The powers of \(r\) cancel, leaving \([2z_*-G(z_*)+2/3]/c\). By integration by parts in \(x\), \(G(z)=-(2/3)(e^z-1-z)+(2/3)zF(z)\); at \(z_*\) the remaining expression is \(2e^{z_*}/(3\sqrt{2\pi})=C_*\).

For \(K<(3C_*)^{2/3}\), partition \([0,1]\) into at most \(2n^{1/3}\) intervals of length at most \(n^{-1/3}\). The intersection graph throughout an interval of length \(b'\) is \(G(n,n^{-1}e^{-(1-1/n)b'})\), which dominates \(G(n,n^{-1}(1-2n^{-1/3}))\). If at any time on the interval the largest component is \(\le K n^{2/3}(\log n)^{-2/3}\), so is that of its intersection graph. Apply (6) to the dominated graph with \(x_i=n^{-2/3}\), \(m=w=n^{-1/3}\), \(\sigma_3=m^3\), and \(q=-n^{4/3}\log(1-n^{-1}(1-2n^{-1/3}))=m^{-1}-2+o(1)\). The per-interval probability is at most \(n^{-C_*K^{-3/2}+o(1)}\); summation tends to zero since \(C_*K^{-3/2}>1/3\).

For \(K>(3C_*)^{2/3}\), choose \(0<\epsilon<1/3-C_*K^{-3/2}\), sample at step \(b_n=n^{-1/3+\epsilon}\) and put \(\varepsilon_n=1-e^{-b_n}\). By the [common-core representation and Lemma 3.1 in Bhamidi–Budhiraja–Ray, based on Lubetzky–Peled Lemma 4.2](https://arxiv.org/pdf/2612.07606#page=9), the adjacent pair of sampled graphs is represented as two independent sprinklings of edge probability \(p_1=\varepsilon_n/n\) on a shared \(H\sim G(n,(1-\varepsilon_n)/(n(1-\varepsilon_n/n)))\). Given \(H\) and the earlier graph the later sprinkling is independent, and its rescaled component orders are the component weights in (5) with \(x_i=n^{-2/3}|C_i(H)|,\ q=-n^{4/3}\log(1-p_1)\). With marginal probability \(1-o(1)\), these core arrays satisfy (5) for some fixed \(\eta>0\): the stated \(\sigma_3/m^3\), \(q-1/m\), and \(w\) error bounds are \(O((\varepsilon_n^3 n)^{-1/5})\), \(O((\varepsilon_n^3 n)^{-1/15})\), and \(O((\varepsilon_n^3 n)^{-1/3}\log(\varepsilon_n^3 n))\) respectively, while \(q\asymp n^\epsilon\) and \(\varepsilon_n^3n\asymp n^{3\epsilon}\).

Call an earlier state good when its conditional probability of such a typical core is \(\ge1/2\), so by the marginal typical-core bound its stationary probability is \(1-o(1)\). From any good earlier state, (6) gives conditional probability at least \(\tfrac12 n^{-C_*K^{-3/2}+o(1)}\) of \(L_n\le K n^{2/3}(\log n)^{-2/3}\) at the next sampled time, with uniform error. Stationarity and Markov's inequality give at least half the sampled starts good with probability \(1-o(1)\). This need not hold independently across starts: for a lower conditional success bound \(p\) at each good start, the no-success-so-far indicator times \((1-p)^{-\#\{\text{good starts used}\}}\) is a nonnegative supermartingale. Thus conditional-probability iteration, plus the small exceptional probability of too few good starts, gives a success with probability tending to one because \(n^{1/3-\epsilon}n^{-C_*K^{-3/2}+o(1)}\to\infty\). This proves the other side of (1). No conclusion on the centered law or the minimizing time is claimed.
