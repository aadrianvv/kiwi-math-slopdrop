# The index-two critical tail of the half-loaded two-server queue

Research companion, 18 December 2026. This completes the regularly varying \(M/G/2\) case across the boundary between the [stable regime](foss-half-loaded-queue-exact-stable-tail.md) and the [finite-variance two-pulse regime](foss-half-loaded-queue-exact-two-mechanism-tail.md). It uses their common two-server workload and regeneration setup. The index-two case is excluded from both regimes of [Blanchet–Murthy 2015, Theorem 1](https://arxiv.org/pdf/1502.04431#page=4). The original named target is [Foss's Erlang conference 2009 problem (i), p. 4](https://old.math.nsc.ru/LBRT/v1/foss/Open_Erlang_Revised.pdf#page=4).

**Theorem.** For a stationary FCFS \(M/G/2\) queue with arrival rate one, independent iid service times \(B\) with \(EB=1\), and \(\overline F(x)=P(B>x)=x^{-2}\ell(x)\) regularly varying of index \(-2\), put
\[
 X=B-T,\quad T\sim\mathrm{Exp}(1)\text{ independent},\quad
 H(b)=E[X^2;|X|\le b],\quad a=a_b=b^2/H(b),\quad p=\overline F(b),\quad
 J(b)=\int_b^{a_b} t\overline F(t)\,dt.
\]
With \(W\) the waiting time before service,
\[
 P(W>b)=a_b\overline F(a_b)+pJ(b)
           +o\!\big(a_b\overline F(a_b)+pJ(b)\big).
 \tag{1}
\]
This covers both finite and infinite variance. In particular if \(\overline F(x)\sim c x^{-2}\), then \(H(b)\sim2c\log b\), \(J(b)\sim c\log b\), and \(P(W>b)\sim 3c^2b^{-2}\log b\).

We denote \(G_b=a\overline F(a)\), \(D_b=pJ(b)\). By standard truncated-moment asymptotics, \(H\) is slowly varying and bounded below for large \(b\); when it diverges it is asymptotic to \(2\int_1^b\ell(t)\,dt/t\), as the exponential \(T\) does not change the regularly varying positive tail. Also \(\ell(b)/H(b)\to0\), hence \(a/b\to\infty\) and \(ap\to0\). To see the first ratio claim directly, integrate the tail over any fixed number of multiplicative intervals ending at \(b\); uniform slow variation gives a constant times that number times \(\ell(b)\) in the truncated second moment, apart from the final cutoff subtraction \(O(\ell(b))\). The same argument for \(J(b)\), using fixed-ratio intervals at each endpoint of \([b,a]\), shows
\[
 J(b)/\max\{\ell(b),\ell(a)\}\to\infty.
 \tag{2}
\]
In particular the fixed-factor truncation \([M b,\eta a]\) for fixed \(M>1,\eta\in(0,1)\) retains \(J(b)(1+o(1))\), and \(E[B^2;M b\le B\le \eta a]\sim2J(b)\) by integration by parts. Small changes of either endpoint by \(O(b)\) at the lower endpoint or \(o(a)\) at the upper endpoint have no effect on these conclusions, by uniform slow variation and (2).

## 1. Uniform upper estimates

Use the sorted prearrival workloads \(Q_i=(U_i,V_i^{\max})\), return time \(\tau\) from zero, and expected busy reward \({\cal R}_b(u,v)\) from state \((u,v)\), as in the companion notes. The expected time to zero is \(\le C(1+v)\). If \(v\le3b/8\), [Blanchet–Murthy Lemmas 2 and 16](https://arxiv.org/pdf/1502.04431) give
\[
 {\cal R}_b(u,v)\le C(v+1)bp,
 \tag{3}
\]
by first crossing of larger workload \(b\), using parameter \(7/16\) in Lemma 16 and a conditional crossing overshoot mean \(O(b)\) from Lemma 2. These lemmas assume regular variation and a lighter interarrival tail, not the exclusion of index two in their main theorem.

The deterministic critical walk domination is as before: the smaller workload is at most the corresponding one-server Lindley path, and the larger workload at step \(k\) is bounded by the maximum of the original residual \((v-\sum_{i\le k}T_i)^+\) and the maximum of the one-server candidates up to \(k\). If \(Z_n=\max_{j\le n}|\sum_{i\le j}(B_{i-1}-T_i)|\), this gives \(U_k\le u+2Z_k\), \(V_k^{\max}\le v+2Z_k\). With \(N(v)\) the Poisson clock count up to \(v\), let \(Z(v)=Z_{N(v)+1}\). For every fixed \(c>0,r>3\), uniformly for \(v\ge0\) and large \(b\),
\[
 \begin{split}
 P(Z(v)>cb)&\le C_r[(v+1)p+((v+1)/a)^r],\\
 E[Z(v);Z(v)>cb]&\le C_r[b(v+1)p+b((v+1)/a)^r].
 \end{split}
 \tag{4}
\]
For deterministic \(n,x\), truncate \(B-1\) at \(x/R\) for sufficiently large fixed \(R\). Removed observations cost \(C_R n\overline F(x)\); the variance is \(O(H(x))\). If \(nH(x)/x^2\) is not small the desired polynomial bound is trivial. Otherwise the centering change is \(O(n x\overline F(x))=o(x)\), and maximal Bennett gives \(C_r(nH(x)/x^2)^r\) for the remaining deviation, as in the finite-variance note. The service process is independent of the Poisson count, and the gap-walk maximum is bounded by the maximum of the centered Poisson clock and one exponential forward gap. Its \(2r\)-moment for integer \(r>3\) is \(O_r((v+1)^r)\). This proves the first estimate, and the same estimate at \(x\ge cb\) can be integrated to obtain the second by Potter bounds for \(H(x)/H(b)\) and by regular variation of \(\overline F\).

Keep \(d_-,d,d_+=1/8,1/4,3/8\), and let \(\sigma\) be the first larger-workload crossing of \(d_-b\). There is no cycle reward before \(\sigma\). Just after it, \(u\le d_-b\), \(v\le B_{\sigma-1}+d_-b\). Use the same reset-before-smaller-crossing split as in §2 of the stable note. Resetting before smaller workload \(db\) costs conditional mean \(\le Cbp(1+b)\) by (3). Without a reset, before the first smaller crossing of \(db\) the original larger server remains larger unless a gap exceeds \((d_+-d)b\); the first of crossing or such a gap comes by \(N(v)+1\). At crossing use the linear return bound with larger workload at most \(v+2Z(v)\). Long gaps cost at most \(C(v+1)^2e^{-cb}\) by the predictable sum over \(N(v)+1\) gaps, as spelled out in the stable note. Thus (4) gives, uniformly for \(u\le d_-b,\ v>d_-b\),
\[
 {\cal R}_b(u,v)\le C_r\{bp(b+1)+(v+b+1)[(v+1)p+((v+1)/a)^r]
                    +(v+1)^2 e^{-cb}\}.
 \tag{5}
\]
In (5) one either uses the reset estimate, or applies the bound at an actual crossing before reset. No future information is used in that application: the stopped event up to the crossing is measurable there.

A more useful estimate for the part having **no further service \(>\varepsilon b\) among the first \(\lceil2v\rceil\) arrivals after this state**, with \(M b\le v\le\eta a\), is
\[
 C_r bp(b+1)+C_{r,\varepsilon} v(v/a)^r+C_\varepsilon(v+1)^2 e^{-c_\varepsilon b}.
 \tag{6}
\]
Here \(M>2\), \(\varepsilon>0\) is sufficiently small depending on \(r,d,d_-\), and \(\eta\) is sufficiently small depending on \(\varepsilon\). Use again reset, or stop at crossing or first long gap. The event \(N(v)+1>\lceil2v\rceil\) has exponentially small probability in \(v\) and exponentially small expected walk maximum up to \(N(v)+1\) after any polynomial prefactor: condition on this Poisson count for the total service work, and bound the gaps up to \(v\) plus one exponential forward gap. Apart from this and long gaps, a large-delay event with no new mark by the horizon gives a crossing with all the new service marks truncated at \(\varepsilon b\) up to that stopping time. Drop any no-mark condition *after* crossing and apply the linear return bound there; compare the crossing event and workload to the maximum of the deterministically truncated walk on the horizon \(2v+1\). Its unilateral centered service increments have bound \(O(\varepsilon b)\) and variance \(O(H(b))\), and the removed mean on that horizon is \(O_\varepsilon(v b p)=o(b)\) uniformly since \(ap\to0\). At a deviation \(z\ge c_0b\) the Bennett exponent is at least
\[
 \frac{z}{C\varepsilon b}\log\!\left(1+\frac{c\varepsilon b z}{v H(b)}\right)
\]
on taking \(\eta\) sufficiently small. Taking \(\varepsilon\) small makes the probability at most \(C_{r,\varepsilon}(v/a)^r(b/z)^{r+2}\) for all \(z\ge c_0 b\). The exponential-gap walk has the needed polynomial bound by its \(2r\)-moment, since \(H(b)\) is bounded below. Integrating gives crossing probability \(O((v/a)^r)\) and tail mean \(O(b(v/a)^r)\), proving (6). In the exponential error of (6) the constants are valid for \(v\ge Mb\); any fixed polynomial factors in \(v\le\eta a\) are harmless.

## 2. The intermediate pulse kernel

Fix \(K<\infty\). On \(0\le u\le K,\,M b\le v\le\eta a\), consider the first \(\lceil2v\rceil\) additional service marks. We will use the following quantitative form: the expected reward on trajectories with at least one service mark \(>\varepsilon b\) in that horizon is
\[
 \left(\tfrac12+O(\delta)+O(R^{-2})
        +O_\varepsilon(R/M)
        + O_{\varepsilon,R,\delta}(\eta)+o(1)\right)v^2p .
 \tag{7}
\]
Here the notation for the error is a two-sided bound. Choose fixed \(R>2\), then fixed \(0<\delta<1/20\), then sufficiently small fixed \(\varepsilon<\delta\); next choose \(M\) large compared with \(R/\delta\), and then \(\eta\) small. The \(o(1)\) is as \(b\to\infty\) with these choices fixed. Constants in \(O(\delta)\) and \(O(R^{-2})\) are independent of \(\varepsilon,M,\eta\), and bounded in the other displayed parameters as those terms indicate. For an upper bound, the complementary no-mark trajectories cost at most (6).

Here is a proof of (7), including the future stopping issue. The chance of two or more new marks \(>\varepsilon b\) costs \(O_\varepsilon(v^3p^2+v^2 b p^2)=o(v^2p)\) in expected reward, uniformly because \(vp\le\eta ap\to0\). To bound expected reward, pay the horizon \(2v+1\) plus the linear mean return afterward, bounded by a constant times \(v+1+\sum B_k\). For the marked sum separate its own large mark from the required independent other large mark. The same computation for a mark \(>Rb\), with just one required such mark, costs
\(O(v^2\overline F(Rb)+ v E[B;B>Rb])\). Divided by \(v^2p\) its limsup is \(O(R^{-2}+(b/v)R^{-1})\). It suffices, therefore, to compute the expected contribution for a single mark \(yb\in[\varepsilon b,Rb]\) at a specified index \(i\) in that horizon, conditioned on all other marks there being \(\le\varepsilon b\). Outside the horizon the system runs unconditioned.

Under this conditioning the remaining marks are independent truncated services, contributing drift correction \(o(b)\) on the full horizon and variance \(O(vH(b))\). The maximum of the remaining centered service-minus-gap partial sums is \(\le\delta b\) outside probability \(O_{\varepsilon,\delta}(\eta)+o(1)\), by the \(L^2\) maximal bound. Its expectation is \(O(\sqrt{vH(b)})+o(b)\). The normalized cumulative gap errors are \(\le\delta v\) outside an exponentially small probability in \(v\). These statements hold uniformly in \(i,y,u,v\) in the stated ranges. Let the joint good event impose these two bounds, treating the exceptional service as an impulse (replace its unmarked part by 1 in the centered walk if necessary).

For \(i\le(1-4\delta)v\), the initially blocked workload remains at least \(3\delta v\) through that earlier cut (up to rounding). Since the active candidate stays below \(Rb+O(\delta b)+K\) and \(3\delta M\) is chosen larger, all jobs before the cut go to the active server. Before the impulse its workload is \(O(\delta b)+K\); from the impulse to the cut the workload differs from \(yb\) by \(O(\delta b)+K\). This follows immediately from the one-server running-minimum formula on partial sums. Therefore away from \(y=1\) by \(C\delta\), its occupation up to the cut agrees with the deterministic rule \(v(1-i/v)_+{\bf1}_{y>1}\) to within \(C\delta v+O(1)\). At the cut, on the corresponding good prefix, the larger workload is \(O(\delta v+Rb)\). Its conditional mean future reward is still at most a constant times \(1+\delta v+Rb\) despite the remaining cutoff: the future law is the original independent law conditioned on no mark \(>\varepsilon b\) until the deterministic horizon, an event of probability at least \((1-\overline F(\varepsilon b))^{\lceil2v\rceil}=1-o(1)\), so a nonnegative expectation is inflated by at most its reciprocal. Apply the return bound at this deterministic cut, without conditioning on any future good-path property. If \(|i/v-1|\le4\delta\), no earlier reward occurs before the same cut. Pay \(O(\delta v)\) slots from cut to impulse, with postimpulse larger workload \(O(\delta v+Rb)\) by the deterministic comparison (original residual plus the maximum of one-server candidates). Apply the same conditional mean-return argument at the impulse. For \(i\ge(1+4\delta)v\), the old larger residual is zero by the impulse on good prefixes, and at that impulse the older workloads are \(O(\delta b)+K\); the new smaller stays at most \(O(\delta b)+K\) through the horizon and incurs no reward. At the horizon use the linear return estimate from \(O(Rb)+K\) workloads.

These upper errors of order \(\delta v\) are needed only for \(y\ge1-C\delta\), a mark range of probability \(O(p)\). Indeed for \(y<1-C\delta\), deterministic domination by the one-server trajectory with that one jump gives smaller workload \(<b\) *throughout* every good path, and at \(2v+1\) the original residual is gone so the larger is at most \(Rb+O(\delta b)+K\). Its good-path residual is \(O(Rb)+K\), even in the early-impulse case. A mark within \(C\delta\) of 1 may be assigned an error \(O(v)\); its probability is \(O(\delta p)+o(p)\) by regular variation. On bad paths, expected reward up to the horizon is bounded by its length times \(O_{\varepsilon,\delta}(\eta)+o(1)\); the residual after the horizon is bounded using the larger workload there, at most \(v+Rb+2\max|\text{remaining centered sums}|+O(K)\), and the above \(L^2\) bound on the latter, together with the bad probability in the first term. Dividing by \(v\), these costs are \(O_{\varepsilon,R,\delta}(\eta)+O(R/M)+o(1)\) under the single-mark conditioning. The exceptional early event that the true busy cycle has ended cannot erase the predicted positive waiting occupation before the cut, because the original blocked workload remains positive there; in all other cases we only overcount for upper bounds.

Finally average over the potential single-mark positions and sizes. The factor \((1-\overline F(\varepsilon b))^{\lceil2v\rceil-1}\) tends to one uniformly. The sum of the main lengths for \(i<v\) is \(v^2/2+O(v)\); the independent mark range \(1<y\le R\) has probability \(p(1-R^{-2}+o(1))\). The total provisional mark count is \(O_\varepsilon(vp)\). The preceding error bounds therefore give exactly (7). None of these comparisons requires controlling the mean return conditional on an additional restriction after the horizon.

## 3. Trigger averaging and the three limits

In a cycle the first-trigger opportunities \(i<\sigma\wedge\tau\) are predictable and their expected number tends to \(E_0\tau\). Restricted to \(V_i^{\max}\le K\), their expected number tends to \(m_K=E_0\sum_{i<\tau}{\bf1}_{V_i^{\max}\le K}\), with \(m_K\uparrow E_0\tau\). For bounded prior workload and gap \(\le\sqrt b\), a prospective service mark in \([Mb,\eta a]\) triggers \(\sigma\) and gives \(u\le K,\ v=B_i+O(K+\sqrt b)\). The exceptional gap costs an exponential factor and is negligible by the linear return bound (or (5)) on the compactly truncated state. Displaced endpoints are harmless by (2). It follows from (7) and \(E[B^2;Mb\le B\le\eta a]\sim2J(b)\) that the intermediate contribution of trajectories with a new mark is \(m_K D_b\) up to arbitrarily small asymptotic relative error, choosing parameters in the indicated order. For the complementary no-mark trajectories, (6) costs after integrating the first trigger \(O(p^2 b^2)+O_{r,\varepsilon}(\eta^{r-1}G_b)+o(G_b+D_b)\) by Karamata (the term \(v(v/a)^r\) has truncated moment dominated by \((\eta a)^{r+1}\overline F(\eta a)\)). The first error is \(o(D_b)\) by (2). Omitted prearrival workloads \(>K\) are harmless: in this band \(B_i>(M-d_-)b\) is required, and (5), integrated against the fresh mark and multiplied by their expected opportunity count, costs at most \(C_{\eta,M}(E_0\tau-m_K)(G_b+D_b)\) in the limit, using truncated second moment \(O(J(b))\) and the same power estimate. For any fixed choices of the other parameters let \(K\to\infty\); estimates (7) hold for every fixed \(K\) with errors independent of that final \(K\)-limit. This proves the intermediate coefficient one after regeneration, with the separate \(O_{r,\varepsilon}(\eta^{r-1})\) error in diffusive units.

The first trigger at \(v<M b\) contributes \(o(D_b)\) for each fixed \(M\): Lemma 16 from zero with target \(d_-b\) gives \(P(\sigma<\tau)=O(p)\), and (5) bounds uniform posttrigger reward in this range by \(O_M(b^2p)\). Its polynomial term is \(O_M(b(b/a)^r)\), negligible relative to \(b^2p=\ell(b)\) since \(a/b=b/H(b)\) and \(H,\ell\) are slowly varying. Very large triggers \(v>Aa\) contribute at most \(O(A^{-1})G_b\) in limsup by the linear return bound integrated over fresh \(B_i>Aa-d_-b\).

For compactly diffusive first triggers \(\eta\le v/a\le A\) and bounded \(u\), the proof of the stable occupation kernel applies with Brownian scaling \(b^{-1}S_{\lfloor at\rfloor}\Rightarrow B^{\rm BM}_t\), a standard normal-domain-of-attraction functional limit. Indeed \(aH(b)/b^2=1\), \(aP(|X|>\varepsilon b)\to0\), and the removed centered mean at scale \(b\) vanishes by \(ap\to0\); the bounded triangular-array FCLT with small relative jumps, followed by removal of the truncation, gives this limit. Truncation at \(b\) also gives \(E Z_n=O_A(b)\) for \(n\le Aa\) by \(L^2\) maximal inequality on the truncated sums and the removed first moment \(O(abp)=o(b)\). Thus the postpulse residual and bad-path bounds in that proof hold exactly as before. Averaging over the compact trigger band with the vague measure \(\alpha t^{-\alpha-1}dt=2t^{-3}dt\) gives its truncated Brownian coefficient in units \(G_b\). Discarding unbounded prearrival states here uses the linear return bound and the independent service requirement at least \(\eta a-d_-b\), just as in the other two regimes. Sending \(\eta\downarrow0,A\uparrow\infty\), the coefficient is
\[
 \int_0^\infty P(\sup_{r\le t}B^{\rm BM}_r>1)t^{-2}dt
 =E|Z|^2=1
\]
by Tonelli, Brownian scaling and the reflection principle for \(Z\sim N(0,1)\). The opportunity factor \(E_0\tau\) cancels in both mechanisms. Taking \(R\) large, \(\delta\) small, \(\varepsilon\) sufficiently small after \(\delta\), \(M\) large after those choices, and \(\eta\) finally small (all as fixed choices before \(b\to\infty\)), then \(A\) large and the pre-state truncation removed, makes all the errors arbitrarily small relative to \(G_b+D_b\). This establishes (1).
