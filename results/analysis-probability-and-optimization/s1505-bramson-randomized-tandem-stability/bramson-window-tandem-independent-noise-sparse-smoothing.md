# Fixed smooth service noise eliminates sparse-cross stability teeth

Proposed proof, not externally refereed. This is the sparse-intensity companion to [the randomized locking manuscript](bramson-randomized-window-tandem-stability-teeth.md), answering another aspect of the [Bramson (2008) question, §3.3 p. 242](https://projecteuclid.org/journals/probability-surveys/volume-5/issue-none/Stability-of-queueing-networks/10.1214/08-PS137.pdf#page=74) about randomizing the Baccelli–Bonald window-one tandem. The core preserves any fixed finite collection of stability teeth with enough independent small noise, and infinitely many at one fixed amplitude when the two controlled services have a deterministic sum. In contrast, we now show that one fixed smooth nondegenerate controlled-cycle law makes the exact capacity strictly monotone for sufficiently sparse cross traffic. The original [Baccelli–Bonald report, §6 Fig. 10](https://citeseerx.ist.psu.edu/document?doi=bfb5b2ffeea891e406e67b68b6e50e9782b68696&repid=rep1&type=pdf#page=39) already illustrates smoothing by simulation with gap jitter and deterministic services. Their §4 space-time scalings change both cross interarrival and service times, keeping load fixed, and are different from the sparse-cross limit here. Their saturation theorem does not cover our randomized controlled services.

## 1. Statement and isolated-cross formula

Use the same two FIFO stations, both visited by controlled jobs with iid service pairs \((U,V)\), and only the first visited by cross jobs with iid service \(H\). The controlled window is one, and outside controlled arrivals are independent Poisson of rate \(\lambda\). All sequences are independent, allowing dependence between \(U,V\) of the same job. Fix \(0<\epsilon<1/20\) and put all three services in \([1-\epsilon,1+\epsilon]\). Assume \(C=U+V\) has a smooth compactly supported probability density \(p\) on \((0,\infty)\); this holds in particular for mutually independent \(U,V\) with smooth compactly supported densities in the stated interval. Cross gaps are iid \(\Delta_\tau=\tau+Z\), where the law of \(Z\) is fixed and bounded, \(\mathbb E Z=0\), and \(\tau\) is the variable mean gap. All bounds below are for sufficiently large \(\tau\); in particular cross jobs clear before the next cross arrives. Set \(m=\mathbb E C\) and
\[
d_\infty=\frac{1}{m}\mathbb E\!\left[U(H-V)_+
                         +\int_0^V(H-v)_+\,dv\right]>0.
\tag{1}
\]
There is an exact critical controlled rate \(\lambda_c(\tau)\) of the actual queue: the controlled population is regenerative positive recurrent below it, recurrent with infinite mean return to the empty cross-epoch atom at equality, and diverges to infinity almost surely above it. For constants \(c>0,\tau_0<\infty\) depending on the fixed laws,
\[
\lambda_c(\tau)=\frac1m-\frac{d_\infty}{m\tau}+O(\tau^{-1}e^{-c\tau}),
\qquad \lambda_c(\tau)\ \text{strictly increases on }[\tau_0,\infty).
\tag{2}
\]
Equivalently, capacity decreases strictly for all sufficiently small positive cross intensities \(q=1/\tau\), with exact right derivative \(-d_\infty/m\) at zero. In particular no instability teeth of any size survive in that sparse regime when the fixed smooth controlled-cycle noise is retained. No claim is made at nonsparse parameters beyond the core's local locking result.

In a saturated system, a cross arrival at age \(r\in[0,U+V)\) of the active controlled job delays the next controlled first-service start by
\[
d(r;U,V,H)=
\begin{cases}
(H-V)_+, &r<U,\\
(H-(U+V-r))_+, &U\le r<U+V.
\end{cases}
\tag{3}
\]
This follows from FIFO exactly as in the core: during controlled first service the cross waits until its end; during second service the first station is free. For the chosen sparse gaps there is no earlier cross outstanding. The initial-clearing assertion and uniform within-gap count bound from the core hold here too (the upper bound on a gap is finite at each fixed \(\tau\)). Let \(L_n\) be the lag from the \(n\)-th cross time \(T_n\) to the next controlled first start, including the delay from the new cross mark. It is in \([0,3(1+\epsilon)]\). Given \(L_n=l\) and the next gap, the process after time \(T_n+l\) and before the next cross is an ordinary free renewal sequence of controlled cycles of law \(C\), started fresh with its first-service start at time zero. The next pair is independent of \(L_n\) because the time of its first start is decided using only the current job and current cross marks; subsequent pairs can be drawn on their first starts. This shows \(L_n\) is a Markov chain. The same conditional description determines the first-start count and the next single-cross delay.

## 2. Exponential renewal smoothing, uniform reset, and exact capacity formula

Let \(u(t)=\sum_{k\ge1}p^{*k}(t)\) be the free renewal density, locally a finite sum since \(p\) is supported away from zero. For some \(c>0\),
\[
u(t)=m^{-1}+O(e^{-ct}),\qquad u'(t)=O(e^{-ct}).
\tag{4}
\]
For completeness: the Laplace transform \(\widehat p(z)=\int_0^\infty e^{-zt}p(t)\,dt\) is entire, and rapidly decays in \(|\operatorname{Im}z|\) uniformly on each bounded real strip by repeated integration by parts. It satisfies \(\widehat p(0)=1,\widehat p'(0)=-m\) and \(|\widehat p(iy)|<1\) for \(y\ne0\) because a density cannot be supported on a lattice coset. Thus \(1-\widehat p\) has no zeros in a sufficiently thin closed strip about the imaginary axis other than its simple zero at 0: use the high-frequency bound, compactness off the origin, and isolation near zero. For fixed small positive real part, \(u\) has Laplace transform \(\widehat p/(1-\widehat p)\) by summing the geometric series (\(u\) is exponentially integrable there). Fourier inversion is absolute. Move the integration line to real part \(-c\), picking up the sole residue \(1/m\); the horizontal contours vanish by rapid decay in the strip. The shifted transform and its product by \(z\) are integrable, giving both remainder bounds in (4) by absolute inversion and differentiation.

At free observation time \(t>2(1+\epsilon)\), the joint law of the current cycle's age \(r\) and marked service pair \((U,V)\) is
\[
u(t-r)\,\mathbf 1_{\{0\le r<U+V\}}\,dr\,\mathcal L(U,V)(dU\,dV).
\tag{5}
\]
Sum over all starts of the current cycle; the initial start at zero cannot still be current and every later start sees an independent new pair. At the next cross, use (5) with \(t=\tau+Z-l\), and independently draw \(H\). The new lag equals \(C-r+d(r;U,V,H)\). In particular, the event \(r\in[1.3,1.6]\) is strictly inside second service and leaves residual \(C-r<H\) for every allowed mark. On this event \(L_{n+1}=H\). The event is determined independently of the new cross service \(H\); by (4)–(5) it has conditional probability bounded below by \(p_0>0\) uniformly in existing lag and large \(\tau\). This gives a uniform Doeblin minorization by \(p_0\mathcal L(H)\), and hence a unique invariant \(\pi_\tau\) with uniform geometric convergence in total variation. It is also a genuine regeneration cut: before revealing the new \(H\) at such an event, subsequent first-start times depend only on \(H\) and fresh future data, not on the remaining service of the old controlled job, which ends before \(T+H\). In particular the numbers of cross gaps between such cuts have a geometric tail. The counts of controlled first starts up to a cut do not read its \(H\).

Write \(g_\tau(l)\) for the expected delay in (3) at the next cross given lag \(l\), and \(d_\tau=\int g_\tau\,d\pi_\tau\). Formula (5) and the uniform error in (4) give
\[
\sup_l |g_\tau(l)-d_\infty|=O(e^{-c\tau}).
\tag{6}
\]
The constant from inserting \(1/m\) in (5) is (1): integrate (3) first on the length-\(U\) first-service ages and then over the residual \(v\in[0,V]\) of second service. Also, for \(\tau'\ge\tau\) the lag transition kernels \(P_\tau\) and delay expectations obey
\[
\sup_l\|P_{\tau'}(l,\cdot)-P_\tau(l,\cdot)\|_{\mathrm{TV}}
+\sup_l|g_{\tau'}(l)-g_\tau(l)|
\le C_1(\tau'-\tau)e^{-c\tau}.
\tag{7}
\]
Indeed in (5) use the same jitter law and the same mark laws, differentiate the density factor in its time argument using the second bound of (4), and integrate over a fixed bounded age interval. The pushforward from the mark-age quadruple to lag and the bounded delay test cannot enlarge this estimate beyond a constant. By the Doeblin contraction, subtracting the two stationary equations gives
\(\|\pi_{\tau'}-\pi_\tau\|_{\mathrm{TV}}\le p_0^{-1}\sup_l\|P_{\tau'}(l,\cdot)-P_\tau(l,\cdot)\|_{\mathrm{TV}}\). Thus the right side of (7) also bounds \(|d_{\tau'}-d_\tau|\) up to a constant.

For each fixed sparse \(\tau\), in the saturated system the sum of the first \(n\) cross delays has expectation \(n d_\tau+O(1)\) uniformly in the initial marked phase, and divided by \(n\) converges almost surely to \(d_\tau\). For expectations this follows by the uniform Doeblin estimate and the bounded initial delay. For the almost-sure assertion, use the bounded Poisson solution \(h=\sum_{k\ge0}P_\tau^k(g_\tau-d_\tau)\), telescope its coboundary and apply the strong law of bounded martingale differences, both to this coboundary remainder and to the individual delay minus its conditional mean. Elapsed time through \(n\) cross gaps equals the sum of the complete unperturbed cycle durations for controlled first starts in that interval, plus those cross delays, with an error bounded by endpoint residuals of at most two controlled cycles and at most two cross delays. This is the accounting identity that each controlled first-start interval is its unperturbed cycle plus the delay caused by the single cross, if any, before its next first start; because the gaps are larger than the maximum lag and a full cycle, no two crosses can affect a single interval. Each counted first start is predictable before reading that job's pair, even conditional on the entire cross trace; the number of starts is bounded by a deterministic linear function of \(n\) at fixed \(\tau\), so the expected sum of those durations is \(m\) times the expected count. For the almost-sure sum use the iid service-pair law of large numbers along the random number of starts, which tends to infinity by bounded cycles and delays. First-start and completion counts differ by at most one. Denoting either count generically by \(D_n\), we have
\[
\frac{D_n}{n}\longrightarrow \kappa_\tau=\frac{\tau-d_\tau}{m}\quad\text{a.s.},\qquad
\mathbb E[D_n]=\kappa_\tau n+O(1)
\tag{8}
\]
with the expectation error uniform in initial saturated phase. The physical saturated capacity is \(\kappa_\tau/\tau\).

## 3. Why this is the actual stability threshold

Use the pre-cross epoch chain of the core. Let \(M_1<\infty\) be a deterministic upper bound for controlled completions or first starts in one gap. A population larger than \(BM_1+1\) ensures saturation throughout the next \(B\) intervals. Below \(\lambda_c=\kappa_\tau/\tau\), the uniform expectation in (8) gives negative population drift over a sufficiently large fixed number \(B\) of cross intervals outside that set. The exact bounded-set-to-empty argument is as in the core: attempts with no Poisson arrivals during a fixed long number of cross gaps have uniformly positive probability and drain any bounded number of jobs, while the stopped additive drift bounds the mean return time to the bounded set after failed attempts. This gives finite mean return to the empty cross-epoch atom and a stationary regime.

Above \(\lambda_c\), use auxiliary saturated counts on the same future data. The net arrivals minus first starts per gap has long-run mean \(\lambda\tau-\kappa_\tau>0\) by (8) and the Poisson renewal count law of large numbers, so its total running infimum is finite almost surely. Starting immediately at a regeneration cut before the new \(H\) is revealed, this law is the same independently of the previous phase. For some finite \(M\) its infimum exceeds \(-M\) with a fixed positive probability. To reach this situation from an arbitrary cross-epoch state, a fixed large Poisson burst in the beginning of the next gap raises the population beyond \(M+3M_1+3\) by the next cross, regardless of its state. The next full gap is saturated, and its terminal cross gives the certified reset with conditional probability at least \(p_0\), without reading the new \(H\). The population is still large at that cut. On the infimum event, the actual system remains saturated forever: crossing-time populations agree with the auxiliary net first-start counts up to one, and within any gap at most \(M_1\) further completions are possible. It then diverges. This gives a uniform conditional positive probability of eventual divergence at every cross epoch, so the conditional-probability martingale limit proves divergence almost surely.

At equality the saturated net first-start count \(S_n\) (Poisson outside arrivals minus controlled first starts through \(n\) gaps) oscillates. Indeed at certified regeneration cuts, the increments of this net count and the block lengths are iid, with finite second moment (geometric tail for number of gaps and finite bounded gap lengths), and the increment variance is positive by fresh independent Poisson randomness conditional on all queue and cross durations. The increment mean is zero by the iid cycle ratio law and (8). Thus its partial sums have liminf \(-\infty\), and so do the net counts at all cross epochs, from any initial lag after a finite acquiring segment. The actual queue cannot remain continuously busy forever from any cross epoch, or it would follow a saturated path to negative population. Hence it repeatedly reaches controlled emptiness, and at each such stopping time no Poisson arrivals until the next cross has a uniformly positive probability of giving the pre-cross empty atom, as in the core.

The mean return to the atom is infinite. For the auxiliary lag chain the conditional mean \(b(l)\) of one increment of \(S_n\) is bounded, with \(\pi_\tau b=0\) by (8). The uniformly convergent Poisson solution \(h=\sum_{k\ge0}P_\tau^k b\) gives a martingale \(S_n+h(L_n)-h(L_0)\). Fix \(J>2\|h\|_\infty\), and put \(\sigma=\inf\{n\ge1:S_n<-J\}\), finite almost surely by oscillation. If \(\mathbb E\sigma<\infty\), stopping that martingale would contradict \(S_\sigma+h(L_\sigma)-h(L_0)<0\). Optional stopping is valid under the hypothesized finite mean, by summing the integrable increments against the predictable indicators of not yet stopping; conditional expected increment magnitudes are uniformly bounded (Poisson mean per gap is fixed, and first starts are deterministically bounded in a gap). Thus \(\mathbb E\sigma=\infty\) for every initial lag. A positive-probability burst in the first gap from the empty atom raises the population above \(J+M_1+3\). Thereafter it cannot empty before the passage cross epoch of this auxiliary walk, by the same within-gap and endpoint bounds, giving infinite mean return from the atom. This is incompatible with a stationary cross-epoch probability by Kac, and with a stationary time process by taking its cross-epoch Palm law. This proves the claimed critical classification.

## 4. Eventual monotonicity

By (6), \(d_\tau=d_\infty+O(e^{-c\tau})\) with strictly positive \(d_\infty\), so \(\lambda_c=\kappa_\tau/\tau\) gives the expansion in (2). For \(0<\tau'-\tau\le1\), (7) and the invariant-law bound imply
\[
\frac{d_\tau}{\tau}-\frac{d_{\tau'}}{\tau'}
\ \ge\ \frac{\tau'-\tau}{\tau'}\left(\frac{d_\infty}{2\tau}-C_2 e^{-c\tau}\right)>0
\]
for all sufficiently large \(\tau\). Dividing any longer interval into increments of at most one proves strict monotonicity throughout the stated ray. This is why the bounded-noise persistence of finitely many teeth is not in conflict with smoothing by one fixed full service law as cross traffic becomes arbitrarily sparse.
