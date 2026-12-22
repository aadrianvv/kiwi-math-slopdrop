# MaxWeight transience for both Bramson–D’Auria–Walton simulation-only examples

Proposed proof, not externally refereed. [Bramson–D’Auria–Walton, *Stability and instability of the MaxWeight policy*, first preprint 2019, §5.1 and Figures 6–8](https://arxiv.org/pdf/1909.10825v1#page=19) state without proof the instability of a subcritical multiclass FIFO Kelly-type switched network, and describe its single-class geometric-service collapsed analog. Both remain presented there with simulations; the same scope is explicit in the [accepted paper and addendum](https://arxiv.org/pdf/1909.10825v2#page=19). Their proved Theorem 1 is a different topology with parallel banks. Here both §5.1 networks are transient under unit-rate Poisson arrivals, for every admissible \(\epsilon\le 1/20\), in the precise integer-schedule model. In the FIFO case the proof in fact works for any work-conserving ordering of the unit-work classes within a slow queue. It does not treat the specific \(\epsilon\approx0.1791\) plotted in the paper or all subcritical MaxWeight networks.

## 1. Model and two fluid observables

Write \(n=1/\epsilon\ge20,\ \delta=1/n,\ K=n^2-2n\in\mathbb N,\ \mu=n^2/K=(1-2\delta)^{-1}\); \(n\) is not assumed integer. Fast queues \(A_0,B_0\) have independent external batches of iid mean one and one unit of service per job. Each departing fast job goes to the opposite slow queue, where it needs \(K\) successive unit services at its \(K\) classes before exiting. At each class change it rejoins that same slow queue in the prescribed FIFO order. In the collapsed model, replace those \(K\) classes by one with independent geometric service requirements of mean \(K\). Scheduling uses the four customer counts, not their workload, and serves the jobs present first, after which all new and routed jobs are inserted. Schedules are nonnegative integer vectors with \(n\sigma_{i0}+\sigma_{i1}\le n^2\) on each side \(i=A,B\). The MaxWeight objective is \(\sum_jQ_j\sigma_j\); it maximizes separately on each side. Each offered service is then limited by the present job count. One work unit at a slow queue attempts one stage or, in the collapsed case, a geometric completion. The proof allows any tie choice among maximizing schedules.

The nominal load is \((1,K)\) on each side and is strictly inside the convex hull of available integer schedules. Indeed the hull contains the triangle with nonzero axis vertices \((\lfloor n\rfloor,0)\) and \((0,\lfloor n^2\rfloor)\), and
\[
  \frac1{\lfloor n\rfloor}+\frac K{\lfloor n^2\rfloor}
  \le \frac{\delta}{1-\delta}+\frac{1-2\delta}{1-\delta^2}<1.
\]
For a fluid-scaled path write \(x_i=\delta Q_{i0}\) and \(y_i=Q_{i1}\), each divided by the fluid scale. In the deterministic-stage network let \(w_i\) be remaining work in slow queue \(i\) divided by \(K\) and by the fluid scale. Count a stage completed but assigned to the next class at the same slot boundary as remaining at that slow queue with updated work. Then
\(y_i/K\le w_i\le y_i\). In the collapsed model use \(w_i=y_i\); its departure count is asymptotically the consumed work divided by \(K\). Let \(u_i,v_i\) denote the fluid instantaneous fast and slow service fractions in units of the capacities \(n,n^2\), from *actual* service, and \(U_i,V_i\) their integrals. For the opposite side \(j\ne i\),
\[
  x_i'=\delta-u_i,\qquad w_i'=n u_j-\mu v_i,\qquad
  u_i,v_i\ge0,\quad u_i+v_i\le1.
\tag{1}
\]
The deterministic-stage work equation is just conservation, unaffected by class order. The collapsed equation follows from the Bernoulli completion clock after actual work. Thus both models satisfy (1); in both \(w_i=0\) if and only if \(y_i=0\).

Two consequences justify using a workload gate even though schedules compare customer counts. Set \(\vartheta=\delta/(1-\delta)\). At almost every time with side \(i\) nonempty,
\[
     (1+\vartheta)u_i+v_i\ \ge\ 1-\delta^2 .
\tag{2}
\]
If \(y_i>0\) and \(x_i>0\), a maximizing integer schedule leaves less than 1 unit of slow work unassigned (otherwise an additional unit at positive-weight \(i1\) is profitable), and no scheduled service is truncated. If \(x_i=0,y_i>0\), the positive slow objective forces \(\lfloor n^2\rfloor\) slow units, regardless of fast scheduling. This also holds in a neighborhood with strict slow preference as used below: for sufficiently small \(x_i/y_i\) the all-slow choice is strictly optimal. If \(y_i=0,x_i>0\), large-fluid \(x_i/y_i\) instead forces \(\lfloor n\rfloor\) fast units. To check the latter even when the prelimit \(y_i\) is small but positive, reducing the fast allocation by \(k\ge1\) from \(\lfloor n\rfloor\) yields at most \(n(k+1)\) slow units, which is not profitable once \(Q_{i0}/Q_{i1}>2n\). Thus the actual fast fraction is \(\lfloor n\rfloor/n\ge1-\delta\), enough for (2).

More precisely put
\[
       G_i=(1-2\delta)w_i-x_i,\qquad
       \bar\mu=\mu\lfloor n^2\rfloor/n^2 .
\]
Whenever \(G_i>0\), the fast queue gets no service and the slow queue receives \(\lfloor n^2\rfloor\) work per unit time, so \(u_i=0,\ \mu v_i=\bar\mu\). Indeed \(x_i<(1-2\delta)y_i\) then, which implies \(Q_{i0}<(n-2)Q_{i1}\) in fluid units. A schedule with \(k\ge1\) fast jobs loses at least \(nk-1\) slow work units relative to all-slow. Its objective is smaller by at least \((2k-1)Q_{i1}>0\), a strict margin that persists on compact time intervals at positive gap. In particular \(\bar\mu>1\).

## 2. Deterministic amplification with a pre-tie gate

Normalize the start by \(x_A(0)=1,\ w_A(0)\le1+4\delta,\ x_B(0)+w_B(0)\le e=\delta/20\). No bound on class proportions is imposed. Define \(\widetilde L_A=\mu(1+\vartheta)x_A+w_A\). Until the first \(A\)-empty time \(t_A\), (1)–(2) and \(nU_B(t)\le n x_B(0)+t\) imply
\[
 \widetilde L_A(t)\ \le\
 \widetilde L_A(0)+n x_B(0)-\mu\delta(1-\delta-\vartheta)t .
\tag{3}
\]
Indeed its derivative is at most \(\mu(1+\vartheta)\delta+n u_B-\mu(1-\delta^2)\), and \(\mu-1=2\mu\delta\). The starting expression is less than \(5/2\) by \(\delta\le1/20\). Consequently \(t_A<2.8n\), and \((\mu-1)t_A<6\), using \(1-\delta-\vartheta\ge1-1/20-1/19>0.897\). At emptiness \(U_A(t_A)=1+\delta t_A\). Before emptiness the bound \(V_B(t)\le t\) also gives
\[
 w_B(t)\ge n(1-x_A(t))-(\mu-1)t .
\tag{4}
\]
Hence \(w_B(t_A)>n-6\), \(x_B(t_A)\le e+\delta t_A<3\), and \(G_B(t_A)>9\). Uniform positivity of the total count up to \(t_A\) follows directly: if \(x_A\ge1/2\) it suffices; otherwise (4) gives \(w_B>n/2-6\ge4\).

For a robust stopping rule first detect \(\widetilde L_A\le1/10\) and \(G_B\ge3\) together; the inequalities are both strict at \(t_A\). From any such detection at or before \(t_A\), stop at the first ensuing \(G_B=h=\delta/2\). Until then \(B\) is in the strictly all-slow region. The active \(A\) drains to zero within \(1/8\) time after detection, by (2) and (3)'s differential estimate with \(u_B=0\); the drain coefficient is now \(\mu[1-\delta^2-(1+\vartheta)\delta]>4/5\). This cannot be interrupted by reaching \(h\), because \(G_B'\ge-(\bar\mu+\delta)>-1.2\) while \(B\) stays slow and \(G_B\) started at least 3. Once empty, \(A\) remains empty while \(B\) is strictly slow: its workload \(w_A\) has no inflow; if \(x_A>0\), it must receive the full fast effort \(\lfloor n\rfloor/n>\delta\) and hence cannot increase from zero. By (1) its actual fast output to \(B\) then has rate one. Accordingly \(B\) has \(x_B'=\delta,\ w_B'=1-\bar\mu\), and
\[
       -G_B' = D :=\delta+(1-2\delta)(\bar\mu-1),
       \qquad \delta\le D\le3\delta .
\]
The gate therefore crosses \(h\) strictly, still well before any actual queue-count tie. At that time \(t_*\),
\[
 x_B(t_*)=
 \frac{\delta[(1-2\delta)w_B(t_A)-h]
       +(1-2\delta)(\bar\mu-1)x_B(t_A)}{D}
 >\frac{(1-2\delta)(n-6)-h}{3}>4 .
\tag{5}
\]
The new workload ratio is \(w_B/x_B=(1+h/x_B)/(1-2\delta)<1+4\delta\). Side \(A\) is zero, so the swapped section holds with strict margins. The lower bound on total count persists from \(t_A\) to \(t_*\), since \(w_B\) decreases to a value above 4. All these gates finish before \(H=6n^2\): at \(t_A\), \(w_B\le e+n+t_A<4n\), and \(D\ge\delta\). In particular the constants work for each permitted real \(n\), not just integer \(n\).

## 3. Uniform stochastic gate transfer and divergence

Fix the model parameter \(n\). Given a large section with \(M=\delta Q_{A_0}\), divide the initial section variables by \(M\); in the deterministic-stage model the actual remaining workload is a function of the current class labels. In the collapsed model use the current customer count as the workload proxy. Observe the two gates on the discrete time grid, with thresholds \(M/10,3M\), then \(hM\); stop the search at \(\lceil HM\rceil\). These are stopping times; computing them for the proof does not change scheduling. From any starting slot and history, on the horizon \(HM\) the independent cumulative external batches differ from their mean paths by at most \(aM\) with failure probability at most \(C e^{-cM}\) for any fixed \(a>0\), by an exponential maximal estimate or Chernoff and a union bound. This uses iid rate-one batches with an exponential moment. For the geometric model include the same event for both Bernoulli completion processes indexed by all consumed work units up to \(n^2HM\). The work clocks are adaptive, but the estimates are uniform over their potential index ranges, and geometric memorylessness gives fresh trials conditional on the stopped state.

From any sequence of paths whose scaled primitive error goes to zero as \(M\to\infty\), extract a uniformly convergent subsequence of the cumulative effort and count paths on \([0,H]\). Their scaled initial values are in a compact set: in the deterministic-stage model the bound \(y_i\le K w_i\) supplies the only extra initial bound needed. Effort paths and stage departures have uniform scaled Lipschitz bounds up to the vanishing rounding error, and the cumulative exogenous paths converge uniformly to lines. Formula (1) follows by exact balance (or by the primitive geometric-success estimates). Scheduling implications (2) and strict slow service pass to the limit on compact intervals on which their positive margins hold, and at almost every point of the resulting sets. No regularity or compactness of the full sequence of ordered FIFO profiles is used.

The first discrete detection occurs no later in the limit than \(t_A\), because its conditions hold strictly at \(t_A\). Any limiting detection time satisfies the two weak inequalities, and the estimates of §2 apply starting at that time: the gap stays uniformly above \(h\) up to \(A\)-emptiness, and subsequently crosses \(h\) strictly. The discrete second gate times therefore converge to that crossing along the subsequence. At the crossing (5) gives strict growth by more than four and strict swapped-section inequalities; the lower count bound also holds uniformly throughout the pre-gate path. By contradiction and compactness, there is some fixed \(a>0\) and a finite threshold \(M_0\) so that for all \(M\ge M_0\) the primitive event implies a switched section with \(M'\ge4M\), using unchanged section tolerances, and total count at least a fixed positive multiple of \(M\) throughout the stage. This is uniform over the initial FIFO class configuration and tie decisions.

Now alternate the same two stopped gates. On each successive stage conditional failure is at most \(C e^{-c M_k}\), with \(M_k\ge 4^k M_0\) if the preceding stages succeeded. Enlarging \(M_0\) makes the sum of these failure bounds below one. On the positive-probability event of success forever, the total count tends to infinity over the whole time axis by the inter-gate lower bounds. In particular deterministic unit arrivals also permit escape from a sufficiently large initial section. For Poisson(1) arrivals one can reach an arbitrarily large exact section from zero by just one external batch at \(A_0\) and zero at \(B_0\). Conversely zero is accessible from any finite state via no external arrivals and successful service where stochastic: each slot with nonempty queues serves at least one unit and reduces the remaining total route work, until empty. The class accessible from zero is therefore transient for any fixed or state-based randomized tie and within-queue rule (use the state including FIFO class order in the multiclass case). Thus the genuine multiclass FIFO and collapsed geometric examples both exhibit the transient behavior asserted in §5.1, with explicit small-\(\epsilon\) scope.
