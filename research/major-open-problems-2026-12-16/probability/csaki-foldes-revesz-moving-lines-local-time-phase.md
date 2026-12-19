# Moving planar lattice lines: diffusive law and a sharp logarithmic almost-sure transition

**Research draft, 19 December 2026.** [Csáki–Földes–Révész (2005), §5.2(2), author PDF p. 28](https://arxiv.org/pdf/math/0401233#page=28) ask what happens to the maximal local time when lines or subspaces recede to distance \(d(n)\to\infty\). We give exact deterministic-time laws at the diffusive scale for parallel planar lines, and the sharp almost-sure liminf/limsup for offsets \(\sqrt n/(\log n)^\kappa\). The moving-line maximum can exceed its deterministic-time limit on infinitely many horizons because the line sweeps across already visited sites. This addresses these planar regimes of the printed question, not arbitrary moving directions, arbitrary distance sequences almost surely, or the higher-dimensional subspace or moving-disk clauses.

Let \(S\) be planar nearest-neighbor simple symmetric walk from zero, \(u\) a unit vector proportional to a fixed primitive integer normal, and \(\Delta>0\) the spacing of \(u\cdot\mathbb Z^2\). For \(d\in\Delta\mathbb Z\), let
\[
  Z(n,d)=(\log n)^{-2}\max_{x\in\mathbb Z^2:\ u\cdot x=d}L_n(x),
 \qquad L_n(x)=\sum_{j=0}^n\mathbf1_{\{S_j=x\}} .
\]
An unvisited line has value zero.

**Theorem.** For any deterministic \(d_n\in\Delta\mathbb Z\) with \(|d_n|/\sqrt n\to a\in[0,\infty]\), \(Z(n,d_n)\) converges in law to
\[
 \frac1{2\pi}\cdot\mathrm{Bernoulli}\!\left(2[1-\Phi(\sqrt2\,a)]\right),
 \tag{1}
\]
where \(\Phi\) is the standard normal distribution function, and \(a=\infty\) means parameter zero. In particular at \(a=0\) convergence is in probability to \(1/(2\pi)\).

For fixed \(c>0\), \(\kappa\in\mathbb R\), set \(d_n=\Delta\lfloor c\sqrt n/(\Delta(\log n)^\kappa)\rfloor\) for large \(n\). If \(\kappa<0\), the line is eventually unvisited almost surely. For \(\kappa\ge0\), almost surely
\[
\begin{array}{c|cc}
 &\liminf_n Z(n,d_n)&\limsup_n Z(n,d_n)\\ \hline
 0\le\kappa\le1&0&1/\pi\\
 \kappa>1&1/(2\pi)&1/\pi .
\end{array}
\tag{2}
\]
Moreover for \(\kappa>1\) and each \(C<\infty\),
\[
 \liminf_n\ \min_{\substack{d\in\Delta\mathbb Z\\ |d|\le C\sqrt n/(\log n)^\kappa}}
                  Z(n,d)\ \ge\ 1/(2\pi) \quad\text{a.s.}
 \tag{3}
\]
This is a simultaneous **lower** bound only, not a simultaneous upper over all lines.

## 1. Trial estimates

Use [Rosen's successful-point trials](https://arxiv.org/pdf/math/0503108#page=7) in the exact square \(U_k=[2r_k,3r_k]^2\cap\mathbb Z^2\), \(r_k=e^k k^{3k}\), up to a local exit radius \(K_k=16r_k\), with center \(c_k=(5r_k/2,5r_k/2)\). The [fixed-line companion §§2–3](./csaki-foldes-revesz-planar-line-maximal-local-time.md) proves from Rosen's Lemmas 3.1–3.2 that for each fixed \(\xi>0\), a trial on a relative target line within distance one of \(c_k\) has probability at least a constant \(p>0\) of producing a site on that line with \((2/\pi-\xi)(\log K_k)^2\) visits. The bound is uniform over all lattice-admissible offsets of this one orientation, by his square estimates and the one-dimensional candidate pair count. The corresponding whole-square trial finds a site in \(U_k\) with \((4/\pi-\xi)(\log K_k)^2\) visits with positive probability, by Rosen's own two-dimensional pair sum (equation (3.15) and Lemma 3.1, with his parameter tending to 2).

For target level \(d\), start each trial when the normal coordinate \(X_t=u\cdot S_t\) first crosses \(s=d-u\cdot c_k\) from its current side. The overshoot is at most one. After the trial exits a local disk centered at that start, wait for the next crossing of \(s\), and repeat. The same normal-level procedure can place the center of the whole candidate square around any real \(d\), with error at most one in the normal coordinate. The expected local-disk exit duration is at most \((K_k+1)^2\). The crossing-time tail from distance \(y\) on either side is at most \(C(y+1)/\sqrt t\), from the bounded-step normal coordinate of variance \(1/2\) (the two stopped martingales in the fixed-line companion §3). Each post-trial distance is at most \(K_k+2\), independent of how distant the initial target is. For \(J=O(\log n)\), \(K_k\le n^{1/2-\delta}\), and any fixed \(\eta>0\), after the **first** crossing already occurred, the first \(J\) trials including intervening waits finish within \(\eta n\) except with probability
\[
  C J\big((K_k+1)\sqrt{J/(\eta n)}+(K_k+1)^2 J/(\eta n)\big)=o(1).
  \tag{4}
\]
The conditional probability that none of the \(J\) complete, untruncated trials succeeds is at most \((1-p)^J\). These estimates are uniform conditionally on the first crossing location. In every use, the largest \(k\) with \(K_k\le n^{1/2-\delta}\) has \(\log K_k/\log n\to1/2-\delta\).

## 2. Deterministic-time law

For \(0\le a<\infty\), the probability that \(X\) crosses the shifted level \(s=d_n-u\cdot c_k\) by time \((1-\eta)n\) converges to \(2[1-\Phi(\sqrt{2/(1-\eta)}\,a)]\), by the one-dimensional invariance principle and reflection for Brownian motion of variance \(1/2\) per unit time. Use symmetry for either sign of the level, and the continuity of the Brownian maximum law at zero when \(a=0\). On that first crossing, run the line trials of §1, with \(J\to\infty\) of order \(\log n\). By (4), for any fixed \(h<1/(2\pi)\), choosing \(\xi,\delta\) sufficiently small yields \(Z(n,d_n)>h\) with conditional probability \(1-o(1)\). Conversely a hit of the actual line requires that \(X\) at least cross \(d_n\) by time \(n\), whose probability tends to \(2[1-\Phi(\sqrt2\,a)]\). In the case \(a=\infty\), the maximal inequality gives hit probability tending to zero. Send \(\eta\downarrow0\) to match the probabilities at every \(0<h<1/(2\pi)\).

For every prescribed deterministic line at a horizon \(n\), the probability of exceeding \(1/(2\pi)+\varepsilon\) tends uniformly to zero. Indeed within the deterministic radius \(n^{1/2+\eta}\) there are \(O(n^{1/2+\eta})\) points of that line uniformly in its offset; at each, \(\Pr(L_n(x)\ge m)\le(1-\Pr_0(\tau^+_0>n))^{m-1}\), by the independent interreturn intervals following the first hit. The planar tail is \(\Pr_0(\tau^+_0>n)\sim\pi/\log n\), so the first moment is \(o(1)\) with \(\eta<\pi\varepsilon\); the whole path remains within this radius with probability \(1-o(1)\), by the maximal inequality. This is a uniform probability bound for one line at a time, not an estimate of the probability of a supremum over all offsets. Together these prove (1).

## 3. Simultaneous high values when \(\kappa>1\)

Put \(N=2^m\), choose a target normal bound covering all \(|d|\le C\sqrt n/(\log n)^\kappa\) for \(N\le n\le2N\), and take \(D=A\sqrt N/(\log N)^\kappa\) with \(A\) sufficiently large depending on \(C\). Choose \(K_k\le N^{1/2-\delta}\) as in §1. Every such target's shifted level \(s=d-u\cdot c_k\) is in \([-D/2,D/2]\) for large \(N\) since \(K_k=o(D)\). Starting with a trip to \(-D\), run a fixed number \(Q\) of complete alternating sweeps of the normal coordinate between levels \(-D\) and \(D\) (use crossings, not exact hits). They all finish by \(N\) except with probability at most \(C_Q(D+1)/\sqrt N\) by the crossing tail and splitting \(N\) among the \(Q+1\) passages. This probability is summable in \(m\) precisely in the stated sufficient range \(\kappa>1\).

For each given target separately, in a sweep start its first small local trial when \(X\) crosses \(s\) from the starting side. A local trial started at \(s\) up to overshoot cannot encounter the far end of the sweep before exiting its little disk: the normal distance to the far level exceeds \(D/2-1>K_k\). After that trial exits, attempt another restart at \(s\) before the sweep ends. If on the far side of \(s\), the probability of reaching the far end before recrossing \(s\) is at most \(C(K_k+1)/D\), by the stopped one-dimensional mean martingale between the two levels and the exit overshoots of at most one. Explicitly in the increasing sweep, for current \(s<y\le s+K_k+2\), the stopped value minus \(s\) is at least \(D-s\) at far exit and at least \(-1\) otherwise, so far exit has probability at most \((y-s+1)/(D-s+1)\). If on the starting side, one must cross \(s\) before reaching the far end, and the obstruction is absent. Decreasing sweeps follow by reflection.

Therefore the conditional probability of not succeeding on this target in a complete sweep is at most
\[
  (1-p)^J+CJ(K_k+1)/D .
  \tag{5}
\]
Indeed at most \(J\) restarts can be blocked by far exit; if none is blocked, the conditional trial bound iterates, because whether a trial starts is known at its start and an actual started trial finishes before the sweep end. With \(J=\lceil B\log N\rceil\) and \(B\) sufficiently large, (5) is \(N^{-\delta+o(1)}\). For any fixed target it can be multiplied over the \(Q\) sweeps by conditioning at the successive sweep starts. Take \(Q>2/\delta\), and union bound over the \(O_u(D+1)\) target offsets; the combined failure probability is summable. We do **not** condition one target's trial construction on success of any other target, or require independence among targets: the common sweeps are the same path, and the multiplication is only for one target across sweeps.

Hence eventually all these lines already have the small-trial lower counts by \(N\), and they retain those counts on \([N,2N]\). The logarithmic normalization is asymptotically unchanged. Send \(\delta,\xi\downarrow0\) through countably many choices to get (3). For the prescribed \(d_n\) and \(\kappa>1\), this proves the liminf lower bound in (2). The opposite liminf inequality follows from (1), since convergence in probability to \(1/(2\pi)\) provides a deterministic subsequence converging there almost surely.

## 4. Infinitely many misses when \(0\le\kappa\le1\)

Let \(\sigma_j\) be the successive strict ascending ladder epochs of \(X\) (\(\sigma_0=0\)); the ladder height after \(j\) increases is at most \(j\) since a walk increment is at most one. The successive duration gaps \(T_j=\sigma_j-\sigma_{j-1}\) are iid by strong Markov and translation of the level, and the epochs are finite by the crossing tail (hitting a level one unit above the current maximum is enough).

We need the bound \(\Pr(T_j>t)\ge c_0/\sqrt t\). On the first step, with probability at least \(1/4\) the walk goes below zero by at least \(1/\sqrt2\), since one of the two coordinate magnitudes of \(u\) is at least \(1/\sqrt2\). The stopped mean at the first return to \([0,\infty)\) or passage below \(-B\sqrt t\) gives probability at least \(c/(B\sqrt t+1)\) of the latter occurring first, using bounded overshoots and the upper exit being nonnegative. From that lower point the martingale maximal inequality gives probability at least \(1/2\) of staying negative for \(t\) more steps, for a large fixed \(B\). On this event the strict ascending epoch is after \(t\) regardless of how long it took to reach the lower point. This proves the claimed tail.

Take \(A_0\) large (depending on \(c,\kappa\)). The independent events \(T_{j+1}>A_0 j^2(\log(j+1))^{2\kappa}\) occur infinitely often, since their probabilities are bounded below by \(c'/[j(\log(j+1))^\kappa]\). At \(n=\sigma_{j+1}-1\), the maximum of \(X\) up to \(n\) is still at most \(j\), but \(n\ge T_{j+1}-1\). As the function \(c\sqrt t/(\log t)^\kappa\) is eventually increasing, its value at this actual \(n\) is at least its value at the deterministic gap threshold minus one. The latter is asymptotic to \(c\sqrt{A_0}j/2^\kappa\), greater than \(2j\) for sufficiently large \(A_0\). Rounding changes it by less than \(\Delta\), so the line at \(d_n\) has never been visited along these infinitely many horizons. This gives liminf zero. If \(\kappa<0\), the eventual bound \(\sup_{t\le n}|X_t|=O(\sqrt{n\log\log n})\) from the ordinary one-dimensional LIL is \(o(d_n)\), proving the stated eventual nonvisitation.

## 5. The moving limsup equals the whole-plane maximum for \(\kappa\ge0\)

At \(N\), the interval of upcoming levels \([d_N,d_{2N}]\) has length asymptotic to \((\sqrt2-1)c\sqrt N/(\log N)^\kappa\). For any fixed \(\delta>0\), this dominates \(K_k\le N^{1/2-\delta}\). Put \(z=(d_N+d_{2N})/2\), and start whole-square trials by crossing \(z-u\cdot c_k\) in the normal coordinate. For every such trial the whole translated candidate square has its normal projection inside \([d_N,d_{2N}]\), since its normal width is \(O(K_k)\) and its centered normal displacement is at most one. At any horizon \(t\) between \(N\) and \(2N\), the rounded line changes level by zero or \(\Delta\) in each step, for large \(N\): the unrounded function is eventually increasing with increments tending to zero. Therefore **every** lattice normal level in \([d_N,d_{2N}]\) is attained at one of these integer horizons. The actual projection of any lattice candidate belongs to \(\Delta\mathbb Z\), so no parity or gcd obstruction can prevent its use.

To produce whole-square successes before \(N\) infinitely often, set \(N_j=2^{j^2}\) and use only increments after \(2N_{j-1}\) in each fresh block. Almost surely \(|X_{2N_{j-1}}|\le\sqrt{N_j}/j\) eventually, by the variance maximal bound and summability of \(j^2N_{j-1}/N_j\). Given any such initial point, the probability of crossing the initial shifted level by \(N_j/2\) is bounded below by a positive constant: the required increment, in the correct direction from the current side, has magnitude at most a fixed multiple of \(\sqrt{N_j}\), and the ordinary normal-coordinate CLT at the end of the available interval bounds this crossing probability from below uniformly. Conditional on the initial crossing by \(N_j/2\), (4) and the whole-square positive-probability trial give a success before \(N_j\) with probability tending to one uniformly. The shifted level is deterministic and all candidates remain in the indicated normal slab regardless of the initial tangential location. Thus the event of at least one such thick site by \(N_j\) has conditional probability bounded below eventually a.s. given the history at \(2N_{j-1}\). The conditional Borel–Cantelli lemma gives infinitely many successes.

For every such success, choose a later time \(t\in[N_j,2N_j]\) when its actual projection is the target level; its local-time count attained by \(N_j\) is still present. Since \(\log t/\log N_j\to1\), the whole-square trial estimate in §1 gives a limsup at least \((4/\pi-\xi)(1/2-\delta)^2\). Send \(\delta,\xi\downarrow0\) and use the global [Dembo–Peres–Rosen–Zeitouni maximum](https://www.math.csi.cuny.edu/~rosen/64-erdos-taylor.pdf#page=2) for the upper \(1/\pi\). This finishes (2). In particular even for every \(\kappa>1\), the normalized maxima do not converge almost surely, although (1) gives convergence in probability.
