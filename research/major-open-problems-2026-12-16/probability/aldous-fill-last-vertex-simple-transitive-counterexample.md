# The last covered vertex need not approach uniformity on simple vertex-transitive graphs

**Theorem.** There are connected simple vertex-transitive graphs \(G_r\), with \(|G_r|\to\infty\), for which the last newly visited vertex \(W_r\) of simple random walk started at a deterministic vertex satisfies
\[
 \liminf_{r\to\infty}
 d_{\rm TV}\bigl(\mathcal L(W_r),\operatorname{Unif}(V(G_r))\bigr)>0.
 \tag{1}
\]
One can take \(G_r=C_r\square K_{m_r}\) with \(m_r=\lceil e^{ar/2}\rceil\) for Lebesgue-almost every fixed \(a>0\). In fact the scaled cycle coordinate of \(W_r\) converges to the terminal position of Brownian motion on the unit circle at the first time all spatial local times have reached \(a\), and that terminal position is not uniform.

This answers [Aldous–Fill, *Reversible Markov Chains and Random Walks on Graphs*, §7.1.5, Open Problem 7.10 (January 1994 chapter)](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch7.S1.html#Ch7.Thm10) negatively for the literal simple unweighted vertex-transitive model, not just its weighted relaxation. The examples have unbounded degrees and do not settle a possible bounded-degree version. [Lovász–Winkler (1993)](https://doi.org/10.1002/jgt.3190170505) classify graphs with exact finite uniformity off the starting vertex; their theorem does not exclude asymptotic uniformity. [Berestycki–Hermon–Teyssier, Theorem 4.8](https://arxiv.org/pdf/2202.02255#page=39) describe last uncovered sets in their fixed-degree diameter regime. Neither addresses the exponentially wide product used here. The ordinary Brownian circle cover time concerns visiting every point, not reaching a positive local time at every point. [Belius, *Cover levels and random interlacements*](https://arxiv.org/abs/1103.2079) is a neighboring local-time cover result for infinite cylinders, not a result on the terminal law at a minimum-local-time threshold on a finite cycle. Targeted searches on the literal question, last-vertex laws, cycles of cliques, and multiple cover times did not locate the counterexample or the Brownian nonuniformity argument below.

## 1. Local-time operations on a Brownian interval

Use standard Brownian motion, generator \(\frac12\partial_x^2\), with occupation local times normalized by \(\int_0^t g(B_s)\,ds=\int g(x)L_t(x)\,dx\). Local times are jointly continuous. We need two elementary operations on a line interval, which also apply to lifts of proper open circle arcs.

**Collecting local time.** Suppose \(K\) is a compact subinterval of an open interval \(U\). Starting at any point of \(U\), there is positive probability of accumulating more than any given finite amount \(b\) of local time at every point of \(K\) while still in \(U\), then hitting any prescribed endpoint of the operation in \(U\) before leaving \(U\). To see this, choose \(h>0\) so each closed \(h\)-neighborhood of a center in \(K\) lies inside \(U\). For Brownian motion started at the center, the local time there at first exit from that neighborhood has exponential distribution with mean \(h\). By continuity there are deterministic \(\delta,\eta>0\) such that the local-time increment exceeds \(\eta\) on its entire \(\delta\)-neighborhood with positive probability, uniformly by translation for such centers. Cover \(K\) by finitely many of these neighborhoods, and at each center repeat the stopped experiment sufficiently many times. Travel between exit points and prescribed centers within \(U\) has positive probability by the one-dimensional exit probabilities. The finite sequence of successes has positive probability by strong Markov. For the exit local-time law itself, with start 0 and exit time \(D_h\) from \((-h,h)\), Tanaka's formula shows \(e^{-\lambda L^0_t}(1+\lambda |B_t|)\), stopped at \(D_h\), is a bounded martingale. Thus \(\mathbb E e^{-\lambda L_{D_h}(0)}=(1+\lambda h)^{-1}\).

**Crossing with arbitrarily small local-time increment.** Between two distinct fixed points \(u<v\), one can travel to \(v\) inside any prescribed open interval containing \([u,v]\), with the supremum of the local-time increment below any fixed \(\eta>0\), with positive probability. In the unit-scale experiment from 0 to the first hit of 1, the event of hitting 1 before \(-1\) and having supremum of local time at most a finite constant \(C\) has positive probability for sufficiently large \(C\). Indeed the exit event has positive probability and local time up to that exit is jointly continuous with compact support. Divide \([u,v]\) into \(N\) equal steps of length \(h=(v-u)/N\) and require the scaled experiment at each consecutive first hit. Each piece stays in its start's \([-h,h]\)-interval and deposits at most \(Ch\) at any point. The supports overlap with multiplicity at most three, so \(3Ch<\eta\) for large \(N\), and the path remains in the prescribed open interval. The reflected version allows either direction.

The same collecting operation on finitely many small arcs covering the circle, repeated until successive successes, also shows that Brownian circle local time eventually exceeds any prescribed level everywhere, almost surely. More explicitly, each specified center is hit again almost surely, so the positive success chance of the local experiment is available after every failed attempt. A finite number of desired successes for each of finitely many centers therefore occurs in finite time almost surely.

## 2. The Brownian terminal law is never uniform at a positive level

On the circle \(\mathbb T=\mathbb R/\mathbb Z\), let
\[
 M(t)=\min_{z\in\mathbb T}L_t(z),\qquad
 \tau_a=\inf\{t:M(t)\ge a\},\qquad U_a=B_{\tau_a},\quad a>0.
\]
The previous paragraph gives finiteness of \(\tau_a\). For a fixed open arc \(A\), write \(F_A(x)=\mathbb P_x(U_a\in A)\). If an initial nonnegative continuous local-time profile supported away from \(A\) is added to a Brownian suffix whose terminal position lies in \(A\), that suffix retains its terminal time and position. To prove this pathwise, the suffix stays in \(A\) throughout a time interval just before its original terminal time, by continuity and openness. At any earlier time in that interval there is still a deficit somewhere in \(A\): outside \(A\) the suffix local times have not increased between this time and the terminal time, so they are already at level \(a\). Adding the profile leaves the deficits in \(A\) unchanged, and hence cannot make the terminal time earlier, whereas it can never make it later. This does not require uniqueness of a minimizer or strict increase at that time.

Take \(I=(-1/8,1/8)\) modulo 1, \(A=(3/8,5/8)\), \(K=[-1/16,1/16]\), and \(J=[7/16,9/16]\). Start at 0, and stop the prefix on first exit \(\sigma\) from \(I\). Its local times are supported in \(\overline I\), disjoint from \(A\). The pathwise implication and strong Markov give \(F_A(0)\ge \mathbb E_0 F_A(B_\sigma)\). We show strict inequality by a positive-probability event:
* The prefix accumulates \(>a\) on all of \(K\) before exiting at \(1/8\). Apply the collecting operation within \(I\), then the positive chance of exit on that side.
* Starting at \(1/8\), the fresh suffix collects \(>a\) on \([1/16,7/16]\) inside \((1/32,15/32)\), and ends at \(29/64\). It then crosses to \(19/32\) within, say, \((7/16,5/8)\), with total additional local time everywhere less than \(a/2\). This is the only stage so far that can visit \(1/2\).
* The suffix next collects \(>a\) on \([9/16,15/16]\) inside \((17/32,31/32)\), ending at \(9/16\). It now collects \(>a\) on \(J\) while remaining inside \(A\).

Each step uses one of the positive-probability operations above, begun from the prescribed previous endpoint. All suffix stages avoid the point 0 on the circle. Before the final stage the profile, even including the prefix, is still below \(a\) at \(1/2\). At the end of that stage the suffix has \(>a\) everywhere outside \(K\), and the prefix covers the deficit on \(K\). Thus with the prefix adjoined the terminal time occurs in the stage confined in \(A\). Without the prefix, the suffix at the end of the stage still has zero local time at 0, and can only finish subsequently in \(K\): a terminal position outside the closed set \(K\) would, by continuity, have an immediately preceding time interval with no increments in \(K\), contradicting the first threshold crossing. In particular the suffix terminal position is not in \(A\). The positive event proves
\[
 F_A(0)>\mathbb E_0 F_A(B_\sigma).
 \tag{2}
\]
If the terminal law from 0 were uniform, rotation invariance would make it uniform from every start, contradicting (2). This argument works for every \(a>0\).

## 3. Joint cycle-walk and local-time convergence

Here is a coupling proof of the required classical one-dimensional invariance principle, including its normalization. Take real Brownian motion with its projection \(B\) on \(\mathbb T\), and stop the real path successively at displacements \(\pm1/r\) from the previous stopping point, at times \(D_j\), with \(D_0=0\). The positions multiplied by \(r\) form a simple symmetric walk \(S_j\) on \(\mathbb Z\). The successive times \(D_{j+1}-D_j\) are iid distributed as \(r^{-2}\) times the unit Brownian exit time of finite second moment and mean 1. The local-time increment at the starting lattice site of that step is distributed as \(r^{-1}E_j\), with \(E_j\) standard exponential by the calculation in §1. No other \(r^{-1}\)-lattice point gains local time on that segment (a boundary lattice point is first hit at the end). By reflection the increment is independent of the step sign, and by strong Markov the step pairs are iid. In particular \((E_j)\) is independent of the whole embedded walk. The same statements about increments hold modulo 1 on grouping each site by its residue.

Drive a continuous-time walk \(Y_r\) on \(C_r\) by the same step signs, with independent rate-2 exponential holding times \(H_j\). Its scaled time after \(j\) steps is \(t_j=2r^{-2}\sum_{i<j}H_i\). For every finite \(T\), uniformly for \(j\le(T+2)r^2\), both \(D_j\) and \(t_j\) differ from \(j/r^2\) by \(o_{\mathbb P}(1)\), by the maximal second-moment inequality. The walk path at scaled time \(t\) is \(b_r(t)=Y_r(r^2 t/2)/r\) modulo 1. For a residue \(i\) define its scaled occupation
\[
 \ell_r(t,i/r)=\frac2r\int_0^{r^2t/2}\mathbf1_{\{Y_r(s)=i\}}\,ds .
 \tag{3}
\]
At \(t=t_j\) it is \(r^{-1}\) times the sum of \(2H_i\) over steps starting in that residue up to \(j\); Brownian local time at \(D_j\) is the same sum with \(E_i\) instead. These sums are each uniformly \(o_{\mathbb P}(1)\) away from \(r^{-1}\) times the corresponding visit counts. In detail, the number of visits to any residue by \(j_0=\lceil(T+2)r^2\rceil\) is \(O_{\mathbb P}(r)\), uniformly over residues: conditional on the walk, a residue with at least \(K r\) visits has a sum of its first \(\lceil K r\rceil\) standard exponentials at least \(K r/2\) except on an exponentially small event; union bound over \(r\) residues and use boundedness in probability of \(\sup_z L_{D_{j_0}}(z)\). For visit counts at most \(K r\), exponential concentration of the corresponding partial sums of \(E_i\) or \(2H_i\), with any fixed error \(\varepsilon r\), dominates a union bound over residues and all partial counts. This proves the assertion by taking \(K\) large. The last incomplete graph hold adds at most \(2r^{-1}\max_{j\le j_0}H_j=o_{\mathbb P}(1)\). Time changes are uniformly small and Brownian paths and local times are continuous. Hence jointly, with spatial linear interpolation of (3),
\[
 (b_r,\ell_r)\ \longrightarrow\ (B,L)
 \quad\text{uniformly on each compact time horizon, in probability under this coupling.}
 \tag{4}
\]
In particular the minimum of \(\ell_r\) over residues converges uniformly on compact time intervals to \(M\).

## 4. A simple graph whose cover clock is the positive local-time threshold

Fix \(a>0\) with the following regularity: almost surely \(M\) has no nontrivial time interval on which it is equal to \(a\). Such deterministic \(a\) form a full Lebesgue measure subset of \((0,\infty)\): a continuous nondecreasing function has countably many plateau levels, detectable by rational time pairs, and Fubini applies. At any such \(a\), for \(\delta>0\),
\[
 M((\tau_a-\delta)_+)<a<M(\tau_a+\delta)\qquad\text{a.s.}
 \tag{5}
\]
This selects a level without needing uniqueness or regularity of the minimizing spatial point.

On the simple Cartesian product \(G_r=C_r\square K_{m_r}\), take each edge to carry jump rate 1. Every degree is \(m_r+1\), so the sequence of visited vertices is that of ordinary simple random walk. Its base process is \(Y_r\) above; independently the color process refreshes to a uniformly random color at rate \(m_r\), including null refreshes. This yields rate 1 to every other color in the same layer. Base jumps preserve the color. Conditional on the entire base path, after switching to each layer's own occupation clock the refreshes into each of its colors are independent rate-1 Poisson processes across layers and colors. This follows by marking the refresh process by its uniform color, then restricting to the disjoint time sets occupied by the layers; passage to their occupation clocks preserves Lebesgue time there. Each layer has infinite total occupation time almost surely. Let \(E_{i,c}'\) be these first refresh times in the local clocks, iid \(\operatorname{Exp}(1)\).

Choose \(m_r=\lceil e^{ar/2}\rceil\) and fix \(0<\varepsilon<a\). With probability \(1-o(1)\), simultaneously:
1. Every \(E_{i,c}'\) is at most \((a+\varepsilon)r/2\). A union bound gives failure probability at most \(r m_r e^{-(a+\varepsilon)r/2}\).
2. In every layer, more than \(r^3+1\) colors have \(E_{i,c}'>(a-\varepsilon)r/2\). The count in one layer is binomial with mean asymptotic to \(e^{\varepsilon r/2}\); a Chernoff bound permits union over all \(r\) layers.
3. On any fixed scaled time horizon \(T\), there are at most \(r^3\) base jumps, since their count has mean \(T r^2\).

The initial vertex and each base jump contribute at most one discovered vertex not accounted for by refreshes. Consequently on this event, at each scaled time \(t\le T\), if \(\min_i\ell_r(t,i/r)\ge a+\varepsilon\) the graph is fully covered, whereas if \(\min_i\ell_r(t,i/r)<a-\varepsilon\) it is not: the deficient layer still has more unrefreshed colors than all possible extra discoveries. The count is uniform over the whole time horizon, not just at deterministic observation times.

Let \(\widetilde C_r\) be the cover time in units of \(r^2/2\). Equations (4)–(5) and the last sandwich give \(\widetilde C_r\to\tau_a\) in probability under the coupling. Explicitly, take \(T\) sufficiently large, then \(\varepsilon>0\) sufficiently small that, except on a set of arbitrarily small probability, \(\tau_a+\delta<T\) and each strict margin in (5) is bigger than \(3\varepsilon\). Apply the uniform convergence and coupon bounds at the two bracketing times and let the error probability tend to zero. Continuity and (4) now give \(b_r(\widetilde C_r)\Rightarrow U_a\). For a uniform vertex of \(G_r\) its scaled base coordinate tends instead to Lebesgue measure on \(\mathbb T\). Section 2 shows that these probability measures differ, so some bounded continuous function on \(\mathbb T\) has different limiting integrals. Testing this function of the graph's cycle coordinate proves (1).
