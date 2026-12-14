# The one-dimensional FA-1f infection set converges to the Brownian-net point set

Research draft. This proof uses the comparison estimates in [GAP.md](GAP.md), not an assumption of convergence of microscopic genealogies.

## 1. Statements

Use the standard FA-1f process on $\mathbb Z$, with a single rate-one Bernoulli$(q)$ refresh clock per site, active iff at least one nearest neighbor is infected. Write $p=1-q$ and $A_s$ for the set of infected sites at time $s$. Let $\mathcal N_{1/2}$ be the Brownian net with individual diffusion variance one and extremal drifts $\pm1/2$, in the convention of [Sun–Swart, *The Brownian net*, Theorem 1.1](https://arxiv.org/pdf/math/0610625#page=6). Its branching-coalescing point set $\xi^K_t$ consists of the time-$t$ positions of net paths started at time zero in $K$, using closure in the compactified line and retaining the finite positions. The process has continuous paths and is Feller in the compactified-set formulation; see [Sun–Swart, Theorem 1.11 and Lemma 8.2](https://arxiv.org/pdf/math/0610625#page=13).

**Theorem.** As $q\downarrow0$,
$$
                     (q A_{t/q^3})_{t\ge0}
                        \ \Longrightarrow\ (\xi^K_t)_{t\ge0}        \tag{N1}
$$
in Skorokhod space on every bounded time interval with state space the closed subsets of $\mathbb R$ in the local Fell topology, in each of these cases:

1. $A_0$ has the product Bernoulli$(q)$ law; $K$ is a Poisson point process of intensity one independent of the net.
2. $A_0$ consists of a fixed finite number of sites whose rescaled positions converge to distinct finite points; $K$ consists of those points.

This is convergence of the full closed **set of infections at each time**, not of a specified ensemble of labeled paths and not of the counting measures as paths. In particular it is consistent with arbitrarily rapid microscopic creation and disappearance of adjacent pairs. See [PAIR.md](PAIR.md) for the physical diffusion–coalescence–branching background. The Brownian net and the convergence of the discrete arrow systems used for identification are prior results of Sun and Swart. The transfer below is from the nonadditive FA-1f model, which has no direct particle hop and for which we do not assume an empty-interval duality.

We also obtain an operator-norm result on cycles. Let $H$ be the nonnegative generator of the rate-one nonempty-bond refresh process (CBSEP) in [GAP.md, §3](GAP.md), and $G$ the nonnegative generator of the constrained single-site process with the positive fixed refresh rates $a,b,c$ there. Put $\kappa=2ab/(a+b)$, and
$$
               B=q^{-2}H,\qquad A=(\kappa q^3)^{-1}G .
$$
On cycles with $nq$ in any compact subinterval of $(0,\infty)$,
$$
              \|(I+A)^{-1}-(I+B)^{-1}\|_{2\to2}\longrightarrow0    \tag{N2}
$$
under full product probability, and likewise for the corresponding semigroups at every fixed positive scaled time. Thus all bounded parts of the rescaled spectra agree up to $o(1)$ in ordered eigenvalue comparison, including multiplicities. The estimates leading to (N2) also cover arbitrarily long cycles when applied to boundedly many interval tests. Only standard rates are needed for (N1).

## 2. Resolvents on interval tests

Work on cycles with $nq\ge d>0$ fixed as a lower bound. Norms and inner products use product law $\pi$. Write $R_A=(I+A)^{-1}$ and similarly for $B$. For $S$ any union of at most $m$ cyclic intervals let $F_S$ be the indicator of no infection in $S$. We prove, for fixed $m$,
$$
                   \sup_S\|(R_A-R_B)F_S\|_2\longrightarrow0          \tag{N3}
$$
uniformly in these cycles. Constants may depend on $m,d,a,b,c$.

### A comparison valid on all inputs

Take $M=\lfloor\min(n/4,1/q)\rfloor$ in (G6)–(G8) of [GAP.md](GAP.md); $M\asymp_d q^{-1}$. Since $\lambda_*=\kappa q+O(q^2)$, these estimates imply
$$
 |\langle u,Bg\rangle|^2
       \le \langle u,A u\rangle
              \big((1+Cq)\langle g,Bg\rangle+Cq\|Bg\|_2^2\big).      \tag{N4}
$$
For arbitrary $f$, set $g=R_B f$. Add the ordinary inner product to (N4) by a two-component Cauchy–Schwarz inequality and use $\|Bg\|_2\le\|f\|_2$. Taking the supremum over $u$ in the norm $\|u\|_A^2=\langle u,(I+A)u\rangle$ gives
$$
                  \langle f,R_A f\rangle
                    \le\langle f,R_B f\rangle+Cq\|f\|_2^2.           \tag{N5}
$$

### Smoothness of $g=R_B F_S$ under local moves

The empty-set calculation of [GAP.md, §3](GAP.md) gives
$$
              e^{-t H}F_S(\eta)=\mathbb E[F_{S_t}(\eta)] .
$$
Here each boundary of $S_t$ moves outward at rate $1/(1+p)$, inward at rate $p/(1+p)$, and boundaries annihilate on meeting. Until collisions these are independent walks on bonds. This is exactly the finite generator identity, including the removal of a one-site component or the filling of a one-site hole. In particular the number of boundaries can only decrease.

If $\eta,\eta'$ differ by a change between two nonempty patterns on a single bond $i$, then
$$
              |g(\eta)-g(\eta')|
                \le C q\exp(-c q\,{\rm dist}(i,\partial S)).         \tag{N6}
$$
Take the right side as zero when there is no boundary. Indeed the change can affect the test only when this bond is a boundary at an independent exponential observation time of rate $q^2$ in the original bond clock. Dropping annihilation and summing over the at most $2m$ initial boundaries gives the claimed bound as follows. On $\mathbb Z$ the transition probabilities of either directed walk at time $s$ are at most $C(1+s)^{-1/2}$ by Fourier inversion (the modulus of its characteristic function is $e^{-s(1-\cos\theta)}$). Thus the probability at a specified site at the exponential time is at most $C q$. To reach displacement $k$ before this time costs at most $e^{-c q|k|}$: the log mgf rate at either sign of a sufficiently small fixed multiple of $q$ is at most $q^2$, since the drift magnitude is $q/(1+p)$; use the stopped exponential supermartingale with killing. Apply the first bound after this hit by memorylessness. Finally sum over lifts of the site to the line, using $nq\ge d$.

### Recovery by resolving isolated adjacent pairs

Fix a large $K$. Call bonds at distance at most $K/q$ from the initial boundary set core bonds. There are at most $C_m(K+1)/q$ of them, in at most $2m$ intervals. For $g=R_B F_S$ define $g_K$ as follows. If exactly one core bond has two infections, replace the value at the configuration by the weighted average
$$
           \frac{a\,g(\ldots10\ldots)+b\,g(\ldots01\ldots)}{a+b}   \tag{N7}
$$
on that bond, with the same outside configuration and the indicated left/right ordering. Otherwise leave $g$ unchanged. Then $\|g_K-g\|_\infty\le Cq$ by (N6), and
$$
        \langle g_K,A g_K\rangle
              \le (1+Cq)\langle g,Bg\rangle + C e^{-cK}+C_K q.      \tag{N8}
$$
Here are the energy details. Use reversibility to sum single-site energy over births only, with weight the starting probability times $q$ times the refresh rate.

* First consider a core bond with a single infection, both external neighbors healthy, and no doubly infected core bond anywhere. For fixed outside, the two initial patterns $10,01$ have equal weight, and the two births into $11$ have respective rates $a q,b q$. Their total contribution using (N7) is the common weight times
$$
                        q\frac{ab}{a+b}(g(10)-g(01))^2 .
$$
Each such birth has a unique facilitating neighbor, so is counted once. The bond exchange term of the unscaled comparison form has coefficient $p/(1+p)$ times the same weight. The ratio is $\kappa q(1+O(q))$; summation and scaling give the first term in (N8).
* All other births touching the core or within two sites of it have squared increments at most $C q^2$ by (N6) and the sup norm estimate. Except on $O_m(1)$ fringe bonds around the core ends, condition on a facilitating infection and its healthy target. An exception to the preceding good case requires another neighboring infection or some doubly infected core bond. Its conditional product probability is at most $C_m q+C_m(K+1)q^{-1}q^2$, counting bonds sharing a conditioned site separately. The facilitating infection itself has probability $q$. Including the $O(q)$ birth rate and summing over $O_m((K+1)/q)$ bonds gives unscaled cost $O_K(q^4)$; the bounded fringe costs the same without the conditional exception bound. Using a union bound over the two possible facilitators only enlarges this error.
* For more distant births the status and location of the correction do not change. In each pattern in (N7) the move is still facilitated by the same neighbor; (N6) therefore bounds the increment by $C q e^{-cq\,{\rm dist}(i,\partial S)}$ on a facilitating bond $i$. Including the facilitating probability and the rate as above and summing this geometric tail gives unscaled cost at most $C q^3 e^{-cK}$.

These bounds prove (N8). They also work when the core covers the entire cycle.

Finally for $f=F_S$,
$$
 \|R_A f-g_K\|_A^2=\langle f,R_A f\rangle
                      -2\langle f,g_K\rangle+\|g_K\|_A^2.
$$
Use (N5), (N8), $\|g_K-g\|_\infty\le Cq$, and $\langle f,g\rangle=\|g\|_2^2+\langle g,Bg\rangle\le1$. The right side is at most $C e^{-cK}+C_K q$. Let $q\downarrow0$, then $K\to\infty$ to prove (N3).

## 3. Operator norm on cycles and interval tests on the line

To prove (N2), suppose also $nq\le D$ for a constant $D$. We use the following local bound on a path of $l\ge2$ sites with only its internal bond updates: off the empty/nonempty kernel the nonnegative bond generator has gap at least $c/l^2$. Indeed in the empty-set calculation of [GAP.md, §3](GAP.md), the boundaries walk on $1,\ldots,l-1$ and are killed at either end or in pairs upon collision (these are transitions to lower diagonal blocks). In a block with $k\ge1$ boundaries use the same symmetrization and weight the indices by the positive product $\prod_{i\in\partial S}\sin(\pi i/l)$. Summing the two neighboring weights in each coordinate has ratio at most $2\cos(\pi/l)$ by the sine identity, with missing collision terms only decreasing it. Thus the spectral lower bound is $k(1-2\rho\cos(\pi/l))\ge c/l^2$.

Partition the cycle into $k$ consecutive blocks of lengths differing by at most one, for fixed large $k$. Let $P_k$ be orthogonal projection onto functions of the $k$ nonemptiness indicators. Conditional on these indicators the blocks are independent, so the path estimate and variance tensorization give
$$
              \|u-P_k u\|_2^2\le C(n/k)^2\langle u,H u\rangle .
$$
For $u=R_A f$ or $R_B f$ with $\|f\|_2\le1$, the right side is at most $C_D/k^2$. For the former, use the elementary comparison $G\ge c' q H$ from the positive bond weights and (G7) in [GAP.md](GAP.md), valid also when $a,b,c$ are unequal. Each atom of the block-indicator space has probability bounded below for fixed $k,d,D$ and small $q$. Thus each unit vector there is a linear combination with uniformly bounded coefficients of boundedly many $F_S$ with at most $k$ intervals, by inclusion-exclusion. Equation (N3) implies $\|(R_A-R_B)P_k\|_{2\to2}=o_k(1)$ as $q\to0$ at fixed $k$; by adjoints the same holds with the projection on the left. Letting $k$ grow proves (N2). The semigroup statement follows by polynomial approximation on $[0,1]$ of $x\mapsto\exp(-t(x^{-1}-1))$, extended by zero at zero, for each $t>0$. The spectral statement follows by the finite-dimensional min-max principle for the two resolvents.

Without an upper bound on $nq$, $R_B$ still sends each $F_S$ into a probability mixture of indicators with at most as many boundary bonds, by §2. Therefore telescoping and contraction imply (N3) also for each fixed power of the resolvents. The same polynomial approximation gives
$$
            \sup_S\|(e^{-tA}-e^{-tB})F_S\|_2=o(1)\qquad(t>0).       \tag{N9}
$$
In a nested stationary expectation of finitely many empty-set tests at prescribed times, replace the semigroups successively starting with the innermost (latest) one. The comparison semigroup preserves the mixture property and multiplication by an empty-set indicator takes unions of sets. All remaining operators are contractions, so the total error is $o(1)$ for a bounded total number of test intervals. These bounds pass to the infinite line: for fixed $q$ first let $n$ go to infinity with the tests on a finite stretch, using convergence by graphical finite propagation for the fixed time horizon in original units. For (N9) itself one can couple the initial product configurations and clocks on the central stretch, or use that the resulting conditional expectations agree up to uniformly vanishing errors on that stretch. Constants in (N9) were independent of $n$.

## 4. Identification of the stationary finite-dimensional laws

Use the standard rates $a=b=c=1$. We identify the equilibrium joint void probabilities of the comparison process on the line. Test finitely many deterministic times against finite unions of bounded intervals with positive lengths and distinct endpoints within each time (merge touching intervals). Read them on the rescaled lattice. By the empty-set duality one evolves the last interval set backward by the boundary walks for the time difference to the preceding test, takes the union with that test, and continues. At time zero one averages $p^{|S|}$ on the resulting lattice set. Equivalently this follows from the mixture calculation above. For the bond process the finite boundary walks have jump rate one and outward signed drift magnitude $q/(1+p)$. Under space scaling $q$ and time acceleration $q^{-2}$ they converge, until annihilation, to independent Brownian motions with variance one and outward drifts of magnitude $1/2$.

The finite boundary construction converges through successive collisions and test unions. In detail, use independent walk drivers and their functional CLT before deleting colliding pairs. On the line the order cannot change without a meeting. The first meeting time is almost surely a continuous hitting-time functional along the converging paths: the difference crosses zero immediately after its first hit for the unrestricted Brownian drivers. Triple meetings and simultaneous distinct pair meetings have probability zero by nondegenerate planar Brownian differences with constant drift not hitting a specified point. No collision occurs at a prescribed end time and surviving boundaries have no atoms at fixed locations, by the unconditioned driver laws. Iterate for the finitely many removals, and take unions at the prescribed times, where the endpoint comparisons are almost surely strict. In the limit $p^{|S|}$ becomes $\exp(-|S^*|)$, with $|S^*|$ the total continuum length after this backward construction. The variables are bounded.

To match this limit with the Brownian net, use the discrete arrows of [Sun–Swart, §1](https://arxiv.org/pdf/math/0610625#page=2). At each parity-lattice vertex there is an arrow left or right with probability $(1-\beta)/2$ each, and both with probability $\beta$. Start independently on the even sites with product density $4\beta/(1+\beta)^2$, their invariant density ([Proposition 1.14](https://arxiv.org/pdf/math/0610625#page=15)). Take spatial scale $\epsilon$, time acceleration $\epsilon^{-2}$ and $\beta=\epsilon/2$. The initial laws converge to Poisson of intensity one since sites on a time slice are spaced $2\epsilon$ apart.

A backward empty-set test for these arrows includes a parent if it sends an arrow to the target set. With both children inside it is always included and with neither it is excluded. At each boundary there is one undecided parent, included with probability $(1+\beta)/2$, independently at the distinct boundaries. Hence the boundaries, placed midway between adjacent sites of the current parity, jump one lattice unit outward or inward, annihilating on meeting. This includes components and holes of a single parity site; the synchronous walks cannot cross without meeting. Their limiting variances and drifts are again one and $\pm1/2$. The same finite backward argument gives the same continuum void probabilities, since the no-particle probability per parity site is $1-4\beta/(1+\beta)^2$.

For precision the scaled arrow point sets converge at the deterministic test times to the point sets of $\mathcal N_{1/2}$ from the independent Poisson start. This follows from [Sun–Swart, Proposition 8.4, (8.14)](https://arxiv.org/pdf/math/0610625#page=52) and the scaling in their Theorem 1.1: use there $\epsilon'=\epsilon/2=\beta$, then double space and multiply time by four. Their result applies to convergent compactified starting sets at time zero; for the random independent starting sets one can first couple convergence of the starts and condition on them. For this step one may truncate the initial parity sets at unscaled distance $\lceil\epsilon^{-3}\rceil$: no path from farther away can reach any fixed scaled test window by the last observation, since each step has length one. The rescaled finite starts converge in distribution on the compactified line to the Poisson set with both endpoints at infinity adjoined, by local Poisson convergence and unboundedness of that limit on both sides. Only the trivial paths start at spatial infinity at the prescribed time. Evaluation of compact path families with common start time at finitely many positive times converges in the compactified Hausdorff topology by continuity of the limiting paths and compactness, allowing the rounded time slices. At time zero use convergence of the starts. Void tests have null discontinuity sets because each limiting marginal is Poisson (also immediate by convergence of the stationary discrete marginals). Thus the joint void probabilities indeed identify the desired law. They determine the stationary finite-dimensional distributions, by inclusion-exclusion on interval hits. Equation (N9) transfers this conclusion to FA-1f.

## 5. Path tightness at equilibrium

Use the compact space of closed subsets of the line with the local Fell topology, equivalently given by the truncated distances $1\wedge{\rm dist}(z,\cdot)$ for rational $z$, with distance to the empty set taken as infinite. These continuous functions separate points and the countable-coordinate embedding has compact image. The scaled paths are càdlàg in this topology since each distance uses only finitely many clocks for fixed $q$.

Fix a scaled time horizon $T$ and one such distance observable $f$. A legal flip can change it by at most $q$, since the changed site has an infected neighbor at distance $q$ in scaled units. Only sites in a fixed bounded scaled window matter. By reversibility, twice $f(t)-f(0)$ is the difference of its forward Dynkin martingale increment over $[0,t]$ and its backward Dynkin martingale increment over the reversed interval $[T-t,T]$, with left limits at reversed jumps. Indeed the two generator integrals cancel. The identity at deterministic times suffices on a dense time set, or the jump convention costs at most $O(q)$.

For completeness the predictable brackets of these martingales are tight with continuous limits. In scaled time let $B(s,t),D(s,t)$ be the numbers of actual births and deaths in the relevant window over $(s,t]$, with compensators $\widehat B,\widehat D$ for the forward process. Then
$$
 q^2\widehat B(s,t)\le C\int_s^t N(u)\,du ,
$$
where $N$ counts infections in a slightly enlarged window, by charging a birth to a neighbor. Stationarity gives uniformly bounded second moments of $N$. The expected compensators over $[0,T]$ are $O_T(q^{-2})$ for births and likewise for deaths by balance. Hence the actual counts and compensators multiplied by $q^2$ differ by $o_P(1)$ uniformly over subintervals by the compensated-count martingale inequality. But $|D(s,t)-B(s,t)|$ is at most the number of sites in the window, $O(1/q)$. It follows that the bracket increments, bounded by $q^2(\widehat B(s,t)+\widehat D(s,t))$, have a modulus bounded by
$$
                 C\sqrt{t-s}\left(\int_0^T N(u)^2\,du\right)^{1/2}
                                    +o_P(1)
$$
uniformly in $s,t$. The backward bound is the same. The martingale tightness criterion with vanishing jumps yields tightness with continuous limits for each distance process. Using finitely many coordinates and bounding the remaining tail of a summable product metric proves closed-set path tightness with continuous limits. Together with §4 this proves (N1) at equilibrium.

## 6. Initial configurations with finitely many distinct limiting positions

We explain the extra arguments needed for deterministic points. Product equilibrium assigns a vanishing probability to any one prescribed microscopic singleton. In particular the stationary $L^2$ comparison by itself would not justify (N1) from such a start.

### 6.1. A uniform bound on outward propagation

For a configuration with rightmost infection $X$ and any tail behind it, put $Y_i=\eta_{X-i}$. From (B3)–(B4) of [PAIR.md](PAIR.md), or directly from the advance, retreat and first-site rates, the corrected variable $Z=X-pY_1/2$ has drift $q^2-p^2Y_1Y_2/2$ and $Y_1$ has drift $2(q-Y_1)+pY_1Y_2$. Thus for absolute $C_*,C$ and all sufficiently small $q,\lambda>0$, with
$$
                    W=Z+C_*\lambda Y_1 ,
$$
the generator satisfies $\mathcal A e^{\lambda W}\le C(\lambda q^2+\lambda^2 q)e^{\lambda W}$. Indeed for $C_*\lambda\le1$ the jumps of $W$ are bounded uniformly and the rate of relevant changes is at most $C(q+Y_1)$. In the exponential expansion the quadratic remainder divided by $e^{\lambda W}$ is bounded by $C\lambda^2(q+Y_1)$; choose $C_*$ first to absorb the $Y_1$ part by the negative term $-2C_*\lambda^2 Y_1$, then restrict $\lambda$ so the $Y_1Y_2$ coefficient stays nonpositive.

The stopped exponential supermartingale therefore gives, for any fixed $r,T,\theta>0$ and small $q$, taking $\lambda=\theta q$,
$$
 \mathbb P\big(\sup_{s\le T/q^3} q(X_s-X_0)\ge r\big)
        \le\exp\{-\theta r+C(\theta+\theta^2)T+C\theta q\}.          \tag{N10}
$$
One may stop first at bounded displacements and use the rate-one domination of front jumps to remove the stop. This estimate also holds by reflection at the left front. In particular the probability tends to zero uniformly as $r\to\infty$ at fixed $T$ after taking the limsup in $q$. At fixed $r$ it tends to zero as $T\downarrow0$ after that limsup, by choosing $\theta$ large first. This argument requires no nonempty infinite tail behind the front.

### 6.2. Randomized starts

Choose finitely many disjoint bounded intervals $J_i$ of positive lengths with pairwise positive separation. Start with one independent uniform lattice infection in each scaled $J_i$, no others. Then (N1) holds with independent uniform initial continuum points in the same intervals. To prove this, first condition the stationary initial process to have exactly one such infection in each $J_i$ and no others in $[-K,K]$, for large $K$, leaving the exterior at equilibrium. The limiting Poisson event has positive probability. Convergence in §5 passes to this conditioning: include the initial counting measure with its vague topology in the convergence. Its marginal converges to simple Poisson by independence, and in any joint limit the initial closed set is its support, since vague convergence of locally finite counting measures to a simple locally finite counting measure gives convergence of supports in the local Fell topology. The measure is determined by that support. The interval counts are continuous at samples without atoms on the finitely many boundaries. This proves the conditional claim on the whole bounded time horizon.

The exterior can now be dropped as $K\to\infty$. On the discrete side, run the left exterior, the finite central configuration, and the right exterior using the same site clocks as for their union. Until the different evolutions approach within two sites they evolve as the union, by direct inspection of the constraint. By (N10) the probability that either exterior reaches $[-K/2,K/2]$ or the central process leaves $[-K/3,K/3]$ tends to zero as $K\to\infty$ after the limsup in $q$. Hence the paths agree on any fixed scaled window with probability approaching one. On the Brownian-net side, couple the initial exterior by restricting a common independent Poisson process to the complement of $[-K,K]$. In the compactified line the starting sets converge to the finite central set with spatial infinities adjoined. By [Sun–Swart, Lemma 8.2](https://arxiv.org/pdf/math/0610625#page=50), conditional on these independent starts the corresponding compact families of paths converge almost surely. Paths with the prescribed start time at spatial infinity are trivial, so this gives convergence of the finite-position images uniformly in the local closed-set topology on compact time intervals. Indeed on such a time interval Hausdorff convergence of the path families with common starting time gives uniform Hausdorff convergence of the time slices in the compactified line by the path metric; adjoining or removing infinities does not affect local Fell tests. This proves the randomized-start assertion.

### 6.3. Removing the randomization

Consider $k$ deterministic starting sites $x_i$ with $q x_i$ converging to distinct points $z_i$. Take small fixed $\delta>0$ so that scaled intervals of radius $3\delta$ about the $z_i$ are disjoint. Compare with the randomized starts in intervals of radius $\epsilon<\delta/4$ centered at the $z_i$. For a short fixed scaled time $s>0$ both systems up to that time can be coupled separately to their respective systems of independent single-seed processes on the boxes of radius $2\delta$ about the $z_i$, with healthy exterior pins. The error has limsup tending to zero as $s\downarrow0$, uniformly for such $\epsilon$, by (N10): until a singleton process exits the smaller interval of radius $\delta$ it is unaffected by the exterior. Both actual and randomized starting systems consist of disjoint singleton processes there until a possible exit. The same argument at arbitrarily small fixed radii gives uniform small initial path oscillation in the limit as $\epsilon,s\downarrow0$ and $q\downarrow0$: no component becomes empty, and each remains within the prescribed neighborhood of its initial point with probability tending to one.

Here is a smoothing bound for a single such box. With product reference measure, write $G_{\rm box}$ for its unscaled nonnegative generator (healthy exterior). For any function $h$,
$$
        q^2\sum_{j,j+1\ \rm in\ box}
                  (h(\{j+1\})-h(\{j\}))^2
                     \le C_\delta\langle h,G_{\rm box}h\rangle.    \tag{N11}
$$
The singleton notation refers to the full box state. Indeed a singleton has product mass $q p^{n-1}\ge c_\delta q$ for box length $n=O_\delta(1/q)$, and the two-step path through the adjacent dimer has conductance of order at least $q^2$ on each edge; summing charges each such edge once. For $h=e^{-(s/q^3)G_{\rm box}}f$ with $|f|\le1$, the energy is at most $Cq^3/s$ by the spectral theorem. Cauchy–Schwarz along successive singleton locations in (N11) shows that the TV distance between the two box laws after scaled time $s$, for starts $x,y$, is at most
$$
                              C_\delta\sqrt{q|x-y|/s}.
$$
Consequently for the full systems the limsup of the TV error at time $s$ is bounded by the exit errors plus $C_{\delta,k}\sqrt{\epsilon/s}$. By the Markov property this is also an upper bound for TV on all subsequent paths over the fixed horizon.

Now take $q\to0$ at fixed $s,\epsilon$, then $\epsilon\to0$, then $s\to0$. By Lemma 8.2 of Sun–Swart as used above, the randomized continuum processes converge to the deterministic finite-start process as $\epsilon\to0$. The TV comparison from time $s$ and initial oscillation control give the same weak convergence for the original deterministic starts. Explicitly one may first replace paths on $[0,s]$ by their value at $s$, which costs at most their initial oscillation in uniform distance and leaves the comparison dependent only on the law from time $s$. For the limiting continuous process this replacement also vanishes as $s\downarrow0$. This proves (N1).
