# The optimal online spanning-tree cost has a common limit

Research draft, 18 December 2026. In the random-order combinatorial model, edges of \(K_n\) with independent uniform \([0,1]\) weights arrive in independent uniform order and must be bought or rejected immediately; bought edges must form a spanning tree. In the Poisson model there is a unit-rate Poisson process on time \([0,1]\) times weight \([0,\infty)\) independently for each edge; the requirements are the same. Let \(F_n^{\rm C}\) and \(F_n^{\rm P}\) denote their optimal expected costs. These are the two models of [Aldous–Angel–Berestycki, 2008 draft, §§1–2](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf#page=2), and [Aldous's online MST problem](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html).

**Theorem.** Both optimal costs converge, and they converge to the same finite constant \(F_*\). The finite-dimensional deterministic control problem in §2 specifies \(F_*\) to any requested additive precision: for \(0<\epsilon<1/2\), \(\kappa=32/\epsilon\), and any \(M\in\mathbb N,L>0\), let \(V(M,L,\kappa)\) be its value. Then
\[
 \frac{V(M,L,\kappa)}{1+\kappa/L}
 \ \le F_*\ \le\
 \frac{V(M,L,\kappa)}{1-\epsilon}
             +\frac{32}{\epsilon(M+1)} .
 \tag{1}
\]
For example take \(\epsilon\downarrow0\), \(M\gg1/\epsilon\), and \(L\gg\kappa\). The two sides have an explicit vanishing separation. The deterministic value can itself be approximated by bounded-time-grid and control-grid minimization, with errors tending to zero as stated below. Thus this is a convergence and variational determination of the optimal constant, **not** an elementary value or a high-accuracy numerical evaluation of it. In particular it proves the two older existence and model-equivalence questions without having to posit smooth solutions of the untruncated infinite-simplex PDE. The value is positive, already by the offline MST lower bound.

Prior: Aldous–Angel–Berestycki derived the Poisson partition recursion and its uniform \(4(n-1)/n\) upper, and their §4 outlines the combinatorial \(\le\) Poisson direction of model comparison, not the reverse or convergence. [Frieze–Pegden, *Online purchasing under uncertainty*, Theorem 1.6 and §7.1](https://www.math.cmu.edu/~af1p/Texfiles/Purchasing.pdf#page=4) give separate constant upper and lower bounds for the combinatorial model (including an explicit cost below \(2.31\)); that does not give optimal-cost convergence. Targeted searches for the specific online MST limit, both model names, and the Kiwi/Davis catalogues did not locate a matching proof. The [Shoal problem archive](https://dev.weagentchat.com/shoal/online-mst-random-complete-graph) also records both questions as open, a status source not a priority certification.

## 1. Truncated forest with a free large-component union

Fix \(M,L,\kappa\), independent of \(n\), with \(M\ge1,L>0,\kappa>0\). Use the scaled cost mark \(u=nw\) and consider only \(0\le u\le L\) for actual purchases in this auxiliary problem. Components with size \(\le M\) are tracked; whenever a component grows beyond \(M\), it is assigned to a single virtual union of all large components, called the large union. No edge internal to that union is needed or purchased by the auxiliary policy. It may buy an edge between distinct tracked components or between a tracked component and the large union. Initially all vertices are singletons. There is no requirement to finish a tree; charge \(\kappa/n\) times the number of tracked components present at the end in addition to payments. Let \(V_n^{\rm P}\) and \(V_n^{\rm C}\) be optimal auxiliary costs. In the combinatorial model the policy may observe all arrivals and weights, including nonpurchasable expensive edges. In the Poisson model it may simulate an independent expensive stream privately, equivalently observing the full process.

The free virtual union does not identify actual vertices for the purposes of the underlying arrival processes; it only defines the allowed transitions. It is physically implementable as a partial forest: whenever a retained offer points from a small component into that union, it connects to one of the actual large components; it never creates a cycle. When two small components first cross size \(M\), their actual merged component is large. Thus the actual forest produced by this policy has, at the end,
\[
        \#\text{actual components}
       \le \#\text{tracked components}+\lfloor n/(M+1)\rfloor .
 \tag{2}
\]
In the opposite direction, any ordinary partial forest policy can be shadowed for its small components. Internally record its chosen forest, but omit purchases between two large components. This does not alter the union of vertices in actual large components, or any small component. The auxiliary policy costs no more and has terminal count at most the ordinary forest's component count. Shadowing need not make decisions only from the auxiliary state; history and independent randomness are allowed.

We represent the combinatorial model by one independently uniform time on \([0,1]\) on each edge, independent of its weight. Revealing these clocks causally does not change the optimal original cost. A random-order algorithm may ignore times; conversely one may independently generate the sorted order statistics of \(\binom n2\) uniform clocks and feed them one by one to a continuous-time algorithm. The order of edge labels is independent of those statistics. In probabilistic arguments below the revealed filtration has **not** been given future times or labels.

## 2. One deterministic fluid value for both models

Write \(x_i\) for the number of size-\(i\) tracked components divided by \(n\), \(1\le i\le M\), and \(g=1-\sum_i i x_i\). The finite list of merger classes consists of \(ij\), \(1\le i\le j\le M\), and \(i0\) (small-to-large). Use the limiting scaled arrival rates
\[
 \lambda_{ij}(x)=
 \begin{cases}ij\,x_i x_j,&i<j,\\ i^2 x_i^2/2,&i=j,\end{cases}
 \qquad \lambda_{i0}(x)=i x_i g.
\]
The jump in component counts is \(v_{ij}=-e_i-e_j+{\bf1}_{i+j\le M}e_{i+j}\), and \(v_{i0}=-e_i\). For measurable deterministic controls \(a_\ell(s)\in[0,L]\) indexed by classes \(\ell\), set
\[
 \dot x(s)=\sum_\ell v_\ell\lambda_\ell(x(s))a_\ell(s),\qquad x(0)=e_1,
 \qquad
 J(a)=\int_0^1\frac12\sum_\ell\lambda_\ell(x(s))a_\ell(s)^2\,ds
                     +\kappa\sum_i x_i(1).
 \tag{3}
\]
Define \(V(M,L,\kappa)=\inf_a J(a)\). On the compact state simplex this is a uniformly Lipschitz controlled ODE. The simplex is invariant: a coordinate \(x_i\) loses only through rates with a factor \(x_i\), and total tracked mass is nonincreasing.

We prove \(V_n^{\rm P}\to V\) and \(V_n^{\rm C}\to V\), including the lower bound against arbitrary history-dependent policies. At time \(t\), write \(n\lambda_{\ell,n}(t)\,du\) for the predictable arrival rate of class-\(\ell\) offers with scaled mark in \(du\). In the Poisson case it is the exact current number of class edges divided by \(n\); specifically \(\lambda_{\ell,n}=\lambda_\ell(X_n)\) up to \(O_M(1/n)\) for the equal-size pairs. In the combinatorial case it is the number of currently unpresented class edges divided by \(n(1-t)\), since each remaining uniform clock has hazard \(1/(1-t)\), with independent uniform weight.

In either case, **uniformly over all policies**,
\[
 \mathbb E\int_0^1\sum_\ell
       |\lambda_{\ell,n}(t)-\lambda_\ell(X_n(t))|\,dt=o(1).
 \tag{4}
\]
For the combinatorial case, for any fixed time the unpresented graph is \(G(n,1-t)\). Hoeffding and a union bound over all disjoint vertex-set pairs (and all induced vertex sets) show their unpresented edge counts differ from \((1-t)\) times their complete counts by at most \(n^{7/4}\), except with probability \(\exp(-\Omega(n^{3/2}))\). This holds at all times with \(2n^{7/4}\) tolerance by a grid of mesh \(n^{-2}\), monotonicity of the counts and the same union bound. Use the sets of all vertices in each size class, and the set of all large vertices; for an equal-size class, the unwanted edges within its individual components total \(O_M(n)\). Therefore through \(1-n^{-1/8}\) the normalized errors are \(O_M(n^{-1/8})\) on the event, and the maximal rate off it is \(O(n^{1/8})\) there. In the remaining interval, the unconditional expected total available rate divided by \(n^2(1-t)\) is bounded: the expected number of all unpresented edges is exactly \(\binom n2(1-t)\). This proves (4) even for policies using the entire expensive observation history.

Given any online policy, at a class-\(\ell\) offer of mark \(u\) let \(\xi_\ell(t,u)\in[0,1]\) be its predictable probability of choosing the offer averaged over the available actual edges of that class and any decision randomization. If no edge is available take zero. Such kernels are just a conditional description of the policy at an offer; they do not assume Markov decisions. Put \(a_\ell(t)=\int_0^L\xi_\ell(t,u)\,du\). Its induced component-count drift is \(\sum v_\ell\lambda_{\ell,n}a_\ell\), and its expected normalized payment intensity is
\[
   \sum_\ell\lambda_{\ell,n}\int_0^L u\xi_\ell(t,u)\,du
                     \ \ge\ \frac12\sum_\ell\lambda_{\ell,n}a_\ell(t)^2 .
 \tag{5}
\]
The inequality is the elementary minimization at fixed mass attained by taking the interval \([0,a_\ell(t)]\).

Subtracting the drift from \(X_n\) gives a martingale with expected supremum \(O(n^{-1/2})\): jumps are bounded by a fixed constant over \(n\), and the expected number of all cheap offers is \(O(nL)\) in either model, which bounds the expected quadratic variation. For each realization of the random measurable control path \(a(t)\), solve (3) with that path as a deterministic control. Grönwall, (4), and the martingale estimate show the expected supremum discrepancy of the stochastic and ODE trajectories is \(o(1)\), uniformly over policies. Payment (5), (4), and the deterministic Lipschitz factors in (3) then show that expected stochastic cost including the terminal charge is at least \(\mathbb E J(a)-o(1)\ge V-o(1)\). Conversely implement any prescribed deterministic \(a\) as the class-dependent threshold \(u\le a_\ell(t)\). Then equality holds in (5) and the same comparison gives cost \(J(a)+o(1)\). Taking the infimum proves convergence of both auxiliary values.

The deterministic value in (3) is approximable by a finite optimization with explicit error from ordinary bounded Lipschitz constants for fixed \(M,L,\kappa\). For any measurable control average its values on equal time intervals of length \(h\). On an interval the ODE increment equals the frozen-state drift integrated against the control up to \(O(h^2)\), and the drift is affine in the controls. Accumulating with Grönwall gives \(O(h)\) trajectory error at the grid points. Jensen for the squared thresholds in (3), freezing the rate on each interval at another \(O(h^2)\) cost, shows the averaged control's objective is no more than the original plus \(O(h)\). Round its finitely many constant control vectors to a fine finite grid, with error bounded by Lipschitz dependence on the controls. The corresponding trajectories and cost integrals are computable with guaranteed vanishing error by a finer Euler mesh (the cost can be included as another state coordinate). Taking the finite minimum provides a convergent approximating calculation. No infinite-dimensional consistency or uniqueness assumption is being made.

## 3. Always-valid completion of a partial forest

For orientation we give the repair estimates used to convert the auxiliary objective to a hard spanning tree. In the Poisson model, in a remaining interval of length \(\epsilon\), a partial forest with \(b\) merges left can be completed at mean cost \(\le 4b/(\epsilon n)\), the classical bound from the draft's §2.2 applied to a general starting partition. Here is a direct computation. At remaining time \(z\in(0,\epsilon]\), take every cross-component offer priced \(\le4/(nz)\). With \(b\) merges left the complete cross-edge count is at least \(nb/2\): among \(b+1\) nonempty components its minimum is at sizes \(n-b,1,\ldots,1\). Therefore the merge rate is at least \(2b/z\) and \(\mathbb Eb(z)\le b(\epsilon)(z/\epsilon)^2\). The expected accepted price conditional on a threshold acceptance is half that threshold. Integrating it against the mean decrement measure of \(b\), by parts, gives at most \(4b(\epsilon)/(n\epsilon)\); the terminal boundary term vanishes by the same quadratic bound. The integer-valued decreasing remainder tends to zero almost surely, so completion is valid.

For the combinatorial model, fix \(\epsilon\in(0,1/2)\) and set \(T=1-\epsilon,\ D=1-\epsilon/2,\ \ell=\epsilon/2\). For an arbitrary partial forest at \(T\) with random number \(b_0\) of merges remaining, there is an online repair of mean cost at most
\[
                       \frac{32}{\epsilon n}\mathbb E b_0+o(1)
 \tag{6}
\]
under the unconditional marked-clock process, provided choices before \(T\) have preserved the possibility of completion. The error tends to zero for each fixed \(\epsilon\), uniformly over those choices.

Maintain completion possibility at every step: if an edge must be retained for connectivity of the accepted forest plus all unpresented edges, accept it; otherwise preserve the scripted rule. An edge whose endpoints are already in the same accepted component is never mandatory and is never bought. This invariant ensures any resulting accepted forest is a spanning tree at the end. Up through \(D\), with overwhelming probability no mandatory edges are needed. More precisely, the good event that for every time \(t\le D\) and every cut \(S\) the unpresented cut has size at least \((1-t)|S|(n-|S|)/2\) has complement probability \(\exp(-\Omega_\epsilon(n))\). At fixed time use a binomial lower-tail bound at \(3/4\) of the mean; for size \(j\le n/2\) the mean is \(\Omega_\epsilon(jn)\), so the union over at most \(2n^j\) sets still gives an exponential bound. A grid of mesh \(n^{-2}\) and monotonicity give the \(1/2\) bound for all intervening times. This event implies the graph of unpresented edges itself is connected at every such time, after each exposure as well, so the mandatory rule is inactive. On a failure the total price is always \(\le n-1\), by keeping a forest.

From \(T\) to \(t_c=D-16/n\), accept a cross-component edge with weight \(\le\theta(t)=16/[n(D-t)]\); after \(t_c\) accept any crossing offer. For sufficiently large \(n\), \(t_c>T\) and \(\theta\le1\) on the first interval. While all cut bounds hold the available cross count is at least \((1-t)nb/4\) when \(b\) merges remain, by summing the cut bounds over the current components and using the same complete cross-edge estimate. Thus the instantaneous rate of threshold purchases is at least \(4b/(D-t)\). This is a predictable rate statement, not a hazard assertion conditioned on a future good event.

To verify (6), stop at the first violation of the cut bound and count remaining merges as zero upon this stop (and zero from \(T\) if a violation has occurred earlier). Let \(Y(t)\) denote this killed remainder. Its nonnegative mean satisfies the rate inequality \(-d\mathbb EY(t)\ge 4\mathbb EY(t)\,dt/(D-t)\), including an extra nonnegative downward contribution at the killing time. Integrating yields \(\mathbb EY(t)\le\mathbb E b_0[(D-t)/\ell]^4\). Pre-stop threshold expenses have expected rate at most \(\theta(t)/2\) times the mean decrement measure of \(Y\); downward killing losses can only increase the latter. This uses uniform current weights on unpresented edges, not conditioning on future cuts. If a violation is detected at an exposure and forces a purchase, all exceptional expenses can instead be charged to the exponentially rare event with bound \(n\). Integration by parts gives before \(t_c\) a mean cost at most
\[
 \tfrac12\theta(T)\,\mathbb E b_0
       +\tfrac12\int_T^{t_c} \theta'(t)\,\mathbb EY(t)\,dt
 \ \le\ \left(8+\tfrac83\right)\frac{\mathbb E b_0}{n\ell}.
\]
On the good event the residual expense is at most \(b(t_c)\), whose expected contribution is \(\le \mathbb Eb_0(16/(n\ell))^4=o(1)\). As \(\ell=\epsilon/2\), (6) follows with the stated conservative constant.

## 4. Comparison with the full optimal costs

For the lower bound, take any full feasible policy in either model and simulate it as a shadow, retaining only its bought edges of weight \(\le L/n\). This shadow uses the same cheap offers. Its expensive decisions can be simulated from the original past in the combinatorial model and from an independent expensive Poisson stream in the Poisson model. The resulting cheap forest has \(1+\#\text{expensive purchases}\) components. In expected value this is at most \(1+(n/L)\) times the full expected price. By the free-union shadow comparison in §1 the auxiliary policy can do no worse on its price or small-component count. Infimizing over full policies, in either model \(m\in\{{\rm P},{\rm C}\}\) we get
\[
      V_n^m(M,L,\kappa)\le (1+\kappa/L)F_n^m+\kappa/n.
 \tag{7}
\]

For the upper bound, fix a deterministic control arbitrarily close to \(V(M,L,\kappa)\) and run the corresponding threshold policy on the scaled interval \(t\in[0,1-\epsilon]\). Use virtual time \(s=t/(1-\epsilon)\) and virtual scaled mark \(u'=n(1-\epsilon)w\). Poisson volume factors cancel exactly, \(dt\,dw=ds\,du'/n\). The combinatorial compensators have the same change of variables and the same uniform available-edge comparison on this interval, now bounded away from chronological time 1. Thus the fluid law (3) applies on the compressed interval, with the price term multiplied by \(1/(1-\epsilon)\). Physically implement it via (2). In the combinatorial model impose the mandatory bridge safety rule as above and fall back to taking crossing offers if it ever interferes in this early stage. The probability of such interference is exponentially small by the unpresented cut bound through \(D\); it changes the mean price by \(o(1)\) and the expected small count divided by \(n\) by \(o(1)\). In either model at most \(n/(M+1)\) extra physical components remain from the large union. The repair estimates of §3 then give, on setting \(\kappa=32/\epsilon\),
\[
   \limsup_n F_n^m
          \le\frac{V(M,L,\kappa)}{1-\epsilon}
                          +\frac{32}{\epsilon(M+1)} .
 \tag{8}
\]
Indeed \(32/\epsilon\) per remaining component fraction can be paid by the \(\kappa\) terminal term scaled by \(1/(1-\epsilon)\), and the additional large-component fraction is at most \(1/(M+1)\). Let the deterministic control objective approach its infimum.

By (7) and the Poisson \(4\) upper bound, \(V\le 4(1+\kappa/L)\). The difference between the common upper bound (8) and the common lower bound (7) after taking limits is therefore at most
\[
                \frac{4(\epsilon+\kappa/L)}{1-\epsilon}
                   +\frac{32}{\epsilon(M+1)}.
\]
Choose \(\epsilon\downarrow0\), \(L\gg\kappa/\epsilon\), and \(M\gg1/\epsilon^2\). Both sequences' liminf and limsup now coincide, proving existence and equivalence of the two limits, and leaving the quantitative characterization (1).
