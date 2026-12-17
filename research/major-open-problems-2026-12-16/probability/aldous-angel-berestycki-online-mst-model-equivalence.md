# Equivalence of the two Aldous–Angel–Berestycki online spanning-tree models

Let \(C_n^{\rm comb}\) be the minimum expected cost to build a spanning tree by accepting or rejecting each edge of \(K_n\) immediately, when there is exactly one independent \(U[0,1]\) weight per edge and the edges arrive in independent uniformly random order. Let \(C_n^{\rm Pois}\) be the corresponding value in the Poisson model, where every edge has an independent offer process of intensity \(dt\,dw\) on \([0,1]\times[0,\infty)\), and repeated offers are allowed.

**Theorem.**
\[
 C_n^{\rm comb}-C_n^{\rm Pois}\longrightarrow0.
\]
Consequently both models have the same limiting constant \(C_*\), and it has the finite deterministic-control brackets established in the companion [*Existence and a finite-control characterization of the Poisson online-MST limit*](aldous-angel-berestycki-poisson-online-mst-limit.md). This is an equivalence and convergence theorem, not a numerical evaluation of \(C_*\) or a proof of the proposed classical PDE.

[Aldous–Angel–Berestycki's 2008 draft, §4](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf#page=16) states the direction \(C_n^{\rm comb}\le C_n^{\rm Pois}+o(1)\) as Proposition 12 and describes details of its proof as missing. It does not give the reverse direction. Their [problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html) asks for convergence and identification of the original online value. Here both directions use the same virtual terminal-penalty control, without importing that draft's approximate online coupling or its conditional description of remaining edges.

## 1. Random clocks and the common bounded-control limit

Give each combinatorial edge \(e\) an independent uniform clock \(T_e\in[0,1]\), independent of all weights, and reveal its label and weight at time \(T_e\). The chronological order is the required uniform permutation. Giving the past clock readings to a policy is implementable in the original sequential model: draw independent uniform order statistics for the full schedule, independently of the input permutation and weights, and feed the algorithm only the elapsed prefix. For probabilistic analysis the filtration at clock time \(t\) includes observed times, labels, and weights, but no future clock schedule. A sequential policy can ignore the clock readings. Auxiliary random choices can be taken independent of weights and clocks.

Use the same virtual problem as in the companion: on a fixed initial time interval \([0,h]\), \(h<1\), keep component sizes up to \(J\) separately and merge all larger components into a virtual tail for free; allow only accepted weights \(w\le K/n\); pay terminal penalty \(B/n\) per remaining small component. Let \(V_{n,h}^{\rm comb}(J,K,B)\) be this optimal expected cost from singletons, giving the controller observed labels, weights and clocks even for discarded offers. Write \(V_h(J,K,B)\) for the deterministic-control value in the companion, now on \([0,h]\).

**Claim.** For each fixed \(h<1,J,K,B\), \(V_{n,h}^{\rm comb}\to V_h\).

Conditional on the history just before \(t\), each unoffered edge has clock hazard \(1/(1-t)\) and independent uniform weight. With \(x=nw\) and \(n>K\), the intensity of offers of a given type \(e\) in \(dt\,dx\), \(x\in[0,K]\), is
\[
 n\,r_e^{\rm rem}(t)\,dt\,dx,\qquad
 r_e^{\rm rem}(t)=
 \frac{\#\{\text{unoffered eligible vertex pairs of type }e\}}{(1-t)n^2}.
 \tag{1}
\]
Here a type is a pair of small sizes or a small size and the tail, as in the companion; eligible pairs are in different virtual components.

The effect of the depleted edges is uniformly negligible in (1), even for adaptive states. Fix a deterministic partition of the vertices, a type, and a time \(t\) in a fixed mesh of spacing at most \(1/n\). The number of unused edges in its deterministic eligible-pair set is a sum of Bernoulli variables of mean \(1-t\), independently over those edges. A deviation of \(n^{7/4}\) from its mean has probability at most \(2e^{-c n^{3/2}}\), uniformly by Hoeffding (or the event is impossible). The number of vertex partitions is at most \(n^n\), the number of types is fixed, and the number of mesh points is \(O(n)\). Union-bounding and using monotonicity between mesh points (expected counts vary by at most \(n\) there) gives an event of probability \(1-o(n^{-A})\) for every fixed \(A\), on which for *every* partition, type and \(t\le h\),
\[
 \#\{\text{eligible unoffered pairs}\}
 =(1-t)\#\{\text{eligible pairs}\}+O(n^{7/4}).
 \tag{2}
\]
The partitions may have their big blocks already combined into the tail; these are still among the partitions counted, with the tail either absent or uniquely identified as the sole large component. Thus (2) applies simultaneously to every virtual configuration. Just-before counts differ at most by one at a jump. Since \(1-t\ge1-h>0\), (1) differs from the Poisson bounded-control coefficient by \(O_h(n^{-1/4})\) on this event; off it, all rates divided by \(n\) are still \(O_h(1)\) per type and per unit \(x\).

The proof of the companion's bounded-control convergence now goes through, including for label-dependent policies. Explicitly, in a virtual state \(y\), average the predictable conditional acceptances over currently eligible unoffered pairs of each type, and integrate over \(0\le x\le K\) to obtain control \(u_e(t)\in[0,K]\). Its expected charge intensity is at least \(r_e^{\rm rem}(t)u_e(t)^2/2\), with equality for a deterministic threshold \(x\le u_e(t)\). The drift is \(\sum_e\Delta_e r_e^{\rm rem}(t)u_e(t)\), where the jump in \(y\) upon a merger is \(\Delta_e/n\). The compensated empirical martingale has supremum tending to zero in \(L^1\) by its \(O(n)\) rate and \(O(1/n)\) jump bounds. For each sample control path, run the same deterministic ODE as in the Poisson comparison. Gronwall, (2), and the cutoff bounds give \(o(1)\) expected supremum difference of trajectories uniformly over policies. Compare costs using their bounded Lipschitz coefficients, rearrangement of acceptance toward the lightest weights for the lower bound, and deterministic threshold controls for the upper bound. This proves the claim.

Two useful deterministic time comparisons, directly from the ODE (linear drift in \(u\), quadratic running cost), are
\[
 V_1(J,K,B)\le V_h(J,K,B)
 \le\frac1h V_1(J,hK,B).
 \tag{3}
\]
For the first, extend a control by zero on \([h,1]\). For the second, use \(u_h(t)=u_1(t/h)/h\); the terminal configuration is the same and running cost is divided by \(h\).

## 2. Robust cheap completion in the combinatorial model

Fix \(h=1-\delta\), with \(0<\delta<1\) independent of \(n\). Suppose some online procedure has produced a forest by time \(h\), with \(b(h)+1\) components. We first give a universal finishing rule and bound, provided the procedure preserves feasibility. The feasibility safeguard, both here and in any preceding procedure, is as follows: whenever rejecting the offered edge would disconnect the graph consisting of accepted edges and all still-unoffered edges, accept it. This rule can be applied as soon as its label is revealed; the identities of all unoffered edges are known. A forced edge cannot make a cycle with accepted edges. If every other acceptance also joins different accepted components, this rule preserves feasibility and produces a spanning tree at time 1 on every realization.

Let \(r_0=C\log n/n\) for a fixed sufficiently large numerical \(C\) and let \(t_1=1-r_0\). Say the unseen graph is healthy at \(t\) if every cut \((A,A^c)\) has at least \((1-t)|A||A^c|/4\) unseen crossing edges. With probability \(1-O(n^{-6})\), it is healthy for every \(t\le t_1\). To prove this, take a dyadic mesh in remaining-time fraction \(r=1-t\), beginning at \(r_0\) and doubling up to 1. At each mesh point an unseen cut of size \(|A|=k\le n/2\) has independent binomial count of mean \(r k(n-k)\ge C k\log n/2\). Chernoff lower tails at one half of the mean, summed over at most \(2 n^k\) cuts, all \(k\ge1\), and the \(O(\log n)\) mesh points, give failure \(O(n^{-6})\) for large \(C\). Monotonicity gives the quarter-mean bound between adjacent mesh points. In particular, on this event the unseen graph at \(t_1\) is connected, so no forced acceptance occurs anywhere before \(t_1\): after any preceding offer the unseen graph still contains that connected graph.

From \(h\) to \(t_1\), accept crossing edges of weight at most \(\gamma(t)=32/[n(1-t)]\) in addition to the feasibility safeguard. After \(t_1\), accept all edges that join different components. The threshold is below 1 for all large \(n\) on this interval. To bound the cost on the healthy event, analyze a threshold-only auxiliary process starting from the actual forest at \(h\), stopped at the first failure of health or at \(t_1\), whichever comes first. If already unhealthy at \(h\), stop immediately. On a healthy prefix there are \(b+1\) components, with sizes \(x_1,\ldots,x_{b+1}\). Summing the health bounds on their cuts and dividing by two, the total unseen cross-edge count is at least
\[
 \frac{r}{4}\sum_{i<j}x_i x_j
 \ \ge\ \frac{rnb}{8},\qquad r=1-t,
\]
where the final inequality is the simple extremum \(\sum_i x_i^2\le(n-b)^2+b\). Conditional arrival hazard \(1/r\) per unused edge therefore gives merger intensity \(\lambda(t)\ge 4b/r\) after applying the threshold. The conditional mean accepted weight is \(\gamma(t)/2\).

Up to the stopping time \(b/r^4\) is a nonnegative supermartingale: its continuous derivative contributes \(4b/r^5\), and each merger reduces it by \(1/r^4\). Hence the probability that the healthy-path threshold stage leaves any unmet mergers at \(t_1\) is at most \(n(r_0/\delta)^4=o(1/n)\). Similarly, let \(S(t)\) denote accumulated threshold charge since \(h\). The stopped process
\[
 S(t)+\frac{32b(t)}{nr}
\]
is a supermartingale: its deterministic drift term is \(32b/(nr^2)\), while per merger its mean increment is \(\gamma/2-32/(nr)=-16/(nr)\). The merger intensity lower bound beats the positive derivative. All these compensated-process calculations are confined to pre-stopping rates and the bounded interval \(r\ge r_0>0\); the states and total charges on this interval are bounded at each finite \(n\). On the all-healthy event the actual rule agrees with this stopped threshold process up to \(t_1\), since no safety acceptance is forced then. On the exceptional health event or an unfinished state at \(t_1\), the remaining total possible charge is at most \(n\), and the exceptional probabilities just proved make this an \(o(1)\) contribution. We have shown the uniform finishing bound
\[
 \mathbb E[\text{additional cost after }h]\ \le\
 \frac{32\,\mathbb E b(h)}{n\delta}+o(1).
 \tag{4}
\]
No independence between the starting forest and the remaining graph is assumed; the unconditional every-cut health event was chosen precisely to avoid such conditioning. Using the safeguard during any previous stage preserves the requisite feasibility.

## 3. Comparison of optimal costs

For the *upper bound*, run a nearly optimal combinatorial virtual policy through \(h=1-\delta\), implementing each accepted edge literally in the actual forest. The true smaller components agree with the virtual ones; the virtual tail is realized as genuine components of size greater than \(J\), at most \(n/(J+1)\) of them. This is the same representation as in the Poisson companion. Use the feasibility safeguard throughout; on the all-healthy event there are no forced departures from the virtual simulation before \(h\) (or \(t_1\)). If a forced edge conflicts with the simulation, accept it and switch to greedy intercomponent completion; on that negligible exceptional event the total cost is at most \(n\). In particular \(\mathbb E b(h)/n\) is bounded by expected virtual small count divided by \(n\), plus \(1/(J+1)+o(1)\). Thus with \(B=32/\delta\), (4) gives
\[
 C_n^{\rm comb}\le V_{n,h}^{\rm comb}(J,K,B)
                   +\frac{32}{\delta(J+1)}+o(1).
\]
By (3), the convergence of the virtual values, and the Poisson companion's lower comparison \(V_1(J,hK,B)\le(1+B/(hK))C_*\), this implies
\[
 \limsup_n C_n^{\rm comb}\le
 \frac{1+B/(hK)}{h}\, C_*+\frac{32}{\delta(J+1)}.
\]
Taking small \(\delta\) and then large \(J,K\) proves \(\limsup C_n^{\rm comb}\le C_*\), in particular boundedness.

For the *lower bound*, simulate a near-optimal full combinatorial policy. Through \(h=1-\delta\) take its accepted edges of weight at most \(K/n\) in the virtual model when they are not already loops there. The virtual partition coarsens the forest of these cheap early accepted edges, by the same monotone merge reasoning as in the companion. Removing all other accepted edges from the eventual true spanning tree gives at most one plus the number of removed edges in components. The expected number of expensive accepted edges is at most \(nC_n^{\rm comb}/K\), up to the near-optimal error; the expected number of all late cheap offers (whether accepted or not) is at most \(\delta Kn/2\) by the independent uniform clocks and weights. It follows that
\[
 V_{n,h}^{\rm comb}(J,K,B)\le
 (1+B/K)C_n^{\rm comb}+B/n+B\delta K/2.
\]
Taking limits and using the first inequality of (3),
\[
 V_1(J,K,B)\le (1+B/K)\liminf C_n^{\rm comb}+B\delta K/2 .
\]
Here \(J,K,B\) are fixed while this lower-bound \(\delta\) can tend to zero, and in particular is unrelated to the finishing parameter in the Poisson bracket. Therefore
\[
 \liminf C_n^{\rm comb}\ge V_1(J,K,B)/(1+B/K).
\]
Now take the Poisson companion's parameters \(B=4/\delta_0\), let \(\delta_0\) be small and choose \(J,K\) large. Its brackets approximate \(C_*\) on both sides, proving \(\liminf C_n^{\rm comb}\ge C_*\) and hence the theorem.
