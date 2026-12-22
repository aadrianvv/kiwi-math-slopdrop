# Deterministic placements for the lonely-walker lower bound, and the obstruction from pileups

Research proof, 19 December 2026.

Consider one independent continuous-time rate-one random walk from each vertex of any \(n\)-vertex regular graph. A vertex \(v\) is **untouched** at time \(t\) if its initial walker has not taken a step up to \(t\) and no other walker has visited \(v\). For any deterministic \(A\) of at least \(\alpha n\) vertices and any \(\epsilon>0\), uniformly over regular graphs and \(0\le t\le(1/2-\epsilon)\log n\), the number \(Z_A(t)\) of untouched vertices of \(A\) satisfies
\[
 Z_A(t)=(1+o_{\mathbb P}(1))\,\mathbb E Z_A(t),
 \qquad \mathbb E Z_A(t)\ge |A|e^{-2t}. \tag{1}
\]
On \(K_n\), \(Z_{V}( \frac12\log n+s)\Rightarrow {\rm Poisson}(e^{-2s})\) for each fixed \(s\). Thus the universal logarithmic time constant for **stationary untouched** walkers is sharp; this is not an upper bound on the time until there are no moving lonely walkers.

Consequently, for the dissipative systems of [Haslegrave–Keevash, §1.2, Theorem 1.5 and Corollary 1.6](https://arxiv.org/pdf/2404.04149#page=5), the proposed \(\Omega(n\log n)\) lower step bound on eliminating any positive-density type holds for arbitrary deterministic at-most-one-per-site initial conditions in the persistent, nonbranching case. Here nonbranching means each pair reaction produces at most two particles; speeds are fixed and strictly positive, not necessarily common. This differs from their supplied argument with independent stationary initial placements. In contrast, if arbitrary pileups are permitted by the formulation (as they are in their general upper-bound model), there are unbalanced two-type annihilation systems with equal speeds on fixed-degree regular expanders where a positive-density type is eliminated in \(O(n)\) steps with high probability. The published remarks already warn against unrestricted adversarial placements on small disconnected components. The counterexample below applies on bounded-degree expanders with persistence, and the positive theorem needs neither expansion nor randomized types. This does not claim a positive theorem for branching reactions or arbitrary placements.

## 1. A killed-heat product inequality

Write \(P\) for the symmetric transition matrix of simple random walk on the regular graph, with rate-one exponential clocks. Put \(u_x(t)=\mathbb P_x(T_v>t)\), where the starting point counts in the hitting time, hence \(u_v(t)=0\), \(u_x(0)=1\) for \(x\ne v\). The values \(u_x(t)\) are positive for \(x\ne v\) by the no-step event. The killed heat equation gives
\[
\frac d{dt}\left[-\sum_{x\ne v}\log u_x(t)\right]
= \sum_{x\ne v}P(x,v)
  -\sum_{x,y\ne v}P(x,y)\left(\frac{u_y(t)}{u_x(t)}-1\right)\le 1.
\]
Indeed pair the summands \((x,y),(y,x)\), giving a nonnegative internal sum by \(r+r^{-1}\ge2\); the incoming column sum is at most one. Integrating gives \(\prod_{x\ne v}u_x(t)\ge e^{-t}\), and multiplying by the initial walker's probability \(e^{-t}\) of taking no steps proves the expectation lower bound in (1).

## 2. A second moment uniform in the deterministic starting vertices

Put \(a_x(v)=\mathbb P_x(T_v\le t)\) and \(b_x(v,w)=\mathbb P_x(T_v\le t,T_w\le t)\). For \(v\ne w\) use the nonnegative dependency quantity
\[
 K(v,w)=a_v(w)+a_w(v)+\sum_x b_x(v,w)
  +\sum_{x:\,a_x(v)>1/2}a_x(w)+\sum_{x:\,a_x(w)>1/2}a_x(v).
\]
For each \(v\), \(\sum_{w\ne v}K(v,w)=O((1+t)^2)\). In fact both sums of \(a_x(v)\) over \(x\) and of \(a_x(w)\) over \(w\) are at most \(1+t\): condition on the independent Poisson step count \(J\), then use double stochasticity and a union bound over the first \(J+1\) positions for the former, and the range-size bound \(J+1\) for the latter. The same conditioning proves \(\sum_{w,x}b_x(v,w)\le \mathbb E(J+1)^2\), by bounding the range size on the event of hitting \(v\) and applying the column-sum bound conditionally on \(J\). Finally \(\#\{x:a_x(v)>1/2\}\) and \(\#\{w:a_x(w)>1/2\}\) are at most \(2(1+t)\); these give the claimed bound for the last two terms.

Let \(E_v\) denote the untouched event and \(p_v=\mathbb P(E_v)\). Independence gives the exact pair ratio
\[
 \frac{\mathbb P(E_v\cap E_w)}{p_v p_w}
 =\frac{1}{(1-a_v(w))(1-a_w(v))}
 \prod_{x\ne v,w}\frac{1-a_x(v)-a_x(w)+b_x(v,w)}
                         {(1-a_x(v))(1-a_x(w))}. \tag{2}
\]
This holds because the two designated walkers must both stay at their different initial sites. When \(K(v,w)\le\delta\le1/4\), the prefactor logarithm is at most \(2(a_v(w)+a_w(v))\). In a row where both hitting probabilities are at most \(1/2\), the factor is at most \(1+4b_x(v,w)\). If one is above \(1/2\), say \(a_x(v)\), the probability of avoiding both is at most that of avoiding \(v\), so the ratio is at most \((1-a_x(w))^{-1}\). The other hitting probability is at most \(\delta\) in this case by the definition of \(K\). The reverse case is the same. In total (2) is at most \(\exp(4K(v,w))\). This estimate avoids division by a tiny survival probability from a strongly trapped starting point.

For any \(v\) there are at most \(C(1+t)^2/\delta\) exceptional \(w\) with \(K(v,w)>\delta\). Bound their pair probabilities by \(p_v\). Writing \(\mu=\mathbb EZ_A(t)\), the variance bound is consequently
\[
 \operatorname{Var}(Z_A(t))
 \le C\delta\,\mu^2+C\big(1+(1+t)^2/\delta\big)\mu .
\]
Taking \(\delta=1/\log n\) for large \(n\) proves (1), since \(\mu\ge \alpha n^{2\epsilon}\).

On \(K_n\) each outside walker enters a fixed \(k\)-set at rate \(k/(n-1)\) until its first entry, regardless of its position outside. Thus the probability that a given \(k\)-set is all untouched is
\[
 e^{-kt}\exp\left(-\frac{k(n-k)}{n-1}t\right)
 =\exp\left(-2kt+\frac{k(k-1)}{n-1}t\right).
\]
At \(t=\frac12\log n+s\) the factorial moments of \(Z_V(t)\) tend to \(e^{-2ks}\) for each fixed \(k\). This proves the Poisson law by the factorial moment criterion; in particular, twice the last-untouched time minus \(\log n\) converges to standard Gumbel.

## 3. Application with deterministic distinct starts

Give the initial labels independent rate-\(\Lambda\) proposal clocks, \(\Lambda=\max\) type speed, independent uniform choices for accepting proposals, and independent simple random walk jump chains. A live label accepts a proposal with probability equal to its current type speed divided by \(\Lambda\), and takes the next edge of its own jump chain upon acceptance. When two particles meet and undergo an effective reaction with at most two outputs, assign those outputs injectively to the two input labels, without looking at future clocks or increments, and retire any unused label. The labels are already at the reaction site (the arriving one just moved there), so no label jumps from the reassignment. Unused future inputs remain fresh at the random event time, and this realizes the required continuous-time interactions. For each label, its sequence of occupied sites by time \(t\) is a prefix of its independent full-rate ghost jump chain through all its proposals by \(t\). No output can appear without a label. Add ghost walkers at any initially empty vertices to use exactly one per vertex in (1).

At a site untouched by the ghost system, the designated real particle never moves, never meets another particle, and keeps its original type. Apply (1), with time rescaled by \(\Lambda\), to the deterministic initial site set of each positive-density type. With high probability there are protected representatives of every such type throughout an interval \(c\log n\) in continuous time. In a persistent system with all speeds strictly positive, the total rate of true jumps is at least \(c' n\) until this time (continue running the walks even if no effective reaction remains possible). The exponential holding times can be bounded above by independent exponentials of rate \(c'n\) up to any specified jump index, using the conditional holding-time law. Therefore with high probability at least \(c'' n\log n\) true jumps have occurred by time \(c\log n\). The embedded sequence of true jumps is exactly the rule selecting a live particle with probability proportional to its speed. It follows that eliminating any initial positive-density type takes \(\Omega(n\log n)\) such steps. This gives the equilibrium lower bound whenever a positive-density type must be eliminated for equilibrium, in particular the minority in persistent two-type annihilation.

## 4. A concentrated deterministic counterexample on expanders

Let \(G_n\) be any fixed-\(d\) regular expander sequence, choose a vertex \(v\), and put \(k=\lfloor n/(100d)\rfloor\) red particles there. Put all \(n-k\) blue particles as evenly as possible among its \(d\) distinct neighbors. Red and blue annihilate on meeting, particles of the same type do not interact, and take independent rate-one steps until annihilation. There are no mixed piles initially, and the population difference \(n-2k\) is conserved, so this is a persistent dissipative agential system with positive initial density of each type.

Look at the preassigned first clock and first direction of each blue in its initial pile. With probability \(1-e^{-\Omega_d(n)}\), every neighboring pile has more than \(k\) blue particles whose clock first rings after time one; this follows from binomial concentration since a proportion \(e^{-1}\) of each pile has this property. At most \(k\) of these never-moving particles in total can be killed by red arrivals. On that event every red's first departure from \(v\) by time one is therefore immediately fatal. Also more than \(2k\) blues have first clock at most one and first step to \(v\), with probability \(1-e^{-\Omega_d(n)}\), since their independent success probability is \((1-e^{-1})/d\). At most \(k\) of them can have died before taking that first step. If a red remained at \(v\) at time one, at least \(k+1\) such surviving blue arrivals by then would each have annihilated a red at \(v\), which is impossible. No red has survived a departure, so all reds are gone by time one. The number of true jumps by time one is bounded by the sum of the \(n\) original particles' rate-one proposal counts, hence is \(O(n)\) with high probability. The equal-speed embedded chain in the published model therefore also reaches equilibrium in \(O(n)\) steps for these starts.

Targeted searches located the primary independent-stationary results and the disconnected-graph warning, not the deterministic distinct-start entropy/overlap estimate or the persistent equal-speed expander pileup above.
