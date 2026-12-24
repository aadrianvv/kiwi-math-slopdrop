# A smooth initial profile with no locally edge-minimal fluid model

Research draft, 18 December 2026. Independently checked within the project; not externally refereed.

**Theorem.** In the fluid feasible class of [Kruk, *Stochastic Systems* 9 (2019), 303–304, Definition 3 and Open Problem](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0044#page=2), there are \(C^\infty\) initial workload/count CDFs of compactly supported measures for which no trajectory is locally edge minimal at time zero, even with divisible bandwidth and strictly link-subcritical arrivals. The topology consists of three ordered resources and five interval routes. In particular the general realization theorem in the separate manuscript does not hide an unconditional existence assertion. A second family has Lipschitz initial CDFs with **strictly positive right derivatives at each lower support edge**, but still no locally edge-minimal trajectory.

The construction also gives a negative answer to the unrestricted Lipschitz local-monotonicity suggestion in [Kruk (2020), *Continuity and monotonicity of solutions to a greedy maximization problem*, §7](https://link.springer.com/article/10.1007/s00186-020-00705-x). That paper's §5.3 assumes \(C^1\) right of the lower support point **and** positive right derivative there. Our smooth profiles have zero derivatives at that point; our positive-slope profiles are Lipschitz but do not have continuous derivatives there. Neither contradicts his theorem. His §5.4, Example 4, shows a failure of **global** monotonicity at positive times with profiles linear after their onsets; here monotonicity fails on every right-neighborhood of the origin, which rules out local fluid existence itself. The linear-resource example rules out a blanket interval-route version of the §7 topology suggestion. In fact §5.4, immediately after Example 4 (Fig. 5), already uses exactly this five-route, three-link topology, with relabeling (3=A, 4=C, 1=B, 2=D, 5=E), for global failure. The near-origin obstruction and the consequent nonexistence of a locally edge-minimal fluid trajectory, not the topology, are the new assertions.

## 1. The five-route capacity geometry

Use five routes \(A,B,C,D,E\). The resource incidence sets (routes sharing a resource) are
\[
             \{A,B\},\qquad \{A,C,E\},\qquad \{C,D\}.
\]
In this order each route uses a consecutive set of resources. There is no fractional/integer capacity issue: on a unit time interval give the middle resource disjoint portions of lengths \(x_A,x_C,x_E\). Balance its idle time arbitrarily. Use \(x_B\) time outside A on the first resource and \(x_D\) time outside C on the last resource, independently. These are possible precisely under the three link capacity inequalities, and decompose the rate vector into disjoint unit-rate schedules. This argument is optional for the obstruction, which holds already in the fractional fluid class.

Take the mean service size one on every route, and for instance arrival rates \(1/10\) on every route. In absolute deadline coordinates all external fluid arrivals have deadlines at least zero: their cumulative input at threshold \(r\le0\) is zero by the exact equation \(F_i(r)+\alpha_i(t\wedge r_+)\). Only early initial files matter below. Start their CDFs at absolute deadline \(-1\). Write \(u=r+1\). On some fixed interval \(0<u<u_*\), prescribe the five initial CDFs by
\[
 H_A(-1+u)=H_C(-1+u)=4g(u),\quad
 H_B(-1+u)=H_D(-1+u)=4g(u)+h(u),\quad
 H_E(-1+u)=g(u)/2.                                                       \tag{1}
\]
They vanish for \(u\le0\). The functions used below are continuous, strictly increasing in each of the five CDFs on this early interval, and \(h(u)>g(u)/2\) there. Take the rest of the initial profiles nondecreasing and constant before deadline zero, by cutting off their nonnegative densities smoothly beyond the early interval. With unit-size initial files, deterministic quantile arrays approximate these initial CDFs and work CDFs uniformly under fluid scaling.

## 2. A unique compulsory terminal allocation at every small horizon

Fix small \(u>0\) and set \(t=8g(u)+h(u)>0\), which will be a strictly increasing function of u in both examples. At that horizon consider the service masses to initial files
\[
          x=(4g,\ 4g+h,\ 4g,\ 4g+h,\ h)(u).
\]
All three link sums equal t. The earliest-deadline envelopes \(r\mapsto \min(x_i,H_i(r))\) have frontier \(-1+u\) on the first four routes, and the E frontier is strictly farther right, still below zero for small u. For each route i, a saturated resource used by i has **all** its incident route frontiers at most i's frontier; use the first or last resource for the first four routes and the middle resource for E.

This is an admissible fluid *competitor at the chosen t*. Give each route constant capacity \(x_i/t\) up to t, always serving its earliest initial mass, and discard all offered capacity after t. More explicitly, at time s its served CDF is \(\min\{(x_i/t)(s\wedge t),H_i(r)\}\). Initial mass suffices even at its terminal assignment; the route increments are nonnegative CDFs and link increments meet their capacities. Subtract those service CDFs from the prescribed arrivals, including the ignored external arrivals, to get the nonnegative remaining CDFs. Mean size one gives the departure CDF directly. This comparator has the same initial fluid state as any alleged locally edge-minimal trajectory. The comparator may depend on t; the local minimality test quantifies over all competing trajectories on the same interval.

At that t let y be the vector of initial service masses at absolute threshold zero under any competing trajectory. Then \(A y\le t{\bf1}\) and \(0\le y_i\le H_i(0)\), and its service below zero is pointwise at most the envelope \(\min(y_i,H_i(r))\). For small t all its changed-route frontier values are defined in the strictly increasing early CDF region (frontier at the lower endpoint for zero mass), since every \(y_i\le t\). If y differs from x, let w be the smallest frontier touched by a change: the minimum of the two frontier values over the changed routes. No increasing alternative \(y_i>x_i\) can start at w, because the candidate saturated resource described above then forces a decrease \(y_j<x_j\) on some route whose candidate frontier is at most w, and thus whose alternative frontier is *below* w. This contradicts the minimality of w. Immediately to the right of w the summed candidate CDF is therefore strictly larger than the alternative envelope, with equality throughout the left half-line. The latter envelope dominates the actual competing service pointwise below zero. The order by summed idleness is reversed (it is 5t minus summed work), so the trajectory with allocation y cannot be locally edge optimal at that t. In detail, if it did less work than its own envelope already before w, this alone loses the edge comparison there; otherwise the strict loss immediately above w is the first difference. All relevant thresholds are below zero, so later external deadlines cannot alter the comparison.

Thus local edge minimality at time zero would force \(U_E(t,0)=h(u)\) at *every* sufficiently small \(t=8g(u)+h(u)\). But cumulative work at a fixed absolute threshold is nondecreasing in time. It remains only to obtain downward changes of h at arbitrarily small u while t increases.

## 3. Two explicit profiles

**Smooth.** Put \(g(u)=e^{-1/u}\) and \(h(u)=g(u)(2+\sin(3/u))\) for positive u, with zero values for nonpositive u. All the profiles in (1) extend \(C^\infty\) through zero because \(e^{-1/u}\) absorbs every fixed-order derivative's inverse powers. They have nonnegative densities and \(h\ge g>g/2\) near zero. In fact
\[
 h'(u)=\frac{g(u)}{u^2}\bigl(2+\sin(3/u)-3\cos(3/u)\bigr).
\]
At \(u_j=3/(2\pi j)\) this is negative. In contrast the derivatives of \(4g+h\) and \(8g+h\) have respectively constants 6 and 10 in place of 2 in this expression, and are positive because the oscillatory amplitude is \(\sqrt{10}\). Every interval at the origin therefore contains a pair of horizon times where the compulsory service on E decreases.

**Lipschitz with positive edge slopes.** Put \(g(u)=u\), \(h(u)=2u+u^2\sin(3/u)\) for positive u near zero. Now \(h'(u)=2+2u\sin(3/u)-3\cos(3/u)\), again negative at every \(u_j\). The derivatives of \(4g+h\) and \(8g+h\) are positive near zero, and \(h>g/2\). The five initial right slopes are \(4,6,4,6,1/2\) in route order; the slopes are bounded throughout the early interval. The two affected profiles are not \(C^1\) at the onset. If one wants unbounded strictly increasing functions for the greedy mapping itself, extend these prototypes increasingly beyond the early interval with positive linear tails, rather than capping as for the finite fluid initial data; the same near-origin frontier calculation applies including the cap \(r\le t\), since all the computed early frontiers are negative.

A targeted search found no source giving the near-origin obstruction above. The argument only uses the exact fluid class and order printed in the 2019 formulation and does not assume a reading of the inaccessible full 2021 follow-up beyond its publicly stated restricted existence/uniqueness scope.
