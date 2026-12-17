# Existence and a finite-control characterization of the Poisson online-MST limit

Consider the Poisson model of [Aldous, Angel and Berestycki, *Online Random Weight Minimal Spanning Trees and a Stochastic Coalescent*, 2008](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf#page=2), of [Aldous's open-problem list](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html). Each unordered pair of vertices has an independent rate-one Poisson offer process on \([0,1]\times[0,\infty)\) with intensity \(dt\,dw\). An offer at time \(t\) and weight \(w\) may be accepted immediately, at cost \(w\); accepted edges must form a spanning tree at time 1. From an arbitrary initial partition \(\Pi\), regard its blocks as already internally connected for free. Let \(C_n(\Pi)\) be the optimum expected cost of completing the tree from \(\Pi\).

**Theorem.** If, for each positive integer \(i\), the proportion of vertices in size-\(i\) initial components converges, then \(C_n(\Pi_n)\) has a limit depending only on these proportions. In particular the optimal expected cost \(C_n\) from singletons converges in the Poisson model. The limiting function of the proportions is continuous for coordinatewise convergence and admits the finite-dimensional deterministic-control brackets (12) below. These brackets give an algorithm to approximate the limit constant within any specified tolerance. They do not evaluate it numerically, prove the conjectured infinite-dimensional classical PDE, or identify the limit in the separate once-per-edge combinatorial model.

The theorem also proves the explicit continuity Claim in [Aldous–Angel–Berestycki, §2.3, p. 7 of the PDF](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf#page=7), concerning two sequences of partitions with the same limiting proportions. The ingredient from the draft is its general-partition upper bound: Corollary 4 gives, for \(\Pi\) with \(q\) components, \(C_n(\Pi)\le4(q-1)/n\) by its test function \(4(\#\Pi-1)/n\). On a remaining interval of duration \(\delta\), the same bound is divided by \(\delta\), by the exact Poisson time–weight dilation. No regularity of an optimal policy or of its individual transition thresholds is assumed below.

## 1. An implementable finite truncation

Fix an integer \(J\ge1\), a scaled weight bound \(K>0\) and a terminal penalty \(B>0\). In the *virtual problem*, keep all components of size at most \(J\) separately, and regard all components of size greater than \(J\) as a single connected tail component, at no cost. The tail can be empty. If an accepted small–small merger produces size greater than \(J\), it enters the tail, again without additional charge. Accept only offers of actual weight at most \(K/n\) and with distinct virtual components. At time 1, pay \(B/n\) per remaining small component; no further virtual completion is required. Write \(V_n(\Pi;J,K,B)\) for the infimum of expected running costs plus terminal penalty. Offers above cutoff may be regarded as independent private randomness, since the two Poisson restrictions are independent; hence giving the virtual controller such information does not reduce its infimum.

Two comparisons relate the true and virtual values uniformly over \(\Pi\).

* Simulate a near-optimal true policy on the same offers. In the virtual process copy its accepted offers of weight at most \(K/n\) whenever they are not virtual loops, ignoring any expensive acceptances. The virtual partition at each time is coarser than the forest of all cheap edges of the simulated policy together with the initial partition: this is preserved by the free tail joins and whenever the simulation accepts a cheap edge, whether or not copying its edge is redundant. Removing the expensive accepted edges from the completed simulated tree leaves at most \(1+\#\{\text{expensive acceptances}\}\) components. Since the expected expensive count is at most \(n/K\) times the simulated cost, possibly taking the near-optimal error to zero yields
\[
 V_n(\Pi;J,K,B)\ \le\ (1+B/K) C_n(\Pi)+B/n.
 \tag{1}
\]

* Conversely run a near-optimal virtual policy in the first \(1-\delta\) units, \(0<\delta<1\), with the exact Poisson rescaling. Virtual time \(s\) and weight \(w\) are realized as true time \((1-\delta)s\) and weight \(w/(1-\delta)\), preserving intensity. Each virtual small component is a genuine component; the virtual tail is represented by a disjoint collection of genuine components of size greater than \(J\), not joined for free in the actual forest. An accepted small–small edge is implemented literally. An accepted small–tail edge attaches the small component to the actual component containing the offered tail endpoint. No edges internal to the virtual tail are used. The invariants of this representation hold inductively, and there are always at most \(n/(J+1)\) genuine tail components. If \(s\) virtual small components remain after the first phase, there are at most \(s+n/(J+1)\) actual components. Finish using the Corollary 4 bound in the independent remaining Poisson interval of length \(\delta\). With \(B=4/\delta\),
\[
 C_n(\Pi)\ \le\ \frac{V_n(\Pi;J,K,B)}{1-\delta}
                    +\frac{4}{\delta(J+1)} .
 \tag{2}
\]
Indeed the expected charge for the remaining small components is at most \(B\,\mathbb E s/n\), bounded by the rescaled virtual terminal penalty. The first phase's running cost is multiplied by \(1/(1-\delta)\). This proves (2) after taking a near-optimal error to zero.

These comparisons are also valid when there is no tail or there are no small components; a completed single actual component incurs zero finishing cost.

## 2. The deterministic limit of each bounded virtual problem

Use the scaled mark \(x=nw\in[0,K]\), so each vertex pair has intensity \(dt\,dx/n\). Let \(y_i=n^{-1}\#\{\text{virtual components of size }i\}\), \(1\le i\le J\), and let \(z=1-\sum_{i\le J}i y_i\) be the mass fraction in the virtual tail. The finite type set consists of \((i,j)\) with \(1\le i\le j\le J\), and \((i,\infty)\) with \(1\le i\le J\). The intensity of offers of each type is \(n r_e^{(n)}(y)\,dt\,dx\), where
\[
 \begin{aligned}
 r_{ij}^{(n)}(y)&=i j\,y_i y_j &&(i<j),\\
 r_{ii}^{(n)}(y)&=\tfrac12 i^2 y_i(y_i-1/n),\\
 r_{i,\infty}^{(n)}(y)&=i y_i z .
 \end{aligned}
 \tag{3}
\]
Here only pairs in distinct components are counted. The limiting \(r_e\) replace \(y_i-1/n\) by \(y_i\). Let \(\Delta_e\) be the integer vector giving the change in small component counts for one such merger: subtract \(e_i+e_j\) for a small–small merge, and add \(e_{i+j}\) if \(i+j\le J\); subtract \(e_i\) for a small–tail merge. When \(i=j\), \(e_i+e_j=2e_i\). Thus the empirical vector jumps by \(\Delta_e/n\).

Suppose \(u_e:[0,1]\to[0,K]\) is a measurable deterministic control for each type \(e\). On the compact state region \(D_J=\{y_i\ge0,\ \sum i y_i\le1\}\), solve
\[
 \dot y=\sum_e \Delta_e r_e(y)\,u_e(t),\qquad y(0)=a\in D_J.
 \tag{4}
\]
The vector field is uniformly Lipschitz in \(y\), on \(D_J\), with bound depending only on \(J,K\). It preserves \(D_J\) because any loss of a coordinate has that coordinate as a factor, and the weighted total small mass cannot increase: each small–small nonoverflow merger conserves it, and overflow or small–tail mergers decrease it. This gives unique absolutely continuous trajectories for all bounded measurable controls by the ordinary integral-equation existence and uniqueness theorem. Let
\[
 V(a;J,K,B)=\inf_{u}\left\{
 \int_0^1\sum_e r_e(y(t))\,\frac{u_e(t)^2}{2}\,dt
       +B\sum_{i=1}^J y_i(1)\right\}.
 \tag{5}
\]

We claim that if \(a_n\) is the virtual initial empirical vector, then
\[
 V_n(\Pi_n;J,K,B)= V(a_n;J,K,B)+o_{J,K,B}(1)
 \tag{6}
\]
uniformly over the initial partitions. Gronwall also makes \(V(a;J,K,B)\) Lipschitz in \(a\), because the comparison of trajectories and costs holds uniformly in the control.

To prove (6), take any adaptive randomized virtual policy. Conditional on its past at time \(t\) and a type-\(e\) offer of scaled mark \(x\), denote the conditional acceptance probability by \(\alpha_e(t,x)\in[0,1]\), averaging over the eligible vertex pairs of that type and any current decision randomness. This is a predictable mark-acceptance rule: one can equivalently take the conditional intensities in the filtration immediately before the offer and integrate its marked transition kernel. For types with zero pair count take \(\alpha_e=0\). Define
\[
 u_e(t)=\int_0^K\alpha_e(t,x)\,dx,\qquad
 \ell_e(t)=\int_0^K x\alpha_e(t,x)\,dx.
\]
For a given \(u_e\), the minimum of \(\ell_e\) is achieved by \(\alpha_e=\mathbf1_{[0,u_e]}\), giving \(\ell_e\ge u_e^2/2\). This is the rearrangement of a fixed amount of acceptance mass to the lowest weights, and follows also by integrating \((x-u_e)(\alpha_e-\mathbf1_{[0,u_e]})\ge0\).

The empirical virtual process \(Y_n\) has predictable drift
\(\sum_e \Delta_e r_e^{(n)}(Y_n(t-))u_e(t)\); its running charge has expectation
\(\mathbb E\int_0^1\sum_e r_e^{(n)}(Y_n(t-))\ell_e(t)\,dt\). The compensated drift martingale \(M_n\) has jumps \(O_J(1/n)\) and total jump intensity \(O_{J,K}(n)\); hence
\[
 \mathbb E\sup_{t\le1}\|M_n(t)\|=O_{J,K}(n^{-1/2})
\]
by the predictable quadratic-variation and Doob \(L^2\) estimates, coordinatewise. Run the deterministic integral equation (4) with initial state \(a_n\) and with the *same realized control path* \(u(t)\) on each outcome. The comparison is pathwise after choosing these sample functions: it requires neither a deterministic limit of random controls nor a compactness argument for their laws. On discrete states \(r_e^{(n)}-r_e=O_J(1/n)\) uniformly. Consequently, by Gronwall,
\[
 \mathbb E\sup_{t\le1}\|Y_n(t)-y(t)\|=O_{J,K}(n^{-1/2}).
 \tag{7}
\]
The time integrals ignore the countable jumps, so \(t-\) makes no difference to comparisons. The Lipschitz coefficients, bounded controls and rearrangement \(\ell_e\ge u_e^2/2\) show that the stochastic expected running cost plus terminal penalty is at least the expected deterministic cost of these sample control trajectories minus \(O_{J,K,B}(n^{-1/2})\). Every realized trajectory's cost is at least \(V(a_n;J,K,B)\). Conversely use a deterministic near-optimal control in (5) as the actual threshold rule \(x\le u_e(t)\) for each type. Now \(\ell_e=u_e^2/2\) exactly and (7) gives the matching upper comparison. This proves (6).

## 3. Existence, continuity, and explicit approximation of the limit

The universal finishing bound gives \(0\le C_n(\Pi)\le4\). For fixed truncation parameters with \(B=4/\delta\), (1), (2) and (6) imply, uniformly in \(\Pi\),
\[
 \frac{V(a_n;J,K,B)-B/n-o(1)}{1+B/K}
 \ \le\ C_n(\Pi)\ \le\
 \frac{V(a_n;J,K,B)+o(1)}{1-\delta}
       +\frac{4}{\delta(J+1)} .
 \tag{8}
\]
The errors for fixed parameters vanish as \(n\to\infty\). In particular, given two sequences of initial states with the same limiting small-size frequencies \(a_i\) for all fixed \(i\), both have the same limit of \(V(a_n;J,K,B)\) for the same fixed parameters. Using \(C_n(\Pi)\le4\), the difference between the largest subsequential limit in either sequence and the smallest is at most
\[
 4\left(\frac{1+B/K}{1-\delta}-1\right)+\frac{4}{\delta(J+1)}.
 \tag{9}
\]
First take \(\delta\) small, then \(J\) large and \(K/B\) large. The bound tends to zero. This proves common convergence on each limiting frequency profile, in particular the Poisson optimum \(C_n\to C_*\) from singletons. Vertex proportions differ from component frequencies by the known factor \(i\), so these are precisely the profiles used in the 2008 claim.

For clarity the limiting value function is continuous on
\(D=\{a_i\ge0,\ \sum_{i\ge1}i a_i\le1\}\) with its product topology. Every point of \(D\) can be approximated by partition profiles, using integer parts of \(n a_i\) for finitely many \(i\) and a single leftover component, and letting the cutoff grow sufficiently slowly. For limiting values (8) therefore holds with the first \(J\) coordinates of each \(a\), and with no \(o(1)\) or \(B/n\). The resulting finite-control values approximate the limiting function uniformly, by (9) and boundedness; for example take \(\delta=1/k\), \(B=4k\), \(J=k^3\), \(K=k^3\), \(k\ge2\). Each approximating function is continuous and depends on finitely many coordinates.

In particular for the singleton profile \(a=(1,0,\ldots,0)\) the limit is characterized by the explicit brackets
\[
 \boxed{\quad
 \frac{V(a;J,K,4/\delta)}{1+4/(\delta K)}
 \ \le\ C_*\ \le\
 \frac{V(a;J,K,4/\delta)}{1-\delta}
                +\frac{4}{\delta(J+1)} .
 \quad}
 \tag{12}
\]
These are constructive approximations, not an evaluation near the draft's numerical estimate. To see that the bracket endpoints are themselves computable to any accuracy for rational parameters, approximate the controls in (5) by their time-cell averages on a mesh \(h=1/N\). The step \(y(t+h)-y(t)\) for either control is \(h\sum_e\Delta_e r_e(y(t))\bar u_e+O_{J,K}(h^2)\), with the same averaged control \(\bar u\) on that cell; this follows from the uniform Lipschitz and speed bounds. The mesh-point trajectory error is \(O_{J,K}(h)\) by discrete Gronwall. The linear-density coefficient \(r_e(y)\) varies by \(O_{J,K}(h)\) in each cell, and Jensen bounds the cost with the averaged control above by the old cost plus \(O_{J,K,B}(h)\), including terminal error. Quantizing the averaged values on a rational grid of mesh \(\eta\) perturbs trajectory and cost by \(O_{J,K,B}(\eta)\) via the same Lipschitz estimates. There are then finitely many controls to examine; their rational polynomial differential equations and cost integrals can be approximated with certified error by ordinary Euler steps on a sufficiently fine mesh (one may extend the Lipschitz field to a bounded neighborhood of \(D_J\)). Thus the approximation tolerance for \(V\), and then for \(C_*\), can be made arbitrarily small with explicit finite computations.

No equivalence to the once-per-edge combinatorial model or claimed solution of the conjectured infinite-dimensional PDE is used in this proof.
