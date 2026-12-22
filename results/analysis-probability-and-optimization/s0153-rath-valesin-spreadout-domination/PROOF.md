# Both Bernoulli comparisons at the spread-out contact-process density fail

**Research draft, 19 December 2026.** [Ráth–Valesin (2022), Question 1.4(i)–(ii), p. 1811](https://pure.rug.nl/ws/portalfiles/portal/663834783/21_AIHP1214.pdf#page=5) ask whether the upper invariant law of the spread-out contact process lies, for every fixed total infection rate \(\lambda>1\) and sufficiently large range, between Bernoulli products of densities \(1-1/\lambda-\varepsilon\) and \(1-1/\lambda+\varepsilon\). **Both assertions are false.** The lower-domination obstruction works at every fixed \(\lambda>1\); the upper-domination obstruction applies when \(\lambda>1\) is sufficiently close to one. The two arguments use different rare configurations. This is a companion to the [nearest-neighbor near-critical upper-domination obstruction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/liggett-steif-no-vanishing-product-upper-domination.md), not a claim about the Bernoulli percolation threshold.

## 1. Convention and exact claims

On \(\mathbb Z^d\), \(d\ge1\), the rate of recovery is one and that of each arrow \(x\to y\) with \(\|x-y\|_\infty\le R\) is \(\lambda/M_R\), where \(M_R=(2R+1)^d\), exactly as in Ráth–Valesin equations (4) and (14). The self arrow has no effect; the sums of incoming and of outgoing arrow rates are in any case at most \(\lambda\). Write \(\mu_{\lambda,R}\) for the upper law, and \(p_\infty(\lambda)=1-1/\lambda\). Their equation (7), citing Bramson–Durrett–Swindle, gives \(\mu_{\lambda,R}(\eta(0)=1)\to p_\infty(\lambda)>0\) for each fixed \(\lambda>1\).

* **Against (i):** For every fixed \(\lambda>1\) and every \(R\),
\[
             \mu_{\lambda,R}\succeq\pi_\rho
          \quad\Longrightarrow\quad
             \rho\le\frac{\lambda-1}{\lambda+1}.                  \tag{1}
\]
As \(p_\infty(\lambda)-(\lambda-1)/(\lambda+1)=(\lambda-1)/[\lambda(\lambda+1)]>0\), pick any smaller positive \(\varepsilon\). The proposed comparison fails for every range, not just for a subsequence.
* **Against (ii):** There exists \(\kappa_d>0\) independent of \(\lambda>1\), such that for each fixed \(\lambda>1\), any \(\rho<\kappa_d\) fails to dominate \(\mu_{\lambda,R}\) for all sufficiently large \(R\) (depending on \(\lambda,\rho,d\)). In particular choose fixed \(\lambda>1\) close enough to one, and then \(\varepsilon>0\) with \(p_\infty(\lambda)+\varepsilon<\kappa_d\).

Neither bound identifies an exact optimal product comparison.

## 2. Lower product comparison: a void bound from a scalar population envelope

Fix \(\lambda>1\) and \(R\). In a finite cube \(B=\{0,\ldots,L-1\}^d\) with \(N=L^d\), suppress all external infection. At population \(k\), the total rate of new infections is bounded by both \(\lambda k\) (sum over occupied sources) and \(\lambda(N-k)\) (sum over vacant targets). The total recovery rate is \(k\). Hence its population from full occupancy is stochastically no larger, as a process, than the birth–death chain \(Y\) on \(\{0,\ldots,N\}\) started at \(N\) with rates
\[
 b_k=\lambda\min(k,N-k),\qquad d_k=k.
\]
At equality of counts, couple their \(k\) deaths simultaneously and share each actual birth, adding births to \(Y\) at the remaining nonnegative rate. At unequal counts unit jumps cannot reverse the order. The contact process proposal rates may depend on the entire current configuration; this joint jump construction preserves each prescribed marginal dynamics.

We claim that for each \(\epsilon>0\), for all large \(N\), this envelope hits zero within a deterministic \(T_N=O_{\epsilon,\lambda}(\log N)\) with probability at least
\[
 \exp[-N(A(\lambda)+\epsilon)],\qquad
 A(\lambda)=\int_0^{p_*}
       \log\!\left[\frac{\lambda\min(x,1-x)}x\right]\,dx
            =\log\frac{1+\lambda}{2},\qquad p_*=\frac{\lambda}{1+\lambda}.
                                                                  \tag{2}
\]
The integrand at zero is defined by continuity. To verify the last equality, set \(H(x)=-x\log x-(1-x)\log(1-x)\). Splitting at \(1/2\) gives \(A=p_*\log\lambda+H(p_*)-H(1/2)=\log(1+\lambda)-\log2\).

Here are finite-time details for the probability estimate. Choose \(0<\delta<\min(p_*-1/2,1-p_*)/4\) and integer levels \(k_+=\lceil(p_*+\delta)N\rceil\), \(k_-=\lfloor(p_*-\delta)N\rfloor\), and \(k_1=\lfloor(p_*-\delta/2)N\rfloor\).

1. Above \(k_+\), the original chain has drift \(b_k-k=-(1+\lambda)(k-p_*N)\le-(1+\lambda)\delta N\). Optional integration of the stopped mean shows the expected time to \(k_+\) is at most \(1/[(1+\lambda)\delta]\); thus it reaches this level within twice that time with probability at least \(1/2\).
2. Require the next \(k_+-k_-\le2\delta N+2\) jumps to be deaths, each with waiting time at most \(1/N\). Their conditional probabilities are bounded below by \(c_\lambda>0\), since the death fraction is at least \(1/(1+\lambda)\), the total rate is at least \(k\), and \(k\ge k_-\ge N/2\) for large \(N\). This stage costs at most \(\exp[O_\lambda(\delta N+1)]\) in inverse probability and takes bounded time.
3. Starting at \(k_-\), stop on hitting \(0\) or \(k_1\) and consider the comparison chain \(Z\) with swapped rates \(k\) up and \(b_k\) down at all interior states. There is \(\eta=\eta(\lambda,\delta)>0\) with \(b_k/k\ge1+\eta\) for \(0<k<k_1\). Then \((1+\eta)^{Z_t}\) stopped at the boundaries is a nonnegative supermartingale, and hitting \(k_1\) has probability at most \((1+\eta)^{k_--k_1}=o(1)\). For the killed count (take value zero at either boundary), its infinitesimal drift is at most \(-\eta\) times itself, so the probability of neither hit by \(t\) is at most \(N e^{-\eta t}\). In time \(3\eta^{-1}\log N\), the event \(E\) of hitting zero before \(k_1\) therefore has probability \(1-o(1)\) with swapped rates.

The original and swapped chains have identical holding-time rates on these stopped paths. Set \(\ell(k)=\log(b_k/k)\) for \(k>0\) where \(b_k>0\). A down step \(k\to k-1\) multiplies the original-to-swapped likelihood by \(e^{-\ell(k)}\); the reverse step multiplies it by \(e^{\ell(k-1)}\). On \(E\), each edge between \(k_-\) and 0 has one net downward crossing. Every extra up/down pair across the same edge contributes \(e^{\ell(k-1)-\ell(k)}\ge1\), by monotonicity of \(\ell\). The edge to zero has no up step. Thus the original probability of \(E\) is at least \(\Pr_Z(E)\exp[-\sum_{k=1}^{k_-}\ell(k)]\). The sum divided by \(N\) is a Riemann sum for the continuous logarithmic integrand in (2) up to \(p_*-\delta\); the integrand is nonnegative up to \(p_*\). Combining the stages gives (2) by taking \(\delta\) sufficiently small before taking \(N\) large.

Now start the full contact process in stationarity at time \(-T_N\). Suppress all incoming arrows from outside \(B\) for the entire interval to zero. This event is independent of the internal clocks, and its probability is \(\exp[-O_{\lambda,d}(R L^{d-1}T_N)]\), since only a boundary layer of width \(R\) can be entered. For fixed \(R\), this is \(\exp[-o(N)]\) as \(L\to\infty\). Inside the cube the initial state is below full occupancy; the confined process from full occupancy has extinct population by time zero with at least the probability (2). Therefore
\[
 \liminf_{L\to\infty} \mu_{\lambda,R}(\eta\equiv0\text{ on }B)^{1/L^d}
                                  \ge e^{-A(\lambda)}=\frac{2}{1+\lambda}.
\]
Under \(\mu_{\lambda,R}\succeq\pi_\rho\), the same decreasing-event probability is at most \((1-\rho)^{L^d}\). This proves (1); the large-cube limit is taken separately at each fixed \(R\).

## 3. Upper product comparison: full occupation of one interaction cube

Take \(D_R=\{0,\ldots,R-1\}^d\) and now \(N=R^d\). Every distinct pair of its vertices interacts at rate \(\lambda/M_R\), and \(N/M_R\ge3^{-d}\) for \(R\ge1\). Fix \(\lambda>1\). If at the start of a unit slot there are \(k\le N/4\) selected occupied vertices, keep those \(k\) free of recoveries during the slot, with probability \(e^{-k}\). For each unselected vertex require no recovery anywhere in the slot and at least one arrow from a selected vertex. Conditional on the selected set and on past slabs, these events are independent across targets and independent of the \(k\) selected recovery clocks. Their common probability is
\[
 a_k=e^{-1}(1-e^{-\lambda k/M_R}),
 \qquad c_d k/N\le a_k\le e^{-1}.
\]
The lower bound follows uniformly in \(\lambda\ge1\) by using \(\lambda=1\) and \(1-e^{-x}\ge(1-e^{-1})x\) on \(0\le x\le1\). The binomial number of successes on \(N-k\) targets is stochastically above binomial with parameter \(c_d k/N\). Choosing \(c_d\le1/2\), the probability to get at least \(k\) successes is at least the atom at \(k\) for the latter binomial, which is at least \(e^{-C_d k}\): use \(\binom{N-k}{k}\ge ((N-k)/k)^k\) and \((1-c_d k/N)^N\ge e^{-2c_d k}\). Every selected or successful site is occupied at the end of the slot, regardless of the initial occupations of the unselected sites.

Double the selected size in successive unit slots until \(k\ge N/4\), always selecting by a deterministic rule from the qualifying targets. The number of phases and the retained sizes are deterministic, and the per-stage exponential bound was conditional on the past, so the costs multiply. In the final unit slot keep all selected sites recovery-free, and require every remaining site to succeed. Its \(a_k\) is now at least \(e^{-1}(1-e^{-3^{-d}/4})>0\) even at \(\lambda=1\). This final cost is also only exponential in \(N\). As the selected sizes before the final slot sum to \(O(N)\), the whole construction has probability at least \(\exp(-C'_d N)\) from any one initial selected occupied site.

Start in stationarity with just the requirement that the anchor is initially occupied, whose probability is \(\theta_{\lambda,R}=\mu_{\lambda,R}(\eta(0)=1)\). The future graphical marks remain unconditioned. Therefore
\[
 \mu_{\lambda,R}(\eta\equiv1\text{ on }D_R)
                          \ge \theta_{\lambda,R} e^{-C'_d R^d}.
\]
This test event would have probability at most \(\rho^{R^d}\) under upper comparison by \(\pi_\rho\). Equation (7) of the original paper has \(\theta_{\lambda,R}\to1-1/\lambda>0\) at each fixed \(\lambda>1\), so any \(\rho<\kappa_d=e^{-C'_d}\) fails for all sufficiently large \(R\). This proves the claimed negative answer to (ii).

## 4. Priority and scope

Ráth–Valesin prove large-range convergence of the Bernoulli spatial percolation threshold for configurations sampled from this law; the comparisons in their Question 1.4 would have been a stronger route. They establish high-density domination for a *coarse-grained good-box field* (Theorem 3.3) and attribute the elementary microscopic upper comparison \(\mu_{\lambda,R}\preceq\pi_{\lambda/(1+\lambda)}\) to Bethuelsen (Remark 1.5, equation (11)). Neither statement is contradicted here. Our obstructions separate finite-dimensional mean-field behavior and percolation-threshold convergence from stochastic comparison on all sites simultaneously. Targeted searches under the literal question and both product comparison directions found no earlier same-scope solution.
