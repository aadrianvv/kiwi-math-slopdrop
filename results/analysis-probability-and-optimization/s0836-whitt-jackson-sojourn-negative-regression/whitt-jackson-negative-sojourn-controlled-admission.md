# Negative successive-sojourn covariance with constant service rates and population-dependent admission

Proposed same-package companion, awaiting independent review.

[Whitt's Conjecture 1.1 (*Networks* 14 (1984), p.412)](https://www.columbia.edu/~ww2040/AmountOvertaking.pdf#page=2) asks for positive dependence of successive sojourns on a route of an open Jackson network and explicitly allows the external arrival rate to depend on the total population. The independently proved load-dependent-service counterexample uses ordinary Poisson external input. Here we keep all service rates constant instead, with one customer class, fixed Markov routing, one common entrance and exit, and actual overtaking. Neither argument treats the narrower simultaneous fixed-rate Poisson input and fixed-speed individual service class.

**Theorem.** There are three FCFS single servers, at rates \(1,1,\nu\), with \(\nu>0\). External admission is into node 1 at rate \(L>0\) when the total population is 0 or 1 and rate zero when it is 2. At node 1 a customer goes to node 2 with probability \(p\in(0,1)\) and otherwise straight to node 3; all node 2 completions enter node 3, from which all customers exit. For a stationary typical admission conditional on route \(1\to2\to3\), let \(S,W\) be its first two sojourns and \(D=1+L(1+p+\nu^{-1})\). Then
\[
                 \operatorname{Cov}(S,W)
                  =-p L^2/D^2<0.
\]
For example \(L=\nu=1,\ p=1/2\) gives \(-2/49\), with all service rates equal to one. The covariance stays negative if rate zero at total population \(\ge2\) is replaced by a sufficiently small strictly positive constant, so a hard bound on admitted population is unnecessary.

The standard stationary product-form identity in the next proof is not claimed to be new; see e.g. the state-dependent-admission formula and the conditional closed-network correspondence in [*Equilibrium Strategies for Overtaking-Free Queueing Networks under Partial Information* (2024), equations (3), (8)](https://doi.org/10.3390/math12192987). The moment calculation below is direct, and does not transfer a negative covariance from a closed network. Targeted searches did not locate the exact route-wise counterexample or formula in this open model.

## 1. Stationary typical admission

For a total-dependent entrance rate \(\beta(N)\), put \(c_0=1,\ c_{N+1}=\beta(N)c_N\). The count-state weight of \(n=(n_1,n_2,n_3)\) is
\[
          w(n)=c_N p^{n_2}\nu^{-n_3},\qquad N=n_1+n_2+n_3.
\]
Here is a direct balance check. Relative to \(w(n)\), incoming flux from a node 1 admission supplies \(\mathbf1_{n_1>0}\), using \(c_N=\beta(N-1)c_{N-1}\). Incoming internal routing to node 2 supplies \(\mathbf1_{n_2>0}\), since the weight ratio \(1/p\) cancels the factor \(p\). Internal routing to node 3 supplies \(\nu\mathbf1_{n_3>0}((1-p)+p)=\nu\mathbf1_{n_3>0}\), by summing the two origins. An incoming transition from a node 3 exit supplies \(\beta(N)\), since its weight ratio is \(\beta(N)/\nu\). These are exactly the total outgoing rates. At the hard boundary the last flux and \(\beta(2)\) are both zero. Normalization gives the stationary distribution whenever its weights are summable; bounded rates give nonexplosion.

At the hard cap the only pre-admission states have \(N\le1\). The Palm weights of a typical admitted customer are proportional to \(w(n)\beta(N)\), by integrating the admission intensity on each prestate against stationary time; PASTA for the actual admissions is not used. After removing the common factor \(L\), the weights for no incumbent or a single incumbent at nodes 1, 2, 3 are \(1,L,pL,L/\nu\). The tagged routing mark is independent, so conditioning on the tagged route leaves these weights unchanged.

## 2. Conditional moments

Future admissions cannot get ahead of the tag at node 1 by FCFS or at node 2, since they enter solely at node 1, can reach node 2 only from node 1, and cannot complete node 1 before the tag. All service rates are constant, so those later jobs are irrelevant to \(S,W\); neither node 3 nor the admission rate feeds back into the service clocks. At the admission epoch the service clocks have fresh future increments by memorylessness.

If no incumbent is at nodes 1 and 2, the moments \((\mathbb E S,\mathbb E W,\mathbb E[SW])\) conditional on that state are \((1,1,1)\). If the only incumbent is at node 2, the tag has \(S\sim\mathrm{Exp}(1)\), and \(W\) is its own independent exponential service plus \((E-S)_+\), with \(E\sim\mathrm{Exp}(1)\) independent. Since \(\mathbb E[(E-s)_+]=e^{-s}\), the moments are \((1,3/2,5/4)\).

If the incumbent is at node 1, write \(S=U+V\) for independent unit exponentials for its residual service and the tag's service. The incumbent goes to node 2 with probability \(p\), in which case it gets there \(V\) time units before the tag. Conditional on the mark, the tagged node 2 waiting is \((E-V)_+\) or zero, with \(E\) again independent, and the tag adds its independent service. Using \(\mathbb E e^{-V}=1/2\) and \(\mathbb E[V e^{-V}]=1/4\), the moments are
\[
                  (2,\ 1+p/2,\ 2+3p/4).
\]
Averaging with the admission weights gives \(\mathbb E S=1+L/D\), \(\mathbb E W=1+pL/D\), and \(\mathbb E[SW]=1+(1+p)L/D\). Subtracting the product proves the displayed covariance. Actual overtaking has positive probability, e.g. starting empty, an admitted customer routes through node 2 and has a long service there, while the next admission occurs while that customer is still present, bypasses node 2 and completes node 3 first. All the required bounded windows of arrival, route and service times have positive probability.

## 3. Strictly positive arrival rates at all populations

Let \(\beta(0)=\beta(1)=L\) as before, with \(\beta(N)=\varepsilon>0\) for \(N\ge2\). Then \(c_N=L^2\varepsilon^{N-2}\) for \(N\ge2\). For small \(\varepsilon\) these weights are summable; for total \(N\), there are \(\binom{N+2}{2}\) compositions and \(p^{n_2}\nu^{-n_3}\le K^N\), where \(K=\max(1,\nu^{-1})\). Under admission-Palm weighting the terms have an extra factor \(\varepsilon\) for \(N\ge2\); their mass weighted by \(1+N^2\) is \(O(\varepsilon)\) as \(\varepsilon\downarrow0\), by the same geometric bound and a finite positive normalization contribution from the empty state.

Given any such prestate, the tag requires at most \(N+1\) completions at each of nodes 1 and 2, since later admissions cannot precede it there. During each wait and service, that server remains nonempty until the tag completes. The two conditional second moments are bounded by those of a sum of \(N+1\) unit exponentials, hence by \((N+1)(N+2)\); the bound for node 2 uses the fresh rate-one clock after the tagged arrival at that node. Thus the contribution of \(N\ge2\) to \(\mathbb E S,\mathbb E W,\mathbb E[SW]\) tends to zero, the last by Cauchy–Schwarz. On \(N\le1\) the relative weights and conditional moments are unchanged. The covariance consequently tends to the strictly negative hard-cap value and is negative for sufficiently small positive \(\varepsilon\).
