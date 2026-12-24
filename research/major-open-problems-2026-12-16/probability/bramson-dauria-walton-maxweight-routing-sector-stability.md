# A routing-sector criterion and arrival-oblivious linear weights for multihop MaxWeight

Proposed proof, not externally refereed. In the single-class switched network of [Bramson–D’Auria–Walton (2019 preprint; 2021 final), Theorems 2–4](https://arxiv.org/pdf/1909.10825v2#page=4), plain MaxWeight is known to be throughput optimal for equal-work tandem and pure-branching routes, whereas the general positive theorem uses weights equal to inverse actual traffic intensities. We give a sufficient matrix criterion for a fixed set of queue weights, including the semidefinite boundary, and provide one set of linear weights that works for every subcritical arrival vector without any arrival-rate information. This is a positive companion to the [proved §5.1 counterexamples](bramson-dauria-walton-fifo-and-collapsed-maxweight-transience.md), not a necessary condition or a complete characterization. Arrival-oblivious stabilizing policies such as BackPressure and the [ProportionalScheduler](https://doi.org/10.1007/s11134-015-9447-9) already exist; the policy here specifically uses only a fixed local scalar times each queue's own count in a linear schedule objective.

## 1. The criterion

Use the source's discrete-time single-class model with geometric service probabilities \(p_i>0\), independent iid finite-mean external batches, open nonnegative row-substochastic routing matrix \(P\) with spectral radius less than one, and a finite downward-closed schedule set \(S\). Let \(M=\operatorname{diag}(p_i)\), \(\lambda=(I-P^T)^{-1}a\) for external rate column \(a\), and \(\rho=M^{-1}\lambda\). Assume \(\rho\) is interior to the convex hull \(\mathcal C\) of the schedules. Fix a diagonal matrix \(D>0\) of local weights: the policy maximizes \((D Q)\cdot\sigma\) over \(S\). Put
\[
       A=D(I-P^T)M,\qquad E=(A+A^T)/2 .
\]
If \(E\succeq0\), this policy has a uniformly draining fluid model for every such arrival vector and is throughput optimal in the usual source sense (positive recurrence on the accessible irreducible class, or finite expected return to a finite set in the general countable Markov formulation). No matrix quantity depends on \(a\) or \(S\).

For the proof, put \(z=Dq\) for the fluid-scaled queue vector, \(\sigma\) for the fluid used-effort rate, and \(s=\sigma-\rho\). Then \(z'=-As\), and \(\sigma\) is a maximizer of \(z\cdot\sigma\) over \(\mathcal C\). This is the source's fluid argument for fixed weights, [§4.1 and Appendices A–B](https://arxiv.org/pdf/1909.10825v2#page=14); replacing the displayed weights \(1/\rho_i\) there by arbitrary positive fixed weights only changes the constant factors. In particular downward closure keeps truncated service feasible, and the lost schedule score in truncation is negligible on a fluid scaling since truncation occurs only where the queue coordinate is bounded by the schedule cap. Rate conservation gives the displayed equation, including on boundary faces. See also the fluid-to-stochastic justification below.

Consider the source's support-gap Lyapunov function with this choice of coordinates,
\[
       g(z)=\max_{\sigma\in\mathcal C}z\cdot(\sigma-\rho).
\]
There are constants \(0<d<C\) such that \(d|z|\le g(z)\le C|z|\) (interiority and boundedness). At almost every time with \(z\ne0\), \(g'=z'\cdot s=-s^T E s\). Indeed for any active maximizer the support inequality gives the lower derivative bound from the right and the upper derivative bound from the left, hence equality when both derivatives exist. Also \(z\cdot s=g(z)\), so \(|s|\ge d\) at every such time. For positive definite \(E\), this gives immediate strict uniform decrease.

To include the semidefinite boundary, let \(\Pi\) be the orthogonal projection onto \(\ker E\). Off-diagonal entries of \(A\) are nonpositive. Thus both \(A\) and \(E\) split into the components of the undirected graph of the nonzero off-diagonal entries of \(E\). In a component where \(E\) has a kernel, that kernel is one-dimensional with a strictly positive generator by Perron–Frobenius applied to \(cI-E\) for large \(c\); singletons obey the same assertion. The component supports are disjoint. This proves both that \(\Pi\) is entrywise nonnegative and that \(\Pi A\Pi=0\): in each singular component the compressed scalar equals the quadratic form of \(E\), which is zero there. Also \(A^{-1}=M^{-1}(I-P^T)^{-1}D^{-1}\) is entrywise nonnegative.

Use the quadratic correction \(L(z)=\langle\Pi z,A^{-1}z\rangle\ge0\) for \(z\ge0\), with \(L(z)=O(|z|^2)\). Writing \(t=(I-\Pi)s\), its derivative along the fluid path is
\[
 L'=-\langle\Pi A t,A^{-1}z\rangle-\langle\Pi z,s\rangle
      \le -g(z)+C_1 |z|\,|t|.
\]
The matrix \(E\) has a strictly positive spectral gap \(c_1\) on the orthogonal complement of its kernel. For small fixed \(\eta>0\), \(V(z)=g(z)+\eta L(z)/g(z)\) off zero, and \(V(0)=0\), is comparable to \(|z|\). It is locally Lipschitz on the orthant: its derivative estimates away from zero are bounded uniformly using the \(d|z|\) bound; at zero use homogeneity and continuity. At almost every nonzero point,
\[
 V'=(1-\eta L/g^2)g'+\eta L'/g
      \le -\tfrac12 c_1|t|^2-\eta+\eta(C_1/d)|t|
      \le-\eta/2
\]
if \(\eta\) is small enough, by a square completion and the bounded ratio \(L/g^2\). Here \(E\ne0\), since \(A\) from open routing has positive diagonal, so the stated complement and gap are nonvacuous. This gives a uniform linear drainage time; continuity and the same bound on each nonzero excursion rule out any rebound.

For completeness, passing to the queueing chain needs no lattice regularity of the routing. Service clocks, routing and external arrival clocks obey the uniform law of large numbers, and the capped-schedule error and closed fixed-weight maximization give the stated fluid equations on every limit, exactly as in the source. Uniform drainage from unit norm implies convergence to zero of the rescaled size at a common finite horizon, uniformly over all diverging starting states by compactness. Its expectations converge as well: the total count is at most the initial count plus external arrivals, whose fluid rescalings over a finite horizon are uniformly integrable at finite mean. Thus at times of order the initial size, the expected new size is at most half the old size outside some finite set. The variable-step Foster argument in [BDW Proposition 2 and Appendix B](https://arxiv.org/pdf/1909.10825v2#page=24) proves the asserted positive recurrence. This step is valid for the fixed unweighted or weighted Markov policy and any fixed or state-based randomized tie choice.

## 2. An explicit family of weights, and scope of unweighted stability

Take any \(v>0\) such that \((I-P^T)v=b\ge0\); for example \(v=(I-P^T)^{-1}\mathbf1\), corresponding only to known routing and a dummy unit input at each queue. Then
\[
             D=\operatorname{diag}(p_i/v_i)
\]
is a universal choice for this \(P\) and service-rate vector, independent of the actual \(a\) and of \(S\). To verify the strict criterion, write \(B=I-P^T\) and \(J=\operatorname{diag}(1/v_i)\). The symmetric matrix \(T=JB+B^T J\) has nonpositive off-diagonal entries, and
\[
          T v=Jb+(I-P)\mathbf1\ge0 .
\]
There is a positive component of this vector in every undirected block, since every block has an exit under open row-substochastic routing. Congruencing \(T\) by \(\operatorname{diag}(v)\) gives a symmetric weakly diagonally dominant \(Z\)-matrix with some strictly positive row sums per block. Its quadratic form is the sum of those nonnegative row sums times coordinate squares and the nonnegative edge weights times squared coordinate differences, so it is positive definite. Finally \(A=M J B M\), hence \(A+A^T=M T M\succ0\). Choosing \(v=\lambda\) recovers the source's formula when \(\lambda_i>0\), but choosing the dummy rates requires no information about actual arrivals.

For the unweighted policy the criterion is equivalently that the largest eigenvalue of
\[
 \tfrac12\big(M^{1/2}P M^{-1/2}+M^{-1/2}P^T M^{1/2}\big)
\]
be at most 1. With identical service probabilities it includes arbitrary open doubly substochastic routing (not necessarily acyclic), as well as many routers with merges and column sums exceeding one. For example let queues 1 and 2 route with probability one to queue 3, which exits, with \(p_1=p_2=1,\ p_3=1/2\). The displayed matrix has norm 1 and the sector has a genuine nonzero kernel; thus the boundary proof gives throughput optimality of unweighted MaxWeight for arbitrary schedules at unequal mean service times in this merging topology. The condition is not necessary for each particular schedule set: routing from five equal-work queues into one exiting queue violates the matrix bound, but if each queue has a dedicated simultaneously usable server then MaxWeight serves all nonempty queues and the ordinary subcritical network is stable.
