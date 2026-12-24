# The low-tolerance knee of multiserver SRPT is distribution-free to first order

Research draft, 18 December 2026; independently checked within the project, not externally refereed. [Grosof (2019), printed p. 297, equation (1)](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0042#page=1) asks for the largest load at which mean \(M/G/k\)-SRPT response is within a factor \(1+\epsilon\) of mean service. We determine that knee asymptotically as \(\epsilon\downarrow0\) for each fixed \(k\), uniformly over **all** finite-mean service laws. This does not determine the finite-tolerance curve, including the paper's primary numerical regime \(\epsilon\in[0.1,1]\).

## 1. Statement

There are \(k\ge1\) identical unit-speed servers, a rate-\(\lambda\) Poisson input, and iid known service marks \(B\) with \(m=\mathbb EB\in(0,\infty)\). Take \(B>0\) without loss, since zero-work jobs can depart immediately; independent thinning leaves \(\lambda m\) and the relative excess mean unchanged. Jobs can be preempted and resumed without penalty, but no job uses more than one server. SRPT serves the \(k\) jobs of least remaining work, or all jobs if fewer. Fix a deterministic initial-arrival tie order. Write \(\alpha=\lambda m=k\rho\), \(Q=(N-k)_+\) and \(Z_\alpha\sim\mathrm{Pois}(\alpha)\). For \(0<\alpha<1\),
\[
 \frac{\mathbb E[(Z_\alpha-k)_+]}{\alpha}
 \ \le\ \frac{\mathbb E T^{\rm SRPT}-m}{m}
 \ \le\
 \frac{\alpha^k}{1-\alpha}
 \left[\frac1{(k+1)!}+(1-\alpha)^{-k}-(1-\alpha)\right].
 \tag{1}
\]
The lower bound also holds at every admissible load for any stationary policy (and is vacuous when its response mean is infinite). Thus uniformly over the service law, as \(\alpha\downarrow0\),
\[
 \frac{\mathbb E T^{\rm SRPT}-m}{m}
 =\frac{\alpha^k}{(k+1)!}+O_k(\alpha^{k+1}).
 \tag{2}
\]
In particular SRPT achieves the optimum to first order for **excess response**, rather than just the trivial ratio of total response times tending to one. Define \(\rho_H(\epsilon)\) as the supremum of loads for which \(\mathbb E T^{\rm SRPT}\le(1+\epsilon)m\), holding the service law and \(k\) fixed. Then
\[
 \rho_H(\epsilon)=\frac{((k+1)!\epsilon)^{1/k}}{k}
                  \bigl[1+O_k(\epsilon^{1/k})\bigr],
 \qquad \epsilon\downarrow0,
 \tag{3}
\]
again uniformly over the service law. No monotonicity assertion about the SRPT mean curve is needed.

## 2. Stationary comparison and the lower bound

Run the \(k\)-server system, one-server SRPT, one-server preempt-resume LCFS, and the infinite-server system on the same arrival times and marks. From a common empty time, pad each vector of remaining works with zeros for all completed jobs among those arrivals and sort increasingly. The \(k\)-server vector is coordinatewise no larger than the one-server SRPT vector. To see preservation between arrivals, proceed from one completion in either system to the next. The only coordinate that could decrease faster in the one-server vector is its first positive one. If its index is already zero in the \(k\)-server vector it cannot violate the order; if positive it is also the first positive coordinate in that vector, since the latter has at least as many initial zeros. Thus it is served there at the same speed. Other coordinates never decrease faster in the one-server vector. At the common arrival inserting the same mark in both sorted lists preserves coordinatewise order. Ties cause no issue: among a group of equal residuals, those served move down in the sorted list; one can equivalently start each no-arrival piece with those served first inside the group. With fixed tie ordering, selected residuals decrease and cannot newly overtake an unserved smaller residual before a completion or arrival.

For one-server SRPT compared with one-server LCFS, every sum of the \(j\) smallest padded works is no larger under SRPT. With no arrivals that sum evolves under SRPT as its initial value minus elapsed time, floored at zero. For an arbitrary one-server discipline such a sum can decrease by no more than elapsed time, as this is true of every \(j\)-subset. Upon inserting a common job of size \(b\), the new \(j\)-sum is the lesser of the old \(j\)-sum and \(b\) plus the old \((j-1)\)-sum (use \(+\infty\) for a missing \(j\)-sum). Taking zero sums gives the pathwise count comparisons
\[
 N^{\rm SRPT_k}\le N^{\rm SRPT_1}\le N^{\rm LCFS_1}.
 \tag{4}
\]

For \(\alpha<1\), the LCFS one-server queue has finite mean cycles, since its ordinary aggregate workload has negative drift. At each of its empty times all queues in (4) and the infinite-server queue are empty, so the coupled construction also works in the cycle-stationary law. For completeness, the LCFS count at stationarity has probabilities \((1-\alpha)\alpha^j,\ j\ge0\). In fact, in a busy cycle each job's immediate younger interruption groups form its children; conditionally on its mark \(b\) there are \(\mathrm{Pois}(\lambda b)\) immediate children. The waiting times to successive interruption triggers in its accumulated real-service clock are iid exponential by the strong Markov property after each younger group clears. Its children have fresh iid marks. Hence the expected number of depth-\((j-1)\) jobs is \(\alpha^{j-1}\), and their expected total real-service time, all at stack size \(j\), is \(m\alpha^{j-1}\). Divide by the mean idle-plus-busy cycle length \(1/\lambda+m/(1-\alpha)\) to get the stated probabilities. The geometric bound in (4) now controls all count moments independently of the service law.

For any policy with stationary finite mean response, no job can depart before its infinite-server completion, so \(N\ge Z_\alpha\) in the shared stationary marked-Poisson construction. Rate conservation of actual service gives mean busy-server count \(\lambda m\), since every arrival eventually receives its full mark. The number not in service is at least \((N-k)_+\), giving \(\mathbb E T-m\ge\lambda^{-1}\mathbb E[(Z_\alpha-k)_+]\) by stationary residence-time accounting. For work-conserving SRPT the number not in service is exactly \(Q\), so \(\lambda(\mathbb E T^{\rm SRPT}-m)=\mathbb E Q\).

## 3. A capped subset potential and a delay-area identity

At a fixed time let \(r_i\) be the SRPT residuals of its \(N\) present jobs. For \(R>0\), use the stationary potential
\[
 F_R(r)=\sum_{|A|=k+1}\min\{R,\min_{i\in A}r_i\}.
\]
An arrival of mark \(b\) increases it by
\(\sum_{|A|=k}\min\{R,b,\min_{i\in A}r_i\}\). Departures have no jump contribution since terms containing a departing job have already decreased to zero. Between events each subset touching a served job contains a minimum at a served job, by SRPT ordering. Its uncapped minimum decreases at unit rate, including if it is tied with an unserved minimum: the served minimum moves first. With the cap, count a decrease only after its minimum drops below \(R\); the instantaneous boundary convention is immaterial. In the uncapped limit the decreases count at least every subset consisting of all \(k\) served jobs and one waiting job. These are \(Q\) different subsets whenever \(N>k\), with both sides nonnegative otherwise. Integrability for fixed \(R\) and of the service decrease rates follows from (4), and the expected arrival jump is bounded by \(m\binom Nk\). Stationary balance for \(F_R\), then monotone convergence of its arrival and decrease rates as \(R\to\infty\), proves
\[
 \mathbb E Q\le\lambda\mathbb E G_k(r),
 \qquad
 G_k(r)=\sum_{|A|=k}\Phi(\min_{i\in A}r_i),\quad
 \Phi(x)=\mathbb E[\min(B,x)] .
 \tag{5}
\]
This step does not require integrability of the uncapped potential itself.

Pair each actual job with its infinite-server residual \(v_i=[B_i-(t-a_i)]_+\), where \(a_i\) was its arrival time. Then \(0\le v_i\le r_i\), and all infinite-server jobs not already finished are included in the actual population. Along each complete sample path of a job, the integrals of \(\Phi\) against actual service time and against its uninterrupted nominal service time both equal \(\int_0^{B_i}\Phi(x)\,dx\). Hence its time-integrated difference \(\int_{a_i}^\infty[\Phi(r_i(t))-\Phi(v_i(t))]\,dt\) is exactly its waiting-time integral of \(\Phi(r_i(t))\), at most \(m\) times its total waiting time. Both jobwise integrals are finite because \(B_i\) is finite and the job eventually departs. Transport to arrival points and use stationarity (all differences are nonnegative) to obtain
\[
 \mathbb E\sum_i[\Phi(r_i)-\Phi(v_i)]\le m\,\mathbb E Q .
 \tag{6}
\]

The residual count \(N_v(x)=\#\{i:v_i>x\}\) is Poisson of mean \(\lambda u(x)\), where \(u(x)=\mathbb E[(B-x)_+]\). Integrating \(\Phi'(x)=\mathbb P(B>x)\) almost everywhere and using Poisson factorial moments gives
\[
 \mathbb E G_k(v)
  =\frac{\lambda^k}{k!}\int_0^\infty\mathbb P(B>x)\,u(x)^k\,dx
  =\frac{m\,\alpha^k}{(k+1)!},
 \tag{7}
\]
since \(u(0)=m,\ u(\infty)=0,\ u'=-\mathbb P(B>x)\) almost everywhere. At \(N=k\) the single subset in \(G_k\) satisfies \(G_k(r)-G_k(v)\le\sum_i[\Phi(r_i)-\Phi(v_i)]\): it is the difference of minima of the paired coordinatewise ordered \(\Phi\)-values. At \(N<k\) the difference is zero. At \(N\ge k+1\) the crude bound \(G_k(r)\le m\binom Nk\) suffices. If \(Y\) has the geometric law in (4), the function \(\binom{n}{k}\mathbf1_{\{n\ge k+1\}}\) is increasing, and
\[
 \mathbb E\bigl[\tbinom Nk\mathbf1_{\{N\ge k+1\}}\bigr]
 \ \le\ \mathbb E\bigl[\tbinom Yk\mathbf1_{\{Y\ge k+1\}}\bigr]
 \ =\ \alpha^k[(1-\alpha)^{-k}-(1-\alpha)] .
 \tag{8}
\]
Combine (5)–(8) and move the term \(\lambda m\mathbb E Q=\alpha\mathbb E Q\) to the left. This proves the upper bound of (1); expansion at zero and the Poisson lower bound give (2).

Finally \(q(\alpha)=\mathbb E[(Z_\alpha-k)_+]/\alpha\) is strictly increasing: the derivative of its numerator is \(\mathbb P(Z_\alpha\ge k)\), and \(q'(\alpha)=k\mathbb P(Z_\alpha\ge k+1)/\alpha^2>0\). Thus for small \(\epsilon\) the universal lower bound excludes all loads outside a small neighborhood of zero, whether or not the SRPT mean curve is monotone. Squeezing the supremum between the inverses of the two estimates (1), which are \(\alpha^k/(k+1)!+O_k(\alpha^{k+1})\) at zero, yields (3).

## 4. Prior and limitations

For one server, the leading term already follows from the sharp upper bound in [Wierman–Harchol-Balter–Osogami (2005), Theorem 5.7](https://www.cs.cmu.edu/~harchol/Papers/Sigmetrics05b.pdf#page=7) and the elementary Poisson lower bound. The uniform small-load coefficient for \(k\ge2\) is the new part.

[Burman–Smith (1983)](https://www.jstor.org/stable/3689407) prove the classical light-traffic multiserver FCFS result (in particular their phase-type theorem with conditional delay given by a minimum of equilibrium excesses). That coefficient uses \(k\) equilibrium residuals without the newcomer-size cutoff; (7) is the priority gain that makes the SRPT coefficient insensitive. [Grosof–Scully–Harchol-Balter (2018)](https://arxiv.org/abs/1805.07686) give global SRPT upper bounds and heavy-traffic asymptotic optimality, not this leading-order excess at zero. [Wang–Grosof](https://arxiv.org/abs/2502.08804) develop finite-load lower bounds through relative workloads and variable-speed relaxations. [Grosof–Hurtado-Lange](https://arxiv.org/abs/2510.25963) give policies improving on multiserver SRPT at every strictly positive load in their scope; this is compatible with equality of the leading small-load excess. The [author's recent low-load project description](https://isaacg1.github.io/project-ideas/#scheduling-in-the-low-load-limit) discusses the first few interacting jobs and later questions of exact policy optimality. We claim the uniform first nonzero coefficient and its knee consequence only, not higher-order policy uniqueness or the finite-load optimum.
