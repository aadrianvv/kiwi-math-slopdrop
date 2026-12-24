# A first-four-moments counterexample to the Gupta–Osogami waiting-time conjecture

Proposed proof, not externally refereed. [Gupta–Osogami (2011), *On Markov–Krein characterization of the mean waiting time in \(M/G/K\) and other queueing systems*, Conjecture 1, Case 2(i), printed p. 345](https://doi.org/10.1007/s11134-011-9248-8) predict that for an even number of prescribed service moments, the lower principal representation with its atom at zero maximizes stationary mean \(M/G/K\) waiting. The [authors' technical report, §6](https://home.uchicago.edu/~guptav/papers/CMU-CS-11-109.pdf#page=28) gives the same conjecture (with mean sojourn time; the mean service is fixed). It fails already with two servers and the first four moments, for every sufficiently small strictly positive Poisson arrival rate. The case refuted is the identity for the upper bound, not the separate monotonicity claims or any of the paper's positive two- or three-moment light-traffic results. In particular the counterexample does not involve a limiting mass at infinity.

## 1. Exact moment-matched distributions

Let \(L=10385\) and let the two service distributions \(\mu,\nu\) have masses given by the following integer numerators over \(L\):
\[
 \begin{array}{c|rrrrrr}
 x&0&1&8&9&12&13\\ \hline
 L\mu\{x\}&385&0&5000&0&5000&0\\
 L\nu\{x\}&0&585&1139&5005&2270&1386 .
 \end{array}
\]
The signed measure \(\sigma=L(\nu-\mu)\) annihilates polynomials of degrees 0 through 4: its coefficients are a common positive multiple of the barycentric weights \(1/\prod_{j\ne i}(x_i-x_j)\) at the six displayed nodes. The coefficient of \(x^5\) in their interpolation formula proves the annihilation. For instance the common multiplier with these integer-spaced nodes is \(4^5\cdot32^{-1}\cdot135135=4324320\); all six integers can also be checked directly.

Let \(m\) be their common moment vector. The service law \(\mu\) is exactly the lower principal representation \(D^*(m)\) used in the conjecture. Indeed it has the left endpoint and two positive internal nodes, with all three weights positive, hence the lower index-\(5/2\) support on every interval \([0,B]\), \(B>13\). The moment vector is interior there: a supporting nonzero polynomial of degree at most 4, nonnegative on the interval, would have to vanish at \(0,8,12\), with multiplicities at least \(1,2,2\), an impossibility. One can independently recognize this representation by the nonnegative polynomial \(x(x-8)^2(x-12)^2\) of degree 5 on \([0,\infty)\). Among distributions with the common four moments, \(\mu\) uniquely minimizes the fifth moment, because it makes the integral of that nonnegative polynomial zero, whose equality forces the same three nodes and weights. There is no upper endpoint dependence in \(\mu\) as \(B\to\infty\). The competitor \(\nu\) gives no mass to zero, so is also admissible if the moment class is restricted to strictly positive service times.

## 2. Strictly larger light-traffic coefficient

For a service law \(\xi\), write \(H_\xi(t)=\mathbb E_\xi[(X-t)_+]\), and put \(J(\xi)=\int_0^\infty H_\xi(t)^2\,dt\). This is an unnormalized residual-survival integral (the mean cancels from the usual light-traffic coefficient). The exact difference is
\[
   J(\nu)-J(\mu)
      = \frac1L\int \phi_\mu(x)\,\sigma(dx)
          +\frac1{L^2}\int_0^\infty H_\sigma(t)^2\,dt,\qquad
   \phi_\mu(x)=2\int_0^x(x-t)H_\mu(t)\,dt .
\]
For a fixed service size \(y\ge0\),
\[
  2\int_0^x(x-t)(y-t)_+\,dt
     = yx^2-\frac{x^3}3+\frac{(x-y)_+^3}3 .
\]
Moment cancellation thus removes the polynomial terms in the first variation, including the term from the atom \(y=0\), leaving the two equal positive weights at \(y=8,12\). On the six nodes the signed sum of \((x-8)_+^3+(x-12)_+^3\) is exactly
\[
      5005-2730\cdot64+1386\cdot126=4921>0.
\]
Consequently \(J(\nu)-J(\mu)\ge5000\cdot4921/(3L^2)>0\). This is a quadratic-function calculation, not a simulation.

## 3. Turning the coefficient into a positive-load counterexample

Here is a bounded-service light-traffic comparison, so no phase-type approximation is needed for either finite support law. For \(k\ge1\) fixed, service times bounded by \(B\), and small \(\lambda>0\), couple the \(M/G/k\) system to its Poisson arrivals in an \(M/D/1\) queue with deterministic service duration \(B\) and in an \(M/G/\infty\) queue with the same actual job marks. For a tagged arrival at time zero, use the Poisson Palm description as the addition of an independent tagged point to the other two-sided arrivals; the comparison busy cluster is computed on those other arrivals alone. FCFS service start and completion times for each other arrival before zero in the actual system are at most its times in the dominant single server. For instance its single-server start is after all earlier jobs there have completed, so induction gives an available server no later in the actual system as well. No earlier job remains in either comparison once the dominant single server has emptied. The tagged waiting time is likewise bounded by the workload of that single server, and future arrivals do not affect its waiting.

Define a proxy that is the minimum infinite-server residual at zero when exactly \(k\) jobs are active there, and zero otherwise. If zero lies in a dominant busy period of at most \(k\) total arrivals, or in an idle interval, this proxy equals the actual tagged waiting: the arrivals in the busy period before the tag all started immediately in \(M/G/k\), so their nominal residuals are exactly the inactive/active test. If the dominant busy period has \(Z\ge k+1\) total arrivals, the absolute discrepancy is at most \(2BZ\), including the case of more than \(k\) infinite-server residuals. The expected contribution of these exceptional periods is at most \(2\lambda B^2\mathbb E[Z^2\mathbf1_{\{Z\ge k+1\}}]\), since busy periods start at rate at most \(\lambda\) and have length \(BZ\). Under the start law \(Z\) is total progeny with Poisson\((\lambda B)\) offspring, by the disjoint service intervals. Breadth-first exploration gives \(\mathbb P(Z\ge j)\le(e\lambda B)^{j-1}\), by Chernoff on the first \(j-1\) iid offspring counts, for \(\lambda B<1\). Thus the exceptional expected discrepancy is \(O_{B,k}(\lambda^{k+1})\).

In infinite-server stationarity the number of residuals is Poisson of mean \(\lambda m_1\), and conditional on that number the residuals are iid with survival \(H_\xi(t)/m_1\). Hence the proxy expectation is \(e^{-\lambda m_1}(\lambda^k/k!)\int_0^\infty H_\xi(t)^k\,dt\). Removing the common exponential factor changes this only by \(O_{B,k}(\lambda^{k+1})\). In particular for \(B=13,\ k=2\),
\[
    \mathbb EW_\nu(\lambda)-\mathbb EW_\mu(\lambda)
       =\tfrac12\lambda^2[J(\nu)-J(\mu)] + O(\lambda^3)>0
\]
for all sufficiently small \(\lambda>0\). This disproves the asserted upper principal-moment bound at positive load. It also disproves the suggested extension of their light-traffic principal-representation result from two and three moments to arbitrary numbers of moments.
