# The critical range and trajectory crossover for unbounded branching random walks

This is a robustness extension of [the bounded-family solution](aldous-bandyopadhyay-branching-random-walk-critical-range-and-passage-scaling.md) to Aldous–Bandyopadhyay [Open Problem 30(b)](https://www.stat.berkeley.edu/~aldous/Papers/me107.pdf#page=26) and its [trajectory companion](aldous-bandyopadhyay-branching-random-walk-conditioned-trajectory-and-excess.md). The [primary model, §4.2](https://www.stat.berkeley.edu/~aldous/Papers/me107.pdf#page=21), allows arbitrary sibling dependence and even infinitely many offspring. Here neither offspring counts nor displacements need be bounded, and the moment need not be quadratic. The earlier fixed-law sharp tails and nonboundary extremal marks of Madaule and Chen–de Raphélis–Ma remain prior as cited in the bounded notes. This theorem concerns uniformity in families coalescing at the spatial critical tilt; it does not assert that the moment or root hypotheses can be dropped.

## 1. Assumptions and conclusion

Replace bounded multisets in the base theorem by locally finite random point measures \(\mathcal L_\delta=\sum_i\delta_{\xi_i}\) on \(\mathbb R\), possibly with countably infinitely many points, converging in law in the vague topology to \(\mathcal L_0\). Offspring point measures are independently sampled at each vertex. Keep the critical, subcritical/right-root, and nonarithmetic or common-lattice hypotheses of the base theorem. Instead of boundedness impose, for some \(\epsilon\in(0,u_0)\), \(\kappa\in(0,1]\),
\[
 \sup_{\delta\ \mathrm{small}}\ \mathbb E W_\delta^{1+\kappa}<\infty,\qquad
 W_\delta=\sum_i\big(e^{(u_0-\epsilon)\xi_i}+e^{(u_0+\epsilon)\xi_i}\big).          \tag{1}
\]
The supremum includes \(\delta=0\). The nonarithmetic or lattice condition is exactly on the *critical strict descending ladder heights* as before. All conclusions of both bounded-family notes then hold, with \(c_0\in(0,1]\) the critical range constant for this law. In particular with the same definitions of \(t_{\delta,\lambda}\), \(\ell_\delta\), \(R_\delta\), and earliest \(T_{\delta,x}\), the exact unrestricted joint relative limit remains
\[
 e^{t_{\delta,\lambda}x}\mathbb E[e^{-\lambda T_{\delta,x}};\ R_\delta>x]\longrightarrow c_0
 \quad(x\to\infty,\ (\delta,\lambda)\to(0,0)).
\]
When \(x^2\ell_\delta\to r<\infty\), the conditional earliest path and time limit is Brownian motion of variance parameter \(\sigma^2=m''_0(u_0)\), with drift \(\sigma\sqrt{2r}\), stopped upon reaching \(1\), jointly independent of a range excess of law \(\operatorname{Exp}(u_0)\) or its strict geometric lattice version. The square-root range crossover and the explicit time Laplace transform thus remain unchanged.

From (1), the mean intensity transforms and all their derivatives converge locally uniformly on \((u_0-\epsilon,u_0+\epsilon)\). Indeed, on a compact inner interval the omitted contribution from \(|\xi|>A\) to each derivative is at most \(C e^{-c A}\mathbb E W_\delta\). With a continuous compact cutoff, vague convergence and uniform integrability (from \(1+\kappa>1\)) give expectation convergence; the same bounds one derivative higher give equicontinuity. In particular the root expansion in the base theorem is unchanged, and the tilted displacement laws used there converge weakly and have uniformly bounded \(\mathbb E e^{b|\xi|}\) for some \(b>0\). The point measures have finitely many points above any fixed level almost surely, by finiteness of \(W_\delta\); their children and all finite-depth paths are countable. The first-line hit count is finite a.s. by the same nonnegative first moment as before, allowing arbitrary deterministic ordering among earliest hits.

## 2. Robust potential, undershoots, and nonlinear renewal

Use \(t=t_{\delta,\lambda}\), \(t_\delta=t_{\delta,0}\), the tilted walk \(Y_n=x-\sum_{i\le n}\xi_i\), and \(\tau_L=\inf\{n:Y_n<L\}\). It hits below \(L\) almost surely for \(x\ge L\), by negative drift or critical centered oscillation. The first-line identity in the base proof follows for countably many offspring by nonnegative summation without changes: its expected discount sum is \(e^{-tx}\mathbb E_x e^{tY_{\tau_0}}\le e^{-tx}\). Thus the normalized \(V_{\delta,\lambda}(x)=e^{tx}\mathbb E[e^{-\lambda T_{\delta,x}};T_{\delta,x}<\infty]\) stays in \([0,1]\) (also below zero). The child max recursion is unchanged; \(\sup\) can be used, with the maximum attained when positive because finite-time first-line counts are finite.

Take \(\eta>0\) smaller than \(b/2\) and \(\kappa u_0/2\). At the critical tilt, \(\mathbb E e^{\eta\xi}-1>0\) by strict Jensen, hence this quantity is uniformly positive for nearby tilts. Choose \(C_0\) sufficiently large that \(\sup\mathbb E[e^{\eta\xi};\xi>C_0]\) is less than half that lower bound. On the whole real line, use
\[
 w_L(y)=(1-e^{-\eta(y-L+C_0)})_+.
\]
At \(y\ge L\) the drift before clipping is \(e^{-\eta(y-L+C_0)}(\mathbb E e^{\eta\xi}-1)\). Clipping raises only the negative values after jumps with \(\xi>y-L+C_0\), reducing the drift by at most \(e^{-\eta(y-L+C_0)}\mathbb E[e^{\eta\xi};\xi>C_0]\). The drift therefore remains at least \(c e^{-\eta(y-L)}\) uniformly. Telescoping until \(\tau_L\) gives the same uniform Green bound \(\mathbb E_x\sum_{j<\tau_L}e^{-\eta(Y_j-L)}\le C\). In addition, for \(A\ge0\), charging an undershoot larger than \(A\) to its unique exit step and using the tilted exponential tail gives
\[
 \Pr_x(Y_{\tau_L}<L-A)
 \le C e^{-b A}\mathbb E_x\sum_{j<\tau_L}e^{-b(Y_j-L)}
 \le C' e^{-b A}.                                                \tag{2}
\]
The constants are independent of \(x\ge L\), \(L\), and the nearby tilt. In particular the critical strict descending ladder height, obtained at \(x=L=0\), is integrable; no a priori renewal-limit uniformity in the parameter is needed.

For the normalized recursion, conditional on child displacements let \(Q_i\) be the child discounted hit variable at threshold \(x-\xi_i\), zero without a hit. For any nonnegative realization,
\[
 \sum_iQ_i-\sup_iQ_i\le \sum_iQ_i\,\mathbf1_{\{\exists j\ne i:Q_j>0\}} .
\]
This holds also for countably many children by monotone approximation; the linear sum is integrable from the tilted first moment and (1). The conditional independence of child subtrees bounds the difference in expectation by
\[
 \left(\sum_i H_{\delta,\lambda}(x-\xi_i)\right)
 \min\!\left(1,\sum_j H_{\delta,0}(x-\xi_j)\right)
 \le e^{-tx-\kappa t_\delta x} W_\delta^{1+\kappa},
\]
using \(\min(1,s)\le s^\kappa\) and the upper tail bound also at negative thresholds. Thus the normalized defect is between zero and \(C e^{-\kappa t_\delta x}\), still summable along the stopped Green bound and yielding precisely (6) of the base theorem (with smaller fixed exponent \(\eta\)).

## 3. Positivity, convergence on bounded windows, and uniform transfer

For the critical count \(Z_x\) of first hits on genealogical lines, (2) at \(L=0\) and the first-line identity give \(\mathbb E Z_x\ge c e^{-u_0x}\), by restricting the undershoot to a large fixed bound. For its \(1+\kappa\) moment, distinguish one hit \(w\). Every other hit shares its path until a unique split at a proper ancestor of \(w\). By subadditivity of the power \(\kappa\), after summing over distinguished hits the contribution beyond \(\mathbb E Z_x\) to \(\mathbb E Z_x^{1+\kappa}\) is at most the sum, over all eligible ancestors \(v\), of
\[
 \sum_i \mathbb E\!\left[ Z_i\Big(\sum_{j\ne i}Z_j\Big)^\kappa
                             \,\middle|\, \mathcal L_\delta(v),\,Y_v=y\right],       \tag{3}
\]
where \(Z_i\) counts first hits in child branch \(i\), including that child if it already crosses. This is applied at \(\delta=0\); eligibility is no previous crossing and \(y\ge0\). Given the child displacements, Jensen and independence bound (3) by \((\sum_i\mathbb E[Z_i\mid\mathcal L_0(v),Y_v=y])^{1+\kappa}\), which is at most \(e^{-(1+\kappa)u_0 y}W_0(v)^{1+\kappa}\). Averaging the offspring law and tilting the eligible ancestor path bounds the total by \(C e^{-u_0x}\mathbb E_x\sum_{j<\tau_0} e^{-\kappa u_0Y_j}\le C'e^{-u_0x}\). Hölder therefore gives \(\Pr(Z_x>0)\ge c'e^{-u_0x}\).

For continuity on a fixed threshold \(y>0\), the base proof's upper bound on hits after generation \(n\) remains valid. To pass to the limit for hits by \(n\), first truncate offspring steps to \([-A,A]\) for a choice of \(A\) with no critical atoms at the endpoints. The truncated point measures are finite and converge in law as finite multisets: the endpoint boundary has zero critical mass a.s., and the mass and ordered points of a bounded compact restriction then converge. The support of the mean intensity has at most countably many atoms on each compact interval, so \(A\to\infty\) can be taken along such endpoints. Finite-generation maxima of the truncated model converge weakly; one can couple the finite-count laws at all countably many vertex addresses so each fixed depth uses only eventually identical child counts and converging positions. The event that a first hit by \(n\) is lost to truncation is bounded by the expected number of hits by \(n\) on first lines containing a step \(|\xi|>A\). The path tilt bounds it by \(e^{-t_\delta y} Cn e^{-bA}\), uniformly. This gives fixed-threshold convergence of \(H_{\delta,\lambda}\) at critical continuity points (or the common lattice), following the same open/closed event bounds and the finite-horizon discount sandwich as before.

At criticality the usual renewal excess theorem applies to the now possibly unbounded ladder height because of (2). The excess limit is absolutely continuous in the nonarithmetic case; on the common lattice, convergence on its countable support implies convergence of all bounded expectations by tightness. This and the stopped equation give the same existence and positivity of \(c_0\). For the family uniform transfer, fix large \(L\); outside the window \([L/2,L]\), the exit probability is at most \(Ce^{-bL/2}\) by (2). On this window the finite continuity mesh (or finite lattice list) and monotone interpolation of \(H_{\delta,\lambda}\) give the same convergence to within an error vanishing as \(L\to\infty\). This proves the claimed unrestricted uniform relative equivalent, then the square-root formulas by the same Taylor expansion.

## 4. Robust marked-entrance proof

Mark the same entrances and offsets as in the trajectory note. Its exact first moment (1) is unchanged. For mark multiplicity \(K\) at offset zero, distinguish an entrance and use \(\mathbf1_{\{K>1\}}\le(K-1)^\kappa\), then charge other entrances to their last common ancestor with the distinguished one and subadditivity as in (3). Conditional on the ancestor displacements, the sum of expected marked branch counts is at most \(e^{-t_\delta y} W_\delta(v)\) at gap \(y\ge L\): this uses the same marked first-moment formula if a child has not yet entered, and the one-site tail bound if it has. Jensen and independence in (3) now give
\[
 \mathbb E[K\mathbf1_{\{K>1\}}]\le C e^{-t_\delta x}
 \mathbb E_x^{\delta,0}\sum_{j<\tau_L}e^{-\kappa t_\delta Y_j}
 \le C'e^{-t_\delta x-\eta L}.                                    \tag{4}
\]
This controls both the selected test and the marked sum on the multiple-entrance event even without a second moment.

The base late-first-line bound after one entrance still applies at \(0\le y<L\); if \(y<0\) that entrance is itself a hit above \(x\). For a successful suffix of at most \(M\) generations, an excursion farther than \(D\) in displacement from its entrance requires at least one step of absolute size \(>D/M\). The expected number of such first hits from a child subtree starting at gap \(y\ge0\) is at most \(e^{-t_\delta y} C M e^{-bD/M}\) by the same path tilt and union bound; averaging the entrance removes the factor \(e^{-t_\delta y}\) exactly as in the trajectory note. For fixed \(L\), take \(M\) large by the late-hit bound and then \(D\) large by this bound. This proves negligibility in the normalized path metric and time. The tilted triangular-array invariance principle follows from the uniform exponential moment (in particular Lindeberg), with the same drift and variance. Finally replace \([L-B,L]\) in the marked formula by \([L/2,L]\), losing only (2); fixed \(z\) does not affect that bound. The original stopped-path and excess proof then applies, giving the joint limit and independence.

For an example outside the bounded and square-moment classes, let \(0<\kappa<1\), pick \(q\in(1+\kappa,2)\), and let \(N\ge1\) have probabilities proportional to \(n^{-1-q}\). Give those \(N\) children independent \(\pm1\) displacements, with probability \(p\) of \(+1\), and optionally add one child at every integer \(-j\), \(j\ge2\). The moment in (1) is finite for \(u_0>\epsilon>0\) and \(\mathbb E N^2=\infty\), with infinitely many offspring and unbounded negative steps in the optional case. The minimum of \(m_p(u)\) over \(u>0\) crosses \(1\) strictly as \(p\) increases: it is below \(1\) for small positive \(p\) (first choose a large fixed \(u\) at \(p=0\)), above \(1\) at \(p=1/2\), and near a crossing the minimizer is interior and the minimum strictly increasing by \(m_p(u)\)'s strictly positive derivative in \(p\) for \(u>0\). The critical lattice ladder span is \(1\) since the tilted walk has a step \(-1\) with positive probability. The hypotheses thus include a family with both infinitely many offspring and no square moment of the exponential offspring mass.
