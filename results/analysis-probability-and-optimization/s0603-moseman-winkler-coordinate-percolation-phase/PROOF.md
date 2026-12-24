# When sum-coordinate percolation jumps at its critical point

For \(d\ge2\), assign independent random variables \(X_{i,k}\in[0,1]\) to the levels \(k\) of each coordinate \(i\), identically distributed along each coordinate, but allowing different laws by coordinate. Open \(x\) when \(\sum_i X_{i,x_i}\le t\). We consider either the quadrant \(\mathbb Z_{\ge0}^d\) (nearest-neighbor, or oriented toward increasing coordinates), or the whole lattice \(\mathbb Z^d\) with nearest-neighbor paths. Suppose
\[
  \mathbb P(X_{i,0}\le s)\asymp s^{\alpha_i},\qquad
  \mathbb P(X_{i,0}>1-s)\asymp s^{\beta_i}\quad(s\downarrow0)
  \tag{1}
\]
with \(\alpha_i,\beta_i>0\). Write \(q_i=\beta_i/\alpha_i\), and \(q_{(1)}\le q_{(2)}\) for the two smallest ratios.

**Theorem.** The percolation threshold is \(t_c=1\). There is an infinite origin cluster with positive probability at \(t=1\) if and only if
\[
                             q_{(1)}q_{(2)}>1. \tag{2}
\]
In the positive case the quadrant even has an infinite oriented path from the origin with positive probability, increasing every coordinate without bound. In the nonpercolative case at \(t=1\), in the full lattice the origin cluster radius has a polynomial upper tail \(Cn^{-c}\) and the near-critical percolation probability satisfies \(\theta(1+\epsilon)\le C\epsilon^c\). Constants may depend on the input laws and \(d\). In particular uniform coordinate laws have no infinite critical cluster in every dimension, but e.g. independent \(\mathrm{Beta}(1,2)\) coordinate laws do have an infinite critical cluster with positive probability. If support widths are unequal, after subtracting their lower endpoints \(t_c\) is the smallest positive width, and at that threshold there is no percolation.

This continues [Moseman–Winkler 2008, §§2–4](https://math.dartmouth.edu/~pw/papers/lizz.pdf), who give the planar uniform formula and explicitly invite higher-dimensional or other versions, and [Moseman 2007, thesis §7.2](https://citeseerx.ist.psu.edu/document?doi=69d33a1ba586e16bdcbfff3e5125e27abeea8f2b&repid=rep1&type=pdf#page=121), which directly asks about replacing uniform coordinate variables by arbitrary common or axis-specific laws and handles affine rescaling of common-width uniforms. The planar deterministic record/frontier argument belongs to those sources, and the monotone path framework to [Brightwell–Winkler 2009, §8.5](https://doi.org/10.1137/07069078X). In particular uniform nonpercolation at \(t=1\) in higher dimension also follows from the earlier planar result and the projection observation below; it is not the novelty. The classification here is for two-sided endpoint power comparisons and is not an exact formula for \(\theta(t)\) for arbitrary distributions. No statement about the precise exponent of \(\theta(1+\epsilon)\) is claimed.

## 1. Barriers and reduction to a pair

For \(t<1\), each coordinate has closed hyperplanes on both sides at finite distances (where that coordinate's label is \(>t\)). At \(t>1\), a positive-probability event makes the sum of all but one coordinate of the origin at most \(t-1\); then the entire line in the remaining coordinate is open. If widths are unequal, take \(t\) to be the smallest width after centering at the lower endpoints. Some wider coordinate has hard walls at this threshold. On the finitely many levels of that coordinate between the walls, its minimum label is strictly positive by the endpoint assumption. Subtract this minimum from the budget: every other coordinate now has hard walls too. This proves the claimed width assertion, with the same argument giving strict subcritical and supercritical behavior.

At \(t=1\), an infinite cluster must be unbounded in every coordinate: a bounded coordinate restricts its label to a finite set with positive minimum, yielding hard walls in all remaining directions. Any open path projected to two coordinates stays open for the two-coordinate rule at the same \(t\), deleting its stationary projected steps. Thus if some pair \(i,j\) has no infinite cluster at \(1\), the \(d\)-dimensional origin cluster also cannot be infinite. We next show this happens whenever \(q_iq_j\le1\).

## 2. Two-coordinate exploration with uniform killing trials

Rename the pair \(1,2\). Choose \(r_1,r_2>0\) with
\[
                 \beta_1r_2\le\alpha_1r_1,\qquad
                 \beta_2r_1\le\alpha_2r_2 .
                 \tag{3}
\]
This is possible exactly when \(q_1q_2\le1\), by taking \(r_1/r_2\in[q_1,1/q_2]\).

Explore at \(t=1+\epsilon\), initially \(\epsilon=0\), starting by checking that the origin is open. Maintain an accepted coordinate interval in each axis, its minimum \(m_i\), and at most one known blocked mark at each adjacent end (one direction per axis in the quadrant; both in the full lattice). Accept a new front site on axis \(i\) when its coordinate mark is \(\le t-m_j\), \(j\ne i\). The minimum-vector site remains reachable from the origin: to test or accept a front, walk along that axis with the other coordinate held at its current minimum. All previously accepted levels are still open on this line since the other minimum has only decreased. If the new mark lowers the minimum, this path reaches the new minimum-vector. A known blocked front becomes acceptable if the other minimum decreases enough. Its mark, when accepted, cannot lower its own minimum: from its original block it was \(>t-m_j\ge m_i\) for the then-current values, and its own minimum only decreased. Accept such marks without reading a further fresh mark; this is done before the next test on that front. If all fronts are blocked, the entire external vertex boundary of the accepted box is closed. This is a genuine certificate of confinement of the unoriented cluster; it does not depend on completeness of the order used to test the fronts.

Write \(x_i=m_i^{1/r_i}\), \(z=\min(x_1,x_2)\). The endpoint bounds in (1), with new constants, hold for \(0<s\le1\) by monotonicity and the endpoint support. A stage is as follows. Pick the dominant axis \(i\) with \(x_i\ge x_j\).
On its fresh fronts in turn read through accepted marks until the first of
\[
 X_i\le x_j^{r_i}\quad\text{(a new scaled minimum at most \(z\))},\qquad
 X_i>1+\epsilon-m_j\quad\text{(a blocker)}.
 \tag{4}
\]
The two tests are disjoint since \(x_j^{r_i}\le m_i\le t-m_j\). Intermediate accepted marks can reduce \(m_i\) but not below \(x_j^{r_i}\), so they preserve dominance and cannot lower the global \(z\). They may open a known blocked front of the **other** axis, which does not change any minimum. If the first test succeeds, accept it and end the stage alive. If the front blocks, proceed to the other dominant front, if any. Their blockers cannot reopen while \(m_j\) is held fixed.

If the dominant fronts are all blocked, process the fresh fronts of the other axis, each time stopping on a fresh minimum of that axis (end stage alive) or a blocker. If all these fronts block, terminate. In this cleanup no minimum changes unless the stage ends alive, so all recorded blockers remain blocked until that end. There are at most four batches of successive fresh marks in a stage. With \(m_1,m_2\ge2\epsilon\) (automatic at \(\epsilon=0\)), the first-test probability in (4) is at most \(C x_j^{\alpha_i r_i}\), and the blocker probability is at least \(c x_j^{\beta_i r_j}\). By (3) the blocker has conditional probability at least a constant \(c_0>0\) of occurring first. In the cleanup the blocker probability for a front of axis \(j\) is at least \(c x_i^{\beta_j r_i}\), while its fresh-record probability is at most \(C x_j^{\alpha_jr_j}\); \(x_i\ge x_j\) and (3) give the same conditional lower bound. If a batch begins with \(m_1,m_2\ge2\epsilon\), neither can fall below \(2\epsilon\) before the terminal minimum-changing event: along the dominant scan the changing coordinate stays above \(x_j^{r_i}\), whenever that stronger bound is needed we work on \(z\ge(2\epsilon)^{1/\max(r_1,r_2)}\), and cleanup has no updates to previous minima except the terminal event. In particular every stage above this common \(z\)-cut has probability at least \(c_0^4\) to terminate in a closed box, conditional on its full past.

At \(\epsilon=0\) every batch is finite almost surely: its blocking probability is positive because the retained minima are positive. As the surviving stage count is dominated by a geometric tail, a closed box is found almost surely. This proves two-dimensional nonpercolation and hence the necessity of (2) in all dimensions.

## 3. Quantitative confinement in the nonpercolating phase

At most the terminal event of a surviving stage changes \(z\). If selecting a low event ends a batch, its mark has its ordinary law conditioned below the corresponding low threshold. That threshold is either \(z^{r_i}\) in (4), or the other axis's own minimum in cleanup, also \(z^{r_j}\). By the two-sided lower-end comparison in (1), for \(0<u<1\) the conditional probability of producing \(z'<uz\) is at most \(C u^\lambda\) with \(\lambda=\min_i\alpha_i r_i>0\). This estimate holds unconditionally given the stage's past, since the low event law is unaffected by hearing the earlier neutral draws or blockers on earlier fronts, and the alternative of no change can only help. Define \(z'=z\) on death. Integration yields
\[
     \mathbb E[(z'/z)^{-p}-1\mid\text{stage past}]
         \le C p/(\lambda-p),\qquad 0<p<\lambda .
\]
Choose \(p>0\) small so that this last bound is at most \(c_0^4/2\). With \(\kappa<1\) fixed it follows that
\[
 \mathbb E[1_{\{\text{stage survives}\}}(z')^{-p}\mid\text{past}]
                         \le \kappa z^{-p}. \tag{5}
\]
Initial \(z^{-p}\) has finite expectation by (1), even when multiplied by the indicator that the origin is open.

At criticality set \(H=\max(\beta_1r_2,\beta_2r_1)\). Each of the at most four batches in a stage ends with conditional probability at least \(c z^H\) per fresh draw: the blocker probability alone has this lower bound, even during intermediate decreases of the dominant minimum, which preserve the scaled dominance. Choose \(0<\gamma\le1\) with \(H\gamma\le p\). The conditional \(\gamma\)-moment of the number of draws in a stage is then at most \(C z^{-H\gamma}\le C z^{-p}\), using the geometric tail of the batch and subadditivity of the power \(\gamma\). Instantaneously accepted known fronts are already counted when first read. By (5) and subadditivity over stages, the total number of inspected marks has finite \(\gamma\)-moment. This bounds the radius of the two-axis cluster and gives \(O(n^{-\gamma})\) for exceeding \(n\).

For the \(d\)-dimensional radius, on the event that the bad pair’s projected radius is at most \(n^\delta\), all paths in the full cluster use axis 1 at levels at distance at most \(n^\delta\). Choose \(0<\eta<1/\max_i\beta_i\), then \(0<\delta<\eta\alpha_1\). The probability any of those fixed levels has a mark \(<n^{-\eta}\) is \(O(n^{\delta-\eta\alpha_1})\). Off this exception, the cluster is bounded by the first marks \(>1-n^{-\eta}\) in both directions along every other axis, and their absence within distance \(n\) has probability at most \(C\exp(-c n^{1-\eta\max_i\beta_i})\) by (1). These are unconditional probability bounds, so no independence from the projected event is asserted or needed. This proves the full-radius estimate.

At \(t=1+\epsilon\) stop the pair exploration if \(z<(2\epsilon)^{1/\max(r_1,r_2)}=:z_*\). Otherwise all minima are at least \(2\epsilon\) and (5) applies with the same constants. Summing the chance of crossing this level at a stage end, weighted with (5), bounds it by \(C z_*^p\), including the probability of starting below the cut. If it is not crossed, the pair becomes confined in a finite box whose axis-1 accepted levels all have labels at least \(2\epsilon\). In that event the original \(d\)-cluster projects into that box. Along every remaining axis hard walls now occur at marks \(>1-\epsilon\), since the axis-1 budget is \(\ge2\epsilon\); thus the full cluster is finite. (For \(d=2\) it was already confined.) This gives the claimed polynomial upper bound for \(\theta(1+\epsilon)\). Together with zero below \(1\), (2) identifies whether there is a jump; right continuity at \(1\) also follows directly by finite-radius cylinder continuity from above.

## 4. A multiscale surviving path when every pair is good

If \(q_{(1)}q_{(2)}>1\), there exist \(r_i>0\) satisfying \(\beta_i r_j>\alpha_i r_i\) whenever \(i\ne j\). If all \(q_i>1\), use \(r_i=1\). Otherwise the smallest is unique and the other ratios exceed one. Set their \(r_i=1\) and choose \(1/q_{(2)}<r_{\min}<q_{(1)}\) for the smallest-ratio axis. This verifies all inequalities.

Start on the positive-probability event that all origin labels are at most \(s_0^{r_i}\), for fixed sufficiently small \(s_0>0\). At scale \(s=s_0 2^{-k}\), hold the other coordinates fixed and advance along coordinate \(i\) until a fresh mark \(\le(s/2)^{r_i}\) or until a blocker \(>1-\sum_{j\ne i}s^{r_j}\), whichever comes first. Previously advanced coordinates only improved the available budget, so every accepted step prior to the blocker is genuinely open. Success resets the \(i\)-coordinate to the next scale and advances that coordinate at least one step. Do each of the \(d\) coordinates in succession and then halve \(s\). The conditional blocker-before-success probability for that scan is at most
\[
     C s^{\,\beta_i\min_{j\ne i}r_j-\alpha_i r_i}.
\]
The exponent is positive. These failure bounds are uniformly summable across scales and their sum can be made less than \(1/2\) by choosing \(s_0\) small; each scan completes in finite time almost surely. Given the starting event, all scans therefore succeed with positive probability by iterated conditioning. The resulting infinite oriented path advances every coordinate indefinitely. This completes the classification.
