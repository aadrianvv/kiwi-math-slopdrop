# Exact onset for coordinate-sum percolation with unequal support widths

Use the [sum-coordinate model and conventions of the companion](moseman-winkler-coordinate-percolation-critical-phase.md). After subtracting the lower endpoints and scaling by the smallest support width, suppose the first \(m\) coordinates have support width 1 and the \(d-m\ge1\) remaining widths are strictly larger than 1. Variables on each axis are independent and identically distributed, axes are independent, and the endpoints are essential. For each wider axis \(i>m\) assume its lower distribution \(F_i\) is regularly varying at zero with index \(\alpha_i>0\), i.e. \(F_i(su)/F_i(s)\to u^{\alpha_i}\) for each \(u>0\). No density or absence-of-interior-atoms assumption is needed. Write \(\theta_m\) for the corresponding percolation probability in the \(m\)-coordinate shortest subsystem (if \(m=1\), its value at threshold 1 is one).

In the quadrant or the full lattice, and also for oriented quadrant paths,
\[
 c\Big(\prod_{i>m}F_i(\epsilon)\Big)\theta_m(1+\epsilon/2)
  \ \le\ \theta_d(1+\epsilon)
  \ \le\ C\Big(\prod_{i>m}F_i(\epsilon)\Big)\theta_m(1+\epsilon).
 \tag{1}
\]
Thus whenever the shortest subsystem has a power exponent at its own onset, the corresponding log exponent for the full system increases by \(\sum_{i>m}\alpha_i\). For example with two independent uniform shortest laws the added contribution is to \((3-\sqrt5)/2\), from [Moseman–Winkler 2008, Corollary 3.2](https://math.dartmouth.edu/~pw/papers/lizz.pdf#page=4).

There is an exact equivalent whenever the shortest subsystem percolates already at 1. Let \(\mathbf j=(j_{m+1},\ldots,j_d)\) range over the wider-coordinate index vectors (nonnegative integers or integers, according to the domain). In the **defect model** for this tuple, set \(X_{i,j_i}=0\) for each wider axis and leave all other variables independent with their original laws. Let \(A_{\mathbf j}\) be the event in this model at \(t=1\) that the origin cluster is infinite and meets the affine subspace with wider coordinates \(\mathbf j\). Then
\[
 \lim_{\epsilon\downarrow0}\frac{\theta_d(1+\epsilon)}{\prod_{i>m}F_i(\epsilon)}
     =
 \frac{\prod_{i>m}\Gamma(1+\alpha_i)}
      {\Gamma(1+\sum_{i>m}\alpha_i)}
        \sum_{\mathbf j}\mathbb P(A_{\mathbf j}). \tag{2}
\]
The right side is finite, is positive exactly when \(\theta_m(1)>0\), and gives the amplitude in particular for **a single shortest coordinate** irrespective of its law. When \(\theta_m(1)=0\), (1) determines the exponent from the shortest subsystem if that exponent exists; (2) then only asserts a vanishing normalized limit at the displayed order.

The common-width affine rescaling in [Moseman’s 2007 thesis, §7.2](https://citeseerx.ist.psu.edu/document?doi=69d33a1ba586e16bdcbfff3e5125e27abeea8f2b&repid=rep1&type=pdf#page=121) and the uniform planar threshold formula do not analyze unequal support widths or this defect amplitude. This is a separate continuation of the same model, not an exact formula for all thresholds.

## 1. Confinement and the exponent sandwich

For each wider coordinate \(i\), let \(J_i(t)\) be the interval of levels containing zero between the first fixed-axis barriers \(X_{i,k}>t\), excluding them; if the zero level itself is a barrier set \(J_i(t)=\varnothing\). On the quadrant only the right barrier is needed. All wider coordinates of any root-connected vertex lie in these intervals. Given \(t=1+\epsilon\), write \(W=\sum_{i>m}\min_{k\in J_i(t)}X_{i,k}\), with \(W=\infty\) for an empty interval. If \(W>\epsilon\), shortest coordinates all have hard barriers at their values \(>1+\epsilon-W<1\), so the entire origin cluster is bounded. If \(W\le\epsilon\), projection to the shortest axes stays open at threshold \(1+\epsilon\) and must be unbounded for the full cluster to be infinite. Independence gives \(\theta_d(1+\epsilon)\le\mathbb P(W\le\epsilon)\theta_m(1+\epsilon)\).

Fix \(\epsilon_0>0\) so small that every wider axis has \(p_i:=\mathbb P(X_{i,0}\le1+\epsilon_0)<1\). Let \(N_i\) count marks \(\le\epsilon\) in \(J_i(1+\epsilon)\). For any fixed \(\ell\ge1\),
\[
             \mathbb E[(N_i)_\ell]\le C_{\ell,i}F_i(\epsilon)^\ell.
             \tag{3}
\]
For \(\ell\) distinct specified indices to be such marks, their interval hull together with index zero has no barriers. The \(\ell\) selected marks cost \(F_i(\epsilon)^\ell\); the remaining indices in this hull cost at most \(p_i\) each. Sum the geometric tail over all possible hulls and positions of the \(\ell\) marks. In particular \(\mathbb P(W\le\epsilon)\le\prod_{i>m}\mathbb P(N_i\ge1)\le C\prod_{i>m}F_i(\epsilon)\). In the other direction, if the origin’s wider marks sum to at most \(\epsilon/2\), a percolating path in its shortest-coordinate subspace at \(1+\epsilon/2\) is genuinely open in the full model. That starting event has probability at least \(c\prod_{i>m}F_i(\epsilon)\) by regular variation, and is independent of the shortest model. This proves (1).

## 2. A unique rare slice and its critical defect model

Fix \(t=1+\epsilon\). On the event of percolation, \(N_i\ge1\) for every wider axis. Except with probability \(o(\prod F_i(\epsilon))\) we may assume that there is exactly one such small mark in each interval: (3), independence between axes, and \(F_i(\epsilon)\to0\) show this, including when one weights the exceptional event by \(\prod_i N_i\). For example \(\mathbb E[N_i1_{N_i\ge2}]\le\mathbb E[(N_i)_2]\), and use a union bound over the exceptional axis times first moments on the others. Let \(\mathbf j\) be the unique tuple of small indices on the good event, of values \(y_i\). Necessarily \(\sum_i y_i\le\epsilon\). Moreover the root cluster must meet that slice: for every accessible wider tuple other than \(\mathbf j\) its sum exceeds \(\epsilon\), with a strictly positive minimum excess over these finitely many alternatives. Without visiting \(\mathbf j\), all shortest directions would then be bounded by hard barriers.

For an arbitrary fixed tuple \(\mathbf j\), denote by \(A_{\mathbf j}^{t,\mathbf y}\) the event “the root cluster is infinite and meets the subspace at \(\mathbf j\)” when these marks are set to \(\mathbf y\). Conditioning on the selected marks and summing over tuples gives
\[
 \theta_d(1+\epsilon)=
  \sum_{\mathbf j}
  \int_{\sum_{i>m}y_i\le\epsilon}
     \mathbb P(A_{\mathbf j}^{1+\epsilon,\mathbf y})
                      \prod_{i>m}dF_i(y_i)
         +o\Big(\prod_{i>m}F_i(\epsilon)\Big). \tag{4}
\]
Indeed each integrated event implies percolation and its tuple lies within the corresponding \(J_i(t)\). On the unique-rare-tuple event the sum of these indicators equals the percolation indicator, by the preceding confinement argument; the other contribution is controlled by the weighted version of (3). This does not assume the shortest configuration is sampled conditionally on hitting the slice.

For \(0\le \sum y_i\le\epsilon\), deterministic inclusion of open sites gives
\[
              A_{\mathbf j}^{1,\mathbf 0}
       \ \subseteq\ A_{\mathbf j}^{1+\epsilon,\mathbf y}
       \ \subseteq\ A_{\mathbf j}^{1+\epsilon,\mathbf 0}.
       \tag{5}
\]
The last event decreases as \(\epsilon\downarrow0\) to \(A_{\mathbf j}^{1,\mathbf 0}\). For its infinite-cluster condition, write the event as intersection of all finite-radius reach events, each of which is continuous from above in the threshold for a fixed configuration. For the meeting condition, use fixed wider-coordinate barriers \(>1+\epsilon_0\) in the zero-defect environment, confining all can-be-reached wider tuples to a finite set. If the target tuple is outside that set the event is impossible. Otherwise every other feasible wider tuple has strictly positive total label, with minimum \(\eta>0\) over the finite set (if there is no other tuple, meeting is immediate). Before the first visit to the target, take \(\epsilon<\eta/2\); on every shortest axis the first marks \(>1-\eta/2\) on both sides are barriers to this pre-hit part of the path. They exist at finite distances almost surely. Thus meeting the target can be tested using a fixed finite set of lattice sites up to the first hit. Its event is likewise continuous from above at the critical threshold. This proves the asserted convergence uniformly for admissible \(\mathbf y\) in (5), even when a critical site has sum exactly 1.

## 3. Summing the amplitudes

In any fixed configuration with a path to the specified slice, all wider indices between zero and \(j_i\), other than \(j_i\) itself, must have marks \(\le1+\epsilon_0\). Thus the integrand probabilities in (4) are bounded by \(\prod_{i>m} p_i^{|j_i|}\), summably over the tuples, also at the critical defect. Under division by \(\prod F_i(\epsilon)\), the rescaled mark measures on \([0,1]\) converge to laws of densities \(\alpha_i s^{\alpha_i-1}\). The region \(\sum s_i\le1\) is a continuity set for their product and its probability is the displayed Dirichlet integral in (2). Combine dominated convergence, this integral, and (4)–(5) to obtain the exact amplitude. If \(\theta_m(1)>0\), the tuple \(\mathbf j=0\) has \(\mathbb P(A_{\mathbf 0})\ge\theta_m(1)>0\), by running a shortest-subsystem path in the all-zero slice. If \(\theta_m(1)=0\), projection to the shortest axes confines all defect configurations at the critical point; the wider axes are already confined by fixed barriers. Hence all \(A_{\mathbf j}\) have probability zero. This completes the proof.
