# Conditioned trajectory and independent excess in the critical range window

This is a companion to [the bounded-family answer to Aldous–Bandyopadhyay Open Problem 30(b)](aldous-bandyopadhyay-branching-random-walk-critical-range-and-passage-scaling.md), with exactly its hypotheses and strict threshold conventions. Write \(t_\delta=t_{\delta,0}\), \(\ell_\delta=-\log m_\delta(u_\delta)\), and let \(x\to\infty\), \(\delta\to0\) with \(x^2\ell_\delta\to r\in[0,\infty)\). On \(R_\delta>x\), choose the earliest-generation vertex above \(x\) (ties by any fixed ordering of children); let \(A_{\delta,x}\) be its ancestor displacement path, linearly interpolated in generation, divided in space by \(x\) and in time by \(x^2\), and stopped at that generation. Let \(T_{\delta,x}\) be that generation.

**Theorem.** Conditional on \(R_\delta>x\), jointly
\[
  \big(A_{\delta,x},\ T_{\delta,x}/x^2,\ R_\delta-x\big)
  \ \Longrightarrow\ 
  \big((X_{s\wedge\tau})_{s\ge0},\ \tau,\ E\big),
  \qquad X_s=\sigma W_s+\sigma\sqrt{2r}\,s,\quad \tau=\inf\{s:X_s=1\}.
\]
Path topology is uniform convergence on compact time intervals. In the nonarithmetic case \(E\) is exponential of rate \(u_0\); on the lattice, \(\Pr(E>ka)=e^{-u_0ka}\) for \(k=0,1,\dots\), with \(E\) supported on the positive multiples of \(a\). The excess \(E\) is independent of the stopped path and time. Fixed-law sharp range equivalents and fixed nonboundary extremal marks are credited in the base note; the assertion here concerns the earliest-discovered ancestry jointly with the global excess in the spatial critical window.

## Proof

Fix \(L>B+1\) (lattice-valued if applicable). Consider the first genealogical entrances above \(x-L\). At each entrance \(v\), put \(Y_v=x-S_v\in[L-B,L)\). Call \(v\) marked at offset \(z\ge0\) if its subtree subsequently exceeds \(x+z\) (take \(z\in a\mathbb Z\) in the lattice case). Every hit above \(x+z\) descends from one such entrance; conversely a mark guarantees a hit. For any bounded test \(F\) of the scaled ancestral path stopped at the entrance and its entrance time divided by \(x^2\), denote its value there by \(F_v\). By conditional independent subtrees and the first-line tilt from the base proof,
\[
 \mathbb E\sum_{v\ {\rm marked\ at}\ z}F_v
  =e^{-t_\delta(x+z)}
      \mathbb E_x^{\delta,0}\!\left[V_{\delta,0}(Y_{\tau_L}+z)\,
                    F_{\mathrm{tilt},x,L}\right].                \tag{1}
\]
Here \(Y\) is the gap walk under the right tilt of the base proof, \(\tau_L=\inf\{n:Y_n<L\}\), and \(F_{\mathrm{tilt},x,L}\) tests the stopped scaled path of \(x-Y_n\) and \(\tau_L/x^2\). The factor \(e^{-t_\delta(x-Y_{\tau_L})}\) from the path first moment times the mark probability \(H_{\delta,0}(Y_{\tau_L}+z)\) gives the displayed expression. The expectation is finite by the boundedness of \(V_{\delta,0}\).

Write \(K\) for the number of marks at offset zero. For distinct marks their last common ancestor has gap \(y\ge L\), with no earlier crossing of the entrance height. Conditional on the displacements at that ancestor, the expected numbers of marked entrances in two distinct child branches multiply. The expectation on each branch is bounded by \(Ce^{-t_\delta y}\). Indeed, for a child already an entrant this is the one-site tail bound with the bounded child step; otherwise (1) with starting gap equal to the child's gap, final target separated by the same \(L\), and test \(1\), gives that bound. The pair-sum over last common ancestors uses the base first-moment tilt along the path below the entrance level. Consequently
\[
 \mathbb E[K(K-1)]\le C e^{-t_\delta x}
      \mathbb E_x^{\delta,0}\sum_{j<\tau_L}e^{-t_\delta Y_j}
 \le C e^{-t_\delta x-\eta L}.                                  \tag{2}
\]
Here \(\eta>0\) is the uniform stopped Green exponent of the base proof. All constants are uniform in \(L\), \(x\ge L\) and small \(\delta\). Marks at offset \(z\) are a subset of marks at zero, so on \(K\le1\) the offset-\(z\) event, when it occurs, uses the same entrance as the earliest hit above \(x\). Replacing a bounded sum of tests by this event costs at most \(2\|F\|_\infty\mathbb E[K(K-1)]\); this controls both the sum and the selected test on \(K\ge2\).

For fixed \(L\), the post-entrance segment of the selected earliest hit is negligible after normalization. Indeed, the expected number of marked entrances for which the earliest successful descendant needs more than \(M\) further generations is at most
\[
  e^{-t_\delta x}\Pr_L^{\delta,0}(\tau_0>M).
\]
To see this, condition on each entrance, apply the base late-first-line bound \(e^{-t_\delta y}\Pr_y^{\delta,0}(\tau_0>M)\) at its gap \(y\le L\), and tilt the entrance path. For fixed \(M\) the limsup as \(\delta\to0\) of this walk probability is at most its critical version by the closed survival event. The latter tends to zero as \(M\to\infty\). On a segment of length at most \(M\), the two stopped scaled paths differ uniformly by at most \(BM/x\), and their times differ by at most \(M/x^2\). Thus a bounded Lipschitz path/time test of the selected earliest hit can replace the entrance test, after division by \(e^{-t_\delta x}\), at error vanishing in the limit \(x\to\infty\) followed by \(M\to\infty\) for fixed \(L\), apart from (2).

The scaled **displacement** right-tilted walk (not the gap walk) has drift on this time scale \(x\,m'_\delta(t_\delta)\to\sigma\sqrt{2r}\) by Taylor expansion and (2) of the base note, and step variance tending to \(\sigma^2\). Its centered bounded steps satisfy the triangular-array invariance principle. The entrance threshold has scaled value \(1-L/x\to1\), so stopped path and time converge to \((X_{\cdot\wedge\tau},\tau)\). To justify the passage functional, the limit path before \(\tau-\varepsilon\) is strictly below level \(1\) on each such compact interval, it exceeds \(1\) in every right neighborhood of \(\tau\) almost surely by Brownian regularity and strong Markov, and \(\tau<\infty\) almost surely because its drift is nonnegative. These facts give continuity of the hitting and stopped-path mapping under locally uniform convergence with thresholds tending to \(1\). Linear interpolation moves the discrete entrance time by at most \(1/x^2\).

For fixed \(L\), the transfer argument in the base note gives
\[
 \lim_{L\to\infty}\limsup_{\delta\to0}
 \sup_{y\in[L-B,L)}|V_{\delta,0}(y+z)-c_0|=0 .
\]
This follows there by finitely many continuity points and monotonicity (or the finite lattice window). Apply it in (1), use \(t_\delta\to u_0\), divide by \(\Pr(R_\delta>x)\sim c_0e^{-t_\delta x}\), and then send \(L\to\infty\). With the previous estimates we obtain, for every allowed \(z\ge0\),
\[
 \mathbb E\!\left[F(A_{\delta,x},T_{\delta,x}/x^2)\mathbf1_{\{R_\delta-x>z\}}
               \,\middle|\,R_\delta>x\right]
       \ \longrightarrow\
       e^{-u_0z}\mathbb E F(X_{\cdot\wedge\tau},\tau).
\]
At \(z=0\) this gives the path/time marginal; with \(F=1\) it gives the excess marginal, hence joint tightness. The half-line tests at the continuity points in the real case, or the tail tests on the discrete lattice, determine the product law, proving independence.
