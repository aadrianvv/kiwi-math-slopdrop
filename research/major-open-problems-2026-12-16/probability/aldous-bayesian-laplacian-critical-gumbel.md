# The critical observation window for Aldous's Bayesian Laplacian

Research companion to [minimum-cut extremes and the observation threshold](aldous-bayesian-laplacian-minimum-cut-extremes.md). Use its bounded-degree uniformly expanding graphs of fixed edge connectivity \(b\), with a positive linear limiting number of minimum islands. All true edge rates are one and the edge support is fixed and known, in [Aldous's Bayesian Laplacian problem](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html). At the critical window let \(t=t_n\), \(l=bt=\log n+O(1)\), and \(T=1+t\) for the proper exponential prior (or \(T=t\) for the normalized flat prior). Let \(M_{n,s}\) be the actual number of minimum islands of size \(s\). Define the deterministic increasing function
\[
 {\cal I}_n(w)=\frac{2^{-b}e^{-l}}{\sqrt{2\pi}\,l^b}
      \sum_{s}M_{n,s}\,(\sqrt{s}\,w)^{b-1/2}e^{\sqrt{s}\,w},
      \qquad w>0.                                             \tag{1}
\]

**Theorem.** At the critical observation window, the positive eigenvalues \(\lambda_i\) of the posterior conductance Laplacian satisfy
\[
 \left\{{\cal I}_n\big(2\sqrt{lT\lambda_i}\big):i\ge2\right\}
       \ \Longrightarrow\ {\rm PPP}(dx)\quad\text{on }[0,\infty)
                                                               \tag{2}
\]
in the point-process sense on bounded intervals. In particular the image of the gap converges to \(\mathrm{Exp}(1)\). The actual counts in (1) allow domination or competition by size types with vanishing vertex density; no extra rate of convergence of the \(M_{n,s}/n\) is needed.

For fixed-degree regular high-girth expanders, \(b=D\) and the minimum islands are exactly the singletons for all sufficiently large \(n\). Let \(v_n>0\) solve
\[
 v_n+(b-\tfrac12)\log v_n
      =b\log l+(l-\log n)+b\log2+\tfrac12\log(2\pi).
 \tag{3}
\]
Then \(2\sqrt{lT\lambda_2}-v_n\) has a limiting reflected Gumbel law, with survival \(\exp(-e^y)\) at \(y\). In this case
\[
 \lambda_2\sim\frac{b^3}{4}
       \left(\frac{\log\log n}{\log n}\right)^2
       \quad\text{in probability}.                             \tag{4}
\]
The full critical-window law does not claim an exact positive-gap limit above the collapse threshold. This complements rather than replaces the fixed-time Weibull law. The Poisson–Gamma marginal law is standard; the asymptotic and eigenvalue reduction at this moving observation scale are the distinct claims.

## 1. Uniform critical cut tails

For a fixed minimum island of size \(s\), the rate \(X_A=d_A/s\) has \(TsX_A\sim\mathrm{Gamma}(b+N,1)\) conditional on \(N\sim\mathrm{Pois}(l)\), because its \(b\) edge counts and Gamma variables add. For \(y=Ts x\) and \(v=2\sqrt{ly}\), use the elementary uniform bounds
\[
 e^{-y}y^m/m!\ \le\ \Pr\{\mathrm{Gamma}(m,1)\le y\}
                        \le y^m/m! \qquad(m\ge1).
\]
Summing over \(N\) gives
\[
  \Pr(X_A\le x)
     = (1+O(y))e^{-l}(v/(2l))^b I_b(v),\qquad
 I_b(v)=\sum_{k\ge0}\frac{(v/2)^{2k+b}}{k!(k+b)!}.             \tag{5}
\]
Indeed the summed series is \(e^{-l}y^b (ly)^{-b/2}I_b(2\sqrt{ly})\); the relative error in the bounds is independent of \(k\). For fixed integer \(b\), \(I_b(v)\sim e^v/\sqrt{2\pi v}\). This follows by taking the \(b\)-th Fourier coefficient of \(e^{v\cos\vartheta}\), whose Laurent expansion is the displayed series, then scaling \(\vartheta\sqrt v\) in the integral at its maximum zero, using Gaussian domination away from the other periods.

For \(a>0\) fixed, let \(w_n(a)>0\) solve \({\cal I}_n(w_n(a))=a\) and set \(x_n(a)=w_n(a)^2/(4lT)\). Because \(\sum_s M_{n,s}=O(n)\), at least one \(M_{n,s}\) is bounded below by a positive multiple of \(n\), all sizes lie in the fixed range \(1\le s\le b/h\), and \(n e^{-l}\) is bounded above and away from zero, (1) gives \(w_n(a)\asymp\log l\). In (5), \(v=\sqrt{s}\,w_n(a)\to\infty\) and \(y=v^2/(4l)\to0\), uniformly over this finite size range. Thus the cut count at threshold \(x_n(a)\) has expectation \(a+o(1)\), and count-bin expectations tend to their lengths after transformation by (1).

For controlling collisions it suffices that one edge weight is at most \(Kx_n(a)=O((\log l)^2/(lT))\). If \(Y\) is that one-edge weight and \(z\) this threshold, use the negative exponential tilt \(\xi=1-z^{-1/2}\) in the numerator's exact mgf:
\[
 \Pr(Y\le z)\le (1-\xi)^{-1}
    \exp\{t((1-\xi)^{-1}-1)-\xi Tz\}
    \le \exp[-t+O(\log l)] = n^{-1/b+o(1)}.                   \tag{6}
\]
The bound uses \(t\asymp T\asymp l\) and \(\sqrt z=O(\log l/l)\). Every single cut below \(x_n(a)\) requires its \(b\) edges below this threshold, so each such event is at most \(n^{-1+o(1)}\). As in the fixed-law proof, split any fixed factorial-moment tuple into connected groups under cut-edge intersection. Its placement count is \(O(n)\) per group. A single-cut group requires \(b\) distinct small edges; a group with more than one cut requires at least \(b+1\) since distinct minimum islands have distinct cut sets. By (6) any tuple with an intersection contributes \(o(1)\) after summing placements; separate groups have disjoint edges. On the remaining tuples the probabilities multiply, and summing gives the independent Poisson factorial moments for count bins. In replacing this sum by a product of expectations, the terms with repeats or intersections are negligible by the individual \(n^{-1+o(1)}\) bound and bounded-degree intersection graph. This proves the transformed cut Poisson limit.

## 2. Transfer on the finer scale

Choose a fixed \(\delta>0\) such that \((1-\sqrt\delta)^2/b>1/(b+1)\). The one-edge lower-tail large-deviation estimate in the main proof, with \(t\sim(\log n)/b\), gives \(p_n=\Pr(Y<\delta)\le n^{-\beta}\) for some \(\beta>1/(b+1)\). Its retaining-core lemma applies at this **fixed** \(\delta\), so all sufficiently weak minimum cuts are nonadjacent connected islands of bounded size in a giant with a uniformly positive retained gap.

Write \(q_n=(\log l)^2/(lT)\). By the cut limit above, each fixed low order statistic is \(O_{\mathbb P}(q_n)\), and its transform is tight and bounded away from zero in probability (in the sense that the limsup of the mass in \([0,\epsilon]\) tends to zero as \(\epsilon\downarrow0\)). Apply the deterministic comparison in the main note with \(r_n=q_n^{2/3}\) and \(\delta'_n=q_n^{1/3}\), and the fixed \(\delta\). All chosen low cuts have \(d_A/|A|=o_{\mathbb P}(r_n)\) and thus are retained islands in the low set. For a fixed index, the lower comparison's relative errors are \(O(\sqrt{\delta'_n/\delta}+r_n/\delta'_n+r_n/\delta)=O(q_n^{1/6})\), and the upper error is \(O(1/n)\). Hence if the cut statistic corresponds to \(w=2\sqrt{lTx}=O_{\mathbb P}(\log l)\), the corresponding eigenvalue changes \(w\) by \(O_{\mathbb P}((\log l)q_n^{1/6})=o_{\mathbb P}(1)\). On this range the logarithmic derivative of \({\cal I}_n\) is bounded by \(\sqrt{b/h}+(b-1/2)/w\), a weighted average of the logarithmic derivatives of its positive summands. Thus each fixed transformed low eigenvalue has the same limit as the cut statistic; tightness of bounded-interval counts follows by letting the fixed index tend to infinity. This proves (2).

When only singleton islands occur, (3) says \({\cal I}_n(v_n)=1\) exactly. It gives \(v_n\sim b\log l\) and \({\cal I}_n(v_n+y)\to e^y\) for each fixed \(y\), proving reflected Gumbel by (2). Since \(lT\sim l^2/b\), these estimates give (4).