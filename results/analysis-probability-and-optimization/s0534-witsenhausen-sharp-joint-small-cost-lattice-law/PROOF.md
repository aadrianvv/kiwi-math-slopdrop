# Scalar Witsenhausen: the sharp joint small-cost Gaussian lattice law

Let \(G,Z\) be independent standard real Gaussians and \(X=\sigma G\). In the scalar problem of [Witsenhausen (1968)](https://epubs.siam.org/doi/10.1137/0306011) write \(f(X)\) for the state after the first controller (the first actual action is \(f(X)-X\)). For \(k,\sigma>0\) let
\[
 J_*(k,\sigma)=\inf_{f,g}
 \left[k^2\,\mathbb E|f(X)-X|^2+\mathbb E|g(f(X)+Z)-f(X)|^2\right]
\]
over Borel controllers. The noise variance is one and the first effort weight is \(k^2\), not \(k\).

**Theorem.** As \(k\downarrow0\), uniformly for arbitrary choices \(\sigma=\sigma(k)>0\), put \(L=\sqrt{\log(1/k)}\). Then
\[
 \boxed{\quad J_*(k,\sigma)\ \sim\
      k^2\,\mathbb E\,\operatorname{dist}^{\,2}(\sigma G,4L\mathbb Z).\quad}        \tag{1}
\]
In particular, if \(\sigma/L\to s\in(0,\infty)\), then \(J_*/(k^2L^2)\to V(s)\), where
\[
       V(s)=\mathbb E\,\operatorname{dist}^{\,2}(sG,4\mathbb Z).
\]
If \(\sigma/L\to0\), then \(J_*\sim k^2\sigma^2\). If \(\sigma/L\to\infty\), then
\(J_*\sim (4/3)k^2\log(1/k)\). The last equivalent is \((2/3)\rho\log(1/\rho)\) in the convention that \(\rho=k^2\) is the effort weight.

**Critical-window rigidity.** If \(0<s<\infty\) and a sequence \((f_k,g_k)\) has cost \(J_*(k,\sigma)+o(k^2L^2)\), then
\[
 \frac{f_k(\sigma G)}{L}-Q_4\!\left(\frac{\sigma}{L}G\right)
       \ \longrightarrow\ 0\quad\text{in probability},                           \tag{2}
\]
where \(Q_d\) rounds to the nearest point of \(d\mathbb Z\), with any tie convention. In this window the second-stage cost of every such pair is \(o(k^2L^2)\).

This is a joint leading-order result and does not identify a fixed-parameter optimum, a fixed-variance second term, or an exact finite-\(k\) lattice optimizer. Lattice **upper** strategies are classical. For comparison, [Mitter–Sahai, *Information and Control: Witsenhausen Revisited*, §III](https://mitter.lids.mit.edu/publications/89_info_control_witsen_CIS.pdf) and [Grover–Park–Sahai, arXiv:1003.0514, §§IV–V](https://arxiv.org/pdf/1003.0514) discuss quantization upper bounds and constant-factor lower comparisons, not (1); [Ajorlou–Jadbabaie, arXiv:1604.03806, §IV](https://arxiv.org/pdf/1604.03806) establish families of local slopey quantizers and constant-factor optimality in their regime. [Zhu, arXiv:2609.18992v2, Proposition 5.5(b)](https://arxiv.org/abs/2609.18992v2) proves the equivalent $J_*\sim \sigma^2 k^2$ and first-state cancellation in $W_2$ for every fixed $\sigma$, in the corresponding effort-weight convention. We explicitly credit that overlap; the present novelty is the uniform joint law, the critical window, and the sharp high-variance coefficient. [Hexagon Dec 15, Chapters 8–9](https://hexagonmath.org/pdf/2612.02440v1#page=45) derives more detailed small-effort nonlinear gain/profile results at **fixed** \(\sigma>1/2\) (their weight is not our \(k\)), and their joint slope-cap result likewise fixes \(\sigma\). Those results are not consequences of (1) and are not repeated here. The high-dimensional coding limit concerns a different number of state coordinates. Targeted searches through 18 December 2026 did not locate the above joint critical-window law, high-variance sharp leading coefficient, or rigidity.

## 1. Optimal covering by separated Gaussian codebooks

If \(\mathcal C\subset\mathbb R\) is nonempty and distinct points are at least \(d>0\) apart, then for every \(\sigma>0\)
\[
       \operatorname{dist}(\sigma G,d\mathbb Z)
           \ \preceq_{\rm st}\ \operatorname{dist}(\sigma G,\mathcal C).
                                                                                \tag{3}
\]
Moreover for every \(0<t<d/2\) the probability inequality for distances \(\le t\) is strict unless \(\mathcal C=d\mathbb Z\).

To prove this, for \(t\le d/2\) the intervals of radius \(t\) centered at the code points have disjoint interiors. For each center \(c\), their Gaussian mass \(w(c)=\mathbb P(|\sigma G-c|\le t)\) is even and strictly decreasing as \(|c|\) increases for \(t>0\), by differentiation of the Gaussian cumulative. Suppose first that the code has points in both halves. Choose the rightmost center \(a\le0\) and leftmost center \(b>0\). Move all remaining negative centers towards zero to the sequence \(a-jd\) and positive centers to \(b+jd\) in order; the gap constraint ensures none moves away from zero. Fill missing tails with additional centers. Move the two trains towards zero, maintaining their sides, until their central gap is \(d\). This is possible since \(b-a\ge d\): choose \(a'\in[a,0]\) and \(b'\in[0,b]\) with \(b'-a'=d\), and replace the trains by \(a'-jd,b'+jd\). Their union is a shifted \(d\)-lattice. Since intervals remained disjoint, no operation decreases their total Gaussian mass. Any actual motion strictly towards zero, or any addition, strictly increases it. For a one-sided code, first add centers sufficiently far in the absent half, with the same conclusion. This also verifies strictness unless the original set was an entire shifted lattice.

The periodized Gaussian density on the circle of length \(d\) is even and strictly decreasing on \((0,d/2)\). For an explicit check, Poisson summation gives \(d^{-1}\theta_3(\pi x/d,q)\) with \(q=\exp(-2\pi^2\sigma^2/d^2)\); all the \(x\)-dependent positive factors in the [Jacobi triple product, DLMF 20.5.3](https://dlmf.nist.gov/20.5.E3) are
\[
      1+2q^{2j-1}\cos(2\pi x/d)+q^{4j-2},\qquad j\ge1 .
\]
On \(0<x<d/2\) they decrease strictly; the product ratio at two points is bounded strictly by the first-factor ratio, since the other ratios are at most one and the products converge positively. Thus among circle intervals of length \(2t\) the one centered at zero has largest mass, with strictly larger mass than other translates when \(0<t<d/2\). For instance this follows by integrating the centered arc superlevel sets of the density; at the boundary of a translated arc of fixed nontrivial length the density is strictly smaller on its farther end under the ordinary outward motion towards the half-period. This proves (3) and its strict statement for \(t<d/2\); for \(t\ge d/2\) the centered lattice already has coverage one. In particular the expectation of **any bounded increasing function** of the distance is smallest for the centered lattice. If the expected squared distances coincide, \(\mathcal C=d\mathbb Z\): otherwise the strict distributional gap on \((0,d/2)\), integrated by the tail formula, gives strict inequality.

## 2. Binary testing forces a nearly separated first state

Put \(H=L^2=\log(1/k)\), \(B=\min(\sigma^2,H)>0\), and for large \(H\) set
\[
 d_\pm=4\sqrt{H\pm H^{3/4}},\qquad
 \varepsilon_0=e^{-H/2}\sqrt B,\qquad
 b_0=k^2B\,e^{H^{3/4}} .
\]
The constants in this section and the loss remainders are independent of \(\sigma\).

There is a feasible cost \(O(k^2B)\). When \(\sigma^2\le H\), take \(f=g=0\) (first action \(-X\)). Otherwise choose \(f(x)=Q_{d_+}(x)\) and \(g(y)=Q_{d_+}(y)\). The distortion is at most \(d_+^2/4\). Translation equivariance of the nearest-lattice rule gives the second loss \(\mathbb E|Q_{d_+}(Z)|^2\). For any \(d\to\infty\),
\[
 \mathbb E|Q_d(Z)|^2
   =2d^2 \sum_{j\ge1}(2j-1)\Phi(-(j-\tfrac12)d)
   \ \le\ C d^2 e^{-d^2/8}.                               \tag{4}
\]
The identity is summation of integer-square tails; the upper bound follows by comparing the \(j\)'s Gaussian exponential to the \(j=1\) term, uniformly for \(d\ge1\). For \(d_+\) this is \(O(k^2 H e^{-2H^{3/4}})\).

Now consider any pair of cost at most \(C_0 k^2B\) for a fixed sufficiently large \(C_0\). Define its **pointwise** decoder risk
\(r(y)=\mathbb E_Z |g(y+Z)-y|^2\) (possibly infinite) and the good state set \(\mathcal A=\{y:r(y)\le b_0\}\). Independence of \(Z\) and \(X\) and Markov give
\[
       \mathbb P(f(X)\notin\mathcal A)\le C_0 e^{-H^{3/4}}. \tag{5}
\]
For \(y,y'\in\mathcal A\) with \(h=|y-y'|>0\), use \(g\)'s estimate to classify the observation by which of \(y,y'\) it is closer to, with equal priors. Each conditional misclassification probability is at most \(4b_0/h^2\) by the square error. The exact Bayes error for these two unit-variance normal shifts is \(\Phi(-h/2)\) (the likelihood rule is the midpoint threshold). Hence
\[
              h^2\Phi(-h/2)\le4b_0.                     \tag{6}
\]
This forbids the whole band \(\varepsilon_0\le h\le d_-\). For \(\varepsilon_0\le h\le1\) the left side is \(\ge\Phi(-1/2)e^{-H}B\), much larger than \(b_0\). For \(1\le h\le d_-\) it is \(\ge\Phi(-d_-/2)\gg H^{-1/2}e^{-2H+2H^{3/4}}\), also much larger since \(B\le H\). Both comparisons are uniform; the lower normal-tail estimate follows by integrating the density over a reciprocal-width interval starting at \(d_-/2\).

Thus the relation \(|y-y'|<\varepsilon_0\) on \(\mathcal A\) is transitive: two such links imply distance \(<2\varepsilon_0<d_-\) and consequently \(<\varepsilon_0\). Choose one representative per class to form a nonempty \(d_-\)-separated codebook \(\mathcal C\); it is countable and closed by separation. Every good state lies within \(\varepsilon_0\) of its representative. No measurability of the representative choice is needed, because only distance to the fixed closed set is used.

Let \(K=H\) and \(F(t)=\min\{(t-\varepsilon_0)_+^2,KB\}\). On the event \(f(X)\in\mathcal A\) the first squared displacement is at least \(F(\operatorname{dist}(X,\mathcal C))\). Dropping this event costs at most \(KB\) times (5). By (3) and the \(2\sqrt{KB}\)-Lipschitz dependence of clipped squares on their nonnegative argument, we get
\[
\begin{aligned}
 \mathbb E|f(X)-X|^2
    &\ge \mathbb E F(\operatorname{dist}(X,d_-\mathbb Z))
                     - C_0 KB e^{-H^{3/4}}\\
    &\ge \mathbb E\min\{\operatorname{dist}^2(X,d_-\mathbb Z),KB\}
                     -2\varepsilon_0\sqrt{KB}-C_0KB e^{-H^{3/4}}.
\end{aligned}
\]
If \(B=H\), then for large \(H\) the centered lattice error is always at most \(d_-^2/4<KB\), so no actual clipping occurs. If \(B=\sigma^2\), its unclipped squared error is at most \(X^2\) since zero is a center, and the clipping loss is at most \(B\,\mathbb E[G^2 1_{\{G^2>K\}}]=o(B)\). The other error terms are \(o(B)\), uniformly in \(\sigma\). Therefore
\[
             J_*(k,\sigma)
   \ \ge\ k^2\mathbb E\,\operatorname{dist}^2(X,d_-\mathbb Z)-o(k^2 B).        \tag{7}
\]
We applied the argument to arbitrary sufficiently good competitors, not to assumed optimizers; a minimizing sequence has the requisite fixed cost bound by the exhibited upper policies.

## 3. Removing the slight spacing slack and proving uniformity

For spacings \(c\) in a compact subinterval of \((0,\infty)\) put \(V_c(s)=\mathbb E\operatorname{dist}^2(sG,c\mathbb Z)\). This is jointly continuous in \((c,s)\) for \(0<s<\infty\), by dominated convergence. As \(s\downarrow0\), \(V_c(s)/s^2\to1\) uniformly on such a spacing interval: the error equals \(s^2G^2\) on \(|sG|\le c/2\) and is always at most \(s^2G^2\). As \(s\to\infty\), \(V_c(s)\to c^2/12\) uniformly, by uniform convergence of the Gaussian residue density to the circle uniform density (the same Fourier series used above has exponentially vanishing nonconstant coefficients). In particular \(V_4(s)\) is comparable to \(\min(s^2,1)\) on the whole positive half-line (positive and continuous in between the endpoints).

Here \(d_\pm/L\to4\). The endpoint facts and joint continuity show that substituting either \(d_\pm\) for \(4L\) changes the quantization expectation by \(o(B)\), uniformly in \(\sigma\): otherwise pass along a bad sequence to a limit of \(\sigma/L\) in the compact extended interval \([0,\infty]\). The lower bound (7) is therefore the claimed lower equivalent. For the upper bound on any such subsequence with positive limit of \(\sigma/L\) (including infinity), (4) is \(o(k^2B)\) and gives the upper equivalent. On subsequences with \(\sigma/L\to0\), the strategy \(f=g=0\) gives \(k^2\sigma^2\sim k^2L^2V_4(\sigma/L)\). This proves (1) for all joint sequences and thus the stated uniformity. The value \(4/3\) is the uniform residue mean-square on \([-2,2]\).

## 4. Every leading-optimal critical-window state has the same limit

Fix a sequence with \(\sigma/L\to s\in(0,\infty)\), and put \(Z_k^{(0)}=\sigma G/L\), \(Y_k=f_k(\sigma G)/L\). The normalized first squared displacement is bounded, so \(Y_k\) is tight. Form the good codebooks of §2 and rescale to \(C_k=\mathcal C_k/L\). Each has gaps at least \(d_-/L\to4\), and \(\operatorname{dist}(Y_k,C_k)\le\varepsilon_0/L=o(1)\) with probability tending to one. In particular \(C_k\) has a point in a fixed bounded interval for every sufficiently small \(k\), by tightness and positive probability of a good state there.

From any subsequence extract a further subsequence on which the distance functions \(\operatorname{dist}(\cdot,C_k)\) converge locally uniformly: they are 1-Lipschitz and bounded on compacts by the bounded code points. The limit is the distance function of a nonempty closed 4-separated set \(C\). To see this, take the limit of a bounded sequence of code points to get a zero. For each fixed location, nearest code points stay bounded and every cluster point lies in the zero set, proving equality to the zero-set distance; convergence near every zero also supplies approximating code points, and thus separation passes to the limit. Pass further if necessary so that \((Z_k^{(0)},Y_k)\) converges in law to \((sG,Y)\). Local uniform convergence, tightness and the approximate code support prove \(Y\in C\) almost surely. By truncation of squared displacements and lower semicontinuity of expectation under this joint convergence,
\[
 V_4(s)\ \ge\ \liminf_k \mathbb E|Z_k^{(0)}-Y_k|^2\
       \ge\ \mathbb E|sG-Y|^2\
       \ge\ \mathbb E\operatorname{dist}^2(sG,C)\
       \ge\ V_4(s).
\]
The first inequality uses leading-optimality and nonnegativity of the second-stage loss; the last uses (3). Its strict equality statement forces \(C=4\mathbb Z\), and the middle equalities force \(Y=Q_4(sG)\) almost surely, since Gaussian points hit none of the distance ties. This identifies every joint subsequential limit. The continuous mapping principle away from the negligible tie points now proves (2). The first-stage lower bound uses the entire leading cost in (1), so the second-stage contribution divided by \(k^2L^2\) tends to zero, as asserted.
