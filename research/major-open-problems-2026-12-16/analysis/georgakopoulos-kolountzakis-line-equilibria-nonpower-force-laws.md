# Equal spacing for a broad non-power class of repulsive forces on the line

Research draft, 19 December 2026. A scoped answer to Georgakopoulos–Kolountzakis Problem 1. Pure inverse powers are already covered by prior work.

Let \(F:(0,\infty)\to(0,\infty)\) be strictly decreasing, locally Lipschitz, with \(F(t)\to0\) as \(t\to\infty\). Suppose:

1. There are \(B>1\) and \(r_0>0\) with \(F(Bt)\le F(t)/3\) for \(t\ge r_0\).
2. On \([1,\infty)\), \(-F'(t)\le H(t)\) almost everywhere for some finite nonincreasing \(H\ge 0\) with \(\int_1^\infty t H(t)\,dt<\infty\).

**Theorem.** A locally finite configuration \(X\subset\mathbb R\) of at least two particles for which the one-sided force sums are both finite and equal at every \(x\in X\) is an arithmetic progression. Conversely every arithmetic progression of positive spacing is an equilibrium. No uniform bounds on the gaps are assumed, and the behavior of \(F\) at zero is unrestricted apart from strict decrease, positivity and local Lipschitz regularity away from zero.

The hypotheses include stretched exponentials \(\exp(-t^\beta)\) for any \(\beta>0\), inverse powers \(t^{-p}\) for \(p>1\), and slow integrable tails such as \(t^{-1}(\log(e+t))^{-2}\); on any compact positive distance range or near zero one may replace these laws by any strictly decreasing positive locally Lipschitz modification compatible with the specified tail. Hypothesis 2 in particular holds for an eventually convex, integrable tail: one can start the envelope beyond the start of convexity with its nonincreasing right derivative magnitude, and enlarge it by a constant on the initial compact interval. Integration by parts uses \(tF(t)\to0\) for integrable decreasing \(F\).

**Original question and priority.** [Georgakopoulos–Kolountzakis, *On particles in equilibrium on the real line*, Proc. AMS (2017), Problem 1, accepted author PDF p. 3](https://wrap.warwick.ac.uk/id/eprint/86750/7/WRAP-particles-equilibrium-real-line-Georgakopoulos-2017.pdf#page=3) ask whether every line equilibrium has equal consecutive gaps for a strictly decreasing positive, summable force law (summable along the integer lattice). Their Theorem 1 proves this if an extremal gap is attained. The [arXiv version, PDF pp. 1–2](https://arxiv.org/pdf/1604.01649#page=2) explicitly defines equilibrium by finite one-sided forces. For \(F(t)=t^{-p}\), [Ferudun, arXiv:2610.06944, Thm. 1.2 and §§2–3](https://arxiv.org/pdf/2610.06944#page=2) already proves rigidity for \(1<p\le2\), including Benjamini's exact 2015 inverse-square question. The [TrueTuring November 2026 formalization](https://the-omega-institute.github.io/trureturing-mdbook/Problems/op-ferudun2610s2.html) states and proves the exact remaining all-real \(p>2\) theorem, using recurrence/zero capacity on reciprocal-gap sublevels rather than on the full transformed network. We use both the gap divided-difference method and that sublevel idea. The contribution here is the new non-power force-law scope and the corresponding tail-envelope estimate; no pure-power or unrestricted-monotone novelty is claimed.

## 1. The absolutely summable signed gap identity

Any such equilibrium is unbounded both ways: otherwise local finiteness gives an extreme particle whose nonzero force from the occupied side cannot balance. Index it in increasing order \((a_i)_{i\in\mathbb Z}\) and put \(g_i=a_{i+1}-a_i>0\).

Two consecutive forces already give the following local control:
\[
 F(g_i)\le 2F(g_{i+1})+F(g_i+g_{i+1})\le 3F(g_{i+1}).
\tag{1}
\]
Indeed, write \(y=a_{i+1}\), \(z=a_{i+2}\), \(u=g_i\), \(v=g_{i+1}\), and denote the right/left one-sided forces by \(R_y\), \(L_y\), etc. Since \(F\) decreases, \(R_y\le F(v)+R_z\) and \(L_z\le F(v)+F(v+u)+L_y-F(u)\). Insert \(R_y=L_y\), \(R_z=L_z\) and cancel the finite \(L_y\). Reflection gives the reversed inequality. Hypothesis 1 and strict decrease give \(g_{i+1}\le B g_i\) if \(g_i\ge r_0\); if \(g_i<r_0\), (1) gives a fixed upper bound on \(g_{i+1}\) because \(F(g_{i+1})\ge F(r_0)/3>0\) and \(F\to0\). Thus for a fixed \(C\)
\[
 g_i\le C(1+g_{i-1}),\qquad g_i\le C(1+g_{i+1}).
\tag{2}
\]
This deliberately makes no adjacent ratio claim at very small gaps.

For \(i\ne j\), let \(D=|a_j-a_i|\) and \(D'=|a_{j+1}-a_{i+1}|\). Define the symmetric positive divided difference
\[
 c_{ij}=\frac{F(D)-F(D')}{D'-D}\quad(D'\ne D);
\]
for \(D=D'\), take \(c_{ij}=(1+D)^{-3}\); then \(g_i=g_j\) and the precise positive value is immaterial. Subtracting the signed force equations of particles \(a_i\) and \(a_{i+1}\), shifting the indexing by one, gives
\[
 \sum_{j\ne i}c_{ij}(g_j-g_i)=0 .
\tag{3}
\]
For \(j>i\), \(D'-D=g_j-g_i\) and the summand is \(F(D)-F(D')\); for \(j<i\), \(D-D'=g_j-g_i\) and the summand is \(F(D')-F(D)\). The series of signed differences is absolutely summable by the two original force sums. We do not need summability of the untransformed conductance rows.

## 2. Capacity vanishes on every reciprocal-gap sublevel

Fix \(\eta>0\) and restrict to \(S=\{i:g_i>\eta\}\). The conductances on distinct vertices of \(S\) will be
\[
 w_{ij}=g_i g_j c_{ij}.
\]
We show that this network has zero capacity at every vertex if it is infinite. For \(i<j\) in \(S\), each of \(D=a_j-a_i\) and \(D'=a_{j+1}-a_{i+1}\) exceeds \(\eta\). The interval of length \(D\) includes \(g_i\) and \(g_{j-1}\), and the one of length \(D'\) includes \(g_j\) and \(g_{i+1}\). From (2) and \(D'=D+g_j-g_i\) it follows that \(D,D'\) are comparable, with constants depending on \(\eta\) and \(F\); also \(g_j\le C_\eta D\). This holds for adjacent indices as well.

Let \(I_i=[a_i,a_{i+1})\) and \(I_i^{\mathrm{left}}=[a_i,a_i+g_i/2)\). For \(x\in I_i^{\mathrm{left}}\), \(y\in I_j\), write \(t=y-x\). Then \(D/2\le t\le D+g_j\le C_\eta D\). The interval between \(D,D'\) is bounded away from zero and each of its points is at least \(c_\eta t\). The fundamental theorem of calculus on compact positive intervals gives a common nonnegative envelope \(J_\eta(t)\) such that
\[
 c_{ij}\le J_\eta(y-x),\qquad
 \int_0^\infty (1+t)J_\eta(t)\,dt<\infty .
\tag{4}
\]
For example, on a bounded initial interval take a constant from local Lipschitz regularity; thereafter use \(H(c_\eta t)\), since \(H\) is nonincreasing. Add \(C_\eta(1+t)^{-3}\) for \(D=D'\). In particular
\[
 w_{ij}\le 2\int_{I_i^{\mathrm{left}}\times I_j} J_\eta(y-x)\,dx\,dy.
\]
At a fixed \(i\), summing outgoing rectangles with \(i<j\) integrates over disjoint \(I_j\), and those with \(j<i\) integrates over disjoint \(I_j^{\mathrm{left}}\). Thus every induced row sum is finite.

Translate a prescribed particle to \(a_0=0\). For \(R\ge g_0+1\), take \(f_R(i)=(1-|a_i|/R)^+\) on \(S\). Its support is finite and \(f_R(0)=1\) if \(0\in S\). The union of the full cells \(I_i\) whose left endpoint lies in \([-R,R]\) has length \(O(R)\). In fact at positive indices within this window, \(g_{i-1}\le R\) and (2) bounds the terminal cell length by \(C(1+R)\). For negative indices \(g_i\le R\), and the cell at zero has fixed length. On the rectangle in (4),
\[
 |f_R(i)-f_R(j)|^2\le \min(1,D^2/R^2)\le 4\min(1,t^2/R^2).
\]
Rectangles for distinct pairs \(i<j\) have disjoint interiors. The nonzero terms have at least one of the two cells with left endpoint in \([-R,R]\). Consequently their energy is bounded by
\[
 \sum_{\substack{i<j\\i,j\in S}}w_{ij}(f_R(i)-f_R(j))^2
 \le C_\eta R\int_0^\infty J_\eta(t)\min(1,t^2/R^2)\,dt
 \longrightarrow 0 .
\tag{5}
\]
Indeed \(R\min(1,t^2/R^2)\le t\) and tends to zero pointwise. This proves zero capacity, hence recurrence, by the finite-support Dirichlet principle for summable conductance rows (e.g. Ferudun Lemma 3.1). The argument centers at any prescribed vertex of \(S\). If \(S\) is finite and nonempty the induced walk is recurrent as well, with the singleton convention handled directly below.

## 3. Strict exterior flux forces constant gaps

If the gaps are not constant, choose \(\eta\) strictly between two of their values. Then \(S\) is a nonempty proper subset of the indices. On \(S\) put \(v_i=1/\eta-1/g_i\), bounded between zero and \(1/\eta\). For every \(i\in S\), (3) and absolute convergence give
\[
 \sum_{\substack{j\in S\\j\ne i}} w_{ij}(v_j-v_i)
 =\sum_{\substack{j\in S\\j\ne i}} c_{ij}(g_j-g_i)
 =\sum_{j\notin S} c_{ij}(g_i-g_j)>0.
\tag{6}
\]
Every exterior term is positive and the exterior is nonempty. If \(S\) is a singleton this already gives a contradiction. Otherwise (6) makes \(v\) strictly subharmonic for an irreducible recurrent induced walk. But any bounded subharmonic function for such a walk is constant: stop its bounded submartingale at the first visit to any given vertex or at time \(n\), then take \(n\to\infty\) using recurrence and compare in both directions. This is a contradiction, so the gaps are constant.

For the converse, integrating the derivative envelope yields \(F(t)\le\int_t^\infty H(r)\,dr\) for \(t\ge1\) and hence \(\int_1^\infty F(t)\,dt<\infty\). Monotonicity then gives convergence of both one-sided sums on every positive-spacing progression, and the forces cancel term by term.

This proves the stated non-power subcase of Problem 1. It does not cover every strictly decreasing summable force law or principal-value equilibria with infinite one-sided forces.