# Cover time is the positivity threshold of local times on regular compact real trees

**Status.** Proof checked independently internally; not externally refereed. This answers the real-tree part of Problem 1 on printed p. 8 of [Andriopoulos–Croydon–Margarint–Ménard, *On the cover time of Brownian motion on the Brownian continuum random tree*](https://arxiv.org/pdf/2410.03922v2#page=8), first posted in October 2024 and revised in May 2026. ACMM prove the identity on the Brownian CRT by combining their finite-skeleton Ray–Knight theorem with the zero-set analysis of a BESQ Brownian snake and the geometric decomposition of that random tree. They explicitly propose extending the assertion to stable trees and, more ambitiously, to resistance spaces including nontrees. The argument below verifies their Assumption 2 on **every deterministic compact real tree in their Assumption 1**, making all random-tree sampling and decomposition unnecessary. It therefore includes every stable tree with its canonical mass measure, almost surely. It makes no assertion for spaces with cycles or arbitrary resistance fractals. A targeted search of the literal problem, the cover/local-time identity, and tree-indexed BESQ zero sets found no exact prior for this deterministic scope.

## 1. Statement and the ACMM reduction

Let \((T,d)\) be a compact real tree and \(\mu\) a finite Borel measure of full support satisfying, for some \(c,\eta>0\),
\[
             \inf_{x\in T}\mu(B_T(x,r))\ge c\,r^\eta
                       \quad(0<r<1).                            \tag{1}
\]
Use the ACMM Brownian motion \(X\) and its jointly continuous local times \(L\) normalized relative to \(\mu\). For every starting point \(\rho\in T\),
\[
 \inf\{t\ge0:X_{[0,t]}=T\}
   = \inf\{t\ge0: L_t(x)>0\ \text{for every }x\in T\}
                         \quad \mathbb P_\rho^T\text{-a.s.}       \tag{2}
\]
The assertion concerns equality of infima, not strict positivity at the instant of cover. The singleton case is immediate. Constants in (1) may be tree- and measure-specific. For \(\mu\) not already a probability, put \(m=\mu(T)\) and use \(\mu/m\) in the ACMM probability-measure convention: the process for \(\mu/m\) is \(X_{mt}\) under the original clock, with local times \(L_{mt}\) relative to \(\mu/m\) by the occupation formula, so both infima are divided by \(m\).

Here are the precise ingredients imported from ACMM. Under (1), their Assumption 1 and Lemma 2.1 give the indicated local-time version. In [§§2.2–2.3, equations (10), (14)–(15), Proposition 2.7 and Proposition 2.9](https://arxiv.org/pdf/2410.03922v2#page=10), they take a finite reduced subtree \(K=T^{(\epsilon)}\) from a deterministic dense sequence starting at \(\rho\). At a specified time \(U=\tau_{\mathrm{cov}}^{(\epsilon)}(\delta)\) they have finished covering \(K\) and hit the point \(\Delta_\delta(X_{\tau_{\mathrm{cov}}^{(\epsilon)}})\) of \(K\) at distance \(\delta\) from the last point. Their [Corollary 2.14](https://arxiv.org/pdf/2410.03922v2#page=26) gives \(\inf_{z\in K}L_U(z)>0\) almost surely. There are countably many components of \(T\setminus K\), since each component is nonempty open in a separable real tree. The closure \(S_i\) of each meets \(K\) exactly at its attachment \(\rho_i\). Conditional on the local-time profile on \(K\), the field on \(S_i\) has the law of an \(S_i\)-indexed \(\mathrm{BESQ}^0\) with initial value \(L_U(\rho_i)\), by Proposition 2.9(b).

Their Assumption 2 asks that, at each of their countably many parameter choices, \(L_U\) either be positive everywhere or vanish identically on some nonempty open ball in \(T\). Proposition 2.7 then implies (2). We prove the required either/or for each off-skeleton field, for **every** deterministic value of its initial local time.

## 2. Pathwise simultaneous initial-value coupling

Let \(S\) be a rooted compact real tree with root \(o\) that admits a continuous tree-indexed Brownian field \(G\) rooted at zero, with covariance
\[
              \mathbb E G(x)G(y)=d(o,x\wedge y).
\]
Here \(x\wedge y\) is the last common point of the paths from \(o\) to \(x\) and \(y\). Such a field exists on \(T\) and on each compact subtree in §1. Indeed (1) implies a polynomial bound on covering numbers by the disjoint small balls around a separated net. A subtree inherits that bound up to replacing a radius by twice that radius: choose a point of the subtree in each covering ball it meets. The displayed covariance is positive definite by independent Brownian edge increments on each finite reduced subtree, and the canonical Gaussian metric is \(\sqrt{d}\). The polynomial covering bound implies continuity of a version by the usual Gaussian entropy continuity criterion.

For a fixed continuous \(G\), couple all nonnegative initial **radii** \(a\) as follows. Along any arc from \(o\), parameterized by its distance \(t\) from \(o\), set \(R_a(0)=a\), and, while \(R_a>0\), solve
\[
 R_a(t)=a+G(t)-\frac12\int_0^t \frac{ds}{R_a(s)} .                \tag{3}
\]
Absorb at the first zero, taking the zero-started field to be identically zero. In (3), notation \(G(t)\) refers to the driving function restricted to the given arc. Deterministic existence and uniqueness up to the first zero follows by solving the locally Lipschitz ordinary equation for \(R_a-G\) in the open region \(R_a>0\). Before absorption \(R_a-G\) is decreasing and bounded below by \(-\sup |G|\). Thus its limit at any finite end of the positive solution exists. If that end is not a positive terminal value at the end of the arc, continuity of \(G\) and local continuation show the limit of \(R_a\) is zero. The construction is consistent on common portions of arcs, and hence defines \(R_a(x)\) for every \(x\in S\).

The field \(R_a\) is continuous on \(S\), pathwise for every \(a\). If \(x_n\to x\), write \(b_n=x_n\wedge x\), so \(b_n\to x\) along its ancestral arc. Positivity on a short segment cannot be lost when its starting value is bounded below, the driving oscillation tends to zero and its length tends to zero: stop first at half the lower bound, on which the integrand in (3) is uniformly bounded, and use (3) to exclude this stop. Thus if \(R_a(x)>0\), the value at \(x_n\) differs from \(R_a(b_n)\) by \(o(1)\). If \(R_a(x)=0\), then
\[
      0\le R_a(x_n)\le R_a(b_n)+
             \sup_{z\in[b_n,x_n]}|G(z)-G(b_n)|\longrightarrow0;
\]
this upper bound holds even after absorption. This proves continuity in both cases.

All evaluations used here are measurable in the starting radius and the driving field. For example, on a fixed arc replace \(1/R\) by \(1/\max(R,1/k)\) in (3), solve the globally Lipschitz integral equation, and set the terminal value to zero if the solution meets \(1/k\) along the arc. For \(a>0\) the resulting value equals the actual value eventually in \(k\): if the true path stays positive it has a positive minimum, whereas a true zero forces crossing each level \(1/k<a\). For \(a=0\) use the separate zero definition. The truncated construction is measurable by continuous dependence for the unconstrained equation and the measurable minimum test on a compact interval. Countably many dense evaluations then give measurability as a continuous field. Minimum zero and existence of an identically zero open ball are measurable events by testing a countable dense set and countably many basis balls.

For any fixed \(a\), the field \(R_a^2\) has the \(S\)-indexed \(\mathrm{BESQ}^0(a^2)\) law in the [ACMM §2.3 definition](https://arxiv.org/pdf/2410.03922v2#page=17). On an arc, Itô's formula before absorption gives \(d(R_a^2)=2R_a\,dG\); at absorption the process continues as zero, extending the same identity by localization and continuity. The independent Gaussian increments on the disjoint edges of every finite reduced subtree give the exact finite Markov branching construction, with conditional independence beyond each branch point. These finite restrictions determine the law of a continuous field. This also verifies that the joint coupling uses the original BESQ normalization.

The key pathwise observation is that for \(0<a<b\), as long as the solutions driven by the same arc are both positive, their difference \(\Delta=R_b-R_a\) satisfies
\[
     \Delta(t)=b-a+\frac12\int_0^t
                         \frac{\Delta(s)}{R_a(s)R_b(s)}\,ds.
\]
In particular \(\Delta\ge b-a>0\) on the simultaneous positive interval. If \(R_b(x)=0\), the lower path must have hit zero at a point strictly before \(x\) along the ancestral arc, or this positive gap contradicts continuity as the upper path first reaches zero. The same consequence is automatic for a zero lower start. If \(v\) is such a lower-path zero ancestor, every point \(y\) with \(d(x,y)<d(x,v)\) has its ancestral arc passing through \(v\), since \(d(x,x\wedge y)\le d(x,y)\). Thus the whole ball of this radius around \(x\) is zero for the lower field. It follows that for **every fixed driving field \(G\)** there is at most one initial radius for which there is a zero but no identically zero open ball.

## 3. Remove the exceptional radius by an internal cut

We now fix a deterministic starting value \(a^2\) and prove the either/or for this specific law, not merely for almost every initial value. The case \(a=0\) is trivial. Take a fixed countable dense subset of \(S\), and let \(V\) be all points at positive rational distance from \(o\) along its ancestral arcs. Every \(x\ne o\) has some \(v\in V\) strictly between \(o\) and \(x\). Indeed take a dense point within distance less than \(d(o,x)/2\) of \(x\); the shared initial arc has positive length, on which we may choose a rational distance strictly below \(d(o,x)\).

For \(v\in V\), let \(S_v\) be the compact subtree of descendants of \(v\), including \(v\). The field of relative increments \((G(y)-G(v):y\in S_v)\) is a continuous Brownian field rooted at \(v\) and independent of the whole driving arc \([o,v]\): the covariance with any ancestral value vanishes, and the assertion for continuous Gaussian fields follows from their countable dense evaluations. Consequently, given \(R_a(v)\), the restriction is precisely the pathwise construction with that starting radius and an independent driving field. The law of \(R_a(v)^2\) on \((0,\infty)\) is atomless: at positive time \(t=d(o,v)\), a BESQ-zero variable with start \(a^2\) has Laplace transform \(\exp(-a^2\lambda/(1+2t\lambda))\), the transform of a Poisson sum of independent mean-\(2t\) exponentials. The same atomless property holds for its positive square root. The possible atom at zero gives an identically zero descendant field, so is never exceptional.

For each \(v\), Fubini with the independent relative driving field, its measurable at-most-one exceptional radius, and this atomless positive law gives the either/or on \(S_v\) almost surely. Take the countable intersection over \(v\). If the full field has a zero at \(x\), then \(x\ne o\) and some \(v\in V\) is strictly ancestral to \(x\). Thus the field on \(S_v\) must vanish on a relative open ball. This ball contains a point \(y\ne v\) and a smaller ball about \(y\) that is open in the full tree: shrink its radius below \(d(y,v)\), since every path from \(y\) to the complement of \(S_v\) passes through \(v\). To justify the first assertion, a relative ball centered at \(v\) contains positive-length initial points of the path from \(v\) to \(x\). This proves the desired zero-ball dichotomy under every deterministic initial value.

## 4. Deduction and stable trees

Return to \(U\) and \(K\) from §1. Conditional on the local-time profile on \(K\), the dichotomy applies to every \(S_i\) by Proposition 2.9(b) and §3, with its prescribed attachment level. Since there are only countably many \(i\), all such dichotomies hold simultaneously almost surely. If any zero occurs, then by strict positivity on \(K\) it belongs to some off-skeleton component. The resulting relative zero ball in its closure contains a smaller full-tree open zero ball, since its attachment \(\rho_i\) is the only exit to the rest of the tree and has positive local time. Otherwise the field is positive everywhere. This is precisely ACMM Assumption 2, so their Proposition 2.7 proves (2). The argument applies with any deterministic \(\rho\) chosen as root, not just with a mass-typical starting point.

For the normalized \(\gamma\)-stable tree with \(1<\gamma\le2\) and its canonical mass measure, [Duquesne–Wang, *Exceptionally small balls in stable trees*, Theorem 1.2 and the sentence following Corollary 1.5](https://arxiv.org/pdf/1111.3465#page=4) give an almost-sure lower bound of order \(r^{\gamma/(\gamma-1)}(\log(1/r))^{-1/(\gamma-1)}\) on the smallest ball mass as \(r\downarrow0\), also under the normalized lifetime-one law. Condition (1) follows with any \(\eta>\gamma/(\gamma-1)\); for radii bounded away from zero use the lower bound at any fixed sufficiently small radius and monotonicity. Thus (2) holds on almost every stable tree, with arbitrary starting point. The same deterministic conclusion applies to non-random compact measured real trees satisfying (1), with no decomposition assumption.