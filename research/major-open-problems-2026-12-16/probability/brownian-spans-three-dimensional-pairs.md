# Double-time sets of three-dimensional walks converge to Brownian double-time sets

17 December 2026. Research draft, independently proof-checked.

This is separate from the one-dimensional pathwise theorem and from the higher-dimensional count at mesoscopic lengths.

**Theorem.** Let \(S\) be simple symmetric nearest-neighbor walk on \(\mathbb Z^3\), and let
\[
 {\cal D}_N=\{(i/N,j/N):0\le i\le j\le N,\ S_i=S_j\}.
\]
Then \({\cal D}_N\) converges in distribution in the Hausdorff metric to
\[
 {\cal D}(B)=\{(s,t):0\le s\le t\le1,\ B_s=B_t\}
\]
for standard three-dimensional Brownian motion. This holds jointly with the usual diffusively rescaled walk path and with the projections onto the lag axis. More precisely the coupled pair-set distance tends to zero in probability under a walk/Brownian strong approximation. This is an analogue in dimension three of the one-dimensional Conjecture 3.12 of [Evans–Pitman–Tang](https://arxiv.org/pdf/1506.02021#page=13), not a claim that the latter was posed in dimension three. The two-dimensional version is a direct consequence of the known planar no-touching theorem, recalled separately below.

## 1. Imported estimates and the coupling

Write \(S(u)\) for the interpolated walk in the time convention of one edge per \(1/3\) unit of time. By the multidimensional strong approximation for this walk (as stated in [Gao–Li–Panov–Shiraishi, Theorem 3.4](https://arxiv.org/pdf/2310.09592#page=8)), we may put \(S\) together with standard Brownian motion \(W\) so that
\[
 \mathbb P\left(\sup_{0\le u\le N/3}\|S(u)-W(u)\|>C\log N\right)=o(1).
 \tag{1}
\]
When referencing \(S_i\) we still mean the discrete step index, so \(S(i/3)=S_i\). Put \(B_N(t)=\sqrt{3/N}\,W(Nt/3)\); its law on \([0,1]\) is that of \(B\) for every \(N\). We use (1) only to compare two full paths on a high-probability event and **never** condition the Markov property on the event or on the Brownian path.

The second input is [Lawler, *Cut times for simple random walk* (1996), Lemma 2.6](https://emis.de/ft/42354#page=10). In the case used here, take a target simple walk started at 0 and stopped at first exit from the radius-\(2R\) ball. Fix any \(M<\infty\) and a proximity exponent \(\epsilon=1/2\) (the constant \(b\) of that lemma can be 1). Except on a target-path event of probability at most \(C_M R^{-M}\), an independent query walk from any lattice \(y\) with \(\|y\|\le R\) and distance at most \(R^{1/2}\) to the stopped target misses that target before its own exit from the same radius-\(2R\) ball with conditional probability at most \(R^{-\eta}\), for some \(\eta>0\) depending on this fixed choice. The supremum in the lemma is over all such starting \(y\), and the good event depends only on the stopped target. This is the discrete freezing estimate in [Gao–Li–Panov–Shiraishi, Lemma 3.2](https://arxiv.org/pdf/2310.09592#page=7), here using Lawler's original linear radius convention.

Uniformly over starts in that ball, the chance of taking more than \(l\) steps to exit is at most \(C e^{-c l/R^2}\): \(\|S_k\|^2-k\) and optional stopping at a truncated exit first give a mean exit time at most \((2R+1)^2\), and the Markov property at successive blocks of twice that length gives the tail. This also handles an arbitrary lattice center by translation.

## 2. One time rectangle: Brownian hits are retained

Fix closed intervals \(I,J\subset[0,1]\) with \(I\) strictly before \(J\), and closed smaller intervals \(I_0\subset\operatorname{int}I\), \(J_0\subset\operatorname{int}J\). Choose intermediate closed intervals \(I_1,J_1\) with \(I_0\subset\operatorname{int}I_1\subset I_1\subset\operatorname{int}I\), and similarly for \(J_0,J_1,J\). All time margins used below are fixed and strictly positive. We show
\[
 \mathbb P\big({\cal D}(B_N)\cap(I_0\times J_0)\ne\varnothing,\
                {\cal D}_N\cap(I\times J)=\varnothing\big)\to0 .
 \tag{2}
\]

Take \(R=\lfloor N^{1/4}\rfloor\). For each deterministic grid index \(i\) in \(I_1\), regard the segment of the actual walk from \(S_i\) until its first exit from the ball of radius \(2R\) centered at \(S_i\) as a potential target. Call it good if it satisfies Lawler's freezing estimate and the exit occurs by the end of \(I\). For each \(i\) the translated post-\(i\) walk has exactly the required marginal law. By the positive remaining time margin, the exit tail and a union bound over at most \(N+1\) indices show that all the targets are good with probability \(1-o(1)\), using \(M>8\), say. No independence of targets is used. Importantly, goodness of this whole family is determined by the discrete walk up to the end of \(I\): if an exit has not occurred by then, that target fails the definition; for every exited target, the entire segment used by the estimate is already known.

On (1), a Brownian double pair in \(I_0\times J_0\) gives two walk grid vertices in \(I_1,J_1\) within \(L_N=2C\log N+2\) of each other in unscaled lattice units, by rounding to nearby interpolation endpoints. The margins guarantee the rounded times are in \(I_1,J_1\). In the walk's own filtration let \(\tau\) be the first grid step in \(J_1\) within \(L_N\) of some \(S_i\) with grid time \(i/N\in I_1\) (set \(\tau=\infty\) if none). This is a stopping time since all candidate centers are in the past. If \(\tau<\infty\), choose the first eligible \(i\) deterministically using the available history. On the good-target event \(S_\tau\) is within \(R^{1/2}\) of this chosen target (in fact of its first point) and inside its radius-\(R\) ball. The walk after \(\tau\), conditional on its past, is a fresh walk from \(S_\tau\), so it misses that known target before leaving its radius-\(2R\) ball with conditional probability at most \(R^{-\eta}\). Uniformly, its own exit occurs by the end of \(J\) except with probability \(C\exp(-cN/R^2)\), by the \(J_1\)-to-\(J\) time margin. Thus, outside a probability tending to zero, a near hit as above gives a genuine lattice equality with earlier index inside \(I\) and later index inside \(J\). This uses only the walk filtration and the previously known good targets. In particular the inference remains valid when we bound the event that the Brownian pair exists by the union of (1)'s failure and the unconditional walk near-hit failure. This proves (2).

## 3. Hausdorff convergence in the coupled model

For the upper Hausdorff inclusion, cover the time triangle by finitely many closed boxes of diameter smaller than any fixed tolerance. If a box meets \({\cal D}_N\) under a uniform approximation error \(o(1)\), then the minimum of \(\|B_N(s)-B_N(t)\|\) on that box's intersection with the triangle is \(o(1)\). If the box is disjoint from \({\cal D}(B_N)\), the minimum is strictly positive. Since \(B_N\) has a fixed law, the probability that its box minimum lies in \((0,\delta]\) tends to zero as \(\delta\downarrow0\), without any atomlessness assumption at zero. Take a finite union over boxes and use (1).

For the lower inclusion, diagonal pairs are approximated by diagonal grid pairs, and pairs sufficiently near the diagonal are within the prescribed tolerance of those pairs. Almost surely there is no off-diagonal Brownian double pair at a deterministic endpoint 0 or 1: points are polar for Brownian motion in dimension three, and the reversed increments \(W(1)-W(1-t)\) have the Brownian law. Compactness then shows that for any fixed lower bound on the separation \(t-s\), the probability of a Brownian double pair with one time within distance \(b\) of an endpoint tends to zero as \(b\downarrow0\). This bound is uniform in \(N\) for \(B_N\) because its law is fixed. On the remaining compact interior region away from the diagonal, use a finite cover by \(I_0\times J_0\) as in §2, with corresponding \(I\times J\) of diameter at most the prescribed tolerance. A finite union of (2) provides a nearby discrete pair for every Brownian pair in this region. Letting the endpoint error tend to zero proves the lower inclusion in probability.

Both inclusions hold on the same coupling, jointly with (1). The continuous projection \((s,t)\mapsto t-s\) gives the lag-set limit as claimed.

## 4. Adjacent dimensions

In dimension two the analogous **pathwise continuity** assertion for interpolated double-time sets follows directly from [van de Brug–Camia–Lis, Definition 3.1 and Theorem 5.1](https://link.springer.com/article/10.1007/s00440-015-0666-0): planar Brownian motion has no touchings. To apply that result, for an off-diagonal Brownian equality pick arbitrarily small, disjoint time neighborhoods. Almost surely the times are interior and the path is nonconstant on each side inside each neighborhood. Choose a spatial radius so small that the path exits its ball before reaching either end of each of those neighborhoods; this remains so for close uniform approximants. Absence of a touching at the given pair guarantees that the two approximating local arcs intersect for every sufficiently close uniform approximant. This is the desired lower Hausdorff inclusion; the upper inclusion follows from uniform convergence and compactness. For a lattice nearest-neighbor interpolation in any dimension, two equal-location arcs share a grid vertex within one step of each time: two unit coordinate edges can intersect only at a common endpoint or along a coincident edge. Thus interpolation-to-grid rounding and Donsker give the planar claim. This planar argument is a direct use of the cited no-touching theorem, not a new no-touching result.

For \(d\ge4\), Brownian motion has no off-diagonal double pairs almost surely, and the corresponding lattice-pair limit is just the diagonal, as follows from the automatic upper inclusion and the ever-present diagonal grid. The genuinely different step above is the probabilistic lower inclusion in \(d=3\), where uniform perturbations of arbitrary continuous paths need not retain intersecting pairs.
