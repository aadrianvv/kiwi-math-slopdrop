# The thin-cluster lower-volume tail in planar critical percolation

*Research draft. Independently checked; no external peer review.*

Use site percolation on the triangular lattice in lattice-basis coordinates. Let \(B_n\) be the supremum-norm lattice box, \(A_n=\{0\leftrightarrow\partial B_n\}\), \(V=|C(0)|\) in the whole lattice, and \(V_n^0=|C_{B_n}(0)|\) for the cluster using only paths in \(B_n\). Write \(\pi_1(r)=\mathbb P_{1/2}(A_r)\) and \(M(r)=r^2\pi_1(r)\).

For mass thresholds \(v=v_n\) with \(v/n\to\infty\) and \(\lambda=v/M(n)\to0\), let \(r=r(n,v)\) be the smallest positive integer with \(r\pi_1(r)\ge v/n\). Then \(r\to\infty,\ r/n\to0\), and at criticality
\[
  \boxed{\quad -\log\mathbb P_{1/2}(V\le v\mid A_n)\asymp n/r,
       \qquad
       -\log\mathbb P_{1/2}(V_n^0\le v\mid A_n)\asymp n/r .\quad}        \tag{1}
\]
In particular either logarithm is \(\lambda^{-48/43+o(1)}\) in this joint regime, and the same exponent holds in the iterated small-\(\lambda\) regime. [Chatterjee–Hanson–Sosoe, Communications in Mathematical Physics (2023), §1.2.1, p. 9 of the author PDF](https://shirshendu.ccny.cuny.edu/PDF%20Files/SubcritHighDimPerc.pdf#page=9) print the exponent \(-43/48\) in this conditional probability for the **whole** origin cluster, describing an RSW proof but noting that they did not know a literature reference. The displayed reciprocal appears to be a typo: the calculation below derives the scale before taking any exponent. Their own high-dimensional \(-1/3\) result is separate and unchanged. The contribution here is a uniform two-sided estimate in the planar mesoscopic range, not a claim about a new conjecture hidden behind a typographical error.

The same estimate (1), with \(\mathbb P_p\) in place of \(\mathbb P_{1/2}\), holds along arbitrary near-critical sequences for which \(r/L(p)\to0\), including \(n/L(p)\to\infty\). Here \(L(p)\) is a fixed-threshold triangular characteristic length, taken symmetrically for \(p\) and \(1-p\), with \(L(1/2)=\infty\). When \(p>1/2\), \(V=\infty\) is allowed, and is not included in \(V\le v\). There is no assertion at a thin scale comparable to or above \(L(p)\).

## 1. Uniform inputs at the thin scale

Use RSW for fixed-aspect rectangles and the near-critical one-arm comparison up to \(L(p)\), as in [Nolin, arXiv:0711.4948, §§3, 6, Theorem 26 (6.1)](https://arxiv.org/pdf/0711.4948#page=38). We will only apply these comparisons in boxes of a fixed constant times \(r\) unless a smaller radius is specified. The critical ratios satisfy \(\pi_1(\lfloor tr\rfloor)/\pi_1(r)\to t^{-5/48}\) at every fixed \(t>0\), by [Garban–Pete–Schramm, §5.2, one-arm analogue of the ratio theorem](https://arxiv.org/pdf/1008.1378#page=70). In particular Potter bounds apply; for any chosen \(\alpha>5/48\) there is a uniform upper bound \(C(r/(s\vee1))^\alpha\) on \(\pi_1(s)/\pi_1(r)\) when \(1\le s\le r\).

The local mass input is the annular crossing lemma proved in [the exact-mass spatial theorem, §4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/9b1228d13875113e691e038a19d70550a8d4da9e/research/major-open-problems-2026-12-16/probability/stauffer-exact-mass-conditioned-cluster-shape.md), based on [R404 FISHER §§2–3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/FISHER.md). In the normalization here it says: for any \(\epsilon>0\) there is \(b=b(\epsilon)>0\) such that, when \(r\) is large and \(100r<L(p)\), with probability at least \(1-\epsilon\) every component in \(B_{40r}(z)\) meeting \(B_{2r}(z)\) and layer \(20r\) has at least \(bM(r)\) sites. The proof uses the lowest representatives in four fixed-shape crossing rectangles, gives each representative many independent chances to attach an open reservoir circuit at a small fixed fraction of \(r\), and then uses independent interiors and the one-/two-point moment bounds. The lowest-crossing selection is revealed on/below its path; a uniform bound on the expected number of representatives follows by BK and blocking RSW. All these estimates need comparisons only up to \(40r+O(1)\). The same proof is uniform for both signs of \(p-1/2\), including in the present regime \(r/L(p)\to0\) (use the stated one-arm comparisons and fixed-scale RSW); no independence from an already exposed global cluster is assumed. The geometric upper-bound argument below extends that note's **fixed multiple of \(M(r)\)** volume cutoff to a sufficiently small **linear multiple of \((n/r)M(r)\)**.

## 2. Small-volume upper probability

For \(n/r\) and \(r\) large with \(100r<L(p)\), there are absolute positive constants \(c_0,c,C\) such that
\[
 \mathbb P_p\big(A_n,\ V_n^0\le c_0(n/r)M(r)\big)
                   \le C\pi_1(r)e^{-c n/r}.                               \tag{2}
\]
Tile by half-open \(r\)-cells with centers in \(r\mathbb Z^2\) and mark each center good by the local mass input. Follow any open path from 0 to layer \(n\), stopped at its first hit of that layer. Loop erase its sequence of cells after deleting consecutive duplicates; the resulting coarse path is self-avoiding, has at least \(n/r-O(1)\) steps, and obeys the eight-neighbor rule. Keep the first \(m=\lfloor n/(4r)\rfloor\) steps. At each visited cell its original path vertex lies within \(B_{2r}(z)\). Its suffix to layer \(n\) leaves \(B_{20r}(z)\), so a good cell contributes \(bM(r)\) vertices to the full stopped-box cluster. All its test box lies inside \(B_n\) for sufficiently large \(n/r\). A site can be counted at most \(J\) times, where \(J\) is the absolute overlap number of the boxes \(B_{40r}(z)\) on the coarse lattice. Thus at most \(Jc_0 n/(br)\) of the selected centers are good under the tested mass constraint. Choose \(c_0\) small enough compared with \(b/J\) that at least \(3m/4\) are bad.

Discard a bounded number of centers near 0 so that all remaining local tests avoid the sites of the root arm \(A_{\lfloor r/16\rfloor}\). Color coarse centers by their two residues modulo 100. Same-color test boxes are disjoint, and at least \((3m/4-O(1))/100^2\) bad centers have one common color. For each of at most \(8^m\) prefixes and \(2^{m+1}\) chosen subsets, their independent bad probabilities contribute the corresponding power of \(\epsilon\), independently also of \(A_{\lfloor r/16\rfloor}\). Choose \(\epsilon\) sufficiently small once and for all, then choose \(b,c_0\) in that order. The root arm has probability at most \(C\pi_1(r)\), which preserves the prefactor in (2). The bound for \(V\) follows since \(V\ge V_n^0\).

## 3. Walled corridor, full external cluster, and its mass

With the same scale restrictions, we claim that for suitable constants \(C_0,C,c>0\),
\[
 \mathbb P_p\big(A_n,\ V\le C_0(n/r)M(r)\big)
                   \ge c\pi_1(r)e^{-C n/r}.                               \tag{3}
\]
First construct a raw event as follows (round all lines, leaving fixed fractional margins). Along \(y=0\) use the thin core \([-r/16,n+r]\times[-r/16,r/16]\) and require an open left-right crossing. Near the root require the arm \(A_{\lfloor r/3\rfloor}\) and an open circuit between radii \(r/8\) and \(r/4\). Both the root arm and the long open crossing meet the circuit, since the crossing begins inside \(B_{r/8}\) and leaves \(B_{r/4}\). All open requirements are increasing. On the outside, require a **closed** circuit enclosing this core and \(B_{r/3}\), in the union of the top and bottom strips \(r\le |y|\le2r\) and the two terminal strips \(-2r\le x\le-r\), \(n+2r\le x\le n+3r\) of the big rectangle. Require the two long closed crossings and the two transverse closed end caps, using their corner overlaps. The crosscut intersections make a closed surrounding circuit, not just two side walls. In particular the far cap is beyond the target layer \(n\); this confines the **whole** open root cluster to the big rectangle and permits \(A_n\). The open and closed supports are disjoint. RSW gluing in chains of boxes of side comparable to \(r\), and Harris within each color, give probability at least \(c\pi_1(r)e^{-C_1 n/r}\) for the raw event. Only short-box RSW is used even if \(n/L(p)\) is large.

Every vertex of that whole cluster has an open arm to radius \(r/10\): one of the root and a vertex on layer \(n\) is sufficiently far away. Cover the big rectangle by \(O(n/r)\) disjoint \(r\)-cells, and in each let \(Y_i\) count the vertices having such an arm, decided in the cell with an \(r/10+O(1)\) enlargement. Then \(V\le\sum_iY_i\) on the raw event. We bound that sum's unconditional transform *with* the necessary root arm, so a conditioning on the raw event never has to preserve a product law.

Here is the anchored moment estimate used for the few cells near the root. Let \(Y\) count such arm vertices in a fixed multiple of \(B_r(0)\), and let \(A=A_{\lfloor r/3\rfloor}\). For small fixed \(t>0\), uniformly at the thin scales,
\[
 \mathbb E_p[e^{tY/M(r)};A]\le C\pi_1(r),
 \qquad \mathbb E_p e^{tY/M(r)}\le C.                                      \tag{4}
\]
Use any \(5/48<\alpha<1\). Given \(j\) distinct arm-test vertices other than 0, include the root as vertex zero in the anchored case. For each of these vertices use an arm neighborhood of radius a fixed small fraction of its nearest-neighbor distance, truncated above at \(r/10\). The neighborhoods are disjoint; at microscopic distances use the trivial bound for the vertex, choosing the constants to cover that case. Near-critical arm comparison and the critical ratio bounds show that the joint probability is at most \(\pi_1(r)^{j+1}\) times \(C^{j+1}\) times a product, over the vertices \(i\), of factors
\[
 1+\sum_{h\ne i} \Big(\frac{r}{\|x_i-x_h\|\vee1}\Big)^\alpha .
\]
Without vertex zero the same estimate has \(j\) factors and \(\pi_1(r)^j\). Expand those products into at most \((j+1)^{j+1}\le C^j j!\) directed diagrams with at most one outgoing edge at every vertex (the anchored factor with no edge contributes one). With the \(r^{-2}\) counting measure on the containing box every kernel row has a uniform \(L^1\) and \(L^2\) bound, since \(2\alpha<2\). Sum tree leaves successively. On every remaining directed cycle sum one vertex by Cauchy–Schwarz and then sum the remaining tree. For a component with vertex zero held fixed, sum leaves other than zero; if there is a cycle choose a cycle vertex off zero and off the point where its retained branch to zero attaches. Such a choice always exists: if zero is on the cycle it is the only fixed vertex of the cycle, otherwise there is just one retained branch to zero, and every cycle has length at least two. This yields exactly the same \(C^{j+1}\) bound on the normalized diagram sums. The resulting anchored factorial moments are at most \(\pi_1(r) C^{j+1} j! M(r)^j\), with the unanchored bound obtained by removing the prefactor. The possible count of vertex zero costs a factor at most \(e^{t/M(r)}\). Summing the factorial moment expansion in \(e^{t/M(r)}-1\) proves (4).

Group all the \(O(1)\) cells whose enlarged supports meet the root arm into one set and apply the anchored (4). The remaining cells split into a fixed number of residue classes with disjoint enlarged supports within a class; every one of those supports avoids the root-arm event. Apply Hölder between classes under \(\mathbb P_p(\,\cdot\,\mid A)\), use (4) and \(\mathbb P_p(A)\asymp\pi_1(r)\) for the root class, and use independence and unanchored (4) inside each remaining class. Reducing the fixed tilt if needed gives
\[
 \mathbb E_p\!\left[\exp\!\left(\frac{t'}{M(r)}\sum_iY_i\right);A\right]
                      \le C\pi_1(r)e^{C_2 n/r}.
\]
It follows that the intersection of the raw event with \(\sum_iY_i>C_0(n/r)M(r)\) has probability at most \(\tfrac12 c\pi_1(r)e^{-C_1 n/r}\) for a sufficiently large \(C_0\) (keep \(t'\) fixed). Subtracting proves (3). The root prefactor survives without requiring independence between the raw corridor and the mass cutoff.

## 4. Inversion and conditioning over distances beyond \(L(p)\)

The function \(f(r)=r\pi_1(r)\) is regularly varying of index \(43/48\). For the first level \(r=r(n,v)\), monotonicity of \(\pi_1\) implies \(f(r)\le r f(r-1)/(r-1)\) for \(r>1\), hence \(nf(r)\sim v\). The hypotheses imply \(r\to\infty\); for every fixed \(\delta>0\), \(f(\lfloor\delta n\rfloor)/f(n)\to\delta^{43/48}\) and \(v/(nf(n))=\lambda\to0\), so \(r/n\to0\). Use (2) at a sufficiently large fixed multiple of \(r\) so its upper-test mass is at least \(v\), and (3) at a sufficiently small fixed multiple so its lower-test mass is at most \(v\). Regular variation guarantees these choices. Their two \(\pi_1\) prefactors are comparable to \(\pi_1(r)\). Since \(V_n^0\le V\), the same pair of bounds brackets both probabilities.

For the conditional lower bound, \(\mathbb P_p(A_n)\le\mathbb P_p(A_r)\le C\pi_1(r)\) by the local comparison. For the conditional upper bound take \(s=\min(n,\lfloor L(p)/100\rfloor)\), or \(s=n\) at criticality. The open part of the corridor construction, with width comparable to \(s\) and no closed frame, gives
\[
                         \mathbb P_p(A_n)\ge c\pi_1(s)e^{-C n/s}.
\]
Indeed the root arm and open circuit have the local RSW/near-critical cost at scale \(s\), and the rest is a chain of independent or positively associated fixed-aspect requests at that scale. Here \(r/s\to0\) by hypothesis. Thus \(n/s=o(n/r)\), and the logarithm of \(\pi_1(r)/\pi_1(s)\) is \(O(\log(s/r))=o(n/r)\) by Potter's bound. Dividing by the denominator in (2) preserves its exponential order and proves (1).

Finally \(f(r)/f(n)\sim\lambda\) and Potter's two power bounds at the arbitrary relative scales \(r,n\) give \(\log(1/\lambda)/\log(n/r)\to43/48\). This is why the exponent for the probability's negative logarithm is the inverse \(48/43\), not \(43/48\). Physically the volume along a tube with \(n/r\) cells is \(nr\,\pi_1(r)\); the linear cell count is the probability cost. No exact exponential coefficient is claimed.

## Supporting local mass estimate

See the [reviewed R404 extension, §4](../r404-near-critical-cluster-profile/supporting/stauffer-exact-mass-conditioned-cluster-shape.md) for the local mass input. No separate count of that supporting theorem.
