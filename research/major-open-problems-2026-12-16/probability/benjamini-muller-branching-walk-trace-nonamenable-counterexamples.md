# Nonamenable branching-walk traces on growing-degree trees

[Benjamini–Müller, *On the trace of branching random walks*, Groups Geom. Dyn. **6** (2012), §4.2, p. 244](https://ems.press/content/serial-article-files/29618?nt=1#page=14) asks in Question 4.4 whether the trace simple random walk has spectral radius one and whether the trace is amenable. Their Conjecture 4.6 in the same section asserts that every nontrivial branching random walk on almost every trace of a transient branching random walk is strongly recurrent. Their unrestricted, locally finite extensions are false. For every integer \(k\ge2\) there is a deterministic locally finite unweighted tree carrying a locally transient branching random walk with precisely \(k\) children per particle, whose trace almost surely consists of a finite core with finitely many full infinite rooted \(k\)-ary trees attached. In particular its trace is almost surely nonamenable and has spectral radius strictly less than one. Also, one fixed nontrivial testing offspring law is locally transient on a positive-probability event of that trace law.

This example has unbounded base degree. Section 4.2 introduces the general graphs under discussion as having bounded degrees, so the example does not settle that bounded-degree interpretation of either statement. The unimodular positive result in [Benjamini–Müller, Corollary 3.8](https://ems.press/content/serial-article-files/29618?nt=1#page=11) is untouched. Nor is the older [2007 Benjamini–Gurel-Gurevich–Lyons](https://rdlyons.pages.iu.edu/pdf/AOP0204.pdf#page=1) conjecture about a testing branching walk **with the same offspring law** refuted here: the testing law in the last paragraph has smaller mean. Targeted searches for Question 4.4, Conjecture 4.6 and image trees on rapidly growing-degree bases did not locate this counterexample.

## 1. Radial escape of all particles

Take a spherically symmetric rooted tree with degree \(d_j\) at depth \(j\ge0\), with integers \(d_j\ge D k^{6j}\) for a single large \(D\). At the root all \(d_0\) neighbours are children; at other levels one neighbour is the parent. Let \(R_n\) be the radial chain of one simple random walk. Put \(a=(4k)^{-2}\), and take \(D^{-1}\le a^2\). At every position \(j\), the inward probability is at most \(a^2\), so
\[
  \mathbb E_j[a^{R_1-j}]\le 2a,\qquad
  \mathbb E_0[a^{R_n}]\le(2a)^n .
\]
The usual induction over generations gives the many-to-one identity: expected number of generation-\(n\) particles with radial location in \(A\) is \(k^n\Pr(R_n\in A)\). Thus the probability that **some** generation-\(n\) particle has depth below \(n/2\) is at most
\[
 k^n a^{-n/2}(2a)^n=(2k\sqrt a)^n=2^{-n}.
\]
Almost surely, eventually every particle lies at depth at least half its generation. This simultaneously proves local transience and bounds the chronological opportunities for a high-level error: for all sufficiently large \(j\), a move out of depth \(j\) must start in a generation at most \(2j\). Earlier exceptional generations only reached bounded depth.

## 2. Eventual embedding of the genealogy

Expose all particle moves in generation order, with an arbitrary fixed lexicographic order within a generation. Mark a move from \(v\) at level \(j\) if it goes inward or chooses an outward edge that an earlier exposed move from \(v\) has already used. Only moves out of that very vertex count as repetitions in this definition. Among the first \(2j+1\) generations of moves (through the production of generation \(2j+1\)), the total number of moves **at all depths** is at most
\[
 M_j=\sum_{\ell=1}^{2j+1} k^\ell\le C_k k^{2j+1}.
\]
At each of these reveals, conditional on its labelled parent being at depth \(j\) and on the entire previous exposure, the move independently chooses a uniform neighbour of that parent. At most \(1+M_j\) of those neighbours can cause a mark. A conditional union bound therefore gives
\[
 \Pr(\text{some marked move out of level \(j\) among those reveals})
      \le M_j(1+M_j)/d_j.
\]
This is summable in \(j\). By Borel–Cantelli and §1, almost surely for all sufficiently large \(j\) there is never a marked move out of level \(j\), at any time.

The trace is a connected subtree of the base. Beyond these finitely many levels every edge used is outward and traversed only once. Each visited vertex sufficiently far out is entered exactly once, through its unique parent (no inward return is allowed there), so there is exactly one particle at it throughout the entire branching process. Its \(k\) children visit \(k\) distinct outward neighbours, and those are exactly its trace children. There are finitely many vertices at any fixed depth, proving the asserted finite-core description. At least one infinite tail exists, since the genealogy survives and §1 forces vertices arbitrarily far out.

For a finite set \(S\) of trace vertices, orient the edges away from the original root. Writing \(K\) for the finite initial core, the number of boundary edges with tail in \(S\setminus K\) is at least \((k-1)|S\setminus K|\): those vertices have \(k\) outward edges each, all ending outside \(K\), and the number of internal edges they induce is at most \(|S\setminus K|\). For \(|S|\ge 2|K|\) this bounds the boundary by a fixed positive multiple of \(|S|\); for smaller nonempty \(S\), connectedness of the infinite trace supplies at least one boundary edge. The trace has bounded degrees (the finite core may set the bound). Hence its normalized edge isoperimetric constant is positive. The usual spectral Cheeger bound gives top SRW spectrum strictly below one, and bipartiteness of this tree gives the same bound on absolute spectral radius. Thus both properties in Question 4.4 fail in the unrestricted, locally finite extension.

## 3. One fixed different testing law

The trace is exactly the full rooted \(k\)-ary tree with positive probability. Conditional on no inward or repeated-child move through generation \(n\), there are \(k^n\) particles at distinct vertices of depth \(n\). A union bound over the next generation gives failure probability at most \(k^n(k+\binom k2)/d_n\), since a specified child goes inward with probability at most \(1/d_n\) and a specified pair choose the same neighbour with probability \(1/d_n\). The sum over \(n\) is finite. Increase \(D\) so each term is at most \(1/2\). The product of one minus these bounds is positive and bounds the probability of no failure at any generation. This event also makes the trace isomorphism immediate, with no pruning.

Choose a fixed testing offspring law supported on \(\{1,2\}\) with mean \(m'\) satisfying \(1<m'<\min\{2,(k+1)/(2\sqrt{k})\}\). For SRW on the full rooted \(k\)-ary tree let \(h(v)=k^{-|v|/2}\). Then \(Ph/h=2\sqrt{k}/(k+1)\) off the root and \(Ph/h=1/\sqrt{k}\) at the root, so \(p^n(v,v)\le (2\sqrt{k}/(k+1))^n\) for every \(v\) by iterating the positive superharmonic inequality. The testing BRW started at the trace root consequently has finite expected total visits to that root, by the many-to-one identity and \(m'2\sqrt{k}/(k+1)<1\). It is locally transient, not strongly recurrent, on the positive-probability exact-tree event. This refutes the unrestricted, locally finite extension of the strengthened 2012 Conjecture 4.6, without asserting anything about testing with mean \(k\).
