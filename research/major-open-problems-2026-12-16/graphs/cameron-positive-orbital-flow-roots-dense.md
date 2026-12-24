# Positive orbital flow roots are dense: Cameron Problem 72

Proposed proof, not externally refereed. **Real univariate orbital flow roots of simple connected bridgeless planar graphs are dense in \([0,3]\), and those of simple connected bridgeless graphs are dense in \([0,4]\).** In particular the answer to [Peter Cameron's Old Problem 72(2)](https://cameroncounts.github.io/web/QM/oldprob.html) (author-list snapshot dated 31 August 2013) is yes. The [Cameron–Kayibi 2007 Theorem 3.1 and following discussion](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/orbitalroots.pdf#page=8) already give the symmetric-copy construction and density on the negative line; their parallel-edge base gave reciprocal-integer limit points in the positive interval. We credit that mechanism and replace the base by explicit amplified planar duals. Also, the real upper suprema for nonzero ordinary and univariate orbital flow polynomials are exactly equal, which reduces Problem 72(1) to the longstanding ordinary upper-bound problem without assuming or proving such a bound.

## 1. Multisets of flows on rooted copies

For a graph \(H\) write \(f_H(x)\) for its ordinary nowhere-zero flow polynomial. Fix one vertex in a connected \(H\) and identify that vertex in \(N\) disjoint labeled copies of \(H\), obtaining \(W_N(H)\). There is a symmetric group \(S_N\) of automorphisms permuting the copies labelwise. Use the same orientation on every copy. A global flow restricts to an actual flow on every copy: at the identified vertex its restriction satisfies conservation by summing the equations at all its other vertices. Conversely independently chosen flows on the copies combine to a global flow. Thus orbits of nowhere-zero flows correspond exactly to multisets of \(N\) rooted-copy flows, with repeats allowed. At positive integer orders \(k\) coprime to \(N!\), and hence as an identity of polynomials, this gives
\[
 {\rm OF}^{1}_{W_N(H),S_N}(x)
 ={1\over N!}\prod_{j=0}^{N-1}\bigl(f_H(x)+j\bigr).
\tag{1}
\]
Every solution of \(f_H(x)=-j\) for \(j\ge0\) integer is consequently an orbital root as soon as \(N>j\). Wedges preserve connectedness, bridgelessness and planarity when present. Wedges at one vertex also multiply ordinary flow polynomials by the same conservation argument. Uniformly subdividing every edge into a length-three path (with its own new vertices, also for loops) preserves the flow count by conservation at the new vertices of degree two, preserves planarity when present, and makes the graph simple. This can be done before copying, with no change of the group action in (1).

## 2. Filling the positive intervals

From a plane triangle, insert \(m\) vertices successively in triangular faces, joining each to the three corner vertices. The chromatic polynomial of this stacked plane triangulation is \(x(x-1)(x-2)(x-3)^m\): at integer colors, each new vertex must avoid the three distinct colors of its corner vertices. Its plane dual \(H_m\) is bridgeless and, by ordinary plane duality, has
\[
 f_{H_m}(x)=(x-1)(x-2)(x-3)^m .
\tag{2}
\]
On any fixed closed subinterval \([u,v]\subset(0,1)\) with \(u<v\), this is negative for odd \(m\), and its absolute values at the two endpoints grow unboundedly with a ratio tending to infinity, since \(3-u>3-v>1\). For all sufficiently large odd \(m\) its endpoints enclose a negative integer. Continuity and (1) place an orbital root strictly between \(u,v\). The same argument uses even \(m\) for any closed subinterval of \((1,2)\), where (2) is again negative and \(3-u>3-v>1\). This proves the literal requested \([0,1]\) density, including endpoints as limits.

For \((2,3)\), take the fixed planar \(H_1\), whose polynomial is negative throughout that interval. Wedge it with \(m\) cycles: each contributes \(x-1\), so the new polynomial is \(f_{H_1}(x)(x-1)^m\). On any \([u,v]\subset(2,3)\) its negative endpoint values now separate without bound because \(v-1>u-1>1\). This fills \((2,3)\) by (1) with planar witnesses. For \((3,4)\) use the Petersen graph in place of \(H_1\), with
\[
 f_{\rm Pet}(x)=(x-1)(x-2)(x-3)(x-4)(x^2-5x+10)<0
 \quad(3<x<4)
\]
as recorded by [Jacobsen–Salas, §1, PDF p. 3](https://arxiv.org/pdf/1009.4062#page=3). Wedges with cycles again make any subinterval contain a negative integer level, proving the general \([0,4]\) assertion. These are density statements, not claims that these intervals are maximal.

## 3. What orbital symmetry can change at the upper end

For \(g\in G\), use the multigraph on vertex-orbits and edge-orbits of \(\langle g\rangle\), keeping each individual edge-orbit as an edge, so parallel edges and loops are allowed. Call an edge-orbit reversed if the first power of \(g\) that fixes its unoriented edge swaps that edge's two incidences. For group orders \(k=|A|\) coprime to \(|G|\), a reversed edge-orbit forces a zero value on every \(g\)-fixed flow: its representative equals its negative, and \(A\) has odd order since \(g\) has even order in this case. That entire fixed nowhere-zero count is zero.

Otherwise orient edges coherently along each orbit, and write \(a_E\) for the common value on an edge-orbit \(E\). The sum of all conservation equations in a vertex-orbit is exactly the ordinary conservation equation in the orbit multigraph in the rescaled variables \(b_E=|E|a_E\). An edge-orbit with both endpoints in that same vertex-orbit contributes zero to its summed equation, as it should for a loop. Conversely the individual conservation discrepancies are constant in a vertex-orbit. Their sum determines that common discrepancy because the vertex-orbit length, like the edge-orbit length, divides \(\mathrm{ord}(g)\) and is invertible on \(A\). The rescaling is bijective and does not affect the nowhere-zero condition. Therefore
\[
 {\rm OF}^{1}_{\Gamma,G}(x)
 =\frac1{|G|}\sum_{\substack{g\in G:\\\text{no reversed edge-orbit}}}
 f_{\Gamma/\langle g\rangle}(x),
\tag{3}
\]
with the individual edge-orbit convention just described. This is a coprime-order specialization of the fixed-point counting problem studied by [Cameron–Jackson–Rudd (2008)](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/bcc20_cjr.pdf); the elementary conservation/rescaling argument identifies the individual terms as ordinary graph flow polynomials. Burnside and the infinitely many coprime integer orders justify the polynomial identity. Ignore identically zero polynomials when discussing roots.

Each contributing ordinary polynomial is either identically zero or is positive at all real numbers strictly above all its real roots; eventual positivity follows already from its counted values at large integers. The identity term is nonzero whenever the orbital polynomial is nonzero. Equation (3) therefore bounds each orbital real root by the largest real root among the nonzero ordinary terms, with root-free constant terms irrelevant. The converse inclusion of possible real roots holds by taking the trivial group. This gives equality of the two global upper suprema, finite or infinite. No numerical upper bound is asserted; existing ordinary counterexamples to specific proposed bounds automatically apply on the orbital side.

More generally, if \(\mathcal R\) is the set of ordinary real roots and \(\mathcal N=\{x:f_H(x)<0\text{ for some }H\}\), the closure of the orbital real-root set is exactly \(\overline{\mathcal R\cup\mathcal N}\). Indeed (3) immediately gives one inclusion (if every term is nonnegative, the identity term must vanish at any orbital zero). Conversely any ordinary root already occurs. At \(x\in\mathcal N\setminus\{1,2\}\), choose a nonconstant ordinary flow polynomial \(a(x)>1\): take a cycle if \(x>2\), or for \(x<2,\ x\ne1\) square a sufficiently high-index polynomial (2) by wedging two copies. On an arbitrarily small one-sign neighborhood of \(x\), \(a>1\) and the negative base polynomial stays negative. Choose two endpoint values at which \(a\) differs and wedge the base graph with \(m\) copies of the amplifier; its two values diverge negatively with a ratio tending to either zero or infinity. Equations (1) then give nearby orbital roots. The numbers 1 and 2 are already ordinary roots.

Priority screen: the direct author sources retain the positive density question and report the negative-density/reciprocal antecedents. Targeted searches of orbital flow density, the plane-dual stacked construction, and the comparison repository did not find the asserted positive intervals. Ordinary-flow-root density results outside classical gaps, when available, are antecedents for those ordinary roots via the trivial group, not prior answers to the \((0,1)\) orbital question.
