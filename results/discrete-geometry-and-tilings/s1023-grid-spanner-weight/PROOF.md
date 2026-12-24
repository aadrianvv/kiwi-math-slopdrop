# Tóth's integer-lattice question: sharp weight for graph-only Euclidean spanners

Research proof, 19 December 2026.

Let \(S_M=\{0,\ldots,M-1\}^2\), \(M\ge2\), and let \(W_{\rm graph}(M,\varepsilon)\) be the minimum weight of a \((1+\varepsilon)\)-spanner whose vertex set is exactly \(S_M\). Edges have Euclidean length; a crossing of edges is not a vertex at which one can switch. Then, uniformly in \(0<\varepsilon\le1\) and \(M\ge2\),
\[
\boxed{W_{\rm graph}(M,\varepsilon)\asymp M^2\min\{M^3,\varepsilon^{-3/4}\}.}
\tag{1}
\]
There are spanners attaining the upper bound with maximum degree \(O(\min\{M^2,\varepsilon^{-1/2}\})\). Every such spanner has \(\Omega(M^2\min\{M^2,\varepsilon^{-1/2}\})\) edges, so the degree order is sharp as well.

This closes the gap explicitly left open after Theorem 2 of [Csaba D. Tóth, *Minimum weight Euclidean \((1+\varepsilon)\)-spanners*, WG 2022 and European J. Combin. 2024](https://arxiv.org/pdf/2206.14911v3#page=3), in the graph model of that theorem. The previously proved bounds were \(\Omega(M^2\varepsilon^{-3/4})\) in the large-grid regime and \(O(M^2\varepsilon^{-1}\log(1/\varepsilon))\); see also Lemma 5 and §§2.1, 6 in the primary paper. Tóth's upper analysis already uses Farey adjacency, and his lower uses the empty-ellipse and primitive-direction criteria we recall below. The new ingredient is choosing long steps selectively near the short rays of the Farey fan, using the *length excess* of an integer route rather than demanding a uniform angular mesh. The earlier [sharp Steiner result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/aldous-lando-steiner-stretch-length-sharp.md) allows auxiliary vertices and does not give the present graph upper bound. Tóth's already-sharp unrestricted deterministic non-Steiner worst-case theorem concerns arbitrary point sets, not these grid sections. Searches for follow-up work on the stated grid gap found no matching graph-only upper. This establishes order, not a leading constant or a higher-dimensional graph theorem.

## 1. Integer paths in one Farey cone

Set \(R=\lceil 16\varepsilon^{-1/4}\rceil\). In the first quadrant put all primitive rays with representative \(u=(u_1,u_2)\in\mathbb Z_{\ge0}^2\), \(1\le u_1+u_2\le R\), in angular order, including the two axes. Consecutive rays form a unimodular pair and their representative sum has coordinate sum \(>R\). One elementary proof is induction on \(R\): start with the two axes at \(R=1\). In a unimodular cone every interior integer vector is a positive integer combination of its two boundary vectors, so on increasing \(R\) by one, the only possible first new vector in a cone is the sum of the boundary vectors. Inserting that sum leaves both new pairs unimodular. Consequently the whole cone consists of nonnegative integer combinations of the two representatives.

Include these primitive representatives as steps. Consider one adjacent pair, calling its shorter representative \(u\) and the other \(v\), and write \(t=|u|\). In orthonormal coordinates along \(u\) and perpendicular to it on the side of \(v\), write \(v=(z_0,h)\). Then
\[
h=1/t,\qquad cR\le z_0\le R,\qquad t\ge1,\qquad t\le 2z_0,
\tag{2}
\]
where one may take \(c=1/(4\sqrt2)\). Indeed \(\max(|u|,|v|)\ge R/(2\sqrt2)\) by the coordinate-sum condition, and \(z_0^2=|v|^2-t^{-2}\) with \(z_0\ge0\). For \(j\ge0\) the step \(v+ju\) has coordinates \((z_j,h)\), \(z_j=z_0+jt\).

Select indices starting at \(j=0\). As long as \(z_j<B=\varepsilon^{-1/2}/t\), add the index \(j+L(z_j)\), where
\[
L(z)=\max\{1,\lfloor \varepsilon t z^3/4\rfloor\}.
\tag{3}
\]
Stop as soon as the current \(z_j\ge B\); if \(z_0\ge B\), no new step is needed. Add the selected \(v+ju\) to the step family.

For a target \(x=au+bv\) with \(a,b\) nonnegative integers, the case \(b=0\) is exact by repetition of \(u\). Otherwise put \(\xi=a/b\) and \(z=z_0+\xi t\), so \(|x|/b=\phi(z):=\sqrt{z^2+h^2}\). Consider consecutive selected indices \(j,j+L\) with \(j\le\xi\le j+L\).

* If \(L=1\), use \(a-bj\) copies of \(v+(j+1)u\) and \(b-(a-bj)\) copies of \(v+ju\). These counts are nonnegative integers. The length divided by \(b\) is the linear interpolant of \(\phi\) at \(z_j,z_j+t\). Its excess over \(\phi(z)\) is at most \(t^2\sup_{s\ge z_j}\phi''(s)/8\le1/(8z_j^3)\) since \(t^2h^2=1\). Dividing by \(\phi(z)\ge z_j\) gives relative excess at most \(1/(8z_j^4)\le\varepsilon\) by (2).
* If \(L\ge2\), use \(b\) copies of \(v+ju\) and \(a-bj\) copies of \(u\). Put \(F(z)=\phi(z)-z\). Then \(0\le-F'(s)=1-s/\sqrt{s^2+h^2}\le h^2/(2s^2)\). The excess per \(b\) is \(F(z_j)-F(z)\le h^2(z-z_j)/(2z_j^2)\). Since \(z-z_j\le tL\le \varepsilon t^2 z_j^3/4\), this is at most \(\varepsilon z_j/8\le\varepsilon\phi(z)\).
* If \(\xi\) is at or beyond the last selected \(j\), use the same one-step-type route as in the preceding case. Now \(F(z_j)\le h^2/(2z_j)\le\varepsilon z_j/2\) by the stopping condition.

Every step is coordinatewise nonnegative in the original axes. Taking reflections in the coordinate axes gives such a monotone route in the rectangle between any two lattice vertices. Thus in \(S_M\), all intermediate vertices remain in \(S_M\), and all chosen steps can be used as straight graph edges without Steiner points or crossing switches.

## 2. Weight and degree of the step family

Before stopping, \(\varepsilon t^2 z_j^2<1\). Hence consecutive selected axial coordinates differ by at most \(\max(t,z_j/4)\le2z_j\), and the last is at most \(3\max(z_0,B)\). Conversely (3) gives a gap at least \(c'\max(t,\varepsilon t^2 z_j^3)\), for a universal \(c'>0\), between any two successive selected coordinates. In a dyadic interval \([Z,2Z)\) above \(z_0\), their number is at most
\[
1+C\min\left\{Z/t,\ (\varepsilon t^2Z^2)^{-1}\right\}.
\tag{4}
\]
The norm of a step there is \(O(Z)\). Let \(Z_*=(\varepsilon t)^{-1/3}\), the crossover of the two terms in (4). Summing those terms times \(Z\), first for \(Z\le Z_*\) and then for \(Z>Z_*\), gives \(O(\varepsilon^{-2/3}t^{-5/3})\). The extra \(1\) in (4), after multiplying by \(Z\), sums to \(O(z_0+B)\). Thus per cone the total weight is bounded by
\[
C\left(R+\varepsilon^{-1/2}t^{-1}+\varepsilon^{-2/3}t^{-5/3}\right).
\tag{5}
\]
Without multiplying by \(Z\), the analogous sum bounds the number per cone by \(C(1+\log_+(R/t)+\varepsilon^{-1/3} t^{-4/3})\), since \(z_0\asymp R\) and \(B/z_0\lesssim R/t\).

A ray can be the shorter endpoint of at most two cones. Therefore there are \(O(T^2)\) cones with \(T\le t<2T\), for each dyadic \(1\le T\le R\). Summing (5) over these cones gives
\[
O\big(R^3+\varepsilon^{-1/2}R+\varepsilon^{-2/3}R^{1/3}\big)
=O(\varepsilon^{-3/4}).
\]
The count bound sums to \(O(R^2+\varepsilon^{-1/3}R^{2/3})=O(\varepsilon^{-1/2})\); here \(\sum_{T\ {\rm dyadic}\le R}T^2(1+\log(R/T))=O(R^2)\). The original fan steps have total length \(O(R^3)\) and number \(O(R^2)\), and reflections give only a constant factor. The translation-invariant step family therefore gives a graph on \(S_M\) of weight \(O(M^2\varepsilon^{-3/4})\) and maximum degree \(O(\varepsilon^{-1/2})\). The complete graph gives the alternative joint bounds \(O(M^5)\) and \(O(M^2)\): choose the step construction for \(M\ge\varepsilon^{-1/4}\) and the complete graph otherwise.

## 3. Forced edges and the joint lower bound

For a primitive vector \(v\), the closed ellipse of the possible intermediate vertices of a \((1+\varepsilon)\)-short route between \(0\) and \(v\) has transverse semiaxis \(\tfrac12|v|\sqrt{2\varepsilon+\varepsilon^2}\). Any lattice vertex off the line through \(v\) has perpendicular distance at least \(1/|v|\). The only lattice vertices of the ellipse on this line are its two foci, since primitivity excludes intermediate lattice points and points beyond the foci have sum of distances at least \(3|v|\). In particular when \(|v|\le c_0\varepsilon^{-1/4}\) for small absolute \(c_0>0\), the ellipse contains no other lattice vertex, so every grid translate of that edge must be present. This is the empty-slab proof from Tóth's Lemma 5, with the length cutoff capped to accommodate the finite grid.

More explicitly take \(H=\lfloor c_1\min(M,\varepsilon^{-1/4})\rfloor\) with \(c_1\) small. When \(H\ge2\), there are \(\Omega(H^2)\) primitive positive vectors in \([1,H]^2\) with length \(\Omega(H)\): the nonprimitive pairs are at most \(H^2\sum_{k\ge2}k^{-2}<0.65H^2\), and removing the shortest square of side \(H/4\) still leaves a positive proportion. For each of these vectors at least \(cM^2\) distinct translates stay in \(S_M\), since both components are at most \(M/4\). Adding the forced edge weights gives \(\Omega(M^2H^3)\), and counting edges gives \(\Omega(M^2H^2)\). If \(H<2\), then \(\min(M,\varepsilon^{-1/4})\) is bounded by an absolute constant; the \(2M(M-1)\) horizontal and vertical unit edges are themselves forced for any \(\varepsilon\le1\) because any two-edge detour is at least \(1+\sqrt2>2\). This finishes (1) and the edge-count lower in all regimes. In particular the total length of compulsory edges is of the same order as the optimum on square grids, the grid-specific comparison related to Tóth's Remark 7; no such comparison for arbitrary input sets is needed.
