# Lassak's circumscribed disk: exact odd optimum and the even parity penalty

Research draft, 18 December 2026. Companion to the separate strict all-body improvement at even side counts; this note concerns only the prescribed disk.

For the unit disk \(B\subset\mathbb R^2\), write \(\delta_n(B)\) for the least diameter ratio \(\operatorname{diam}(P)/2\) over convex polygons \(P\supset B\) with at most \(n\) sides. Put
\[
A_n=\frac{\cos(\pi/(2n))}{\cos(\pi/n)}.
\]
[Lassak, *Approximation of convex bodies by polytopes with respect to minimal width and diameter*, Colloq. Math. 149 (2017), 21–32, p. 25](https://www.impan.pl/shop/en/publication/transaction/download/product/92128#page=5), immediately after Corollary 1.10, conjectures that a regular circumscribed polygon minimizes the diameter for every odd \(n\). The numerical expression for its ratio on the last line of the printed page is a typo (it is less than one for \(n\ge5\)); direct chord geometry gives \(A_n\).

**Theorem.** For every odd \(n\ge3\), \(\delta_n(B)=A_n\), and the only minimizers are the circumscribed regular \(n\)-gons. For even \(n\to\infty\),
\[
                c n^{-3}\le \delta_n(B)-A_n\le C n^{-3}
\]
with absolute positive constants, and the upper bound can be written \((3\pi^2/4+o(1))n^{-3}\). Consequently \(\delta_n(B)=1+3\pi^2/(8n^2)+O(n^{-3})\) through all side counts. This is not a bound of the same order for the supremum over all bodies \(C\).

The odd result is an elementary consequence of Reinhardt's 1922 perimeter bound for diameter-one polygons. We prove the bound below for completeness by the classical difference-body method. [Mulansky–Potschka (online 2025), equation (1) and the difference-body encoding in §§1–2](https://doi.org/10.1007/s10107-025-02244-x) recalls Reinhardt's bound and the corresponding antipodal side colors. Neither maximum perimeter alone nor the maximum-area theorem for odd small polygons is the even circumscription assertion: the proof of the latter uses simultaneous near equality in the inner disk and outer difference-body perimeter inequalities.

## 1. Two perimeter inequalities and odd equality

Use \(L(K)=\int_0^{2\pi}h_K(u(\theta))\,d\theta\), the Cauchy perimeter formula, with \(u(\theta)=(\cos\theta,\sin\theta)\). It gives strict monotonicity under proper inclusion of planar convex bodies and additivity under Minkowski sum. If \(P\) has \(m\le n\) sides, move the side lines inward until tangent to \(B\), obtaining \(P_0\subset P\). The ordered outward normal gaps are \(2x_i\in(0,\pi)\) with \(\sum_i x_i=\pi\): boundedness and the interior of \(P\) preclude a gap of \(\pi\) or more. Each tangent line still has a side, because its point of tangency strictly satisfies every other distinct tangent inequality. Resolving adjacent tangent intersections gives
\[
 L(P)\ \ge\ L(P_0)=2\sum_{i=1}^m\tan x_i
       \ \ge\ 2m\tan(\pi/m)\ \ge\ 2n\tan(\pi/n).
 \tag{1}
\]
The last step uses the strict decrease of \(m\tan(\pi/m)\) for \(m\ge3\), from the strict increase of \(\tan y/y\) for \(0<y<\pi/2\). Equality in (1) forces \(P=P_0\), \(m=n\) and all \(x_i=\pi/n\).

If \(D=\operatorname{diam}(P)\), the centrally symmetric polygon \(Q=(P-P)/D\subset B\) has \(M\le2m\le2n\) vertices and \(L(Q)=2L(P)/D\). For the count, the supporting face of \(P-P\) in direction \(u\) is the sum of those of \(P,-P\); an edge occurs exactly when at least one summand has an edge in that direction. Radially moving each vertex of \(Q\) to the unit circle gives a polygon \(Q^\circ\supset Q\): opposite vertices remain opposite, hence \(0\in Q^\circ\), and every old vertex lies on a segment from \(0\) to its new position. The \(M\) distinct ray gaps \(\beta_j\) sum to \(2\pi\); central symmetry and the interior of \(Q\) make each \(0<\beta_j<\pi\). Chord lengths and Jensen give
\[
 L(Q)\ \le\ L(Q^\circ)=2\sum_{j=1}^M\sin(\beta_j/2)
     \ \le\ 2M\sin(\pi/M)\ \le\ 4n\sin(\pi/(2n)).
 \tag{2}
\]
Here \(M\sin(\pi/M)\) is strictly increasing. Combining (1) and (2) proves \(D\ge \tan(\pi/n)/\sin(\pi/(2n))=2A_n\). For odd \(n\), the farthest pair of vertices of the regular polygon of circumradius \(\sec(\pi/n)\) has angle \(\pi-\pi/n\), so \(D=2A_n\). Equality in (1) proves uniqueness. In particular the odd assertion uses no assumption on the true optimizer's tangency.

## 2. The sharp order of the even penalty

For even \(n\), use the regular odd \((n-1)\)-gon as an admissible competitor. Taylor expansion gives \(A_n=1+3\pi^2/(8n^2)+O(n^{-4})\) and
\[
 0\le \delta_n(B)-A_n\le A_{n-1}-A_n
       = (3\pi^2/4+o(1))n^{-3}.
 \tag{3}
\]

For the lower bound, suppose to the contrary that there are even \(n\to\infty\) and polygons as above with \(D=2A_n+o(n^{-3})\) (choose near minimizers if necessary). Write \(\alpha=\pi/n\). The gap between the upper permitted \(L(P)\) from (2) and the lower permitted \(L(P)\) from (1) is
\[
 (D-2A_n)2n\sin(\alpha/2)=o(n^{-3}).
\]
Thus \(L(P)-2n\tan\alpha=o(n^{-3})\). Also \(4n\sin(\alpha/2)-L(Q)=o(n^{-3})\), by the same two bounds and \(D\to2\). These gaps control each nonnegative intermediate deficit in (1)–(2). The difference between \(2(2n)\sin(\pi/(2n))\) and \(2(2n-1)\sin(\pi/(2n-1))\) is of order \(n^{-3}\), from \(2j\sin(\pi/j)=2\pi-(\pi^3/3)j^{-2}+O(j^{-4})\). Consequently \(M=2n\), \(m=n\), and the sets of side normals of \(P\) and \(-P\) have no overlap.

Both normal and polar gaps are then individually near their averages, uniformly in the indices:
\[
                  2x_i=2\alpha+o(\alpha),
                  \qquad \beta_j=\alpha+o(\alpha).
 \tag{4}
\]
Indeed, for \(g=\tan\) and \(a=\alpha\), \(g(x)-g(a)-g'(a)(x-a)\ge c a(x-a)^2\) on \(0\le x<\pi/2\) with an absolute \(c>0\). For \(g=-\sin\) and \(a=\alpha/2\) the same inequality holds on \(0\le x\le\pi/2\). Both follow by integrating the lower bounds \(g''(t)\ge c_0t\): for \(x\ge a\) use \(t\ge a\), and for \(x<a\) use \(\int_x^a(t-x)t\,dt=(a-x)^2(x/2+(a-x)/3)\ge a(a-x)^2/3\). Sum each tangent-line inequality. The linear terms vanish at the mean, and the Jensen deficits are \(o(n^{-3})\), so the corresponding sums of squared deviations are \(o(n^{-2})\). This proves (4).

Write the vertices of \(Q\) in polar order as \(r_j u(\psi_j)\); the \(\beta_j\) are the gaps in \(\psi_j\). In fact \(1-r_j=o(\alpha^2)\) uniformly. To see this, take directions \(|\theta-\psi_j|\le \alpha/8\), modulo \(2\pi\). By (4), for all large \(n\) all other rays have angular distance at least \(5\alpha/8\) from \(\theta\). Hence their projections onto \(u(\theta)\), even after radial push, are at most \(\cos(5\alpha/8)\). In \(Q^\circ\) the vertex \(u(\psi_j)\) gives projection at least \(\cos(\alpha/8)\), separated by \(c_1\alpha^2\) from all other vertices. The same old vertex in \(Q\) loses \((1-r_j)\cos(\theta-\psi_j)\). Thus \(h_{Q^\circ}-h_Q\) in this angular interval is at least \(c_2\min(1-r_j,\alpha^2)\). Integrating an interval of length \(\alpha/4\) and using \(L(Q^\circ)-L(Q)=o(\alpha^3)\) proves the uniform radius claim.

The directed chord between \(u(\psi_j)\) and \(u(\psi_{j+1})\) has length comparable to \(\alpha\). The corresponding edge vector of \(Q\) differs from it by \(o(\alpha^2)\), so the outward normal angle differs from the chord's outward normal angle \((\psi_j+\psi_{j+1})/2\) by \(o(\alpha)\). Consequently every consecutive gap in the cyclic list of the \(2n\) outward normals of \(Q\) is \(\alpha+o(\alpha)\). The colors in that list are \(+\) for a normal from \(P\) and \(-\) for one from \(-P\), with no double colors. Between two consecutive \(+\) normals the angular gap is \(2\alpha+o(\alpha)\) by (4), so it must consist of exactly two gaps of the full list. Thus the \(2n\) colors alternate. But rotation by \(\pi\) advances by exactly \(n\) positions in this antipodally symmetric list, and interchanges the two colors. For \(n\) even it instead preserves color in an alternating list. The contradiction rules out a subsequence with \((\delta_n(B)-A_n)n^3\to0\) and proves its positive lower limit through even \(n\).
