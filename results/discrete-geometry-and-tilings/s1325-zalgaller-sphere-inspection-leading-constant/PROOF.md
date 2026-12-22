# The common high-dimensional constant for sphere-inspection curves
Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

Let \(C_d\) and \(O_d\) be the infimal lengths of, respectively, closed and unrestricted-endpoint rectifiable curves in \(\mathbb R^d\) whose convex hull contains the Euclidean unit ball \(B^d\). Let \(C_d^{\rm ext},O_d^{\rm ext}\) impose also that the curve stays outside the open unit ball. Requiring the strict exterior rather than the closed exterior does not change the infima, by dilation. Curves may revisit points; length counts the mileage, not merely the Hausdorff measure of the image.

**Theorem.** The four sequences, divided by \(d^{3/2}\), share one finite positive limit \(c_*\). It has the exact variational descriptions
\[
c_*=\inf_{p\ge2}\frac{C_p}{(p-1)^{3/2}}
    =\inf_{p\ge3}\frac{O_p}{(p-2)^{3/2}},
\qquad
 \frac2{\sqrt3}\le c_*\le
 \frac{2\pi+\sqrt2+\sqrt3-4\arctan(1/\sqrt2)}{2\sqrt2}<2.464. \tag{1}
\]
The numerical value of \(c_*\) is not determined here. The positive \(d^{3/2}\) order was established by Nazarov in the appendix of Ghomi–Wenk (2024); the new issue is the asymptotic constant's existence and its independence of the usual open/closed and exterior conventions. The deterministic lower bound below also concerns arbitrary curves of uniformly large width, not just ball containment.

## 1. Gluing through a common low-dimensional subspace

Use the support-function condition: an image contains \(B^d\) in its convex hull exactly when its maximum scalar product with every unit vector is at least 1. Suppose \(E_0\) has dimension \(k\), the spaces \(E_1,\ldots,E_m\) are pairwise orthogonal and orthogonal to \(E_0\), and \(\Gamma_i\subset E_0\oplus E_i\) have convex hulls containing each unit ball in \(E_0\oplus E_i\). Then the convex hull of \(\sqrt m\bigcup_i\Gamma_i\) contains the unit ball in the full orthogonal sum. Indeed, for a unit vector \(u=u_0+\sum_i u_i\),
\[
\sum_i\big\|\operatorname{pr}_{E_0\oplus E_i}u\big\|^2
 =m\|u_0\|^2+\sum_i\|u_i\|^2\ge1,
\]
so at least one projection has norm at least \(1/\sqrt m\).

Take a closed \(p\)-dimensional competitor with length arbitrarily near \(C_p\), pick one nonzero point on it and start its parametrization there. In \(m\) isometric copies put that point at the same place on a common line \(E_0\), and embed the orthogonal complements separately. Concatenation at the common point costs no connectors, yields a closed curve, and gives
\[
 C_{m(p-1)+1}\le m^{3/2}C_p. \tag{2}
\]
Projection onto any subspace of a ball-containing curve gives a ball-containing curve in that subspace, without increasing length. For fixed \(p\), put \(m=\lceil(d-1)/(p-1)\rceil\) in (2); the upper limit of \(C_d/(d-1)^{3/2}\) is at most \(C_p/(p-1)^{3/2}\), whereas its lower limit is at least the infimum of these ratios over \(p\ge2\) by definition. This proves existence and the first infimum in (1), since \((d-1)/d\to1\).

For an open \(p\)-dimensional competitor, \(p\ge3\), choose a two-plane \(E_0\) containing both of its endpoint vectors; this is possible also if they span a smaller space. Embed \(m\) copies agreeing on this plane, so the two endpoints are common to all copies in their given order. Traverse alternate copies forward and backward, and take \(m\) even. This is a closed concatenation of the same mileage as above and gives
\[
 C_{m(p-2)+2}\le m^{3/2}O_p. \tag{3}
\]
Taking \(m\to\infty\) through even numbers gives \(c_*\le O_p/(p-2)^{3/2}\) for every \(p\ge3\). Together with \(O_p\le C_p\) this proves convergence of \(O_p/p^{3/2}\) to \(c_*\) and the second infimum.

## 2. The exterior restriction does not change the leading constant

Fix \(p\ge2\) and one rectifiable closed seed competitor in dimension \(p\) with length \(L\). For any large \(d\), write \(d=1+m(p-1)+r\), \(0\le r<p-1\). Use \(m\) copies on the common line as in (2). If \(r>0\), add one fixed ball-containing closed curve in dimension \(r+1\) in an extra subspace sharing that line, choosing some nonzero curve point on the positive ray of the line. Join its anchor to the main common anchor along the line and return by the same segment. Use scale \(\sqrt m\) if \(r=0\) and \(\sqrt{m+1}\) if \(r>0\), with the latter case treated as \(m+1\) subspaces in the support calculation. The filler and connectors cost \(O_p(\sqrt m)\) for the fixed seed and finitely many fixed possible fillers. The radial connectors stay exterior for large \(m\), since their anchor radii before scaling are strictly positive.

For any fixed curve reparametrized by arclength, the length it spends at radius less than \(\varepsilon\) tends to zero as \(\varepsilon\downarrow0\). Indeed \(\gamma'=0\) almost everywhere on the parameter set \(\{\gamma=0\}\): at density points of that set where the derivative exists, difference quotients along the set are zero. The parameter set consequently has measure zero since the arclength speed equals one almost everywhere. Continuity from above of parameter measure proves the assertion.

In each scaled component curve replace every excursion inside \(B^d\) by a shortest spherical arc between its endpoints on \(\partial B^d\); its prescribed anchor is outside, hence every excursion has two such endpoints. For two endpoints on the unit sphere, spherical distance is at most \(\pi/2\) times chord distance and hence at most \(\pi/2\) times the former excursion length. Replacement along countably many disjoint open intervals gives a continuous curve: intervals with original length bounded below are finite in number, all other replacement arcs have vanishing diameters at interval accumulation, and original values are continuous. The length upper bound by the sum of the replacement increases follows first for finitely many intervals and then by uniform convergence and lower semicontinuity of length. The new curve keeps every old point outside the open ball, so it keeps a support witness in each direction (a point of norm less than 1 could not witness scalar product at least 1). Ball containment is preserved.

Each primary scaled copy has interior length \(\sqrt{m+O(1)}\,o(1)\) since the fixed pre-scaled seed is tested at radius \(1/\sqrt{m+O(1)}\). Total repair cost in all copies is therefore \(o(m^{3/2})\); any filler repair is \(O_p(\sqrt m)\). This produces exterior-only closed competitors with length at most \(m^{3/2}(L+o(1))\). Let \(L\downarrow C_p\), then minimize over \(p\), to get \(\limsup C_d^{\rm ext}/d^{3/2}\le c_*\). All lower comparisons follow from \(O_d\le O_d^{\rm ext}\le C_d^{\rm ext}\) and \(C_d\le C_d^{\rm ext}\). This proves the common limit for all four conventions without assuming projection preserves the exterior condition.

## 3. A deterministic lower bound through many alternations

**Alternation lemma.** If \(V\) is a \(k\)-dimensional real subspace of \(C([0,1])\), then it contains a nonzero \(f\) attaining values \(\|f\|_\infty,-\|f\|_\infty,\ldots\), with either starting sign, at \(k\) successive distinct times.

For \(k=1\) this is the extremum theorem. For \(k\ge2\), for each positive integer \(q\) use the odd continuous map on the sup-norm sphere of \(V\) given by
\[
 f\longmapsto\left(\int_0^1 t^i f(t)|f(t)|^q\,dt\right)_{i=0}^{k-2}\in\mathbb R^{k-1}.
\]
The sphere is antipodally homeomorphic to \(\mathbb S^{k-1}\); Borsuk–Ulam supplies a zero \(f_q\). Along a subsequence \(q\to\infty\), compactness gives uniform convergence to a sup-norm-one \(f\). If its norming sets \(\{f=1\},\{f=-1\}\) permit fewer than \(k\) successive alternations, they form at most \(k-1\) sign blocks in their linear order. Indeed the two compact sets are disjoint and separated whenever both are nonempty, so their sign runs have gaps; if one is empty there is a single block. Select one root in each switching gap, obtaining a polynomial \(P\) of degree at most \(k-2\) with sign matching \(f\) and nonzero on the norming sets. Then \(P f>0\) on a neighborhood \(U\) of the norming sets, uniformly bounded below on a possibly smaller open \(U\) by compactness. On \([0,1]\setminus U\), \(|f|\le a<1\). Choose \(a<b<1\) and a fixed positive-length one-sided or two-sided interval inside \(U\) near a norming point where \(|f|>b\). By choosing two intermediate levels between \(a,b\), for all large \(q\) the positive contribution of this interval to \(\int P f_q |f_q|^q\) is at least \(c b_1^q\), whereas all possible negative contribution outside \(U\) is \(O(a_1^q)\) with \(a_1<b_1\). Contradiction to that moment being zero. This proves the lemma.

Suppose \(\gamma\) is any curve of minimal directional width at least \(w\) (i.e. every one-dimensional projection has span at least \(w\)), and let \(E\) be a \(j\)-dimensional linear subspace of ambient directions. Apply the lemma to the \((j+1)\)-dimensional space
\[
 \{c+\langle u,\gamma(\cdot)\rangle:c\in\mathbb R,\ u\in E\},
\]
where the dimension follows from \(w>0\). The resulting nonzero \(u\) has at least \(j\) transitions between the two extrema; their difference is the true span of \(\langle u,\gamma\rangle\), at least \(w\|u\|\). Thus some unit \(u\in E\) satisfies \(\operatorname{Var}\langle u,\gamma\rangle\ge jw\). Greedily apply this on successive orthogonal complements to get an orthonormal basis labelled \(u_d,u_{d-1},\ldots,u_1\) with these lower bounds for each \(j\). For an arclength parametrization the integral triangle inequality in \(\mathbb R^d\) gives
\[
 L=\int\left(\sum_{j=1}^d|\langle \gamma'(t),u_j\rangle|^2\right)^{1/2}dt
 \ge\left(\sum_{j=1}^d \operatorname{Var}(\langle u_j,\gamma\rangle)^2\right)^{1/2}
 \ge w\sqrt{\sum_{j=1}^d j^2}. \tag{4}
\]
A curve containing \(B^d\) in its convex hull has \(w\ge2\). This proves the explicit lower constant in (1) for all conventions and in particular positivity of the limit. The starting idea generalizes Wienholtz's alternating-support direction and uses the length decomposition already emphasized by Ghomi (2018); the number of alternations here grows with the remaining ambient dimension.

## 4. One explicit improvement on the cross-polytope upper constant

Fix \(a>0\) and in the plane start from \(p_-=(-a,-1)\). Follow the nonhorizontal tangent to the unit disk, then the upper unit-circle arc to the corresponding tangent for \(p_+=(a,-1)\), and follow the tangent out to \(p_+\). This is the upper boundary of \(\operatorname{conv}(B^2\cup\{p_-,p_+\})\) with just the horizontal bottom segment removed, so its convex hull contains \(B^2\). Each tangent segment has length \(a\); the non-bottom contact normals are \((\pm2a/(1+a^2),(a^2-1)/(1+a^2))\), so the circular arc through the top has length \(2\pi-4\arctan a\). Each endpoint has norm \(\sqrt{1+a^2}\).

Place \(m\ge2\) such open pieces in mutually orthogonal planes in dimension \(2m\), and scale all of them by \(\sqrt m\). Connect the end of each to the start of the next by a straight segment and close cyclically. The support calculation with \(E_0=0\) shows ball containment, and orthogonality gives each connecting length \(\sqrt{2m(1+a^2)}\). The total length is
\[
m^{3/2}\big(2a+2\pi-4\arctan a+\sqrt{2(1+a^2)}\big).
\]
Choose \(a=1/\sqrt2\) and use the limit already proved. The bracket is about \(6.967\), giving the displayed upper constant. This chain uses a variant of the classical Joris horseshoe (the latter is \(a=1\)) to make the interplane connectors shorter; no planar optimality or optimal choice of \(a\) is claimed. It improves the cross-polytope's \(2\sqrt2\) benchmark.

## 5. Prior and exact scope

Zalgaller's 1996/2003 sphere-inspection problems initiated the present setting. Ghomi–Wenk, *Shortest closed curve to inspect a sphere*, [arXiv:2010.15204](https://arxiv.org/abs/2010.15204), solve the three-dimensional exterior closed problem, and *Shortest closed curve to contain a sphere in its convex hull*, [arXiv:2209.05988](https://arxiv.org/abs/2209.05988), [published article](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/blms.13066), remove that exterior restriction in dimension three. Their appendix gives Nazarov's order-\(d^{3/2}\) lower bound and cites the cross-polytope for the upper order; it does not give a limiting constant or state equivalence of the four leading constants. Their earlier [Ghomi 2018 author text](https://ghomi.math.gatech.edu/Papers/inradius.pdf), Lemma 2.2, §3, §8.3 and the discussion of Joris, gives the length decomposition, Wienholtz's alternating support lemma and prior higher-dimensional estimates, together with the original planar horseshoe reference. The related Antoniadis–Hoeksma–Kisfaludi-Bak–Schewior [2022 primary paper](https://arxiv.org/abs/2109.04340) studies the online search reduction and gives the \((2d)^{3/2}\) cross-polytope upper bound. Its coauthor subsequently [asked for precise asymptotics](https://mathoverflow.net/questions/69099/shortest-closed-curve-to-inspect-a-sphere), encompassing more than the existence result here. Targeted searches found no previous full-sequence limit, common endpoint/exterior leading constant, or the all-dimensional bound (4); priority remains provisional. No exact fixed-dimensional answer beyond these previously settled cases, and no evaluation of the numerical limiting constant, is claimed.