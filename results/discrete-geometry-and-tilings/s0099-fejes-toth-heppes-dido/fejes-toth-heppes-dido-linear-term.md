# The conjectured linear term in the Fejes Tóth–Heppes Dido problem

**Theorem.** Let \(A_n\) be the supremum of the total area of all bounded complementary components of a union of \(n\) translates of a single planar convex body of area one, with the body allowed to vary. Then
\[
 A_n=\frac{n^2}{6}-\frac n2+o(n).
\tag{1}
\]
This is the quantity of Fejes Tóth and Heppes, [*Regions enclosed by convex domains* (1966), printed pp.413–417](https://real-j.mtak.hu/5451/1/StudScientMath_01.pdf#page=421). Their translated triangle construction on pp.416–417 gives \(A_n\ge\lfloor n(n-3)/6\rfloor+1\), and they conjecture equality. Thus the lower bound needed in (1) is classical; the new part is the matching upper linear term for the unrestricted choice of bodies and arrangements. We do **not** claim a bounded error, the exact finite formula, or a body-specific linear term.

We use the independently established [leading-term theorem and its comparison graph](fejes-toth-heppes-dido-sharp-asymptotic.md): for fixed body \(K\), \(H_n(K)=n^2/(4|(K-K)^\circ|)+O(n|K|)\) with an absolute remainder. Its graph proof applies to all chambers at once, including when they are disconnected. We use precisely the restricted-cell graph, disjoint open spokes, and cyclic block estimates of that manuscript.

## 1. A single almost-full block and its limit

Consider any sequence of arrangements with enclosed area divided by the body area at least \(n^2/6-O(n)\). When studying the supremum we can restrict to such sequences by the original triangle lower bound. Normalize each body by an affine transformation to John position, so its area stays bounded above and below by positive absolute constants. As in the leading-term proof, approximate from outside by a polygon, perturb the sites generically and take a slightly increased gauge level. For each fixed \(n\) the radii and perturbations can be chosen so that the new polygonal body \(K_n\) changes the area from the normalized old body by \(o(n^{-2})\), and that the portion \(E_n\) of the original enclosed region outside the enlarged closed union loses area \(o(1)\). Indeed the polygon can contain a cushion of the original body with arbitrarily small Hausdorff error, the translations can be changed by less than half this cushion, and every point of an old bounded open chamber is eventually outside the new union. This retains enclosed area by monotone pointwise eventual retention and Fatou; the slight increased gauge level can be absorbed into \(K_n\) itself. Everything that follows estimates \(E_n\). Its area divided by \(|K_n|\) differs from the original ratio by \(o(1)\).

Write \(D_n=K_n-K_n\), \(c_n=1/(4|D_n^\circ|)\). The leading theorem and Zhang's equality case show that along any subsequence one can pass further to \(K_n\to K_0\) in Hausdorff distance, where \(K_0\) is a triangle. Indeed the bounded John normalization gives compactness, the leading area assumption and uniform upper bound force \(c_n/|K_n|\to 1/6\), and equality in the continuous product \(|K|\,|(K-K)^\circ|\ge3/2\) forces a triangle. It suffices to prove the desired upper bound along these subsequences.

For each \(n\) take the comparison graph in the open union of the enlarged copies, in the notation of the leading theorem with gauge level one for \(K_n\). For each cyclic block \(B\), let \(m_B\) be its number of sites and \(b_B\le m_B\) the number on the exterior boundary cycle. The earlier proof bounds the total area captured by the filled block by \(c_n b_B^2+C m_B\), and \(\sum_B(m_B-1)\le n-1\), \(\sum_Bm_B\le 2n\). Because \(|E_n|\ge |K_n|n^2/6-O(n)\) and \(c_n\le |K_n|/6\), necessarily \(\sum_B b_B^2\ge n^2-O(n)\). The largest \(m_B\) is \(n-O(1)\): with \(u_B=m_B-1\), \(\sum_B m_B^2\le(\max_B u_B)\sum_B u_B+3n\). All other blocks together therefore have only \(O(1)\) site incidences and filled area \(O(1)\). The dominant exterior cycle has \(b=n-O(1)\) vertices. Positively orient its actual Jordan curve \(\Gamma_n\). List the cyclic sites as \(t_i\), \(i\) modulo \(b\), and its bend between \(t_i,t_{i+1}\) as \(q_i\). In particular
\[
 |E_n|\le \left|\operatorname{int}(\Gamma_n)\setminus\bigcup_i(t_i+K_n)\right|+O(1),
\tag{2}
\]
where in (2) the union may include **all** the original enlarged copies, not just the \(b\) on the cycle. The graph winding containment is the reason extra small chambers are not lost.

Let \(P_n\) denote the oriented, not necessarily simple center polygon, with displacements \(d_i=t_{i+1}-t_i\in D_n\). After translating the first site to zero, interpolate the scaled sites \(t_i/n\) at times \(i/b\) on the time circle. Along a further subsequence these loops converge uniformly to a loop \(\gamma\) of length at most one in the norm of \(D_0=K_0-K_0\), with speed at most one there; this follows from \(\|d_i\|_{D_n}\le1,\ b/n\to1\) and uniform equivalence and convergence of the norms. Its convex hull \(P\) has area at least \(c_0=1/(4|D_0^\circ|)\): the large filled region of \(\Gamma_n\) lies in the convex hull of its sites plus \(K_n\), and after dividing by \(n\) these enclosing convex bodies converge to \(P\). The norm perimeter of \(P\) is at most the length of \(\gamma\), by the directional variation proof in the leading theorem (valid for any rectifiable loop). Equality in the mixed-area bound then makes \(P\) a translate of the isoperimetrix \(J D_0^\circ\) scaled to \(D_0\)-perimeter one.

For a triangle the unit-perimeter isoperimetrix is an affine-regular hexagon. Its adjacent vertices are at distance \(1/6\) in the norm of \(D_0\), and nonadjacent ones are at distance \(1/3\); a vector of \(D_0\)-length one parallel to an oriented side is an exposed vertex of \(D_0\). For example for \(\operatorname{conv}(0,e_1,e_2)\), the six vertices of \(D_0\) are \(\pm e_1,\pm e_2,\pm(e_2-e_1)\) and \(J D_0^\circ=D_0\), giving all the statements directly; the general case follows by a linear map and perimeter normalization of the isoperimetrix. The image of \(\gamma\) contains each of the six hull vertices (an extreme point of the convex hull of a compact set belongs to the set). Select one visit to each, in temporal order around the time circle. The six successive interval lengths are at least their endpoint distances, hence at least \(1/6\), and their sum is one. All must be exactly \(1/6\), so the visits occur in cyclic hexagon order. On an interval, its endpoint displacement attains the speed bound in a linear functional exposing its normalized edge direction. Any speed attaining the bound in that functional must be the unique exposed vertex. Thus \(\gamma\) traverses each side linearly once, in either orientation, with speed one in this norm. In particular it is injective on the time circle and has six successive side intervals of length \(1/6\).

For each of the six intervals fix a support functional \(\ell_j\) exposing its limiting edge velocity \(d_j^*\), normalized by \(h_{D_0}(\ell_j)=1\). Normalize \(\ell_{n,j}=\ell_j/h_{D_n}(\ell_j)\) for the actual norm. For the edges wholly in that interval,
\[
 \sum_i \big(1-\ell_{n,j}(d_i)\big)=o(n),\qquad 1-\ell_{n,j}(d_i)\ge0.
\tag{3}
\]
This is just telescoping: dividing by \(n\), the count tends to \(1/6\) and the projected total displacement tends to \(1/6\) as well. Consequently for all but \(o(n)\) edges at any fixed tolerance the displacements in an interval are arbitrarily close to \(d_j^*\), since that is the unique maximizer of \(\ell_j\) on the limiting \(D_0\).

## 2. Overlap budgeting without an arrangement assumption

All the \(K_n\) lie in an absolute fixed ball. For any fixed constant \(C_0\), injectivity and uniform convergence of the scaled loops imply that cycle sites at Euclidean distance at most \(C_0\) have cyclic parameter separation at most \(\eta_n=o(1)\). Choose \(C_0\) larger than twice the uniform diameter bound, and discard the \(o(n)\) sites within parameter distance \(\eta_n+2/b\) of the six breakpoints. A pair of remaining nonadjacent sites whose translates meet is in the same side interval. In forward order within the interval let their index gap be \(k\ge2\). Their difference is in \(D_n\), so the consecutive \(k\) deficits from (3) sum to at least \(k-1\ge k/2\). The same applies whenever one endpoint is not discarded, apart from recording the already discarded neighborhood, since any short cyclic interval crossing a breakpoint has both endpoints near it.

Only \(o(n)\) sites can be endpoints of such overlap intervals. To see this, among all these finite index intervals in a side window greedily take a longest remaining interval and remove the others whose closed intervals meet it. Each removed interval is contained in the threefold concentric enlargement of the selected one. The selected intervals are disjoint, their total length is at most twice the sum of the nonnegative deficits, and the enlarged intervals cover \(O(\sum k)\) integer sites because all selected lengths are at least two. This proves the assertion using (3) for the six windows. The \(O(1)\) copies not on the cycle do not cause any additional loss at more than \(o(n)\) sites: for any one such copy, all cycle sites whose translates meet it lie within \(C_0\) of one another, hence within cyclic parameter distance \(\eta_n\) of any one of them. Their number is \(o(n)\).

Adjacent overlaps have total area \(o(n)\). On each side most \(d_i\) approach the exposed limit \(d_j^*\). At such a limit \(K_0\cap(K_0+d_j^*)\) has zero area (indeed it is a single contact point since both exposed faces are points). Hausdorff convergence gives overlap areas tending to zero there; otherwise a sequence of overlapping sets of area bounded below, all eventually in arbitrary neighborhoods of that singleton, is impossible. Boundedness handles the vanishing fractions of exceptional indices. It follows that after discarding \(o(n)\) sites, the sum over retained sites of the areas of their overlaps with every other enlarged body is \(o(n)\), with adjacent overlaps counted at most twice.

## 3. The sector subtraction and signed area

At site \(t_i\) write \(a_i=q_i-t_i\), \(b_i=q_i-t_{i+1}\), so \(a_i,b_i\in K_n\) and \(d_i=a_i-b_i\). Write \(S_K(a,b)\) for the area of the radial sector of \(K\), measured at the origin, swept counterclockwise from the outgoing ray of \(a\ne0\) to the ray of \(b\ne0\) through angle in \([0,2\pi)\).

In the restricted gauge cell at \(t_i\), the two incident spokes of the positively oriented \(\Gamma_n\) are the only curve pieces in the strict cell. All open radial segments except those on these rays stay in the strict cell and miss the curve. Therefore, up to null boundaries, the part of that cell inside the curve is exactly its sector from \(a_i\) to \(b_{i-1}\), counterclockwise. This is the local left-hand sector at the vertex, including the reflex case. The restricted cell can omit only points of the translated \(K_n\) that belong to another translated body: an excluded point whose gauge there is at most one has strictly smaller gauge at a competitor, except for boundary ties of zero area. Since the cells have disjoint interiors, the overlap estimate of Section 2 gives
\[
 \left|\operatorname{int}(\Gamma_n)\cap\bigcup_i(t_i+K_n)\right|
  \ \ge\ \sum_{i=1}^b S_{K_n}(a_i,b_{i-1})-o(n).
\tag{4}
\]
Discarding indices changes the sector sum by \(o(n)\) because areas are uniformly bounded.

Shoelace along the bent loop gives the exact signed identity
\[
 |\operatorname{int}(\Gamma_n)|=\operatorname{SA}(P_n)
                                  -\frac12\sum_{i=1}^b\det(a_i,b_i).
\tag{5}
\]
For each edge the insertion of \(q_i\) changes the cross-product sum by \(\det(a_i,d_i)=-\det(a_i,b_i)\). Also \(\operatorname{SA}(P_n)\le c_n b^2\). For completeness, split its straight edges at crossings and collinear overlap endpoints, cancel oppositely traversed coincident pieces, and decompose the resulting balanced directed graph into directed simple cycles. Each nondegenerate cycle has absolute signed area at most \(c_n\) times the square of its norm length, by the convex-hull perimeter bound and mixed-area inequality; any degenerate cycle contributes zero. The sum of lengths is at most the original length \(b\), and signed areas add. This proves the bound without assuming the center loop itself simple.

For side \(j\) there is exactly one contact decomposition \(d_j^*=a_j^*-b_j^*\) with \(a_j^*,b_j^*\in K_0\): they are the unique maximizers of \(\ell_j\) and \(-\ell_j\) on \(K_0\), respectively, since their difference faces sum to the one exposed vertex of \(D_0\). Thus (3) and compactness show \((a_i,b_i)\to(a_j^*,b_j^*)\) in the empirical sense on each side interval, and the incoming \(b_{i-1}\) has the same limiting \(b_j^*\) outside a vanishing fraction. Sector area is continuous under this convergence because the limiting rays are distinct (their support functional has opposite strict signs); boundaries of sectors and convex bodies have zero area. Opposite side intervals have opposite \(d_j^*\) and exchange the two contact points. Their sector contributions sum to \(|K_0|\) and their determinant contributions cancel. With the six equal-length side intervals this gives precisely
\[
 \sum_{i=1}^b\left(S_{K_n}(a_i,b_{i-1})+\frac12\det(a_i,b_i)\right)
                 = \frac n2 |K_n|+o(n).
\tag{6}
\]
Combining (2), (4), (5), (6), \(b\le n\), and Zhang's bound \(c_n\le |K_n|/6\), proves
\[
 |E_n|/|K_n|\le n^2/6-n/2+o(n).
\]
The argument applies to all subsequences of near-supremizing arrangements by the successive compactness choices, so proves the upper half of (1). The classical triangular lower construction finishes.

**Priority scope.** Exact original lower and open finite upper were checked in the archived journal issue. The leading companion checks the nearby segment Dido and lattice chessboard literature; targeted searches did not find the unrestricted linear correction. This note claims an \(o(n)\) error only.
