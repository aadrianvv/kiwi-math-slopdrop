# Fractional local dimension can grow linearly in the width

Let \(F(w)=\sup\{\operatorname{fldim}(P):P\text{ is finite and has width }w\}\). Then for every integer \(w\ge2\),
\[
                         \frac{2(w-1)}3\le F(w)\le w.
\tag{1}
\]
Thus the maximum-order growth in the width is linear, for fractional local dimension and hence also for ordinary local dimension. The construction below even gives \(\operatorname{fldim}(P)\ge 2w/3-O(1)\) on \(O(w^4)\) points of width exactly \(w\). This gives a growth-order answer to the **separate width question** of [Smith–Trotter, *Fractional Local Dimension*, Order 38 (2021), §6](https://trotter.math.gatech.edu/papers/155-Fractional_local_dimension.pdf#page=21), not an exact value of \(F(w)\) or a leading-constant claim. Their other §6 question fixes the number of points rather than the width. [Barrera-Cruz–Prag–Smith–Taylor–Trotter, Theorems 3.5 and 3.7](https://arxiv.org/pdf/1710.09467#page=10) give a tight result when only the width *after removal of a maximal antichain, or of the maximal elements,* is bounded; their entire poset may have arbitrarily larger width. The upper bound in (1) is the classical width bound for ordinary order dimension.

## 1. Common-coordinate chains and demanded reversals

Fix \(w\ge2\), \(B=w^2+1\), and \(N>2B\). For each \(i\in\{1,\ldots,w\}\) use a chain of points \((i,t)\), \(1\le t\le N\), with increasing integer coordinate \(t\). For \(i\ne j\) put \(D_{ij}=B+ij\) and define \((i,t)<(j,s)\) just when \(s-t>D_{ij}\). This already defines a strict partial order. Every relation increases \(t\). A same-chain step before or after a cross step preserves the required strict inequality for the latter's threshold. Two cross steps have total gain \(>2B\), exceeding every cross threshold (or giving increasing order if the first and last chains coincide). The \(w\) chains partition the order, and any fixed-\(t\) layer is an antichain of size \(w\), so the width is exactly \(w\).

For every \(i\ne j\) and \(1\le t\le N-D_{ij}\), the two points \(x=(i,t)\), \(y=(j,t+D_{ij})\) are incomparable. Demand their order \(y<x\) in the fractional local realizer. The number of distinct such directed demands, writing \(n=wN\), is
\[
  D_{\rm tot}=\sum_{i\ne j}(N-D_{ij})\ \ge\ w(w-1)(N-2B).
\tag{2}
\]
Indeed every equality pair has just one earlier time coordinate, determining its demand uniquely.

A partial linear extension (PLE) is a linear extension of the induced subposet on its selected vertices. Fix one PLE and its reversals of the above demands. Call the earlier-in-time points in at least one of these reversals active lows, and the later-in-time points active highs. The roles are disjoint: if one vertex played both roles, there would be two reversals forming \(z<y<x\) in this PLE while the time gains from \(x\) to \(y\) to \(z\) are at least \(B\) each. Then \(x<z\) in the poset, in contradiction to the PLE. Thus the reversal incidence graph is simple and bipartite, on a subset of the PLE's vertices.

## 2. A planar girth-six reversal graph

Represent an active low \((i,t)\) by the planar point \((i,t)\). At the position of an active high \(y=(j,s)\) in the PLE, consider the set of active lows still later in that PLE. All lie on or above the line
\[
                             \mathcal L_y:\quad t=s-B-ji .
\tag{3}
\]
For \(i\ne j\), strict inequality below the line would give the poset order \((i,t)<(j,s)\), impossible when that low is still later. For \(i=j\), the later low has \(t>s\), which is strictly above the line. The points of the current remaining set exactly on \(\mathcal L_y\) are precisely the reversals realized by \(y\). Each line identifies \(y\) uniquely: its slope is \(-j\), then its intercept is \(s-B\). In particular two active highs cannot share two active lows, so the incidence graph is \(C_4\)-free.

For highs with at least two incident lows, draw the closed segment \(S_y\subset\mathcal L_y\) spanned by the incident lows. Mark all incident lows, including intermediate collinear ones. For highs with just one incident low defer their leaf edges. If \(S_z\) comes later than \(S_y\) in the PLE, all its endpoints were still present after \(y\), so \(S_z\) is in the closed upper half-plane of \(\mathcal L_y\). Since the lines are distinct, any intersection is one endpoint of \(S_z\); it was a remaining low at event \(y\) and is therefore a marked common low. In particular at a relative-interior point of \(S_y\), every other incident segment is later, with its ray strictly on the upper side. Two segments meeting at endpoints of both have distinct ray directions.

Here are details turning these segments into a planar incidence drawing. For each \(y\) choose a thin triangle based on \(S_y\) with apex on its lower, exterior side, near its midpoint. All triangles can be chosen with pairwise disjoint interiors and with no low points inside. For disjoint segments there is positive separation. If two segments meet at an endpoint of both, make their triangle cones there narrower than half the intervening ray angle. If the meeting is at an interior point of the older segment and an endpoint of the later one, the entire thin later triangle can be chosen in the upper half-plane of the older line: its other endpoint is strictly above that line and its apex tends to its own midpoint, also strictly above. The earlier triangle lies below. These are finitely many pairwise positive-width conditions; make each triangle sufficiently thin to satisfy all, also avoiding the finitely many low points outside its base. The intersections on the bases are only shared marked lows, with the possible harmless exception of points removed before an event that lie on its base but are not incident to it. Put the high vertex at the apex and draw straight spokes to its marked lows; a spoke meets the base only at its own marked endpoint, and the spokes of one fan meet only at their apex. Shared low vertices are the only meetings between fans. Finally attach each single-neighbor high as a leaf in a small free angular sector at its low vertex. This is a planar drawing of the entire reversal incidence graph.

A simple bipartite \(C_4\)-free planar graph on \(v\) vertices has at most \(3v/2\) edges. One may peel degree-zero and degree-one vertices first, counting at most one edge per peeled vertex, including singleton and two-vertex components. In each remaining connected plane component every face boundary walk has length at least six: it has no immediate retracing at minimum degree two, and a shorter nonbacktracking closed walk would give a cycle of length below six. Euler's formula then gives the bound (in fact at most \(3(v-2)/2\) on such a component). Thus every PLE \(L\) realizes at most \(\tfrac32|L|\) demanded pairs.

For comparison there is also a planarity-free count giving \(2|L|\). The face along (3) with \(r\) incident lows provides \(r-1\) pairs adjacent on the remaining lower hull, with collinear intermediate vertices retained. Such a pair stays adjacent until an endpoint is deleted: its supporting line remains supporting under deletion and no point can be inserted between the endpoints along that segment. It is charged at most once since the line identifies \(y\). Charge it to its first deleted endpoint, which then has at most two such adjacent pairs. Add at most one initial demand per high; the disjoint active roles give \(2|L|\). The planar argument is what improves the factor to \(3/2\).

## 3. Fractional accounting

For any fractional local realizer let \(\omega_L\) be its PLE weights and \(M\) its largest point load. Every demand in (2) receives total reversal weight at least one, and \(\sum_L\omega_L|L|\le nM\) by summing loads over points. The planar bound therefore gives
\[
 D_{\rm tot}\le \tfrac32\sum_L\omega_L|L|\le\tfrac32 nM,\qquad
 \operatorname{fldim}(P)\ge \tfrac23(w-1)(1-2B/N).
\]
Choose \(N\) proportional to \(w^3\) for the asserted finite-size lower bound, or let \(N\to\infty\) at fixed \(w\) in (1). Finally \(\operatorname{fldim}(P)\le\operatorname{ldim}(P)\le\dim(P)\le w\); the last inequality follows by Dilworth and one full extension per chain placing each chain point above every point incomparable to it. This proves the claimed width-growth result.
