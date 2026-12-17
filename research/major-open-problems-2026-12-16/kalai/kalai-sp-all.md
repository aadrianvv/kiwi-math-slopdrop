# Kalai's \(3^d\) inequality for every \(K_4\)-minor-free graph

**Theorem.** For every connected simple graph \(G\) without a \(K_4\) minor, its symmetric edge polytope and its polar, the polytope \(L_G\) of Lipschitz potentials modulo constants, have at least \(3^{|V(G)|-1}\) nonempty faces including the polytope itself. No bipartiteness assumption is imposed.

Write \(s\) for the nonempty face count. We use the elementary even cycle count and the vertex gluing product from the [companion note](kalai-symmetric-edge-glue.md). Two-terminal profiles are inspired by [Mori–Mori–Ohsugi, §§3.2 and 6](https://arxiv.org/pdf/2612.21463), whose sharp \(K_4\)-minor-free result concerns an **upper bound for facet counts**, not this lower bound for all faces. Here we retain the full open terminal interval of a relative-interior face, not only the values at integer boundary-rooted labelings.

## 1. Terminal-slice calculus

For a connected two-terminal graph \(D\) with terminals \(u,v\), fix the potential of \(u\) at zero, and let \(t\) be the potential of \(v\). Put \(d_D=|V(D)|-1\). Each nonempty face of \(L_D\) contributes one set of values of \(t\) on its relative interior: either a singleton or a bounded open interval. Write \(F_D(t)\) for the number of these sets containing \(t\), **divided by \(3^{d_D-1}\)**, and \(I_D(t)\) for the same normalized count restricted to open intervals. The profiles are even. The corresponding counts on a parallel join of networks with no other shared vertices are pointwise products (for each of \(F,I\)). Indeed, the equality set of the defining signed edge inequalities determines the relative-interior face. A tuple of such faces glues precisely when their sets of values have nonempty intersection. These intersections are the terminal sets of the resulting faces, and are nonsingletons precisely when all contributing sets are open intervals. The normalizing exponents add.

Every vertex of \(L_D\) has a spanning tree of tight edges, since otherwise the active equalities admit a nonconstant translation direction. Thus each terminal-set endpoint is integral. In particular open intervals with nonempty intersection with a gap \((j,j+1)\), for integral \(j\), contain that whole gap. At either endpoint of a feasible unit gap the slice count is no larger than in the gap. To see this, at fixed feasible \(t\) the slice polytope has nonempty faces corresponding bijectively to the relative-interior faces meeting the slice, by their active equalities. Truncating the whole polytope to a closed unit gap produces no vertices over the open gap, hence gives the convex hull of its endpoint slices. In the remaining coordinates, an interior slice is a positive weighted Minkowski sum of the endpoint slices. Its normal fan refines both endpoint fans, including when an endpoint has smaller dimension and its fan has a lineality space. There are at least as many cones before specialization as afterwards: each limiting cone contains a cone of the refinement of the same relative dimension whose relative interior lies in that of the limiting cone. This proves the assertion. The same applies on any larger interval with no vertices over its interior.

For an arbitrary exterior network \(H\) use the abbreviations
\[
 X=F_H(0),\ Z=I_H(0),\quad Y=F_H(1/2),\quad
 U=F_H(1),\ V=I_H(1),\ W=F_H(3/2),\quad C=X+2(Y-Z).
\]
Thus
\[
 C\ge Y\ge \max(X,U),\quad X\ge Z,\quad U\ge V,\quad
 W\ge U\ \text{if }uv\notin E(H).
\]
The last statement uses that the terminal range includes \([0,2]\) when the distance is at least two, by the distance potential. Two exact identities are
\[
 X=\frac{s(L_{H/(u=v)})}{3^{d_H-1}},\qquad
 C+2U=\frac{s(L_{H+uv})}{3^{d_H-1}} .
\]
The first is restriction to \(t=0\). For the second, adjoining an edge allows \(-1,1\) as two separate singleton faces of its interval and \((-1,1)\) as the third. The \(H\)-faces meeting \((-1,1)\) are the union of the three slices at \(0,\pm1/2\), with two overlaps of size \(Z\) in normalized units. Indeed any terminal set containing both 0 and \(1/2\) must straddle 0 and conversely, and an interval containing both half-values contains 0. If the edge already belongs to \(H\), the formula counts \(H\) itself, since \(\pm1\) then occur only as singleton sets. Duplicated inequalities and loops after identifications are ignored.

## 2. Short path bounds

Write \(P_j\) for a path of \(j\) edges and use \(j\) as its subscript. Its terminal endpoints all have the parity of \(j\). Set
\[
 x_j=F_j(0),\quad y_j=F_j(1),\quad
 z_j=\begin{cases}I_j(0)&j\ \text{even},\\ I_j(1)&j\ \text{odd}.\end{cases}
\]
For even \(j\) one has \(F_j(1/2)=F_j(3/2)=y_j\) and \(y_j\ge x_j\ge z_j\). For odd \(j\), \(F_j(1/2)=x_j\ge y_j\ge z_j\), and \(F_j(3/2)=F_j(2)\) when \(j\ge3\).

The following entries are **before division by \(3^{j-1}\)**:
\[
\begin{array}{c|rrr}
 j& x& y&z\\\hline
 2&3&3&1\\
 3&13&7&4\\
 4&27&39&21\\
 5&141&81&71\\
 6&303&423&283\\
 7&1429&939&904\\
 8&3307&4287&3237\\
 9&13981&10201&10075\\
 10&34383&41943&34131
\end{array}
\]
To reproduce any entry, assign each edge increment one of fixed \(+1\), fixed \(-1\), or free. For counts \(p,q,r\) respectively with sum \(j\), the terminal set is \((p-q-r,p-q+r)\) for \(r>0\), and \(\{p-q\}\) otherwise, with multiplicity \(j!/(p!q!r!)\). Also \(F_3(2)=7/9\).

For even \(j\) one has \(x_j\ge1\) by terminal identification and the even cycle count (\(j=2\) by inspection). For odd \(j\ge3\), \(x_j+2y_j\ge3\) by adding an edge to get an even cycle. Also \(y_j\) for even \(j\) and \(x_j\) for odd \(j\) increase separately with \(j\) in steps of two. In fact, writing \(T_j(k)=\Pr\{\operatorname{Bin}(j,1/3)\ge k\}\),
\[
 y_{2m}=3[1-T_{2m}(m)-T_{2m}(m+1)],
 \qquad x_{2m+1}=3[1-2T_{2m+1}(m+1)] .
\]
This follows from the same interval test. Each tail decreases under \(j\mapsto j+2,\ k\mapsto k+1\), because the decrease is \([4-2k/(j-k+1)]\Pr\{\operatorname{Bin}(j,1/3)=k\}/9\) (nonnegative, with at least one strict decrease in each formula). In particular \(y_j\ge141/81>\sqrt3\) for even \(j\ge6\), and \(x_j\ge141/81\) for odd \(j\ge5\).

## 3. Structural induction and a retained-edge rule

Induct on vertex count. A single vertex or edge is immediate, and a cut vertex is handled by the product formula. A 2-connected \(K_4\)-minor-free graph is two-terminal series-parallel for suitable terminals (the standard characterization recalled just after [Mori–Mori–Ohsugi, Prop. 6.11](https://arxiv.org/pdf/2612.21463)). Use a binary decomposition by series and parallel joins starting from single edges. The root is a parallel join since a series root has a cut vertex. A deepest parallel join combines two simple paths \(P_a,P_b\) whose internal vertices have degree two in the graph; their terminals are \(u,v\). If it is the root we have a cycle. Otherwise the rest \(H\), after removing these two paths but keeping both terminals, is connected and contains a \(u,v\)-path. Indeed either child of the root has an exterior path between its terminals through the other child. This property passes down parallel joins, and through a series join the exterior path for a child uses the sibling and the parent's exterior path. No component of the rest can miss both terminals by connectedness of the original graph.

First suppose a path \(P_j\), \(j\ge2\), with internal vertices of degree two is attached along a retained edge of an arbitrary connected graph \(H\). This handles cycles by taking \(H\) to be one edge, and the preceding two-path decomposition whenever the terminal edge occurs, by removing one path of length at least two and leaving that edge. The required bound here holds whenever it holds for \(H\), without an odd-cycle restriction on the retained edge.

In fact the normalized count of the result for odd \(j\) is
\[
 Cx_j+2Uy_j\ge C+2U
\]
since \(C\ge U,\ x_j\ge1,\ x_j+2y_j\ge3\), by separating the open middle band and two endpoints. For even \(j\) the corresponding count is
\[
 X x_j+2 Y y_j-2 Z z_j+2 U y_j\ge X+2Y-2Z+2U=C+2U.
\]
Here the first three terms count the union at \(0,\pm1/2\); the last counts the singleton endpoints \(\pm1\) of the terminal sets of \(H\). Indeed the excess on the left is
\[
 X(x_j-1)+2(Y-Z+U)(y_j-1)+2Z(y_j-z_j)\ge0
\]
by \(x_j\ge1,\ y_j\ge\max(1,z_j)\), and \(Y\ge Z\). This proves the retained-edge rule.

There remain two paths of lengths \(a,b\ge2\) in parallel with a connected exterior \(H\) having no edge \(uv\). The graphs \(H+uv\) and \(H/(u=v)\) are smaller connected minors of \(G\), by shortening or contracting one of the two threads and deleting the other. Hence
\[
 X\ge1,\qquad C+2U\ge3.
\]
From now on all displayed lower bounds are for \(s(L_G)/3^{d_G-1}\), so the target is 3.

## 4. Two even paths

Assume \(2\le a\le b\) are even. The union of the slices at \(0,\pm1/2\) gives
\[
 X x_a x_b+2 Y y_a y_b-2Z z_a z_b
 \ \ge\ x_a x_b+2(y_a y_b-z_a z_b).
\]
When \(a,b\ge6\), just the \(1/2\) slice gives more than 3. If \(a=2,4\) and \(b\ge6\), the last expression is at least \(1+2(y_a-z_a)y_b\ge1+(4/3)(141/81)>3\). For \((a,b)=(2,4),(4,4)\), direct substitution gives more than 3.

For \((2,2)\), let \(H_k\) be \(H\) with \(k\) parallel new two-edge paths. With \(T=F_H(2)\), the **unnormalized** count is exactly
\[
 s(L_{H_k})=3^{d_H-1}\big[3^k(X+2Y+2U+2W-4V)+2(T-Z)\big],\qquad k\ge1.
\]
Indeed at \(0,\pm1/2\) the preceding union count gives \(3^k(X+2Y)-2Z\) before restoring the exterior normalization. Adding 1 contributes \(3^k(U-V)\), and \(3/2\) then contributes \(3^k(W-V)\), because the path intervals containing any of these positive values coincide and an \(H\)-interval containing consecutive values must straddle 1. The negative values give the same counts, and at \(\pm2\) the path requires an endpoint singleton, yielding two contributions \(T\). This exhausts the possibilities by integrality. Either \(T\ge Z\), and \(X+2Y+2U+2W-4V\ge3\) suffices since \(U,W\ge V\), or \(T<Z\) and the count for \(k=2\) is at least three times that for \(k=1\), which satisfies the desired bound by induction.

## 5. Two odd paths

Let \(3\le a\le b\) be odd. Count first the union at \(0,\pm1/2\), and then add the two slices at \(\pm1\), obtaining
\[
 C x_a x_b+2 U y_a y_b-2V z_a z_b .
\]
At \(1\), the intersection with the former union consists of intervals straddling 1, and similarly at \(-1\). For \(a,b\ge5\), or \(a=3,b\ge9\), just \(C x_a x_b\) is greater than 3, by §2 and \(C\ge1\). For \(a=3,\ b=5,7\), put \(\alpha=x_a x_b,\ \beta=y_a y_b-z_a z_b\). Then \(\alpha\ge (13/9)(141/81)\) and \(\beta\ge(y_3-z_3)y_b\ge1/3\), by the table. These suffice since
\[
 \alpha C+2\beta U=(C-U)\alpha+U(\alpha+2\beta)\ge C+2U .
\]

It remains to consider \(a=b=3\). Add the slices at \(3/2,-3/2\). The new contribution from \(3/2\) is \(W F_3(2)^2-V z_3^2\): an interval containing \(3/2\) also meeting any previous slice must straddle 1, and conversely every interval straddling 1 contains \(3/2\). The same applies on the negative side. Since \(W\ge U\) and \(F_3(2)=7/9\), the resulting lower bound is
\[
 C(13/9)^2+4U[(7/9)^2-(4/9)^2]\ \ge\ C+2U
\]
by \(C\ge U\) and \(169+4(49-16)>3\cdot81\).

## 6. Mixed parity

Let \(a\ge2\) be even and \(b\ge3\) odd. Count the slices at \(0,\pm1/2\). Their union yields
\[
 x_b(X x_a+2Y y_a-2Z z_a)\ \ge\ x_b\,[x_a+2(y_a-z_a)].
\]
Here \(x_b\ge13/9\). The bracket exceeds \(27/13\): for \(a=2,4,6,8\) substitute the table, and for \(a\ge10\) it is at least \(y_a\ge y_{10}=41943/19683>27/13\) since \(y_a\ge x_a\ge z_a\). This finishes the induction.

The proof concerns the total face count. The [equality addendum](kalai-sp-equality.md) classifies every minimizer in the class. It does not assume monotonicity on adding an edge. The minor assumption enters only to find the two threads and apply induction on the indicated smaller graphs.

## Scope and literature screen

Targeted searches combining “series-parallel”, “\(K_4\)-minor-free”, “symmetric edge polytopes”, “Lipschitz polytopes”, “total number of faces” and “Kalai \(3^d\)” did not locate this bound. [Mori–Mori–Ohsugi](https://arxiv.org/abs/2612.21463) explicitly treat these graphs by terminal profiles for facets of the symmetric edge polytope, i.e. vertices of its polar; that is the closest proof-structural comparison. [Ferroni](https://arxiv.org/abs/2607.02424) studies the different invariant of Ehrhart \(h^*\)-polynomials, not the total number of faces. The single-cycle subcase also belongs to the central cube sections covered by [Central hyperplane sections of Hanner polytopes and Kalai’s \(3^d\) conjecture](https://hexagonmath.org/2611.01416v1). No general priority assertion is intended.

[Exact replay](kalai-sp-all-replay.py) checks the path table, lower bound and equality classification on every connected labeled simple graph without a $K_4$ minor on up to five vertices. The proof does not depend on these graph computations.
