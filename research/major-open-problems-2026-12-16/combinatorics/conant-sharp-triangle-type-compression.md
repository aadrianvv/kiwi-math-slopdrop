# Sharp integer compression for finite triangle types

Exact scoped draft, 18 December 2026.

For increasing positive sequences \(S=(s_1,\ldots,s_n)\) and \(T=(t_1,\ldots,t_n)\), write \(S\sim T\) if \(s_k\le s_i+s_j\) precisely when \(t_k\le t_i+t_j\), for every \(i,j,k\) (indices can repeat).

**Theorem.** Every increasing positive real \(n\)-tuple \(S\) has an equivalent increasing positive integer \(n\)-tuple \(T\) with \(t_n\le 2^n-1\). The bound is attained in the worst case, for every \(n\): the minimum \(t_n\) in the class of \(s_i=2^i-1\) is \(2^n-1\).

**Scope.** This settles the sharp maximum-coordinate compression part of [Conant, Banff 2015 Problem 2, p.129](https://cdm.ucalgary.ca/article/download/71723/55020/218407#page=2), in its full class of triangle patterns, without associativity or the four-values condition. The printed problem asks additionally for \(t_i\ge2^i-1\) for every \(i\); in particular it forces \(t_n=2^n-1\) even in classes whose least maximum is smaller. Those extra lower constraints are not proved here. [Conant's 2015 dissertation, Conjecture 5.4.3, printed p.144](https://homepages.math.uic.edu/~gconant/Math/conant_thesis.pdf#page=164) asks the analogous stronger indexed statement for integral distance monoids, and verifies it for \(n\le6\). For a finite four-values spectrum the theorem preserves its additive order structure, by the equivalence in the problem statement. The result is a min–max equality for triangle types, not an all-order sum-equality (Freiman) compression theorem. Targeted searches by author, bound, and finite distance equivalence did not find an earlier proof of this upper bound.

## 1. Reduce to an augmented gain-edge determinant

Write \(x_0=0\). Choose \(x=(x_1,\ldots,x_n)\) satisfying \(x_1\ge1,\ x_{i+1}-x_i\ge1\), and for \(k>\max(i,j)\) require
\[
 x_k-x_i-x_j\le0\quad\hbox{if }s_k\le s_i+s_j,\qquad
 x_k-x_i-x_j\ge1\quad\hbox{otherwise}.
\]
All other triangle comparisons hold automatically. The polyhedron is nonempty by scaling \(S\). The minimum face for \(x_n\) exists and is compact (a nonempty sublevel set is bounded by the order constraints). Pick one vertex of this face; it is a vertex of the entire feasible polyhedron. Choose \(n\) independent tight rows \(Mx=b\), writing each with coefficient \(+1\) at the largest variable index. Each \(b_e\) is \(0\) or \(1\). The order rows, including \(x_1-x_0=1\), are of the form \(x_v-x_u=b_e\) with \(v>u\). Each sum row is a midpoint of the rows
\[
 x_v-2x_i=b_e,\qquad x_v-2x_j=b_e.
\]
Let \(M_n\) denote \(M\) with column \(n\) replaced by \(b\). By multilinearity, \(\det M_n\) is the average of the corresponding determinants after independently expanding every sum row. Each chosen array consists of one equation \(x_v-\alpha_e x_u=b_e\) per directed edge \(e:u\to v\) of a loopless multigraph on \(\{0,\ldots,n\}\), with \(0<\alpha_e\le2,\ 0\le b_e\le1\). Its matrix for the numerator uses the columns for vertices other than \(0,n\), plus the column \(b\). The lemma below bounds every such determinant strictly by \(2^n\).

By Cramer's rule the tuple \(t_i=|\det M|x_i\) is positive integral, strictly increasing, and has precisely the prescribed comparisons. Its largest entry is \(|\det M_n|\), at most \(2^n-1\). Finally the class of \(s_i=2^i-1\) requires \(t_1\ge1\) and \(t_{i+1}\ge2t_i+1\) because every \(s_{i+1}>2s_i\). Thus no universal smaller bound is possible.

## 2. The determinant lemma and its small cores

Consider a loopless multigraph with \(r+1\) vertices, \(r\ge1\) oriented edges \(u\to v\), and two distinct designated vertices \(a,c\). The augmented matrix has rows \(x_v-\alpha_e x_u=b_e\), with the \(a,c\) columns deleted and a last column of the \(b_e\)'s. Assume \(0<\alpha_e\le2,\ 0\le b_e\le1\). Its determinant has absolute value strictly less than \(2^r\).

**Graph reduction.** Expand along the last column. If the cofactor from deleting edge \(e\) is nonzero, then in the graph with \(e\) deleted each component's number of edges must equal its number of non-anchor vertices (the remaining rows and columns have separate blocks for components). Connectedness of each component implies that neither contains both anchors, the two anchored components are trees, and the others are unicyclic. Putting \(e\) back gives exactly one exceptional component: a tree containing both anchors; a unicyclic component containing one anchor; or an unanchored bicyclic component. All remaining components are ordinary anchored trees or unanchored unicyclic components. In this original graph, any cofactor with a nonzero term must delete an edge from the exceptional component: otherwise its excess of one row over non-anchor columns would still be present. Thus the full determinant factors, up to sign, as the augmented determinant from the exceptional component times the unaugmented determinants from the ordinary components. Equivalently, clear the \(b\)-entries in the square ordinary blocks by column operations; their determinants are nonzero if any cofactor is nonzero.

In any of these components, eliminating an unanchored leaf by its column factors out a coefficient of size at most two, so we may remove such leaves. An ordinary anchored tree therefore contributes at most \(2^{\#\mathrm{edges}}\). The remaining core of an ordinary unanchored unicyclic component is a cycle, allowing a two-edge cycle from parallel edges. Its determinant is, up to sign, the difference of the two products of gains around the cycle, with each product positive and at most \(2^{\#\mathrm{edges}}\); this also follows from the path computation below. Its contribution combined with the leaves satisfies the same bound.

For the exceptional component, after these leaf eliminations a two-anchor tree is a path between the anchors. A one-anchor unicyclic component is a cycle with a path to its anchor, possibly of length zero. An unanchored bicyclic core has degree at least two and \(\sum_v(\deg v-2)=2\). Suppressing degree-two vertices leaves a figure-eight (one vertex of degree four), a barbell (two cycles meeting the ends of a joining path), or a theta (three paths with common ends). The cycles here can be parallel-edge cycles, not single loops in the original graph.

**Path normalization.** Traverse a nonempty path of length \(\ell\) from \(x\) to \(y\), using coordinates with the same names. Let \(P\) be the product of gains of edges traversed in their orientation and \(D\) the product for the other edges. Eliminating internal variables collapses the path to
\[
 D y-P x=B z_*
\]
where \(z_*\) is the single common right-hand variable, i.e. its column is the augmented column up to sign. This collapse preserves the absolute determinant after dropping the internal variables: write a traversed equation as \(a_\nu x_\nu-c_\nu x_{\nu-1}=\widetilde b_\nu z_*\), with \(a_\nu=1,c_\nu=\alpha_\nu,\widetilde b_\nu=b_\nu\) for forward edges and \(a_\nu=\alpha_\nu,c_\nu=1,\widetilde b_\nu=-b_\nu\) for backwards ones. Elimination uses pivots \(\prod_{\nu<\ell}a_\nu\), which are absorbed by multiplying the last reduced row by that product. The same calculation works when start and end coincide, as in a cycle rooted at its junction.

The positive contributions to \(B\) for a forward edge \(\nu\) are \(b_\nu\) times the product of backward gains before it and forward gains after it; the negative terms for backward edges have the same coefficient rule. If there are \(f\) forward and \(g\) backward edges, their positive and negative totals are respectively at most \(D(2^f-1)\) and \(P(2^g-1)\). For example summing the forward-edge terms uses a decreasing geometric progression with ratio two, ignoring all backward-before factors except their upper bound \(D\). Since \(D\le2^g,\ P\le2^f\), the normalized transfer triple
\[
                (p,d,z)=(P,D,B)/2^\ell
\]
lies in the polytope
\[
 0<p,d\le1,\qquad p-1\le z\le1-d.                                           \tag{1}
\]
The closure of this polytope (allowing zeros) has seven vertices:
\[
 (0,0,\pm1),\quad(1,0,0),(1,0,1),\quad(0,1,-1),(0,1,0),\quad(1,1,0).
\]
In fact choose a common interpolation coefficient between the lower and upper affine bounds on \(z\), then express \((p,d)\) as the product of its two Bernoulli mixtures onto \(\{0,1\}^2\). This representation contains the corner \((1,1,0)\) with positive weight \(pd\) whenever (1) arises from a path.

## 3. Every normalized exceptional determinant is strictly below one

Normalize each collapsed row by the \(2^\ell\) for its path length. The factors \(2^\ell\) multiply to \(2^{\#\mathrm{core\ edges}}\), since these paths partition the core. We now show the bound on the determinant of the normalized rows (after a common sign change to the last column, if needed).

* A two-anchor path has determinant \(\pm z\); since \(p,d>0\), \(|z|<1\).
* A cycle based at a junction \(x\) gives a row \((a,z)\) on \((x,z_*)\), where \(a=d-p\). On a vertex of the transfer polytope, either \(a=0,\ |z|\le1\), or \(a=\pm1,\ z/a\in[-1,0]\). A one-anchor cycle with no path again has just \(\pm z\). With a path from the anchor to the junction the determinant is, up to sign, \(a z_0-d_0z\). If \(a=0\) its absolute value is at most one. Otherwise divide by \(a\) and use \(z_0-d_0(z/a)\in[z_0,z_0+d_0]\subset[-1,1]\). Bound first on the vertices for the cycle; the positive-weight corner \((1,1,0)\) gives a zero cycle row, hence makes the bound strict for an actual cycle.
* A figure-eight has determinant \(a_1z_2-a_2z_1\) for the two cycle rows. At their vertices, if \(a_1a_2=0\) the bound one is immediate; otherwise use the difference of two numbers in \([-1,0]\). The zero cycle row again makes it strict.
* In a barbell, let \((p_0,d_0,z_0)\) be the joining path from \(x\) to \(y\), and let \((a_i,z_i)\) be the two cycle rows at the endpoints. Up to sign the determinant is \(a_1a_2z_0-a_1d_0z_2+a_2p_0z_1\). At vertices for the cycle triples, if \(a_1a_2=0\) at most one term survives and is bounded by one. Otherwise after division by \(a_1a_2\) the result lies in \([z_0-p_0,z_0+d_0]\subset[-1,1]\). Strictness follows again from a zero cycle row of positive weight.
* In a theta, traverse every path between the same ordered endpoints. After harmless column signs/permutation the three rows are their triples \((p_i,d_i,z_i)\). At vertices, if any projection onto the first two coordinates is \((0,0)\), the bound one follows by expanding in that row since every \(2\times2\) determinant of \(0\)–\(1\) first-coordinate pairs is in \(\{-1,0,1\}\). If two projections agree, subtract their rows: the difference in the third coordinate has absolute value at most one (among nonzero projection corners), and the same cofactor argument applies. The remaining projections are \((1,0),(0,1),(1,1)\); the determinant is, up to sign, the sum of one number in \([0,1]\) and one in \([-1,0]\), hence bounded by one. The convex combination for actual path rows has positive weight on choosing \((1,1,0)\) in every row, which gives zero; again the actual bound is strict.

Multiplying the strict exceptional bound by the bounds for eliminated leaves and ordinary components proves the determinant lemma and thus the theorem.
