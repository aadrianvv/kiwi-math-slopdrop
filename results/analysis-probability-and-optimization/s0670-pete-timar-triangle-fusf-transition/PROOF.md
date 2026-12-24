# The exact free-spanning-forest transition for a tree of triangles

Write \(T_k\) for the infinite \(k\)-regular tree, \(k\ge3\), and put conductance \(w>0\) on each edge inside a \(K_3\) fiber of \(T_k\times K_3\), with conductance \(1\) on each of the matching edges between adjacent fibers. Put \(b=k-1\). There is a unique \(a\in(0,1/b)\) satisfying
\[
             w=\frac{(1-a)(1-ba)}{3a}.
\tag{1}
\]
The free uniform spanning forest (FUSF) is connected almost surely exactly when
\[
             4ba(1-a)^2\ \le\ 3(1-ba^2)^2.
\tag{2}
\]
Otherwise it has infinitely many components almost surely. In particular at the unweighted point \(w=1\) it is connected for \(3\le k\le12\), and disconnected for every \(k\ge13\).

This answers [Pete–Timár, Problem 6.4 in the author version, PDF p. 24](https://arxiv.org/pdf/2006.06387#page=24), from the paper first posted in 2020 and [published in Annals of Probability 50 (2022), 2218–2243](https://real.mtak.hu/162288/): the smallest simple cycle permitting disconnection is \(C_3\), and \(\operatorname{disco}(C_3)=13\). It also proves [Alexy–Borbényi–Imolay–Timár, Conjecture 1.1](https://arxiv.org/pdf/2011.12904#page=2) for \(H=K_3\), with explicit threshold, including connectivity at equality. The latter authors proved connectivity for all weights when \(H=K_2\), and gave large-weight sufficient conditions, not this triangle transition; the original Pete–Timár positive disconnection theorem for a cycle required a sufficiently large cycle. No other cross-section is claimed here.

## 1. An exact finite-volume sampling rule

Root \(T_k\) at \(o\) and exhaust by finite balls, using free boundary and weighted spanning trees (tree weights are products of edge conductances). A fiber is called a bag. A child branch of a bag with three vertices \(A=(A_1,A_2,A_3)\) consists of all descendant bags of one child together with the three matching edges from \(A\) to its first bag \(U=(U_1,U_2,U_3)\), including the vertices of \(A\) but not the horizontal edges at \(A\). When restricted to this branch, a spanning tree gives a spanning forest whose every component meets \(A\), since all edges leaving the branch are incident to \(A\). Call such forests groves. Their boundary partition records which \(A\) vertices they connect. There are five possible partitions: the three singletons, one of three choices of pair and singleton, or all three connected.

For a child branch of depth \(\ell\) let \(Z_\ell\) be the total weight for its separate-singletons partition. We prove that, after division by this common factor, the five weights are
\[
                      1,\qquad c_\ell,\ c_\ell,\ c_\ell,\qquad 3c_\ell^2,
\quad c_0=0,\qquad
 c_\ell=\frac{C_\ell}{1+3C_\ell},\quad C_\ell=w+b c_{\ell-1}.
\tag{3}
\]
A depth-zero branch is empty and has only three singleton boundary vertices. The normalized weights in (3) are precisely the forest weights of an abstract triangle of edge weight \(c_\ell\), summed by partition; for its triple partition use a uniform one of its three two-edge representatives. Replacing an actual grove by a forest with the same boundary partition on its three boundary vertices preserves all connectivity among the exterior vertices and preserves acyclicity when glued to any forest, as no two boundary vertices in a common grove component can be connected by an additional exterior route. The replacement introduces no extra component not meeting the retained vertices. Equivalently, one can test for cycles via the partition, since two connected pieces sharing two vertices with no common edges already make a cycle if their connecting paths are distinct.

For the induction at \(U\), replace each of its \(b\) child groves by a triangle representative carrying that child's color. Keep the actual triangle at \(U\) with its own color and the matching edges to \(A\). Grouping colored edges by their unordered pair gives total horizontal weight \(C_\ell\) on each of the three pairs, with parallel edges viewed as distinct when testing for cycles. Acyclicity permits at most one edge on a pair. With the common product of the child \(Z\)'s suppressed, the weights of each \(U\) partition are then \(1,C_\ell,C_\ell,C_\ell,3C_\ell^2\). For the three singleton partition at \(A\), every \(U\) component must attach to exactly one \(A\) via a matching edge. The aggregate weight is \(1+6C_\ell+9C_\ell^2=(1+3C_\ell)^2\): respectively there are one, two, or three choices of matching set per \(U\) partition of sizes \(1+1+1\), \(2+1\), or \(3\), with three partitions of sizes \(2+1\). For a specified \(A\) pair \(i,j\) and remaining singleton \(s\), matching \(i,j\) is mandatory. If matching \(s\) is present, the \(U\) partition must be the same pair and singleton, of weight \(C_\ell\). If it is absent, \(U\) must be connected, of weight \(3C_\ell^2\). For the \(A\) triple, all three matches and a connected \(U\) are necessary, giving \(3C_\ell^2\). Division by \((1+3C_\ell)^2\) gives (3).

This is also a sampling rule, not just a partition-function identity. For a prescribed \(A\) partition, choose the local matching set and the colored \(U\) forest from exactly the allowed cases with the product weights just counted. Conditional on the uncolored \(U\) forest, edge colors are independent, with weights \(w,c_{\ell-1},\dots,c_{\ell-1}\) divided by \(C_\ell\); if the required \(U\) partition is a triple, its uncolored tree is uniform among the three. Next expand each child according to the partition its color edges represent, taking independent true child groves conditional on their partitions, irrespective of which representative of a triple was used. This gives the weighted grove law: for each genuine child grove with triple partition, the three representatives have combined weight \(3c_{\ell-1}^2\), exactly its partition weight after normalization, and testing the exterior constraints did not distinguish those representatives. At the top bag \(o\), do the same except that there is no \(A\) or matching set above it, there are \(k\) child colors, and its uncolored triangle must be a spanning tree. The recursion thus generates exactly the weighted spanning tree of the finite ball product.

The recursion for \(c_\ell\) is increasing from \(0\) and bounded by \(1/3\), and its limit \(c>0\) satisfies \(C=w+bc,\ c=C/(1+3C)\). Define \(a=(1+3C)^{-1}=c/C=1-3c\). This gives (1) and \(0<a<1/b\). Conversely \(w(a)=\tfrac13(a^{-1}-(1+b)+ba)\) decreases from infinity to zero on this interval, so \(a\) is unique.

Use the same top-down rule on the infinite tree, with the fixed \(c\) in place of each child parameter. Each finite set of these auxiliary local choices converges in law from the finite ball constructions, since all choices in that set depend on finitely many levels of parameters, and the categorical probabilities are continuous at the positive limiting parameters. Thus the union of the actual, nonvirtual edges under the infinite rule is the FUSF. No interchange of a path event and the free limit is used here: only the finite real-edge marginal laws are identified in this way.

## 2. Exactly when an abstract connection fails to become a finite path

After expanding finitely many levels, keep the abstract colored forests of the unexpanded branches as virtual edges on their boundaries. With the actual edges in the expanded region these form a finite tree: inductively each replacement is by a forest with the same boundary partition, introducing no new separated interior vertex. When a virtual branch is expanded, remove its entire representative before inserting its new matching set and colored forest; in particular this is a simultaneous replacement of both edges of a triple. The real edges once revealed are never removed.

Fix two distinct vertices of the top bag. Its path in the current finite tree either uses only real edges, or requires some boundary pair connections of unexpanded branches. A needed branch has either a pair-and-singleton partition (type \(P\)) or a triple partition (type \(T\)); its task is to join the two specified vertices of that partition. For each such branch there is at most one task: its connected representative carrying the required vertices is a subtree of the current finite tree, and the global path intersects any subtree in a connected segment. A child component meeting its boundary in a single vertex attaches at that vertex only and cannot contribute to this path, whose endpoints are outside the branch interiors. Thus one may read the next tasks off the path after expanding precisely the current branches, without changing any required entry and exit in the exterior.

For type \(T\), all matching edges are present and \(U\) is a uniform triangle tree. Label its two selected edges as in §1. Each edge has probability \(\theta=ba\) of having a child color. The probability that **both edges of the entire \(U\) tree**, including an edge not on the requested path, have the same child color is \(r=ba^2\). This event is independent of the uncolored tree shape. If it occurs, all three \(U\) vertices connect through that one child, and the requested pair becomes one task of type \(T\) in that child. This is true even when the requested path in the abstract triangle used just one of its two edges: the conditional child partition is still a triple, and both abstract edges must be replaced together. Otherwise, each used child edge is by itself in its child color and gives a \(P\) task; actual edges need no tasks. The uncolored path has one edge with probability \(2/3\) and two with probability \(1/3\). Consequently the mean numbers of \(P,T\) offspring of a \(T\) task are
\[
                  t=\frac43(\theta-r),\qquad r.
\tag{4}
\]
Indeed the raw expected count of used child-colored edges is \((4/3)\theta\), and the same-child event subtracts \((4/3)r\) from this count and supplies one \(T\) task.

For type \(P\), the \(U\) pair case in §1 has probability \(C/(C+3C^2)=a\); it needs one child \(P\) task with probability \(\theta\) and no tasks otherwise. The remaining case has \(U\) triple and gives exactly the rule in (4). The expected offspring matrix, with rows indexed by parent \(P,T\) and columns by child \(P,T\), is
\[
                       M=
 \begin{pmatrix}
  a\theta+(1-a)t &(1-a)r\\
  t&r
 \end{pmatrix}.
\tag{5}
\]
The tasks form an exact finite-type Galton–Watson process after initialization at the top bag. Descendant tasks of one parent occur in distinct base-tree children; when the colors coincide there is one task only. The independent grove recursion gives independence across all needed branches given their types and required pairs, and by symmetry the actual pair labels do not change the offspring distribution. The possibly empty initialization is obtained from the top bag's colored triangle using the same simultaneous-replacement rule, with \(k\) colors rather than \(b\). In particular there is positive probability of a type \(P\) task there: take the uncolored tree with the requested pair adjacent, give their edge a child color, and give the other edge the actual color.

Extinction means that the virtual path eventually consists of actual edges, yielding a finite FUSF path. Conversely, if the tasks persist, the top pair path in every finite expanded tree uses some virtual edge. A finite path of real edges would be contained in some expanded tree, contradicting uniqueness of its path. This makes survival equivalent to disconnection of the chosen pair in the FUSF, rather than a statement just about finite-volume path length.

For \(b\ge2,\ w>0\), the matrix is strictly positive and the reproduction is bounded and nonsingular: there are positive probabilities of zero and of two offspring for either type, from choosing real colors or two different child colors on a two-edge route. The finite-type branching-process extinction criterion is therefore \(\rho(M)\le1\), including equality. In this case any pair in a fixed bag is connected almost surely, and by invariance this holds in every bag simultaneously. Across any chosen base-tree edge, at least one of its three matching edges belongs to the FUSF: these three edges form the entire cut, so each sufficiently large finite spanning tree uses at least one and this is a finite-coordinate event. Hence all bags connect to one another. If \(\rho(M)>1\), the initialization has positive chance of supplying a surviving task and hence a disconnected pair. The FUSF is ergodic under the transitive group by [Benjamini–Lyons–Peres–Schramm, Corollary 8.2](https://rdlyons.pages.iu.edu/pdf/usf.pdf#page=26). On this unimodular transitive network its component count is either one or infinity almost surely, by [Hutchcroft–Nachmias, weighted-network Theorem 1.10](https://arxiv.org/pdf/1506.00556#page=11) and independently Timár. The original Pete–Timár paper also gives the one-or-infinity implication for its product examples.

## 3. The critical parameter and the exact integer threshold

Here \(r<1\). For a strictly positive two-by-two matrix with bottom-right entry \(r<1\), \(\rho(M)>1\) holds exactly when the upper-left entry plus the product of off-diagonal entries divided by \(1-r\) exceeds \(1\). This follows by eliminating the second coordinate in the Perron eigenvalue equation, whose scalar right-hand side decreases as the eigenvalue increases above \(r\). For (5) this scalar test is
\[
 a\theta+\frac{(1-a)t}{1-r}>1
 \ \Longleftrightarrow\
 r+\frac{4ba(1-a)^2}{3(1-r)}>1,
\]
giving the strict complement of (2). The map \(H(a)=\sqrt{ba}(1-a)/(1-ba^2)\) increases strictly on \(0<a<1/b\): the sign of its logarithmic derivative is the sign of \(1-3a+3ba^2-ba^3\ge(1-a)^3>0\). Its limits are \(0\) and \(1\). Therefore the unique \(a_c\) with \(H(a_c)=\sqrt3/2\) gives a positive finite critical value \(w_c=w(a_c)\), with connectivity exactly for \(w\ge w_c\).

For \(w=1\), (1) gives \(b a^2-(b+4)a+1=0\) and \(0<a<1/4\). As \(b\) increases, \(a\) decreases strictly (at fixed \(a\), \(w(a)\) decreases as \(b\) increases). Substitution of \(ba=(1-4a)/(1-a)\) into (2) shows that the disconnected regime is
\[
  F(a)=4(1-4a)(1-a)^3-3(1-2a+4a^2)^2
      =1-16a+24a^2-4a^3-32a^4>0.
\]
The derivative is strictly negative for \(0<a<1/4\). At \(b=11\), the smaller positive root is \(>7/100\) since \(11(7/100)^2-15(7/100)+1>0\), and \(F(7/100)<0\). At \(b=12\) that root is \(<33/500\) since \(12(33/500)^2-16(33/500)+1<0\), and \(F(33/500)>0\). These strict rational comparisons and monotonicity finish the transition at \(k=b+1=13\).
