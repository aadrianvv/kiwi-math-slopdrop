# Gap trees for all generalized twisted drawings of complete graphs

**Theorem (radial signatures, with existence).** Fix \(n\ge3\), an ordered list \(1,\ldots,n\) of vertex rays counterclockwise from a distinguished ray, and an origin \(O\). A generalized twisted drawing is circularly monotone about \(O\) and all its edges meet that distinguished ray. For \(i<j<k\), record whether the intersection of \(ij\) with the ray through \(k\) is farther from \(O\) than \(k\). The following are precisely the possible recorded arrays:
\[
       s_{ijk}=\mathbf 1_{\{\pi_i<\pi_{k-1}\}},
       \qquad \pi\in S_{n-1},
\]
where \(\pi\) is separable and its reduced ordered signed decomposition tree has **no two consecutive children of an internal node both nonleaves**. Here the leaves represent the \(n-1\) internal gaps; internal signs alternate down the reduced tree and indicate direct or skew sum. The permutation is uniquely determined by the recorded array. For every \(i<j<k<\ell\) the unique crossing is the nested pair \(i\ell,jk\) if \(\pi_i<\pi_{k-1}\) and \(\pi_j<\pi_{\ell-1}\) have the same truth value, and the separated pair \(ij,k\ell\) otherwise.

The theorem classifies **rooted radial signatures**, not unlabeled drawings or rotation systems; distinct admissible signatures can determine the same unmarked rotation system. Compared with Aichholzer–García–Tejel–Vogtenhuber–Weinberger [2025, Theorems 1–2](https://arxiv.org/pdf/2508.16178), the result gives a recursive generating structure for a *specified* angular order and seam rather than a rotation recognition test. Their realizability criterion is used below. The [companion](generalized-twisted-two-uncrossed.md) gives two completely uncrossed edges for this subclass. The [1992 Harborth–Mengersen question](https://jgaa-v5.cs.brown.edu/index.php/jgaa/article/download/3004/3034/3808#page=24) of two uncrossed edges in every crossing-maximizing drawing is not settled here, nor is the even-order Hamiltonian conjecture from [the 2024 generalized twisted paper, Theorem 1.5 discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC10771619/pdf/#page=9). No earlier exact gap-tree theorem found in targeted primary searches.

## 1. Extracting the permutation and the crossing rule

Use the lift of angle \(x\) and log radius \(y\) to a strip with periodic angular coordinate of period \(L\). Circular monotonicity means each edge meets each ray at most once (including endpoint intersections); the vertices have distinct angles. The edge \(ij\), \(i<j\), is the graph of a continuous function on \([x_j,x_i+L]\), since it takes the angular arc containing the seam rather than the other arc. It cannot meet \(O\), and its angular projection is one-to-one by circular monotonicity. At the seam all such graphs are present. In this section write \(s_{ijk}\) as a sign \(+\) for farther out, and \(-\) for nearer in.

For \(i<j<k\), compare the adjacent edges \(ij,jk\) on their overlap from \(x_k\) to \(x_i+L\). Their order does not change. It follows that the sign of \(jk\) at the ray through \(i\), relative to \(i\), is \(-s_{ijk}\). Also \(ij,ik,jk\) have this decreasing radial order at the seam for \(s_{ijk}=+\), and the reverse order for \(-\): compare \(ij,ik\) at \(k\), and \(ik,jk\) at \(i\). These comparisons are strict, because the drawing is simple and opposite arcs cannot pass through a vertex.

Fix \(i<j<k<\ell\), and put \(a=s_{ijk}, b=s_{ij\ell}, c=s_{ik\ell}, d=s_{jk\ell}\). The alternating pair \(ik,j\ell\) has one common angular interval from \(x_\ell\) to \(x_i+L\), and the two signs of the first minus second height at its ends are \(c,b\). The separated pair \(ij,k\ell\) on that same seam interval has endpoint signs \(b,c\). Thus if \(b\ne c\), both disjoint pairs cross, impossible: a simple drawing of \(K_4\) has at most one crossing. Consequently \(b=c\), and \(s_{ijk}\) depends only on \(i,k\); call it \(\tau_{ik}\). On the other overlap interval \([x_j,x_k]\) of the separated pair, the endpoint signs are \(d,a\). For the nested pair \(i\ell,jk\), the only overlap is \([x_\ell,x_i+L]\), with signs \(-d,a\). By continuity, proper crossings and simplicity, opposite signs give one crossing, equal signs give zero. This establishes the stated formula and exact maximality on every four labels.

The seam radial order also gives
\[
 \tau_{ik}=\tau_{j\ell}\ \Longrightarrow\ \tau_{i\ell}=\tau_{ik}
 \qquad (i<j<k<\ell).                                         \tag{1}
\]
For example, if the common sign is \(+\), then \(ij>ik>jk>j\ell>k\ell\) in seam height. A negative sign on the triple \(i,j,\ell\) would imply \(ij<i\ell<j\ell\), a contradiction. Reverse every inequality for the other sign.

Interpret \(\tau_{i,k+1}\) as the comparison of gap indices \(i,k\) for \(i<k\). In (1), take \(k=j+1\); the implication says every three gap indices have transitive comparisons (a 3-cycle would have equal consecutive signs and the opposite end sign). Hence these signs define the total order of a unique permutation \(\pi\). For four increasing distinct gap indices \(a<b<c<d\), (1) with \((i,j,k,\ell)=(a,b,c+1,d+1)\) prohibits precisely the orders \(2413\) and \(3142\). Conversely transitivity plus avoidance gives all of (1). We use the classical equivalence of avoidance with separability and reduced alternating decomposition trees; see [Bose–Buss–Lubiw (1998)](https://doi.org/10.1016/S0020-0190(97)00209-3) and [Bassino et al., *The Brownian limit of separable permutations*, §2](https://members.loria.fr/MBouvel/publications/pp2016.pdf#page=2). In this tree the sign of a gap comparison is the sign of the least common ancestor of the two leaves. Its descendants are consecutive intervals of gap indices.

## 2. Exactly the adjacent-nonleaf obstruction

For \(i<j<k<\ell<m\), consider gap intervals
\[
 I=[i,k-1],\quad J=[j,\ell-1],\quad K=[k,m-1].
\]
Write \(A,B,C\) for the tree signs at their respective least common ancestors, and \(D,E\) for those at the least common ancestors of \(I\cup J,J\cup K\). Each latter pair overlaps, so its two nodes are comparable and the union takes the higher node. In this notation the five bits for separated rather than nested crossing, on lexicographically listed quadruples, are
\[
            (A\mathbin{\oplus} B,\ A\mathbin{\oplus} E,\
                 D\mathbin{\oplus} E,\ D\mathbin{\oplus} C,\
                 B\mathbin{\oplus} C).
\]
The possible words when \(D\) is one of \(A,B\) and \(E\) one of \(B,C\) are the following eight, and \(11011\). The second column gives a relabeling: replace label \(u\) by digit \(u\) of the indicated permutation, then the rule of nested pairs in the usual \(T_5\) yields exactly that word.
\[
\begin{array}{c|c@{\qquad}c|c}
00000&12345&10001&14325\\
11101&15234&10111&23415\\
00011&21543&01111&23451\\
11110&15432&11000&32154
\end{array}
\]
For example when \(A=C\ne B\), the four combinations of \(D,E\) produce \(10001,11101,10111,11011\); when all three agree the word is \(00000\); in the remaining two sign cases only one of \(D,E\) varies, giving the other four listed words. The one bad word \(11011\) uses eight distinct edges among its crossing pairs \(12\!-\!34,\ 12\!-\!35,\ 15\!-\!24,\ 13\!-\!45,\ 23\!-\!45\), leaving two uncrossed edges. It is not \(T_5\) (four uncrossed), nor the other crossing-maximal simple \(K_5\), the convex one (five uncrossed). The \(K_5\) facts appear in [*Towards Crossing-Free Hamiltonian Cycles in Simple Drawings of Complete Graphs*, Figure 5](https://www.cgt-journal.org/index.php/cgt/article/download/47/31/316#page=8); the unique generalized twisted type is reiterated in the 2025 paper, p. 3.

The bad word means \(A=C\ne B=D=E\). Since \(D=B\ne A\), the node of \(J\) strictly contains the node of \(I\); similarly it strictly contains the node of \(K\). The child blocks containing \(I,K\) must be distinct (otherwise \(J\subseteq I\cup K\) would lie in that child), both nonleaves, and consecutive because \(k-1\) and \(k\) belong to them. Conversely if consecutive nonleaf children occupy gap blocks \(U,V\) meeting at positions \(k-1,k\), take \(i=\min U,j=k-1,\ell=k+1,m=1+\max V\). Both child signs are opposite to their parent sign in the reduced tree. The displayed intervals are exactly those children and the two adjoining leaves, yielding \(11011\). This proves the necessary restriction and the absence of every bad five word for the stipulated trees.

## 3. Constructing the drawing, with angular order pinned

A crossing formula is not by itself a drawing. We construct an **augmented** rotation system on the old labels and two additional anchors \(o,p\), to enforce the actual angles. The convention is that \(o,p\) represent log radius \(-\infty,+\infty\) on the sphere, with \(op\) the seam and \(ov,pv\) the lower and upper radial half-rays through \(v\). At \(o,p\) give these half-rays their angular orders around the two poles, including the seam between \(n\) and \(1\). At an old vertex \(v\) use the two angular groups from a cylinder: edges \(av\) for \(a<v\) are outgoing towards increasing angle; edges \(vb\) for \(b>v\) towards decreasing angle. In the first group, for \(a<b<v\), put \(av\) radially above \(bv\) just to the right of \(v\) exactly when \(\tau_{av}=+\). This is a total order, constructed by putting successively smaller \(a\) at the top or bottom of the whole ordered group. In the second group, for \(v<a<b\), put \(va\) above \(vb\) just to the left exactly when \(\tau_{vb}=+\); successively larger \(b\) go at one extreme. Take the cyclic order of these two linearly ordered direction groups between the two vertical rays, exactly as in an angle/radius chart. The same choice of orientation is used for all charts, including the two anchors. This prescription restricts to any ordered subset and gives the intended rotations of any wrapped drawing with the recorded signs, by the adjacent-edge orders in §1.

We verify small systems by exact arithmetic. Any four old labels have three gap comparisons and by (1) these give a permutation of three ordered gaps. For all six possibilities the following integer-height prototype is an actual wrapped simple \(K_4\) drawing. Put old vertices at height zero on rays \(x=1,2,3,4\) with period \(4\). For each edge \(ij\) linearly interpolate height on \([j,i+4]\) with zero endpoint heights. The table entries list interior heights at rays 1 through 4 by the indicated edge names; use them periodically. The seam may be any generic angle strictly between 4 and 5. Augment by the two poles, radial half-rays, and seam on the sphere.
\[
\begin{array}{c|rrr|r|r|rrr|c}
 &\multicolumn{3}{c|}{1}&2&3&\multicolumn{3}{c|}{4}&\\
\pi&23&24&34&34&12&12&13&23&\text{crossed pair}\\\hline
123&-1&-2&-3&-1& 1& 3& 2& 1&14,23\\
132&-3&-2&-1& 1& 1& 2& 1&-1&12,34\\
213& 1&-1&-2&-1&-1& 1& 2& 3&12,34\\
231&-1& 1& 2& 1& 1&-1&-2&-3&12,34\\
312& 3& 2& 1&-1&-1&-2&-1& 1&12,34\\
321& 1& 2& 3& 1&-1&-3&-2&-1&14,23
\end{array}
\]
These entries have the required signs on each vertex ray. The crossing column follows by comparing differences at the two ends of each unit strip on which both edges are present, shifting a copy by \(-4,0,4\) as needed. A strict sign change means exactly one proper crossing inside that strip. No distinct pair has equal differences at both ends; zero at a common endpoint is just that incidence, and all endpoint-sharing pairs have no strict sign change. All other radial intersections are separate because the nonzero heights on a ray are distinct, and nonzero; choose the seam away from the unique old crossing. This checks all augmented prototype incidences (parallel radial parts of the same ray meet only at their common old vertex, and distinct rays share just their appropriate pole). Any three old labels and the two anchors are obtained by restricting an augmented prototype, since either sign on three labels is possible. Every five-set including an anchor therefore has a realizable rotation system.

For a five-set of only old vertices its five four-vertex restrictions are actual simple \(K_4\) rotations by the prototypes. The table in §2 matches its five crossing pairs to a labeled standard \(T_5\). To check *rotations*, for each four-set the candidate and the standard rotations agree or globally reverse, because the crossed pair determines the simple \(K_4\) rotation up to reflection. Give that four-set the associated sign. For any one vertex of the five-set, the product of the four signs on four-sets containing it is positive: two cyclic orders on a four-element set differ in orientation on an even number of their four triples. (An adjacent transposition changes two triples.) Thus each excluded-vertex four-set's sign equals the product of all five signs, so they are all equal. The five-set's rotations are exactly those of \(T_5\) or its reflection, hence realizable.

Use the [five-vertex criterion for realizability of complete-graph rotation systems, Aichholzer et al. 2025 p. 2](https://arxiv.org/pdf/2508.16178#page=2), which they obtain from [Kynčl 2020, Theorem 1.1](https://doi.org/10.1007/s00454-020-00204-0) and the verified small enumeration. All induced five systems were checked, so the entire augmented system has a simple drawing. On fewer labels the prototypes suffice. The four-label restrictions pin the crossing pairs in any realizing drawing, as for \(K_4\) above. Thus the bidirectional radial paths \(o,v,p\) are internally disjoint from each other, and from \(op\); every old edge crosses \(op\), and meets each \(o,v,p\) in at most one point including incident endpoints. In fact the latter intersections and their choice of the lower or upper half-ray are the ones verified in the prototypes.

Map the disjoint two-pole paths and \(op\) to distinct radial rays on the sphere (successive pairs bound disjoint topological disks), sending \(o\) to the origin and \(p\) to infinity. By their stipulated rotation at \(o\) the angular labels and seam are as desired. The old drawing is now quasi-circularly monotone with respect to the old vertex rays. Apply the per-wedge rectification of [Aichholzer et al. 2024, Theorem 1.7 and §3.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC10771619/) to those wedges. It keeps the order of intersection points on each bounding ray, so all encoded radial signs survive. The old edges all have a portion joining the two boundaries of the wedge containing the seam, because they cross the seam and cannot meet either boundary twice (endpoint incidence included). That joining portion remains, so the rectified drawing is generalized twisted with the same seam angular gap. If desired, the same wedge-by-wedge construction on the slightly refined subdivision including the seam also keeps all seam intersections. This completes existence with the angular order and signature pinned.

## 4. Exact enumeration of the decorated signatures

For a fixed orientation, \(n\) ordered old vertex rays and a seam, let \(I(x)\) count unsigned admissible ordered tree shapes with a nonleaf root by the number of leaves. Each full shape with nonleaf root has two signings, determined by its root sign. At a node the list of children consists of optional single nonleaf children alternating with one or more leaf children, so the generating function of all possibly short lists with no adjacent nonleaves is
\[
             \frac{1+I}{1-x(1+I)} .
\]
Remove the empty and one-child lists. Thus \(I=(1+I)/(1-x(1+I))-1-x-I\), equivalently
\[
          I=x^2+(3x+x^2)I+2x I^2 .
\]
This gives \(2[x^{n-1}] I(x)\) radial signatures for \(n\ge3\), initially \(2,6,20,70,254,948,3618,14058,55432\). Reversal of all ranks changes the signature but not its crossing pairs. The number counted is not claimed to be the number of unmarked rotation systems.

**Unsettled application.** Exact scan of the radial signatures up to \(n=11\) finds at least two uncrossed edges in each, and for even \(n\le10\) some odd star-polygon cycle obtained by removing one vertex can be extended by inserting that vertex into one edge. Those finite checks are diagnostics, not a proof of either open property. The bare separable-permutation condition without the nonleaf adjacency restriction does not even ensure realizability: \(\pi=(3,4,5,1,2)\) gives only one abstract uncrossed edge on six vertices, and its forbidden \(11011\) is detected already on five. The tree condition is therefore essential.
