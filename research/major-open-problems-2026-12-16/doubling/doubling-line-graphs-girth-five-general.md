# Full girth-five line-root theorem: bounded spheres at arbitrary degrees

Research draft, 17 December 2026. This supersedes the regular-only volume conclusion in `doubling-line-graphs-girth-five.md` but keeps that proof and its separate Moore inversion barrier. Priority not cleared. In particular [Chen–Liu–Zhang, arXiv:2602.10396](https://arxiv.org/abs/2602.10396) treat positive curvature in a finite regular/amply regular context; the exact overlap of the local estimates should be checked before release.

**Theorem.** Let \(H\) be any connected simple graph, finite or infinite, of maximum degree \(D<\infty\), with no triangle or 4-cycle. If the half-lazy simple random walk on \(L(H)\) has nonnegative Ollivier curvature, every sphere in \(H\) has size at most \(\max(1,D^{D+1})\). In particular \(H\) and \(L(H)\) are uniformly doubling, with constants depending only on \(D\). No assumption on minimum degree, regularity, the number of triangles in \(L(H)\), or curvature of \(H\) itself is used. If \(H\) has a single vertex or edge the assertion on its line graph is vacuous or trivial; below take \(D\ge2\).

## 1. Exact local necessary inequality from line curvature

On a 2-path \(x-y-z\), put \(a=d_H(x),b=d_H(y),c=d_H(z)\), and let \(m\) be the number of cross edges joining \(N_H(x)\setminus\{y\}\) to \(N_H(z)\setminus\{y\}\). The two neighbor sets are disjoint; an intersection would give a 4-cycle. Their cross graph is a matching, since two neighbors of one vertex on the opposite side would give a 4-cycle. Thus there are exactly \(m\) matched vertices on each side. In the line graph \(G=L(H)\) at the edge \(e=xy,f=yz\), the residual left and right neighborhoods are the edge-vertices \(x u,z v\) over these two sets, respectively. By the distance check in the regular proof, a cross-line-distance is two exactly for a matched pair and three otherwise. The common neighbors are the other \(b-2\) edge-vertices through \(y\). Only the inequality
\[
 m\ \ge\ a+c-b-2 \tag{1}
\]
is used below, and it is needed only when \(a,c\ge2\).

For completeness assume \(a\ge c\) by swapping the endpoints of the 2-path, and put \(A=a+b-2,\ B=b+c-2\) for the degrees of \(e,f\) in \(G\). Set a potential on the union of the two closed stars:
- \(e=0,\ f=1\);
- all \(b-2\) common neighbors have value \(1\);
- the \(m\) matched left residual points have value \(0\), and the other \(a-1-m\) left residual points have value \(-1\);
- all right residual points have value \(2\).

This is 1-Lipschitz for the full line graph metric: the two sets of residual values never lie at distance one between one another; the only difference-three case uses an unmatched left point and so has distance three. A left point of value \(-1\) is at distance two from \(f\) and is not adjacent to a common neighbor, since their only possible shared endpoint would produce a triangle in \(H\). Likewise \(e\) and a right residual point are not adjacent. All other gaps are at most one. Extend the potential by McShane. The nonnegative curvature inequality on \(e,f\) gives \((P_G-I)g(f)\le (P_G-I)g(e)\), where
\[
 (P_G-I)g(e)=\frac{b-a+m}{A},\qquad
 (P_G-I)g(f)=\frac{c-2}{B}.
\]
Therefore
\[
 m\ge a-b+\frac{A(c-2)}{B}
   =a+c-b-2+\frac{(a-c)(c-2)}{b+c-2},
\]
which gives (1) when \(a,c\ge2\). This is a direct dual argument and does not require the two line-graph degrees to agree.

## 2. One-dimensional branching bound, including leaves

Fix any root \(o\) of \(H\). A vertex \(x\) at distance \(i\ge2\) has an inward 2-path \(x-y-z\) along any chosen shortest path. For each of its \(m\) matched residual neighbors \(u\), the matching supplies a path \(z-v-u\) of length two. Hence \(u\) is at root distance at most \(i\). The parent \(y\) is also not a child, and consequently (1) implies
\[
 \#\{v\sim_H x: d_H(o,v)=i+1\}\ \le \ a-1-m\ \le\ b-c+1
 \quad\text{if } a,c\ge2 . \tag{2}
\]

On a rooted geodesic \((v_0,\ldots,v_\ell)\) write \(d_j=d_H(v_j)\) for **degree** in this paragraph. The sequence \(d_0,\ldots,d_{\ell-2}\) is nondecreasing when \(\ell\ge2\). In fact if \(d_j>d_{j+1}\) for \(j+3\le\ell\), then \(v_{j+2}\) has a child on the path, so its degree is at least two; also \(d_j\ge2\). Apply (2) with grandparent \(v_j\), parent \(v_{j+1}\), and current vertex \(v_{j+2}\). Its right-hand side is at most zero, contradicting that child.

Form any rooted shortest-path tree by choosing one parent for each nonroot vertex; its tree depths are the original distances. Consider the ancestors on the tree path to any vertex at depth \(\ell\). If an ancestor \(v_i\) with \(2\le i\le\ell-1\) has at least two tree children, it has at least two outward H-neighbors and degree at least two. If \(d_{i-2}\ge2\), (2) shows \(d_{i-2}<d_{i-1}\). If \(d_{i-2}=1\), this grandparent can only be the root: an internal path vertex has two distinct path neighbors. The next vertex \(v_{i-1}\) is internal and so its degree is at least two, giving the same strict ascent. These strict ascents correspond to distinct edges of the nondecreasing sequence up to \(d_{\ell-2}\), and there are at most \(D-1\) of them. Root and depth one add at most two exceptional branching ancestors. Thus a root-to-depth-\(\ell\) path uses at most \(D+1\) branching vertices, not counting its endpoint. For \(\ell<2\) the claim is immediate.

To count the sphere, take the finite rooted subtree that is the union of all paths to depth \(\ell\) and suppress its unary chains. Its leaves are exactly that sphere. Its branching height is at most \(D+1\), and every branch has at most \(D\) children, so it has at most \(D^{D+1}\) leaves (induct on branching height, with height zero giving one leaf). This works independently at all finite or infinite roots.

Put \(W=\max(1,D^{D+1})\). For each integer \(r\ge1\), if some point is at distance \(r\) or farther then \(|B_H(o,r)|\ge r+1\) by a shortest path, and \(|B_H(o,2r)|\le1+2rW\) by the sphere bound. This gives doubling at most \(2W\). Otherwise the inner ball is already the whole component and the ratio is one. As in the regular proof, rounding yields real radii and the \(r<1\) bound is trivial. For a root edge \(e=xy\) in the line graph the same edge-path comparison gives \(|B_{L(H)}(e,r)|\ge |B_H(x,r)|/2\) and \(|B_{L(H)}(e,2r)|\le D|B_H(x,2r+1)|\). Apply H-doubling twice for integer \(r\), then round and use the bound \(2D-2\) on the line-graph degree at small radii. This also yields a uniform linear upper bound for the size of line-graph balls via the same upper comparison.

The argument is not a generic inversion of curvature; the Hoffman–Singleton graph demonstrates why that would be false. The no-4-cycle assumption is used exactly to make residual short pairs a matching and to keep the three-distance dual support. There is no claim yet for square-rich roots.