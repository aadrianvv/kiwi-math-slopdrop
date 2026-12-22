# Unlabelled two-cut reconstruction with additive triples: Euclidean row pivots

Companion to [the unlabelled two-cut theorem](stanley-tree-two-cut-ancestor.md). Independent proof audit passed; literature priority remains provisional. The theorem replaces the no-additive-triple restriction by a pivot condition, permitting arbitrarily many such triples; it does not solve Stanley's unrestricted conjecture.

## 1. Statement

Use \(n,h,f,S,N\) from the main note; the unique centroid and \(f_s\) are read from the one-edge cuts. For each distinct additive triple \(a<b<c\) in \(S\) with \(a+b+c=n\), mark its two larger labels \(b,c\). Suppose no marked label repeats across distinct triples. Then the unlabelled one- and two-edge cut records determine the full \(N\) matrix. In particular, if every repeated nonleaf fringe size occurs only at terminal rooted stars, the records identify the tree among all finite trees by the same decoder as in the main note. There is no bound on the number of triples; §3 gives arbitrary many in an explicit all-rivals noncaterpillar class. Distinct-pivot triples need not be disjoint, since a pivot can be the smallest label of another triple.

## 2. Subtractive Euclidean propagation

Let \(\Delta(u,v)\), for \(h\ge u>v\ge1\), be the difference of the ancestor entries of two trees with the same records, taking absent fringe orders as zero. Equal-size vertices never nest. If \(u+v\le h\), the largest part of partition \((n-u-v,u,v)\) has size \(>h\) and must contain the centroid. Its two-cut count, including when either order \(u,v\) is **absent**, is
\[
 f_u f_v-N(u,v)+N(u+v,u)+N(u+v,v).
\]
Absent sizes can be differences of outer and inner subtrees and cannot be dropped from this equation. Thus \(\Delta(u,v)=\Delta(u+v,u)+\Delta(u+v,v)\).

For \(u+v>h\), a nonzero entry requires an unordered three-part partition into three **distinct** actual fringe orders \(u,v,n-u-v\) in \(S\): all cuts contributing to the partition are disjoint, and otherwise only the pair \(u,v\) can vary. In detail, when the third size is absent, only that third component can contain the centroid; when it equals \(u\) or \(v\), the additional variable in the cut formula counts two equal orders and is just a known binomial; if an order exceeds \(h\), it cannot be detached. For each distinct additive triple,
\[
 \Delta(b,a)+\Delta(c,a)+\Delta(c,b)=0.
\]
Every such edge belongs to at most one additive triple, since the complementary order is determined by the two sizes. All three pair sums exceed \(h\), because \(n-h>h\).

A single top-pair entry \(\Delta(u,v)\), \(u+v>h\), propagates down the chain of unordered pairs obtained by the subtractive Euclidean rule
\[
 (u,v)\longmapsto(\max(v,u-v),\,\min(v,u-v)).
\]
Stop before the equal pair, which is not an entry. Each nonterminal pair has just this one successor: in a lower recurrence \(\Delta(p,q)\), a summand of outer size \(u\) and inner size \(v\) must have \(\{p,q\}=\{v,u-v\}\). If two initial entries have chains meeting at the same pair, their contributions add by the recurrence. The larger coordinate strictly decreases at every step, and an entry contributes to a given row sum with coefficient 1 exactly when its chain visits that maximum. This representation follows by descending recursion on \(u\) and may include chains passing through an absent coordinate; the actual sum at the absent entry is then zero, a further constraint not needed below. Likewise, a chain ending at an equal pair may be constrained by the equal-detachment coefficient, which we do not need.

For every row \(s\), \(\sum_{t<s}N(s,t)=(s-1)f_s\) because each rooted subtree of size \(s\) has exactly \(s-1\) nonroot proper descendants (all globally nonroot). Thus the difference has zero row sum. In a triple \(a<b<c\), put \(x=\Delta(b,a)\), \(y=\Delta(c,a)\), and \(\Delta(c,b)=-x-y\). Since \(c<n/2\), we have \(c<a+b\), hence \(c-b<a<b\), \(b>c/2\), and \(\max(a,c-a)<b\). The Euclidean chain of \((c,b)\) starts with successive maxima \(c,b\); the chain of \((c,a)\) starts at \(c\) and has no further maximum as large as \(b\); the chain of \((b,a)\) starts at \(b\). Consequently in the linear system of row-sum equations the column for \(x\) has greatest nonzero row \(c\), where its coefficient is \(-1\); the column for \(y\) has greatest nonzero row \(b\), where its coefficient is also \(-1\). These pivot rows do not repeat across the system. Starting at the largest pivot row, the only column whose parameter has not already been set to zero is its pivot column. Therefore all \(x,y\) vanish, all top entries vanish, and descending recurrence gives the whole matrix. This proves an all-rivals statement because the set of triples and the pivot test depend only on the common \(f_s\).

## 3. Arbitrarily many triples with distinct pivots

Fix \(k\ge1\), \(m\ge4k^2+10\), and \(n=16m+8\). The root has one ordinary leaf and three other branches of sizes \(8m+2,8m-2,6\). The last is a terminal star of size 6. The first is a chain of vertices of prescribed fringe orders
\[
 A_0,\ldots,A_{k-1},t_{k-1},\ldots,t_0,2,
 \qquad A_i=8m+2-8ki,\qquad t_i=8+8(k+1)i.
\]
The second is a chain of prescribed fringe orders \(B_0,\ldots,B_{k-1},6\), with \(B_j=8m-2-8j\). To realize any decreasing chain, give each nonterminal vertex the next chain vertex as one child and fill its order difference minus one with ordinary leaf children; the terminal vertex of order \(s\) has \(s-1\) ordinary leaves. The root is the unique centroid, since its largest branch has size \(8m+2<n/2\). The only repeated nonleaf fringe order is 6, at terminal stars.

If a nonproper example is desired, insert a bare unary vertex on the \(A_{k-1}\)-to-\(t_{k-1}\) and \(B_{k-1}\)-to-6 edges, removing one ordinary leaf at each upper end to preserve its fringe order. The size gaps are greater than 1. This introduces just two small fringe sizes \(t_{k-1}+1\) and 7, without changing any old orders or the centroid. Both new nonleaf orders are unique.

The \(A_i,B_j\) are the high sizes, all \(2\bmod4\); every other size is at most \(8k^2+1\). No triple with at most one high size can reach \(n\), by \(m\ge4k^2+10\); three high sizes sum to \(2\bmod4\), not \(n\bmod4\). Two high sizes from the same chain sum to \(4\bmod8\) and no small size is \(4\bmod8\). A cross-chain pair sums to \(0\bmod8\), so its third size must be \(t_\ell\). Its sum is \(n\) exactly when \(ki+j=(k+1)\ell\); reduction modulo \(k\), and then comparison, give \(i=j=\ell\) (trivial for \(k=1\)). Thus exactly \(k\) additive triples occur, namely \(\{A_i,B_i,t_i\}\), with pairwise distinct marked labels \(A_i,B_i\). For \(k\ge3\) the B chain already repeats core weight 8 at two degree-two core vertices, and the proper variant includes weights 2,6,8, with \(2+6=8\) and no large common modulus. The nonleaf core has a branchpoint, so the tree is not a caterpillar. For fixed \(k\) taking \(m\) large increases orders rather than diameter; letting \(k\) grow makes diameter and number of triples unbounded. The display is outside the arithmetic hypothesis of the main note. No assumption on the rival being built from these branches is used.

## 4. Scope and prior

Exact empirical probes are unnecessary for the proof; this is a deterministic row-elimination criterion. The classical labelled-cut comparison, recent centroid/support work, and original 1995 question are cited in the main note. This companion keeps the standard unlabelled input and additionally derives triangular identifiability from the additive-triple system and the universal row totals. It does not assert uniqueness when two largest-label pivots collide, or when repeated nonstar row labels block the matrix-to-tree decoder. No exact prior for this criterion was located in the original targeted search; priority remains provisional.
