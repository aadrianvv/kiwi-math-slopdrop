# Root-free online reduction of geometrically decreasing trees to ultrametrics

Research draft. Proposed proof, not externally reviewed. The reduction and its matching lower bound are independent of the Euclidean construction.

## Statement

As in [Licht, Newman and Rabinovich, ESA 2026, §2 and Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.39/LIPIcs.ESA.2026.39.html), an $\alpha$-tree is a positively edge-weighted rooted tree, $0<\alpha<1$, in which along every path from the root to a leaf each successive edge length is at most $\alpha$ times the preceding length. Edges to different children need not have equal lengths. Use the **sum** of edge lengths on vertex-to-vertex paths as the input metric $\rho$. We also allow vertex subsets. We do not mean the metric on the solid edges, with arbitrary interior points as input.

**Reduction theorem.** Given only distances to previously exposed points, in arbitrary order, we can maintain an ultrametric $U$ on the exposed points, with all old values fixed and
$$
\frac{1-\alpha}{2}\rho(x,y)\le U(x,y)\le
                  \frac{2}{1-\alpha}\rho(x,y). \tag{1}
$$
Neither the tree, its root, $\alpha$, nor a bound on the number of points is needed. The worst-case distortion order $(1-\alpha)^{-2}$ for this online **ultrametric** target is optimal as $\alpha\uparrow1$, even with the root first and a known bound on the input size.

**Euclidean consequence.** Composing (1) with the [unknown-horizon embedding](NO-HORIZON.md), based on [the prefix construction](PROOF.md), gives a deterministic online embedding in $\mathbb R^d$ of distortion at most
$$
\frac{4}{(1-\alpha)^2}\,
q^{1/d}\exp\!\left(O_d\!\left(\sqrt{\log q\,\log\log(3q)}\right)\right)
$$
at every exposure count $q\ge2$, again with neither a known root nor a known horizon. Here distortion means expansion times contraction. For fixed $\alpha,d$ the exponent of $q$ is sharp by stars (take the equilateral set of leaves). This is **not** a matching lower bound in $\alpha$ for Euclidean targets.

For comparison, Licht–Newman–Rabinovich Theorem 6 gives $O(d q^{2/d}\log q/\log(1/\alpha))$ under a root-first and known-$q$ assumption. Their [full preprint](https://arxiv.org/abs/2607.10624), in particular Theorem 9, also treats the online problem of non-natural exposure order by passing to another tree. Here we pass directly to an ultrametric with a persistent mark rule. The improvement in the Euclidean exponent is for fixed $\alpha,d$; we do not claim domination of every parameter range when $\alpha$ varies.

## 1. Constructing the visible hull

Maintain the minimal subtree spanned by the exposed points, with degree-two unexposed vertices suppressed, each compressed edge carrying its true length. Exposed vertices, even of degree two, are retained. This construction does not require seeing any hidden vertices in advance.

Indeed, upon arrival of $x$ its path to the old hull meets it first at a point $a$ (possibly $a=x$). With one old point the rule is immediate. Otherwise
$$
\rho(x,a)=\min_{y\ne z\ {\rm old}}
\frac{\rho(x,y)+\rho(x,z)-\rho(y,z)}2.
$$
Each quantity minimized is the distance from $x$ to the path $[y,z]$, and their union is the hull. On any minimizing path locate $a$ at distance $\rho(x,y)-\rho(x,a)$ from $y$. Split the compressed edge at $a$ if it lies in an edge interior; if $a$ is an existing vertex no split is made. Attach $[a,x]$ if its length is positive, otherwise just record $a$ as exposed. All such split or attachment points are genuine vertices of the underlying tree: either the new input vertex or a junction of vertex paths. In particular no update cuts through the interior of a genuine edge. This assertion holds relative to any underlying realization of the entire input; the algorithm itself only uses distances.

## 2. Tariffs and persistent marks

An edge newly assigned a tariff gets the tariff $T$ equal to its current length. Choose a left and right endpoint by a deterministic convention (for instance order the visible vertices by creation, numbering a newly created junction before a new leaf). Put a permanent mark at its midpoint, with ties assigned to the left-hand side. For an edge $[a,x]$ newly attached to the hull do this immediately.

When a compressed edge is split, keep its old tariff on the piece containing its mark; if split exactly at the mark, keep the tariff on the left piece in the original orientation. The other piece gets a new tariff and midpoint mark. The surviving mark stays at the **same position**, not the new midpoint. Computationally one stores the inherited orientation and the coordinate of the mark from the current left endpoint. If a split at coordinate $b$ is strictly before the mark, the latter coordinate decreases by $b$ and the mark stays on the right piece; otherwise it stays on the left piece with unchanged coordinate. A surviving mark may therefore sit at a right endpoint, in which case any later interior split keeps it on the right piece. Splits are only at interior points, so there is no ambiguity at old boundaries.

At each stage define $U(x,y)$ for $x\ne y$ as the **largest tariff** along the compressed path between them, and take $U(x,x)=0$. It is an ultrametric since a path is contained in the union of the two paths via a third vertex. Each tariff dominates its current edge length, because this is true at assignment and lengths of inherited pieces only decrease. Hence splitting preserves all old path maxima: the old tariff remains on one piece, the other has tariff at most the old one, and any old path using the old edge now traverses both pieces.

To bound an inherited tariff from above, return to the original assignment segment of length $T$. Mark the genuine edge whose interior contains the midpoint, or the genuine edge immediately to the left if the midpoint is a vertex. The update rule ensures this entire genuine edge remains in the compressed piece carrying tariff $T$ forever. Break the original segment into its two monotone arms at the lowest common ancestor of its endpoints in the hidden rooted tree, allowing an empty arm. On the arm containing the marked edge, the path from the upper endpoint of that edge down through the edge to the outer endpoint of the arm has length at least $T/2$: it includes the half-segment on that side of the midpoint. If the midpoint is the lowest common ancestor, use the left arm. This length is at most the marked edge length times $1/(1-\alpha)$ by geometric decrease. Thus the marked edge has length at least $(1-\alpha)T/2$. This proves the upper bound of (1).

Finally, on any original path each of the two monotone arms has length at most the largest genuine edge length on the path divided by $1-\alpha$. Each such edge lies in a compressed edge whose tariff dominates its length. This proves the lower bound in (1).

## 3. A lower bound for the intermediate problem only

Let $\alpha\ge1/2$ and $m=\lfloor(1-\alpha)^{-1}\rfloor$. Against any deterministic online algorithm quoting ultrametric distances, expose the root and a leaf at distance one, so the initial expansion is some $E_0>0$ (otherwise the distortion is infinite).

Run at most $\lceil 2\log_2 m\rceil$ rounds. At the beginning of a round let $E$ be the largest expansion so far. Start growing a new path from the root, exposing its vertices in order, with the intended $m$ edge lengths
$$
1,\alpha,\ldots,\alpha^{m-1}.
$$
They are all at least $1/4$, since $\alpha\ge1-1/m$ and $(1-1/m)^{m-1}\ge e^{-1}$.

If no edge on this arm is quoted an ultrametric distance at least $8E/m$, the entire arm of length at least $m/4$ has endpoint image distance at most $8E/m$ by the strong triangle inequality. Distortion is then at least $m^2/32$, and we stop.

Otherwise, at the **first** edge reaching this threshold stop extending the arm. Subdivide that newest edge into $m$ edges in geometric progression with ratio $\alpha$ and the same total length, exposing the intermediate vertices. This is consistent with every reported input distance: no subsequent portion of the arm had been exposed, and the first piece satisfies the upper bound from the preceding edge, if any. Each piece has length at most $4/m$, since the normalizing geometric sum is at least $m/4$. By ultrametricity and irrevocability at least one piece has image distance at least $8E/m$. Hence the new expansion is at least $2E$.

If all rounds double the expansion it is at least $m^2 E_0$, while contraction is at least $1/E_0$ from the initial pair. Either way the distortion is $\Omega(m^2)$. We used at most $2+(2m-1)\lceil 2\log_2 m\rceil$ points, and may pad to this many by additional root leaves. Thus a known size does not help. This argument depends on ultrametricity of the output and supplies no corresponding obstruction for Euclidean outputs.
