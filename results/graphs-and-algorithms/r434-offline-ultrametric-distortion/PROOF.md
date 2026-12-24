# Constant-factor approximation for minimum-distortion embeddings of ultrametrics in fixed-dimensional Euclidean space

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r434.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

Let $U$ be an $n$-point ultrametric, $n\ge2$, and $d\ge2$ an integer. Write $\mathrm{OPT}$ for the infimum distortion of embeddings into $\mathbb R^d$ with its Euclidean norm. We use the noncontracting normalization:
$$
U(x,y)\le |F(x)-F(y)|\le c\,U(x,y)\quad(x,y\in X).
$$
The input is a rooted tree with the points as leaves, leaves of label zero and positive internal labels nonincreasing toward the leaves. The label of the lowest common ancestor of two distinct leaves is their distance. Assume no unary nodes, or suppress them in a first linear scan.

**Theorem.** There is a deterministic construction with distortion at most
$$
O(d^{7/2})\,\mathrm{OPT}
$$
with an absolute implicit constant. On the given tree it uses $O_d(n\log^4(2n))$ arithmetic operations and comparisons, without dependence of this count on the spread $\Delta$ (ratio of largest to smallest positive distance). No knowledge of $\mathrm{OPT}$ is required. For rational input the construction uses rational arithmetic and has polynomial bit complexity for fixed $d$. The near-linear bound is on arithmetic operations, **not** bit complexity, and does not include reading a distance matrix.

**Problem and comparison.** [Bădoiu, Chuzhoy, Indyk and Sidiropoulos, *Embedding Ultrametrics Into Low-Dimensional Spaces*, SoCG 2006](https://people.csail.mit.edu/tasos/papers/ultrametrics_socg2006.pdf) study this relative approximation problem and give, among other results, distortion $O(\mathrm{OPT}^3)$ in the plane. [De Berg, Onak and Sidiropoulos, *Fat Polygonal Partitions with Applications to Visualization and Embeddings*, JoCG 4 (2013), 212–239, §7, Theorem 5 and following remark](https://pure.tue.nl/ws/portalfiles/portal/3816005/573340036665443.pdf#page=26) give a polynomial-time $O(\sqrt d\log^3\Delta)$ approximation for fixed $d$ and ask for near-linear running time on a tree representation. See also their [paper online](https://onak.pl/download/publications/deBerg_Onak_Sidiropoulos-fat_polygonal_partitions.pdf). We use the earlier Brunn–Minkowski volume lower bound (their Lemma 7 and the preceding discussion) in a slightly different normalization. Neither that lower bound nor the use of rectangular partitions is claimed as new. [Licht–Newman–Rabinovich](https://arxiv.org/abs/2607.10624) study online worst-case distortion for related inputs, not approximation to the individual offline optimum. [Bathie–Lagarde](https://arxiv.org/abs/2503.13409) study fitting a metric by an ultrametric, the reverse target direction.

The main change is **not** to insist on a box for each input-tree node. After a binary refinement, a spatial box is assigned to a contiguous segment of the leaf order. Its volume comes from a new evaluation on the restricted tree. Splitting a segment does not double-charge any binary branching toll. We show that the available volume pays for the separation gap, and that we can protect all the small ultrametric clusters while finding a balanced cut. The construction is offline; it does not address online embeddings, exact optimization, or arbitrary metric inputs.

## 1. Rounding and the lower predictor

Round the input to a hierarchy with labels $r_v$ such that every child of an internal node $v$ has label at most $r_v/2$. Starting at the root, keep its label and merge into it every internal descendant of label greater than half this label. Repeat in the resulting child subtrees. This is a single traversal with no intervening empty levels. The new ultrametric $U'$ satisfies $U\le U'\le2U$.

On this rounded tree put
$$
A_v=0\quad(v\text{ a leaf}),\qquad
A_v=\Big(\sum_{w\text{ child of }v}(A_w+r_v)^d\Big)^{1/d}
\quad(v\text{ internal}).
\tag{1}
$$
Then
$$
1\le \max_{v\text{ internal}} A_v/r_v\le 12\,\mathrm{OPT}+2.
\tag{2}
$$
Indeed any noncontracting embedding for $U$ of distortion $c$ becomes one for $U'$ of distortion at most $2c$ on dilation by two. Let $E_v$ be the union of closed balls of radius $r_v/3$ about all embedded descendant leaves, and write $b_v=(|E_v|/\kappa_d)^{1/d}$ with $\kappa_d$ the unit ball volume. For distinct children the sets obtained by expanding $E_w$ by a ball of radius $(r_v-r_w)/3$ are disjoint, since their centers have distance at least $r_v$. These sets form $E_v$. Brunn–Minkowski gives
$$
b_v^d\ge\sum_w (b_w+r_v/6)^d,
$$
also for point children. Hence $A_v\le6 b_v$. All of $E_v$ lies in a ball of radius $(2c+1/3)r_v$ about one leaf. In particular $A_v/r_v\le12c+2$. This proves (2).

We will use numerical upper estimates $a_v$ satisfying
$$
A_v\le a_v\le 2 A_v,\qquad
\sum_w(a_w+r_v)^d\le a_v^d,\qquad a_{\rm leaf}=0.
\tag{3}
$$
They are obtained bottom-up by rounding each $d$th root upwards with additive error at most $r_v/(100n)$. At any internal node this is a relative factor at most $1+1/(100n)$, and (1) propagates the maximum of the child factors, so even the product over a full path is below two. We have $A_v\le 2n r_v$ by bounding the norm by the sum and counting all descendant edges. Bisection on a fixed multiple of $[0,n r_v]$ therefore suffices in $O_d(\log(2n))$ operations per gate in addition to summing over its children.

## 2. Binary refinement with controlled capacity

Replace the fanout at each internal $v$ by a binary tree whose internal vertices all have label $r_v$, preserving $U'$. The list of its leaves consists of the original children $w$ with weights
$$
m_w=(a_w+r_v)^d .
$$
Recursively split the list into two groups so that every non-singleton child group has at most $2/3$ of its parent's weight. Isolate a weight exceeding $2/3$ of the total if present; otherwise use a weight between $1/3$ and $2/3$ if present, or accumulate smaller weights until reaching $1/3$. In these rules fractions are of the current total. Fix an order of the two groups at each split and hence a left-to-right leaf order.

On the entire resulting binary tree put
$$
C(u)=0 \quad(u\text{ a leaf}),\qquad
C(u)=r_u+\big(C(u_1)^d+C(u_2)^d\big)^{1/d}
\quad(u\text{ internal}).
\tag{4}
$$
We claim
$$
C(u)\le K r_u,\qquad
K=40 d^2 \max_{v\text{ original internal}} a_v/r_v ,
\tag{5}
$$
where original means before binary refinement but after rounding.

Here is the fanout estimate. Within the binary replacement of $v$, let $m_z$ be total weight below each local node $z$, and put $q=1-1/d$. For any local subtree,
$$
\sum_{z\text{ internal}}m_z^q\le 3d\sum_{w\text{ local leaf}}m_w^q .
\tag{6}
$$
Distribute each $m_z^q$ among its local leaves proportionally to weight. The resulting factors $m_z^{-1/d}$ grow geometrically down a leaf's chain of internal ancestors and are at most $m_w^{-1/d}$, with geometric sum factor at most $(1-(2/3)^{1/d})^{-1}\le3d$.

Put $L=40d^2$ and $T_z=C(z)/L$. Induct over the original tree so that at each local leaf $w$ we already have $T_w\le a_w$. The spare $d$th power there is at least
$$
m_w-T_w^d\ge r_v m_w^q .
$$
At every local internal $z$ we have $T_z^d\le m_z$. To prove this by induction, suppose it holds below $z$. By the mean value theorem the increment
$$
T_z^d-T_{z_1}^d-T_{z_2}^d
\le (3d/L) r_v m_z^q,
$$
since the local toll in $T$ is $r_v/L$, $m_z^{1/d}\ge r_v$ and $(1+1/L)^{d-1}\le3$. Summing the increments in the local subtree of $z$, (6) shows they fit within the spare leaf powers. This proves the assertion. In particular $T_v\le a_v$ by (3); every artificial node in this group also has $T_z\le a_v$ and label $r_v$. Thus (5) holds, with $K=O(d^2\mathrm{OPT})$.

The local binary depth is $O_d(\log(2n))$, since every non-singleton descent reduces the weight geometrically and the ratio of total to smallest weight is at most $(4n)^d$ by (3). Scanning each list once per local depth gives $O_d(n\log(2n))$ operations in total.

## 3. Segment calculus

For any nonempty contiguous leaf segment $S$ let $C(S)$ be (4) on the tree restricted to those leaves, deleting empty branches and suppressing unary vertices **without charging any toll for them**. Denote the label of its root, i.e. its diameter in $U'$, by $r(S)$, zero on singletons. Capacity is monotone under inclusion by (4).

If $S$ is cut into two nonempty consecutive parts $I,J$, then
$$
C(S)^d\ge C(I)^d+C(J)^d,\qquad
C(S)\le C(I)+C(J)+r(S).
\tag{7}
$$
For the first inequality use induction. Write $t=C(S)$, $r=r(S)$ and $h_r(x)=x^d-(x-r)^d$ for $x\ge r$. If the cut is at the restricted root split, the difference of powers is $h_r(t)$. Otherwise exactly one part $W$ still meets both root children. Induction within the divided child shows the difference is at least
$$
h_r(t)-h_r(C(W))\ge0.
\tag{8}
$$
The second inequality of (7) is immediate at a root split. If the cut divides one child, apply the second inequality within that child, whose root label is at most $r$. The contribution of the other child is unchanged when passing from $W$ to $S$, and the two-dimensional $\ell_d$ norm is $1$-Lipschitz in the changed coordinate. This proves (7).

Use estimates satisfying
$$
C(S)\le \widehat C(S)\le C(S)+\eta r(S),\qquad
\eta=1/(10^6 d).
\tag{9}
$$
Their computation is given in §5. Put $\widehat t=\widehat C(S)$ and $\alpha=1/(100d)$.

**Cut rule.** For $|S|\ge2$, if $r\ge\alpha\widehat t$, cut at the restricted root split. Otherwise partition the full binary leaf order into the maximal subtrees with label at most $\alpha\widehat t/K$ (including singletons), and call their nonempty intersections with $S$ atoms. Find an index $k$ in $S$ for which the estimated prefix capacity is below $(1-1/(2d))\widehat t$ immediately before $k$, and at least this threshold on including $k$. Such adjacent indices are found by bisection preserving the low and high endpoints, taking the empty estimate zero; no monotonicity of the estimates is needed. Cut at the **end** of the atom containing $k$.

We check that in both cases the two parts are nonempty and satisfy
$$
\begin{aligned}
&\widehat C(I)^d,\ \widehat C(J)^d
       \le(1-1/400)\widehat t^d,\\
&\widehat t^d-\widehat C(I)^d-\widehat C(J)^d
       \ge \tfrac1{20}r\,\widehat t^{d-1},\\
&U'(x,y)\ge\alpha\widehat t/K\qquad(x\in I,\ y\in J).
\end{aligned}
\tag{10}
$$

At the root split, each true child capacity is at most $t-r\le(1-\alpha)t$, and the slack in powers $h_r(t)$ is at least $r t^{d-1}$. All crossing distances equal $r$.

In the other case the capacity of an entire atom is at most $\alpha\widehat t$ by (5). If $I$ denotes the initial portion through the chosen atom, the prefix comparison, monotonicity and (7) give
$$
(1-1/(2d))\widehat t-\eta r
\le C(I)
\le (1-1/(2d))\widehat t+\alpha\widehat t+r .
$$
For the upper bound join the prefix before the atom to the atom, omitting the prefix if empty. Thus
$$
(1-1/d)t\le C(I)\le(1-0.45/d)t.
$$
In particular $I\ne S$, and $C(I)^d$ lies between $t^d/4$ and $3t^d/4$. By (7), $C(J)^d\le3t^d/4$. If a part $W$ retains the root, $h_r'(x)\ge d r x^{d-2}$ for $x\ge r$ gives
$$
h_r(t)-h_r(C(W))
\ge r(t^{d-1}-C(W)^{d-1})
\ge (1-\sqrt{3/4})\,r t^{d-1}.
$$
Otherwise the slack is $h_r(t)$. Distances across atoms exceed $\alpha\widehat t/K$, as their common ancestor has larger label.

Finally moving from true to estimated child powers increases their sum by at most $2d\eta (1+\eta)^{d-1} r t^{d-1}\le 10^{-5}r t^{d-1}$ by (9). We have $(1-\alpha)^d\le e^{-1/100}$ and $\widehat t^{d-1}\le2t^{d-1}$. This proves (10).

## 4. Positioning the leaves

Assign each nonsingleton segment $S$ encountered by this recursion a rectangular box of volume $V$ between $\widehat t^d$ and $2\widehat t^d$, with ratio of longest to shortest side at most $2000$. Start with the cube of side $\widehat C(X)$. Inside the box, cut perpendicular to a longest side of length $M$. From opposite ends take slabs for the two parts, using fractions of this length
$$
u_W=\max\{1/2000,\ \widehat C(W)^d/\widehat t^d\}
\qquad(W=I,J).
$$
If neither fraction is raised, (10) leaves a gap of at least $M r/(20\widehat t)$. If a fraction is raised, the first bound of (10) leaves a gap of at least $M/2000$. In all cases the gap is at least $r/2000$ since $M\ge\widehat t\ge r$. The slabs still have aspect ratio at most $2000$, since every side is at least $M/2000$. Each has volume at least $\widehat C(W)^d$. Shrink each nonsingleton slab homothetically as necessary to bring its volume into the required range for that child. Place a singleton at the center of its slab.

For two leaves first separated at $S$, before dilation their Euclidean distance lies between $r/2000$ and the parent box diameter, at most $4000\sqrt d\,\widehat t$. Since $U'(x,y)\le r$, dilation by $2000$ gives non-contraction. By the last bound of (10) the expansion relative to $U'$ after dilation is $O(\sqrt d K/\alpha)=O(d^{7/2}\mathrm{OPT})$. Finally $U\le U'\le2U$ proves the asserted distortion.

## 5. Near-linear arithmetic count and rational implementation

Precompute subtree leaf-index intervals, sizes and the usual ancestor jumps by $2^k$ edges, each jump obtained by composing two shorter jumps. This takes $O(n\log(2n))$ operations. Lowest common ancestors and the highest ancestor of a given leaf with label at most a given threshold take $O(\log(2n))$ operations, by trying jumps in descending order (for lowest common ancestors first equalize depths, then jump both while their ancestors remain distinct). The root of a restricted nonsingleton segment is the lowest common ancestor of its extreme leaves. Thus both the root cut and the end of the atom containing a specified index are accessible without scanning the segment.

We detail (9) to avoid dependence on the spread or the cost of exact nested radicals. Store upper estimates of (4) for all full subtrees, rounding each norm gate upward within
$$
\epsilon r_u,\qquad \epsilon=\eta/(4n).
$$
This is achieved by rational bisection comparing $d$th powers, on $[0,4n r_u]$ in $O_d(\log(2n))$ operations. The true value below $u$ is at most $(n_u-1) r_u$ for $n_u$ descendant leaves, by summing the tolls. Errors propagate by at most their sum, since the norm is $1$-Lipschitz in each coordinate, so accumulated errors are at most $n_u\epsilon r_u$. These bounds justify the bisection bracket inductively.

For a query $S$ start at its restricted root with label $r$. Return zero for a singleton. Evaluate the restriction recursively, using the stored estimate on any full subtree and omitting empty branches and unary tolls. At any partially included node $u$ with $r_u\le \eta r/(4n)$ one may stop and return $n_u r_u$ as an upper bound. Otherwise round the norm at a charged gate as above. Pruned subtrees are disjoint so these early stops cost at most $\eta r/4$ in total, and all rounding errors including stored ones contribute at most $n\epsilon r$. At every visited node the same bisection bracket suffices: even if early stops are counted as $n_u r_u$ each instead of actual values, the sum of their leaf counts is bounded by the number of leaves below the visited node, and the total remaining tolls are at most another $n r_u$ at that node's scale. This proves (9).

At most two partial paths, those of the segment endpoints, are visited, with constant extra work per visited node for complete or empty siblings, apart from arithmetic at the norm gates. After $O_d(\log(2n))$ changes of original level the early-stop condition holds since genuine labels decrease by at least a factor two. Each such group uses at most $O_d(\log(2n))$ binary levels by §2. Thus one query costs $O_d(\log^3(2n))$ operations. The prefix bisection uses $O(\log(2n))$ queries per split and there are $n-1$ splits. This proves the claimed bound.

For clarity, homotheties in §4 also need no exact radicals. On a nonsingleton child use the factor
$$
\min\{1,\ u\,\widehat C(W)/\widehat t\},
$$
where $u$ approximates $(\widehat t^d/(u_W V))^{1/d}$ from above to a relative factor at most $2^{1/d}$. This root lies in $[1/2,2000]$ and a fixed number (depending only on $d$) of bisections suffices, for instance to absolute accuracy $1/(10d)$. Capping at one preserves the lower volume bound because the unshrunk slab already satisfies it.

For rational input with at most $b$ bits per label, every rounded gate value is a dyadic multiple of its label with $O_d(\log(2n))$ additional bits, using the stated bisection brackets (a gate adding its toll has the same property). Sums over original children in (3) can be formed in polynomial bit length by adding at most $n$ powers of such numbers. Side lengths are products of at most $O(n)$ rational factors of $O_d(b+\log(2n))$ bits from the split and homothety rules; the sampled factor $u$ has bounded dyadic complexity for fixed $d$. Coordinates require only sums of these lengths and a final fixed dilation. Comparisons and all intermediate arithmetic thus have polynomial bit complexity, without a near-linear bit claim.
