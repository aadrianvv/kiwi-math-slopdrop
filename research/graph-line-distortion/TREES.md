# A polylogarithmic approximation for minimum line distortion on unweighted trees

Research draft. Proposed proof, not externally reviewed. This note is independent of the relaxation for [general graphs](PROOF.md), although it uses a related spreading argument.

**Theorem.** For an unweighted $n$-vertex tree $T$, $n\ge2$, let $c$ be its minimum distortion into the line. In randomized expected polynomial time one can produce a noncontracting line embedding of distortion
$$
O\big(c\log^7(2n)\big).
$$
The approximation guarantee holds on every successful termination.

Here the input consists of the vertices with their shortest-path metric $d_T$, not solid edges. [Sidiropoulos, Bădoiu, Dhamdhere, Gupta, Indyk, Rabinovich, Räcke and Ravi, SIAM J. Discrete Math. 33 (2019), pp. 454–473, p. 455 and §3](https://www.contrib.andrew.cmu.edu/~ravi/sidma-2019.pdf#page=2) give $\widetilde O(\sqrt c)$ and $\widetilde O(n^{1/3})$ approximation factors on unweighted trees. The result here is a polylogarithmic factor in $n$ on that input class. It is not a constant-factor guarantee or a result on weighted trees.

The idea is to search for an integer clock on the tree, not an ordering. A clock may be highly nonmonotone. The cost of joining a set to a root is the number of its distinct ancestors, so the clock is required to spread the **ranges of descendant subtrees**. We need sparsity only on connected components of clock bands. This makes a polynomial-size dynamic program possible. We then perturb the clock, keeping two prescribed values fixed per piece.

## 1. Dividing the tree

A noncontracting layout sends $x,y$ at least $d_T(x,y)$ apart. Its distortion is the largest length assigned to an edge. In a fixed order it is best to take consecutive gaps equal to the tree distances, by the triangle inequality. Thus $c$ is an integer and $c\le2(n-1)$, by first visits on a doubled tree tour.

Try each integer $1\le D\le2n$ and each ordered pair of distinct vertices $p_0,p_m$. We show feasibility when $D=c$ and these are the left and right extremes of an optimum layout $f$, translated to start at $0$. We have $0\le f\le 2n^2$. Write
$$
P=(p_0,p_1,\ldots,p_m)
$$
for the path between them. Reject guesses for which some vertex is at distance greater than $D$ from $P$. The optimum guess passes: on $P$ consecutive layout values differ by at most $D$, so each $f(x)$ is within $D$ of a value on $P$ and $f$ is noncontracting.

Divide $P$ into consecutive segments of $32D$ edges each, the last possibly shorter. Make each segment into a piece by adding the branches off $P$ attached at its vertices, except that a branch attached at a shared endpoint goes only to the piece on the right. Adjacent pieces share exactly their common endpoint, and every edge belongs to one piece. Root a piece at its left endpoint, and call the two endpoints its anchors. Each vertex in a piece is at distance at most $33D$ from its root, and a piece has diameter at most $34D$.

A clock is an assignment of integers $\tau(x)\in[0,2n^2]$ with $|\tau(x)-\tau(y)|\le1$ on every edge. Shared anchors get a single clock value. In each piece $i$ let $m_i,M_i$ be its minimum and maximum clock values, respectively. Require
$$
m_{i+2}\ge M_i+6 \tag{1}
$$
whenever the indicated pieces exist.

The optimum witness is $\tau(x)=\lfloor f(x)/D\rfloor$. To see (1), let $r(x)=d_T(p_0,x)$. If $r(y)>r(x)+D$, then $f(y)>f(x)$: otherwise some point on the $p_0$–$x$ path has value within $D$ of $f(y)$, a contradiction. Every vertex in piece $i+2$ has radius at least $31D$ larger than every vertex in piece $i$, using the full intervening segment and the off-path height bound. Thus the order and non-contraction give (1).

## 2. Local clock requirements

All descendant sets below are taken in one rooted piece. For a vertex $w$ put
$$
J_w=[\min_{z\succeq w}\tau(z),\ \max_{z\succeq w}\tau(z)]\cap\mathbb Z,
\qquad \ell_w=|J_w|,
$$
where $z\succeq w$ means descendant, including $w$. Set $\kappa=\lceil\log_2(2n)\rceil$. Take the sparse scales $s=1,\kappa,\kappa^2,\ldots$ up to and including the first at least $2n^2+1$. At each $s$ use two partitions of the integer clock axis, into blocks
$$
[b+4js,b+4(j+1)s)\cap\mathbb Z,\qquad j\in\mathbb Z,
\quad b=0\text{ or }2s.
$$
For each partition, split the piece into connected components by deleting edges whose endpoints have clock values in different blocks. On each remaining component $A$ require
$$
\sum_{w\in A}\min(\ell_w,s)\le 256D s. \tag{2}
$$
We will allow the right side to be multiplied by four in finding a clock.

**Necessity for the optimum witness.** For each integer $a$, the vertices with $a\in J_w$ are exactly the ancestors of vertices with clock $a$: every intermediate integer occurs in a connected subtree since the clock is $1$-Lipschitz on edges. The latter clock-$a$ vertices all lie in a layout interval of length $D$. Their consecutive tree distances in layout order sum to at most $D$ by non-contraction, and one can connect the first of them to the piece root with at most $33D$ edges. Therefore at most $34D+1\le35D$ ancestors occur. For a vertex with clock in a given block of $4s$ integers, at least $\min(\ell_w,s)$ elements of $J_w$ lie in that block enlarged by $s$ integers on each side. Summing over the $6s$ integers there proves (2), even before taking components.

## 3. Finding a clock with constant slack

We detail the dynamic program, since keeping a separate integer sum at every scale without compression would not suffice for polynomial time.

Work first on a single piece. We may try all possible prescribed anchor times and piece extrema $m_i,M_i$. Reduce to a binary rooted tree by replacing a high fanout with a binary branching of copies of the parent. The copies are auxiliary vertices of the same clock as that parent, with zero contribution to (2). They are used to aggregate extrema and do not change clock-block connectivity between original vertices. There are at most $2n$ vertices after this step. The original parent sits above the copies and retains its whole descendant set of original vertices.

Each vertex has a label consisting of its clock, minimum and maximum descendant clocks, and predictions of the labels' **first three entries** at its at most two children. There are polynomially many labels. Single-vertex and adjacent-label checks enforce all local conditions: matching the predictions, taking the extrema over the vertex and its children, the edge bounds, equalities on copy edges, and the prescribed data including the extrema at the root. In particular $\ell_w$ and the contribution of each original vertex are determined by its label.

Use a fixed recursive splitting of this undirected degree-at-most-three tree into connected subproblems with at most two edges to the outside. With at most one outside edge, split at a centroid, removing it and taking the remaining components as the child subproblems. With two outside edges, take the path between their inside endpoints (possibly a single vertex) and use the projection of a centroid onto this path as splitter. Each remaining component touches at most one old outside edge, so has at most two outside edges after including its edge to the splitter. Any component of size greater than half the old size must contain the centroid and be off the path, in which case it has only one outside edge and is halved next time. Here centroids exist by walking toward any component of more than half the vertices until none exists. This construction has height at most
$$
b_0=2\lceil\log_2(2n)\rceil+4
$$
counting splitter levels.

For each subproblem keep the labels of the inside endpoints of its outside edges. For each of the two partitions at every scale, retain which of these endpoints belong to the same connected clock-block component **inside the subproblem**, and a rounded upper sum of contributions for each such open component. There are at most two. Completed components need no state after their sums have been checked.

More explicitly, enumerate a label for the splitter and a state for each of its at most three child subproblems, checking the incident labels. For each partition join the splitter to the child components whose incident endpoints belong to the same block as the splitter. This rule, with the retained connectivity, describes all unions; any child component reaching an outside endpoint of the larger subproblem already had such an endpoint in the child. Add the stored sums of the merged components and the splitter contribution, or keep the sum of an unchanged component. Round every resulting sum upward to zero if zero, otherwise to the next power of $1+1/b_0$ (allowing equality). Discard a combination if any sum exceeds $1024D s$, including sums of components about to close. Retain the resulting boundary state with one witness for traceback. Internal components already closed cannot later connect to the outside, so no information needed for a merge has been discarded.

This accepts only assignments satisfying (2) with the factor four. For an assignment satisfying exact (2), every partial component is contained in a final component, and rounding increases its true sum by a factor at most $(1+1/b_0)^{b_0}<4$: merging positive sums takes the maximum of the previous relative factors before rounding once more. Thus the optimum witness is not rejected. Nonzero sums before rounding are at least one, and all thresholds are polynomial in $n$. There are $O(\log^2(2n))$ possible rounded sums per entry, all rational of polynomial bit length. The number of scales is $O(1+\log n/\log\log(2n))$, so the total state count is polynomial. The constant number of child tables can be combined by exhaustive enumeration in polynomial time.

For the whole tree, save the feasible quadruples of anchor clocks and extrema for each piece. Join these tables along the sequence of pieces using matching anchor values and (1); retaining the last two quadruples suffices. Reject if there is no feasible sequence; otherwise recover a clock by traceback. This completes the deterministic search step.

## 4. Perturbing a piece with fixed anchors

On each original piece use the path-range pseudometric
$$
\delta(x,y)=\max_{z\in[x,y]}\tau(z)-\min_{z\in[x,y]}\tau(z)
$$
where $[x,y]$ denotes the tree path. It satisfies the triangle inequality since the path via a third vertex covers $[x,y]$ and the two ranges meet. It dominates $|\tau(x)-\tau(y)|$, is at most one on edges, and is at most $\ell_w-1$ between $w$ and any descendant.

For each **dyadic** $R=1,2,4,\ldots$ up to $2n^2+1$ set
$$
S_R=\{w:R\le\ell_w<2R\}.
$$
For every $x$ and $r\ge R$ we have
$$
|S_R\cap B_\delta(x,r)|\le 1024D\kappa\,r/R. \tag{3}
$$
Indeed take the first sparse scale $s\ge r$ (for $r>2n^2+1$ first reduce it to $2n^2+1$). Every path from $x$ to this ball has clock values in $[\tau(x)-s,\tau(x)+s]$. This closed interval lies in a block for one of the two staggered partitions at $s$: take the largest multiple of $2s$ not exceeding its left endpoint as the block start. Thus all those paths lie in one connected component in (2), and each member of $S_R$ contributes at least $R$. Use the slack bound and $s\le\kappa r$. Unlike the sparse scales, the dyadic classes cost no dynamic-programming states.

We give the rounding details, a variant of the spreading approach to bandwidth (compare [Feige](https://doi.org/10.1006/jcss.1999.1682)). They apply even when $\delta$ vanishes on distinct points. Put $m_0=8\kappa$. At each dyadic scale $a$ from $1/8$ through $2^{\lceil\log_2(4n^2)\rceil}$ form $m_0$ partitions of diameter at most $4a$ such that every $x$ has its closed $\delta$-ball of radius $\eta=a/(2m_0)$ contained in its cell for some partition at that scale. To see this, assign points to the first center in a random permutation within a random common radius $u=a+2j\eta$, with $1\le j\le m_0$ uniform. The ball is padded if the earliest center in $B_\delta(x,u+\eta)$ belongs to $B_\delta(x,u-\eta)$. Failure probability at fixed $u$ is at most the difference of the logs of these ball sizes, so averaging telescopes to at most $(\log n)/m_0$. Repeating independently $m_0$ times and checking all points gives a constant probability of success at each scale. Resample a scale until successful.

Let $L$ be the total number of partitions per piece, the same $O(\kappa^2)$ for every piece, and let $A$ now denote the pair of anchors. For each cell $C$ of each partition take
$$
\psi_C(x)=\min\{\eta,\ \delta(x,(V_i\setminus C)\cup A)\},
$$
where $V_i$ is the vertex set of the piece. Give each cell its own independent uniform coefficient $U_C$ in the grid $\{0,1/M,\ldots,(M-1)/M\}$, $M=2^{\lceil\log_2(4n^2)\rceil}$. Form
$$
g_0(x)=L\tau(x)+\sum_C U_C\psi_C(x).
$$
The contribution of each partition is nonnegative, zero at both anchors and $1$-Lipschitz for $\delta$, since within a cell this follows from the distance formula and across cells each contribution separately is at most the distance between the points. Thus $g_0$ is $2L$-Lipschitz.

**Simultaneous crowd bound.** One can choose the coefficients in expected polynomial time so that for every $R$ each bin $[jR,(j+1)R)$ contains $g_0$-values of at most $H=O(D\kappa^4)$ vertices from $S_R$. For an ordered tuple of distinct points of $S_R$, at step $i\ge2$ let $B$ be the earlier points together with the two anchors, and $a_i=\delta(x_i,B)$. Conditional on the partitions, the probability that the tuple falls in a common $R$-bin is bounded by the product over $i\ge2$ of
$$
\min\{1,20m_0 R/a_i\},
$$
using one if $a_i=0$. Indeed when the factor is nontrivial take a dyadic scale $a\in[a_i/8,a_i/4)$ and a padding cell for $x_i$. Its bump takes value $\eta$ there, since the anchors too are farther away; it vanishes at all earlier points by the diameter bound. The chosen coefficients are distinct, and after fixing all other coefficients we expose them in order. Earlier tuple values do not depend on later coefficients. Conditional on earlier choices, hitting the specified bin has probability at most $1/M+R/\eta\le20m_0 R/a_i$. No independence of the final vertex positions is assumed.

For each fixed $y$, summation of these factors with $a_i$ replaced by $\delta(x,y)$ over $x\in S_R$ costs at most $10^6 D m_0\kappa^2$: use (3) inside radius $R$ and then on the dyadic annuli out to radius $2n^2+1$. Hence summing over possible next points for $B$ costs at most $iK$, with $K=10^7 D m_0\kappa^2$, since $|B|\le i+1$. For $k=8\kappa$, the expected number of ordered $k$-tuples sharing a bin is at most $nK^{k-1} k!$. A bin with $H=4Kk$ or more contributes at least $(2Kk)^k$. Markov's inequality and a union bound over all dyadic $R$ give failure probability less than $1/2$. Test the bin counts and resample the coefficients as necessary.

Finally, $g_0$ lies in $[L m_i,L(2M_i-m_i)]$ because the perturbation vanishes at the anchors and is $L$-Lipschitz. Reflect its portion above $L M_i$ back down, i.e.
$$
g(x)=L M_i-|g_0(x)-L M_i|.
$$
This is still $2L$-Lipschitz for $\delta$, takes values in $[Lm_i,LM_i]$, and agrees with $L\tau$ on the anchors. Under reflection the preimage of an interval of length $u$ consists of at most two intervals each of length at most $u$, so it costs at most $2H(2+u/R)$ members of $S_R$. This includes the constant-clock case.

## 5. The line layout

All pieces' $g$-values match on shared vertices. Form the global half-open bins of length $2L$ for $g$. Every edge lies in one bin or joins two successive bins. By (1) any two successive bins together meet at most two pieces, necessarily adjacent if two: their clock ranges in consecutive pieces overlap at the shared anchor, so (1) also separates every pair of pieces at index difference greater than two.

Fix a bin and a piece it meets. Every ancestor $w\in S_R$ of a bin vertex $y$ in that piece satisfies
$$
|g(w)-g(y)|\le 2L\,\delta(w,y)<4LR.
$$
All such ancestors are in an interval of length at most $10LR$, so their number is $O(HL)$ by the reflected crowd bound. Summing over $O(\kappa)$ dyadic classes, all bin vertices of the piece are joined to its root by a subtree of $O(HL\kappa)=O(D\kappa^7)$ vertices. If there are two pieces, their roots are at most $32D$ apart, so the entire bin is connected inside a subtree of this same order of size.

Order each bin by first visits on a doubled tour of that subtree, skipping all vertices not in the bin. Consecutive tree distances within the bin sum to $O(D\kappa^7)$. Concatenate the orders in increasing bin order. There are no intervening empty bins by connectedness, and the jump from one bin to the next is at most $68D$ since two adjacent pieces have a common vertex. Place successive vertices to the right by their tree distances. The triangle inequality gives non-contraction; each edge spans at most two bin orders and one jump, giving the claimed expansion for $D=c$. Take the best output over all feasible guesses.

The program has polynomially many states and combinations, with polynomial bit lengths; the random choices after traceback use finite grids and explicitly verified tests with bounded expected repetitions. This proves the theorem without a monotonicity assumption on the clock or a connected-prefix hypothesis on the optimum.
