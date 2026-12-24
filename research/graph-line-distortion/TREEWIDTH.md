# Polylogarithmic line distortion approximation at every fixed treewidth

Research draft. Proposed proof, not externally reviewed. This extends the [tree algorithm](TREES.md) and concerns the **input** graph, not an embedding into a bounded-treewidth host.

**Theorem.** For every fixed $k$, there is a randomized expected polynomial-time algorithm on connected unweighted graphs $G$ of treewidth at most $k$ returning a noncontracting line embedding of distortion
$$
O\big(c\log^{14}(2n)\big),
$$
where $n\ge2$ and $c$ is the minimum line distortion of the vertex metric. The running-time exponent may depend on $k$. This does not give a polylogarithmic approximation on arbitrary unweighted graphs; see the [general-graph result](PROOF.md).

We use the sparse clock tests and rounding of the tree note. The changes are a family of local forests, an augmented graph with virtual edges for controlling long-range order, and a dynamic program on bags instead of single vertices. A structural input is [Busch, Chen, Filtser, Hathcock, Hershkowitz and Rajaraman, *One Tree to Rule Them All: Poly-Logarithmic Universal Steiner Tree*, Theorem 6.2](https://arxiv.org/pdf/2308.01199#page=38): given a graph and a root there exists a spanning tree in which connecting **any** set of terminals including that root costs at most $O(\log^7(2n))$ times the optimal Steiner cost in the graph. Only existence is used. In particular the algorithm need not certify universality of any tree (although the cited UST theorem also gives polynomial-time construction). [Dragan–Köhler–Leitert](https://arxiv.org/abs/1409.8389) handle bounded path-length, a different restriction from fixed treewidth; bounded-treewidth target embeddings are likewise different from the input restriction here.

## 1. Clock geometry

Write $d$ for the shortest-path metric. As in the general-graph note, try integers $1\le D\le2n$ and ordered pairs of distinct extreme vertices. In the optimum guess $D=c$, the pair is first and last in a noncontracting optimum $f$, and we take $0\le f\le2n^2$ by translation and the edge bound. Choose any shortest path $P=(p_0,\ldots,p_m)$ between the guessed extremes; reject if some vertex is farther than $D$ from $P$. This cannot reject the optimum guess since along $P$ the layout crosses every intermediate position in steps of at most $D$.

Put $r(x)=d(p_0,x)$, $J=\lfloor m/(32D)\rfloor$, and
$$
i(x)=\min\{J,\lfloor r(x)/(32D)\rfloor\},
\qquad a_i=p_{32Di}\quad (0\le i\le J).
$$
The block of $x$ is $i(x)$. We have $32Di(x)\le r(x)<32D(i(x)+1)+D$ by the test against $P$. Moreover $d(x,a_{i(x)})\le35D$: move to a point on $P$ within $D$, changing radius by at most $D$, and then along $P$.

Form an augmented graph $G^+$ on the same vertex set by adding the following virtual links, omitting any with indices out of range:

* consecutive $a_i,a_{i+1}$;
* each vertex $x$ of block $i$ to $a_{i-1}$ and to $a_{i+2}$.

Seek integer clock labels $\tau(x)\in[0,2n^2]$. On **original** edges require absolute differences at most one. On the virtual links impose only the following ordering conditions (along with the original condition if a link also happens to be an original edge):
$$
\tau(a_{i+1})\ge\tau(a_i)+30,\qquad
\tau(a_{i-1})\le \tau(x),\qquad
\tau(x)\le\tau(a_{i+2}).
\tag{1}
$$
The optimum clock $\tau=\lfloor f/D\rfloor$ satisfies these. In fact $r(y)>r(x)+D$ forces $f(y)>f(x)$, since otherwise the $p_0$–$x$ geodesic contains a point within layout distance $D$ of $f(y)$, contradicting non-contraction. The bounds on radii give this order on all the required links; consecutive anchors are $32D$ apart.

The augmented graph still has treewidth $O(k+1)$. Start with any width-$O(k+1)$ decomposition of $G$. For each $i$ add $a_i$ to every bag meeting the **original** ball $B(a_i,100D)$. Here and below all balls are closed in the original graph. Such bags form a subtree: the ball is connected, each vertex's bags are connected, and neighboring vertices share a bag. This subtree contains the original bags of $a_i$. Each original bag vertex is in at most seven such balls, by the spacing of anchor radii, so bag sizes grow by at most a constant factor. Every virtual link is covered since its length in $G$ is at most $35D+64D$.

## 2. Local forest certificates

At each anchor use the ball $B_i=B(a_i,320D)$. A vertex belongs to at most 21 such balls by the anchor spacing. Seek the following certificate in each $B_i$:

* A rooted forest on the vertices of $B_i$ using original edges. Its roots are allowed only at $a_i$ or at graph distance $320D$ from $a_i$, and $a_i$ is a root.
* An integer interval $J_{i,w}\subset[0,2n^2]$ at each vertex $w$ of this forest, containing $\tau(w)$, and containing the intervals of all its children. Write $\ell_{i,w}=|J_{i,w}|$, counting integers.

The forest constraints use only vertex and edge checks: prescribe a parent neighbor in the ball for each nonroot, and a rank in $[0,n]$ strictly decreasing toward the parent. These data, including interval containment, are checked on the edges. In particular there are polynomially many possible labels per vertex in total, since the number of relevant balls is bounded.

Put $\kappa=\lceil\log_2(2n)\rceil$ and use sparse scales $s=1,\kappa,\kappa^2,\ldots$ through the first scale at least $2n^2+1$. For each $s$ use both clock partitions with integer blocks
$$
[b+4js,b+4(j+1)s)\cap\mathbb Z,\qquad b\in\{0,2s\},\quad j\in\mathbb Z .
$$
For each partition delete links and edges of $G^+$ between different clock blocks. On each remaining connected component $A$ require
$$
\sum_{w\in A}\ \sum_{i:w\in B_i}\min(\ell_{i,w},s)\le6K s. \tag{2}
$$
Try integers $1\le K\le21n$; we allow factor four slack on (2) in the search.

**Feasibility.** For the optimum guess and clock, choose a universal Steiner tree rooted at $a_i$ in the entire graph for each $i$, and restrict it to the forest induced on $B_i$. Direct it toward $a_i$, stopping where the next edge would leave $B_i$. The root condition follows because original edges have unit length. Take each $J_{i,w}$ to be the integer hull of the descendant clocks, including $w$ itself.

Fix an integer $t$. For each $i$, every $w$ with $t\in J_{i,w}$ has a descendant of clock $t$, by connectedness of the descendant subtree and the original edge condition. In the whole universal tree, all these $w$ lie in the union of paths from $a_i$ to vertices of clock $t$ in $B_i$. In $G$, the latter terminals can be connected to $a_i$ at cost at most $321D$ if nonempty: connect one at cost at most $320D$, and connect all in layout order at cost at most $D$ by non-contraction. Hence at most $1+O(D\log^7(2n))$ such $w$ occur for this $i$.

At most 21 indices $i$ can contribute at this clock value. Indeed any two clock-$t$ vertices are at graph distance at most $D$ by non-contraction, so any two contributing anchors have distance at most $641D$ on the geodesic. Thus the maximum, over $t$, of the number of pairs $(i,w)$ with $t\in J_{i,w}$ is some
$$
K\le21n,\qquad K=O(D\log^7(2n)).
$$
Each summand of (2) is bounded by the number of elements of $J_{i,w}$ in its clock block enlarged by $s$ integers on each side, since $\tau(w)\in J_{i,w}$. Summing the last count over $6s$ clock values gives (2), even for the whole block. In particular the extra virtual links do not invalidate the test.

## 3. The bounded-width search

For clarity, a decomposition of width $O(k+1)$ may be obtained by the following elementary polynomial-time procedure for fixed $k$. Every induced subgraph has a separator of at most $k+1$ vertices halving any prescribed nonnegative vertex weight in the sense that each remaining component has at most half the weight. Indeed in an existing decomposition of width $k$, assign each vertex weight to a containing bag and use a weighted centroid of the bag tree; connectivity of occurrences proves the claim. We can find such a separator by enumeration.

Use a recursive subproblem with interior $U$ and exterior neighborhood $B$, initially $V(G),\varnothing$. In $G[U\cup B]$ take the union $S$ of two such separators, balancing the counts in $U$ and in $B$ respectively. Make a bag $B\cup(S\cap U)$ and recurse on the components of $G[U\setminus S]$. For each child its exterior neighborhood is contained in $S$ together with at most half the old $B$: its neighboring vertices of $B$ not in $S$ lie in the same component after deleting $S$. Thus $|B|\le4(k+1)$ by induction and the interior sizes halve. Child neighborhoods lie in the parent bag, so this gives a tree decomposition of width $O(k+1)$ and polynomial size. Augment it as in §1. By replacing high-degree bags by binary trees of identical bags we can take the index tree to have maximum degree three. Let $N$ be its number of bags.

Here are details of the search to account for the component tests in this decomposition. Make a copy of every graph vertex in every bag where it occurs. Join copies of the same vertex in adjacent bags by equality edges, forcing all their labels equal. Assign every link or edge of $G^+$ once to a bag containing both ends, where its local conditions are checked. Count a vertex's contributions to (2) in just one designated bag. In this expanded representation, for a given clock partition take all equality edges and exactly the assigned links or edges whose endpoint clocks are in the same block. Contraction of the equality edges gives precisely the graph used for (2), with the correct sums.

Split the degree-three index tree as in [the tree algorithm, §3](TREES.md): each connected subproblem has at most two exterior edges; split at a centroid when there are at most one, otherwise at the projection of a centroid to the path joining the inside endpoints of the two exterior edges. A child larger than half the subproblem must be off that path, with only one exterior edge, and is halved next time. Thus the height is at most $b_0=2\lceil\log_2(2N)\rceil+4$.

For each subproblem retain labels on its at most two inside boundary bags. For every partition at each sparse scale retain the connectivity partition of the vertices in these bags within the expanded subproblem and the rounded upper sums for the components meeting them. On inserting a splitter bag, check its vertex and edge data, and match labels along the incident equality edges. For each clock partition combine the boundary connectivity from the at most three children with these equality edges and the selected within-bag links. Add the sums of all components merged together, adding designated splitter contributions. Round each resulting sum upward to a power of $1+1/b_0$, keeping zero exact. Reject on exceeding $24K s$, and discard components that are now closed. Such components cannot later join any other component. This describes a bottom-up table with one traceback witness per state.

A recovered labeling satisfies (2) with the stated slack. Under exact (2) every partial sum is bounded by its full component sum; the relative rounding inflation is at most $(1+1/b_0)^{b_0}<4$, since addition takes at worst the largest previous factor. No exact witness is therefore rejected. All nonzero sums are at least one, and there are $O(\log^2(2n))$ possible rounded values per entry. For fixed $k$ the number of boundary vertices is constant. With $O(1+\log n/\log\log(2n))$ scales and two partitions per scale, the product of state counts is polynomial, including the connectivity partitions. All rational bit lengths are polynomial.

## 4. Spreading and routing

For an accepted assignment put
$$
\delta(x,y)=
\min_{\gamma:x\leadsto y\ {\rm in}\ G^+}
        \left(\max_{z\in\gamma}\tau(z)-\min_{z\in\gamma}\tau(z)\right).
$$
This is computable by testing connectivity in clock intervals with endpoints among observed labels. It is a pseudometric by concatenation: the two ranges meet at the joint endpoint, and repetitions in a walk can be removed. We have $\delta\ge|\tau(x)-\tau(y)|$, and $\delta\le1$ on original edges. If $j=i(y)\ge i(x)+3$, there is a monotone clock path from $x$ through anchors $a_{i(x)+2},\ldots,a_{j-1}$ to $y$ by (1). Consequently $\delta(x,y)=\tau(y)-\tau(x)$ there, at least 30 if $j\ge i(x)+4$.

For a dyadic $R$ between 1 and $2n^2+1$ let $S_R$ be the set of vertices $w$ with at least one label $\ell_{i,w}\in[R,2R)$. As in the tree note, every ball $B_\delta(x,r)$ with $r\ge R$ lies in a single component tested at the next sparse scale $s\ge r$ (we can first cap $r$ at $2n^2+1$). Indeed all the minimizing paths from $x$ have clocks in $[\tau(x)-s,\tau(x)+s]$, which fits a block of one of the staggered partitions. Thus
$$
|S_R\cap B_\delta(x,r)|\le 24K\kappa r/R.
$$

Apply the private-bump argument of [the tree note, §4](TREES.md) on $(V,\delta)$, now with **no** fixed anchors in the bumps (distance to the empty complement is infinite), with shift $2L\tau$ instead of $L\tau$, and without reflection. In that argument $L=O(\kappa^2)$ is the number of partitions and the bound on local counts there holds here with $K$ in place of $D$ and smaller constant. The change of deterministic shift does not affect the conditional interval probabilities. We obtain $g=2L\tau+\psi$ with $\psi$ of Lipschitz constant at most $L$ for $\delta$ and at most $O(K\kappa^4)$ members of $S_R$ per half-open $R$-bin of $g$, simultaneously at all dyadic scales. Thus $g$ is $3L$-Lipschitz for $\delta$. On blocks differing by at least four the monotone shortcut proves separation at least $30L$.

Form bins of length $3L$ in $g$. Each original edge lies within one or two consecutive bins; two consecutive bins together meet at most four consecutive radial blocks. Let $i$ be the smallest radial block index of a nonempty bin $S$. All its members are within $35D+96D\le160D$ of $a_i$ and hence in $B_i$. Use just this ball's forest. For any ancestor $w$ of a bin member $y$, the forest path from $w$ to $y$ stays within the clock interval $J_{i,w}$ by containment of intervals. If $R\le\ell_{i,w}<2R$ then
$$
\delta(w,y)<2R,\qquad |g(w)-g(y)|<6LR .
$$
All such $w$ lie in an interval of length at most $15LR$, so the crowd bound counts $O(L K\kappa^4)$ of them. Summing the dyadic classes gives $O(K\kappa^7)$ ancestors.

Join all members of $S$ to their forest roots. For components rooted other than at $a_i$, the route from any bin member to its root at distance $320D$ from $a_i$ uses at least $160D$ edges. These paths in distinct components are disjoint. Thus, as in the [general-graph argument, §4](PROOF.md), one can add a shortest path to $a_i$ from a representative in each such component at a cost bounded by the total number of already counted edges. We have connected the bin at cost $O(K\kappa^7)$, using only original graph edges.

Concatenate the first-visit orders of doubled tours in these connected subgraphs, setting consecutive gaps to their graph distances. No intervening bin is empty by connectedness, and the jump between successive bins costs at most $2\cdot35D+96D$ by their radial support. Non-contraction follows from the triangle inequality. Every graph edge spans at most two bin orders and one jump, giving distortion $O(K\kappa^7+D)$. Taking the best measured output over all feasible guesses, including the optimum witness with $K=O(c\kappa^7)$, proves the theorem.
