# Polylogarithmic approximation of line distortion on all unweighted graphs

Proposed proof, not externally reviewed.

For a connected unweighted graph $G=(V,E)$ with $n\ge2$ vertices and shortest-path distance $d$, let $c$ be the least distortion into the real line. We normalize a layout $f$ to be noncontracting, so its distortion bound $D$ means
$$
 d(x,y)\le |f(x)-f(y)|\le Dd(x,y)
 \qquad(x,y\in V).
$$

**Theorem.** There is a randomized expected polynomial-time algorithm returning a noncontracting layout of distortion $c\log^{O(1)}(2n)$. The guarantee holds on every successful termination. The graph need not be a tree or have bounded treewidth.

This concerns the worst pair, not average distortion. Compare [Sidiropoulos, Bădoiu, Dhamdhere, Gupta, Indyk, Rabinovich, Räcke and Ravi, *Approximation Algorithms for Low-Distortion Embeddings into Low-Dimensional Spaces*, SIAM J. Discrete Math. 33 (2019), pp. 454–473](https://www.contrib.andrew.cmu.edu/~ravi/sidma-2019.pdf#page=2), with an $O(\sqrt n)$ approximation on unweighted graphs and a $\widetilde O(n^{1/3})$ approximation on unweighted trees, and [Dragan, Köhler and Leitert](https://arxiv.org/abs/1409.8389) on line distortion, bandwidth and dominating paths. This strengthens the [power bound](LINE-POWER.md) and removes the structural hypothesis in the [bounded-treewidth argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/graph-line-distortion/TREEWIDTH.md). No claim is made here for weighted input graphs, for which the complexity landscape is different.

**Idea.** A small group of vertices in the output order must be cheap to connect, not just small in cardinality. We use the spans of rooted subtrees as weighted labels. We round a family of fractional clocks so that a ball of radius $t$ sees at most $\widetilde O(Dt/R)$ weight of labels of rounded diameter about $R\le t$. This is the needed strengthening of the usual spreading test.

At each scale, localized clock metrics can be charged to *any one* of the larger scales along a chain of containing sets. We take the shortest-path closure of their minimum. To prevent its collapse we use additional path inequalities: in a true clock, either every earlier clipping preserves the required neighborhood or the **first** clipping that fails has a large distance in its own prefix metric. The losses then add rather than multiply. Only chains used by the rounding have to be checked. Two further ingredients are deletion of high-load thresholds before one-dimensional coordinates are used, and directed profiles to keep remote parts of a dominating path separated.

Throughout, $P_*$ in a bound denotes a fixed polynomial in $\log(2n)$, which can increase from one occurrence to the next. All such losses below are from a bounded number of products or a sum over at most $O(\log n)$ levels, not a product of losses over the levels.

## 1. A clock witness and weighted labels

Take the polynomial list of actual spanning trees from [the power-bound note, §1](LINE-POWER.md). In that construction the polynomial-time unweighted average-stretch theorem of [Elkin–Emek–Spielman–Teng](https://arxiv.org/pdf/cs/0411064#page=2) is used on length-two parallel replacements and then with multiplicative weights. If $T$ is uniform on the list, then
$$
 W=\max_{xy\in E}\mathbb E_T d_T(x,y)\le P_*,
 \qquad \mathbb E_T d_T(x,y)\le W d(x,y)
$$
for every pair, by a shortest path. In particular $W$ is computable from the list.

Try integers $1\le D\le 2n$ and ordered pairs of distinct extreme vertices. This includes an optimum: first visits in a doubled-tree traversal give distortion at most $2n$; in any order the consecutive gaps can be set to the graph distances of consecutive vertices, preserving non-contraction. The maximum expansion is attained on an edge. Fix any shortest path $(p_0,\ldots,p_m)$ between the guessed extremes, rejecting if some vertex is farther than $D$ from it. At an optimum guess, translate and orient the optimum layout so that $f(p_0)=0$ is the minimum and $f(p_m)$ the maximum. Consecutive values on the path differ by at most $D$, proving the path test by non-contraction.

Set
$$
 r(x)=d(p_0,x),\quad J=\lfloor m/(32D)\rfloor,\quad
 a_i=p_{32Di}\ (0\le i\le J),\quad
 I(x)=\min\{J,\lfloor r(x)/(32D)\rfloor\}.
$$
We refer to $I(x)$ as the block of $x$. The path test implies
$$
 32DI(x)\le r(x)<32D(I(x)+1)+D,\qquad d(x,a_{I(x)})\le35D .
 \tag{1}
$$
For the distance bound, first move at most $D$ to the path, changing the radius by at most $D$, then along the path. Write $x\prec y$ when $r(y)>r(x)+D$. This includes $I(y)\ge I(x)+2$. At the optimum guess, $x\prec y$ implies $f(x)<f(y)$, since otherwise a shortest path from $p_0$ to $x$ has a point within layout distance $D$ of $y$.

Write $t_x=f(x)/D$ for the witness clock. Its edge jumps are at most one and its total range is at most $n$. For each anchor $a_i$ let $B_i=B_d(a_i,4096D)$. Root each listed tree $T$ at $a_i$ and take the induced forest on $B_i$, keeping the orientations toward the root. For every $w\in B_i$ create a label $e=(i,T,w)$ of weight $p_e$ equal to the reciprocal list length. Put $z_e=w$ and let $F_e$ consist of $w$ and all its descendants **in the forest**. These sets are connected. Each vertex occurs as $z_e$ with total weight between 1 and 257, by (1) and the anchor spacing. The block indices of each $F_e$ have span at most 258.

Set $K=10^8 WD$. In the witness the total weight of the labels for which a given real $u$ lies between $\min_{F_e}t$ and $\max_{F_e}t$, inclusively, is at most $K$. Indeed, any such $F_e$ contains a vertex of clock in $[u-1,u+1]$. For fixed $i$ take the entire set of these clock-window vertices in $B_i$, independent of $T$. If nonempty, the expected size in vertices of the union of their tree paths to $a_i$ is at most
$$
 1+W(4096D+2D).
$$
Connect the first such vertex to the anchor and then the vertices in layout order, using tree paths: non-contraction and telescoping bound the sum of the original distances between successive vertices by $2D$. Every counted $w$ is in this union. Any two contributing anchors have graph distance at most $(8192+2)D$ by the same clock window, so there are at most 258 of them. This proves the weight bound.

## 2. A polynomial polytope and the extra path tests

Take the integer parameters
$$
 M=4096\lceil\log_2(2n)\rceil,\qquad B=(10^8 M)^{12},\qquad
 N=\min\{h:B^h\ge n^2\},\qquad s_j=B^{N-j}\ (0\le j\le N).
$$
In particular $N+1<M$, $s_0\le Bn^2$, and $s_N=1$. At each level $j$ use a pseudometric $\sigma_j$ on $V$ taking values in $[0,1]$. On graph edges require $\sigma_j\le1/s_j$. Impose
$$
 \begin{split}
 \sigma_j(x,z)&\ge\max\{\sigma_j(x,y),\sigma_j(y,z)\}
                     &&(x\prec y\prec z),\\
 \sum_e p_e(1-\sigma_j(x,z_e))&\le 10K s_j &&(x\in V),\\
 \sum_e p_e\operatorname{diam}_{\sigma_j} F_e&\le4K s_0/s_j .
 \end{split} \tag{2}
$$
For each anchor $a$ use a scalar $L_{j,a}$ on $V$ with
$$
 \begin{split}
 |L_{j,a}(x)|&\le \sigma_j(a,x),\\
 L_{j,a}(x)&=\sigma_j(a,x)\quad(a\prec x),\qquad
 L_{j,a}(x)=-\sigma_j(a,x)\quad(x\prec a),\\
 |L_{j,a}(x)-L_{j,a}(y)|&\le2\sigma_j(x,y),\qquad
 L_{j,a}(x)\le L_{j,a}(y)\quad(x\prec y),\\
 \sum_e p_e \operatorname{osc}_{F_e} L_{j,a}&\le 2K .
 \end{split} \tag{3}
$$
Also require differences of $L_{j,a}$ on graph edges to be at most $1/s_j$ in absolute value. Here and below oscillation is maximum minus minimum. For each $i<j$ and $b\in V$ use a further pseudometric $\chi_{j;i,b}$ satisfying
$$
 0\le\chi_{j;i,b}\le\sigma_j,\qquad
 \sum_e p_e\operatorname{diam}_{\chi_{j;i,b}}F_e\le4K s_i/s_j .
 \tag{4}
$$
These form a polynomial-size rational base polytope, using the usual triangle inequalities and upper variables for the diameters and oscillations, all variables bounded in absolute value by two.

**Witness.** Use $\sigma_j(x,y)=\min\{1,|t_x-t_y|/s_j\}$ and $L_{j,a}(x)$ equal to $(t_x-t_a)/s_j$ clipped to $[-1,1]$. For $\chi_{j;i,b}$ first project each clock onto the interval $[t_b-2s_i,t_b+2s_i]$, then use the same truncated distance at scale $s_j$. The weight estimate of §1 integrated over the full clock range proves the last bound of (2); integrated over the transition interval of length $2s_j$ it proves (3), and over the interval of length $4s_i$ it proves (4). For the middle bound of (2), the clock interval $[t_x-s_j,t_x+s_j]$ can be covered by at most $2s_j+1$ unit intervals, each containing $z_e$ of total weight at most $K$: the same path-union argument as in §1 applies directly to all vertices in a unit interval.

**Path tests.** Given a list $b_0,\ldots,b_{j-1}$ of vertices, define $d_h$ for $0\le h\le j$ to be the shortest-path pseudometric on the complete graph with edge lengths
$$
 \min\big(\{\sigma_h\}\cup\{\chi_{h;i,b_i}:i<h\}\big).
 \tag{5}
$$
Thus $d_0=\sigma_0$, and $d_h$ uses only the prefix up to $h-1$. Every witness satisfies
$$
 \sigma_j(x,y)\le d_j(x,y)+\sum_{h<j} d_h(x,b_h).
 \tag{6}
$$
Indeed, if $h$ is the first earlier index with $|t_{b_h}-t_x|\ge s_h$, then every preceding clipping interval contains $[t_x-s_h,t_x+s_h]$. The scalar
$\min\{1,|t_z-t_x|/s_h\}$ is unchanged by each such clipping of $t_z$, and is 1-Lipschitz for each distance used in the minimum (5). It is therefore 1-Lipschitz for $d_h$, giving $d_h(x,b_h)\ge1$. If no such index exists, apply the argument at $j$ to get $d_j(x,y)\ge\sigma_j(x,y)$.

For each list tested, compute the distances in (5) and require (6) with additive slack $1/8$ on the right. A failed test gives a linear inequality valid without slack for every witness: use the particular simple shortest paths and the particular minimizing edge choices on the right. Its left-minus-right coefficient vector has $\ell_1$ norm at most $1+(N+1)n$. We will use tests only on polynomially many *realized* lists at a time. The polynomial search justifying this adaptivity is given in §8.

## 3. Sparse padded cells and deleted thresholds

We give implementation details for two repeated operations.

**Partitions.** Given a finite pseudometric $\rho$ on at most $n$ vertices and $U>0$, put $p=U/(8M)$. Obtain $M$ partitions of cell diameter $<U$ with these properties:

* For every $x$, some cell contains the closed $p$-ball about $x$.
* In each partition every such ball meets at most $M$ cells.

Here is one proof. In a trial attach independent geometric random variables $Y_b$ to the vertices, with $\Pr(Y_b\ge h)=2^{-h}$ for integers $h\ge0$. Assign $x$ to a maximizer of $Y_b-\rho(x,b)/p$, breaking ties deterministically. We discard a batch if any $Y_b>M$ and may stop its generation early in this case. Otherwise the diameter bound follows from comparison with center $x$ itself. For fixed $x$, increasing its winning center's variable by four maps every outcome injectively into outcomes with winning margin at least four, multiplying the point probability by $1/16$. Such a margin gives padding at $x$ by the triangle inequality.

For sparsity, only centers within two of the maximum score at $x$ can win anywhere on its $p$-ball. Replace the scores by integers $Q_b=Y_b-\lfloor \rho(x,b)/p\rfloor$. The relevant centers are within three of the new maximum. For each $-3\le h\le M$, conditional on the set with $Q_b\ge h$, its members independently have probability at least $1/16$ of having $Q_b\ge h+4$, by the geometric tail. Thus the probability that this set has size at least $M$ but none reach $h+4$ is at most $(15/16)^M$. Take $h=\max Q_b-3$ by a union bound; the maximum is nonnegative and is at most $M$ unless the batch is discarded. The union bounds over $M$ trials and all vertices, the geometric tail, and failure of padding in all $M$ independent trials give batch failure probability less than $1/2$. Check the conditions and resample until successful. This is an expected polynomial-time procedure using rational comparisons.

**Threshold deletion.** If an interval of thresholds is given and each label marks a finite union of subintervals, the integral of the total marking weight equals the weighted sum of marked lengths. Delete thresholds where the weight exceeds a chosen bound. Cumulative remaining length up to a variable argument is a nondecreasing 1-Lipschitz function, constant off the threshold interval. In the new coordinate, the total weight marking almost every retained level is at most the chosen bound: on each remaining open interval the operation is translation. Values at finitely many boundaries do not matter. All operations can be done by sorting rational endpoints.

## 4. Directed profiles

Use the parameters
$$
 \alpha=1/(100M),\quad \lambda=\alpha/10^5,\quad
 v_j=s_j\lambda/1000,\quad
 u_j=v_j/(100M),\quad p_j=u_j/(8M),\quad q_j=v_j/(8M).
 \tag{7}
$$
Thus $p_i\ge 10s_{i+1}$ for $i<N$, and each ratio $s_j/u_j,s_j/v_j,s_j/p_j,s_j/q_j$ is at most $P_*$.

Fix $j$. Use two nets, with parameters
$\epsilon=\lambda/10$ and $\epsilon=1000\lambda$, called fine and coarse. In each net select the first anchor $a_0$ and then successively the earliest later anchor at $\sigma_j$-distance at least $\epsilon$ from the last selected, until none exists. Call these the primary anchors. Add the last anchor $a_J$ and include all anchors within 50 indices of a primary or of $a_J$, using each anchor only once per net. The primary anchors are pairwise $\epsilon$-separated by the ordered inequalities (2).

For a net anchor $a$ make the following scalar $\beta$ (indices $j$, net and $a$ understood). In $[-\epsilon/10,\epsilon/10]$ let label $e$ mark the interval between the extrema of $L_{j,a}$ on $F_e$, intersected with the threshold interval. Delete where the weight exceeds $100K/\epsilon$. By (3) the deleted length is at most $.02\epsilon$. Set $\beta(x)$ to $s_j$ times the remaining cumulative length up to $L_{j,a}(x)$. Each $\beta$ is nondecreasing on $\prec$, varies by at most one on graph edges, and has range in $[0,.2s_j\epsilon]$. At almost every height the weight of labels whose $\beta$-range covers that height is at most $100K/\epsilon$.

We record details of the net estimates.

1. If $I(y)\ge I(x)+8$ and $\sigma_j(x,y)\ge\lambda$, some fine $\beta$ has $\beta(y)-\beta(x)\ge4v_j$. In fact there is a fine net anchor of index in $[I(x)+2,I(y)-2]$. If not, there can be no primary anchor from $I(x)-1$ to $I(y)+2$; the endpoint additions also ensure these bracketing indices exist. In that case the two bracketing anchors are within $\epsilon$ of the same preceding primary by the greedy rule. By (2) and the bracketing order, $\sigma_j(x,y)\le2\epsilon$, a contradiction. At the interior net anchor the two signed profiles have opposite weak signs and their absolute values sum to at least $\lambda$ by the triangle inequality. At least one side crosses its entire half of the threshold interval, gaining at least $.08s_j\epsilon$.

2. Put
$$
 Z_j=\{z:\text{some } b\text{ has }|I(z)-I(b)|\ge30
                        \text{ and }\sigma_j(z,b)\le\lambda\}.
$$
If $z\in Z_j$ and $\sigma_j(z,y)\ge\alpha/2$, some $\beta$ has $|\beta(z)-\beta(y)|\ge4v_j$. By part 1 we need only handle $|I(z)-I(y)|<8$. Take a witnessing $b$ and the anchor $a$ eleven indices from $I(z)$ toward $I(b)$. It is strictly between $z,b$ under $\prec$ (in one of the orientations) and strictly beyond $y$ as well. By (2), $\sigma_j(z,a)\le\lambda$ and hence $\sigma_j(y,a)\ge\alpha/2-\lambda$. The anchor $a$ belongs to the coarse net. Otherwise, writing $l,h$ for the smaller and larger block indices of $z,y$, the interval $[l-1,h+2]$ would be in range and free of primaries, since all its indices lie within 50 of the index of $a$ and both endpoints of the full anchor list are included. Bracketing as before would give $\sigma_j(z,y)\le2\epsilon<\alpha/2$. At $a$ the profile at $z$ has magnitude at most $\lambda$ and that at $y$ is past the central interval, giving the claim even after deletion.

3. In one net at most $C_0=10^5$ of its $\beta$'s vary on any set of vertices whose block indices have span at most 258. Indeed only a bounded number of anchors have indices between the extreme indices or within two of them. Of the anchors farther to the left, each varying one has $\sigma_j$-distance at most $\epsilon/10$ from some vertex of the set, since all profiles there have the same weak sign. Between the first and last of these varying anchors, including the endpoints, there is at most one primary: the distance between those extremal anchors is at most $\epsilon/10$ by (2), and (2) applies again to any intervening pair. Expansion by 50 indices from primaries outside that interval adds at most 100 indices inside it, and the endpoint addition at most 101. The same argument works on the right. These bounds give the stated generous constant.

Include in our coordinates each $\beta$, and for each net also
$$
 \gamma=C_0^{-1}\sum_{\beta\ \text{in that net}}\beta .
$$
Its graph-edge jumps are at most one by part 3. Let $\pi_j$ denote the pseudometric given by the maximum of all absolute coordinate differences from these profiles and their two sums at the current level.

We will need the following count on an arbitrary nonempty set $S$ of $\pi_j$-diameter at most $6t$. In a net of parameter $\epsilon$, the number of individual $\beta$ varying on $S$ is
$$
 O\big(1+t/(s_j\epsilon)\big).
 \tag{8}
$$
To see this, take $x,y\in S$ with minimum and maximum block index. The outer anchors are handled as in part 3. If the index span exceeds 258, then $x\prec y$. For the primaries in $[I(x)+2,I(y)-2]$ other than the first and last in this interval, both $\sigma_j$-distances to $x,y$ are at least $\epsilon$, by separation and (2). Each such primary gives $\beta(y)-\beta(x)\ge .18 s_j\epsilon$. Every other difference in the sum has nonnegative sign, so $|\gamma(y)-\gamma(x)|\le6t$ bounds their number. Expansion by 50 only costs a constant factor, plus a bounded number near endpoints. This proves (8).

## 5. Carriers and localized rounding

Start with $\delta_{-1}=0$. We construct $\delta_j$ as the maximum of $\delta_{j-1}$, $\pi_j$ and the absolute differences of additional scalar coordinates called bumps at level $j$. The maximum is a pseudometric, and all constituent coordinates have graph-edge jumps at most one.

At level zero the only carrier is $V$. At level $j>0$ use as carriers $C$ all cells from the partitions of §3 for $\delta_{j-1}$ at parameter $u_{j-1}$. Thus each has diameter $<u_{j-1}$ in that pseudometric. Each occurrence of a carrier can be kept separately. For each $C$ choose a vertex $b_{j-1}\in C$ and one parent carrier at level $j-1$, the whole space if $j=1$, and otherwise a carrier padding $b_{j-1}$ by $p_{j-2}$ in $\delta_{j-2}$. A parent contains the child because $\delta_{j-2}\le\delta_{j-1}$ and $p_{j-2}>2u_{j-1}$. The resulting chain of carriers $C_h$ ending at $C_j=C$ gives a list $b_0,\ldots,b_{j-1}$ where $b_h\in C_{h+1}$. Test (6) at $j$ with slack $1/8$ for all $x,y$ for this list, restarting the search as in §8 if any test fails. Let $d_{j,C}$ be (5) for this list; its prefix distances are precisely $d_{h,C_h}$.

Independently of how the carriers were chosen, form the cells $Q$ of the §3 partitions of $\pi_j$ with parameter $v_j$. For each nonempty $E'=C\cap Q$ form partitions of $E'$ using the restriction of $d_{j,C}$ at parameter $\alpha/2$. Within each such partition and for every cell $A$ put, for $x\in E'$,
$$
 b_A(x)=\min\{\theta,\ d_{j,C}(x,(E'\setminus A)\cup(E'\cap Z_j))\},
 \qquad \theta=\lambda/(1000M).
 \tag{9}
$$
Distances to an empty set are infinite. The functions are 1-Lipschitz for $d_{j,C}$, vanish on $E'\cap Z_j$ and outside their respective cells within $E'$, and $\theta$ is at most the padding radius $\alpha/(16M)$.

Use **one common deletion** on $[0,\theta]$ for the entire partition of $E'$. A label marks the union, over its cells $A$ (that is, all cells of this partition), of the intervals between the extrema of $b_A$ on $F_e\cap E'$, marking nothing if the intersection is empty. The length of the union is at most $\operatorname{diam}_{d_{j,C}} F_e$. If all points of the intersection are in one cell this follows from Lipschitz continuity. Otherwise every value at such points is at most this diameter, by comparison with a point in another cell. Since $d_{j,C}\le\chi_{j;j-1,b_{j-1}}$ for $j>0$, the weighted sum of marked lengths is at most $4KB$ by (4); the same holds at level zero by (2). Delete where the weight exceeds $100KB/\theta$, losing at most $.04\theta$. Write $\Phi$ for cumulative remaining length.

For each $A$ use the coordinate
$$
 f_A(x)=\min\{s_j\Phi(b_A(x)),\
                  \delta_{j-1}(x,V\setminus C),\
                  \pi_j(x,V\setminus Q)\} \quad (x\in E'),
 \qquad f_A=0 \text{ elsewhere}.
 \tag{10}
$$
At $j=0$ omit the middle term. On $E'$ each function in this minimum has graph-edge jumps at most one, by (5), $d_{j,C}\le\sigma_j$ and the inductive edge bounds. Crossing the boundary of $C$ or $Q$, the corresponding distance term gives the same bound. This verifies the assertion about $\delta_j$.

**Local separation.** Suppose $x\in C$ with distance from its complement at least $s_j$ in $\delta_{j-1}$, omitting this condition at level zero. For any $y\in V$ we have
$$
 d_{j,C}(x,y)\ge\alpha
 \quad\Longrightarrow\quad \delta_j(x,y)\ge u_j.
 \tag{11}
$$
Take a $Q$ padding $x$ by $q_j$ in $\pi_j$. If there is $z\in E'\cap Z_j$ with $d_{j,C}(x,z)<\alpha/4$, then
$\sigma_j(z,y)\ge d_{j,C}(z,y)> \alpha/2$. Part 2 of §4 and the $\pi_j$-diameter $<v_j$ of $Q$ imply $\pi_j(x,y)> 3v_j$. This uses no reverse comparison of $\sigma_j$ with $d_{j,C}$. Otherwise take a partition of $E'$ padding $x$ at radius $\alpha/(16M)$ and its cell $A$ containing $x$. Then $b_A(x)=\theta$ and $y$ is not in $A$, since the cell diameter in $d_{j,C}$ is $<\alpha/2$. Thus $f_A(y)=0$, while
$$
 f_A(x)\ge\min\{.96s_j\theta,s_j,q_j\}\ge u_j.
$$

**Global small-ball test.** At every successfully completed level,
$$
 \delta_j(x,y)<u_j\quad\Longrightarrow\quad \sigma_j(x,y)<1/4.
 \tag{12}
$$
Indeed take a carrier $C_j$ padding $x$ by $p_{j-1}$ if $j>0$, otherwise the whole space. At each ancestor $C_h$ with $1\le h<j$, the point $x$ is padded in $\delta_{h-1}$ by at least $p_{h-1}-u_h\ge s_h$: the parent was chosen to pad $b_h$, and $x,b_h\in C_{h+1}$. In particular $\delta_h(x,b_h)<u_h$ for every $h<j$, including zero. By (11) each $d_{h,C_h}(x,b_h)<\alpha$, and $d_{j,C_j}(x,y)<\alpha$ as well. Apply the tested (6), obtaining an upper bound of $1/8+(j+1)\alpha<1/4$. This is why the number of earlier levels does not enter as an exponent in the error.

## 6. Diameter-sensitive density

Write $\delta=\delta_N$, so $\delta\le d$. Put
$$
 h_e=\max\{1,\operatorname{diam}_{\delta} F_e\}.
$$
For every dyadic $1\le R\le n$, $t\ge R$ and $x\in V$ we claim
$$
 \sum_{\substack{z_e\in B_\delta(x,t)\\ R\le h_e<2R}}p_e
 \ \le\ P_* K t/R .
 \tag{13}
$$

For $R=1$ even the total $z_e$-weight of the ball is at most $P_*Kt$. Choose the largest $i$ with $u_i>t$, when one exists. Then $i<N$, $s_i\le P_*t$ by $u_{i+1}\le t$ and (7), and (12) followed by (2) gives the bound. If there is no such $i$, $s_0\le P_*t$ and one may use the total label weight $\le257n$.

For $R>1$ each label in (13) lies entirely in $S=B_\delta(x,3t)$, meaning $F_e\subset S$. Assign it to the first level $j$ at which the diameter reaches $R$. Use the profiles first if $\operatorname{diam}_{\pi_j} F_e\ge R$; otherwise use a witnessing bump at that level. There are only $N+1$ levels.

**Profiles.** Even if a normalized sum $\gamma$ witnesses the diameter, some individual $\beta$ has oscillation at least $R$ on $F_e$, by §4 part 3, since at most $C_0$ summands vary there. In one net the number of relevant $\beta$'s is bounded by (8). Each has oscillation on $S$ at most $\min\{6t,.2s_j\epsilon\}$. Integration of its retained-level weight bound thus gives a total weight at most
$$
 O\left(1+\frac{t}{s_j\epsilon}\right)
 \frac{100K}{\epsilon R}\min\{6t,.2s_j\epsilon\}
 \le P_* Kt/R.
$$

**Bumps.** Take a witnessing pair in $F_e$ for (10), with the larger value at least $R$ more than the smaller. Both points must lie in $E'$: otherwise a distance term alone differs by at least $R$, contradicting the earlier-level diameter bound or the profile priority. Moreover the smaller value must equal the first term of the minimum. Indeed if a distance term realizes it, that term must increase by at least $R$. Thus the interval between the final values, of length at least $R$, lies in the interval of raw retained values $s_j\Phi(b_A)$ on the pair (between its two endpoints). In particular
$$
 \operatorname{diam}_{d_{j,C}}F_e\ge R/s_j.
 \tag{14}
$$

If $3t\le q_j$, there are at most $P_*$ relevant carriers and cells $Q$ meeting $S$, by §3, $\delta_{j-1},\pi_j\le\delta$ and $p_{j-1}\ge q_j$ when needed. Fix a resulting $E'$ and one partition of it. All the intervals between final values charged to this partition lie in an interval of length at most $6t$. In fact if a single coordinate is used, this follows from the $\delta$-diameter of $S$. If at least two are used, each is zero at a point of $S$ where another is positive, so all are in $[0,6t]$. The common deletion guarantees weight at most $100KB/\theta$ at almost every retained level, counting each label once for the union of its marked thresholds. Since every charged interval has length at least $R$, integration gives at most $6t\cdot100KB/(\theta R)$ weight. This suffices after summing the $P_*$ possibilities.

If $3t>q_j$, take the largest $i<j$ with $p_i\ge3t$, if it exists. Then $s_i\le P_*t$: use $s_i=B s_{i+1}$ with $p_{i+1}<3t$ for $i<j-1$, or $s_i=B s_j$ with $q_j<3t$ otherwise. For each relevant carrier $C$, the ancestor $C_{i+1}$ meets $S$ since $C\subset C_{i+1}$ and a witnessing pair lies in $C$. There are at most $P_*$ possibilities for $C_{i+1}$ by sparsity at level $i$, hence at most this many possibilities for its chosen $b_i$. For each such choice, **all** descendant distances $d_{j,C}$ are dominated by the same $\chi_{j;i,b_i}$. Charge (14) jointly to (4), obtaining weight at most $4K s_i/R$ per choice, without a factor for the number of descendants. If no such $i$ exists, use $d_{j,C}\le \sigma_j$ and (2) to obtain $4K s_0/R$ instead; here $s_0\le P_*t$ by $p_0<3t$ for $j>0$ or $q_0<3t$ for $j=0$. This proves (13).

## 7. A line coordinate and the bin tours

Define
$$
 A_0=10^6 M,\qquad
 H(x)= A_0 r(x)/D+\sum_{\text{all levels and nets}}\sum_{\beta}\beta(x).
$$
By §4 part 3, for every graph edge $xy$ and every label $e$,
$$
 |H(x)-H(y)|\le 1.5A_0,\qquad
 \operatorname{osc}_{F_e} H\le8192A_0+2C_0(N+1)h_e\le P_*h_e .
 \tag{15}
$$
If $I(y)-I(x)\ge30$, then
$$
 H(y)-H(x)\ge895 A_0,\qquad H(y)-H(x)\ge\delta(x,y).
 \tag{16}
$$
Indeed (1) and the sign of all profile differences prove the first bound and give domination of all individual and normalized profile differences. For a nonzero bump difference at level $j$, at least one vertex is outside $Z_j$ by (9)–(10), hence $\sigma_j(x,y)>\lambda$. The fine net gives a profile gap at least $4v_j$, while the bump values are at most $s_j\theta\le v_j$.

We use the private-coordinate rounding from [the tree note, §4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/graph-line-distortion/TREES.md#4-perturbing-a-piece-with-fixed-anchors), with no fixed anchors, no reflection and with weights. Here are the details. Write
$$
 w_R(z)=\sum_{e:z_e=z,\ R\le h_e<2R}p_e,\qquad
 K'=\max\left(257,\max_{R,x,t\ge R}\frac Rt
                   \sum_{z\in B_\delta(x,t)}w_R(z)\right)
$$
where $R$ runs over the dyadic scales of (13). Thus $K'\le P_*K$; compute it using $t=R$ and observed distances at least $R$.

For each dyadic $U$ from $1/8$ through $2^{\lceil\log_2(2n)\rceil}$ take the §3 partitions in $\delta$ with parameter $U$. Write $L$ for the total number of partitions. Give each cell $A$ of each partition an independent coefficient $V_A$ uniform on the grid $\{0,1/m',\ldots,(m'-1)/m'\}$, with $m'=2^{\lceil\log_2(4n^2)\rceil}$. Put
$$
 g=2L H+\psi,\qquad
 \psi(x)=\sum_A V_A\min\{U/(8M),\,\delta(x,V\setminus A)\}.
 \tag{17}
$$
Here $U$ is the parameter of the partition of $A$. Each partition contributes a 1-Lipschitz function for $\delta$: within one cell use the distance function, and across cells the two nonnegative values separately are at most the pair distance. Thus $\psi$ is $L$-Lipschitz.

**Weighted crowds.** We can arrange that for every $R$ all half-open bins $[lR,(l+1)R)$ in $g$ contain total $w_R$-weight at most $P_*K$. Consider ordered tuples of distinct vertices. If a next point has distance $a$ in $\delta$ to its nonempty predecessor set, use factor
$$
 \min\{1,40M R/a\}
$$
with value one at $a=0$. The probability of all tuple entries sharing an $R$-bin is at most the product of the factors. For each nontrivial factor take $a/2\le U<a$ and a cell padding the next point at that scale. This cell has coefficient multiplier $U/(8M)$ there and zero multiplier on all predecessors by its diameter. These coefficients are distinct. After fixing all others expose the chosen coefficients in tuple order; later ones cannot alter preceding positions. The conditional interval probability is at most $1/m'+8MR/U\le40MR/a$. This works with the deterministic shift in (17).

For fixed $y$, the sum of the factors with $a=\delta(x,y)$ weighted by $w_R(x)$ over all $x$ is at most
$C_1=1000 M K'\lceil\log_2(2n)\rceil$ by the ball of radius $R$ and the dyadic annuli out to $n$. For a set of $l$ predecessors it is at most $lC_1$, by summing over those predecessors. Thus the expected total product weight of ordered distinct $k$-tuples in common bins is at most $257n\,C_1^{k-1}(k-1)!$. A bin of weight at least $4kC_1$ contributes at least $(2kC_1)^k$, since no single vertex costs more than $257$ in the successive choices. Take $k=16\lceil\log_2(2n)\rceil$. Markov's inequality and a union bound over $R$ give failure probability below $1/2$. Check and resample the coefficients until successful.

**Routing.** Form half-open bins of length $4LA_0$ in $g$. By (15) original edges are within one bin or two consecutive bins. By (16) the union of any two consecutive bins meets at most 30 consecutive radial blocks: for a more remote pair the difference in $g$ is at least $L(H(y)-H(x))\ge895 LA_0$. Hence for a nonempty bin $S$, with $i$ its least block index, all its points are within $35D+29\cdot32D\le2048D$ of $a_i$.

For each tree use the forest in $B_i$. An ancestor $z_e=w$ of any member of $S$ there satisfies
$$
 |g(w)-g(y)|\le P_*R
 \quad\text{for some }y\in S,\qquad
 R\le h_e<2R
$$
for the appropriate dyadic $R$, by (15), (17) and $w,y\in F_e$. At each $R$ all such $g(w)$ lie in an interval of length at most $P_* R$, counting at most $P_*K$ weight by the crowd bound. Thus the average over the list of the number of these ancestor vertices is $\le P_*K$, summing over $R$. Choose a minimizing tree for this bin.

Join the bin vertices to their respective forest roots. Any used root other than $a_i$ has its parent outside $B_i$ and thus lies at distance precisely $4096D$ from $a_i$. From one bin member in each such component add a shortest path to $a_i$, of length at most $2048D$. These costs are bounded by the total number of already used forest edges: the paths from the chosen members to the corresponding roots each contain at least $2048D$ edges, disjoint across components. The resulting connected subgraph contains the bin and costs at most $P_*K$ edges.

Order each bin by first visits on a doubled spanning-tree tour of this subgraph. Concatenate the bin orders in increasing order, setting consecutive gaps to graph distances. This is noncontracting. No intervening bin is empty by connectedness; changing bins costs $O(D)$ by (1) and the radial support of consecutive bins. Each graph edge spans at most two bin tours and one such transition, so the distortion is at most $P_*K\le P_*D$.

## 8. Adaptive search and complexity

For clarity, no algorithm for separating all possible chains in (6) is implicit. We give a polynomial-time procedure that either finds a base point passing the tests on its own rounded carriers, or rejects the guess. It cannot reject a guess with a true witness. The only optimization primitive needed here is polynomial-time rational linear programming.

Let $\mathcal P\subset[-2,2]^m$ be the base polytope of §2, with $m$ now its dimension in variables; start at any feasible basic point, rejecting if empty. Run the construction through §5 at the current point $y$. There are polynomially many partitions, cells and nonempty intersections to inspect: at each level take new partitions of the entire vertex set, following only **one** parent per carrier. In particular the number of lists tested is polynomial. Tests passing throughout give the output by §§6–7.

Otherwise take a failed path inequality, written $a\cdot x\le0$, with $a\cdot y>1/8$ and $\|a\|_2\le A=1+(N+1)n$. Set $\eta=1/(8A^2)$ and $z=y-\eta a$. For any witness $w\in\mathcal P$,
$$
 \|z-w\|_2^2\le \|y-w\|_2^2-1/(64 A^2).
$$
Euclidean projection of $z$ onto $\mathcal P$ does not increase this distance to $w$. It suffices to compute a point $y'$ in $\mathcal P$ within Euclidean distance $1/(10^4 m A^2)$ of that projection, since the diameter of $\mathcal P$ is at most $4\sqrt m$. Then
$$
 \|y'-w\|_2^2\le\|y-w\|_2^2-1/(128 A^2).
$$

For instance, minimize $Q(b)=\|b-z\|_2^2$ approximately on $\mathcal P$ by starting at a basic feasible point. At iteration $l=0,1,\ldots$ minimize the linear functional with gradient $\nabla Q(b)$ at the current point over the base polytope, obtaining a minimizing vertex $v$. Move from $b$ toward $v$ by fraction $2/(l+2)$. With this fraction denoted by $\xi$, the objective gap is at most $(1-\xi)$ times the preceding gap plus $16m\xi^2$, by the quadratic expansion and convexity. Thus after $l\ge1$ iterations the gap is at most $64m/(l+2)$ by induction. This gap bounds the squared distance to the projection from above, by its variational inequality, so polynomially many iterations suffice. The analogous projection inequality used above follows by taking the scalar product of the residual with the vector from the projection to $w$.

Restart at $y'$ after a failure. Reject after more than $2048mA^2$ failures: the initial squared distance to any witness was at most $16m$, so this cannot reject the optimum guess. The adaptive randomness of the partitions is immaterial to this potential argument.

All base coefficients have polynomial bit lengths. The minimizing vertices of the fixed base polytope can be taken with polynomial encoding independent of the objective. The update fractions give polynomial bit lengths for their convex combinations over the polynomially many steps. At a fixed base point, shortest paths, minima, clipped lengths, profile sums, partitions and final rounding use only comparisons, sums and rational scalings of polynomial bit length. For example one may take a common denominator for all base coordinates and enlarge it by the product of the polynomially many scaling denominators; the range of every coordinate remains polynomially bounded. The number of successive graph guesses and failed tests is polynomial and the checked random procedures have bounded expected repetitions. Finally take the best measured layout over successful guesses, including a doubled-tree fallback. The witness guess succeeds and (13)–(17) give the claimed bound.
