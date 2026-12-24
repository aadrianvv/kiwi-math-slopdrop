# Boundary-sensitive rounding of SDP 2 and a matching exponent on cubic graphs

The problem is the maximum ordinary Laplacian gap of a large induced subgraph, with edges to the outside discarded. [Oveis Gharan–Rezaei, *Approximation Algorithms for Finding Maximum Induced Expanders*, arXiv:1511.02786, pp. 5–7](https://arxiv.org/pdf/1511.02786#page=5) introduced SDP 2 to exploit a small outside boundary. We give a boundary-sensitive square-root exponent and show it cannot be decreased, even in connected simple cubic graphs with a vanishing boundary parameter. These are rounding and integrality-gap results for the specified relaxation, not hardness results for algorithms measured against the true optimum.

The upper and lower proofs are independent. Part I uses the local partition certificate of the [square-root rounding companion](SQRT-ROUNDING.md); Part II uses the explicit graph and flow estimates of the [cubic SDP gap companion](CUBIC-SDP.md). Neither proof uses the other part of this note.

## 1. Definitions and statements

Let $G=(V,E)$ be a simple unweighted $\Delta$-regular graph, $\Delta>0$, on $n$ vertices. Put $s=\delta n$, $2\le s\le n$, and $0\le h^*\le\Delta$. Here $h^*$ is a parameter, not necessarily the minimum of any boundary functional. Write $L_{ij}=(e_i-e_j)(e_i-e_j)^*$ and $\lambda(B)$ for the second-smallest eigenvalue of $\sum_{ij\in E,\ i,j\in B}L_{ij}$ on the coordinates of $B$, each edge counted once. Set
$$
  \Lambda_s(G)=\max_{|B|\ge s}\lambda(B),\qquad
  h(B)=|E(B,V\setminus B)|/|B|.
$$

In SDP 2, $x$ is nonnegative on edges and not identically zero, $y$ is symmetric nonnegative on vertex pairs, and
$$
 \begin{split}
 \sum_{ij\in E}x_{ij} L_{ij}&\succeq\lambda\sum_{i<j}y_{ij}L_{ij},\\
 p_i:=\sum_j y_{ij}&\ge z_i:=\max_{e\ni i}x_e,\qquad
 s y_{ij}\le p_i,\\
 2\sum_{e\in E}x_e&\ge(\Delta-h^*)\sum_i z_i .
 \end{split}                                                     \tag{1}
$$
The last line is precisely their [constraint (7)](https://arxiv.org/pdf/1511.02786#page=6). We use the unordered-pair identity following their SDP 1. As in the companions, both the upper and lower bounds below also hold with the literal ordered demand sum, and with or without diagonal demands subject to the same spread condition. For the standard unordered convention allowing diagonal demands, any induced set $B$ of size at least $s$ and boundary $h(B)\le h^*$ with positive gap supplies an integral witness at its gap: take $x$ the indicator of internal edges and $y_{ij}=1/|B|$ on $B\times B$, zero elsewhere. This observation about integral witnesses does not transfer any boundary requirement to the output of rounding.

**Upper theorem.** Given feasible data in (1) with $\lambda>0$, put
$$
 P=\sum_i p_i,\qquad H_x=\frac{\Delta\sum_i z_i-2\sum_e x_e}{P}.
$$
Then $0\le H_x\le h^*$. There is a deterministic polynomial-time rounding to a set $B$ satisfying
$$
 |B|\ge\max(2,3s/8),\qquad
 \lambda(B)\ \ge\ \frac{c\lambda}{(1+\log(1/\delta))^2}
                     \exp\big(-C\sqrt{H_x/\lambda}\big) .          \tag{2}
$$
In particular $H_x$ can be replaced by $h^*$ in (2). The constants are absolute; complexity includes the bit lengths of the supplied rational data, not computation of an exact SDP optimum. The output need not have $h(B)\le h^*$.

For $h^*\le\Delta(1-2/e)$, [their Theorem 1.6](https://arxiv.org/pdf/1511.02786#page=7) gives the preceding size fraction with a bound of the form
$$
 \frac{\lambda^2}{\Delta\,\log^2\delta}
      (1+2h^*/\Delta)^{-O(\Delta/\lambda)} .
$$
On this range the exponential loss in that expression is $\exp(O(h^*/\lambda))$. The new dependence replaces it by a square-root exponent and uses a prefactor linear in $\lambda$, retaining a squared logarithm (written with $1+\log(1/\delta)$ to cover $\delta$ near one). For example, when $h^*=O(\lambda)$ there is no factor $\lambda/\Delta$ lost in the prefactor. Our upper theorem does not require the restriction on $h^*/\Delta$; this comparison to theirs is only in its stated range.

**Lower theorem.** For every integer $k\ge16$ and $q\ge1$, put
$$
 H=2k^2+k,\qquad n_0=12\cdot2^H-2,\qquad s_0=2^k-1,\qquad
 M=6\cdot2^q+3 .
$$
There is a connected simple unweighted cubic graph with parameters
$$
 n=M n_0,\qquad s=M s_0,\qquad\delta=s_0/n_0,\qquad h^*=2/M .
$$
Writing $\lambda_{\rm SDP2}$ for the supremum in (1) at these parameters, one has
$$
 \begin{gathered}
 \frac{1}{12000 M k^2}\le\lambda_{\rm SDP2}\le\frac{14400}{M k^2},\\
 \frac{1}{660 M s_0}\le \Lambda_s(G)
 \le \Lambda_{\lceil3s/8\rceil}(G)\le\frac{32}{M s_0}.
 \end{gathered}                                                   \tag{3}
$$
The lower bound on $\Lambda_s$ has an explicit witness with $h(B)\le h^*$. The upper bound on the relaxed true optimum applies to **all** retained subsets, without any boundary condition. In particular (3) holds also for the true optima restricted to boundary at most $h^*$. We do not assert which exact maximizing subsets of the unrestricted problem meet that boundary condition.

## Part I. Upper bound

### 2. Continuous dyadic scale and its boundary cost

Work on the support $p_i>0$, equivalently $z_i>0$ by (1) and $\lambda>0$ since $p_i-y_{ii}\ge p_i/2$. A vertex outside this support has no incident $x$ and no demand. Regularity gives the nonnegative slack identity on the original graph
$$
 H_xP=\sum_{ij\in E}(z_i+z_j-2x_{ij})\ge \sum_{ij\in E}|z_i-z_j|.
                                                               \tag{4}
$$
In particular $P>0$, and the last line of (1) gives $H_xP\le h^*\sum_i z_i\le h^*P$.

Instead of a discontinuous dyadic level, use the continuous piecewise-linear function
$$
  \ell(u)=j+u/2^j-1,\qquad j=\lfloor\log_2 u\rfloor,\quad u>0.
$$
On each linear piece $\ell'(u)\le2/u$. Therefore for $U\ge V>0$,
$$
 V(\ell(U)-\ell(V))^2\le4V\log^2(U/V)\le4(U-V),
$$
where $\log^2 r\le r-1$ for $r\ge1$ since $2\log r/r\le2/e<1$. On each edge with $x_{ij}>0$ we have $x_{ij}\le\min(z_i,z_j)$, so
$$
 \sum_{ij:\,x_{ij}>0}x_{ij}(\ell(z_i)-\ell(z_j))^2\le4 H_xP.
$$

Set
$$
 W=\max(1,\lceil200\sqrt{H_x/\lambda}\rceil),\qquad
 \theta_{i,a}=(1-|\ell(z_i)-aW|/W)_+,\quad a\in\mathbb Z .
$$
Set all these coefficients to zero off the support. Each supported vertex is in at most two windows $A_a=\{i:\theta_{i,a}>0\}$ and is assigned to one of them with coefficient at least $1/2$. The sum of squared tent differences across an edge is at most four times its squared scale difference divided by $W^2$, using at most four nonzero terms. Thus
$$
 \sum_{ij\in E} x_{ij}\sum_a(\theta_{i,a}-\theta_{j,a})^2
       \le 16 H_x P/W^2 .                                         \tag{5}
$$
Within a window the values of $\ell$ differ by less than $2W$ and their integer parts by at most $2W$. Hence the ratio of maximum to minimum density is at most $2^{2W+1}$. Counting each vertex at most twice gives
$$
 \sum_{a:A_a\ne\varnothing}|A_a|\max_{i\in A_a}z_i
       \le 2^{2W+2}P.                                              \tag{6}
$$

### 3. Local certificates and extraction

Use the square-root rounding companion, §§2–4, independently on each nonempty window with prescribed mass $p_i$ on vertices assigned to it, zero on others. To recall exactly the input used: the deterministic procedure partitions $A_a$ into cells of size strictly below $3s/4$, producing $\Phi_i^a=v_i^a e_{\mathrm{cell}(i)}$ with $0\le v_i^a\le1$, orthonormal labels and $v_i^a=1$ on vertices of at least half the prescribed mass. If $\gamma$ is the maximum recorded induced Rayleigh quotient over all windows (zero if none), then
$$
 \sum_{ij\in E,\ i,j\in A_a}\|\Phi_i^a-\Phi_j^a\|^2
    \le C_0 \gamma J^2 |A_a|,
 \qquad J=10^{18}(1+\lceil\log_2(n/s)\rceil).
$$
Every candidate has size at least $\max(2,3s/8)$ and actual gap at least half its recorded quotient. A small initial window is one cell with constant unit label. These statements do not use the density, the SDP or the boundary parameter.

Extend maps by zero outside their windows and put $X_i=(\theta_{i,a}\Phi_i^a)_a$ in the orthogonal direct sum. On at least $P/2$ row mass the assigned component has norm at least $1/2$. At least $p_i/4$ of such a row's demand is outside its cell, at squared distance at least $1/4$. Dividing by two for unordered pairs,
$$
 \sum_{i<j}y_{ij}\|X_i-X_j\|^2\ge P/64.
$$
The scalar-vector product bound
$\|uF-vG\|^2\le2(u-v)^2+2\min(u,v)^2\|F-G\|^2$ for nonnegative scalars and vectors in the unit ball charges the second term only inside each window. Applying (1), (5) and (6),
$$
 \frac{\lambda P}{64}
 \le\sum_{ij\in E}x_{ij}\|X_i-X_j\|^2
 \le\left(32H_x/W^2+2C_0\gamma J^2\,2^{2W+2}\right)P .
$$
Here $32H_x/W^2\le32\lambda/40000<\lambda/128$, including $H_x=0$. Thus some candidate exists and taking the maximum recorded quotient proves (2). If an external real threshold $s$ is given with rational feasible data, the rational maximum allowed by the row-spread inequalities can replace it as in §7 of the companion. Dyadic exponents and $\ell(z_i)$ are rationally computable in polynomial bit complexity, and $W$ and active window indices use only rational and integer comparisons; one does not enumerate $W$ levels or form $2^{2W}$ in the algorithm. The rest of the deterministic bit implementation is unchanged from §7 of the companion.

## Part II. Lower bound

### 4. The two trees and the new cubic bags

Start from the cubic graph $G_0$ in [the cubic SDP gap companion](CUBIC-SDP.md), §§2–4. For clarity, its skeleton is a pair of full binary trees of height $H$ with roots joined by a single edge. Each skeleton leaf is replaced by a copy of $K_4$ with one edge subdivided once, connecting its parent to the new subdivision vertex. Each subdivision gadget has five vertices; ordinary skeleton nodes represent one vertex each. This gives $n_0$ vertices and all degrees equal to three. Write $i$ for an individual vertex of $G_0$, not for a contracted skeleton node.

Replace **every** $i$ by the same connected bag $A_i$ as follows:

* Take a 4-cycle on vertices $c_0,c_1,c_2,c_3$ in cyclic order. Attach $c_0$ by one bridge to the root of a full binary tree of height $q$, again replacing every leaf of that tree by the five-vertex subdivision gadget with its subdivision vertex attached to the parent. This tree has $2^q-1+5\cdot2^q$ vertices, so the bag has $M$ vertices.
* Use $c_1,c_2,c_3$ as the three external ports. At each base vertex $i$ assign its three incidences bijectively to these ports in any fixed order. For every edge $ij$ of $G_0$, add exactly one edge between the corresponding ports. This includes the base root-joining edge and all edges of the base subdivision gadgets.

Every cycle vertex has degree three after these attachments. A tree root has its two children and the bridge; all other tree and gadget vertices also have degree three. The resulting graph $G$ is simple and connected. Distinguish edges **within** a bag from the external edges representing $G_0$. In particular, two different base vertices belonging to the same old five-vertex gadget now have different bags.

### 5. Energy of a bag and the true induced optimum

For a real function $f$ write $g_i$ for its mean on $A_i$, $V_i=\sum_{u\in A_i}(f_u-g_i)^2$, and $E_i$ for the sum of squared differences on all edges inside $A_i$. At every external port $p$ of this bag,
$$
 \sum_{u\in A_i}(f_u-f_p)^2\le12M E_i,\qquad
 V_i\le12M E_i,\qquad |g_i-f_p|^2\le12 E_i .                       \tag{7}
$$
Indeed a path from $p$ to $u$ has at most four pieces: a cycle path of length at most two, the bridge, a root-to-node path in the bag's tree skeleton, and a final gadget path of length at most two. For $u$ on the cycle use only a shortest cycle path. Bound the squared total difference by four times the sum of the squared piece differences. Before this factor, summing over $u$ charges any cycle edge at most $2M$, the bridge at most $M$, and any gadget edge at most $2\cdot5=10$. For a tree path use weighted Cauchy–Schwarz with weights $2^{j/2}$ on edges entering depth $j$: the reciprocal sum is less than three. At most $6\cdot2^{q-j}-1\le M/2^j$ paths use such an edge, counting all gadget positions. Its coefficient is therefore at most $3M$. This proves the first estimate and the mean identity gives both others.

For any set of whole bags with base indices $I$ and any nonnegative weights $x^0_{ij}\le\min(z_i^0,z_j^0)$ on the induced base edges, let $E'$ be the energy with weights $x^0$ on external edges and $z_i^0$ within bags, restricted to these bags. Apply the three-term square bound from $g_i$ via the two ports to $g_j$, then use (7) and base maximum degree three. This gives
$$
 \sum_{ij\in E(G_0[I])} x^0_{ij}(g_i-g_j)^2
   \le 3 E'_{\rm ext}+108\sum_{i\in I}z_i^0 E_i
   \le108 E'.                                                      \tag{8}
$$

For the lower bound on $\Lambda_s$, choose $I$ to be the first $k$ ordinary levels of one of the two base trees. The companion, §2, gives gap at least $1/(6s_0)$ for this full binary tree of $s_0$ vertices, by telescoping to its root with the same weighted Cauchy–Schwarz. Its union $B$ of whole bags has size $s=M s_0$. Apply (8) with unit weights. The total variance on $B$ satisfies
$$
 \sum_{u\in B}(f_u-\bar f_B)^2
 =\sum_{i\in I}V_i+M\sum_{i\in I}(g_i-\bar g_I)^2
 \le (12M+6M s_0\cdot108)\,\mathcal E_{G[B]}(f)
 \le660 M s_0\,\mathcal E_{G[B]}(f).
$$
The number of edges to the exterior is exactly $3s_0-2(s_0-1)=s_0+2$, since the chosen base vertices induce a tree. Hence $h(B)=(s_0+2)/(M s_0)\le 2/M$.

For the **upper** bound take an arbitrary retained set $B$ with $b=|B|\ge3M s_0/8$; no assumption of whole bags is made. Map its vertices back to the **original skeleton** of $G_0$. Each node now has a weight equal to the number of retained vertices over it, at most $5M$ even at an old gadget. A weighted centroid leaves components of weight at most $b/2$: walk toward a component heavier than half until none exists, never retracing an edge. At most three components remain, so one of them has weight at least $(b-5M)/3\ge b/6$, since $b\ge10M$. Its retained vertices form a set $U$ with $b/6\le|U|\le b/2$. The sole skeleton edge from that component to the centroid represents exactly one original edge of $G_0$ and thus one external edge of $G$. No internal bag or old-gadget edge joins distinct skeleton nodes except the prescribed skeleton links. The boundary of $U$ inside $G[B]$ is therefore at most one. The centered indicator gives
$$
 \lambda(B)\le b/(|U|(b-|U|))\le12/b\le32/(M s_0).
$$
This handles partial bags, asymmetric retention and disconnected sets at once.

### 6. Feasibility of the lifted fractional witness

Use the explicit witness $x^0,y^0,z^0$ for $G_0$ from §§3–4 of the cubic companion. We recall the data and estimates needed here. Put $a=1+1/k$, $L=2k^2$, $z_i^0=(a/2)^d$ at base depth $d$ (all old-gadget positions have depth $H$), and $x^0_{ij}=\min(z_i^0,z_j^0)$. On each side and at every depth $d\ge k$, group vertices sharing their ancestor at depth $d-k$, separating the five gadget labels at $H$. Each group has $s_0+1$ members. Give each distinct pair there demand $z_i^0/s_0$. Each vertex at depth $d<k$ also sends $z_i^0/2^L$ to each depth-$(d+L)$ descendant on its side. These demands are symmetric, with no loops. Denote row sums by $p_i^0$. Then
$$
 z_i^0\le p_i^0\le2z_i^0,\qquad s_0 y^0_{ij}\le p_i^0,\qquad
 E_{y^0}(g)\le54 k^2 E_{x^0}(g),                                  \tag{9}
$$
where energies count unordered pairs. Indeed each deep destination has at most one extra sending ancestor and receives $z_i^0/a^L\le z_i^0/s_0$; the shallow sources send total $z_i^0$. The energy bound is exactly the two routings of the companion, with respective coefficients $45k^2$ and $9k^2$.

Give each internal edge of $A_i$ weight $z_i^0$ and each external edge the corresponding $x^0_{ij}$. For $u\in A_i,v\in A_j$ put $y_{uv}=y^0_{ij}/M$, including zero for $i=j$. Then $z_u=z_i^0$ since every vertex has an internal neighbor, $p_u=p_i^0$, and $s y_{uv}=s_0 y^0_{ij}\le p_u$. For the boundary constraint, the slack of (4) is zero on internal edges and equals the old slack on external edges. At every ordinary base vertex the sum of incident $x^0$ is $(1+a)z_i^0\ge2z_i^0$: one parent edge (or the root join) and two child edges. At old-gadget vertices it is $3z_i^0$. Consequently
$$
 3\sum_{u\in V}z_u-2\sum_{e\in E}x_e
 =3\sum_i z_i^0-2\sum_{e\in E(G_0)}x_e^0
 \le\sum_i z_i^0
 =\frac1M\sum_{u\in V}z_u .
$$
This even verifies the last line of (1) at $1/M$, and in particular at the prescribed $2/M$.

The lifted demand energy decomposes exactly into
$$
 E_y(f)=M E_{y^0}(g)+\sum_i p_i^0 V_i ,
$$
by expanding the squared differences between all pairs of two bags. The external and internal energy together are $E_x(f)=E'$ of (8) on the full base. Thus (7)–(9) yield
$$
 E_y(f)\le (54\cdot108 k^2+24)M E_x(f)\le6000 M k^2 E_x(f).
$$
This proves feasibility at $\lambda=1/(12000 M k^2)$ even under the ordered demand convention.

### 7. Upper bound for arbitrary feasible SDP 2 data

No special form of $x,y$ is assumed here. Let $Z=\sum_u z_u\le P$. By the last line of (1) at $h^*=2/M$ and (4), the sum of $|z_u-z_v|$ on **all** edges is at most $2Z/M$. Write $T_i$ for this sum on edges within $A_i$. By connectedness, each port density is at most the average density in its bag plus $T_i$; take a simple path to each vertex and average. Each port supports only one external edge, and $2x_{uv}\le z_u+z_v$ on it. Therefore
$$
 \sum_{e\ {\rm external}}x_e
 \le\frac32\left(Z/M+\sum_i T_i\right)\le\frac{9Z}{2M}.           \tag{10}
$$
This is where the additional SDP 2 constraint is used for the optimum upper bound; it precludes concentrating almost all the mass on the three ports.

Use the ancestor tents from §5 of the cubic companion on the original skeleton. Root it at the first base root, extend by a formal ancestor chain, and for $r=\lfloor k/4\rfloor$ set
$$
 F_v=\sum_{j=0}^{r} \min(j,r-j)e_{\mathrm{anc}_j(v)},\qquad
 D=\|F_v\|^2\ge r^3/64 .
$$
The coordinates are orthonormal; the norm bound follows by using indices from $r/4$ to $3r/4$. Give every vertex over a skeleton node its vector. Crossing a skeleton edge shifts the list, with successive increments at most one and endpoints zero, so its squared distance is at most $r$. Distances within a skeleton node are zero. At skeleton distance greater than $2r$ the supports are disjoint, giving squared distance $2D$. A radius-$2r$ ball has at most $3\cdot2^{2r}$ nodes, hence at most $15M\cdot2^{2r}\le M s_0/2=s/2$ vertices for $k\ge16$. By (1) at least half of every row demand goes outside that ball. The unordered demand energy of $F$ is at least $DP/2$. Its edge energy is at most $r$ times (10). Testing the PSD comparison on all coordinates yields
$$
  \lambda\le\frac{9r}{M D}\le\frac{576}{M r^2}\le\frac{14400}{M k^2},
$$
using $r\ge k/5$. This completes (3).

### 8. Exact consequence and limitation

All constants in (3) are independent of $k,q$. In particular $h^*=2/M$ is in the earlier Theorem 1.6 range since $M\ge15$ and $\Delta=3$. At the SDP optimum, or at the displayed feasible objective,
$$
 h^*/\lambda=\Theta(k^2),\quad
 \log(1/\delta)=2k^2\log2+O(1),\quad
 \frac{\lambda}{\Lambda_{\lceil3s/8\rceil}(G)}
        =\Theta(2^k/k^2)=\exp(\Theta(k)).
$$
Consequently one cannot replace the exponent power $1/2$ of $h^*/\lambda$ by any smaller fixed power in (2) with $h^*$ in place of $H_x$, even allowing any additional fixed polynomial in $\log(1/\delta)$. This also rules out the replacement with $H_x$ for any smaller nonnegative exponent since $H_x\le h^*$. Taking $q=\lceil\log_2 k\rceil$ gives $M=\Theta(k)$ and $h^*/\Delta\to0$, still with degree three. Along this sequence $\Delta/\lambda=\Theta(k^3)$, so even an additional fixed polynomial in $\Delta/\lambda$ cannot rescue the smaller exponent. The conclusion is about the power in the boundary-sensitive exponential for rounding these feasible SDP 2 instances. It does not determine the sharp constant, the optimal logarithmic prefactor, or the performance possible for unrestricted algorithms relative to the true optimum.
