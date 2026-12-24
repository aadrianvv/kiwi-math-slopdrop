# Square-root exponent for rounding the maximum induced expander SDP

Research manuscript. The upper bound here does not depend on a gap construction. It concerns [Oveis Gharan–Rezaei, SDP 1 and Theorem 1.4, pp. 5–6](https://arxiv.org/pdf/1511.02786#page=5). Their loss involves $\exp(O(\Delta/\lambda))$ in addition to a squared logarithm. We replace that exponential by $\exp(O(\sqrt{\Delta/\lambda}))$ while retaining the size slack and squared logarithm.

## 1. Statement

Let $G=(V,E)$ be a simple unweighted graph on $n$ vertices with maximum degree $\Delta\ge1$. Put $s=\delta n$ with $2\le s\le n$, allowing real size thresholds in inequalities. Write $L_{ij}=(e_i-e_j)(e_i-e_j)^*$. Suppose given a positive $\lambda$, nonnegative edge weights $x$ not all zero, and symmetric nonnegative pair demands $y$ satisfying
$$
 \sum_{e\in E}x_e L_e\succeq\lambda\sum_{i<j}y_{ij} L_{ij},
 \qquad p_i:=\sum_j y_{ij}\ge z_i:=\max_{e\ni i} x_e,
 \qquad s\,y_{ij}\le p_i .
 \tag{1}
$$
Empty maxima are zero. Counting demand pairs twice in the matrix inequality only strengthens the hypothesis. Diagonal demands may be forbidden or allowed subject to the stated spread condition. Put $P=\sum_i p_i>0$. Since $p_i-y_{ii}\ge p_i/2$, comparison of diagonals in (1) shows that $p_i>0$ iff $z_i>0$ and $\lambda\le2\Delta$.

**Theorem.** For absolute constants $c,C>0$ one can return an induced vertex set $B$ with
$$
 |B|\ge\max(2,3s/8),\qquad
 \lambda_2(L_{G[B]})\ge
 \frac{c\lambda}{(1+\log(1/\delta))^2}
       \exp\big(-C\sqrt{\Delta/\lambda}\big).
 \tag{2}
$$
All Laplacians are positive and unnormalized on counting measure. The algorithm is deterministic and polynomial time in the graph and supplied rational feasible data, including bit complexity. It is a **rounding** algorithm: computing an exact optimum of an SDP is not required or asserted.

The proof partitions the logarithmic scale of $z_i$ by overlapping linear windows, so the energy lost to transitions is quadratic rather than linear in inverse window width. Within a window, a recursive cutting procedure either finds a large induced gap or builds a low-energy vector map that separates sufficiently many demands.

For a map $F$ to a finite-dimensional Euclidean space, let
$$
 \mathcal E_A(F)=\sum_{ij\in E,\ i,j\in A}\|F_i-F_j\|^2 .
$$
Each graph edge is counted once.

## 2. A bounded map from one induced set

For any node $A$ of size $m\ge\max(2,3s/4)$, the following procedure records candidate sets of size at least $\max(2,3s/8)$. Each recorded set $B$ comes with a number $\rho_B$ satisfying $\lambda_2(L_{G[B]})\le\rho_B\le 2\lambda_2(L_{G[B]})$. Write $\gamma_A$ for the largest number recorded at this node. We construct a vector map $G_i$ on $A$ with
$$
 \max_i \|G_i\|^2\le17/16,\qquad
 \sum_{i\in A}\|G_i-\bar G_A\|^2\ge m/10,\qquad
 \mathcal E_A(G)\le11\gamma_A m .
 \tag{3}
$$
If $m=2$, record that pair and its exact gap, and take coordinates $-1,1$. For $m\ge3$ start with loads $q_{i,0}=0$. At step $r$, use the active set $B=\{i\in A:q_{i,r-1}<1\}$. While $|B|\ge m/2$, take a nonzero zero-sum vector on $B$ of induced Rayleigh quotient $\rho_B$ as above, record it and its set, and rescale to maximum absolute entry $1/4$. Denote the entries by $f_{ir}$, extended by zero to $A$. Set $q_{i,r}=q_{i,r-1}+f_{ir}^2$. The final loads $q_i$ are at most $M=17/16$, their sum $Q$ is at least $m/2$, and at most $17m$ steps occur since the total increases by at least $1/16$ in each step. Use
$$
 F_i=(f_{ir})_r,\qquad G_i=((1-q_{i,r-1})_+ f_{ir})_r .
$$
We have $\sum_i F_i=0$, $\|G_i\|^2\le\|F_i\|^2=q_i$, and by left-endpoint sums
$$
 \langle G_i,F_i\rangle\ge\int_0^{q_i}(1-u)_+\,du\ge q_i/(2M).
$$
Thus Cauchy–Schwarz gives the variance lower bound $Q/(4M^2)\ge m/10$.

For any pair $i,j$ let $D_{ij}$ be the sum of $(f_{ir}-f_{jr})^2$ over steps when both were active. These steps form a common prefix. At the end of any part of this prefix their load difference is at most $2\sqrt M\sqrt{D_{ij}}$ by Cauchy–Schwarz. Up to the end of the prefix each tapered coordinate difference is bounded by
$$
 |f_{ir}-f_{jr}|+2\sqrt M\sqrt{D_{ij}}\,|f_{jr}|.
$$
If steps remain, relabel so that $i$ became inactive first. All its later coordinates vanish, and the taper for $j$ is thereafter at most the load difference at the end of the prefix. Thus the same bound holds on the tail with the first term omitted. Taking Euclidean norms gives $\|G_i-G_j\|^2\le(1+2M)^2D_{ij}<10D_{ij}$ when $D_{ij}>0$, and zero otherwise. Every pair is charged only while both vertices were active. Consequently $\mathcal E_A(G)\le10\gamma_A Q\le11\gamma_A m$. This is why large weights or degrees at deleted boundaries do not enter (3).

## 3. Balanced scalar cuts with controlled energies

There are fixed constants $b=10^{-7}$, $D=10^8$, $\eta=10^{-18}$ such that at each node of §2 one can compute a centered scalar $h=(h_i)_{i\in A}$ satisfying
$$
 |\{i:h_i\ge b\}|,\ |\{i:h_i\le-b\}|\ge\eta m,\qquad
 \mathcal E_A(h)\le D\gamma_A m .
 \tag{4}
$$

Take a four-wise independent uniform sign for each coordinate and project the centered $G_i-\bar G_A$ onto that sign vector. Let $V=\sum_i h_i^2$ and $U=\sum_i h_i^4$. By (3), $\mathbb EV\ge m/10$ and $\mathbb E\mathcal E_A(h)\le11\gamma_A m$. The fourth moment of a sign projection is at most three times the squared vector norm squared, by expansion; hence $\mathbb EU\le3(4M)^2m\le55m$, and $\mathbb EV^2\le55m^2$. The probability of $V\ge m/20$ is at least $1/22000$ by Cauchy–Schwarz applied to the contribution above that threshold. Markov shows that $U\le Dm$ and the required energy bound can be attained simultaneously with this event: the sum of failure probabilities for those last two bounds is at most $66/D<1/22000$ (if $\gamma_A=0$ the energy is zero).

For such a projection, interpolation between first and fourth absolute moments yields
$$
 \frac1m\sum_i|h_i|\ge (V/m)^{3/2}(U/m)^{-1/2}
                 \ge (1/20)^{3/2}/\sqrt D >10b .
$$
By centering, each sign contributes at least $5bm$ in absolute mass. Entries of absolute size less than $b$ contribute at most $bm$, and $V\le\sqrt D\,m$. Cauchy–Schwarz on each remaining side gives at least $b^2m/\sqrt D=\eta m$ entries there. This proves (4). A polynomial deterministic search for the projection is detailed in §7.

## 4. A local partition certificate for any prescribed vertex masses

Fix an initial set $A_0$ of size $m_0$ and arbitrary nonnegative vertex masses $a_i$ there. Put
$$
 J=10^{18}(1+\lceil\log_2(n/s)\rceil),\qquad r=b/(8J).
$$
We construct a partition into terminal cells of size **strictly less** than $3s/4$ and a map
$$
 \Phi_i=v_i e_{\mathrm{cell}(i)},\qquad 0\le v_i\le1,
$$
where different terminal cells use orthogonal unit vectors. If $\gamma$ is any bound on the recorded quotients in the recursion, then
$$
 \mathcal E_{A_0}(\Phi)\le C_0\gamma m_0 J^2,\qquad
 \sum_{i:\ v_i=1} a_i\ge\tfrac12\sum_{i\in A_0}a_i .
 \tag{5}
$$
An initial set already below the size cutoff is a single terminal cell with all $v_i=1$.

At any nonterminal node $A$, use (4). Cut at a threshold $\xi\in(-b,b)$ into the vertices with $h_i\le\xi$ and those with $h_i>\xi$. The two sizes are at most $(1-\eta)m$, so each path has at most $J$ cuts, since $n e^{-\eta J}<3s/4$. For this cut assign local margins
$$
 v_i^A=\min(1,|h_i-\xi|/r).
$$
Let $C_A(\xi)$ be the energy on $A$ of the local two-coordinate map $v_i^A e_{\mathrm{side}(i)}$. Let $B_A(\xi)$ be the total prescribed mass at vertices of local margin below one.

If $\xi$ is uniform, then $\mathbb EB_A\le(r/b)\sum_{i\in A}a_i$. Also for an edge with scalar difference $d=|h_i-h_j|$, on the same-side event the squared margin difference is at most $d^2/r^2$ and vanishes unless the threshold lies within $r$ of one endpoint, an event of probability at most $2r/b$. On separation the contribution is at most $2\min(1,d^2/r^2)$ and the separation probability is at most $d/(2b)$. The total expected contribution is at most $3d^2/(br)$. Thus one can choose a threshold with
$$
 B_A\le (4r/b)\sum_{i\in A}a_i,\qquad
 C_A\le \frac{12}{br}\mathcal E_A(h).
 \tag{6}
$$
A deterministic implementation is given below.

Recurse on the two parts until terminal. For each vertex take $v_i$ to be the minimum of one and its local margins at all cuts on its path. Since the nodes at any fixed depth are disjoint, the total mass ever losing margin is at most $4Jr/b=1/2$ times the initial mass. For two vertices that separate, the final squared distance is at most the sum of their two squared local margins at their first separation. For vertices with the same terminal cell, the squared difference of their minima is bounded by the sum of squared margin differences on their common path. Hence the final energy is at most $\sum_A C_A$. By (4), (6), disjointness by depth and $r=b/(8J)$, this sum is at most $96D b^{-2} \gamma m_0 J^2$. This proves (5).

## 5. Overlapping logarithmic windows

Restrict to vertices with $p_i>0$. All other vertices have zero incident $x$ and zero row demand. Let
$$
 W=\left\lceil100\sqrt{\Delta/\lambda}\right\rceil,\qquad
 h_i'=\lfloor\log_2 z_i\rfloor,\qquad
 \theta_{i,a}=\big(1-|h_i'-aW|/W\big)_+\quad(a\in\mathbb Z).
$$
Each vertex lies in at most two windows $A_a=\{i:\theta_{i,a}>0\}$ and is assigned to one with $\theta_{i,a}\ge1/2$ (break ties deterministically). Within any window the ratio of maximum to minimum $z_i$ is at most $2^{2W+1}$. Thus
$$
 \sum_{a:A_a\ne\varnothing} |A_a|\max_{i\in A_a} z_i
 \le 2^{2W+2}\sum_i z_i.
 \tag{7}
$$

The window transition energy is small:
$$
 \sum_{ij\in E}x_{ij}\sum_a(\theta_{i,a}-\theta_{j,a})^2
 \le \frac{12\Delta}{W^2}\sum_i z_i .
 \tag{8}
$$
Indeed for an edge of positive weight put $d=|h_i'-h_j'|$. The inner sum is at most $4d^2/W^2$, using at most four active indices and the Lipschitz tent. For $d\ge1$, $x_{ij}\le\min(z_i,z_j)\le2^{1-d}\max(z_i,z_j)$ and $d^2 2^{1-d}\le3$. Sum using $\sum_{ij\in E}\max(z_i,z_j)\le\Delta\sum_i z_i$. When $d=0$ the inner sum vanishes.

## 6. SDP contradiction and extraction

In each nonempty window run §4 with prescribed mass $p_i$ on vertices assigned to that window, zero on the rest. Let $\Phi^a$ be its local map, extended by zero off the window. Let $\gamma$ be the maximum quotient recorded anywhere, taking it to be zero if none are recorded. In the orthogonal direct sum of the window spaces set
$$
 X_i=(\theta_{i,a}\Phi_i^a)_a .
$$

By (5), vertices of total $p$-mass at least $P/2$ have margin one in their assigned windows. For such an $i$, its assigned component has norm at least $1/2$. Every vertex outside its terminal cell in this window (including vertices outside the window) has component zero or orthogonal to it. The cell has size less than $3s/4$, so (1) puts at least $p_i/4$ of this row's demand outside it. Consequently
$$
 \sum_{i<j}y_{ij}\|X_i-X_j\|^2\ge P/64.
 \tag{9}
$$
The factor includes division by two for unordered pairs.

In the reverse direction, for vectors of norms at most one and nonnegative scalars,
$$
 \|uF-vG\|^2\le 2(u-v)^2+2\min(u,v)^2\|F-G\|^2.
$$
Apply this in each window. The second term is charged only to induced edges internal to that window. By (5), (7) and (8),
$$
 \sum_{ij\in E}x_{ij}\|X_i-X_j\|^2
 \le \left(\frac{24\Delta}{W^2}
       +2 C_0 \gamma J^2\,2^{2W+2}\right)P .
 \tag{10}
$$
By (1) summed over coordinates the left side is at least $\lambda P/64$. As $24\Delta/W^2\le24\lambda/10000<\lambda/128$, this forces $\gamma\ge c_1\lambda\,2^{-2W}/J^2$ for an absolute $c_1>0$. In particular some set was recorded. Return one with maximum recorded quotient. Its actual gap is at least $\gamma/2$, and its size is at least the promised threshold by §2. Equations (7)–(10) give (2).

## 7. Deterministic polynomial implementation

For rational witnesses and a real threshold $s$, one may use the rational threshold $s'=\min(n,\min_{y_{ij}>0}p_i/y_{ij})$. It is at least $s$, preserves the spread constraints, and only improves the asserted size and logarithmic factor. Thus no precision issue for an externally specified real threshold is needed in the bit-time statement.

1. **Induced quotients.** In a disconnected induced graph use a rational centered contrast between components. On a connected set $B$ of size $m'$ the gap is between $1/(m')^2$ and $m'$, by a path from the minimum to the maximum of a unit centered vector and comparison with the complete graph. In a rational basis of the zero-sum subspace test positive semidefiniteness of $L_{G[B]}-\tau I$ by congruence, starting at $\tau=1/(2(m')^2)$ and doubling to the first failed test. Its rational negative witness has quotient below $\tau$, while the previous test gives $\tau\le2\lambda_2(L_{G[B]})$. To obtain a witness, eliminate positive diagonal pivots by completing squares, discard zero rows, and use any negative diagonal or zero diagonal with nonzero off-diagonal entry to find a one- or two-coordinate negative direction, then back substitute. Schur-complement minor ratios and linear solves have polynomial bit lengths after clearing denominators. Rescale by the largest absolute coordinate to the stated normalization. The loads involve only sums of squares of polynomially many such vectors computed on original induced graphs.
2. **Signs.** For $l$ coordinates choose a binary vector space of cardinality the smallest power of two exceeding $1+l+\binom l2+\binom l3$. Greedily choose $l$ vectors, each avoiding sums of at most three distinct previous ones, including the empty sum. Every at-most-four chosen vectors are linearly independent over $\mathbb F_2$. The signs given by the parity of inner products with one uniform seed thus have the required independence. Enumerate the polynomially many seeds and test the rational inequalities in §3.
3. **Thresholds.** Subdivide $(-b,b)$ at every internal breakpoint $h_i-r,h_i,h_i+r$. In each open subinterval the bad mass is constant and the energy is a convex quadratic (sum of squares of affine functions). Compute its rational mean there. The expectation estimates of §4, applied to the subintervals chosen with probability proportional to length, imply that some subinterval satisfies both inequalities (6) for its mass and mean energy by Markov and the union bound. Use its midpoint; convexity makes its energy at most the mean. This includes the zero-expectation cases, where every positive-length interval has zero mean for the corresponding quantity.
4. **Sizes.** Each cut creates two nonempty children. There are at most twice as many windows as vertices and only nonempty windows need be processed. Dyadic exponents, the ceiling of a square root and the window indices can all be computed by rational/integer comparisons in polynomial bit complexity; there is no loop of length $W$. The quantities $2^{2W}$ occur in the proof, not as integers required by the algorithm. All remaining sums, products, threshold comparisons and projections have polynomial bit length. This establishes the claimed complexity.

## 8. Comparison with lower bounds

The [companion cubic family](CUBIC-SDP.md) has $\Delta=3$, $s=2^k-1$, $\log(1/\delta)=\Theta(k^2)$, $\lambda_{\rm SDP}=\Theta(k^{-2})$ and actual optimum even at relaxed size $\Theta(2^{-k})$. With this companion the exponent $1/2$ of $\Delta/\lambda$ in (2) cannot be decreased to any smaller fixed power, even granting any fixed polynomial in $\log(1/\delta)$: such a loss would be $\exp(o(k))$ on the family. This concerns the exponent power in the SDP 1 rounding guarantee, not the best constant, not an unrestricted approximation lower bound, and not the pointwise optimal dependence on both parameters in every regime.
