# Prime-power colorful partitions by splitting a color into digit packets

**Proposed extension of [project P1](../../projects/colorful-convex-partitions/README.md).** This gives a sufficient criterion for [Holmsen–Kynčl–Valculescu, Conjecture 3](https://arxiv.org/abs/1602.02264) for every prime power. It lies between the [prime theorem](../../projects/colorful-convex-partitions/02-prime-groups.md) and the [whole-color criterion](../../projects/colorful-convex-partitions/U8-prime-power-ray-packing.md). It does not settle all profiles at prime powers.

## Statement

Let $n=p^a$ for a prime $p$, $a\ge1$. Take $nk$ points in general position in $\mathbb R^d$, $k\ge d\ge2$, with color counts $c_i$. A group must have $k$ points meeting at least $d$ colors. Suppose exactly $d-r$ classes have $c_i\ge n$ (heavy), with $2\le r\le d$. The remaining light classes have total stock $S\ge rn$.

**Theorem.** For the light colors choose real numbers $h_i\ge1$ and put $b_i=\lceil c_i/h_i\rceil-1$, omitting empty colors. Suppose

1. the sum of the largest $r-1$ values $h_i-1$ is at most $S/n-r$, and
2. for every $0\le j<a$,
   $$
   \sum_{i\text{ light}}\left\lfloor b_i/p^j\right\rfloor
      \le r(p^{a-j}-1). \tag{1}
   $$

Then the points admit $n$ such groups whose convex hulls are pairwise disjoint.

There is also a version with slack. Replace condition 1 by the two requirements

$$
h_i\ge H=1+\frac{S/n-r}{r-1},\qquad
\sum_{i\text{ light}}(\lceil c_i/H\rceil-1)(h_i-H)<1. \tag{2}
$$

The conclusion is unchanged.

At $a=1$, the arithmetic lemma of the prime theorem supplies condition 1 and (1). For $a>1$, splitting into unit clones can be obstructed in characteristic $p$, as shown in [P1, note 19](../../projects/colorful-convex-partitions/19-characteristic-barrier.md). The point of the proof below is that a column can still be split into packets of sizes given by its base-$p$ digits.

## Examples

In dimension three let $k\ge4$, with one heavy color of size $n(k-2)$ and three light colors of total $2n$. Take $h_i=1$.

* At $n=27$, counts $(21,18,15)$ have caps $(20,17,14)$. The three left sides of (1) are $51,15,4$ against bounds $52,16,4$.
* For every odd $p$ and $a\ge3$, take $(n-p,n-p,2p)$. The cap sum is $2n-3$. At $j=1$ the left side is $2(n/p-2)+1$. For $2\le j<a$ it is $2(n/p^j-1)$ since $2p-1<p^2$.

In both examples every pair of whole caps has sum above $n-1$, so assigning unbroken colors to two rays fails. At $H=1$ a positive cap reduction costs at least one in (2), since decreasing $b=c-1>0$ requires $h\ge c/(c-1)$. Thus the [signed two-witness criterion](../../projects/colorful-convex-partitions/08-signed-witness-criterion.md) with its stated relaxation also does not give these examples directly. The criterion here still fails at $(6,5,5)$ for $n=8$, since $j=2$ would require $3\le2$.

## 1. Packing and splitting

Write each $b_i$ as a sum of powers of $p$ with multiplicities the corresponding base-$p$ digits. Call the summands packets. Condition (1) is equivalent to being able to pack these packets into $r$ bins of capacity $n-1$. Indeed the number of units of size $p^j$ in packets of size at least $p^j$ is precisely the left side of (1). Necessity follows. For sufficiency process sizes in decreasing order. At size $p^j$ each bin initially has $\lfloor(n-1)/p^j\rfloor$ slots, and all previous packets consume an integral number of these slots. The inequality gives enough remaining slots to insert all packets at this size.

Consider the simplicial complex $K$ on pairs (row, light color), with $n$ rows. A face uses at most $r-1$ pairs per row and at most $b_i$ per column $i$. Form $K'$ by replacing each column by its packets, each allowed as many rows as the packet size. Keep the row bound. There is a simplicial projection $\pi:K'\to K$ forgetting the packet. Even if two packets of one color appear in the same row of a face of $K'$, their images just coincide. The symmetric group on rows acts on both complexes.

**Chain splitting.** The projection has an equivariant chain right inverse over $\mathbb F_p$. To construct it, fix one color with cap $b$ and packet sizes $d_1,\ldots,d_s$. There are

$$
D=\binom{b}{d_1,\ldots,d_s}
$$

assignments of $b$ distinguishable positions to packets with these multiplicities. This number is a unit modulo $p$. Indeed the exponent of $p$ in $D$ is the sum over $j\ge1$ of $\lfloor b/p^j\rfloor-\sum_l\lfloor d_l/p^j\rfloor$, which vanishes termwise by the digit expansion.

For any face of $K$ using $k_i\le b$ rows of this color, adjoin $b-k_i$ distinguishable dummy positions. Average over those $D$ assignments, with weight $D^{-1}$ in $\mathbb F_p$, and retain only the packet labels of the actual rows. A cap of zero contributes no rows. The resulting formal distribution on lifts is independent of the names of the dummies, symmetric in the actual rows, and compatible with deletion of a row: a deleted row becomes one more dummy. Products of these weights over columns define a linear map $L$ on oriented simplicial chains by transporting the order of the vertices to each lifted simplex. Deletion compatibility gives $\partial L=L\partial$. Symmetry gives equivariance, and $\pi_*L=1$ since the weights sum to one. In particular we never divide by a falling factorial attached to a proper subface, which can vanish modulo $p$.

## 2. Passing an Euler-class obstruction through the splitting

Use a Sylow $p$-subgroup $P\subseteq S_n$ and write $W$ for the reduced real permutation representation. Write $e\in H^{n-1}(BP;\mathbb F_p)$ for its Euler class, meaning the top Stiefel–Whitney class at $p=2$. For odd $p$ the sign character is trivial on $P$.

For a $P$-space $Y$ write $Y_P=EP\times_P Y$. The pullback of $e^{d-1}$ to the configuration space quotient $F(\mathbb R^d,n)/P$ is nonzero. Here $F$ denotes ordered, pairwise distinct sites. For clarity, this uses the actual obstruction class calculation in [Blagojević–Ziegler, arXiv:1202.5504, Lemmas 4.1 and 4.2](https://arxiv.org/abs/1202.5504). On their free equivariant cellular model the primary obstruction to the sphere section of $W^{\oplus(d-1)}$ is represented by value one on top cells with orientation character $\mathrm{sgn}^{d-1}$. This obstruction is the Euler class of the associated sum bundle. The coboundary formula in Lemma 4.2 has coefficients $\binom nj$ for $0<j<n$, all divisible by $p$. The same cellular formula holds modulo $p$ by lifting cochains on orbit representatives, so the mod-$p$ Euler class on the $S_n$ quotient is nonzero with its orientation coefficients. Pullback to the $P$ quotient is injective by transfer, since $[S_n:P]$ is prime to $p$, and the coefficients become untwisted. The case $n=d=2$ can alternatively be read directly from the first Stiefel–Whitney class of the antipodal double cover of a circle.

We claim $e^{r-1}$ pulls back to zero on $K_P$. First, on $K'$ label each packet by the bin to which it was assigned. Use rays $u_1,\ldots,u_r\in\mathbb R^{r-1}$ having only the relation $\sum u_i=0$ up to scalar. Send a vertex in row $j$ and bin $t$ to $(e_j-\mathbf1/n)\otimes u_t$ in $W\otimes\mathbb R^{r-1}$ and extend affinely. This is equivariant. A zero would mean that all row sums of weighted rays coincide. Each row has an unused ray, so its nonnegative coefficient vector has minimum zero. Two such vectors giving the same ray sum are identical by the unique relation. The total barycentric weight is one, so some bin must occur in every row, exceeding its total packet capacity $n-1$. Hence the map avoids zero, proving the vanishing on $K'_P$.

The row action on $K$ need not be free. Nonetheless $\pi_P^*:H^*(K_P;\mathbb F_p)\to H^*(K'_P;\mathbb F_p)$ is injective. To see this use a free cellular model for $EP$. The cellular chain complexes of the two Borel constructions are computed by taking diagonal coinvariants of $C_*(EP)\otimes C_*(K)$ and $C_*(EP)\otimes C_*(K')$ with the total differential. Indeed the product cells upstairs have free orbits due to the first factor, even when permutations reverse simplex orientations in the second factor. The projection on these chains has right inverse induced by $1\otimes L$. Dualizing gives the claimed injection. Naturality now gives the vanishing on $K_P$.

## 3. Application to the points

We include the argument to specify where the new obstruction enters. Use the smoothing and site-indexed power diagram of the [prime proof](../../projects/colorful-convex-partitions/02-prime-groups.md), based on [Karasev–Hubard–Aronov, Section 2](https://arxiv.org/abs/1306.2741). Replace each point by a small uniform unit-mass ball, add a small positive Gaussian background and equipartition the total mass among the sites. For color $i$ and cell $j$ denote its continuously varying mass by $x_{ji}$, excluding the background.

Test the heavy-color deviations from $c_i/n$ in $W^{\oplus(d-r)}$, together with the light markers

$$
(x_{ji}-h_i)_+
\left(r-\sum_{i'\text{ light}}\min(x_{ji'},1)\right)_+ .
$$

At most $r-1$ markers are positive per row, and at most $b_i$ per column by strict exceedance. Where the markers are nonzero, normalization by their sum gives an equivariant map into $K$. Where the heavy test is nonzero it gives a nowhere-zero section of the corresponding bundle. If there is no simultaneous zero, the two open sets cover configuration space. On their quotients by $P$, respectively $e^{r-1}$ and $e^{d-r}$ vanish, using the Borel result and the fact the site action is free. Relative cup product contradicts the nonvanishing of $e^{d-1}$. If the heavy test is absent only the marker set is needed.

At a limiting zero as the ball radii and background vanish, each cell has light mass $S/n$ and at least one unit of each heavy color. If its capped light mass is below $r$, all its light masses are at most $h_i$, with only $r-1$ or fewer exceeding one. Condition 1 then forces capped mass at least $r$, a contradiction. Under (2), the shortfall is at most the sum in that cell of the light excesses over $H$, since $(r-1)(H-1)=S/n-r$. In deficient cells every light mass is at most $h_i$, and color $i$ can exceed $H$ in at most $\lceil c_i/H\rceil-1$ cells. Thus total shortfall is strictly below one.

Finally use the [integral rounding argument of P1](../../projects/colorful-convex-partitions/README.md#two-common-elementary-steps). Each original point supplies one unit to its eligible cells, those with positive limiting allocation. In a cell, each color may send one unit through the witness lane of capacity $d$ and any excess through the filler lane of capacity $k-d$. The limiting allocation gives a fractional flow of value above $nk-1$, hence integrality gives all $nk$ units and fills each witness lane. Passing to limiting pairwise separating planes of the power cells is legitimate by compactness, since each cell has positively eligible points bounding the offsets on both sides. A point with positive allocation is on the corresponding closed side. An intersection of two assigned hulls would force a common convex combination on the separator using disjoint subsets of its at most $d$ affinely independent input points, impossible.

## 4. Sharpness for equivariant local packet lifts

For clarity, (1) is exact for the following restricted proof strategy. Give each light color $i$ its own packets of specified capacities, each packet assigned permanently to a bin, and keep the total assigned capacity in each bin at most $n-1$. Require a formal distribution equivariant under a Sylow $p$-subgroup of row permutations of mass one over admissible packet labels whenever up to $b_i$ rows of that color are used. Distributions are over $\mathbb F_p$ and compatible with deletion. Section 1 proves sufficiency.

For necessity, fix a color $i$ and partition a set of $b_i$ rows into blocks of the sizes specified by its base-$p$ digits. The permutation cycling every block separately in one disjoint cycle and fixing unused rows has $p$-power order. By Sylow conjugacy, after relabeling these blocks we may assume that this permutation belongs to the prescribed Sylow subgroup. It preserves the set of $b_i$ rows. The distribution for that set is therefore constant on orbits of the resulting cyclic group. Each orbit of size greater than one contributes zero total weight modulo $p$. As the total is one, some labeling is fixed. It sends every block intact to one packet, and thus to one bin. Repeating for all colors, the packet capacities bound the total routed to each bin, so the digit packing is possible. By Section 1 this is exactly (1).

This necessity uses color-local lifting with fixed packet capacities and bin labels. It does not preclude more general equivariant maps or geometric partitions when (1) fails.

## 5. A stronger condition using the total mass of a color

Choose integers $1\le x_i\le c_i$ such that $b_i=x_i-1$ satisfy (1). Choose real baselines $g_i\ge1$ such that the largest $r-1$ values of $g_i-1$ sum to at most $S/n-r$. **It suffices that**
$$
\sum_i (c_i-x_i g_i)_+<1. \tag{3}
$$

Use thresholds $h_i=c_i/x_i$ in Section 3, giving exactly the chosen caps. At the limiting zero, a deficient cell has shortfall bounded by the sum of its positive light excesses over the baselines. Indeed fewer than $r$ light masses exceed one there, so their excess above one accounted for by the baselines is at most $S/n-r$. If $t$ deficient cells exceed baseline $g_i$ in color $i$, their total excess in that color is at most both $t(h_i-g_i)$ and $c_i-tg_i$. For $t\le x_i$ the first bound is at most $(c_i-x_i g_i)_+$, and for $t\ge x_i$ the second is at most this quantity. Now apply the same integral rounding argument.

For the original condition 1 take $x_i=\lceil c_i/h_i\rceil$ and $g_i=h_i$. For (2) take the same integers and $g_i=H$. In the latter case a positive cost implies $x_i<c_i/H$, so $x_i\le\lceil c_i/H\rceil-1$ and the cost is at most $x_i(h_i-H)$. Thus (3) includes both tests.

For fixed baselines the integer choices are easy to optimize. Start with $x_i=\lceil c_i/g_i\rceil$, the cheapest choice with smallest cap at zero cost. Only one decrement can be useful, since a second would cost at least one in total. For $a_i=x_i-1>0$, decrementing $x_i$ costs $c_i-a_i g_i$ and reduces the left side of (1) by one exactly at levels $j\le\nu_p(a_i)$. Process the levels from largest to smallest. At each level take the cheapest remaining eligible decrements until the required bound holds, reporting failure if there are too few. This minimizes cost by exchange. At any step another solution extending the current choices must use some eligible decrement if that level is still violated. Replacing it by the cheapest eligible choice preserves all lower levels, and the previous choices already suffice for all higher levels.

**Strict improvement.** Let $n=2q$ be a power of two with $q\ge32$, $d=4$, $k=5$, one heavy class of size $2n-3$, and five light stocks
$$
(15,q+2,q+2,2q-8,2q-8).
$$
Their sum is $3n+3$, with $r=3$. Take $x_i=c_i$ except $x_2=q$, and $g_i=1$ except $g_2=1+3/(2q)$. The cost in (3) is $1/2$. The caps are $(14,q-1,q+1,2q-9,2q-9)$. The sum is $6q-4$, and for each power of two $2\le t\le q$ the inequality at $p^j=t$ reduces to $\lfloor14/t\rfloor+2\le2\lceil9/t\rceil$, which holds for $t=2,4,8$ and all $t\ge16$.

In the original tests the level $p^j=q$ requires at least one of the four largest stocks to have cap below $q$. This requires a threshold of at least $1+2/q$, exceeding the maximum $1+3/(2q)$ in condition 1. In (2), $H=1+3/(4q)$ and this alone costs at least $q(5/(4q))>1$. Thus neither original test accepts these stocks as given.
