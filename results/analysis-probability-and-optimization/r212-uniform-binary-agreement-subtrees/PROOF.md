# A computable growth exponent for agreement subtrees of independent uniform binary trees

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r212.md)

Proposed proof. The review is internal, not peer review or formal verification.

## R1. Model and statement

Take two independent uniform unrooted binary trees on the same $n$ distinct leaf labels. All internal vertices have degree three. The leaves are labeled, the internal vertices are not, and there is no planar order. Uniformity is on label-preserving isomorphism classes. Restrict a tree to chosen leaves by taking the minimal connecting subtree and suppressing vertices of degree two. Write $M_n$ for the maximum number of leaves in a common restriction, with the chosen set of labels and the induced labeled tree the same on both sides.

In the rooted model take two independent uniform rooted binary trees on the $n$ labels, with unordered children and no unary vertices. Root a restriction at the most recent common ancestor and suppress unary steps. Equivalently retain a distinguished external root leaf, not counted in the agreement size. Write $M_n^\circ$ for the analogous rooted optimum.

**Theorem.** There is a single computable exponent $\alpha$ such that, for $X_n=M_n$ or $M_n^\circ$ and $n\ge3$,
$$
 c\,n^\alpha(1+\log n)^{-q}\le E X_n\le C\,n^\alpha(1+\log n)^q,\qquad
 2/5<\beta\le\alpha<1/2,
$$
for positive absolute $c,C,q$. Here $\beta$ is [Khezeli's exponent, equation (1.4)](https://arxiv.org/pdf/2208.05148#page=6). Under the nested sampling coupling of §R2, with roots either retained or suppressed, almost surely both optima eventually lie between $n^\alpha$ times reciprocal and direct fixed powers of $\log n$. In particular,
$$
              E M_n^\circ=n^{\alpha+o(1)},\qquad
              E M_n=n^{\alpha+o(1)}. \tag{R1}
$$
All logarithms are natural. The proof gives a convergent procedure for bounding $\alpha$, not a practical numerical algorithm.

### Prior work and what is new

[Aldous, immediately after Open Problem 2](https://arxiv.org/pdf/2006.10545#page=4), raised the existence of a power exponent for the unrooted model. He returns to the question of a **limit exponent** in the [discussion before Conjecture 6](https://arxiv.org/pdf/2006.10545#page=20). This is the question addressed here.

The strict improvement over the square-root upper bound, **Open Problem 2 itself**, was already proved by [Budzinski and Sénizergues, Theorem 1](https://www.numdam.org/item/10.5802/jep.256.pdf#page=3) and [§5.2](https://www.numdam.org/item/10.5802/jep.256.pdf#page=32). [Khezeli, Theorems 1.1 and 3.1](https://arxiv.org/pdf/2208.05148#page=2) supplies the expected lower bounds for each exponent below $\beta$. These inherited bounds do not by themselves show convergence to one growth exponent. We do not give a sharper decimal value, constant-factor order, asymptotic equivalent or limiting distribution. Other tree laws, including Yule–Harding and shared-shape relabeling, are not covered.

### Proof strategy

Construct a hierarchy with mass on each clade whose finite leaf samples are uniform trees. Maximize the number of compatible pairs of clades subject to separate lower mass thresholds in the two trees. Substitution at a stopped frontier gives a supermultiplicative estimate for their expected optimum. A cut by the *product* of the two masses then transfers the exponent to sampled trees. To bound the loss by powers of the logarithm, we need a reverse estimate: a decomposition at the two heavy spines gives moment bounds, which control all possible crossings before any optimizing choices are made. We finally transfer the tails through rooting and approximate the mass optima using finite trees.

## R2. A mass hierarchy sampled by uniform binary trees

Here is a direct Poisson construction of the needed version of binary fragmentation. Begin with a unit mass. Along a continuing branch, called its **heavy spine**, put a Poisson point process of time and fraction $(s,u)$ of intensity
$$
ds\,\nu(du),\qquad \nu(du)=[u(1-u)]^{-3/2}\,du,\quad 0<u<1/2.
$$
At each atom detach fraction $u$ as a light branch and continue with fraction $1-u$. For initial mass $a$, the mass left at time $t$ is
$$
H_a(t)=a\prod_{s\le t}(1-u_s).
$$
The product is strictly positive on finite intervals since $\int u\,\nu(du)<\infty$; it tends to zero at infinity since jumps with $u\ge1/4$ have positive rate. The function is right-continuous with left limits. The detached masses $H_a(s-)u_s$ sum to $a$ by the pure-jump product formula (or truncation of the summable jumps). Give every detached branch an independent copy of the construction scaled to its mass. This is a countable construction: enumerate the atoms on each spine, for example by first partitioning time and fraction into countably many finite-intensity boxes, then ordering the finitely many atoms per box.

Mass corresponds to a nested interval hierarchy: keep the heavier part at the left of the current interval and detach the right-hand part at every jump. This also follows directly by taking the intervals with endpoints given by the pre- and post-jump masses. Use half-open intervals with a consistent endpoint convention; there is no lost mass. A uniform point, equivalently a sampled ray, makes independent Bernoulli choices with the prescribed fractions along each spine until first entering a light branch, and repeats independently inside that branch. More precisely at each spine use independent marks at its atoms, taking the first light choice with success probabilities $u_s$; this has the required post-split distribution even for infinite activity since $\int u\,d\nu<\infty$. Almost surely every sampled ray continues through infinitely many light branches, each reducing mass by at least a factor two.

**Sampling law.** Sample $n$ independent rays in a single hierarchy. The suppressed induced tree on the sample is a uniform rooted leaf-labeled binary tree. In fact for $n\ge2$ the first genuine split has, after a fair independent orientation of its children, probability proportional to
$$
\int_0^1 u^k(1-u)^{n-k}[u(1-u)]^{-3/2}\,du
 =\frac{\Gamma(k-1/2)\Gamma(n-k-1/2)}{\Gamma(n-1)}
$$
for each prescribed left subset of size $1\le k<n$. To see this, mark the atoms with the choices of the rays. The rate of a nontrivial split is positive and finite. The competing event that all $n$ choose the light child has finite rate and merely restarts the same experiment in a fresh subtree. At all other atoms the whole sample stays on the spine. Poisson thinning thus gives the stated proportions on the first nontrivial split, and both descendant trees are fresh conditional on the allocation, by independent increments and independence of light branches. The expression is proportional to $(2k-3)!!(2(n-k)-3)!!$, with $(-1)!!=1$, exactly the uniform binary-tree split count. Induction proves the claim. Two independent hierarchies and independently sampled label rays in each therefore give the required model. All sample sizes may use prefixes of the same sequence of i.i.d. pairs conditional on the hierarchies.

A **clade** is the descendants at a position on a spine, including pre-jump and post-jump positions, light-branch entrances and the root. We allow arbitrary cut positions along the spines. Clades are nested or disjoint, and the mass $m(v)$ of a position $v$ is the length of its interval. Its cost is $\ell(v)=-\log m(v)$. The orders we use are ancestor orders, not planar orders.

## R3. Compatible pairs and their exponent

Call a finite set of pairs $(v_i,w_i)$ compatible when the $v_i$ and $w_i$ each form an antichain of clades and the induced rooted trees on the pair identifiers agree (suppress unary vertices, ignore child ordering). Every compatible set stays compatible upon passing to a descendant in each clade. Independent compatible sets in the paired subtrees can likewise be substituted for the pairs, deleting empty blocks. For nonnegative budgets define
$$
 B(x,y)=\max\{\#\text{pairs compatible}:\ell(v_i)\le x,\ \ell(w_i)\le y\},\qquad
 R(t)=\sup_{x+y=t} E B(x,y).
$$
Set $B=0$ if a budget is negative. These optima are measurable: for any finite antichain of at least two clades we can enlarge each endpoint to the child just below its last branch point with the other endpoints, without changing its induced tree. These children all occur among countably many light-branch entrances or heavy post-jump positions. A singleton can use the root. Thus a countable search suffices, and $B(x,y)\le e^{\min(x,y)}$ by disjointness of mass.

Let $d_0=2(1+\log 2)$. The crucial inequality is
$$
R(s+t+d_0)\ \ge\ R(s) R(t). \tag{R2}
$$
For the first hierarchy with budget $x$, explore down to the first cuts with mass at most $\delta=e^{-x-1}$, stopping each heavy continuation at the first time its mass is at most $\delta$ and exploring recursively only light branches of mass greater than $\delta$. There are finitely many such spines: a light step loses at least half the mass, and at each light depth the entry masses sum to at most 1. The Poisson paths themselves may have infinitely many small jumps. Every endpoint eligible for budget $x$ is seen in this exploration. Below each such endpoint, following the heavier branch as far as the cutoff gives a frontier clade of mass at least $\delta/2$, including if the level is reached continuously. Retain the frontier clades of mass at least $\delta/2$. They are disjoint and finite in number. Their normalized descendant environments are conditionally independent fresh copies: at a stopped spine use the strong Markov property of its Poisson process, at an unexplored light branch use independence. This assertion follows recursively in the finite light depth of the exploration; no choice is made by inspecting the future of a retained clade.

Perform the analogous exploration at budget $y$ in the second hierarchy and choose an optimal compatible family at budgets $(x,y)$ using only the two explorations. For measurability one may use the first maximizing tuple of child positions in an enumeration by finite-intensity boxes of the **observed** jumps. Move each paired endpoint down its heavy continuation to a retained frontier clade. Conditional on the explorations, substitution of fresh compatible families with budgets $(x',y')$ multiplies the expected count by $E B(x',y')$. The extra cost is at most $1+\log2$ per coordinate in addition to the sums of budgets. Taking suprema with $x+y=s$, $x'+y'=t$ proves (R2).

It follows that
$$
\alpha=\sup_{u\ge0}\frac{\log R(u)}{u+d_0}
 =\lim_{t\to\infty}\frac{\log R(t)}{t},\qquad
 R(t)\le e^{\alpha(t+d_0)}. \tag{R3}
$$
Indeed, iterate (R2) at any fixed $u$ and use monotonicity between the resulting budget values. The upper bound and $\alpha\le1/2$ follow directly from the definition and the mass bound.

If $x+y=\log n$, each pair in a compatible optimum chosen from the hierarchies alone has single-label probability at least $1/n$. Taking one label per occupied pair yields
$$
E M_n^\circ\ge(1-e^{-1})R(\log n). \tag{R4}
$$

## R4. Dyadic segments and simultaneous crossings

Unlike trees whose splits have a finite clock rate, a heavy spine has infinitely many small splits even on a short interval. We bound their possible contribution to the sampled agreement.

Write $h=\log2$. A position of mass in $(2^{-j-1},2^{-j}]$ belongs to bin $j\ge0$. Inside any such bin all comparable positions lie on a **single heavy spine segment**: a light step always leaves the bin. Distinct segments of the same bin have disjoint clades at their entrances, so number at most $2^{j+1}$. On an individual spine the segment starts on entry into the spine if already in the bin, or at the first passage to mass at most $2^{-j}$ if still in the bin. It stops upon reaching mass at most $2^{-j-1}$. These rules apply also to pre- and post-jump positions, with a jump assigned by its pre-jump mass when listing the light branches it detaches. At an entrance the normalized future spine and its light subtrees are fresh by the same stopping argument as in §R3. These facts can also be used in sums over all segments: for each indexed spine use independence at its own entrance time, then sum the individual conditional estimates. There is no assertion of independence between nested segments at different bins.

For precision about bin boundaries: a jump with **pre-jump** mass equal to any fixed dyadic threshold occurs with probability zero. The paths are strictly decreasing because the intensity of all jumps is infinite in every time interval. The time set at which the left limit equals a fixed mass thus has Lebesgue measure zero. For jumps with fraction at least $1/q$, the Poisson compensation formula applied to this predictable test gives expected count zero. Take the countable union over integers $q$, bins and spines, conditioning on the initial mass for each spine.

For a segment in bin $j$ write $X=2^{-j}$ and let $a_i$ be the masses of its detached light branches in chronological order, interpreted as a countable ordered set, not necessarily a sequence with a first element. For each fixed $r>1/2$,
$$
Z_r=\sum_i(a_i/X)^r\quad\text{has a uniformly bounded positive exponential moment.} \tag{R5}
$$
Conditionally on entrance, the duration is bounded by the time of the third jump with $u\ge1/4$, since $(3/4)^3<1/2$. This latter time has an exponential tail. Up to any deterministic duration $l$, the sum of $u^r$ has exponential moment $\exp(l\int(e^{z u^r}-1)\nu(du))$ at $z>0$. The integral is finite and tends to zero as $z\downarrow0$. Split the random duration into intervals $[l,l+1)$ for integers $l\ge0$ and use Cauchy–Schwarz with the duration tail and the moment up to $l+1$, choosing $z$ small enough to sum the geometric bound. Since $a_i/X\le u_i$, (R5) follows.

For a finite compatible pairing, descend simultaneously in both trees according to its induced rooted tree. Between two successive induced branchings one can pass directly to the next pair of pre-jump positions by a single unary step. At a branching one pairs the two children on each side according to the induced rooted split. A terminal pair is reached by a unary step if needed. This is a finite recursion; incomparable positions in it are compatible, because they diverge at a common binary split. For a common labeled restriction one can choose terminal clade pairs containing the designated labels, beyond their last mutual splits and arbitrarily small in mass.

Stop this recursion at the first **crossings**, i.e. positions whose two costs add to more than a chosen $t\ge0$. We call the earlier positions coarse. If the pairing ends while coarse we call the position an early terminal. For fixed bins $j,k$, the coarse positions in that bin pair form disjoint chains in the recursion:
* Costs never decrease and a light child exits its bin. Thus at most one child can continue in the same bin pair, and returning to it later is impossible. The first positions of the chains are incomparable in the recursion. There are at most $B((j+1)h,(k+1)h)$ such chains.
* The final position of a chain accounts for at most two crossing children or one early terminal. Any earlier crossing child of that chain must be a **light-light pair**, because its sibling continues in both bins and must use both heavy children. These light-light crossing pairs are in the same chronological order on the two spine segments, and no light child is repeated on either side.

Take $t=\log n$ for the label sample and continue even singleton paths to a crossing, so there are no early terminals. We record a high-probability bound uniform over **all** choices made by the matching. For any fixed $D>0$, outside a set of probability $O_D(n^{-D})$, for every coarse bin pair and every chain in that bin pair the number of labels supplied by its crossing children is at most
$$
C_D(1+t)^3 \exp\big(0.3(t-(j+k)h)\big). \tag{R6}
$$

To prove this, first every clade pair of product mass below $1/n$ contains at most $C_D(1+t)$ paired labels on the stated event. Indeed enlarge to the pair of its own segment entrances in bins $l,m$. For $d=(l+m)h$ one has $d>t-2h$. There are at most $4e^d$ such entrance pairs for these bins and each has conditional binomial mean at most $ne^{-d}$. A union bound at integer threshold $q=\lceil C_D(1+t)\rceil$ uses
$$
\sum_{l,m:\,(l+m)h>t-2h}4e^{(l+m)h}
        (e n e^{-(l+m)h}/q)^q=O_D(n^{-D}),
$$
by summing the geometric tail with factor $l+m+1$ at each fixed sum. All label probabilities here are conditional on the two hierarchies.

Next use (R5) at $r=3/5$ and the deterministic segment count, so $Z_r\le C_D(1+t)$ simultaneously for all bins with $jh\le t$ in either tree with the same failure bound. For fixed coarse segments with respective upper masses $X=2^{-j}, Y=2^{-k}$ and light masses $a_i,b_l$, the probability of $q$ ordered occupied light-light cells, each with $a_i b_l<1/n$, is at most
$$
 \frac{\left(n^r\sum_i a_i^r\sum_l b_l^r\right)^q}{(q!)^2}.
$$
Indeed choose increasing tuples of distinct jumps on both spines. Occupancy of the specified disjoint cells has probability at most the product of $n a_i b_l$, by choosing distinct witness labels. Replace each factor by $(n a_i b_l)^r$, drop the threshold, and use the elementary symmetric sum bound on each ordered set. The calculation applies to countable sets by nonnegative summation. Taking $q=\lceil C'_D(1+t)(nXY)^{r/2}\rceil$ and $q!\ge(q/e)^q$, we can make this bound exponentially small in $1+t$ at any required fixed rate. This covers all pairs of coarse segments by a union bound, since $j h,k h\le t$. Multiplying the resulting count of cells by the preceding maximum label count per cell, and including the last position of the chain, proves (R6) with room in the logarithmic power.

## R5. Conclusion for the rooted expectation

By (R6) and the deterministic chain counts, using $M_n^\circ\le n$ on the failure event,
$$
E M_n^\circ\le O(1)+C(1+t)^3
 \sum_{j,k:\, (j+k)h\le t} e^{0.3(t-(j+k)h)}R((j+k+2)h). \tag{R7}
$$
It follows from (R3) that this is at most $C'(1+t)^5 e^{\max(\alpha,0.3)t}$. Khezeli's [Theorem 3.1](https://arxiv.org/pdf/2208.05148#page=10) gives a rooted lower bound of order $n^{\beta'}$ for each $\beta'<\beta$, where $\beta>2/5$ by the appendix below. Thus $\alpha\ge\beta>2/5$. On the other hand suppressing the root of a uniform rooted tree gives a uniform unrooted tree (each binary unrooted tree has the same number of edges at which to insert the root), and every rooted agreement is an unrooted agreement after suppression. The strict exponent in expectation for the latter model from Budzinski–Sénizergues, [§5.2](https://www.numdam.org/item/10.5802/jep.256.pdf#page=32), combined with (R3) and (R4), yields $\alpha<1/2$. Now (R3), (R4) and (R7) prove the rooted part of (R1). The unrooted transfer is in §Q3.

## Q1. Moment scale

Let $h=\log 2$, $\eta=2/5$, $\theta=3/10$. By §R5, $\alpha>\eta$. Fix $u_0$ with $R(u_0)>\exp(\eta(u_0+d_0))$ and put $C_R=\exp(\eta(u_0+d_0))$. Supermultiplication and monotonicity imply
$$
 S(t)=\sup_{0\le u\le t} e^{\eta(t-u)}R(u),\qquad
 R(t)\le S(t)\le C_R R(t),\qquad S(t-v)\le e^{-\eta v}S(t)\quad(0\le v\le t).
 \tag{Q1}
$$
Indeed, iterate (R2) in steps $u_0+d_0$ and use the bounded unused portion of a step.

We prove
$$
\boxed{\quad \|B(x,y)\|_p\le 2^{160000}p^{1200} S(x+y)\quad(p=1,2,\ldots).\quad} \tag{Q2}
$$
No effort is made to optimize exponents or constants.

For the root heavy spine of one hierarchy let $(a_i)$ denote the full list of light masses indexed by its jumps; let $(b_j)$ be the counterpart in the second hierarchy. The letters $i,j$ are ordered by jump time when order is used. We have
$$
\left\|\sum_i a_i^{2\theta}\right\|_p\le10^6 p,\qquad
 \left\|\sum_j b_j^{2\theta}\right\|_p\le10^6 p. \tag{Q3}
$$
Here and below the same segment estimates apply conditionally at a fresh entrance. For explicit constants in (R5), take $r=3/5$, $z=1/1000$. Then $\int u^r\nu(du)\le30$, $\int(e^{2zu^r}-1)\nu(du)\le0.12$, and the jump rate on $u\ge1/4$ is at least 2. The Cauchy–Schwarz bound for $E e^{z Z_r}$ in (R5) is at most
$$
\sum_{l\ge0}e^{0.06(l+1)-l}(1+2l)\le100
$$
using $\Pr(\mathrm{Poisson}(2l)\le2)=e^{-2l}(1+2l+2l^2)$. Thus $\|Z_r\|_p\le10^5p$. Sum over dyadic segments on the root spine with weights $2^{-jr}$ by Minkowski to obtain (Q3).

For a finite $T$ write
$$
H_p=\sup_{x+y\le T,\ x,y\ge0}
       E[B(x,y)^p]/S(x+y)^p.
$$
These numbers are finite by the mass bound and $H_1\le1$.

### Q1.1. The terminal groups

Take an optimal compatible family at budgets $(x,y)$ and discard pairs using an endpoint on either root heavy spine itself. At most two pairs are discarded, since endpoints in one tree are incomparable. The remaining pairs fall in the light subtrees. Call the sets of their identifiers in one light subtree of the first tree **rows** and the analogous sets for the second tree **columns**. Ignore empty sets and order rows and columns by the times at which they leave the respective spines.

Each row and each column is a cluster of the common rooted restriction. A cluster meeting two or more columns must consist of a full suffix of columns, since it is then rooted on the second heavy spine. The same holds with the roles reversed. Call a row meeting several columns a row star, and a column meeting several rows a column star.

* There is at most one row star and at most one column star, since two disjoint nonempty suffixes are impossible. A row star and a column star cannot intersect: the former contains every column it meets, whereas a column star is not contained in any one row.
* The remaining pieces after separating any stars are **regular**: a whole row is a whole column, with no row or column repeated.
* For a row star, all regular columns precede its column suffix. The dual statement holds for a column star. If both stars occur, every regular row also precedes the row star and every regular column precedes the column star. Indeed the column star is a suffix of rows disjoint from the row star. If some regular row came after the row star, the cluster of all rows strictly after the row star would contain this regular column and the column star, but omit the row star. This cannot be a suffix of columns, since the row star contains the last column. Interchange the coordinates for the other assertion.

Thus two terminal stars really are allowed. For example the ordered row partition $12|3|4$ and column partition $34|1|2$ are compatible. No arbitrary ordering claim about the regular pairs is needed.

### Q1.2. Small masses

Fix $p\ge100$, $\delta=p^{-100}$, $s=x+y$. Conditional on the two full root spines, a regular piece in row $i$, column $j$ has size at most the fresh rectangular optimum $B_{ij}$ with budgets $x+\log a_i,y+\log b_j$. In particular
$$
E[B_{ij}^p\mid\text{spines}]\le H_p S(s)^p(a_i b_j)^{p\eta}.
$$
This uses independent off-spine hierarchies, not conditioning on the piece being selected.

For the regular pieces with $\min(a_i,b_j)<\delta$, bound their total by
$$
 \sup_{\min(a_i,b_j)<\delta}\frac{B_{ij}}{(a_i b_j)^\theta}
 \left(\sum_i a_i^{2\theta}\right)^{1/2}
 \left(\sum_j b_j^{2\theta}\right)^{1/2}.
$$
This uses Cauchy–Schwarz and the nonrepetition of rows and columns. The conditional $p$th power of the supremum is bounded in expectation by
$$
H_p S(s)^p\,\delta^{p(\eta-\theta)-1},
$$
by summing over all such indices, since $a_i b_j<\delta$ and $\sum_{i,j}a_i b_j=1$. The unconditional norm of this small regular contribution is at most
$$
10^6 p\,\delta^{\eta-\theta-1/p} H_p^{1/p} S(s)
$$
by (Q3) and independence of the spines.

For a row star with $a_i<\delta$, bound its size by the optimum with this light subtree and the **whole** other hierarchy, and take the supremum over all such rows. Exposing only the first root spine gives norm at most $\delta^{\eta-1/p}H_p^{1/p}S(s)$. Treat the column star symmetrically. In total the small contributions have norm at most
$$
p^{-2} H_p^{1/p} S(s) \tag{Q4}
$$
for $p\ge100$.

### Q1.3. Mixed moments of large pieces

Each spine has at most $\delta^{-1}$ large jumps (light mass at least $\delta$). Number these in chronological order. The possible large piece indices are pairs of large jumps for a regular piece, or a single large jump for a star of either kind. There are at most $K=p^{202}$ index choices, since $\delta^{-2}+2\delta^{-1}\le K$. A nonexistent index contributes zero.

Let $L$ be the sum of the actual large pieces of the chosen family. The single-piece terms in the expansion of $E L^p/S(s)^p$ are bounded above by
$$
\omega_p H_p,\qquad \omega_p=2^{2-2p\eta}+2^{2-p\eta}.
$$
For regular terms sum $(a_i b_j)^{p\eta}$ over all pairs. For stars use the whole opposite tree and expose only the spine containing the specified large jump, as before. Use $\sum a_i=\sum b_j=1$ and $a_i,b_j\le1/2$.

For any fixed tuple of $l\ge2$ distinct indices with positive powers $p_1+\cdots+p_l=p$, its mixed contribution, before the multinomial factor and after division by $S(s)^p$, is at most $\prod_{\nu=1}^l H_{p_\nu}$. Here is the full independence justification. If the tuple cannot occur together, its product is zero. Otherwise, when bounding a product of the selected sizes we can discard the selection event after replacing each size by the indicated available optimum:

1. With only regular pieces, reveal both spines. The pairs of light subtrees are disjoint on each side and have independent environments.
2. With one row star among the powered indices and at least one regular piece, reveal the first spine and the second spine only through the last **specified regular** column jump. By §Q1.1 all endpoints of the row star in the second tree come from the heavy continuation after that jump. Enlarge its available region to this whole continuation. The light subtree of its row and this continuation are fresh and independent of all the specified regular subtree pairs. This also applies if a second star exists in the actual family but does not appear in the product. For a single column star use the symmetric exposure.
3. With both stars in the product, expose each spine through its respective star jump. Every specified regular jump precedes the corresponding star jump. The row star is bounded using its own light subtree and the second heavy continuation after the column star; the column star uses the first heavy continuation after the row star and its own light subtree. These two **different** pairs and all regular pairs have independent fresh environments.

The exposures ending at specified large jumps are stopping times, since the large-jump test uses the pre-jump mass and current fraction. If a stopping index is never reached the specified term is zero. On reaching the indices the fresh budgets can only be smaller than the original ones. Hence each factor has the claimed conditional bound, proving the mixed estimate without conditioning on a future optimizing decision.

Overcounting by all ordered tuples of indices therefore gives
$$
 \frac{E L^p}{S(s)^p}\le \omega_p H_p+
 \sum_{l=2}^p K^l\!\!\sum_{\substack{p_1+\cdots+p_l=p\\p_i\ge1}}
 \binom{p}{p_1,\ldots,p_l}\prod_i H_{p_i}. \tag{Q5}
$$
Denote the double sum by $D_p$.

### Q1.4. Closing the moment bound

Minkowski, including the two discarded pairs and (Q4), yields
$$
(1-p^{-2})H_p^{1/p}\le2+(\omega_p H_p+D_p)^{1/p}.
$$
If $H_p^{1/p}>4p^2$, then $\omega_p H_p+D_p\ge(1-1.5/p^2)^p H_p\ge 3H_p/4$ and $\omega_p<1/4$, so $H_p\le2D_p$.

For $p=100$ use interpolation $H_j\le H_p^{(j-1)/(p-1)}$. If $H_p\ge1$ this gives
$$
D_p\le p K^p p^p H_p^{(p-2)/(p-1)}.
$$
Thus $H_{100}^{1/100}\le 2^{160000}$ (in the nontrivial case raise $2pK^pp^p$ to the power $99/100$). Monotonicity of norms covers smaller $p$.

Inductively $H_p\le 2^{160000p}(p!)^{1200}$. For $p>100$ divide $D_p$ by this target and insert the bounds at lower moments. The ratio is at most
$$
\sum_{l=2}^p K^l\,p^{l-1}\,(p/e)^{-1199(l-1)} < 1/2.
$$
Indeed there are at most $p^{l-1}$ compositions, and the multinomial coefficient is at least $p!/(p-l+1)!\ge(p/e)^{l-1}$: the largest $l-1$ factors in $p!$ have geometric mean at least that of all factors. The last inequality uses $p/e\ge\sqrt p$ and $K^l\le p^{404(l-1)}$. This proves the induction in either case of the preceding dichotomy and establishes (Q2).

## Q2. A reverse inequality with polynomial losses in the budget

For $t,s\ge0$ we prove
$$
R(t+s)\le C_*(1+t)^{1204} R(t+2h)R(s+2h). \tag{Q6}
$$
An effective choice is $C_*=2^{10000000}(1+C_R)^5$; deliberately crude estimates for effectiveness are included below.

Fix rectangular budgets $x+y=t+s$ and cut the maximizing compatible family at first crossings of product budget $t$ as in §R4. Consider every possible pair of dyadic segments in bins $l,m$, with $d=(l+m)h$. If it contains a crossing contributing to the optimum then
$$
t-2h<d\le t+s,\qquad lh\le x,\quad mh\le y.
$$
An available upper bound $Z$ on all pairs below such a crossing is the rectangular optimum from the two segment **entrances**, with budgets $x-lh,y-mh$; in fact the true entrance costs are at least $lh,mh$. For each fixed pair of indexed spines with these entrance events, the two fresh environments are independent at their respective entrances. This is applicable individually in a sum over the pairs; it does not condition on selection as a crossing. Thus (Q2) gives the conditional bound
$$
\|Z\|_p\le 2^{160000}p^{1200} S(t+s-d).
$$
There are at most $4e^d$ such entrance pairs for these bins. Distinct selected crossings cannot reuse a segment pair: they are incomparable in each tree whereas points in a common segment are comparable.

For $p=\lceil 2(1+d)\rceil$ cap each available count at
$$
L_d=8\cdot 2^{160000} [3(1+d)]^{1200} S(t+s-d).
$$
The expected excess is bounded by $L_d 8^{-p}$ for each candidate conditional on entrance. Summing the excess over **all** candidates contributes at most $C S(s+2h)$ in expectation. Indeed, sum $4(l+m+1)e^d 8^{-2(1+d)}$ times $8\cdot2^{160000}[3(1+d)]^{1200}$ over the values $d=(l+m)h$, counted once for each sum $l+m$. The series converges and is bounded by $2^{200000}$, for instance by comparison with a constant times $\sum_{j\ge0}(1+j)^{1201}e^{-j}\le e^2\,1201!$ using integration over $[j+1,j+2]$.

By (Q1), for $d>t-2h$ the cap satisfies
$$
L_d\le 2^{200000}(1+t)^{1200} S(s+2h)e^{-\theta(d-t)}. \tag{Q7}
$$
For $d\ge t$ use $(1+d)/(1+t)\le1+d-t$ and $\sup_{z\ge0}(1+z)^{1200}e^{-(\eta-\theta)z}\le12001^{1200}$. For $d<t$ use monotonicity of $S$.

It remains to count capped contributions by the chains of §R4 at **coarse** bins $j,k$, with $b=(j+k)h\le t$, $X=2^{-j}$ and $Y=2^{-k}$. Apart from the common prefactor in (Q7), the last position of each chain contributes at most $2e^{2h\theta}$, including a possible early terminal. For the other crossings the light-light pairs have masses $a_i,b_l$ in their two coarse segments. Since their own crossing bins satisfy $e^{-d}\le4a_i b_l$, the remaining sum per chain is at most
$$
4^\theta e^{\theta(t-b)}\sum_{\rm matched}
 (a_i/X)^\theta (b_l/Y)^\theta
 \le 4^\theta e^{\theta(t-b)}
 \sqrt{\sum_i(a_i/X)^{2\theta}\sum_l(b_l/Y)^{2\theta}}.
$$
Let $W_t$ be the maximum of 1 and all the segment sums $Z_{2\theta}$ of (R5) for bins with $jh\le t$ in either tree. The deterministic bound of $8e^t$ on the number of such segments and the conditional exponential moment in §Q1 give $\|W_t\|_2\le10^7(1+t)$: take $p=\lceil t+2\rceil$ and bound the maximum by the sum of $p$th powers before taking the $p$th root.

There are at most $B((j+1)h,(k+1)h)$ coarse chains in that bin pair. By Cauchy–Schwarz and (Q2), their count times $W_t$ has expectation at most
$$
10^7(1+t)\,2^{161200}S(b+2h)
 \le 10^7(1+t)\,2^{161200}S(t+2h)e^{-\eta(t-b)}.
$$
Combine the estimates, using $\eta>\theta$ and at most $4(1+t)^2$ possible bin pairs. Together with the excess estimate and (Q1) this proves (Q6), uniformly in the initial rectangular split.

Iterate (Q6) with $u=t+2h>4h$ fixed. In terms of the other argument $v=s+2h$ this bounds $R(v+u-4h)$ by $C_*(1+u)^{1204}R(u)R(v)$ whenever $v\ge2h$. Letting the number of iterations tend to infinity gives the reverse bound
$$
 \frac{\log R(u)}{u+d_0}\le\alpha
 \le\frac{\log R(u)+\log C_*+1204\log(1+u)}{u-4h}\quad(u>4h). \tag{Q8}
$$
In particular $R(u)$ is within polynomial factors in $1+u$ of $e^{\alpha u}$.

## Q3. Transfer to rooted and unrooted samples

The previous bounds yield both tails needed for the unrooted comparison. Write $t=\log n$.

**Upper tails.** In (R6), for any fixed $D>0$, the bound holds simultaneously for all the sampled chains outside a set of probability $O_D(n^{-D})$. By (Q2) and Markov's inequality at $p=\lceil(D+3)(1+t)\rceil$, at a further cost $O_D(n^{-D})$ each coarse bin count $B((j+1)h,(k+1)h)$ is at most $C_D(1+t)^{1200} S((j+k+2)h)$. Here take a factor $e$ above the moment bound and sum over at most $4(1+t)^2$ bin pairs. Repeat the sum in (R7) using (Q1), (R3) and $\alpha>0.3$. This proves
$$
\Pr\big(M_n^\circ>C_D n^\alpha(1+\log n)^{1205}\big)=O_D(n^{-D}). \tag{Q9}
$$

For the unrooted model, fix in advance a label $i$. Deleting it and using the adjacent vertex as root gives a bijection from unrooted $n$-leaf trees to rooted $(n-1)$-leaf trees on the other labels. Thus the anchored optimum $M_{n-1}^{\circ,i}$ has precisely the law in (Q9) for each fixed $i$. In any nonempty common unrooted restriction, anchor at a label in that restriction. Deleting the anchor then gives a rooted agreement on the other chosen labels, as the root direction is determined by the path from the anchor. Hence
$$
M_n\le 1+\max_{i\le n} M_{n-1}^{\circ,i} .
$$
Taking a union bound costs one power of $n$ in failure probability, which can be absorbed by raising $D$ in (Q9). This step does not use independence of the anchors or assume the maximizing anchor was fixed in advance. The upper bounds in expectation follow by $M_n\le n$.

**Lower bounds.** Equations (R4) and (Q8) give the lower expectation bound for rooted samples. Suppressing the two roots gives the unrooted law and cannot decrease agreement.

For an almost sure lower bound construct independent trials as follows. In each hierarchy follow the root heavy spine to the first jump with $u\ge1/4$. Retain its two children, and repeat within both of them, using the same two-child addresses to pair the trial regions in the two trees. All descendant environments are fresh at each stage. The two retained relative masses $X_1,X_2$ have finite negative moment $E(X_1^{-z}+X_2^{-z})$ for some $z>0$. Indeed the waiting time is exponential with parameter $\lambda=\nu([1/4,1/2))$, independent of smaller jumps. The pre-jump remaining proportion $H$ satisfies
$$
E H^{-z}=\frac{\lambda}{\lambda-\int_0^{1/4}((1-u)^{-z}-1)\nu(du)}<\infty
$$
for $z$ small enough, and both children have at least $H/4$ of the initial mass.

Take $l=\lceil 2\log\log n\rceil$. For a sufficiently large absolute $C$ all $2^l$ retained clades in each tree have mass at least $e^{-Cl}$ outside an event of probability at most $2 e^{-3l}$, by summing negative moments over the $l$ levels. Take
$$
s=t-2Cl-\log(3t)
$$
and for large $n$ choose fixed budgets adding to $s$ for which $E B\ge R(s)/2$. By (Q2), (Q1) and the second-moment inequality, the chance of $B\ge R(s)/4$ in a fresh trial is bounded below by an absolute positive constant. The failure probability over all paired trials is at most $\exp(-c2^l)$ due to conditional independence. Choose the first success and a maximizing pairing by the environments alone. On the good mass event each cell has single-label probability at least $3t/n$, so the probability that any such cell is empty is at most $n^{-2}$, since cells are disjoint and number at most $n$.

These failure probabilities are summable along $n=2^m$. By (Q8) the resulting rooted lower bound $R(s)/4$ is at least $n^\alpha$ times a fixed inverse power of $\log n$. The rooted and root-suppressed agreement sizes are both nondecreasing in the nested label coupling. The dyadic bounds, including (Q9) and the anchoring union bound, therefore prove the almost sure claims.

## Q4. Effective approximation of the exponent

We detail effectiveness since the mass hierarchies have infinite branching activity. The following finite proxies suffice, without numerical simulation of an infinite Poisson process. For integer $m\ge1$ put $q=2^{m+6}$ and $N=q^8$. On two independent uniform rooted binary trees with $N$ leaves, give each clade its empirical mass (number of descendant leaves divided by $N$). Compute $B$ using these finite clades instead of the true clades and let $F_m$ be the maximum of the **expectations** of this empirical optimum over the $m+1$ budgets $(jh,(m-j)h)$, $0\le j\le m$. These are rational numbers given by finite enumeration, with all thresholds dyadic.

For $m\ge3$ one has
$$
R((m-3)h)-1/2\ \le\ F_m\ \le\ R((m+2)h)+1/2 .\tag{Q10}
$$
In the interval realization of §R2, generate the two empirical samples by independent uniform points. With failure probability at most $4q^{-5}$, each empirical distribution function differs from its mean by at most $1/q$ on a regular grid of mesh $1/q$ simultaneously in the two trees, by Chebyshev and a union bound over the grid. By monotonicity the difference elsewhere is at most $2/q$, so the error for every clade interval is at most $4/q$. Endpoints can be handled by the same bounds on both one-sided limits. This uniform control applies to adaptively selected clades as well.

On this event any clade satisfying a true mass threshold at least $2^{-m}$ satisfies the empirical threshold with one additional bin of slack, and conversely. An antichain of eligible true clades maps to disjoint nonempty empirical clades, preserving its induced tree; conversely each nonempty clade in the finite sample hierarchy has a representative in the true hierarchy. Disjoint nonempty empirical clades have incomparable representatives. Thus a true optimum at budget sum $(m-3)h$ is feasible for some empirical budget pair in the definition of $F_m$, by rounding each cost budget upward to a multiple of $h$ and adding $h$ to both. The rounded pair is fixed by the original budgets, not by the realization. In the other direction any fixed empirical budget pair gives a true feasible optimum after adding $h$ to each budget. On the failure event bound the relevant original optima by $2^m$, giving (Q10).

One can therefore find an effective $u_0$ for (Q1): search for $m$ with $F_m-1/2>\exp(\eta((m+2)h+d_0))$ and use $u_0=(m+2)h$. This search terminates by (R3), (Q10) and $\alpha>\eta$; strict inequalities can be searched in parallel with increasing rational precision. This determines an upper bound on $C_R$ and hence on $C_*$. Finally bound $\alpha$ below by (Q8) at $u=(m+2)h$ using $F_m-1/2$ in place of $R(u)$, and above at $u=(m-3)h$ using $F_m+1/2$ for $m>7$. The two bounds converge to the same value by (Q8) and (Q10). This is a finite approximation procedure, not a practical complexity bound.

## Appendix. An analytic check of the threshold used in the proof

We use [Khezeli, Theorem 3.1](https://arxiv.org/pdf/2208.05148#page=10) in its exact form: for every $\beta'<\beta$ his rooted algorithm has expected agreement at least $c_{\beta'}n^{\beta'}$. His [rooted model](https://arxiv.org/pdf/2208.05148#page=6) uses a distinguished external leaf excluded from the size, equivalent to retaining a root here. The constant $\beta$ is the positive exponent in [his (1.4)](https://arxiv.org/pdf/2208.05148#page=6), with positive ratio of the two coefficients. For the proof here it suffices to know $\beta>2/5$. The following check avoids reliance on the simulation reported after that equation.

Use [the laws in Khezeli, §1.2 and Lemmas 2.4, 2.6](https://arxiv.org/pdf/2208.05148#page=5). On $x+y+z=1$ with positive coordinates, the unsorted vector $U$ has density proportional to $x^{-3/2}y^{-3/2}z^{-1/2}$ in $dx\,dy$ with all coordinates at most $1/2$; sort its first two coordinates increasingly to get $(U_1,U_2,U_3)$. The vector $V$ has density proportional to $x^{-1/2}y^{-1/2}z^{-3/2}$ with only $x,y\le1/2$. Write $A(s)=E V_1^s=E V_2^s$, $B(s)=E U_3^s$, $D(s)=E V_3^s$. Equation (1.4) says
$$
 [1-(E U_1^\beta)^2-(E U_2^\beta)^2]\,[1-2 A(\beta)^2]
       =B(\beta)^2 D(\beta)^2,
$$
with both bracketed factors positive.

Before sorting, either of the first two coordinates of $U$ has the same marginal as $V_1$:
$$
 f(w)=\frac1{\pi\sqrt w(1-w)\sqrt{1-2w}},\qquad 0<w<1/2.
$$
Indeed at $x=w$, integrate in $y$ from $1/2-w$ to $1/2$ for $U$, or from zero to $1/2$ for $V$. Substitution $y=(1-w)\sin^2 v$ gives $4\pi f(w)$ and $2\pi f(w)$ respectively before normalization. Substituting $2w=\sin^2 v$ and then $\tan v$ verifies $\int f=1$. At $z=w$ the same integration for $U$ gives density $2w f(w)/(1-w)$. For $V$ it gives density $w^{-3/2}I(w)/(2\pi)$ on $(0,1)$, where
$$
 I(w)=
 \begin{cases}
 \pi-4\arctan\sqrt{1-2w},&0<w<1/2,\\
 \pi,&1/2\le w<1 .
 \end{cases}
$$
Thus $I'(w)=2/((1-w)\sqrt{1-2w})$ on the first interval. Integrating by parts, for $0<s<1/2$ we get
$$
 D(s)=\frac{\pi-2\pi A(s)}{2\pi(s-1/2)}
     =\frac{2A(s)-1}{1-2s}.
$$
The boundary term at zero vanishes since $I(w)=O(w)$.

At $s=2/5$ abbreviate the three moments by $A,B,D$. Substituting $x=2w$ and using $x^{-1/10}\ge1-(\log x)/10$ gives
$$
 A=\frac{2^{-9/10}}{\pi}\int_0^1\frac{x^{-1/10}}{(1-x/2)\sqrt{1-x}}\,dx
 \ \ge\ 2^{-9/10}\left(1+\frac{4(1-\log2)}{10\pi}\right)>0.5565 .
$$
Here $\int_0^1 dx/((1-x/2)\sqrt{1-x})=\pi$ and $\int_0^1(-\log x)\,dx/\sqrt{1-x}=4(1-\log2)$ by $u=\sqrt{1-x}$. Also
$$
 B\ge 2^{1/10}B(1/2)=2^{1/10}\frac{2}{\pi}>0.68,\qquad D>0.565 ,
$$
using $U_3\le1/2$ and integrating its density with $u=\sqrt{1-2w}$. The displayed strict bounds use only $2^{1/10}>1.0717$, $\pi<22/7$ and $\log2<0.694$.

If $\beta\le2/5$, the sum $E U_1^\beta+E U_2^\beta=2A(\beta)$ is at least $2A$, so both positive bracketed factors are at most $1-2A^2$. Monotonicity gives $B(\beta)D(\beta)\ge BD$. This would imply $2A^2+BD\le1$, whereas $2(0.5565)^2+0.68\cdot0.565>1$. Hence $\beta>2/5$.

## Reproducibility

No computation is needed to establish the theorem. Section Q4 describes how to enclose the exponent to arbitrary precision by finite enumeration; the proof does not assume the outcome of any such enumeration.

## Reviewed companion from the December campaign

Full cold proof and exact certificate replay PASS. Marked-leaf weight 0.7m changes one-mark split domain, preserves independent uniform child shapes by size-dependent centroid bijection; two-mark unchanged Khezeli. Exact count and boundary tails give power-rate offspring matrix; sub/super Perron tests first moments, second moment and independent fixed-depth descendants yield lower tightness, and larger unmarked backbone gives polynomial lower tail. Checked rationalized one-dimensional integral formulae and ran embedded 65,536-cell exact BigInt interval cert: dx≥528296854/10^12, dy≥315035624/10^12, both positive. Thus β>0.45 for algorithm and incumbent optimal α≥β. Khezeli 2024 prior β≈.4464, Budzinski–Sénizergues upper separate; targeted search found no stronger exact same lower result. See [aldous-khezeli-weighted-centroid-agreement-exponent](supporting/aldous-khezeli-weighted-centroid-agreement-exponent.md).
