# An exponent for agreement of independent uniform binary trees: the rooted argument

## 1. Statement

Let $M_n^\circ$ be the maximum size of a common rooted restriction of two independent uniform rooted binary trees having the same $n$ distinct leaf labels, unordered children and no unary vertices. The restriction takes the minimal subtree connecting the chosen leaves, rooted at their most recent common ancestor and suppressing unary steps. One can equivalently keep a distinguished external root leaf. We prove that
$$ E M_n^\circ=n^{\alpha+o(1)}, \qquad 0.4464<\alpha<1/2, \tag{1}$$
with a variational description of $\alpha$. The separate quantitative argument addresses the unrooted model, polylogarithmic losses and effectiveness.

This concerns the **existence** of a power exponent. [Aldous, *On the Largest Common Subtree of Random Leaf-Labeled Binary Trees*, immediately after Open Problem 2](https://arxiv.org/pdf/2006.10545#page=4), raises this issue for the unrooted model. The named Open Problem 2 itself, asking for some strict upper exponent below $1/2$, was already settled by [Budzinski and Sénizergues](https://www.numdam.org/item/10.5802/jep.256.pdf), Theorem 1 and §5.2. The numerical separation in (1) uses their result and [Khezeli's lower bound](https://arxiv.org/pdf/2208.05148#page=10), Theorem 3.1, rather than purporting to improve either numerical endpoint.

## 2. A mass hierarchy sampled by uniform binary trees

Here is a direct Poisson construction of the needed version of binary fragmentation. Begin with a unit mass. Along a continuing branch, called its **heavy spine**, put a Poisson point process of time and fraction $(s,u)$ of intensity
$$ ds\,\nu(du),\qquad \nu(du)=[u(1-u)]^{-3/2}\,du,\quad 0<u<1/2.$$
At each atom detach fraction $u$ as a light branch and continue with fraction $1-u$. For initial mass $a$, the mass left at time $t$ is
$$ H_a(t)=a\prod_{s\le t}(1-u_s).$$
The product is strictly positive on finite intervals since $\int u\,\nu(du)<\infty$; it tends to zero at infinity since jumps with $u\ge1/4$ have positive rate. The function is right-continuous with left limits. The detached masses $H_a(s-)u_s$ sum to $a$ by the pure-jump product formula (or truncation of the summable jumps). Give every detached branch an independent copy of the construction scaled to its mass. This is a countable construction: enumerate the atoms on each spine, for example by first partitioning time and fraction into countably many finite-intensity boxes, then ordering the finitely many atoms per box.

Mass corresponds to a nested interval hierarchy: keep the heavier part at the left of the current interval and detach the right-hand part at every jump. This also follows directly by taking the intervals with endpoints given by the pre- and post-jump masses. There is no lost mass. A uniform point, equivalently a sampled ray, makes independent Bernoulli choices with the prescribed fractions along each spine until first entering a light branch, and repeats independently inside that branch. More precisely at each spine use independent marks at its atoms, taking the first light choice with success probabilities $u_s$; this has the required post-split distribution even for infinite activity since $\int u\,d\nu<\infty$. Almost surely every sampled ray continues through infinitely many light branches, each reducing mass by at least a factor two.

**Sampling law.** Sample $n$ independent rays in a single hierarchy. The suppressed induced tree on the sample is a uniform rooted leaf-labeled binary tree. In fact for $n\ge2$ the first genuine split has, after a fair independent orientation of its children, probability proportional to
$$ \int_0^1 u^k(1-u)^{n-k}[u(1-u)]^{-3/2}\,du
 =\frac{\Gamma(k-1/2)\Gamma(n-k-1/2)}{\Gamma(n-1)}$$
for each prescribed left subset of size $1\le k<n$. To see this, mark the atoms with the choices of the rays. The rate of a nontrivial split is positive and finite. The competing event that all $n$ choose the light child has finite rate and merely restarts the same experiment in a fresh subtree. At all other atoms the whole sample stays on the spine. Poisson thinning thus gives the stated proportions on the first nontrivial split, and both descendant trees are fresh conditional on the allocation, by independent increments and independence of light branches. The expression is proportional to $(2k-3)!!(2(n-k)-3)!!$, with $(-1)!!=1$, exactly the uniform binary-tree split count. Induction proves the claim. Two independent hierarchies and independently sampled label rays in each therefore give the required model. All sample sizes may use prefixes of the same sequence of i.i.d. pairs conditional on the hierarchies.

A **clade** is the descendants at a position on a spine, including pre-jump and post-jump positions, light-branch entrances and the root. We allow arbitrary cut positions along the spines. Clades are nested or disjoint, and the mass $m(v)$ of a position $v$ is the length of its interval. Its cost is $\ell(v)=-\log m(v)$. The orders we use are ancestor orders, not planar orders.

## 3. Compatible pairs and their exponent

Call a finite set of pairs $(v_i,w_i)$ compatible when the $v_i$ and $w_i$ each form an antichain of clades and the induced rooted trees on the pair identifiers agree (suppress unary vertices, ignore child ordering). Every compatible set stays compatible upon passing to a descendant in each clade. Independent compatible sets in the paired subtrees can likewise be substituted for the pairs, deleting empty blocks. For nonnegative budgets define
$$
 B(x,y)=\max\{\#\text{pairs compatible}:\ell(v_i)\le x,\ \ell(w_i)\le y\},\qquad
 R(t)=\sup_{x+y=t} E B(x,y).
$$
Set $B=0$ if a budget is negative. These optima are measurable: for any finite antichain of at least two clades we can enlarge each endpoint to the child just below its last branch point with the other endpoints, without changing its induced tree. These children all occur among countably many light-branch entrances or heavy post-jump positions. A singleton can use the root. Thus a countable search suffices, and $B(x,y)\le e^{\min(x,y)}$ by disjointness of mass.

Let $d_0=2(1+\log 2)$. The crucial inequality is
$$ R(s+t+d_0)\ \ge\ R(s) R(t). \tag{2}$$
For the first hierarchy with budget $x$, explore down to the first cuts with mass at most $\delta=e^{-x-1}$, stopping each heavy continuation at the first time its mass is at most $\delta$ and exploring recursively only light branches of mass greater than $\delta$. There are finitely many such spines: a light step loses at least half the mass, and at each light depth the entry masses sum to at most 1. The Poisson paths themselves may have infinitely many small jumps. Every endpoint eligible for budget $x$ is seen in this exploration. Below each such endpoint, following the heavier branch as far as the cutoff gives a frontier clade of mass at least $\delta/2$, including if the level is reached continuously. Retain the frontier clades of mass at least $\delta/2$. They are disjoint and finite in number. Their normalized descendant environments are conditionally independent fresh copies: at a stopped spine use the strong Markov property of its Poisson process, at an unexplored light branch use independence. This assertion follows recursively in the finite light depth of the exploration; no choice is made by inspecting the future of a retained clade.

Perform the analogous exploration at budget $y$ in the second hierarchy and choose an optimal compatible family at budgets $(x,y)$ using only the two explorations. For measurability one may use the first maximizing tuple of child positions in an enumeration by finite-intensity boxes of the **observed** jumps. Move each paired endpoint down its heavy continuation to a retained frontier clade. Conditional on the explorations, substitution of fresh compatible families with budgets $(x',y')$ multiplies the expected count by $E B(x',y')$. The extra cost is at most $1+\log2$ per coordinate in addition to the sums of budgets. Taking suprema with $x+y=s$, $x'+y'=t$ proves (2).

It follows that
$$ \alpha=\sup_{u\ge0}\frac{\log R(u)}{u+d_0}
 =\lim_{t\to\infty}\frac{\log R(t)}{t},\qquad
 R(t)\le e^{\alpha(t+d_0)}. \tag{3}$$
Indeed, iterate (2) at any fixed $u$ and use monotonicity between the resulting budget values. The upper bound and $\alpha\le1/2$ follow directly from the definition and the mass bound.

If $x+y=\log n$, each pair in a compatible optimum chosen from the hierarchies alone has single-label probability at least $1/n$. Taking one label per occupied pair yields
$$ E M_n^\circ\ge(1-e^{-1})R(\log n). \tag{4}$$

## 4. Dyadic segments and simultaneous crossings

Unlike trees whose splits have a finite clock rate, a heavy spine has infinitely many small splits even on a short interval. We bound their possible contribution to the sampled agreement.

Write $h=\log2$. A position of mass in $(2^{-j-1},2^{-j}]$ belongs to bin $j\ge0$. Inside any such bin all comparable positions lie on a **single heavy spine segment**: a light step always leaves the bin. Distinct segments of the same bin have disjoint clades at their entrances, so number at most $2^{j+1}$. On an individual spine the segment starts on entry into the spine if already in the bin, or at the first passage to mass at most $2^{-j}$ if still in the bin. It stops upon reaching mass at most $2^{-j-1}$. These rules apply also to pre- and post-jump positions, with a jump assigned by its pre-jump mass when listing the light branches it detaches. At an entrance the normalized future spine and its light subtrees are fresh by the same stopping argument as in §3. These facts can also be used in sums over all segments: for each indexed spine use independence at its own entrance time, then sum the individual conditional estimates. There is no assertion of independence between nested segments at different bins.

For a segment in bin $j$ write $X=2^{-j}$ and let $a_i$ be the masses of its detached light branches in chronological order, interpreted as a countable ordered set, not necessarily a sequence with a first element. For each fixed $r>1/2$,
$$ Z_r=\sum_i(a_i/X)^r\quad\text{has a uniformly bounded positive exponential moment.} \tag{5}$$
Conditionally on entrance, the duration is bounded by the time of the third jump with $u\ge1/4$, since $(3/4)^3<1/2$. This latter time has an exponential tail. Up to any deterministic duration $l$, the sum of $u^r$ has exponential moment $\exp(l\int(e^{z u^r}-1)\nu(du))$ at $z>0$. The integral is finite and tends to zero as $z\downarrow0$. Split the random duration into intervals $[l,l+1)$ for integers $l\ge0$ and use Cauchy–Schwarz with the duration tail and the moment up to $l+1$, choosing $z$ small enough to sum the geometric bound. Since $a_i/X\le u_i$, (5) follows.

For a finite compatible pairing, descend simultaneously in both trees according to its induced rooted tree. Between two successive induced branchings one can pass directly to the next pair of pre-jump positions by a single unary step. At a branching one pairs the two children on each side according to the induced rooted split. A terminal pair is reached by a unary step if needed. This is a finite recursion; incomparable positions in it are compatible, because they diverge at a common binary split. For a common labeled restriction one can choose terminal clade pairs containing the designated labels, beyond their last mutual splits and arbitrarily small in mass.

Stop this recursion at the first **crossings**, i.e. positions whose two costs add to more than a chosen $t\ge0$. We call the earlier positions coarse. If the pairing ends while coarse we call the position an early terminal. For fixed bins $j,k$, the coarse positions in that bin pair form disjoint chains in the recursion:
* Costs never decrease and a light child exits its bin. Thus at most one child can continue in the same bin pair, and returning to it later is impossible. The first positions of the chains are incomparable in the recursion. There are at most $B((j+1)h,(k+1)h)$ such chains.
* The final position of a chain accounts for at most two crossing children or one early terminal. Any earlier crossing child of that chain must be a **light-light pair**, because its sibling continues in both bins and must use both heavy children. These light-light crossing pairs are in the same chronological order on the two spine segments, and no light child is repeated on either side.

Take $t=\log n$ for the label sample and continue even singleton paths to a crossing, so there are no early terminals. We record a high-probability bound uniform over **all** choices made by the matching. For any fixed $D>0$, outside a set of probability $O_D(n^{-D})$, for every coarse bin pair and every chain in that bin pair the number of labels supplied by its crossing children is at most
$$ C_D(1+t)^3 \exp\big(0.3(t-(j+k)h)\big). \tag{6}$$

To prove this, first every clade pair of product mass below $1/n$ contains at most $C_D(1+t)$ paired labels on the stated event. Indeed enlarge to the pair of its own segment entrances in bins $l,m$. For $d=(l+m)h$ one has $d>t-2h$. There are at most $4e^d$ such entrance pairs for these bins and each has conditional binomial mean at most $ne^{-d}$. A union bound at integer threshold $q=\lceil C_D(1+t)\rceil$ uses
$$ \sum_{l,m:\,(l+m)h>t-2h}4e^{(l+m)h}
        (e n e^{-(l+m)h}/q)^q=O_D(n^{-D}),$$
by summing the geometric tail with factor $l+m+1$ at each fixed sum. All label probabilities here are conditional on the two hierarchies.

Next use (5) at $r=3/5$ and the deterministic segment count, so $Z_r\le C_D(1+t)$ simultaneously for all bins with $jh\le t$ in either tree with the same failure bound. For fixed coarse segments with respective upper masses $X=2^{-j}, Y=2^{-k}$ and light masses $a_i,b_l$, the probability of $q$ ordered occupied light-light cells, each with $a_i b_l<1/n$, is at most
$$
 \frac{\left(n^r\sum_i a_i^r\sum_l b_l^r\right)^q}{(q!)^2}.
$$
Indeed choose increasing tuples of distinct jumps on both spines. Occupancy of the specified disjoint cells has probability at most the product of $n a_i b_l$, by choosing distinct witness labels. Replace each factor by $(n a_i b_l)^r$, drop the threshold, and use the elementary symmetric sum bound on each ordered set. The calculation applies to countable sets by nonnegative summation. Taking $q=\lceil C'_D(1+t)(nXY)^{r/2}\rceil$ and $q!\ge(q/e)^q$, we can make this bound exponentially small in $1+t$ at any required fixed rate. This covers all pairs of coarse segments by a union bound, since $j h,k h\le t$. Multiplying the resulting count of cells by the preceding maximum label count per cell, and including the last position of the chain, proves (6) with room in the logarithmic power.

## 5. Conclusion for the rooted expectation

By (6) and the deterministic chain counts, using $M_n^\circ\le n$ on the failure event,
$$ E M_n^\circ\le O(1)+C(1+t)^3
 \sum_{j,k:\, (j+k)h\le t} e^{0.3(t-(j+k)h)}R((j+k+2)h). \tag{7}$$
It follows from (3) that this is at most $C'(1+t)^5 e^{\max(\alpha,0.3)t}$. Khezeli's [Theorem 3.1](https://arxiv.org/pdf/2208.05148#page=10) gives a rooted lower bound of order $n^{\beta'}$ for each $\beta'<\beta$, for a $\beta>0.4464$. Thus $\alpha\ge\beta>0.4464$. On the other hand suppressing the root of a uniform rooted tree gives a uniform unrooted tree (each binary unrooted tree has the same number of edges at which to insert the root), and every rooted agreement is an unrooted agreement after suppression. The strict exponent in expectation for the latter model from Budzinski–Sénizergues, [§5.2](https://www.numdam.org/item/10.5802/jep.256.pdf#page=32), combined with (3) and (4), yields $\alpha<1/2$. Now (3), (4) and (7) prove (1).
