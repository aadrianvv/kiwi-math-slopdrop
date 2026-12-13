# Quantitative exponent bounds for uniform labeled binary agreement trees

This extends the companion rooted argument. Its notation and numbered references are prefixed by R below. The constructions here concern uniform labeled binary trees, not the Yule–Harding distribution.

**Theorem.** For two independent uniform unrooted binary trees on $n$ common leaf labels let $M_n$ be the maximum size of a common labeled restriction. The same computable $\alpha$ in (R3) governs both $M_n$ and the rooted optimum $M_n^\circ$. There are positive absolute $C,c,q$ such that
$$ c\,n^\alpha(1+\log n)^{-q}\le E M_n,\ E M_n^\circ
 \le C\, n^\alpha(1+\log n)^q. $$
In the coupled sampling construction of §R2 with roots retained or suppressed, almost surely both optima lie between $n^\alpha$ times reciprocal and direct fixed powers of $\log n$ eventually. In particular this establishes the existence of the exponent raised by Aldous immediately **after** Open Problem 2, not a new solution of the already solved Open Problem 2. It does not identify a constant-factor order or give a sharper decimal value.

The idea is to control the moments of compatible rectangular packings using a decomposition into light-branch pairs and at most two terminal groups. Then one can cut at a product threshold with only polynomial loss in its logarithmic budget, and transfer through arbitrary root anchoring.

## 1. Moment scale

Let $h=\log 2$, $\eta=2/5$, $\theta=3/10$. By (R1)–(R4), $\alpha>\eta$. Fix $u_0$ with $R(u_0)>\exp(\eta(u_0+d_0))$ and put $C_R=\exp(\eta(u_0+d_0))$. Supermultiplication and monotonicity imply
$$
 S(t)=\sup_{0\le u\le t} e^{\eta(t-u)}R(u),\qquad
 R(t)\le S(t)\le C_R R(t),\qquad S(t-v)\le e^{-\eta v}S(t)\quad(0\le v\le t).
 \tag{Q1}
$$
Indeed, iterate (R2) in steps $u_0+d_0$ and use the bounded unused portion of a step.

We prove
$$ \boxed{\quad \|B(x,y)\|_p\le 2^{160000}p^{1200} S(x+y)\quad(p=1,2,\ldots).\quad} \tag{Q2}$$
No effort is made to optimize exponents or constants.

For the root heavy spine of one hierarchy let $(a_i)$ denote the full list of light masses indexed by its jumps; let $(b_j)$ be the counterpart in the second hierarchy. The letters $i,j$ are ordered by jump time when order is used. We have
$$ \left\|\sum_i a_i^{2\theta}\right\|_p\le10^6 p,\qquad
 \left\|\sum_j b_j^{2\theta}\right\|_p\le10^6 p. \tag{Q3}$$
Here and below the same segment estimates apply conditionally at a fresh entrance. For explicit constants in (R5), take $r=3/5$, $z=1/1000$. Then $\int u^r\nu(du)\le30$, $\int(e^{2zu^r}-1)\nu(du)\le0.12$, and the jump rate on $u\ge1/4$ is at least 2. The Cauchy–Schwarz bound for $E e^{z Z_r}$ in (R5) is at most
$$ \sum_{l\ge0}e^{0.06(l+1)-l}(1+2l)\le100 $$
using $\Pr(\mathrm{Poisson}(2l)\le2)=e^{-2l}(1+2l+2l^2)$. Thus $\|Z_r\|_p\le10^5p$. Sum over dyadic segments on the root spine with weights $2^{-jr}$ by Minkowski to obtain (Q3).

For a finite $T$ write
$$ H_p=\sup_{x+y\le T,\ x,y\ge0}
       E[B(x,y)^p]/S(x+y)^p.$$
These numbers are finite by the mass bound and $H_1\le1$.

### 1.1. The terminal groups

Take an optimal compatible family at budgets $(x,y)$ and discard pairs using an endpoint on either root heavy spine itself. At most two pairs are discarded, since endpoints in one tree are incomparable. The remaining pairs fall in the light subtrees. Call the sets of their identifiers in one light subtree of the first tree **rows** and the analogous sets for the second tree **columns**. Ignore empty sets and order rows and columns by the times at which they leave the respective spines.

Each row and each column is a cluster of the common rooted restriction. A cluster meeting two or more columns must consist of a full suffix of columns, since it is then rooted on the second heavy spine. The same holds with the roles reversed. Call a row meeting several columns a row star, and a column meeting several rows a column star.

* There is at most one row star and at most one column star, since two disjoint nonempty suffixes are impossible. A row star and a column star cannot intersect: the former contains every column it meets, whereas a column star is not contained in any one row.
* The remaining pieces after separating any stars are **regular**: a whole row is a whole column, with no row or column repeated.
* For a row star, all regular columns precede its column suffix. The dual statement holds for a column star. If both stars occur, every regular row also precedes the row star and every regular column precedes the column star. Indeed the column star is a suffix of rows disjoint from the row star. If some regular row came after the row star, the cluster of all rows strictly after the row star would contain this regular column and the column star, but omit the row star. This cannot be a suffix of columns, since the row star contains the last column. Interchange the coordinates for the other assertion.

Thus two terminal stars really are allowed. For example the ordered row partition $12|3|4$ and column partition $34|1|2$ are compatible. No arbitrary ordering claim about the regular pairs is needed.

### 1.2. Small masses

Fix $p\ge100$, $\delta=p^{-100}$, $s=x+y$. Conditional on the two full root spines, a regular piece in row $i$, column $j$ has size at most the fresh rectangular optimum $B_{ij}$ with budgets $x+\log a_i,y+\log b_j$. In particular
$$ E[B_{ij}^p\mid\text{spines}]\le H_p S(s)^p(a_i b_j)^{p\eta}. $$
This uses independent off-spine hierarchies, not conditioning on the piece being selected.

For the regular pieces with $\min(a_i,b_j)<\delta$, bound their total by
$$
 \sup_{\min(a_i,b_j)<\delta}\frac{B_{ij}}{(a_i b_j)^\theta}
 \left(\sum_i a_i^{2\theta}\right)^{1/2}
 \left(\sum_j b_j^{2\theta}\right)^{1/2}.
$$
This uses Cauchy–Schwarz and the nonrepetition of rows and columns. The conditional $p$th power of the supremum is bounded in expectation by
$$ H_p S(s)^p\,\delta^{p(\eta-\theta)-1},$$
by summing over all such indices, since $a_i b_j<\delta$ and $\sum_{i,j}a_i b_j=1$. The unconditional norm of this small regular contribution is at most
$$ 10^6 p\,\delta^{\eta-\theta-1/p} H_p^{1/p} S(s)$$
by (Q3) and independence of the spines.

For a row star with $a_i<\delta$, bound its size by the optimum with this light subtree and the **whole** other hierarchy, and take the supremum over all such rows. Exposing only the first root spine gives norm at most $\delta^{\eta-1/p}H_p^{1/p}S(s)$. Treat the column star symmetrically. In total the small contributions have norm at most
$$ p^{-2} H_p^{1/p} S(s) \tag{Q4}$$
for $p\ge100$.

### 1.3. Mixed moments of large pieces

Each spine has at most $\delta^{-1}$ large jumps (light mass at least $\delta$). Number these in chronological order. The possible large piece indices are pairs of large jumps for a regular piece, or a single large jump for a star of either kind. There are at most $K=p^{202}$ index choices, since $\delta^{-2}+2\delta^{-1}\le K$. A nonexistent index contributes zero.

Let $L$ be the sum of the actual large pieces of the chosen family. The single-piece terms in the expansion of $E L^p/S(s)^p$ are bounded above by
$$ \omega_p H_p,\qquad \omega_p=2^{2-2p\eta}+2^{2-p\eta}. $$
For regular terms sum $(a_i b_j)^{p\eta}$ over all pairs. For stars use the whole opposite tree and expose only the spine containing the specified large jump, as before. Use $\sum a_i=\sum b_j=1$ and $a_i,b_j\le1/2$.

For any fixed tuple of $l\ge2$ distinct indices with positive powers $p_1+\cdots+p_l=p$, its mixed contribution, before the multinomial factor and after division by $S(s)^p$, is at most $\prod_{\nu=1}^l H_{p_\nu}$. Here is the full independence justification. If the tuple cannot occur together, its product is zero. Otherwise, when bounding a product of the selected sizes we can discard the selection event after replacing each size by the indicated available optimum:

1. With only regular pieces, reveal both spines. The pairs of light subtrees are disjoint on each side and have independent environments.
2. With one row star among the powered indices and at least one regular piece, reveal the first spine and the second spine only through the last **specified regular** column jump. By §1.1 all endpoints of the row star in the second tree come from the heavy continuation after that jump. Enlarge its available region to this whole continuation. The light subtree of its row and this continuation are fresh and independent of all the specified regular subtree pairs. This also applies if a second star exists in the actual family but does not appear in the product. For a single column star use the symmetric exposure.
3. With both stars in the product, expose each spine through its respective star jump. Every specified regular jump precedes the corresponding star jump. The row star is bounded using its own light subtree and the second heavy continuation after the column star; the column star uses the first heavy continuation after the row star and its own light subtree. These two **different** pairs and all regular pairs have independent fresh environments.

The exposures ending at specified large jumps are stopping times, since the large-jump test uses the pre-jump mass and current fraction. If a stopping index is never reached the specified term is zero. On reaching the indices the fresh budgets can only be smaller than the original ones. Hence each factor has the claimed conditional bound, proving the mixed estimate without conditioning on a future optimizing decision.

Overcounting by all ordered tuples of indices therefore gives
$$
 \frac{E L^p}{S(s)^p}\le \omega_p H_p+
 \sum_{l=2}^p K^l\!\!\sum_{\substack{p_1+\cdots+p_l=p\\p_i\ge1}}
 \binom{p}{p_1,\ldots,p_l}\prod_i H_{p_i}. \tag{Q5}
$$
Denote the double sum by $D_p$.

### 1.4. Closing the moment bound

Minkowski, including the two discarded pairs and (Q4), yields
$$ (1-p^{-2})H_p^{1/p}\le2+(\omega_p H_p+D_p)^{1/p}.$$
If $H_p^{1/p}>4p^2$, then $\omega_p H_p+D_p\ge(1-1.5/p^2)^p H_p\ge 3H_p/4$ and $\omega_p<1/4$, so $H_p\le2D_p$.

For $p=100$ use interpolation $H_j\le H_p^{(j-1)/(p-1)}$. If $H_p\ge1$ this gives
$$ D_p\le p K^p p^p H_p^{(p-2)/(p-1)}.$$
Thus $H_{100}^{1/100}\le 2^{160000}$ (in the nontrivial case raise $2pK^pp^p$ to the power $99/100$). Monotonicity of norms covers smaller $p$.

Inductively $H_p\le 2^{160000p}(p!)^{1200}$. For $p>100$ divide $D_p$ by this target and insert the bounds at lower moments. The ratio is at most
$$ \sum_{l=2}^p K^l\,p^{l-1}\,(p/e)^{-1199(l-1)} < 1/2. $$
Indeed there are at most $p^{l-1}$ compositions, and the multinomial coefficient is at least $p!/(p-l+1)!\ge(p/e)^{l-1}$: the largest $l-1$ factors in $p!$ have geometric mean at least that of all factors. The last inequality uses $p/e\ge\sqrt p$ and $K^l\le p^{404(l-1)}$. This proves the induction in either case of the preceding dichotomy and establishes (Q2).

## 2. A reverse inequality with polynomial losses in the budget

For $t,s\ge0$ we prove
$$ R(t+s)\le C_*(1+t)^{1204} R(t+2h)R(s+2h). \tag{Q6}$$
An effective choice is $C_*=2^{10000000}(1+C_R)^5$; deliberately crude estimates for effectiveness are included below.

Fix rectangular budgets $x+y=t+s$ and cut the maximizing compatible family at first crossings of product budget $t$ as in §R4. Consider every possible pair of dyadic segments in bins $l,m$, with $d=(l+m)h$. If it contains a crossing contributing to the optimum then
$$ t-2h<d\le t+s,\qquad lh\le x,\quad mh\le y.$$
An available upper bound $Z$ on all pairs below such a crossing is the rectangular optimum from the two segment **entrances**, with budgets $x-lh,y-mh$; in fact the true entrance costs are at least $lh,mh$. For each fixed pair of indexed spines with these entrance events, the two fresh environments are independent at their respective entrances. This is applicable individually in a sum over the pairs; it does not condition on selection as a crossing. Thus (Q2) gives the conditional bound
$$ \|Z\|_p\le 2^{160000}p^{1200} S(t+s-d). $$
There are at most $4e^d$ such entrance pairs for these bins. Distinct selected crossings cannot reuse a segment pair: they are incomparable in each tree whereas points in a common segment are comparable.

For $p=\lceil 2(1+d)\rceil$ cap each available count at
$$ L_d=8\cdot 2^{160000} [3(1+d)]^{1200} S(t+s-d).$$
The expected excess is bounded by $L_d 8^{-p}$ for each candidate conditional on entrance. Summing the excess over **all** candidates contributes at most $C S(s+2h)$ in expectation. Indeed, sum $4(l+m+1)e^d 8^{-2(1+d)}$ times $8\cdot2^{160000}[3(1+d)]^{1200}$ over the values $d=(l+m)h$, counted once for each sum $l+m$. The series converges and is bounded by $2^{200000}$, for instance by comparison with a constant times $\sum_{j\ge0}(1+j)^{1201}e^{-j}\le e^2\,1201!$ using integration over $[j+1,j+2]$.

By (Q1), for $d>t-2h$ the cap satisfies
$$ L_d\le 2^{200000}(1+t)^{1200} S(s+2h)e^{-\theta(d-t)}. \tag{Q7}$$
For $d\ge t$ use $(1+d)/(1+t)\le1+d-t$ and $\sup_{z\ge0}(1+z)^{1200}e^{-(\eta-\theta)z}\le12001^{1200}$. For $d<t$ use monotonicity of $S$.

It remains to count capped contributions by the chains of §R4 at **coarse** bins $j,k$, with $b=(j+k)h\le t$, $X=2^{-j}$ and $Y=2^{-k}$. Apart from the common prefactor in (Q7), the last position of each chain contributes at most $2e^{2h\theta}$, including a possible early terminal. For the other crossings the light-light pairs have masses $a_i,b_l$ in their two coarse segments. Since their own crossing bins satisfy $e^{-d}\le4a_i b_l$, the remaining sum per chain is at most
$$ 4^\theta e^{\theta(t-b)}\sum_{\rm matched}
 (a_i/X)^\theta (b_l/Y)^\theta
 \le 4^\theta e^{\theta(t-b)}
 \sqrt{\sum_i(a_i/X)^{2\theta}\sum_l(b_l/Y)^{2\theta}}.$$
Let $W_t$ be the maximum of 1 and all the segment sums $Z_{2\theta}$ of (R5) for bins with $jh\le t$ in either tree. The deterministic bound of $8e^t$ on the number of such segments and the conditional exponential moment in §1 give $\|W_t\|_2\le10^7(1+t)$: take $p=\lceil t+2\rceil$ and bound the maximum by the sum of $p$th powers before taking the $p$th root.

There are at most $B((j+1)h,(k+1)h)$ coarse chains in that bin pair. By Cauchy–Schwarz and (Q2), their count times $W_t$ has expectation at most
$$ 10^7(1+t)\,2^{161200}S(b+2h)
 \le 10^7(1+t)\,2^{161200}S(t+2h)e^{-\eta(t-b)}.$$
Combine the estimates, using $\eta>\theta$ and at most $4(1+t)^2$ possible bin pairs. Together with the excess estimate and (Q1) this proves (Q6), uniformly in the initial rectangular split.

Iterate (Q6) with $u=t+2h>4h$ fixed. In terms of the other argument $v=s+2h$ this bounds $R(v+u-4h)$ by $C_*(1+u)^{1204}R(u)R(v)$ whenever $v\ge2h$. Letting the number of iterations tend to infinity gives the reverse bound
$$
 \frac{\log R(u)}{u+d_0}\le\alpha
 \le\frac{\log R(u)+\log C_*+1204\log(1+u)}{u-4h}\quad(u>4h). \tag{Q8}
$$
In particular $R(u)$ is within polynomial factors in $1+u$ of $e^{\alpha u}$.

## 3. Transfer to rooted and unrooted samples

The previous bounds yield both tails needed for the unrooted comparison. Write $t=\log n$.

**Upper tails.** In (R6), for any fixed $D>0$, the bound holds simultaneously for all the sampled chains outside a set of probability $O_D(n^{-D})$. By (Q2) and Markov's inequality at $p=\lceil(D+3)(1+t)\rceil$, at a further cost $O_D(n^{-D})$ each coarse bin count $B((j+1)h,(k+1)h)$ is at most $C_D(1+t)^{1200} S((j+k+2)h)$. Here take a factor $e$ above the moment bound and sum over at most $4(1+t)^2$ bin pairs. Repeat the sum in (R7) using (Q1), (R3) and $\alpha>0.3$. This proves
$$ \Pr\big(M_n^\circ>C_D n^\alpha(1+\log n)^{1205}\big)=O_D(n^{-D}). \tag{Q9}$$

For the unrooted model, fix in advance a label $i$. Deleting it and using the adjacent vertex as root gives a bijection from unrooted $n$-leaf trees to rooted $(n-1)$-leaf trees on the other labels. Thus the anchored optimum $M_{n-1}^{\circ,i}$ has precisely the law in (Q9) for each fixed $i$. In any nonempty common unrooted restriction, anchor at a label in that restriction. Deleting the anchor then gives a rooted agreement on the other chosen labels, as the root direction is determined by the path from the anchor. Hence
$$ M_n\le 1+\max_{i\le n} M_{n-1}^{\circ,i} .$$
Taking a union bound costs one power of $n$ in failure probability, which can be absorbed by raising $D$ in (Q9). This step does not use independence of the anchors or assume the maximizing anchor was fixed in advance. The upper bounds in expectation follow by $M_n\le n$.

**Lower bounds.** Equations (R4) and (Q8) give the lower expectation bound for rooted samples. Suppressing the two roots gives the unrooted law and cannot decrease agreement.

For an almost sure lower bound construct independent trials as follows. In each hierarchy follow the root heavy spine to the first jump with $u\ge1/4$. Retain its two children, and repeat within both of them, using the same two-child addresses to pair the trial regions in the two trees. All descendant environments are fresh at each stage. The two retained relative masses $X_1,X_2$ have finite negative moment $E(X_1^{-z}+X_2^{-z})$ for some $z>0$. Indeed the waiting time is exponential with parameter $\lambda=\nu([1/4,1/2))$, independent of smaller jumps. The pre-jump remaining proportion $H$ satisfies
$$ E H^{-z}=\frac{\lambda}{\lambda-\int_0^{1/4}((1-u)^{-z}-1)\nu(du)}<\infty$$
for $z$ small enough, and both children have at least $H/4$ of the initial mass.

Take $l=\lceil 2\log\log n\rceil$. For a sufficiently large absolute $C$ all $2^l$ retained clades in each tree have mass at least $e^{-Cl}$ outside an event of probability at most $2 e^{-3l}$, by summing negative moments over the $l$ levels. Take
$$ s=t-2Cl-\log(3t)$$
and for large $n$ choose fixed budgets adding to $s$ for which $E B\ge R(s)/2$. By (Q2), (Q1) and the second-moment inequality, the chance of $B\ge R(s)/4$ in a fresh trial is bounded below by an absolute positive constant. The failure probability over all paired trials is at most $\exp(-c2^l)$ due to conditional independence. Choose the first success and a maximizing pairing by the environments alone. On the good mass event each cell has single-label probability at least $3t/n$, so the probability that any such cell is empty is at most $n^{-2}$, since cells are disjoint and number at most $n$.

These failure probabilities are summable along $n=2^m$. By (Q8) the resulting rooted lower bound $R(s)/4$ is at least $n^\alpha$ times a fixed inverse power of $\log n$. The rooted and root-suppressed agreement sizes are both nondecreasing in the nested label coupling. The dyadic bounds, including (Q9) and the anchoring union bound, therefore prove the almost sure claims.

## 4. Effective approximation of the exponent

We detail effectiveness since the mass hierarchies have infinite branching activity. The following finite proxies suffice, without numerical simulation of an infinite Poisson process. For integer $m\ge1$ put $q=2^{m+6}$ and $N=q^8$. On two independent uniform rooted binary trees with $N$ leaves, give each clade its empirical mass (number of descendant leaves divided by $N$). Compute $B$ using these finite clades instead of the true clades and let $F_m$ be the maximum of the **expectations** of this empirical optimum over the $m+1$ budgets $(jh,(m-j)h)$, $0\le j\le m$. These are rational numbers given by finite enumeration, with all thresholds dyadic.

For $m\ge3$ one has
$$ R((m-3)h)-1/2\ \le\ F_m\ \le\ R((m+2)h)+1/2 .\tag{Q10}$$
In the interval realization of §R2, generate the two empirical samples by independent uniform points. With failure probability at most $4q^{-5}$, each empirical distribution function differs from its mean by at most $1/q$ on a regular grid of mesh $1/q$ simultaneously in the two trees, by Chebyshev and a union bound over the grid. By monotonicity the difference elsewhere is at most $2/q$, so the error for every clade interval is at most $4/q$. Endpoints can be handled by the same bounds on both one-sided limits. This uniform control applies to adaptively selected clades as well.

On this event any clade satisfying a true mass threshold at least $2^{-m}$ satisfies the empirical threshold with one additional bin of slack, and conversely. An antichain of eligible true clades maps to disjoint nonempty empirical clades, preserving its induced tree; conversely each nonempty clade in the finite sample hierarchy has a representative in the true hierarchy. Disjoint nonempty empirical clades have incomparable representatives. Thus a true optimum at budget sum $(m-3)h$ is feasible for some empirical budget pair in the definition of $F_m$, by rounding each cost budget upward to a multiple of $h$ and adding $h$ to both. The rounded pair is fixed by the original budgets, not by the realization. In the other direction any fixed empirical budget pair gives a true feasible optimum after adding $h$ to each budget. On the failure event bound the relevant original optima by $2^m$, giving (Q10).

One can therefore find an effective $u_0$ for (Q1): search for $m$ with $F_m-1/2>\exp(\eta((m+2)h+d_0))$ and use $u_0=(m+2)h$. This search terminates by (R3), (R1), (Q10) and $\alpha>\eta$; strict inequalities can be searched in parallel with increasing rational precision. This determines an upper bound on $C_R$ and hence on $C_*$. Finally bound $\alpha$ below by (Q8) at $u=(m+2)h$ using $F_m-1/2$ in place of $R(u)$, and above at $u=(m-3)h$ using $F_m+1/2$ for $m>7$. The two bounds converge to the same value by (Q8) and (Q10). This is a finite approximation procedure, not a practical complexity bound.
