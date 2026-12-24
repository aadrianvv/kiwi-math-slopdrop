# Close translates in separated groups

**Research draft.** We extend the [separated-block argument](../r111-separated-translates/PROOF.md) for the one-family Chung–Frankl–Graham–Shearer conjecture. The minimum deletion distance can be one. The new assumption is that close blocks fall into groups with a common core and a small set of extra coordinates. Within each group we need a code on those extra coordinates only.

**Theorem.** Partition a nonempty collection of distinct $m$-element blocks on a finite ground set $E$ into groups indexed by $i$. Group $i$ consists of blocks $K_i\cup L$, with common core $K_i$ of size $m-r_i$ and $L$ an $r_i$-subset of a set $W_i$ disjoint from $K_i$. Write $R_i=K_i\cup W_i$. Assume

* For each $i$ there is a set of $2^{r_i}$ binary strings on $W_i$ whose projection on each such $L$ is bijective.
* Each coordinate belongs to at most $m^8$ sets $R_i$. Put $w=\max_i |W_i|$, $M=\max(m,2^w)$. Assume $w\le m/1000$ and $|K_i\setminus R_j|\ge400\log_2 M$ for $i\ne j$.

For all sufficiently large $m$, every family $\mathcal A\subseteq 2^E$ with a block in each pairwise intersection has density at most $2^{-m}$. The bound is attained by all supersets of a fixed block.

**Cyclic examples.** Let $H$ have order $h\ge2$ in a finite cyclic group and let $\pi$ be the quotient map. Take $B=\pi^{-1}(A)\cup P$, where $P$ lies in one fiber outside the core and consists of a single point, or all but one point of that fiber. Put $m=|B|$, assume $h\le m/1000$ and
$$
h\big(|A\setminus(A+a)|-1\big)\ge400\max(\log_2 m,h)
\quad\text{for every nonzero quotient shift }a.
$$
Group translates by their quotient shift. Each group uses one extra fiber, with the repetition code or the even parity code respectively. Each coordinate belongs to at most $|A|+1$ group unions. Thus the theorem applies, even though shifting inside $H$ costs just one deletion. The conditions hold, for example, for $A=\{1,2,4,\ldots,2^{k-1}\}$ in a quotient of order greater than $2^{k+1}$ and $k$ sufficiently large, since its nonzero ordered differences are all distinct. More generally, for $h=2$, one may use any $r$ additional singleton fibers with $2r\le m/1000$ and $2(|A\setminus(A+a)|-r)\ge400\max(\log_2 m,2r)$, by repeating each of $r$ independent bits on its own fiber.

The same construction works for any nonempty proper cyclic interval $P$ within the extra fiber. Indeed, the interval partition theorem of Russell, as stated by [Ellis, §4](https://arxiv.org/abs/2107.06371), partitions all strings on $H$ into $2^{h-|P|}$ classes with injective projection on every translate of $P$. Each class has size at most $2^{|P|}$, hence exactly that size. One class supplies the required code. For several partially occupied fibers, each containing an interval, one may take a product of the corresponding codes, provided the theorem's size and separation conditions hold.

## 1. Compatible local targets

Use uniform Walsh characters $\chi_S(x)=(-1)^{\sum_{a\in S}x_a}$ and write $p=2^{-m}\le M^{-1000}$. Call $i$ active if $x_{K_i}=0$, an event denoted by $A_i$. Define a nonnegative local weight $1+G_i$ which equals one off $A_i$. On $A_i$ it equals the density, relative to uniform bits on $W_i$, of the following subprobability law. Draw two independent uniform codewords, take their binary difference and discard the outcome if the two words coincide. For $r_i=0$ this gives zero weight on $A_i$.

The weight vanishes whenever any block in group $i$ is zero. Its positive values are at least $1/M$ and at most $M$, since every nonzero atom has density at least $2^{|W_i|-2r_i}$. For $T\subseteq R_i$,
$$
\widehat G_i(T)=2^{-|K_i|}
\left(\big(\mathbb E_{\rm code}\chi_{T\cap W_i}\big)^2-2^{-r_i}\right)
$$
when $T\cap W_i\ne\varnothing$. For $T\cap W_i=\varnothing$ the coefficient is $-p$, including at $T=\varnothing$. Thus every coefficient is at least $-p$, with equality on every subset of a block in group $i$.

We prescribe moments $b_T$ for every nonempty $T$ in some $R_i$. Initially use $\widehat G_i(T)/(1-p)$ separately in each group. A set is shared if contained in at least two group unions, and private otherwise. Lower every shared moment to $-p/(1-p)$, and in each group redistribute the total decrease for each fixed $T\cap W_i$ equally among the private indices with that same intersection. There are at most $M^{10}2^{|K_i|} M^{-400}$ shared indices for each fixed $T\cap W_i$, since $R_i$ meets at most $M^{10}$ group unions. There are at least $2^{|K_i|}/2$ available private indices. Consequently
$$
b_T\ge -p/(1-p),\qquad
|b_T-\widehat G_i(T)|\le p M^{-380}\quad(T\text{ private in }R_i).
\tag{1}
$$
The local density $1+\sum_{\varnothing\ne T\subseteq R_i} b_T\chi_T$ agrees with $(1+G_i)/(1-p)$ on $A_i$, since the changes sum to zero for each fixed $T\cap W_i$. In particular it vanishes on the zero set $Z_i$ of $1+G_i$.

## 2. A global law

Let $\epsilon=M^{-100}$. Take one real parameter $z_T$ for each prescribed moment, with
$$
|z_T|\le p\epsilon\quad(T\text{ private}),\qquad
|z_T|\le p M^{40}\quad(T\text{ shared}).
$$
Impose the homogeneous linear conditions that $\sum_{\varnothing\ne T\subseteq R_i}z_T\chi_T$ vanish on $Z_i$ for each $i$. Assign each index to one containing group union, and put $U_i=\sum_{T\text{ assigned to }i}z_T\chi_T$. The bound on shared indices and Parseval give
$$
\sum_{T\text{ assigned to }i}|z_T|\le 2M\epsilon,\qquad
\mathbb E_{\rm unif}U_i^2\le2Mp\epsilon^2,\qquad
|U_i|\le M^{-340}\ \text{on }Z_i.
\tag{2}
$$
Indeed, on $Z_i$ only the omitted shared terms need be counted.

For any subcollection of groups use the weight
$$
\prod_i F_i,\qquad F_i=(1+G_i+U_i)\mathbf1_{Z_i^c},
$$
multiplied by the indicator that no two active groups in this subcollection have intersecting unions $R_i,R_j$. Normalize against uniform bits to obtain a law. The factors are nonnegative by (2), and the all-ones assignment has positive weight. The extra prohibition keeps large factors from accumulating on overlapping cores.

We first prove, for every such law, every $D\subseteq E$ and every assignment $x_D=y$,
$$
\Pr(x_D=y)\le M^{10|D|/m}2^{-|D|}.\tag{3}
$$
Induct on the number of groups, starting with uniform bits. If $D$ meets no retained union this is immediate. Otherwise delete all $l\le |D|m^8$ groups meeting $D$, leaving $D$ independent and uniform. When adding the groups back one at a time, each ratio of normalizing constants is at least $(1-2M\epsilon)(1-M^{11}p)$ by the induction hypothesis on the incoming core, since an inactive group introduces no prohibition.

For the numerator conditional on $x_D=y$ in the deleted law, the weight ratio is bounded by $(1+2M\epsilon)^l$ times the product of $2M$ over active incoming groups, with zero ratio if any of their unions intersect each other while both are active. At most $3|D|/m$ of these active groups can have $|K_i\cap D|\ge m/3$, by disjointness. For the others expand the upper bound as a sum over subcollections of pairwise disjoint unions with a factor $2M\mathbf1_{A_i}$ per chosen group. Each such subcollection of size $s$ has conditional activation probability at most $(M^{10}2^{-m/2})^s$ by (3) on the union of the outside core parts in the deleted law. Hence the numerator multiplier is at most
$$
(1+2M\epsilon)^l(2M)^{3|D|/m}(1+2M^{11}2^{-m/2})^l.
$$
Dividing by the above lower bound for the denominator gives at most $M^{10|D|/m}$, since $m^8 M\epsilon=o(1/m)$. This proves (3).

## 3. First-order evaluation

Delete all retained groups meeting any specified set $D$ of at most $2m$ coordinates. Let $J$ be the deleted list, $|J|\le M^{10}$, $\mathbb E_0$ expectation in the remaining law, and $F$ the weight ratio before normalization, including all new prohibitions. We claim
$$
\mathbb E_0\left|F-1-\sum_{i\in J}(G_i+U_i)\right|
\le M^{60}p\epsilon^2,\qquad
\mathbb E_0 F=1+O(M^{30}\sqrt p).
\tag{4}
$$
Here are the details. Uniformly under the remaining law, (3) gives
$$
\Pr(A_i)\le M^{11}p,\qquad
\Pr(A_i\cap A_j)\le M^{21}p M^{-400}\quad(i\ne j).
$$
Call it a collision if two deleted groups are active, or if an active deleted group meets an active retained group. The union bound over at most $2M^{20}$ pairs gives probability at most $2M^{-359}p$. On collisions with at most one deleted group active, $F\le4M$. On outcomes with at least two deleted groups active, $F$ vanishes unless their unions are pairwise disjoint. Thus its expectation on these outcomes is at most
$$
2\sum_{s\ge2}\binom{|J|}s(2M)^s(M^{11}p)^s
$$
by (3) on disjoint cores. These estimates also allow us to ignore on collisions the expression
$$
\prod_{i\in J}(1+U_i)+\sum_{i\in J}G_i\prod_{j\in J\setminus\{i\}}(1+U_j),
$$
whose magnitude is at most $2+2M^{11}$. Off collisions this expression equals $F$ up to an error of at most $2M^{-340}\sum_{i\in J}\mathbf1_{A_i}$, by (2).

The product of soft factors differs from its linear expansion by at most twice the sum of $|U_iU_j|$ over distinct pairs, by telescoping twice. Each expected absolute product is at most $2M^{12}p\epsilon^2$ by (2), (3) on each $R_i$ and Cauchy–Schwarz. For $i\ne j$, using (3) on $R_i\cup R_j$ costs at most $M^{21}$ relative to uniform bits. Under uniform bits, conditioning on $A_i$ inflates the second moment of $U_j$ by at most $2^{|K_i\cap R_j|}\le p^{-1}M^{-400}$. Hence
$$
\mathbb E_0 |G_iU_j|\le M^{21} M\cdot Mp\sqrt{2M\epsilon^2 M^{-400}}.
$$
Telescoping each product multiplying $G_i$ now proves the first assertion of (4). The second follows by bounding the absolute first moments with (2) and (3).

For every nonempty $S$, in every subcollection law,
$$
|\mathbb E\chi_S|\le M^{60}p.\tag{5}
$$
Induct on the number of retained groups, deleting those meeting a single element of $S$. If none meet that element, its bit is independent uniform and the moment vanishes. The constant term in (4) contributes zero by independence. Each hard term costs at most $M^{12}p$. In the soft terms the index $T=S$ occurs at most once and costs at most $M^{40}p$. All others together cost at most $2M^{11}\epsilon M^{60}p$ by (2) and induction on the nonempty symmetric differences. Division by $\mathbb E_0 F$ proves (5).

## 4. Matching and the bound

Let $\rho_S$ denote the full law's moment. For nonempty $S$ in some $R_i$, delete every group meeting $D=R_i$. The bits on $D$ are independent uniform after deletion, so the linear terms in (4) vanish unless their group union contains $S$. If $S$ is private, only $i$ contributes, giving
$$
\rho_S=\widehat G_i(S)+z_S+O(M^{60}p\epsilon^2).
$$
For shared $S$, as in (5) all hard terms together cost at most $M^{22}p$ and the soft terms except $T=S$ contribute at most $2M^{11}\epsilon M^{60}p$. Thus $|\rho_S-z_S|\le M^{24}p$.

The update $z'_S=z_S+b_S-\rho_S$ therefore preserves the box by (1). It preserves all homogeneous conditions because the full marginal density on $R_i$ and the target density from Section 1 both vanish on $Z_i$. Continuity follows from positivity of the normalizing constant. Brouwer's theorem on the compact convex domain containing the origin gives a fixed point with $\rho_S=b_S$ for all prescribed moments. For $S$ contained in no union, take $D\subseteq S$ contained in no union with $|D|\le 2m$, possible since every union has size at most $m+w$. All linear terms vanish by a missing uniform bit, so (4) gives $|\rho_S|<p$.

Consequently $g(S)=(2^m-1)\rho_S$ is at least $-1$ on every nonempty index and equals $2^m-1$ at the empty index. Its Walsh transform is supported on assignments hitting every block. For the indicator $a$ of the family, each difference of two members misses a block. Fourier inversion and Parseval as in [the spectral reduction](../../results/posets-and-topology/r075-clique-intersecting-hypergraphs/PROOF.md) give, with density $\alpha$,
$$
0=\sum_S g(S)\widehat a(S)^2\ge(2^m-1)\alpha^2-(\alpha-\alpha^2).
$$
This proves the claim. The argument only bounds the moments from below. It does not establish a cross-family result, nor does it cover patterns with long chains of close translates and no large common core.
