# A linear order threshold and a bounded end window for Upper Matching

**Research manuscript.** This is a quantitative intermediate result; [the absolute-threshold proof](ABSOLUTE.md) removes its remaining asymptotic range. The remaining regime has bounded numbers of complete bipartite blocks and bounded positive distance from a perfect matching, with degree still unrestricted.

Let $G$ be a simple $d$-regular graph on $n=2M=2qd$ vertices, $d\ge2$. Let $P$ count its matchings, $Q=B_d^q$ count those of $q$ copies of $K_{d,d}$, and $D(x)=\log Q(x)-\log P(x)$. We use the notation and estimates in the [initial-range](PROOF.md), [transfer](TRANSFER.md), [cubic](CUBIC.md), [quadratic](QUADRATIC.md) and [sparse-perturbation](SPARSE.md) notes.

**Theorem.** There is an absolute constant $C$ such that
\[
 [z^k]P\le [z^k]Q\qquad (0\le k\le M)
 \quad\text{whenever}\quad q\ge C\quad\text{or}\quad M-k\ge C .
\]
Within this range, equality for $k\ge4$ requires a block union. The perfect case separately follows from the evaluated bound and the strict discrepancy of the cubic note.

The point relative to [Davies, Jenssen and Perkins, Theorem 3](https://arxiv.org/pdf/2004.06695#page=2) is that the order threshold can be taken to be an absolute multiple of the degree. We do not specify the constant.

## 1. A reduction to exceptionally small real discrepancy

Suppose the result is false. By the initial-range proof we can select a sequence of non-block-unions with $k>1+n/12$, $k\ge4$, $s=M-k>0$, $[z^k]P\ge[z^k]Q$, and $\max(q,s)\to\infty$. Pass to a subsequence where either $s\to\infty$ or $s$ is fixed and $q\to\infty$. Write $H=1+s$. Call a quantity *negligible* if multiplying it by any fixed power of $H$ gives a sequence tending to zero. This just means $o(1)$ for fixed $s$. All constants below are absolute unless otherwise indicated.

We show in either case that there exists a real $x$ with
\[
 x\ge \max\{1/(6d),2d/U\},\qquad U=12H^2,\qquad D(x)\text{ negligible}.
 \tag{1}
\]

### Case A: unbounded $s$

Choose the tilt $\mu_Q(x)=k$. The bounds on $x$ are from §4 of the quadratic note. If $D(x)$ were not negligible, on some subsequence $D(x)\ge H^{-a}$ for fixed $a>0$. Use the transfer argument with size parameter $H$ instead of $n$. For clarity, $s/18\le V_Q(x)\le s$. Put $v=s$ and $u=M-\mu_P(x)$, so $u\le 2s+D(x)/\log2$ by integrating in log activity on $[x/2,x]$ as in §2 of the cubic note. After padding the tilted Bernoulli lists with zeros to size $M$, all nonconstant Taylor coefficients of $\mathcal D(w)$ are bounded by $u+v$ using $1-p^j\le j(1-p)$. Thus the Taylor-degree cutoff $J=O_a(\log H)$ gives relative tail at most $H^{-3}$ on $|w|\le1/2$. The variance comparison, central Fourier estimate, and outer arc bound in §3 of the transfer proof now apply verbatim: the central relative error is $O_a(\log^2 H/\sqrt s+H^{-3})$, and the outer error is exponentially small in $s$ against $1-e^{-D(x)}\gg H^{-a}$. This forces strict comparison, a contradiction.

### Case B: fixed $s$, unbounded $q$

Define the reversed normalized polynomials
\[
 R(z)=\frac{(z/M)^M P(M/z)}{(d!)^q},\qquad
 S(z)=\frac{(z/M)^M Q(M/z)}{(d!)^q}= L_d(z/M)^q,
 \qquad L_d(y)=\sum_{j=0}^d\binom dj y^j/j!.
\]
For $z>0$, the ratio $R/S$ is nondecreasing and at most one by the occupancy comparison. On compact subsets of the complex plane, $L_d(z/M)=1+z/q+O(|z|^2/q^2)$ uniformly in $d$ by bounding the higher terms by the exponential series. Thus $S\to e^z$. Nonnegative coefficients give $|R(z)|\le R(|z|)\le e^{|z|}$, so pass to a subsequence converging locally uniformly to an entire $F$ (or use diagonal extraction of coefficients and the exponential bound on larger circles). The coefficient violation gives $[z^s]F\ge1/s!$, hence $F>0$ on the positive axis and $F(x)e^{-x}$ is nondecreasing and at most one.

Put $g=(\log F)'$ on the positive axis. We have $g\ge1$ and $g-1$ is integrable on $[1,\infty)$. Each $R$ has only nonpositive real zeros; writing its logarithmic derivative as a sum of $1/(x+\rho)$ for $\rho\ge0$, and passing to limits of derivatives gives
\[
 -g'(x)\ge -g'(1)/x^2\ge0\qquad(x\ge1).
\]
If $-g'(1)>0$, integration gives $g(x)-1\ge -g'(1)/x$, impossible. Also $0\le-g'(x)\le-g'(1)$ for $x\ge1$, so $g\equiv1$ there. Consequently $F(z)=a e^z$ identically, with $a\le1$ and $a\ge1$ by its coefficient of degree $s$. Hence $D(M)=\log(S(1)/R(1))\to0$. This proves (1) with $x=M$ on the extracted subsequence.

## 2. An approximate partition at small discrepancy

By (2) of the cubic note, $D(x)\gg r/d^3$ for $r>0$ the number of vertices outside exact block components. Thus $1/d$ is negligible. We claim there is a partition into $q$ pairs of $d$-sets with only $o(d^2)$ wrong edges, in the stronger sense that this count divided by $d^2$ is negligible. A wrong edge means an edge of $G$ not joining opposite classes in the partition. Here and below $q$ is unrestricted, so errors cannot simply be summed over $q$ pairs.

Use §1 of the quadratic note: if $T$ counts triangles and
\[
 R_a=\sum_w |N(a)\cap N(w)|\big(d-|N(a)\cap N(w)|\big),
\]
then $\sum_a R_a\le 2W+12dT$ and $(W+dT)/d^4\ll D(x)$. Let $\xi=\sqrt{D(x)}$. Call $a$ regular for this partition argument if $R_a\le\xi d^3$ and it belongs to at most $\xi d^2$ triangles. There are $O(\xi d)$ other vertices. For regular $a$ put $B_a=N(a)$ and $A_a=\{w:|N(a)\cap N(w)|>d/2\}$. As in that note,
\[
 \sum_w\big||N(a)\cap N(w)|-d\mathbf1_{w\in A_a}\big|\le 2 R_a/d.
 \tag{2}
\]
In particular $||A_a|-d|\le 2R_a/d^2$ and $\sum_{v\in B_a}(d-|N(v)\cap A_a|)\le 2R_a/d$.

On the regular vertices define $a\sim a'$ if $|B_a\cap B_{a'}|>d/2$. Such an intersection must in fact have size at least $d-O(\xi d)$. Indeed choose $v$ in it with $d-|N(v)\cap A_a|$ and $d-|N(v)\cap A_{a'}|$ both $O(\xi d)$ by averaging. Thus $|A_a\cap A_{a'}|\ge d-O(\xi d)$; (2) gives a $w$ in that intersection with $|N(w)\cap B_a|,|N(w)\cap B_{a'}|\ge d-O(\xi d)$, proving the assertion. Therefore $\sim$ is an equivalence relation for small enough $\xi$. Its class containing $a$ consists precisely of the regular vertices in $A_a$.

All but $O(\xi d)$ members of $B_a$ are regular vertices with $|N(v)\cap A_a|\ge 9d/10$, by (2). These belong to a single class, called the opposite class. It is independent of the choice of $a$ in its class by the large intersection just shown. The map is an involution: a typical such $v$ has a majority of its neighbors in the class of $a$, so its opposite is that class. There are no fixed points since $|A_a\cap B_a|\le4\xi d$ by counting triangles at $a$.

The **sum** over classes of absolute deviations from size $d$ is $O(\xi d)$. In fact, for each regular $a$ the deviation of its class is at most $2R_a/d^2$ plus the number of exceptional vertices in $A_a$. Each exceptional vertex belongs to at most $2d$ sets $A_a$, since the sum of its common-neighbor counts over $a$ is $d^2$. Sum these bounds and divide by the minimum class size, at least $d/2$. Also the **total** number of incidences from regular vertices to regular neighbors not in the opposite class is $O(\sum_a R_a/d^2)$: each such neighbor of $a$ lacks at least $d/10$ neighbors in $A_a$. Edges at exceptional vertices number $O(\xi d^2)$.

Since there are $2qd$ vertices and $O(\xi d)$ exceptional vertices, the number of regular classes is exactly $2q$ by integrality for sufficiently small $\xi$. Assign the exceptions and rebalance the classes, moving $O(\xi d)$ vertices in total. This proves the claim.

Select a partition with the **minimum** possible number $R$ of wrong edges. Write $\pi(v)$ for its class and $\bar\imath$ for the opposite of class $i$. Put $A=R/d$ (a scalar, not a vertex set). We have
\[
 A/d\ \text{negligible},\qquad A\ge 1/(4096H), \tag{3}
\]
the latter by the sparse-perturbation proposition and $s\le M/3$ eventually, since $1/d$ is negligible. For each $v$ write $f_v$ for the number of incident wrong edges; this is also the number of its missing neighbors in the opposite class. Then $\sum_v f_v=2R$.

## 3. A typical matching at high activity

Choose $\lambda\in[d/U,2d/U]$ with $\delta=\lambda D'(\lambda)\le D(x)/\log2$ as in §2 of the quadratic note. In particular $\delta$ is negligible, and $\lambda\ge1$ eventually. Use the Gibbs matching law of activity $\lambda$. Write $J$ for the matching, $F$ for its free vertices, and $h$ for its number of selected wrong edges. We record uniform estimates needed to handle high values of $f_v$.

1. $\mathbb E h\le C_0 A$ for an absolute $C_0$. By (2) of the sparse note, each fixed $j$-set of wrong edges has completions using only correct edges of total weight at most $(\mathrm e/d)^j Q(\lambda)$ (sum over matching sizes). Thus $\Pr(h=j)\le e^{D(\lambda)}(\mathrm e A)^j/j!$. For $A\le1$ the expectation bound follows by summing, and for $A>1$ split at $j=2\mathrm e^2 A$, after which the displayed bound decays at least geometrically by $j!\ge(j/\mathrm e)^j$.
2. The expected number of isolated free vertices is negligible by (4)–(5) and the indicator-test identity of the quadratic note, since $U$ is polynomial in $H$. Thus any fixed set $S$ of at most $2d$ vertices has $\mathbb E|S\cap F|\le 2U+o(1)$, and
\[
 \mathbb E\sum_{v\in F} f_v\le 2R/\lambda+d\,\mathbb E(\#\text{isolated free vertices}).
 \tag{4}
\]
In particular this last expectation divided by either $R$ or $d$ is negligible, by (3).
3. Even conditional on a specified edge being selected, the expected free count on such a fixed set is at most $2U+o(1)+2$. Indeed the conditional law away from the endpoints is that on the graph with the two endpoints deleted. Deleting one vertex permits a coupling that changes the free status of at most one vertex among the remaining vertices. To prove this by induction, first choose the deleted vertex's matching status in the larger graph. If free, use the same matching on the smaller graph. If matched to $w$, couple the remaining law on the graph minus both vertices to the law minus just the first vertex, by the inductive assertion for deletion of $w$. If $w$ is free in the latter matching, this coupling uses identical matchings away from $w$ and only $w$ changes status; if matched, $w$ itself is covered in both outcomes. The smaller-graph marginal is correct in each mixture case. Apply twice; conditional on an edge, its two endpoints themselves are covered.

Hereafter choose absolute constants in the following order. Take $C_2$ large enough that $\Pr(h>C_2 A)<1/100$. Put $\gamma=10^{-4}$. Choose a threshold $\epsilon\le\gamma/(1+C_2)$ and call $B=\{v:f_v>\epsilon d\}$ the set of bad vertices. The threshold can be chosen from a **fixed finite** dyadic list so that
\[
 \epsilon |B|\le \gamma A,\qquad |B|\le C_3 A.
 \tag{5}
\]
Indeed the sum of $\epsilon |B|$ over any descending dyadic list is at most $2\sum_v f_v/d=4A$, so a list of length greater than $4/\gamma$ suffices. Here $C_3$ is twice the reciprocal of the smallest threshold in that list. In particular $|B|/d$ is negligible. Call vertices outside $B$ good.

A candidate is any edge which is wrong or touches $B$. There are at most $(1+C_3)R$ candidates. Write $Y_v=|N(v)\cap F|$. Choose an integer $K=\lceil C_4 U\rceil$, with a sufficiently large absolute constant $C_4$ depending only on the previous constants. With probability at least $3/4$ all of the following properties hold for sufficiently late terms of the sequence:
* $h\le C_2 A$, $\sum_{v\in F}f_v\le\gamma\min(d,R)$ and $\sum_{v\in B}Y_v\le\gamma\min(d,R)$.
* At most $\gamma R$ candidates $xy$ fail these local bounds: $Y_x,Y_y\le K$ and, for each matched endpoint, the block containing its partner has at most $K$ free vertices. A block means a pair of opposite classes.
* At most $\gamma A/4$ bad vertices have more than $d/4$ neighbors $v$ with $Y_v>K$.

For the first bullet use (4), $\mathbb E\sum_{v\in B}Y_v=O(U|B|)$ and Markov's inequality. For the second, each candidate fails with probability $O(U/K)$, including the partner condition by conditioning separately on each possible selected edge at that endpoint and using item 3. For the last, the expected number of exceptional bad vertices there is $O(|B|U/K)$. These bounds give the claimed probability by a union bound and (3), (5).

### Few selected edges have both endpoints bad

On this event we can further impose that at most $\gamma A$ selected edges have both ends bad, retaining probability at least $1/2$. Suppose instead there are more. There are at least $\gamma A/2$ such edges $ab$ with neither endpoint exceptional in the last bullet. For each, choose a neighbor $x$ of $a$ and a neighbor $y$ of $b$, both good and matched to good partners $x',y'$ in distinct matching edges, with $Y_x,Y_y\le K$. There are $\gg d^2$ choices: for each endpoint exclude at most $d/4$ high-$Y$ neighbors, at most $2|B|$ bad or bad-partner vertices, at most $\gamma d$ free neighbors by the first bullet, and the two vertices of any previously chosen matching edge. Replace $ab,xx',yy'$ by $ax,by$. The weight changes by $1/\lambda\ge1/(2d)$. For any resulting matching there are at most $O(|B|^2(K+2)^2)$ preimages with choices: choose $a,b$, read off $x,y$ from their new partners, and choose the two former partners among free neighbors of $x,y$. Their free-neighbor counts have risen by at most two. Consequently the probability of these exceptions is
\[
 O\!\left(\frac{|B|^2(K+2)^2}{A d}\right)=o(1)
\]
by (3), (5). Call the retained matchings typical.

## 4. Many edges can change a block imbalance

For a typical $J$, reassign each bad vertex matched to a good vertex to the class opposite its partner's original class. All other vertices keep their class. Call the resulting assignment $\chi$. It need not have equal class sizes, but it has at least $R/5$ incompatible edges (edges between classes not opposite in $\chi$). To see this, let $R'$ denote their number. Every class still has size at least $d/2$. If one class is short of $d$ by $j>0$, each vertex in the opposite class has at least $j$ incompatible incident edges. Summing over deficient classes bounds the total deficiency by $4R'/d$. Rebalancing therefore costs at most $4R'$ additional incompatible edges, so the minimality of $R$ implies $R\le5R'$.

Every incompatible edge is a candidate. We discard:
* All incompatible edges touching a free vertex or a vertex matched to a bad vertex. Each such vertex retained its original class. For originally wrong edges the number discarded is at most $\sum_{v\in F}f_v+\epsilon d|B|+2\gamma A d$, counting good partners of bad vertices and the endpoints of bad-bad matching edges. Any other incompatible edge discarded here must touch a reassigned bad vertex, adding at most $\sum_{v\in B}Y_v+|B|^2$.
* Candidates touching a good vertex matched to a good vertex by a wrong edge. There are at most $2h(\epsilon d+|B|)$ of these.
* Candidates failing the second bullet of §3.

These costs together are less than $R/10$ eventually, by the choices of constants and $|B|^2/R\le C_3^2 A/d\to0$. Thus at least $R/10$ incompatible edges $xy$ survive. Both endpoints have good partners $x',y'$ and
\[
 \chi(x)=\overline{\pi(x')},\qquad \chi(y)=\overline{\pi(y')}.
\]
Indeed this follows by the assignment rule for bad vertices, and from the second discard for good vertices. The edge $xy$ is not selected: if it were, its two endpoints would be good and it would be a correct matching edge. Therefore $x',y'$ are distinct and lie in classes which are not opposite. Replace $xx',yy'$ by $xy$. This frees $x',y'$ and changes the difference of free counts between the two parts of at least one of their blocks by a nonzero amount.

Let $\mathcal B$ be the event that some block with at most $K+2$ free vertices has unequal free counts, and also
\[
 h\le C_2 A+1,\qquad \sum_{v\in F} f_v\le (\gamma+2\epsilon)d .
\]
For each switch either its starting matching or its ending matching is in $\mathcal B$, by the local bounds on the partner blocks and the goodness of $x',y'$. If $\Pr(\mathcal B)<1/4$, a set of typical starts of probability at least $1/4$ has all its indicated switches ending in $\mathcal B$. The switches cost weight factor $1/\lambda\ge1/(2d)$. Each output has at most
\[
 O((1+A)(K+2)^2)
\]
preimages with choices: choose a selected candidate edge (at most $h+|B|$), then choose the former partners among the free neighbors of its endpoints. Because both new free-neighbor counts are at most $K+2$, this bound holds without assumptions on the other vertices. Hence, including the alternative $\Pr(\mathcal B)\ge1/4$,
\[
 \Pr(\mathcal B)\gg \frac{A}{(1+A)(K+2)^2}\gg \frac{1}{H(K+2)^2}.
 \tag{6}
\]

## 5. Detect the imbalance

For each matching in $\mathcal B$, fix one witnessing block. At most $2\sum_{v\in F}f_v$ vertices in the whole graph have adjacency to the current free set different from that prescribed by the original partition, by counting at each free vertex its missing and wrong incidences. In the chosen block there are at least $d/2$ correct selected edges neither of whose endpoints has such a discrepancy. Indeed at most $K+2$ vertices of one part are free, at most $2h$ are on wrong edges, and at most $2(\gamma+2\epsilon)d$ edges are spoiled by a discrepancy. Use (3) and $K/d\to0$.

Delete one of those correct matching edges. Its endpoints become a free edge whose degrees differ and are at most $K+3$: each sees the former free vertices in the opposite part and its former partner. Counting these operations by the output together with a marked free edge is injective, as inserting the marked edge recovers the matching. Each deletion has weight factor $1/\lambda\ge1/(2d)$. Consequently the expected number of such free edges is at least $\Pr(\mathcal B)/4$.

By (3)–(5) of the quadratic note, each such edge contributes at least an absolute constant times $1/(U^3(K+4)^4)$ to the slack including its prefactor in $\delta=\lambda D'(\lambda)$. Thus (6) gives
\[
 \delta\gg\frac{1}{H U^3(K+4)^6}.
\]
This contradicts negligibility, since $K=O(U)$ and $U=12H^2$. The assumed sequence cannot exist, proving the theorem.
