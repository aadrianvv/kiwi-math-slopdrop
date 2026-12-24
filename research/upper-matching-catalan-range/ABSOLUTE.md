# An absolute large-order threshold in the Upper Matching Conjecture

**Research manuscript.** This proof uses [the initial range](PROOF.md), [analytic transfer](TRANSFER.md), [cubic](CUBIC.md) and [quadratic](QUADRATIC.md) estimates, [the sparse perturbation lemma](SPARSE.md), and [the linear result](LINEAR.md). This is an asymptotic result uniform in the degree. It does not give an explicit numerical cutoff or prove the conjecture for every finite order.

**Theorem.** There is an absolute $N$ such that for every $d\ge1$, every $n=2qd\ge N$, and every simple $d$-regular graph $G$ on $n$ vertices, the number of $k$-matchings in $G$ is at most that in $q$ disjoint copies of $K_{d,d}$, for every $0\le k\le n/2$. Equality for $k\ge4$ requires that block union. The lower sizes are as in the initial-range proof.

This replaces the degree-dependent $N(d)$ of [Davies, Jenssen and Perkins, Theorem 3](https://arxiv.org/pdf/2004.06695#page=2) by an absolute threshold. The fixed-size question is [their Conjecture 2](https://arxiv.org/pdf/2004.06695#page=2), originating in [Friedland, Krop and Markström, (1.4) and the following paragraph](https://arxiv.org/pdf/0801.2256#page=2).

Use the notation of the linear-threshold proof. If the theorem fails, then by that result, after passing to a subsequence, $q$ and $s=M-k$ are fixed positive integers, $M=qd$, $d\to\infty$, and $[z^k]P\ge[z^k]Q$ for non-block-unions. Here $P$ counts matchings in $G$ and $Q=B_d^q$ counts those of the block union. We may exclude the perfect endpoint $s=0$ by strict discrepancy as in the cubic note. We will prove
\[
 D(M):=\log Q(M)-\log P(M)\longrightarrow 0
 \tag{1}
\]
on a subsequence. This is exactly the small-discrepancy hypothesis (1) of the linear proof when $s$ is fixed, with $x=M$; **its §§2–5 do not require $q\to\infty$**. They then give a contradiction.

Write
\[
 R(z)=\frac{(z/M)^M P(M/z)}{(d!)^q},\quad
 S_d(z)=\frac{(z/M)^M Q(M/z)}{(d!)^q}
       =\left(\sum_{j=0}^d\binom dj\frac{(z/M)^j}{j!}\right)^q.
\]
We have $0\le R(z)\le S_d(z)$ for real $z>0$, and $[z^s]R\ge[z^s]S_d$. Locally uniformly in the complex plane,
\[
 S_d(z)\longrightarrow S(z)=\left(\sum_{j\ge0}\frac{(z/q)^j}{(j!)^2}\right)^q,
\]
by coefficient convergence and domination on each fixed disk. In particular $D(M)=\log(S_d(1)/R(1))=O_{q,s}(1)$ since $R(1)\ge[z^s]S_d\to[z^s]S>0$.

## 1. Find a scale with small local slack

The occupancy inequality makes $D$ nonnegative and nondecreasing. Integrating its derivative in log activity over $[d^{-1/2},d^{-1/4}]$ gives an activity $\lambda$ in this interval at which
\[
 \delta=\lambda D'(\lambda)=o(1).
\]
Put $\tau=\sqrt{d/\lambda}$, so $d^{5/8}\le\tau\le d^{3/4}$. For the Gibbs matching at activity $\lambda$, let $H$ be its induced free graph, and $r_u$ the free degree of $u$ in $H$. All estimates in this section are uniform on that activity interval. Constants may depend on the fixed $q$.

For every vertex, also in graphs obtained by at most five vertex deletions from $G$, the free probability is $(1+o(1))\tau/d$. Indeed in any such graph $F$, let $p_-,p_+$ be the extreme free probabilities. At $v$ the reciprocal free probability is
\[
 1+\lambda\sum_{u\sim v}\Pr_{F-v}(u\text{ free}).
\]
By the one-deletion coupling in §3 of the linear note, the sum differs by at most one from the sum of the corresponding probabilities in $F$. Degrees are between $d-5$ and $d$. Thus
\[
 p_-(1+\lambda)+\lambda d p_-p_+\ge1,\qquad
 p_+(1-6\lambda)+\lambda d p_-p_+\le1.
\]
Consequently $p_+/p_-\le (1+\lambda)/(1-6\lambda)=1+o(1)$ and $\lambda d p_-p_+=1+o(1)$, as asserted. This applies also to an exact block.

We may ignore the event that some free degree exceeds $8\tau$ at a superpolynomially small probability cost. For the number $Y$ of free neighbors of a specified vertex, the falling factorial moments satisfy
\[
 \mathbb E(Y)_{\underline \ell}\le\prod_{i=0}^{\ell-1}(2\tau+i).
\]
Indeed after prescribing that any $i$ neighbors are free the remaining matching law is on the graph with those vertices deleted; the expected number of further free neighbors is at most the original mean plus $i$ by the coupling. With $\ell=\lfloor\tau\rfloor$ this bounds $\Pr(Y>8\tau)$ by $(3/7)^\ell$ for large $d$. Take a union bound over $n=O_q(d)$ vertices.

### A lower bound on the deletion-test slopes

Use the systems for $h_i,g_i=h_i-h_{i+1}$ in §2 of the transfer note at $x=\lambda$. Put $b_i=1+\lambda(\tau+i)$. We claim
\[
 h_i\ge \frac1{3b_i},\qquad
 g_i\ge \frac{\lambda}{18 b_i^2}.
\]
For the first system apply its left-side operator to $b_i^{-1}$. Its diagonal killing term is at most $2$, the backward difference term is nonpositive, and the forward difference term is at most $d\lambda/b_i^2\le1$. The minimum principle proves the first assertion. For the second system apply its operator to $\lambda/b_i^2$. The corresponding bounds are $4\lambda/b_i$, zero as an upper bound, and $2d\lambda^2/b_i^3\le 2\lambda/b_i$. Its right side $2\lambda h_{i+1}$ is at least $\lambda/(3b_i)$ as $b_{i+1}\le2b_i$. This proves the second assertion, also at the endpoints where differences with zero multipliers are omitted.

In particular $g_i\gg1/d$ for $i\le8\tau$ in range. As in §2 of the quadratic note $1+\lambda c=d/\nu$, where $\nu$ is the mean number of vacancies per side on an exact block; here $\nu\sim\tau$ by the free-probability estimate. Using the exact slack identity (3)–(4) of that note, and discarding the exceptional high-degree event (all counts in brackets are polynomially bounded), we obtain
\[
 o(1)=\delta\ \ge\
 c_0\tau^{-3}\mathbb E\left[
 \sum_{uv\in E(H)}(r_u-r_v)^2+T(H)
 \right]-o(1)
 \tag{2}
\]
for some constant $c_0>0$, because $\lambda^2\tau/d^2=1/\tau^3$. Here $T$ counts triangles. Prescribing the three vertices of a triangle to be free has probability at least a constant times $(\tau/d)^3$ by successive conditioning. Thus $T(G)=o(d^3)$.

## 2. A random pair switch detects neighborhood disagreement

Fix an edge $uv$ and condition on $u,v$ being free. The residual matching is on $F=G-\{u,v\}$. Put $\sigma_a=\mathbf1_{\{a\sim u\}}-\mathbf1_{\{a\sim v\}}$ and $Y=\sum_{a\in V(F)}\sigma_a\mathbf1_{\{a\text{ free}\}}$, so $r_u-r_v=Y$.

Partition the vertices of $F$ uniformly into pairs, and independently declare each pair active with probability $1/2$. Hold these choices fixed for the moment. Whenever an active pair $\{a,b\}$ has one free member and the other matched to a common neighbor $z$ in an inactive pair, interchange its two members in the matching edge to $z$. These switches are independent involutions in the following sense: their eligible pairs and the associated $z$'s are unchanged by any of the switches, and distinct eligible pairs have distinct matched partners in inactive pairs. Their orbits have uniform conditional law because sizes are unchanged. Conditional on an orbit, the variance of $Y$ is therefore one quarter of the sum of $(\sigma_a-\sigma_b)^2$ over the eligible pairs.

Average this lower bound for the second moment over both the matching and the random pairing. For each ordered triple of distinct vertices $a,b,z$ with $z$ adjacent in $F$ to both $a$ and $b$, the probability that $\{a,b\}$ forms an active pair and $z$ belongs to an inactive pair is $1/(4(n-3))$. Independently, the event that $a$ is free and $bz$ is matched has probability $\lambda\Pr_F(a,b,z\text{ free})\gg\lambda(\tau/d)^3=\tau/d^2$, by the insertion bijection and the free-probability estimates after the first two deletions. Each eligible pair has only one such orientation. Thus
\[
 \mathbb E(Y^2\mid u,v\text{ free})\gg_q
 \frac{\tau}{d^3}
 \sum_{z\in V(F)}\ \sum_{a,b\in N_F(z)}(\sigma_a-\sigma_b)^2 .
\]
Undoing the conditioning costs a factor comparable to $(\tau/d)^2$. Summing over $uv$ and using (2) shows that these triple sums over all edges total $o(d^5)$. Replacing $F$ by $G$ in the triple sums changes this by at most $O_q(d^4)$: for each edge at most $O(d^2)$ triples meet its endpoints and each summand is at most four.

Let $A$ be the adjacency matrix of $G$ and use the two-endpoint definition of $\sigma=A(e_u-e_v)$ on all vertices now. The resulting unrestricted sum is exactly
\[
 2\sum_{uv\in E(G)}\sigma^{\mathsf T}(d^2 I-A^2)\sigma
 =2\operatorname{tr}\left(A^2(d^2 I-A^2)(dI-A)\right)=o(d^5).
\]
The first identity follows by expanding the inner squares, the second by summing the edge Laplacians. All eigenvalue contributions are nonnegative. It follows that
\[
 \operatorname{tr}\left(A^2(d^2 I-A^2)\right)=o(d^4).
\]
Indeed for eigenvalues at most $(1-\epsilon)d$ bound the contributions by the previous trace divided by $\epsilon d$ (up to the factor two). For the rest use $d^2-\lambda_i^2\le2\epsilon d^2$ and $\sum_i\lambda_i^2=nd=O_q(d^2)$, then send $\epsilon$ to zero.

The last trace is precisely $\sum_a R_a$ from §2 of the linear note, since $(A^2)_{aw}$ counts common neighbors. Together with $T(G)=o(d^3)$ this proves the two inputs of that partition argument, taking $\xi=\sqrt{d^{-4}\sum_a R_a+d^{-3}T(G)}$. If this is zero, every positive common-neighbor count equals $d$ and there are no triangles, giving the block union directly. We therefore obtain a partition into $q$ pairs of $d$-sets with $R_*=o(d^2)$ wrong edges.

## 3. Profiles after exposing exceptional incidences

Select as bad all vertices with more than $\epsilon_d d$ wrong incidences, where $\epsilon_d\to0$ sufficiently slowly that the number of bad vertices is $o(d)$ (for instance $\epsilon_d=\sqrt{R_*/d^2}+d^{-1/2}$). All remaining vertices are called good. For each matching expose the set $X$ of its edges which are wrong or incident with any bad vertex. This is an exact partition of the matchings by the value of $X$.

We may restrict to $X$ containing at most $h_d=\lceil\sqrt{R_*+d}\rceil=o(d)$ wrong edges, at cost $o(1)$ in $[z^s]R$. Indeed by the fixed-insertion estimate (2) of the sparse note, the ratio of the omitted matching count to $[z^k]Q$ is at most
\[
 \sum_{j>h_d}\binom{R_*}{j}(\mathrm e/d)^j=o(1),
\]
since $\mathrm e^2 R_*/(d h_d)\to0$. Here one prescribes just the wrong edges; completions use only edges of the original block union. For retained $X$, $|X|=o(d)$ uniformly, since each additional exposed edge touches a bad vertex.

On deleting bad vertices and the endpoints of $X$, the unexposed choices are arbitrary matchings in $q$ independent bipartite graphs: the allowed correct edges of $G$ between remaining good vertices within each block. Let the two sizes in block $i$ be $m_i,m_i+\ell_i$, with $\ell_i\ge0$ and $m_i=d-o(d)$. Each remaining vertex misses at most $\epsilon_d d=o(d)$ vertices of its opposite part. Let $h$ be the number of bad vertices not covered by $X$. If the completion in block $i$ has $m_i-j_i$ edges, the total number of vacancies is $h+\sum_i\ell_i+2\sum_i j_i$. Thus
\[
 s_0=(h+\sum_i\ell_i)/2
\]
is an integer and only patterns with $s_0\le s$ matter to the required coefficient. We now retain just these patterns; in particular $\ell_i,h\le2s$.

### Near-complete bipartite counting lemma

In any one of the residual bipartite graphs, suppress the block index and let $c_j$ be the number of matchings of size $m-j$. For fixed $j\ge0$, uniformly over the retained patterns,
\[
 c_j/c_0=(1+o(1))\,\frac{d^j\ell!}{j!(j+\ell)!}.
 \tag{3}
\]
Indeed the smaller part can be saturated by Hall's theorem: small subsets have more than half the larger part as neighbors, and a subset of the smaller part of size greater than half has the whole larger part as neighbors, for large $d$. For $j\ge1$ consider a uniform matching counted by $c_j$, with the smaller part called left. Even conditional on the right vacant set, any specified left vertex is vacant with probability $O_j(1/d)$. If vacant, it can replace the partner of any of its $d-o(d)$ matched neighbors on the right, with at most $j$ inverse choices (the former partner is free). This operation preserves the right vacant set. Each of the $j+\ell$ vacant right vertices has at most $o(d)$ nonneighbors in the left part, so the mean number of available edges joining two vacancies is $j(j+\ell)-o(1)$. Marking an added edge gives
\[
 (m-j+1)c_{j-1}=(j(j+\ell)-o(1))c_j,
\]
proving (3).

## 4. Compare the limiting vacancy profiles

The contribution of a retained pattern $X$ to $R(z)$ is
\[
 w_X z^{s_0}\prod_{i=1}^q\sum_{j=0}^{m_i}
   \frac{c_{i,j}}{c_{i,0}}\left(\frac zM\right)^j,\qquad
 w_X=M^{-s_0}\frac{\prod_i c_{i,0}}{(d!)^q}.
\]
Group by the finitely many types $(h,\boldsymbol\ell)$ with $s_0\le s$. Their sums of $w_X$ are bounded by $R(1)\le e$ and we may pass to a subsequence on which they converge, say to $w_{h,\boldsymbol\ell}\ge0$. By (3), the retained part converges coefficientwise to
\[
 F(z)=\sum_{h,\boldsymbol\ell} w_{h,\boldsymbol\ell}\,
 z^{s_0}\prod_{i=1}^q \sum_{j\ge0}
          \frac{\ell_i!}{j!(j+\ell_i)!}(z/q)^j .
 \tag{4}
\]
For each real $z>0$, $F(z)\le S(z)$ by applying the evaluated bound to every finite truncation and using nonnegativity. The discarded part has coefficient of degree $s$ tending to zero, so $[z^s]F\ge[z^s]S$.

For nonnegative integers $\ell$ write
\[
 I_\ell(2t)=\sum_{j\ge0}\frac{t^{2j+\ell}}{j!(j+\ell)!}.
\]
For fixed $\ell$, $I_\ell(2t)/I_0(2t)\to1$ as $t\to+\infty$: by multiplying the two exponential series for $e^{t e^{i\theta}}e^{t e^{-i\theta}}$, the ratio is the expectation of $\cos(\ell\theta)$ under density proportional to $e^{2t\cos\theta}$ on $[-\pi,\pi]$, which concentrates at zero. Put
\[
 a_{h,\boldsymbol\ell}=q^{\sum_i\ell_i/2}\left(\prod_i\ell_i!\right)w_{h,\boldsymbol\ell}.
\]
Formula (4) is the sum of $a_{h,\boldsymbol\ell} z^{h/2}\prod_i I_{\ell_i}(2\sqrt{z/q})$, while $S(z)=I_0(2\sqrt{z/q})^q$. Comparing at large positive $z$ shows that every $h>0$ amplitude vanishes and
\[
 \sum_{\boldsymbol\ell}a_{0,\boldsymbol\ell}\le1.
 \tag{5}
\]

For $h=0$ put $p=\sum_i\ell_i/2$. If $\boldsymbol\ell\ne0$, then
\[
 [z^s]\prod_i I_{\ell_i}(2\sqrt{z/q})<[z^s]S .
 \tag{6}
\]
Choose integers $a_i,b_i\ge0$ with $a_i+b_i=\ell_i$ and $\sum_i a_i=\sum_i b_i=p$, possible by distributing half the units to either list. After removing the factor $q^{-s}$, the left side is
\[
 \sum_{\sum j_i=s-p}\prod_i\frac1{j_i!(j_i+\ell_i)!}
 \le \sum_{\sum j_i=s-p}\prod_i\frac1{(j_i+a_i)!(j_i+b_i)!}.
\]
This uses log-convexity of factorials. Cauchy–Schwarz bounds the last sum by the geometric mean of the two sums of squared reciprocal products. Each is bounded by $\sum_{\sum j_i'=s}\prod_i(j_i'!)^{-2}$ by shifting the indices. If $q\ge2$ this is strict, since some $a_i>0$ excludes every composition with $j_i'=0$ and all $s$ units in a different part. If $q=1$, then $a_1=b_1=p>0$ so the factorial inequality is strict instead. This proves (6).

Since $[z^s]S>0$, (5)–(6) and $[z^s]F\ge[z^s]S$ force $a_{0,\mathbf0}=1$ and all other amplitudes zero. Thus $F=S$ identically. Nonnegative truncations now give $\liminf R(1)\ge F(1)=S(1)$, and $R(1)\le S_d(1)\to S(1)$. This proves (1) and completes the reduction to §§2–5 of the linear note, a contradiction.
