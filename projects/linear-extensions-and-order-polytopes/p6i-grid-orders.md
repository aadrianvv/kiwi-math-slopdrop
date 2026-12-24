# Linear extensions of high-dimensional grids

Let $P=\{0,\ldots,m-1\}^d$ with the product order, $m\ge2$, and write
$$
 N=m^d,\qquad \mu=d(m-1)/2,\qquad \sigma^2=d(m^2-1)/12.
$$
Write $r(v)=\sum_i v_i$, $N_r=|\{v:r(v)=r\}|$, and let $e(P)$ count linear extensions. Let $\phi,\Phi$ denote the standard normal density and distribution function. In this draft $d\to\infty$ and all results hold uniformly over $m$, including unbounded $m=m(d)$.

**Proposed counting theorem.** We have
$$
 \frac{\log e(P)}{N}
 =\frac1N\sum_r\log(N_r!)+o(1)
 =\log(N/\sigma)-1-\tfrac12\log(2\pi e)+o(1).
$$
Both $o(1)$ errors are at most $d^{-1/8+o(1)}$ in absolute value. For $m=2$ this recovers the [Brightwell–Tetali Boolean lattice asymptotic](https://doi.org/10.1023/B:ORDE.0000034596.50352.f7). [Cooper, Proposition 1](https://arxiv.org/pdf/math/0602509#page=3) gives general bounds for equal-sided grids.

**Proposed profile theorem.** Let $L$ be a uniform linear extension and $p_k$ the number of minimal elements remaining after its first $k$ terms, called pits by [Cooper, §4 and §6](https://arxiv.org/pdf/math/0602509#page=11). There is weak convergence of measures in probability,
$$
 \frac{\sigma}{N^2}\sum_{k=0}^{N-1}p_k\,\delta_{k/N}
 \ \longrightarrow\ \tfrac12\phi(\Phi^{-1}(t))\,dt \quad (0<t<1).      \tag{1}
$$
In particular, moving averages over a suitable window of length $o(N)$ have, after multiplying by $\sigma/N$, the displayed limiting profile uniformly. Three successive averages over the same short interval give an actually unimodal sequence with high probability. This addresses Cooper's question about the sequence of pits. Exact unimodality after one average remains open here for growing dimension. The [square case](p6j-moving-averages.md) gives a counterexample to the general question.

See the [quantitative supplement](supporting/grids/window.md) for an explicit radius and the [historical notes](supporting/grids/PRIOR.md) for scope.

## 1. Volumes and the lower bound

Let $\mathcal O$ be the set of order-preserving assignments $y_v\in[0,1]$. Its $N$-dimensional volume is $e(P)/N!$ by sorting the labels. Write
$$
 z_r=(r-\mu)/\sigma,\qquad b_r=\phi(z_r)/\sigma,\qquad
 B=\prod_{v\in P} b_{r(v)}.
$$
A uniform random vertex has rank of mean $\mu$ and variance $\sigma^2$, so
$$
 N^{-1}\log B=-\log\sigma-\tfrac12\log(2\pi e).
$$
The entropy of the rank distribution $(N_r/N)_r$ is at most $\tfrac12\log(2\pi e(\sigma^2+1/12))$, by adding an independent uniform variable on $[0,1]$ and using the Gaussian maximum entropy inequality. Ordering all ranks consecutively gives $e(P)\ge\prod_r N_r!$. Since $\log(a!)\ge a\log a-a$, Stirling on $N!$ yields
$$
 |\mathcal O|\ge B\exp(-o(N)).
$$
We will cover the body by $\exp(o(N))$ boxes and bound their volumes by $B\exp(o(N))$. Their near-maximality will also control the profile.

## 2. A small collection of boxes

Use $q=\lceil d^{1/8}\rceil$, $M=\lceil\sigma d^{1/8}\rceil$. Record the bin $\lfloor M y_v\rfloor$ (clipped at $M-1$) every $q$th site along every line parallel to the first coordinate, starting at its $q$th site. The number of records is $\exp(o(N))$. Indeed each of the $N/m$ lines has $a=\lfloor m/q\rfloor$ recorded sites, giving at most $\binom{M+a}{a}$ choices. For $a\ge1$, $M/a=O(q\sqrt d\,d^{1/8})$. Thus the normalized log count is $O((\log d)/q)$.

For each record allow all intermediate sites all bins between their adjacent recorded bins inclusive, using $0$ and $M-1$ for missing endpoints. At recorded sites use just the specified bin. Each line uses $O(qM+m)$ site-bin pairs in total, by telescoping the bin differences. Form a graph on all these pairs. If $u\lessdot v$ is a cover in the grid, join $(u,i)$ to $(v,j)$ whenever $i>j$. Feasible assignments use independent sets of this graph.

Put $D=\lceil d^{7/8}\rceil$. Every independent set lies in one of $\exp(o(N))$ containers of maximum induced degree at most $D$. Indeed repeatedly take a maximum degree vertex while the degree exceeds $D$, using fixed tie-breaking. Delete it if outside the independent set, otherwise record it and delete its entire closed neighborhood. The recorded set determines this procedure by replay. Its union with the remaining vertices is the container. With $G=O(N d^{3/4})$ graph vertices, at most $G/D$ are recorded. The log count of possibilities is $O((G/D)\log D)=O(N d^{-1/8}\log d)$.

For every container admitting at least one feasible assignment, take the hull of the closed allowed bins at each site. This gives a product box with factors $[L_v,U_v]$ of lengths $w_v$. In particular
$$
 \sum_{v\text{ in any first-coordinate line}} w_v=O(q).                 \tag{2}
$$
A cover $u\lessdot v$ is bad if the largest bin at $u$ exceeds the smallest at $v$. Each vertex has at most $D$ incoming and at most $D$ outgoing bad covers, by applying the degree bound to its smallest and largest bin. On good covers $U_u-L_v\le1/M$. On bad ones $U_u-L_v\le w_u+w_v$, by the existence of a feasible assignment.

## 3. Weights on the covers

The following weights replace the need for an exactly uniform chain flow with uniformly small transition probabilities. For $v\in P$ write
$$
 A_v=\sum_{j=1}^d (v_j+1)(m-1-v_j),\qquad
 C_v=\sum_{j=1}^d v_j(m-v_j).
$$
Write $a_v=A_v/(2\sigma^2)$ and $c_v=C_v/(2\sigma^2)$. Both are bounded by absolute constants, have mean one over vertices, and have standard deviations $O(d^{-1/2})$. Also
$$
 a_v-c_v=-z_{r(v)}/\sigma.
$$
The cover $u\lessdot v=u+e_j$ at rank $r=r(u)$ receives weight
$$
 F_{uv}=\frac{(u_j+1)(m-1-u_j)}{2\sigma^2 N b_r}.
$$
Thus the total outgoing and incoming weights at rank $r$ are respectively
$$
 F_v^+=a_v/(N b_r),\qquad F_v^-=c_v/(N b_{r-1})
$$
at each vertex $v$ of this rank.

Take $T=\sqrt{(3/4)\log d}$. We will only use ranks with $|z_r|\le T+1$, on which $1/\phi(z_r)$ is at most $d^{3/8+o(1)}$. On this range
$$
 \sum_v |F_v^+-F_v^-|=o(1).                                        \tag{3}
$$
Indeed $b_r/b_{r-1}=\exp(-z_r/\sigma+1/(2\sigma^2))$. Expanding and using the cancellation above bounds the left side by $d^{3/8+o(1)}$ times the average of $|c_v-1|+1/\sigma$.

Choose an upper endpoint rank $s$ with $T\le z_s\le T+1$ such that $\sum_{r(v)=s} F_v^-\le1+o(1)$. To see existence, sum $F_v^-$ over the band and divide by $\sigma$. This is
$$
 \mathbf E\left[\frac{\mathbf1_{T\le Z\le T+1}}{\phi(Z)}\right]+o(1)=1+o(1),
$$
where $Z=z_{r(v)}$ for a uniform vertex. The first step follows from the estimate on $c_v-1$ and the adjacent Gaussian ratio. The second follows from Berry–Esseen with error $O(d^{-1/2})$ in the distribution function, since the standardized third absolute moment of a uniform coordinate is bounded uniformly in $m$. The test function has total variation at most $d^{3/8+o(1)}$. There are $\sigma+O(1)$ ranks in the band. Set $l=2\mu-s$, so reflection gives $\sum_{r(v)=l} F_v^+\le1+o(1)$ as well. Call the ranks $l,\ldots,s$ central.

For any box define
$$
 S=\sum_{v\text{ central}}\frac{w_v}{N b_{r(v)}} .
$$
Replacing $1/(N b_r)$ by either $F_v^+$ or $F_v^-$ in any subsum changes it by $o(1)(S+1)$, uniformly in the box. In fact all except $O(e^{-c\sqrt d})$ of the first-coordinate lines have $|a_v-1|,|c_v-1|\le d^{-1/4}$ everywhere on the line. Apply Hoeffding to the other $d-1$ coordinates, since the first contributes $O(1/d)$. The exceptional lines contribute $o(1)$ even after weighting, by (2) and $1/b_r\le\sigma d^{3/8+o(1)}$ on central ranks. Here and below a proportion of lines means relative to $N/m$ lines.

## 4. The volume bound and its stability

Sum over covers with both endpoints central. The bound on bad degrees and the fact that each numerator of $F_{uv}$ is $O(m^2)$ imply
$$
 \sum_{uv} F_{uv}(U_u-L_v)_+
 \le O(\sigma(T+1)/M)+O(D/d)S=o(1)(1+S).                                   \tag{4}
$$
For good covers we used $\sum_{uv} F_{uv}=O(\sigma(T+1))$, since the total flow per level is at most $1+o(1)$ by (3) and the endpoint bound. For bad covers at the incoming end use $b_r/b_{r-1}=1+o(1)$.

Write $G=\sum_{uv}F_{uv}(L_v-U_u)_+$. The identity
$$
 w_u+(L_v-U_u)_+=L_v-L_u+(U_u-L_v)_+
$$
telescopes when weighted by $F_{uv}$. Adding the final rank contribution $\sum_{r(v)=s}F_v^-w_v$ to both sides, using (3), (4) and $U_v\le1$, gives
$$
 S+G+\sum_{r(v)=l}F_v^+ L_v\le1+o(1)(1+S).                            \tag{5}
$$
In particular $S\le1+o(1)$.

For vertices outside this range (the tails) we have uniformly
$$
 \frac1N\sum_{v\text{ in tails}}\log(w_v/b_{r(v)})\le o(1).            \tag{6}
$$
Indeed Hoeffding for $Z$ gives $\Pr(|Z|>x)\le2e^{-x^2/6}$, so the tail fraction $p$ satisfies $p\log d=o(1)$ and the tail contribution of $Z^2$ tends to zero. By (2) the average of $\sigma w_v$ over all vertices is $O(q\sqrt d)$. Thus the tail contribution of $\log(\sigma w_v)$ is at most $p\log(O(q\sqrt d)/p)=o(1)$ by concavity.

On the central ranks use $\log x\le x-1$ on $x=w_v/b_{r(v)}$. By (5) and (6) every box has volume $\le B\exp(o(N))$. This proves the counting theorem by §1. To track the error, (3) and the upper endpoint estimate cost $d^{3/8+o(1)}O(d^{-1/2})$. The coefficient errors in (4) are $d^{-1/8+o(1)}$, while the replacement of the vertex weights costs $O(d^{-1/4})(1+S)$ plus an exponentially small term. In (6) both $p$ and the tail second moment are $\le d^{-1/8+o(1)}$ by the stated tail bound and integration. The normalized log count of boxes is $O(d^{-1/8}\log d)$, and the entropy lower bound has error $O(1/\sigma^2+(\log N)/N)$. This gives the indicated rate.

For a box with volume $\ge B\exp(-o(N))$ the same comparison forces
$$
 \begin{split}
 &\frac1N\sum_{v\text{ central}}|w_v/b_{r(v)}-1|=o(1),\\
 &\sum_{uv} F_{uv}|U_u-L_v|+\sum_{r(v)=l}F_v^+ L_v=o(1).               \tag{7}
 \end{split}
$$
Indeed the mean deficit $x-1-\log x$ tends to zero, which implies mean absolute deviation tends to zero by bounding the latter outside any fixed neighborhood of one. This gives $S\to1$ and hence the second assertion from (4)–(5).

In particular, in any such box,
$$
 \frac1N\sum_{v\text{ central}}|L_v-\Phi(z_{r(v)})|=o(1).              \tag{8}
$$
To verify this let $D_v=|L_v-\Phi(z_{r(v)})|$. Along the central covers we have $\sum F_{uv}|D_v-D_u|=o(1)$. This follows by adding the errors in (7) to the Taylor error $O(1/\sigma^2)$ per edge of replacing the increment of $\Phi$ by $b_{r(u)}$. At the first rank $\sum F_v^+ D_v=o(1)$ by (7). By telescoping and (3), the corresponding weighted sum is uniformly $o(1)$ at all central ranks. Multiply by $b_r$ and sum, using $\sum_r b_r=O(1)$ and the vanishing mean deviation of $a_v$ from one. This proves (8).

## 5. From intervals to the waiting time of a vertex

Choose $y$ uniformly in $\mathcal O$. The induced extension is uniform, and independently the sorted labels have the law of uniform order statistics. Write
$$
 M_v=\max_{u\lessdot v}y_u,\qquad X_v=y_v-M_v,
$$
with empty maximum zero. A vertex is available precisely on the time interval $[M_v,y_v)$, apart from endpoint conventions.

Here is the probability principle we use with the preceding boxes. With probability tending to one the point belongs to a box of volume $\ge B\exp(-o(N))$. Indeed choose the vanishing error slowly enough to exceed the sum of the normalized log box count and the normalized slack in the volume lower bound. On these boxes any events of product-uniform probability $\le\exp(-cN)$ for fixed $c>0$ can be excluded simultaneously for the sampled $y$, by the same union bound and the volume upper bound. Events inside a box may include feasibility. No assertion of conditional independence given feasibility is needed.

We claim that for $y$ in such a box, with high probability,
$$
 \frac{\sigma}N\sum_{l<r(v)\le s}|M_v-L_v|=o(1).                     \tag{9}
$$
In this and the following probability assertions, $o(1)$ denotes convergence to zero in probability. We first prove that for every fixed $0<\eta<1$, all but $o(N)$ of these vertices have $|M_v-L_v|\le\eta/\sigma$.

For $M_v>L_v+\eta/\sigma$ use the product-uniform measure on the box, revealing labels in a fixed topological order. By (7), all but $o(N)$ central vertices have $w_v\le2/\sigma$. At each of these where the displayed excess occurs, the conditional probability of preserving feasibility is at most $1-\eta/2$. These tests are determined before revealing $y_v$. Thus the probability of feasibility with at least $\xi N$ such excesses is exponentially small for each fixed $\xi>0$. Formally the indicator of success so far divided by $(1-\eta/2)$ to the number of these tests so far is a supermartingale.

For $M_v<L_v-\eta/\sigma$, put $P_{uv}=b_{r(u)}F_{uv}$ on the central covers. Its outgoing and incoming masses are $a_u/N,c_v/N$ respectively for ranks with the corresponding neighboring rank present. Each edge has mass $O(1/(dN))$. By (7)
$$
 \sum_{uv}P_{uv}\,\sigma |U_u-L_v|=o(1).
$$
Hence all but $o(N)$ of the target vertices in (9) have at least $c d$ distinct predecessors $u\lessdot v$ with $w_u\le2/\sigma$ and $U_u\ge L_v-\eta/(2\sigma)$, for an absolute $c>0$. Indeed the rejected edges have total mass $o(1)$ by (7) and the bounded outgoing masses, and $c_v\ge1/2$ apart from $o(N)$ vertices. Under the product measure the chance of such a low $M_v$ is at most $(1-\eta/4)^{cd}$, as each of those independent predecessor labels must avoid its top $\eta/(2\sigma)$.

Write $I_v$ for the indicators of these low events at the target vertices with the stated predecessor property. Every independent variable enters at most $d$ indicators. For fixed $0<t<c\eta/4$, iterated Hölder gives
$$
 \mathbf E\exp(t\sum I_v)\le\prod_v (\mathbf E\exp(td I_v))^{1/d}=\exp(o(N)).
$$
Indeed when integrating one variable at a time use exponent $d$ on all factors involving that variable and pad by constants as needed. This bounds the probability of $\xi N$ low events by $\exp(-t\xi N+o(N))$. The probability principle gives the desired count assertion for each fixed $\eta$.

We justify passing to averages in (9). For any $o(N)$ central vertices the sum of their widths is $o(N/\sigma)$ by (7), so the same is true of $(M_v-L_v)_+$ by feasibility. For a subset $R$ of $o(N)$ vertices with $l<r(v)\le s$ and $c_v\ge1/2$, we have
$$
 \frac{1}{2N}\sum_{v\in R}\sigma(L_v-M_v)_+
 \le\sum_{uv:\ v\in R} P_{uv}\,\sigma(|L_v-U_u|+w_u)=o(1).
$$
For the widths term replace $\sigma w_u$ by $\phi(z_{r(u)})$ using (7) and the bounded outgoing masses. The edges into $R$ have total mass $o(1)$. Vertices with $c_v<1/2$ lie on a proportion $O(\exp(-c\sqrt d))$ of first-coordinate lines. On each line $\sum X_v\le1$ by telescoping feasible labels, and $(L_v-M_v)_+\le X_v$. Their normalized contribution thus vanishes as well. These deterministic estimates justify (9) by taking $\eta$ arbitrarily small.

## 6. The mean profile

For any continuous test function $f$ on $[0,1]$,
$$
 \frac{\sigma}N\sum_{v\in P}\int_{M_v}^{y_v}f(t)\,dt
 \ \longrightarrow\ \tfrac12\int_0^1 f(t)\phi(\Phi^{-1}(t))\,dt            \tag{10}
$$
in probability. First the ranks $r\le l$ and $r>s$ can be omitted. At every instant available vertices form an antichain, and on these outer ranks there are at most $2N_l=o(N/\sigma)$ of them. Indeed the grid has a symmetric chain decomposition. Induct on the factors, decomposing a rectangle given by an old chain times a new factor by removing its bottom row and right column as one chain and recursing on the remaining rectangle. The number of chains meeting either specified outer part is at most $N_l$ by symmetry. Also $N_l=o(N/\sigma)$ since the next $\lfloor\sigma\rfloor$ ranks are at least as large and their total proportion is bounded by $\Pr(Z\le -T+1)=o(1)$.

Use (9) to replace $M_v$ by $L_v$ in (10). For the resulting intervals replace the integrand by $f(\Phi(z_{r(v)}))$. The error is $o(1)$ by uniform continuity, (8) and the uniform integrability of $\sigma w_v$ on central vertices from (7). For a product-uniform point of a box the fractions $(y_v-L_v)/w_v$ are independent uniform variables. We may replace $\sigma w_v$ by $\phi(z_{r(v)})$ by (7), and then replace these fractions by $1/2$ in the normalized sum by Hoeffding and the probability principle. What remains converges to $\tfrac12\int_{\mathbb R}\phi(z)^2 f(\Phi(z))\,dz$ by the central limit theorem. This gives (10).

Finally the spacings of the sorted labels, including the endpoints zero and one, are uniform on the simplex of $N+1$ spacings, independently of the extension. During spacing $k$ the integrand on the left of (10) has multiplicity $p_k$, with $p_N=0$. Replacing $f(t)$ on this spacing by $f(k/N)$ costs $o(1)$ by uniform convergence of the order statistics to the grid and tightness from (10) with $f=1$. Given the extension, replacing each spacing by $1/(N+1)$ costs $o(1)$ in probability. Indeed the conditional variance of the difference is at most $\sigma^2\|f\|_\infty^2/(N+2)=o(1)$ by the simplex covariance formula and $p_k\le N$. This proves (1).

## 7. Smoothing

Write $F(t)=\phi(\Phi^{-1}(t))/2$ on $(0,1)$, extended by zero to the line. It is continuous, symmetric about $1/2$ and strictly concave on $(0,1)$, with derivative $-\Phi^{-1}(t)/2$. The measure convergence in (1) gives uniform convergence in probability of cumulative masses since the limit has no atoms. Thus for each fixed small $h>0$, averaging $\sigma p_k/N$ over the integer interval of radius $\lfloor hN\rfloor$, using zero extension, gives uniform convergence to $F$ convolved with the uniform density on $[-h,h]$, evaluated at $k/N$. Taking $h$ to zero sufficiently slowly gives the first smoothing assertion.

For the unimodality assertion apply three successive such averages at fixed $0<h<1/32$. The result and its first two forward differences multiplied respectively by $N$ and $N^2$ converge uniformly in probability to the threefold smoothed profile and its first two derivatives at $k/N$. Indeed the difference of one interval average of a sequence is the difference of its two boundary terms divided by the window size. A scaled difference therefore replaces one averaging operator by a difference of shifts approaching $\pm h$, divided by a quantity tending to $2h$. After up to two such operations at least one averaging operator remains, already giving uniform convergence to a continuous function. The remaining averages converge by uniform Riemann sums.

The threefold smoothed function has derivative strictly positive on $[0,1/2)$ and strictly negative on $(1/2,1]$. Each averaging preserves symmetry and strict increase from the left edge of the enlarged support to the center by the boundary difference formula. Its second derivative is strictly negative on $[1/4,3/4]$ by the strict negativity of $F''$ away from the endpoints. Hence with probability tending to one the sequence increases up to the middle region and decreases after it, with decreasing first differences throughout that region. This gives unimodality on the original indices. Taking $h$ to zero sufficiently slowly by a diagonal choice yields three averages on a common interval of length $o(N)$. $\square$
