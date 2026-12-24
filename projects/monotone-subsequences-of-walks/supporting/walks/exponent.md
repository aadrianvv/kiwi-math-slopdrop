# The Brownian exponent at fixed dimension

Fix $d\ge1$. For a continuous path $f:[0,1]\to\mathbb R^d$, let $A_m(f)$ be the largest number of distinct closed dyadic cells of length $2^{-m}$ from which one can choose one time each, in order, giving a coordinatewise nondecreasing sequence of values. Adjacent cells can use their common endpoint twice. The functional is bounded and upper semicontinuous in the uniform topology. Indeed for any fixed selection of cells one can pass to convergent subsequences of the witnesses. Write $a_m=\mathbb E A_m(B)$ for standard Brownian motion $B$, including $a_0=1$.

**Proposed theorem.** There is a deterministic number
$$
 \gamma_d=\lim_{m\to\infty}\frac{\log_2 a_m}{m}.
$$
Almost surely,
$$
 \lim_{m\to\infty}\frac{\log_2 A_m(B)}m
 =\max_{E}\dim_{\rm H} E
 =\max_E\overline{\dim}_{\rm M} E=\gamma_d ,
$$
where $E\subseteq[0,1]$ ranges over sets on which $B$ is coordinatewise nondecreasing. A single compact set attains both maxima. Moreover every random walk with iid increments of mean zero and covariance $I_d$ satisfies
$$
 \limsup_{n\to\infty}\frac{\log\mathbb E L_n}{\log n}\le\gamma_d,
 \qquad \limsup_{n\to\infty}\frac{\log L_n}{\log n}\le\gamma_d
 \quad\text{almost surely},
$$
where $L_n$ is the longest coordinatewise nondecreasing subsequence length among $S_0,\ldots,S_{n-1}$. These results give a common characterization and upper bound in the problems of [Balka and Peres, Q1.10](https://arxiv.org/abs/1406.2789), [Angel, Balka, Máthé and Peres, Q1.8](https://arxiv.org/abs/1504.04789) and [Angel, Balka and Peres, Q5.2](https://arxiv.org/abs/1407.2860).

## Counting over two resolutions

We recall the stopping argument for either count $Z=A_m(B)$ or $L_n$. Scan successive cells (or indices) and stop when the prefix count first reaches $u=\lceil2\mathbb E Z\rceil$. This occurs with probability at most one half, and the count then equals $u$ since a single additional cell or index adds at most one. Conditional on the stopping index and the past, the count on the remaining cells is stochastically bounded by a fresh copy of the full count, by translation invariance and independent increments. This applies also to a shared boundary since the remaining count uses only relative displacements. The full count is bounded by the sum of the two counts. Induction therefore gives $\Pr(Z\ge ju)\le2^{-j}$. In particular
$$
 \|Z\|_2\le C\mathbb E Z,\qquad
 \left\|\max_{1\le i\le 2^k} Z_i\right\|_2\le C(k+1)\mathbb E Z               \tag{1}
$$
for arbitrary copies $Z_i$, by summing the union bound $\min(1,2^{k-j})$.

Every chain on the grid of level $k+m$ meets at most $A_k(B)$ coarse cells, assigning fine cells to their unique dyadic parents. Within each coarse cell its count is at most that cell's level-$m$ count, distributed as $A_m(B)$ by Brownian scaling. By Cauchy–Schwarz and (1),
$$
 a_{k+m}\le C_0(k+1)a_k a_m .                                              \tag{2}
$$
Taking logarithms and iterating for fixed $k\ge1$ gives
$$
 \limsup_{m\to\infty}\frac{\log_2 a_m}m
 \le \frac{\log_2(C_0(k+1)a_k)}k.
$$
Now take the lower limit in $k$. This proves existence of $\gamma_d$, also given by the infimum of the right side over $k\ge1$. Markov's inequality and Borel–Cantelli give $\limsup_m m^{-1}\log_2 A_m(B)\le\gamma_d$ almost surely. Every increasing restriction meets at most $A_m(B)$ cells, giving the simultaneous upper Minkowski bound.

## A compact restriction attaining the exponent

The case $\gamma_d=0$ is immediate. Otherwise choose $\beta_j\uparrow\gamma_d$ strictly below it. Pick strictly increasing $m_j$ at which $a_m2^{-\beta_jm}$ attains a running maximum. This is possible since the sequence tends to infinity for each fixed $j$. For $m=m_j$,
$$
 a_{m-k}\le2^{-\beta_j k}a_m\qquad(0\le k\le m).
$$
By (1) and Paley–Zygmund, $A_m(B)\ge a_m/2$ with probability at least an absolute $c>0$. Simultaneously, with probability at least $1-c/2$, for every $0\le k\le m$ every level-$k$ cell has local count at resolution $m$ at most $C(k+1)a_{m-k}$. Indeed the geometric tail above gives a union bound summable in $k$ with sum at most $c/2$ for large $C$.

Both properties thus occur for infinitely many $j$ with probability at least $c/2$, by the limsup inequality for events. On any such path, take a maximizing chain for each of those $m_j$ and place equal mass on its witnesses, with multiplicity. For $k\le m_j$ every open interval of length $2^{-k}$ receives mass at most
$$
 6C(k+1)2^{-\beta_j k}.
$$
It intersects at most three closed level-$k$ cells and each witness is assigned to its fine cell's level-$k$ ancestor. Pass along a weakly convergent subsequence of measures on $[0,1]$. Portmanteau for open intervals gives the same bound for the limit with $\gamma_d$ in place of $\beta_j$, for every $k$. Therefore its compact support has Hausdorff dimension at least $\gamma_d$ by the mass distribution principle applied at every exponent below $\gamma_d$. The path is increasing on the support. Indeed any two distinct support times admit disjoint ordered open neighborhoods of arbitrarily small diameter. Both neighborhoods eventually contain witnesses, so continuity gives the comparison. This reasoning is pathwise and requires no measurable selection of maximizing chains.

Apply this positive-probability limsup event separately to rescaled Brownian increments on countably many disjoint deterministic intervals in $[0,1]$. Independence gives almost sure attainment. The lower Minkowski dimension of this compact set satisfies $\dim_{\rm H}\le\underline{\dim}_{\rm M}$. Consequently $\liminf_m m^{-1}\log_2 A_m(B)\ge\gamma_d$, completing the Brownian assertion.

## Transfer to walks

Write $b_m=\mathbb E L_{2^m}$. For fixed $k$ divide $2^{m+k}$ observations into $2^k$ blocks of $2^m$ consecutive indices. Let $W_{m+k}$ be the polygonal interpolation of $2^{-(m+k)/2}S_i$ at times $i/2^{m+k}$, including the final endpoint. Every discrete chain visits at most $A_k(W_{m+k})$ blocks and its count in any one block is at most that block's discrete count. Cauchy–Schwarz and (1) give
$$
 b_{m+k}\le C(k+1)\|A_k(W_{m+k})\|_2 b_m.
$$
By Donsker's theorem and Portmanteau for the bounded upper semicontinuous functional $A_k^2$,
$$
 \limsup_{m\to\infty}\|A_k(W_{m+k})\|_2
 \le \|A_k(B)\|_2\le C a_k .
$$
For each fixed $k$ the bound $b_{m+k}\le C_1(k+1)a_k b_m$ thus holds for all sufficiently large $m$, with an absolute $C_1$. Iterate as in (2) and send $k\to\infty$ to obtain $\limsup_m m^{-1}\log_2 b_m\le\gamma_d$. Monotonicity transfers this to all sizes. Markov's inequality and Borel–Cantelli on dyadic sizes, followed by monotonicity again, prove the almost sure upper bound.

## Typical sizes from disjoint intervals

For either sequence $Z_m=A_m(B)$ or $Z_m=L_{2^m}$, suppose $m^{-1}\log_2\mathbb E Z_m\to\alpha$. Then $m^{-1}\log_2 Z_m\to\alpha$ almost surely, hence also in probability. Indeed the upper bound follows from Markov and Borel–Cantelli as before. For the lower bound, take $k=\lceil\sqrt m\rceil$. On $2^k$ disjoint time blocks, the local counts at the given resolution are independent copies of $Z_{m-k}$, by Brownian scaling or stationary independent increments of the walk. The full count dominates every local count. By (1) and Paley–Zygmund the probability that none reaches $\mathbb E Z_{m-k}/2$ is at most $(1-c)^{2^k}$ for an absolute $c>0$. This is summable, proving the assertion. For walks, monotonicity extends it from dyadic lengths to all lengths.

## Matching lower bound for walks on a rectangular grid

Suppose in addition that $\mathbb E e^{\delta\|X_1\|}<\infty$ for some $\delta>0$ and the increments belong almost surely to $\prod_{i=1}^d c_i\mathbb Z$ for fixed $c_i>0$. This includes the simple symmetric walk after multiplying the steps by $\sqrt d$. We claim
$$
 \lim_{n\to\infty}\frac{\log\mathbb E L_n}{\log n}
 =\lim_{n\to\infty}\frac{\log L_n}{\log n}=\gamma_d
 \quad\text{almost surely}.
$$

By [Zaitsev, Corollary 2](https://arxiv.org/pdf/math/0304373), couple the walk with sums of independent centered Gaussian vectors of covariance $I_d$ so the maximum error through time $n$ is $O(\log n)$ almost surely. Fill in the Gaussian walk with independent Brownian bridges to obtain a standard Brownian motion $W$. By reflection and a union bound the maximum displacement over the $n$ unit intervals from their respective left endpoints is $O_d(\sqrt{\log n})$ almost surely for large $n$. Consequently with probability tending to one
$$
 \max_{0\le j<n}\ \sup_{t\in[j,j+1]}\|S_j-W(t)\|_\infty\le e_n=(\log n)^2 .
$$
For $n=2^m$, choose a maximum chain of unit cells for $W$ on $[0,n]$. By scaling its length has law $A_m(B)$. For every chosen cell $[j,j+1]$ use the vector of residues
$$
 \big(S_j^{(i)}/c_i\bmod M_i\big)_{i=1}^d,\qquad
 M_i=1+\lfloor 2e_n/c_i\rfloor.
$$
Keep a largest residue class. For any two retained indices in increasing order the walk displacement in coordinate $i$ is at least $-2e_n$ on the coupling event, by comparison at the Brownian witnesses. Being a multiple of $c_iM_i>2e_n$, it is nonnegative. At most a factor $\prod_i M_i=O_{d,c}((\log n)^{2d})$ in length is lost. Hence $L_n\ge n^{\gamma_d-\epsilon}$ with probability tending to one along dyadic sizes for each $\epsilon>0$. This proves the matching expectation exponent by monotonicity. The preceding disjoint-interval argument proves the almost sure claim.

## Finite Gaussian approximation

For fixed $m$ one can also obtain $a_m$ as a limit of expectations of finite Gaussian optimizations. At level $u\ge m$ restrict the witnesses to multiples of $2^{-u}$, allowing a downward error $2^{-u/4}$ in each comparison. Almost surely the optimum eventually equals $A_m(B)$. Indeed round witnesses down within their closed cells and use Hölder continuity of exponent $1/3$. Conversely, any strictly larger value along a subsequence would yield a larger exact chain by compactness, after passing to fixed cells. Bounded convergence now applies. A [separate argument](../../p5d-fixed-covariance.md) gives a rate for $d\ge2$ and removes the lattice and exponential moment assumptions for the matching walk exponent.

See the [high-dimensional estimate](high.md) for $\gamma_d\sim 1/d$ and the [source notes](PRIOR.md) for the scope of the comparison.
