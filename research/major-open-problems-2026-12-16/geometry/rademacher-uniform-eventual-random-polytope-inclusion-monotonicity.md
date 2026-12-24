# Rademacher's dimension-uniform threshold for random-polytope volume monotonicity

**Original question.** [Rademacher, Mathematika 58 (2012), 77–91, p.88, §4(1)](https://www.math.ucdavis.edu/~lrademac/monotonicity.pdf#page=12) asks explicitly whether the sample size above which expected random-polytope volume is monotone under inclusion $K\subset L$ can be chosen independently of $K,L$ in each fixed dimension. Eventual monotonicity for each fixed pair is immediate by convergence to the underlying volumes and was already noted there. The all-sample assertion is false: the original Meckes random-simplex case was refuted for $d\ge4$ by [Rademacher, Theorem 1](https://doi.org/10.1112/S0025579311002063), and for $d=3$ by [Kunis–Reichenwallner–Reitzner, Theorem 1](https://arxiv.org/pdf/1612.01893#page=2). The positive result below is the exact dimension-uniform *eventual* question, not an all-sample claim. It is independent of the separate expected-vertex monotonicity theorem. Targeted searches for Rademacher's exact §4(1), uniform cutoff, and generalized sample-range monotonicity did not find an earlier solution.

**Theorem.** For every $d\ge1$ and $p>0$ there exist $N(d,p)<\infty$ and $c(d,p)>0$ with the following property. For every $n\ge N(d,p)$ and every nested pair of $d$-dimensional convex bodies $K\subseteq L$,
$$ \mathbb E|P_n(L)|^p-\mathbb E|P_n(K)|^p\ \ge\
 c(d,p)(|L|^p-|K|^p), \tag{1}$$
where $P_n(A)$ is the convex hull of $n$ iid uniform sites in $A$. In particular $p=1$ gives strict monotonicity for every proper inclusion with a sample size depending only on $d$.

## 1. Uniform small average insertion gain

Normalize $|K|=1$ for now. Write $V_m=\mathbb E|P_m(K)|$. For a realized sample of $n$ points, write $P=P_n(K)$, $P_{-i}$ for the hull without point $i$, and $P_I$ for the hull of a uniformly random $\lfloor n/2\rfloor$-subset of sample indices. At every $x\in P$ at most $d+1$ indices are essential in the sense $x\notin P_{-i}$, because a single Carathéodory representation shows that all essential indices occur among at most $d+1$ indices. If some index is essential, $x\notin P_I$ whenever that index is omitted, with conditional probability at least $1/2$. Integrate the resulting pointwise bound on the number of essential indices, and then average:
$$ n(V_n-V_{n-1})\le2(d+1)(V_n-V_{\lfloor n/2\rfloor})
 \le2(d+1)(1-V_{\lfloor n/2\rfloor}). \tag{2}$$
In particular the mean insertion gain is $o_d(n^{-1})$ uniformly in $K$, since the expected missed fraction tends uniformly to zero.

Here is an elementary check of the latter fact, also giving the fixed-margin probability needed for powers. Affine-normalize by a John ellipsoid so that $B^d\subset K'\subset dB^d$; missed volume fraction is invariant under the normalization. For any direction $u$ and support point $z$, the ball $(1-\epsilon)z+\epsilon B^d\subset K'$ has volume fraction at least $(\epsilon/d)^d$ and is within support depth $(d+1)\epsilon$ in that direction. On a sphere $\epsilon$-net, simultaneous occupancy of these balls has failure probability at most $C_d\epsilon^{-d}\exp[-m(\epsilon/d)^d]$. The support functions of $K'$ and its sample hull are each $d$-Lipschitz in $u$, so this event implies $h_{P_m}\ge h_{K'}-(3d+1)\epsilon\ge(1-(3d+1)\epsilon)h_{K'}$. Thus taking $\epsilon=m^{-1/(2d)}$ gives uniform convergence of the expected missed fraction to zero. A fixed sufficiently small $\epsilon$ gives $\mathbb P(|P_m(K)|<1/2)\le C_d e^{-b_dm}$ for original volume-one $K$. Write $M_{m,p}=\mathbb E|P_m(K)|^p$. On $|P_{n-1}|\ge1/2$, the gain in the $p$-th power is at most a fixed multiple of the gain in volume by the mean-value theorem on $[1/2,1]$; on its complement it is at most $1$. Coupling by sample prefixes and using (2) gives
$$n(M_{n,p}-M_{n-1,p})=o_{d,p}(1) \tag{3}$$
uniformly in $K$.

## 2. Uniformly larger gain from any exterior insertion

Fix $y\notin\operatorname{int}K$ and a supporting normal $u$ with $u\cdot y\ge h_K(u)$. Write $s(x)=h_K(u)-u\cdot x$. Choose $s_0>0$ so that the cap $C=\{x\in K:s(x)\le s_0\}$ has volume $1/n$. At any point $z_0\in K$ of depth $s_0$, the homothetic copy $D=(z_0+C)/2\subset C$ has volume $2^{-d}/n$ and lies in the bottom half $s_0/2\le s\le s_0$.

Normalize $D$ by a John ellipsoid to $B^d\subset D'\subset dB^d$, and let $y'$ be the normalized exterior point, so $|y'|\ge1$. In $(y')^\perp$ take a regular $(d-1)$-simplex of circumradius $1/2$ centered at the origin (if $d=1$, take the single point $0$). Its $d$ vertices have disjoint fixed sufficiently small radius balls in $B^d$. For any selections from the balls the simplex with apex $y'$ has volume at least $a_d |y'|$ for one $a_d>0$ independent of $y'$. At the centers the volume is a fixed positive multiple of $|y'|$; write its determinant using one of the base points as anchor, so only one column contains $y'$, and its perturbation is $O_d((1+|y'|)\epsilon)$ in radius-$\epsilon$ balls. Transforming back gives disjoint witness sets $C_1,\ldots,C_d\subset\operatorname{int}D$ of mass at least $b_d/n$. Every simplex with apex $y$ and one point in each has volume at least $b_d/n$; the Jacobian of the inverse affine map is at least $|D|/|dB^d|$.

Among $n-1$ iid uniform sites, the event of exactly one in each $C_i$ and all remaining outside $C$ has probability at least
$$ (n-1)_d (b_d/n)^d(1-1/n)^{n-1-d}\ \ge b'_d>0 $$
for $n\ge2d+2$. On this event the old hull is below the top half of the cap in the sense $s>s_0/2$. But the half-homothety of the marked simplex about apex $y$ lies entirely in $s\le s_0/2$, since $s(y)\le0$ and all base depths are at most $s_0$. This sub-simplex contributes wholly new volume at least $2^{-d}b_d/n$. Intersect with $|P_{n-1}|\ge1/2$, which costs at most $C_d e^{-b_dm}$ with $m=n-1$. The mean-value theorem on $[1/2,2]$, using just the certified $c_d/n$ increase from an old volume in $[1/2,1]$, now gives for all sufficiently large $n$
$$\mathbb E\big[|\operatorname{conv}(P_{n-1}(K),y)|^p-|P_{n-1}(K)|^p\big]\ge a_{d,p}/n \tag{4}$$
uniformly for every such $y$, no distance restriction. Rescaling back to a general $K$ multiplies (3) and (4) by $|K|^p$.

## 3. From first replacement to all inclusions

Increase $N(d,p)$ so the mean increment in (3) is at most $a_{d,p}|K|^p/(2n)$ for $n\ge N(d,p)$; take $a_{d,p}\le1$. For $K\subset L$ set $\eta=1-|K|/|L|$, and condition on the number of samples in $L\setminus K$ when drawing $n$ uniform sites in $L$. If zero, the mean is $M_{n,p}(K)$. If one, the additional point is exterior and independent of the $n-1$ sites in $K$; (3)–(4) show the mean exceeds $M_{n,p}(K)$ by at least $a_{d,p}|K|^p/(2n)$. With two or more exterior points, bound the possible loss by $M_{n,p}(K)\le |K|^p$. Thus the difference is at least
$$|K|^p\left[\frac{a_{d,p}}2(1-\eta)^{n-1}\eta-\frac{n(n-1)}2\eta^2\right].$$
If $\eta\le a_{d,p}/(8n^2)$ this is at least $(a_{d,p}/4)|K|^p\eta$. In that range, $|L|^p-|K|^p=|K|^p[(1-\eta)^{-p}-1]\le p2^{p+1}|K|^p\eta$, giving (1) with a constant depending only on $d,p$.

Finally $(1-t)K+tL$ is a nested family because its support functions are nondecreasing in $t$, and its volume is positive and continuous. Partition $[0,1]$ finely enough that every successive relative volume change satisfies the displayed bound. Apply the local estimate at each step and sum. Its right sides telescope to $c(d,p)(|L|^p-|K|^p)$, proving (1).
