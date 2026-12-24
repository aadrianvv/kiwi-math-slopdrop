# The sharp exponential rate for mixed-integer centerpoints

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This strengthens the [earlier dimension-free bound](PROOF.md).

For integers $n,d\ge1$, let
$$
 \mu(E)=\sum_{z\in\mathbb Z^n}|E_z|_d,\qquad
 E_z=\{u\in\mathbb R^d:(z,u)\in E\},
 \qquad \alpha_d=\left(\frac d{d+1}\right)^d.
$$
Write $c_{n,d}$ for the largest fraction guaranteed as follows. For every closed convex $C\subset\mathbb R^{n+d}$ with $0<F:=\mu(C)<\infty$, there is $p\in C\cap(\mathbb Z^n\times\mathbb R^d)$ such that every closed halfspace $H$ containing $p$ satisfies $\mu(C\cap H)\ge c_{n,d}F$. For a given $C$, positive depth superlevel sets in the mixed-integer locus are compact: a slightly enlarged testing halfspace handles limits of points by continuity from above, and an outward halfspace rules out points far from the origin since the mass is finite. Thus there is no distinction here between supremal and attained positive depth.

**Theorem.** With natural logarithms,
$$
 \boxed{\displaystyle
 \frac{9}{512\,(n+2)\log4}\,2^{-n}\ \le\ c_{n,d}\ \le\ \alpha_d\,2^{-n}.}
 \tag{1}
$$
In particular $c_{n,d}^{1/n}\to1/2$ uniformly in $d$ as $n\to\infty$. There is no restriction on projection width, the number of positive slices or the growth of $d$ with $n$.

[Oertel's thesis, Conjecture 4.1.20](https://www.research-collection.ethz.ch/server/api/core/bitstreams/a066348d-9975-48cd-bbb7-caf9fb0a554a/content#page=85) asks for the **exact** upper endpoint of (1) as the guarantee. We obtain its exponential rate but leave a factor of order $n$ open. Compare the universal mixed Helly bound $1/(2^n(d+1))$ in [Basu–Oertel, *Centerpoints: A Link between Optimization and Convex Geometry*, Corollary 3.4](https://doi.org/10.1137/16M1092908); one may use the better lower bound. For results subject to large-projection hypotheses see [Cristi–Salas](https://doi.org/10.1007/s10107-026-02391-9) and [Cheng–Basu, *Linear Threshold for Oertel's Conjecture on the Mixed-Integer Volume*](https://arxiv.org/abs/2603.00286), the latter using the $2^{-n}/e$ version. [Cheng–Basu, *A centerpoint theorem for three planar convex bodies*](https://arxiv.org/abs/2609.32953) treat the sharp three-positive-slice case for $n=1,d=2$. See also [He, Zenodo 25068069](https://zenodo.org/records/25068069) for the separate sharp case of at least four slices when $n=1,d=2$.

The main idea is to choose an integer slice and a volume threshold **together**, discounting reflected pairs by the logarithmic cost of shrinking the chosen slice to that threshold. Enough pairs survive the discount because the same logarithm has bounded integral on a rescaled unit interval.

## 1. Reflected pairs at a useful threshold

Assume first that $C$ is compact and set $f_z=|C_z|_d$. For positive-volume fibers at $z,w$ of the same parity, convexity and Brunn–Minkowski give
$$
 f_{(z+w)/2}
 \ \ge\ \left(\frac{f_z^{1/d}+f_w^{1/d}}2\right)^d
 \ \ge\ \sqrt{f_zf_w}.
 \tag{2}
$$

For $t>0$ and $r\in(\mathbb Z/2\mathbb Z)^n$, let $A_r(t)$ count indices $z$ of parity $r$ with $f_z\ge t$. For $s\in\mathbb Z^n$ put
$$
 I_s(t)=\{z\in\mathbb Z^n:f_z\ge t,\ f_{2s-z}\ge t\},
 \qquad m_s(t)=\# I_s(t).
$$
Each ordered pair from a common parity class has a unique integer midpoint, so
$$
 \sum_r A_r(t)^2=\sum_{s:f_s\ge t}m_s(t).
 \tag{3}
$$
The restriction on $s$ uses (2). Consider the maximum
$$
 B=\max_{s,\,0<t\le f_s}\frac{t\,m_s(t)}{1+\log(f_s/t)}.
$$
It suffices to test the finitely many positive values of $f_z$ as thresholds: between successive ones the counts are constant up to and including the right endpoint, and the displayed quotient increases. By (3),
$$
 \sum_r A_r(t)^2\le\frac{B}{t}\,D(t),
 \qquad D(t)=\sum_{s:f_s\ge t}\bigl(1+\log(f_s/t)\bigr),
 \qquad \int_0^\infty D(t)\,dt=2F .
 \tag{4}
$$

For each parity class with positive mass, take its peak $M_r=f_{v_r}=\max_{z\equiv r} f_z$ and put $\delta=4^{-n-2}$. The integer midpoint map $z\mapsto (z+v_r)/2$ is injective within the class. Consequently (2) gives
$$
 \sum_{z\equiv r}\min(f_z,\delta M_r)
 \le\sqrt{\delta}\sum_{z\equiv r}\sqrt{f_zM_r}
 \le\sqrt{\delta}\,F.
$$
Let $N(t)$ be the number of these classes with $\delta M_r\le t\le M_r$. Since $2^n\sqrt{\delta}=1/4$, the layer-cake integral and Cauchy–Schwarz, first over active classes and then over thresholds, give
$$
 \begin{aligned}
 \frac{3F}4
 &\le \sum_r\int_{\delta M_r}^{M_r} A_r(t)\,dt\\
 &\le \sqrt B\int_0^\infty \sqrt{D(t)N(t)/t}\,dt\\
 &\le \sqrt{2FB\cdot 2^n(n+2)\log4}.
 \end{aligned}
$$
Here empty classes were dropped and each active interval has $dt/t$-length $(n+2)\log4$. Thus
$$
 B\ge\frac{9F}{32\cdot 2^n(n+2)\log4}.
 \tag{5}
$$

## 2. Centroid cuts on just one continuous slice

Fix a maximizing $s,t$, put $I=I_s(t)$, $m=\# I$, $L=\log(f_s/t)$, and set
$$
 T=\lceil e(1+L)\rceil\ \le\ 4(1+L).
$$
We claim there is $p$ over $s$ of mixed depth at least $B/(16F)$.

Suppose otherwise and start with $C^{(0)}=C$. At step $j$, take $p_j=(s,b_j)$ where $b_j$ is the centroid of the **remaining** slice $C^{(j)}_s$. Its positive volume is justified below. By assumption there is a closed halfspace $H_j$ containing $p_j$ for which
$$
 \mu(C\cap H_j)<B/16 .
$$
The measurement here is against the **original** body. Move its boundary to $p_j$, shrinking $H_j$ if necessary. The normal must have a nonzero continuous component: otherwise, because $I$ is symmetric about $s$, the halfspace contains the entire fibers at at least $m/2$ of its indices, giving mass at least $tm/2>B/16$. Thus the boundary has zero mixed volume, slice by slice.

Take $C^{(j+1)}$ to be $C^{(j)}$ intersected with the opposite closed halfspace. By Grünbaum's centroid inequality on the $d$-dimensional remaining slice,
$$
 |C^{(j+1)}_s|_d
 \le (1-\alpha_d)|C^{(j)}_s|_d
 \le (1-1/e)|C^{(j)}_s|_d.
 \tag{6}
$$
On the other hand, after any positive number of steps up to $T$ the total mixed volume removed is strictly less than
$$
 TB/16\ \le\ \frac{(1+L)B}{4}=\frac{tm}{4}.
$$
Consequently more than $m/2$ indices in $I$ still have volume at least $t/2$, since each index started with volume at least $t$. This set intersects its reflection through $s$, so (2) applied to the remaining convex body shows that its slice at $s$ still has volume at least $t/2$. This proves inductively that all required centroids are defined. But after $T$ steps (6) bounds the same volume by
$$
 f_s e^{-T/e}\le t/e<t/2 .
$$
This contradiction proves the claim. Together with (5) it gives the lower bound of (1).

## 3. General closed sets and the upper example

For closed $C$ with finite positive mixed volume, intersect it with increasing closed balls about zero of integer radii. The preceding argument gives points for all sufficiently large truncations, with the fraction in (1) of the corresponding truncated mass. They remain bounded: an outward halfspace through a point far enough from zero has arbitrarily small available mass in $C$, contrary to the uniform lower bound for large truncations. Pass to a convergent subsequence, with limit $p$ in the closed mixed-integer part of $C$. Every positive enlargement of a given closed testing halfspace through $p$ contains all sufficiently late points in this subsequence. Let the truncated masses increase to $F$, then let the enlargement decrease to zero by continuity from above.

For the familiar upper example take $C=[0,1]^n\times\Delta_d$ with $\Delta_d$ a $d$-simplex. A mixed-integer point $(s,y)$ has a binary label $s$ and some barycentric coordinate $\lambda_i(y)\ge1/(d+1)$. Let
$$
 a_s(x)=\sum_{j:s_j=0}x_j+\sum_{j:s_j=1}(1-x_j).
$$
The halfspace $\lambda_i(u)-a_s(x)\ge\lambda_i(y)$ through $(s,y)$ meets no other integer fiber. Its relative volume within that simplex is $(1-\lambda_i(y))^d\le\alpha_d$, proving the upper bound.

## 4. Oracle consequence

In the [full-information first-order query model](ORACLE.md), (1) improves the upper bound there to
$$
 Q=O\!\left((n+2)2^n
 \left[n\log(2\lfloor R\rfloor+1)+d\log(R/\rho)+d\log(MR/\varepsilon)\right]\right).
$$
Indeed substitute $\eta=9\,2^{-n}/(512(n+2)\log4)$ into that proof: each update leaves at most $1-\eta$ of the current mixed volume, with the same strict-cut implementation and the same surviving box at the optimal fiber. This concerns exact full-information oracle calls with unrestricted computation, not the time complexity of finding centerpoints.
