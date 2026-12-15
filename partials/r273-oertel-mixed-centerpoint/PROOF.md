# Mixed-integer centerpoints with a bound independent of the continuous dimension

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $n,d\ge1$. Define the mixed-integer volume of a Borel set $E\subset\mathbb R^n\times\mathbb R^d$ by
$$
 \mu(E)=\sum_{z\in\mathbb Z^n}|E_z|_d,\qquad
 E_z=\{u\in\mathbb R^d:(z,u)\in E\},
 \qquad \alpha_d=\left(\frac d{d+1}\right)^d .
$$

**Theorem.** For every closed convex set $C$ with $0<F:=\mu(C)<\infty$, there exists $p\in C\cap(\mathbb Z^n\times\mathbb R^d)$ such that every closed halfspace $H$ containing $p$ satisfies
$$
 \frac{\mu(C\cap H)}F
 \ge \frac{9\,\alpha_d}{32(n+2)\log 4}\,4^{-n}
 \ge 200^{-n}. \tag{1}
$$
Here $\log$ is natural. No lower bound on the width or the number of slices is required.

[Oertel's 2014 thesis, Conjecture 4.1.20](https://www.research-collection.ethz.ch/server/api/core/bitstreams/a066348d-9975-48cd-bbb7-caf9fb0a554a/content#page=85) asks for $\alpha_d 2^{-n}$. **The theorem does not give that sharp constant.** It gives a positive bound independent of $d$ for each fixed $n$, with exponential dependence on $n$. Compare the general mixed Helly bound $1/(2^n(d+1))$ in [Basu–Oertel, *Centerpoints: A Link between Optimization and Convex Geometry*, Corollary 3.4](https://doi.org/10.1137/16M1092908); one may take the better of the two bounds. For large-projection results see [Cristi–Salas](https://doi.org/10.1007/s10107-026-02391-9) and [Cheng–Basu, *Linear Threshold for Oertel's Conjecture on the Mixed-Integer Volume*](https://arxiv.org/abs/2603.00286), the latter using the $2^{-n}/e$ version. [Cheng–Basu, *A centerpoint theorem for three planar convex bodies*](https://arxiv.org/abs/2609.32953) give the sharp result for three positive slices when $n=1,d=2$. See also [He, Zenodo 25068069](https://zenodo.org/records/25068069) for the separate sharp case of at least four slices when $n=1,d=2$.

The [oracle-complexity companion](ORACLE.md) applies this bound to obtain optimal first-order query growth when the number of integer variables is fixed.

The [sharp exponential-rate companion](EXPONENTIAL-RATE.md) improves the bound below to a constant times 2^(−n)/(n+2), uniformly in the continuous dimension.

## 1. A balanced collection of fibers

First suppose $C$ is compact. Write $f_z=|C_z|_d$, with zero for empty fibers. By convexity and Brunn–Minkowski, for any two positive-volume fibers indexed by $z,w$ in the same parity class of $\mathbb Z^n$ we have
$$
 f_{(z+w)/2}\ \ge\
 \left(\frac{f_z^{1/d}+f_w^{1/d}}2\right)^d\ \ge\ \sqrt{f_zf_w}. \tag{2}
$$
For $t>0$ let $A(t)$ count all indices with $f_z\ge t$, and $A_r(t)$ count just those in parity class $r\in(\mathbb Z/2\mathbb Z)^n$. Set
$$
 R=\max_{r,t:\ A(t)>0}\frac{t A_r(t)^2}{A(t)} .
$$
The maximum exists since only the finitely many positive $f_z$ need be considered. We claim
$$
 R\ge\frac{9F}{16\cdot4^n(n+2)\log4}. \tag{3}
$$

For each class with a positive fiber, choose a peak index $v_r$ with volume $M_r=\max_{z\equiv r}f_z$. Let $\delta=4^{-n-2}$. The map $z\mapsto(z+v_r)/2$ on indices in this class is injective and integer-valued. Thus (2) gives
$$
 \sum_{z\equiv r}\min(f_z,\delta M_r)
 \le \sqrt\delta\sum_{\substack{z\equiv r\\f_z>0}}\sqrt{f_z M_r}
 \le \sqrt\delta\, F.
$$
Sum this estimate over nonempty classes. Since $2^n\sqrt\delta=1/4$, integration of the counting functions yields
$$
 \frac{3F}4
 \le\sum_r\int_{\delta M_r}^{M_r} A_r(t)\,dt .
$$
Each integral on the right is at most
$$
 \sqrt R\int_{\delta M_r}^{M_r}\sqrt{A(t)/t}\,dt
 \le\sqrt{R F\log(1/\delta)}
$$
by Cauchy–Schwarz and $\int_0^\infty A(t)\,dt=F$. There are at most $2^n$ integrals, proving (3).

Take a maximizing $r,t$ and put $I=\{z:z\equiv r,\ f_z\ge t\}$. There are $A_r(t)^2$ **ordered** pairs in $I^2$, whose midpoints belong to a set of size at most $A(t)$ by (2). Some integer midpoint $s$ thus has at least $A_r(t)^2/A(t)$ representations. Equivalently the set
$$
 B=I\cap(2s-I)
$$
is symmetric about $s$, belongs to a single parity class, and satisfies $t\,\#B\ge R$. In particular the average of its indices is the integer vector $s$.

## 2. From a balanced collection to a centerpoint

For $z\in B$ let $b_z$ be the centroid of $C_z$. Put
$$
 p=\frac1{\#B}\sum_{z\in B}(z,b_z).
$$
This point belongs to $C$ by convexity and has integer first coordinate vector $s$. Let $H=\{\ell\ge0\}$ contain $p$, with $\ell$ affine. The numbers $h_z=\ell(z,b_z)$ have nonnegative mean. Choose $w\in B$ with $h_w=\max_B h_z$. At least half the indices satisfy $h_z\ge-h_w$: otherwise, even with all other values at the maximum, the sum would be negative. This also covers the case $h_w=0$.

Consider the caps
$$
 D_z=\{u\in C_z:\ell(z,u)\ge h_z\}\qquad (z\in B).
$$
By Grünbaum's centroid inequality $|D_z|_d\ge\alpha_d f_z\ge\alpha_d t$. If $\ell$ is constant along each fiber the caps are simply the full fibers. For each of the at least $\#B/2$ accepted indices $z$,
$$
 \tfrac12(D_z+D_w)\subseteq (C\cap H)_{(z+w)/2}
$$
by convexity and $h_z+h_w\ge0$. These midpoint indices are integers because $B$ has a single parity, and they are **distinct** because $w$ is fixed. By Brunn–Minkowski each of the corresponding fibers in $C\cap H$ has volume at least $\alpha_d t$. Therefore
$$
 \mu(C\cap H)\ge \tfrac12\alpha_d t\,\#B\ge \tfrac12\alpha_d R.
$$
This gives (1) by (3); the numerical simplification uses $\alpha_d\ge1/e>1/3$, $\log4<3/2$ and $50^n\ge16(n+2)$ for $n\ge1$.

## 3. Finite volume without compactness

For a closed convex $C$ of finite positive mixed volume, intersect with increasing closed balls about zero of integer radii. The compact theorem gives points $p_j$ for all sufficiently large truncations, with every containing halfspace capturing at least the first constant in (1) times the truncated mass. The points remain bounded: beyond a fixed large ball an outward halfspace through $p_j$ disjoint from that ball would have arbitrarily small available mass, contradicting the uniform lower bound for large $j$. A subsequence therefore converges to a point $p$ in the closed mixed-integer set. Every positive outward enlargement of a given closed halfspace containing $p$ contains all sufficiently late members of the subsequence. Applying the estimate there, letting the truncation masses increase to $F$, and then using continuity from above as the enlargement tends to zero proves (1).
