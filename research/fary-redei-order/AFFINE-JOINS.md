# Sharp unbalanced joins for independent affine circuits

Research draft. Proposed proof, pending independent review. This companion uses [the one-relation argument](ONE-RELATION.md).

Let $K$ be an **affine join** of finitely many polytopes $K_i$ of dimensions $n_i$, each with at most $n_i+2$ vertices. Here this means the convex hull of the factors placed in affinely independent flats, so $n=\dim K=\sum_i(n_i+1)-1$. Points are allowed. This is not an arbitrary convex hull of overlapping factors or a Cartesian product of the polytopes. The number of affine relations is unrestricted in total, but their supports split into the indicated blocks.

For $N=n+1$, $a,b\ge0$, $a+b=1$, and the centroid $g_K$,
$$
 \frac{|\operatorname{conv}(a(K-g_K),b(g_K-K))|}{|K|}
 \ \le\ M_n(a)=\max_j\binom nj a^j b^{n-j}. \tag{1}
$$
For $n\ge3$ the cases are as follows:
* A simplex has equality at every weight.
* All these bodies have equality when $\min(a,b)\le1/N$.
* Otherwise, a nonsimplex has strict inequality.

The scope is the centroid version of [Artstein-Avidan, Einhorn, Florentin and Ostrover, Conjecture 1.2](https://arxiv.org/pdf/1408.2135#page=2) in the stated class, in particular the Fáry–Rédei inequality at $a=b$. The first two equality statements are general facts recalled in the one-relation proof. We take $0<a\le b$ below, using reflection for the other side.

## 1. A finite measure of labels

For any full-dimensional polytope $K$ use the cone $D=\mathbb R_+(K,1)$ with last-coordinate form $z$, and $B=\int_D e^{-z x}\,dx=n!|K|$. Let $G_a$ be the gauge of
$$
 C_a=\operatorname{conv}(a(K,1),-b(K,1)).
$$
As in [the global order proof](UNBALANCED.md), $G_a(w)=\min_{x-y=w,\ x,y\in D}(z x/a+z y/b)$. Write $h_a$ for its differential off the walls of its fan of linearity, and put $m=N(g_K,1)$. This vector is the mean for the density $\mathbf1_D e^{-z x}/B$ by radial integration. Define $\mu_a(K)$ as the pushforward of
$$
 B^{-1} e^{-G_a(w)}\,dw\qquad\text{by}\qquad
 w\longmapsto \theta=Na+ab\,h_a(w)m\in[0,N].
$$
This definition is invariant under changes of linear coordinates of the cone with the height form transported, since both numerator and denominator acquire the same Jacobian. The labels lie in the asserted interval by testing $h_a$ on the two copies of $(g_K,1)$. The signed integral of $\theta-Na$ vanishes by integration of the gradient of $e^{-G_a}$, and the projection formula gives
$$
 \frac{|\operatorname{conv}(a(K-g_K),b(g_K-K))|}{|K|}
 =\frac{1}{Nab}\int (Na-\theta)_+\,d\mu_a(K). \tag{2}
$$
Indeed a facet with normalized form $h$ and pyramid volume $V$ has mass $N! V/B$, and its downward projected volume along $(g_K,1)$ is $NV(-h(g_K,1))_+$. This is the opposite-side version of (6) of the one-relation proof.

For a simplex, $D$ is an orthant in which $z$ sums the coordinates, so $B=1$, $m=\mathbf1$. Each sign pattern on $w$ has mass $a^s b^{N-s}$ with $s$ positives, and label $s$. Thus $\mu_a$ is the law $\nu_N$ of $\operatorname{Bin}(N,a)$. In general the mass need not be one.

An affine join has homogenized cone the direct product of the factors' cones, with height the sum. Indeed the linear spans of the homogenized blocks are complementary, and taking nonnegative combinations is exactly taking the product. Both $B$ and the exponential density defining the mean factor, while the minimum defining $G_a$ separates as a sum. The label therefore adds, giving exactly
$$
 \mu_a(K)=\mu_a(K_1)*\cdots *\mu_a(K_s).
 \tag{3}
$$

## 2. Decreasing convex tests

We show for a single factor, writing $N$ for its own homogenized dimension, that for every continuous **nonnegative, nonincreasing, convex** function $\phi$ on $[0,N]$,
$$
 \int\phi\,d\mu_a\le\int\phi\,d\nu_N. \tag{4}
$$
For nonsimplex factors we will also have strictness if either $a<b$ and $\phi(1)>0$, or $\phi(2)>0$.

Use the one-relation proof, initially under its general-position hypothesis. In its notation, a facet label $\theta=N\bar r$ at rank $s$ carries mass $c\,p_s$, where $p_s=a^s b^{N-s}$, and $|\theta-s|\le1$. The end labels are exact. With $\Delta_j=\binom{N-1}j-V_j$ for $0\le j\le N-1$, and $\Delta_{-1}=\Delta_N=0$, the following hold:
$$
 \Delta_j\ge0,\qquad
 C_s:=\sum_{\mathrm{rank}\ s} c=\binom Ns-\Delta_{s-1}-\Delta_s,\qquad
 \sum_{\mathrm{rank}\ s} c(s-\theta)_+\le\Delta_{s-1}. \tag{5}
$$
For clarity, (8) of [the one-relation proof](ONE-RELATION.md) works unchanged for $0\le j\le N-1$: $\Delta_j$ is the sum over $(j+1)$-sets $B$ of $\min(P(B),Q(B))(1-\max(P(B),Q(B)))$. Thus $\Delta_j=\Delta_{N-1-j}$ by complements, $\Delta_0=\Delta_{N-1}=0$, and $\Delta_1>0$ for a nonsimplex by choosing and omitting an index of each sign. The rank sum is (7) there. The last inequality follows from its crossing charge, which applies at every nonconstant rank $1\le t\le N-1$: $\sum_{\mathrm{rank}\ t}c(\theta-t)_+\le\Delta_t$ by grouping by the upper subset of size $t+1$. Reflect labels $r\mapsto1-r$ to pass from $t=N-s$ to the stated lower charge.

Put $\phi_s=\phi(s)$. Convex interpolation below $s$ and monotonicity above $s$ give
$$
 \int\phi\,d\mu_a
 \le\sum_{s=0}^N p_s C_s\phi_s+
 \sum_{s=1}^N p_s\Delta_{s-1}(\phi_{s-1}-\phi_s).
$$
Consequently
$$
 \int\phi\,d\nu_N-\int\phi\,d\mu_a
 \ge\sum_{s=0}^{N-1}\Delta_s
 \big[(p_s-p_{s+1})\phi_s+2p_{s+1}\phi_{s+1}\big]\ge0. \tag{6}
$$
Here $p_s\ge p_{s+1}$ exactly because $a\le b$. The $s=1$ term gives the indicated strictness. The same bound passes to degenerate configurations by the perturbation in the one-relation proof: $\Delta_s$ are continuous there, and gauges converge locally uniformly, with their differentials converging almost everywhere at differentiability points of the limiting gauge. The differential assertion follows by taking limits of the supporting-plane inequalities, using locally bounded slopes; exponential domination then gives convergence of the finite-measure integrals. Thus strictness also persists for genuine nonsimplex factors with zero Gale entries.

## 3. Convolution and strictness

Inequality (4) tensorizes under **unnormalized** convolution: integrating $\phi(t+u)$ in either variable against a positive finite measure preserves the three test properties in the other variable. Replace each factor in (3) in turn by its binomial law. Their convolution is $\nu_N$ in the total dimension. Taking $\phi(t)=(Na-t)_+$ proves (1) by (2) and the simplex benchmark.

For strictness when $a>1/N$ and some factor is **not a simplex**, leave that factor for the last replacement. Its test is then $t\mapsto\mathbb E(Na-t-Z)_+$, where $Z$ is binomial on the remaining dimensions and has positive mass at zero. Thus $\phi(1)>0$, and also $\phi(2)>0$ if $Na>2$. The only remaining case in $n\ge3$ with $a\le b$ is $a=b=1/2$ and $N=4$. Then a nonsimplex factor uses at least three homogenized dimensions, so there is only one nontrivial relation in total; (1) is strict by the one-relation proof itself. This completes the stated trichotomy.
