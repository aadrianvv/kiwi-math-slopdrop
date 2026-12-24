# The linear correction through maximum packing

Use the notation of [the diverging residual degree estimate](endpoint.md). Let $P_k$ be the probability that $k$ uniform independent spanning trees on $[n]$ are edge-disjoint, $m=\binom n2$, $r=m-k(n-1)$ and $B_k=m!/(r!m^{m-r})$.

**Theorem.** Uniformly for $0\le k\le\lfloor n/2\rfloor$,
$$
\log(P_k/B_k)=n\left(\frac p4+\frac12\log\frac{2}{2-p}\right)+o(n),
\qquad p=2k/n.
$$
In particular for even $n$ and $k=n/2$,
$$
\log P_{n/2}=-\binom n2+n\left(\frac14+\frac12\log 2\right)+o(n).
$$

By the preceding estimate it suffices to prove the upper bound along sequences with $c=n-2k$ fixed. Fix a large integer $h>c$ of the same parity, put $b=(h-c)/2$, $i=k-b$, and let $U$ be the unused graph of a uniform packing of $i$ trees. It has $h(n-1)/2$ edges. We prove
$$
\log(P_k/P_i)\le\log(B_k/B_i)+o(n).
\tag{1}
$$
In this proof small-oh with both parameters means first taking the limsup as $n\to\infty$ at fixed $h$, then sending $h\to\infty$. This suffices by the preceding estimate, or directly by taking a sufficiently slowly diverging diagonal sequence of $h$ in (1). In particular we may always suppose $n$ sufficiently large in terms of $h$.

The proof counts orientations of the unused graph. Ignoring acyclicity in each of the last $b$ trees is affordable when $n$ is taken large first. The orientation count gives a penalty for fluctuations in the degrees of $U$. The main step is estimating its expectation to exponential accuracy.

## 1. The tilted law

Put $d_x=\deg_U(x)-h$, $K=h^{11/20}$, and let $\phi$ clip to $[-K,K]$. Write $\psi(z)=\int_0^z\phi(s)\,ds$ and
$$
W=h^{-1}\sum_x\psi(d_x).
$$
We will prove
$$
\log\mathbb E e^{-W}\le -\tfrac n2\log 2+o(n).
\tag{2}
$$
For $0\le\lambda\le1$ let $\mathbb E_\lambda$ use density proportional to $e^{-\lambda W}$ on the original packings. Uniformly in $\lambda$ we have $\mathbb E_\lambda W\le\mathbb E W=O(n)$ by monotonicity and the original degree variance. In particular the density is at most $e^{O(n)}$ by Jensen.

Here and below graph letters also denote adjacency matrices. Except on an event of original probability at most $\exp(-\Omega(nh^{1/10}))$, we have
$$
\left|\sum_{x,y} (U_{xy}-h/n) u_x v_y\right|\le C n K
\quad (|u_x|, |v_y|\le1).
\tag{3}
$$
Indeed optimize at signs, combine the two coefficients for each unordered edge, and separate positive and negative coefficients. Negative association under the original strongly Rayleigh unused law permits the independent Bernstein bound on each group, since each exponential moment is bounded by the product of the individual exponential moments. The variance parameter is $O(nh)$ and the diagonal contributes at most $h$. Sum over $4^n$ choices of signs. Thus (3) also holds with exponentially small failure probability under the tilted law.

We record the degree tail estimate under this tilt. For every fixed $j,A>0$ and a sufficiently large absolute $C$,
$$
\mathbb E_\lambda[|d_x|^j\mathbf1_{\{|d_x|>CK\}}]=O_{j,A}(h^{-A}).
\tag{4}
$$
To see this, first give the original law an external field $e^{s\deg_U(x)}$, which preserves strong Rayleigh. Conditioning one edge to be present or absent gives laws coupled by a single swap by [Pemantle and Peres, Proposition 2.2](https://arxiv.org/abs/1108.0687). The tilt changes by a factor at most $\exp(4K/h)$ on a swap. Therefore each edge probability, and hence the mean degree, changes by at most that factor in either direction when the tilt is added to this external field. Indeed the odds ratio equals the ratio of conditional expectations of the tilt given presence and absence, which the coupling bounds pointwise in both directions. The derivative in $s$ of either log moment generating function for the degree is the corresponding mean degree. For $|s|\le1$ the original mean in the field is $O(h)$, since the degree is a Bernoulli sum. Integrating gives
$$
\log\mathbb E_\lambda e^{s d_x}\le C_0(hs^2+K|s|).
$$
Chernoff and integration give (4).

## 2. Linearizing the conditional tree law

Let $T$ be the last of the $i$ trees, $G=U+T$, $t_x=\deg_T(x)-2$, $a=d+t$, $z_x=\phi(a_x)$, $\bar z=n^{-1}\sum_x z_x$. The vector $a$ depends only on $G$. Given $U$, exchangeability still gives
$$
\mathbb E_\lambda[\deg_T(x)\mid U]=(n-1-\deg_U(x))/i\le4.
\tag{5}
$$
Given $G$, the untilted law of $T$ is uniform on its spanning trees. Let $\nu$ be the spanning tree law on $G$ with edge weights
$$
w_{xy}=\exp(\lambda(z_x+z_y)/h).
$$
The true conditional law $\rho$ under the tilt has density relative to $\nu$ proportional to $e^{-R}$, where
$$
R=\frac{\lambda}{h}\sum_x[\psi(a_x-t_x)-\psi(a_x)+z_xt_x].
\tag{6}
$$
Every bracket is nonnegative and at most $\min(t_x^2/2,2K|t_x|)$.

We first estimate $\mu_x=\mathbb E_\nu\deg_T(x)$, which is a function only of $G$. We claim
$$
\mathbb E_\lambda\sum_x\left|\mu_x-2-
\frac{d_x+\lambda(z_x-\bar z)}{h}\right|
=O(nK^2/h^2).
\tag{7}
$$
This compares $\mu$ to the actual sampled $U$. In calculations proving (7), write $\|v\|_*=\mathbb E_\lambda\sum_x|v_x|$, and $\bar v=n^{-1}\sum_x v_x$. From (3) and (4), for any possibly random vector $v$ with entries bounded by $C(K+|d_x|)$,
$$
\left\|Uv/h-\bar v\mathbf1\right\|_*=O(nK^2/h).
\tag{8}
$$
Indeed truncate at a large multiple of $K$, using (4) and $\deg_U(x)=h+d_x$ to bound the omitted part even after multiplication. For the bounded part use (3) by duality.

Write $D_x=\sum_{y\sim_U x}w_{xy}=h+\delta_x$ and let $U_w$ denote weighted adjacency on $U$. Taylor expansion and (8) give
$$
\delta=d+\lambda(z+\bar z\mathbf1)+e,\qquad
\|e\|_*=O(nK^2/h),\qquad |\delta_x|\le C(K+|d_x|).
\tag{9}
$$
In fact the linear term in $D_x$ is $\lambda[(1+d_x/h)z_x+(Uz)_x/h]$. Also
$$
\|U_w\delta/h-2\lambda\bar z\mathbf1\|_*=O(nK^2/h)
$$
by (8) with $v=\delta$, (9), $\bar d=-h/n$ and $|w_{xy}-1|=O(K/h)$.

For the weighted Laplacian $L$ of $G$, apply $L^{-1}\succeq 2I/h-L/h^2$ on constants-perpendicular. The mean degree at $x$ is the sum of weighted effective resistances (weight times resistance) at incident edges. Retain only edges in $U$. With $J_x$ the weighted degree in the sampled $T$, this gives
$$
\mu_x\ge 2D_x/h-
\frac{D_x\delta_x+(U_w\delta)_x+2\sum_{y\sim_U x}w_{xy}^2+
D_x J_x+(U_wJ)_x}{h^2}.
$$
The last three numerator terms have total expected size $O(nh)$ by (5), and the sum of $\delta_x^2$ has expectation $O(nK^2)$ by (4). Inserting (9) gives the desired bound on the negative part in (7). The signed sum inside (7) before taking absolute values is $-1$, proving the claim. In particular
$$
\mathbb E_\lambda\sum_{\mu_x>4}\mu_x=O(nK^2/h^2)
\tag{10}
$$
by (4) since $K=o(h)$.

To compare $\rho$ and $\nu$, write $I=D_{\rm KL}(\rho\Vert\nu)$ and $M=h^{1/10}$. We have
$$
\mathbb E_\lambda I=O(nh^{-27/20}).
\tag{11}
$$
Indeed, let $R_0$ replace each $t_x$ in (6) by its clipping to $[-M,M]$. By convexity $0\le R_0\le R$. Each degree under $\nu$ is a Bernoulli sum by weighted matrix-tree. On vertices with $\mu_x\le4$, the expected remainder under $\nu$ is smaller than every inverse power of $h$ per vertex. On the others bound it by $O(K\mu_x/h)$ and use (10). Thus
$$
\mathbb E_\lambda\mathbb E_\nu(R-R_0)=O(n K^3/h^3).
$$
For any statistic $Y$ with Hamming Lipschitz constant $l$ on tree edge sets (with an extension to all subsets),
$$
|\mathbb E_\rho Y-\mathbb E_\nu Y|\le C l\sqrt{n I}.
\tag{12}
$$
This follows by [Pemantle and Peres, Theorem 3.1](https://arxiv.org/abs/1108.0687) for the weighted tree law and the entropy inequality. Explicitly its two-sided tail gives $\log\mathbb E_\nu e^{s(Y-\mathbb E_\nu Y)}\le C s^2 l^2 n$, by symmetrizing with an independent copy and summing the even moments from the tail. Apply Jensen after changing measure and optimize over $s$. Now $R_0$ is $O(M/h)$-Lipschitz by the unit Lipschitz bound on $\phi$, and
$$
I\le\mathbb E_\nu R-\mathbb E_\rho R
\le\mathbb E_\nu(R-R_0)+O((M/h)\sqrt{n I}).
$$
Absorb half of $I$ and average, proving (11).

## 3. Evaluating the penalty

Apply (12) to $\sum_x z_xt_x$, with Lipschitz constant $2K$, and average. By (11) this costs $o(n)$. Thus by (7)
$$
\mathbb E_\lambda\sum_x z_x t_x
=\frac1h\mathbb E_\lambda\sum_x z_x(d_x+\lambda(z_x-\bar z))+o(n)
\le 2(1+\lambda)\mathbb E_\lambda W+o(n).
\tag{13}
$$
In the inequality we dropped the nonpositive mean correction and replaced $z_x$ by $\phi(d_x)$, costing $O(nK/h)$ by (4), (5) and $|z_x-\phi(d_x)|\le|t_x|$. Use $\phi(s)^2\le s\phi(s)\le2\psi(s)$. By (5),
$$
\mathbb E_\lambda\sum_x\phi(d_x)t_x
=-\frac1i\mathbb E_\lambda\sum_x\phi(d_x)(d_x+1)=o(n).
\tag{14}
$$

The difference of the two left sides is at least $n-o(n)$. Here are details. The tree law $\nu$ satisfies
$$
\mathbb E_\lambda\sum_x\operatorname{Var}_\nu(t_x)\ge n-o(n).
\tag{15}
$$
Use the compression argument of [the preceding estimate, equation (5)](endpoint.md) with weighted stars. On constants-perpendicular the weighted Laplacian dominates $L_U/2$. Its spectral space below $h/4$ thus has expected dimension $O(nK^2/h^2)$ by (4) and $\mathbb E_\lambda\operatorname{tr}(L_U-hI)^2=O(nK^2)$. The second eigenvalue of any weighted star is at most two, and the sum of the normalized star matrices is still $2I$. More explicitly, compress the normalized star matrices to eigenvalues of the Laplacian at least $h/4$. The top eigenvalue of each compression is at most one and every other eigenvalue is at most $8/h$. Their traces sum to at most $2n$. Hence the sum of traces of squares $\sum_x\operatorname{tr}((P K_x P)^2)$ is at most $n+16n/h$. Removing the compression costs in expectation $O(nK^2/h^2)$ by the preceding estimate, proving (15).

For vertices with $|a_x|\le K/2$ and $\mu_x\le4$,
$$
(z_x-\phi(d_x))t_x\ge\min(t_x^2,M^2),
$$
since $M<K/2$ for large $h$. Elsewhere the left side is nonnegative. The good vertices depend only on $G$. On them the truncation costs $o(n)$ in total under $\nu$ by bounded mean Bernoulli tails. The omitted conditional variances on $\mu_x>4$ cost $o(n)$ by (10), and the expected number of vertices with $|a_x|>K/2$ is $o(n)$ by $\mathbb E_\lambda W=O(n)$ and $\sum_x |t_x|\le4n$. Finally transfer the sum of truncated squares on the good vertices from $\nu$ to $\rho$ by (12) with Lipschitz constant $O(M)$, costing $o(n)$ by (11). This proves the claimed difference.

Consequently $\mathbb E_\lambda W\ge n/(2(1+\lambda))-o(n)$ uniformly. Integrate the derivative of $\log\mathbb E e^{-\lambda W}$ to obtain (2).

## 4. Counting orientations

For a fixed $U$, independently mark each edge unused with probability $c/h$, or orient it in each of the two directions with probability $b/h$ each. Put $\mathcal E$ for the event that the outdegrees are $b$ except at vertex $1$ where the outdegree is zero. We prove
$$
\mathbb E \Pr_U(\mathcal E)\le
\exp\left(-\tfrac n2\log(\pi h)+o(n)\right)
\tag{16}
$$
where the outside expectation uses the **original** packing law. By (3) we can discard its exceptional event, since $h^{1/10}/\log h\to\infty$ and all conditional probabilities are at most one. In particular on the good event
$$
\sum_x |d_x|\le C n K.
\tag{17}
$$

Extract the outdegree coefficient on circles with log radii $s_x=-2\phi(d_x)/h$. The log of the prefactor, namely the log of the generating polynomial at these radii minus the target dot product with $s$, is at most
$$
\frac bh\sum_x d_x s_x + b s_1+
\frac18\sum_{xy\in U}(s_x-s_y)^2+o(n).
$$
Indeed expand each log factor $\log(c/h+(b/h)(e^{s_x}+e^{s_y}))$ through degree two. The quadratic differs from the unbiased two-way expression by $O_c(\|s\|_\infty^2/h)$ per edge, and the cubic remainder is $O(\|s\|_\infty^3)$. Both total errors are $o(n)$ since $K^3/h^2=o(1)$. By (3), $s^t U s\ge-O(n K^3/h^2)$, and (17) allows replacing the degree weights in the diagonal term by $h$ at the same cost. Since $2b/h=1-c/h$ and $t\phi(t)-\phi(t)^2/2=\psi(t)$, the prefactor is at most $\exp(-W+o(n))$.

It remains to bound the absolute Fourier integral of the normalized factors. Write $v_x=e^{\mathrm i\theta_x}$ with independent uniform angles. Each normalized edge factor has the form $\alpha_0+\alpha_x v_x+\alpha_y v_y$ with nonnegative weights summing to one and $\alpha_x,\alpha_y=1/2+O_c(K/h)$. By squaring the absolute value and retaining just their mutual term its modulus is at most
$$
\exp\left(-(1-o(1))|v_x-v_y|^2/8\right).
$$
Thus the product is at most $\exp(-(1-o(1))v^*L_Uv/8)$.

We give a low-rank bound to keep the exact constant in the integral. Put $\eta=h^{-1/10}$. By (17), at most $O(nK/(\eta h))$ vertices have degree below $(1-\eta)h$. Also the adjacency matrix has at most $n/(\eta^2h)$ eigenvalues above $\eta h$, since $\operatorname{tr} U^2=h(n-1)$. On the intersection of the subspace vanishing at those vertices and the orthogonal complement of those eigenvectors, $L_U$ has Rayleigh quotient at least $(1-2\eta)h$. By min-max there is an orthogonal projection $P$ of rank $O(n h^{-7/20})$ with
$$
v^*L_Uv\ge(1-2\eta)h\|v-Pv\|^2.
$$
Cover the radius-$\sqrt n$ ball in its complex range by a net of mesh $\sqrt n/h$ and cardinality at most $(1+2h)^{2\operatorname{rank}P}=\exp(o(n))$. For the point $z$ nearest $Pv$, $\|v-Pv\|^2\ge\|v-z\|^2-n/h^2$. Bound by summing over net points, and integrate each factor separately. Uniformly for complex $\zeta$,
$$
\int_{-\pi}^{\pi} e^{-(1-o(1))h|e^{\mathrm i\theta}-\zeta|^2/8}
\,\frac{d\theta}{2\pi}\le (1+o(1))\sqrt{2/(\pi h)}.
$$
Indeed rotate $\zeta$ to the nonnegative axis. Outside $\big||\zeta|-1\big|\le h^{-1/4}$ the integral is exponentially small in $\sqrt h$. Inside this interval use $|e^{\mathrm i\theta}-\zeta|^2=(1-|\zeta|)^2+2|\zeta|(1-\cos\theta)$ and the Gaussian integral on $|\theta|\le h^{-1/4}$, bounding the rest exponentially. Consequently the Fourier factor costs at most $(2/(\pi h))^{n/2}\exp(o(n))$. Together with (2) and the exponentially small exceptional event this proves (16).

## 5. Completion

Orient each of the last $b$ trees towards vertex $1$. A valid orientation with unused marks has probability $(b/h)^{b(n-1)}(c/h)^{c(n-1)/2}$ (use $0^0=1$). The labels of the $b$ outgoing edges at each nonroot vertex can be assigned in $b!$ ways. This encodes every completion injectively. Dividing by $n^{b(n-2)}$, taking the expectation over $U$ and using (16), we get
$$
\begin{aligned}
\log(P_k/P_i)\le {}&
(n-1)\left[\log b!+b\log(h/b)+(c/2)\log(h/c)\right]\\
&-b(n-2)\log n-\tfrac n2\log(\pi h)+o(n).
\end{aligned}
$$
Stirling cancels the last logarithmic correction since $2b=h-c$, leaving
$$
(n-1)\left[b\log(h/n)-b+(c/2)\log(h/c)\right]+o(n),
$$
where $b\log n=o(n)$ for fixed $h$ and $c\log(h/c)=0$ when $c=0$. Stirling for the two factorials in $B_k/B_i$ gives precisely this expression. This proves (1) and the theorem.
