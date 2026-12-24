# Exact leading facet asymptotics for block-beta random polytopes

For integers $d_i\ge1$ ($1\le i\le m$), $d=\sum_i d_i\ge2$, and **arbitrary real** $\beta_i>-1$, take independent block coordinates in $B_2^{d_i}$ with density proportional to $(1-|x|^2)^{\beta_i}$. Let $P_n$ be the convex hull of $n$ independent such product samples. Define
$$
 D_i=\frac{d_i+1}{2},\qquad s_i=D_i+\beta_i,\qquad
 \alpha_i=\frac{d_i-1}{2s_i},\qquad
 \alpha=\max_i\alpha_i,\qquad S=\{i:\alpha_i=\alpha\},\qquad h=|S|.
$$
Thus $0\le\alpha<1$ and $\alpha_i=(k_i-1)/(k_i+1)$ for the beta-adjusted dimension $k_i=(d_i+\beta_i)/(1+\beta_i)$.

**Theorem.** With the explicit positive finite constant (9) below,
$$
 \mathbb E f_{d-1}(P_n)\sim c_{\beta,\mathbf d}\, n^\alpha(\log n)^{h-1}.
 \tag{1}
$$
For each $0\le j<d$, $\mathbb E f_j(P_n)\asymp n^\alpha(\log n)^{h-1}$. The same facet equivalent holds with a Poisson sample size of mean $n$.

[Besau, Gusakova and Thäle (BGT), arXiv:2411.19163, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2411.19163#page=5) prove the facet order for $\beta_i\ge0$, with general face-order results in a dimension range and all face orders in the uniform case. In the numbering of [their §5](https://arxiv.org/pdf/2411.19163#page=34), the theorem gives Conjectures 5.2 and 5.4, the fixed-parameter limiting constant of Open Problem 5.3 in integral form, and Conjecture 5.7. The Poisson comparison in order already follows by concentration from their established facet order within its range. No statement about fluctuation theory or a closed gamma-function formula is intended.

## 1. Oriented facet integral

We describe a change of variables keeping all positive block normal weights, rather than restricting one of them to dominate. For a direction in each block, call $z_i$ the height below support one in that direction. Its density on $0<z<2$ is
$$
 Q_i(z)=b_i[z(2-z)]^{s_i-1},\qquad
 b_i=(2^{2s_i-1}\mathrm B(s_i,s_i))^{-1}.
$$
Given that height, transverse coordinates have law $\sqrt{z(2-z)}\,Z_i$, where $Z_i$ has the same beta parameter in a ball of dimension $d_i-1$. In dimension one the transverse vector has no coordinates. This is immediate by slicing the block density. Use independent copies of these laws for all blocks and anchors.

For $r=(r_1,\ldots,r_m)>0$ let
$$
 W(r)=\Pr\left\{\sum_i r_i z_i\le1\right\}.
$$
Let $B(r)$ be the following integral:
1. Take $d$ labeled rows, each with heights $z_i$ constrained by $\sum r_i z_i=1$ and measure $\prod_i Q_i(z_i)\,dz_i$ **on that equation**. This means solving for any one height, say $z_j$, omitting $dz_j$ and multiplying by $1/r_j$; retain only heights in $(0,2)$.
2. Form the square matrix $Y$ with each row given by the concatenated blocks $(z_i,\sqrt{z_i(2-z_i)}\,Z_i)$. Integrate $\mathbb E_Z|\det Y|$ with the $d$ row measures just specified.

Write $\omega=\prod_i|\mathbb S^{d_i-1}|$, with ordinary surface measure, including $|\mathbb S^0|=2$. Then for $n>d$,
$$
 \mathbb E f_{d-1}(P_n)=
 \omega\binom nd\int_{(0,\infty)^m} B(r)(1-W(r))^{n-d}
                                     \prod_i r_i^{d_i-1}\,dr .
 \tag{2}
$$
The same integral with $\omega$ but without the binomial and empty-side probability equals **two**.

Here is a normalization check. For $d$ anchors with a joint density use the oriented hyperplane $u\cdot x=t$, $|u|=1$, with the cap on the side $u\cdot x\ge t$. The joint integration in ordinary sphere measure $du$, $dt$, and the $d$ induced hyperplane measures has Jacobian $(d-1)!$ times the anchor simplex $(d-1)$-volume, counting both normals. Indeed in local orthonormal sphere coordinates, variations of the anchors within the plane use tangent orthonormal bases; their normal variations are $dt-x_\ell\cdot du$ for each anchor $\ell$. The remaining Jacobian is the absolute determinant with rows $(1,-x_{\ell,\mathrm{tan}})$, exactly the stated factor. This is the hyperplane Blaschke–Petkantschin change of variables. Almost surely the anchors are affinely independent. The identity applies to nonnegative densities by ordinary change of variables and Tonelli, with no bound on the density required.

Let $u_i$ denote the block of $u$ and $a_i=|u_i|>0$ (ignore the null coordinate directions). Put $\delta=\sum_i a_i-t>0$ for an interior cutting plane. The anchor coordinates measuring heights from support and transverse displacements are an isometric change of origin and frame. The plane now has distance $\delta$ from zero, so its simplex Jacobian equals $|\det Y|/\delta$. Set $r_i=a_i/\delta$. Equivalently, take block polar coordinates of $u/\delta$, whose norm is $|r|=1/\delta$. Thus after integrating out the block directions by rotational symmetry the measure $du\,dt$ contributes $\omega |r|^{-d-1}\prod r_i^{d_i-1}dr$. Each hyperplane anchor measure, in height coordinates, contributes $|r|$ times the equation measure above since the gradient of $\sum_i r_i z_i$ has norm $|r|$. These factors and the extra $|r|$ from the simplex Jacobian cancel the radial denominator. Planes with no slice contribute nothing. This proves the two-orientation identity. For $n>d$ each facet uses precisely one orientation with empty cap, and the remaining points give $(1-W(r))^{n-d}$, proving (2).

## 2. Scaled slices, including unbounded densities

Split into regions indexed by $L=\{i:r_i\ge1\}$. In the region $L=\varnothing$, $W$ is bounded below by the fixed probability that all heights are at most $1/(2m)$, and (2) is exponentially small by the two-orientation identity.

For $L\ne\varnothing$ write $\theta_i=1/r_i$ for $i\in L$, $\rho_i=r_i$ for $i\notin L$. Define $W_L(\theta,\rho)$ and $B_L(\theta,\rho)$ as in §1, with these changes:

* Use the inequality or equation
$$
                 \sum_{i\in L}z_i+\sum_{i\notin L}\rho_i z_i\le1
                 \qquad\text{or}\qquad
                 \sum_{i\in L}z_i+\sum_{i\notin L}\rho_i z_i=1.
$$
In the equation measure solve for any $i\in L$, so the Jacobian factor is one.
* For $i\in L$ replace the original row density and block of the determinant by
$$
  Q_{i,\theta_i}(z)=b_i[z(2-\theta_i z)]^{s_i-1},\qquad
  (z,\sqrt{z(2-\theta_i z)}\,Z_i).
$$
Here $0<z\le1$; the value one must be included for a single-block slice. The scaled densities are not renormalized. For $i\notin L$ keep the original formulas on $0<z<2$.

These definitions make sense also at $\theta_i=0$. Changing each large height variable from $z$ to $r_i z$ in §1 gives
$$
 W(r)=\left(\prod_{i\in L}r_i^{-s_i}\right)W_L,\qquad
 B(r)=\left(\prod_{i\in L}r_i^{-d s_i-D_i}\right)B_L.
 \tag{3}
$$
Indeed, the determinant contributes one power $r_i^{-1}$ and $d_i-1$ powers $r_i^{-1/2}$ per large block. The independent $d$ row densities contribute $r_i^{-d s_i}$, including the solved height by its equation Jacobian.

Uniformly for $\theta\in[0,1]^L$ and $\rho\in(0,1)^{L^c}$ we have
$$
 0<c\le W_L\le C,\qquad
         c B_L(0,\rho)\le B_L(\theta,\rho)\le C B_L(0,\rho).
 \tag{4}
$$
For $W_L$ bound the scaled density by constant multiples of $z^{s_i-1}$, using $s_i>0$, and restrict all heights to $(0,1/(2m))$ for the lower bound. This also proves continuity in $\theta$ by dominated convergence. The same density comparison applies on the equations for $B_L$; care is needed with the determinant.

Fix the height array. The determinant is a polynomial in the transverse variables $Z$, with at most one entry from any given block and row in each monomial. Distinct monomials are orthogonal in $L^2$: a coordinate appearing in only one has symmetric sign. Each monomial coefficient at $\theta$ is its coefficient at zero multiplied by the product of the radius ratios for the transverse entries of that monomial. Indeed the remaining terms in the determinant expansion use just the unchanged height columns. Each ratio lies in $[1/\sqrt2,1]$. Consequently the $L^2$ norms are comparable uniformly at every height array. The $L^1$ and $L^2$ norms are themselves uniformly equivalent on this fixed finite-dimensional space of polynomials in the bounded transverse variables, whose product law is fixed and has positive density in its open balls. This includes the case of no transverse variables. Thus $\mathbb E_Z|\det Y|$ is uniformly comparable, proving (4).

The crucial consequence is
$$
 \int_{(0,1)^{L^c}} B_L(0,\rho)\prod_{i\notin L}\rho_i^{d_i-1}\,d\rho<\infty .
 \tag{5}
$$
In fact restrict the two-orientation identity to $1\le r_i\le2$ for all $i\in L$ and $0<r_i<1$ otherwise, and use (3) and the **lower** comparison in (4). This avoids a pointwise boundedness assumption near singular small-block endpoints. For almost every $\rho$ the comparison before height integration now supplies an integrable majorant, so $B_L$ is continuous in $\theta$ on the whole closed cube by dominated convergence. It is also positive: the row vectors have positive density on an open portion of the scaled affine hyperplane, which does not pass through zero, so $d$ such vectors need not be linearly dependent.

## 3. Leading constant

Put $t_i=s_i\log r_i$ for $i\in L$, $T=\sum_{i\in L}t_i$, $\lambda=d-\alpha>0$. Write $d\mu_L(\rho)=\prod_{i\notin L}\rho_i^{d_i-1}d\rho$. By (3), the $L$ region in (2), apart from $\omega\binom nd$, is
$$
 \frac{1}{\prod_{i\in L}s_i}
 \int_{(0,1)^{L^c}}\int_{[0,\infty)^L}
 e^{-\sum_{i\in L}(d-\alpha_i)t_i}B_L(\theta,\rho)
 \left(1-e^{-T}W_L(\theta,\rho)\right)^{n-d}\,dt\,d\mu_L(\rho),
 \quad \theta_i=e^{-t_i/s_i}.
 \tag{6}
$$
This uses $d s_i+D_i-d_i=(d-\alpha_i)s_i$. Let $J=S\cap L$, $j=|J|$. If $j=0$ the integral is $O(n^{-\lambda-\eta})$ for some $\eta>0$: use
$$
 (1-e^{-T}W_L)^{n-d}\le e^{-c n e^{-T}}\le C_\eta n^{-\lambda-\eta}e^{(\lambda+\eta)T}
$$
for $n\ge2d$, taking $\eta<\min_{i\in L}(\alpha-\alpha_i)$, and use (4)–(5).

When $j>0$, set $T_0=\sum_{i\in L\setminus J}t_i$ and $z=\sum_{i\in J}t_i$. The $J$ variables have measure $z^{j-1}dz/(j-1)!$ times uniform probability on their simplex of proportions (a point when $j=1$). Substitute $y=n e^{-T}$; then
$$
 z=\log n-T_0-\log y,\qquad
 e^{-\lambda z}|dz|=n^{-\lambda}e^{\lambda T_0}y^{\lambda-1}dy,
 \qquad 0<y<n e^{-T_0}.
 \tag{7}
$$
For fixed remaining $t_i$, $y>0$ and almost all proportions, $z/\log n\to1$ and all $t_i$ for $i\in J$ tend to infinity. Thus $\theta$ tends to $\theta^*$ with zeros on $J$ and $\theta_i^*=e^{-t_i/s_i}$ on $L\setminus J$. After division by $n^{-\lambda}(\log n)^{j-1}$ the transformed integrand is dominated, up to fixed factors, by
$$
 B_L(0,\rho)
 e^{-\sum_{i\in L\setminus J}(\alpha-\alpha_i)t_i}
 y^{\lambda-1}(1+|\log y|)^{j-1} e^{-cy},
 \tag{8}
$$
integrable by (5); here $0\le z\le\log n+|\log y|$. Dominated convergence gives the limit, integrating $y$ with the factor $e^{-y W_L(\theta^*,\rho)}$. Since $\binom nd\sim n^d/d!$, only $J=S$ survives at the highest log degree. This gives
$$
\boxed{\displaystyle
 c_{\beta,\mathbf d}=
 \frac{\omega\,\Gamma(d-\alpha)}{d!\,(h-1)!}
 \sum_{L\supseteq S}\frac{1}{\prod_{i\in L}s_i}
 \int_{(0,1)^{L^c}}\!\int_{[0,\infty)^{L\setminus S}}
 e^{-\sum_{i\in L\setminus S}(\alpha-\alpha_i)t_i}
 \frac{B_L(\theta^*,\rho)}{W_L(\theta^*,\rho)^{d-\alpha}}\,dt\,d\mu_L(\rho).
} \tag{9}
$$
Use value one for empty products and point masses for empty parameter blocks. Every term is finite and positive. The formula uses only the model parameters and finite-dimensional integrals; there is no limit in its definition. For example, on the uniform square $s_1=s_2=1$, $S=L=\{1,2\}$, $W_L(0)=1/8$, $B_L(0)=\tfrac1{16}\int_0^1\int_0^1|x-y|\,dx\,dy=1/48$, giving $c=8/3$.

## 4. Lower-dimensional faces and Poisson samples

It remains to show that vertices already have at least the order in (1). For a random point $X$ put $h_i=1-|X^{(i)}|$ and take a unit direction $u_i$ along the block $X^{(i)}$, ignoring null events. The cap through $X$ given by
$$
 \sum_{i=1}^m \frac{1-u_i\cdot x^{(i)}}{m h_i}\ \le\ 1
$$
has probability at most $C\prod_i h_i^{s_i}$, since each summand is nonnegative, and the block upper-cap probabilities have that power by §1 (increase the constant for $m h_i\ge1$). If $\prod_i h_i^{s_i}\le1/(2Cn)$, the other $n-1$ points miss that cap with probability at least $1/2$, so $X$ is a vertex with at least that conditional probability.

For $i\in S$, the radial deficits $h_i$ have densities comparable to $h_i^{\beta_i}$ on $(0,1/2)$ by polar coordinates. Hence the independent variables $x_i=-s_i\log h_i$ there have densities comparable to $e^{-(1-\alpha)x_i}$ for $x_i>s_i\log2$, since $(1+\beta_i)/s_i=1-\alpha$. Restrict their sum to $[\log(2Cn),\log(2Cn)+1]$; the remaining factors $h_i^{s_i}$ are at most one. The simplex slab volume gives event probability $\gg n^{-(1-\alpha)}(\log n)^{h-1}$. Multiplication by $n/2$ proves the vertex lower bound. Almost surely the hull is simplicial and full-dimensional, so
$$
 \frac{f_0(P_n)}{j+1}\le f_j(P_n)\le \binom d{j+1}f_{d-1}(P_n)
$$
by incidences. This proves all the stated orders.

For an independent Poisson size of mean $n$, on the event that the size is within $n^{2/3}$ of $n$ the equivalent (1) at that size divided by the equivalent at $n$ tends uniformly to one. The complementary expectation is negligible by the Poisson tail bound, Cauchy–Schwarz and the polynomial bound $O((1+\mathrm{size})^d)$ on every face count. This proves the claimed equivalent, irrespective of any bounded convention at sizes at most $d$. $\square$

The result concerns each fixed parameter vector. Formula (9) makes the dependence on critical ties explicit; no uniformity as a tie appears or as $\beta_i$ approaches an endpoint is claimed. A targeted search for subsequent work on the BGT block-beta questions did not locate the same fixed-parameter formula or full negative-parameter range. Priority is provisional.
