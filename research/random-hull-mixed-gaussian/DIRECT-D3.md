# A direct smooth normal comparison for the smooth Poisson hull

Companion to the [smooth covariance and rank theorem](GRYGIEREK.md). It gives a matching-Gaussian estimate using the finite guards and projected insertion bounds there, together with the general Poisson second-order Poincaré inequality of Schulte and Yukich. No fixed-count result is claimed.

Let $K\subset\mathbb R^d$, $d\ge2$, be a fixed convex body with $C^2$ boundary and everywhere positive Gaussian curvature. Let $\eta$ be Poisson on $K$ of intensity measure $\mu_n=n\,dx$. Write $P(\eta)=\operatorname{conv}\eta$, $a=n^{-1/(d+1)}$, $M=a^{-(d-1)}$, and
$$
 Y(\eta)=\big(nV_1(P(\eta)),\ldots,nV_d(P(\eta)),
             f_0(P(\eta)),\ldots,f_{d-1}(P(\eta))\big),\qquad
 F_n=M^{-1/2}(Y(\eta)-\mathbb E Y(\eta)).
$$
Use the same empty- and deficient-hull convention as the companion. Write $F_n^*$ for the reduction retaining only the first $\lfloor d/2\rfloor$ face coordinates.

**Proposition.** For either $G_n=F_n$ or $G_n=F_n^*$, put $\Sigma_n=\operatorname{Cov}G_n$. Then
$$
 d_3(G_n,N(0,\Sigma_n))\le C_{K,d}\, M^{-1/2}.                       \tag{A}
$$
Here $d_3$ tests $C^3$ functions with all second and third partials bounded in absolute value by one; the Gaussian may be singular. No pre-existing covariance convergence or positive lower variance is needed for (A). Combining with the reduced covariance bounds of the companion gives a matching normal comparison for coordinatewise standardizations too; the covariance lower bound is not used in the smooth comparison itself.

## 1. Difference bounds from persistent guards

Use $D_xY=Y(\eta+\delta_x)-Y(\eta)$ and $D^2_{x,y}Y=D_xY(\eta+\delta_y)-D_xY(\eta)$. Points are understood to be distinct when necessary; the $\mu_n^2$-null diagonal does not affect the estimates below. Put
$$
 s_x=\operatorname{dist}(x,\partial K)/a^2,\qquad
 q=(d+1)/2 .
$$
For $k\ge1$ fixed we will use constants $C_k,c_k>0$ uniform in the deterministic locations and all sufficiently large $n$.

The one-point moment estimate in the companion, §5 (5), remains true after augmenting $\eta$ by one arbitrary deterministic point $y\in K$:
$$
 \mathbb E|D_xY(\eta+\delta_y)|^k+\mathbb E|D_xY(\eta)|^k
 \le C_k e^{-c_k s_x^q}.                                             \tag{B}
$$
To verify this, in the fixed inner normal tube let $p$ be the nearest boundary point to $x$ and treat $x$ as the scaled $(0,s_x)$ insertion of the companion. Its guard events are events for $\eta$ alone. A success at scale $R\ge\max(1,\sqrt{s_x})$, $aR\le c_0$, localizes the increment using the same witnessed guards even after adding $y$: adding a point cannot remove any guard, and any supporting empty halfspace still avoids the original witnesses. The local count increases by at most one and the same deterministic projection bound $C R^{d+1}$ holds for all intensity-scaled intrinsic-volume gains (the coordinates $nV_j$). Thus all local polynomial moments used in the dyadic argument remain unchanged up to constants. The enclosing simplex at depth $s_x$ can also be chosen using $\eta$ alone and forces both increments to be zero. More explicitly, on first-scale success use Cauchy–Schwarz with this interior failure probability $Ce^{-c s_x^q}$ and Poisson moments of the local count. At each subsequent dyadic success use the previous guard failure probability $Ce^{-c R^{d+1}}$ with polynomial moments at this scale. The final available scale has $R\asymp 1/a$ and its failure contributes $Ce^{-c n}$ after the global polynomial bound. All this is uniform in $y$. If $x$ is outside the fixed inner tube, choose a fixed-radius ball inside $K$ centered at $x$ and place there disjoint small boxes at the vertices of an enclosing simplex. The failure probability is $Ce^{-c n}$, while at either input the global bound is $C(n+(1+|\eta|)^d)$ and all its fixed moments are polynomial in $n$. Since $s_x\le\operatorname{diam}(K)/a^2$, this proves (B) outside the tube too.

Consequently, by symmetry and the triangle inequality in the moment bound, $\mathbb E|D^2_{x,y}Y|^k$ obeys each of the two individual depth estimates $C_k e^{-c_k s_x^q}$ and $C_k e^{-c_k s_y^q}$. It also obeys
$$
 \mathbb E|D^2_{x,y}Y|^k\le C_k\exp\!\left(-c_k (|x-y|/a)^{d+1}\right). \tag{C}
$$
Here are details for the geometric choice. At a successful scale $R$ with $s_x\le R^2$ the physical image of the localized box $Q_{C_1R}$ is contained in $B(x,L aR)$ for a fixed $L$: the horizontal displacement is at most $C_1aR$; the vertical displacement from $x$ is at most $(C_1^2+1)a^2R^2\le (C_1^2+1)c_0 aR$. Choose a small fixed $\epsilon>0$ with $\epsilon\operatorname{diam}(K)\le c_0/2$ and $L\epsilon<1/2$. If $\epsilon |x-y|/a\ge2$, choose dyadic $R$ between $\epsilon |x-y|/(2a)$ and $\epsilon |x-y|/a$. If $x$ is outside the tube, its depth estimate already implies (C), as $\operatorname{dist}(x,\partial K)$ is at least a fixed positive constant and $|x-y|\le\operatorname{diam}(K)$. If $x$ is in the tube but $\sqrt{s_x}>R$, depth again implies (C). If $x$ is in the tube and $\sqrt{s_x}\le R$, then $y\notin B(x,L aR)$ and the guard event for $\eta$ gives equality of the increments at $\eta$ and $\eta+\delta_y$, because the two restricted configurations coincide. On its complement, Cauchy–Schwarz with the uniform $2k$-moment from (B) gives (C). If $\epsilon |x-y|/a<2$, absorb the constant exponential into the uniform bound.

Taking a geometric mean of the three separate estimates proves, after decreasing $c_k$,
$$
 \mathbb E|D^2_{x,y}Y|^k
 \le C_k\exp\!\left(-c_k\{s_x^q+s_y^q+(|x-y|/a)^{d+1}\}\right).        \tag{D}
$$
This product-type bound is important because the later integration includes a common second-difference anchor.

## 2. Uniform integrals at boundary scale

For any fixed $c>0$ write $w_c(x)=e^{-c s_x^q}$ and $k_c(x,y)=e^{-c(|x-y|/a)^{d+1}}$. Then
$$
 \int_K w_c(x)\,\mu_n(dx)\le C M,\qquad
 \sup_{x\in K}\int_K w_c(y)k_c(x,y)\,\mu_n(dy)\le C.                  \tag{E}
$$
To see this, pick the fixed tube width $\rho>0$ sufficiently small that the inward normal maps $p\mapsto p+t\nu_p$, $0\le t\le\rho$, are uniformly bi-Lipschitz onto the offset surfaces; compact $C^2$ gives globally Lipschitz $\nu_p$ on the hypersurface, so the Euclidean lower Lipschitz inequality follows already from the triangle inequality for $t\|\nu_p-\nu_{p'}\|$. The usual compact tubular theorem gives the change of variables and uniformly bounded area Jacobians. The area of each offset surface in any ball of radius $b$ about any point is $O_K(b^{d-1})$, uniformly in $t$, by this bi-Lipschitz bound and the original hypersurface's finite chart cover. Indeed, if the intersection is nonempty pick one preimage on $\partial K$; all other preimages stay within a bounded multiple of $b$ of it. The area estimate follows for small balls from the charts and for larger balls from compactness.

The tangential integral of $k_c$ over an offset surface is therefore $O(a^{d-1})$ by summing dyadic annuli in $|x-y|/a$. The depth integral after $t=a^2s$ has mass $O(a^2)$ because $q>0$. Thus the first tube integral has order at most $n a^2=M$, and the second at most $n a^{d+1}=1$. Outside the tube, $w_c\le e^{-c' n}$ and $\mu_n(K)=O(n)$. This proves (E), also with any of the fixed fractional exponents that arise below.

## 3. Evaluation of the Poisson inequality

All coordinates of $G=G_n$ have zero mean and belong to $\operatorname{dom}D$: their second moments are finite by compactness and Poisson count moments, and by (B) and (E) the integral of the second moment of the first difference is finite, in fact $\int \mathbb E|D_xG|^2d\mu_n=O(1)$. Third and fourth moments required below are finite by the same estimates and the finite total intensity. Difference operators multiply the corresponding ones for $Y$ by $M^{-1/2}$, since the centering is a deterministic constant at fixed intensity.

Use [Schulte–Yukich, EJP 2019, Theorem 1.1, inequality (1.6)](https://arxiv.org/pdf/1803.11059v3#page=4), for an arbitrary positive semidefinite Gaussian covariance; our choice $\Sigma_n=\operatorname{Cov}G$ kills the covariance mismatch term. For clarity, after the Cauchy–Schwarz upper bounds on products in the source, it suffices to bound the following two radicands and the third term. Put
$$
 U_i(x)=(\mathbb E|D_xG_i|^4)^{1/4},\qquad
 V_i(x,z)=(\mathbb E|D^2_{x,z}G_i|^4)^{1/4}.
$$
With $m$ the dimension of $G$, the terms are
$$
\begin{aligned}
 T_1&=\sum_{i,j\le m}\int V_i(x,z)V_i(y,z)U_j(x)U_j(y)\,
                       d\mu_n(x)d\mu_n(y)d\mu_n(z),\\
 T_2&=\sum_{i,j\le m}\int V_i(x,z)V_i(y,z)V_j(x,z)V_j(y,z)\,
                       d\mu_n(x)d\mu_n(y)d\mu_n(z),\\
 T_3&=\sum_{i\le m}\int\mathbb E|D_xG_i|^3\,d\mu_n(x).
\end{aligned}
$$
The source's $\gamma_1,\gamma_2$ are at most $\sqrt{T_1},\sqrt{T_2}$ and $\gamma_3=T_3$. For one fixed sufficiently small $c>0$, (B), (D) give
$$
 U_i(x)\le C M^{-1/2} w_c(x),\qquad
 V_i(x,z)\le C M^{-1/2} w_c(x)w_c(z) k_c(x,z).
$$
Since the weights are at most one, the integrands of $T_1,T_2$ are both dominated by
$$
 C M^{-2} w_c(z) [w_c(x)k_c(x,z)] [w_c(y)k_c(y,z)] .
$$
For a fixed $z$ both bracket integrals are bounded uniformly by (E); integration of $w_c(z)$ costs $O(M)$. Therefore $T_1+T_2=O(M^{-1})$. By (B) at $k=3$ and (E), $T_3=O(M^{-3/2}M)=O(M^{-1/2})$. This proves (A), including the cases in which the limiting Gaussian is supported on a proper subspace. The same theorem with a fixed covariance instead incurs the entrywise covariance discrepancy in addition; the companion supplies that discrepancy bound.

## Credit and use

The theorem-level normal-approximation input is the general Schulte–Yukich inequality. They explicitly suggest this smooth Poisson hull setting as a possible application in [Ann. Appl. Probab. 2023, Theorem 4.1 Remark (iv), printed p. 529](https://www.lehigh.edu/~jey0/AAP1822.pdf#page=23). Grygierek's original joint smooth comparison already obtains the logarithmically weaker matching-covariance order, and his post-Theorem-3 open questions motivate the separate covariance theorem. This note evaluates that bound directly in the smooth Poisson hull model, rather than using a model-specific estimate.
