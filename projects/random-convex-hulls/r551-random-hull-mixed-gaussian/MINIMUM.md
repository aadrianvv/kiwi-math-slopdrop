# The sharp minimum wet part for log-concave laws

Research manuscript. The wet-part bound is independent of the fluctuation arguments and strengthens the elementary growth estimate in [the fluctuation proof](LOG-CONCAVE.md).

## 1. Statement and prior boundary

Let $\nu$ be a full-dimensional log-concave probability on $\mathbb R^d$, $d\ge2$ fixed. Write
$$
 v(x)=\inf_{H\ni x}\nu(H),\qquad W_t=\{v\le t\},\qquad w(t)=\nu(W_t)
$$
for closed halfspaces $H$. Then for all sufficiently small $t$, uniformly over these laws,
$$
 \boxed{\quad w(t)\ \ge\ c_d\,t\,(\log\log(1/t))^{d-1}.\quad}
 \tag{1}
$$
The order cannot be improved even for a fixed symmetric full-support density. Thus the minimum order of the expected number of $j$-faces for $n$ iid observations, in every face dimension, is $(\log\log n)^{d-1}$; that of the expected missing sampling probability is $n^{-1}(\log\log n)^{d-1}$. Here and below “minimum order” refers to bounds up to dimension-dependent constants, **not** to a classification of exact optimizers or leading constants.

The example side of the wet-part order is already in [Giannopoulos–Pafis, Lemma 6.10](https://arxiv.org/pdf/2611.29020#page=30): for the product two-sided exponential law they prove $w(t)\lesssim_d t(\log\log(1/t))^{d-1}$. We give a short calculation also for the exponential of the negative maximum norm below. The expected-value deductions use [Pafis, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2612.01179#page=3) and are **not** new mean-to-wet-part comparisons. The main claim of this note is the matching **universal lower bound** (1). For uniform laws on convex bodies, the classical lower bound of [Bárány–Larman, as in Bárány's survey, Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6) is larger: it uses $\log(1/t)$ instead of the iterated logarithm. A bounded prior screen does not certify priority.

Constants below depend only on the dimension. All density statements use the upper semicontinuous log-concave representative.

## 2. Sandwiching nearby depth regions

Put $D_t=\{v\ge t\}$. Write $q_u(t)$ for the upper $t$-tail quantile in direction $u\in S^{d-1}$. Then
$$
 D_t=\bigcap_u\{x:u\cdot x\le q_u(t)\},\qquad
 q_u((d+1)t)\le h_{D_t}(u)\le q_u(t)
 \tag{2}
$$
for small $t$, with $h$ the support function. The stronger lower inequality $q_u(et)\le h_{D_t}(u)$ also follows from [Molchanov–Turin, Theorem 5.5](https://arxiv.org/pdf/2006.02186#page=15) by sandwiching the average-quantile body at level $et$ between $D_{et}$ and $D_t$. The elementary weaker bound suffices here. Indeed the quantiles are well-defined, unique and continuous in $u$ because the projections have interval support and no atoms, with positive mass on every interior interval. The intersection is bounded by the coordinate constraints. It has interior for small $t$: a central affine ball on which the density is bounded below in normalized coordinates exists by the normalization in §3 applied to the whole law, so points in a smaller ball have uniformly positive depth. For the lower support bound suppose that $\{u\cdot x\ge q_u((d+1)t)\}$ misses the intersection. First use the coordinate constraints and compactness to reduce to finitely many defining halfspaces. Helly's theorem would then give at most $d$ constraints excluding the whole test halfspace, impossible since each constraint excludes probability $t$ and the test halfspace has mass $(d+1)t$.

Affinely normalize $B_2^d\subset D_t\subset dB_2^d$ by John's theorem. For each fixed $a\in(0,1)$ there is $C_{d,a}$ such that
$$
 D_{a t}\ \subset\ (1+\epsilon)D_t,\qquad
 \epsilon=C_{d,a}/\log(1/t).
 \tag{3}
$$
To see this, the log of each projected survival function is concave by log-concavity of the measure. From the median $q_u(1/2)$ to $q_u((d+1)t)$ the log drops by $\log(1/(2(d+1)t))$, over distance at most $2d$ by (2) in directions $u,-u$. Hence the next fixed log drop $\log((d+1)/a)$ occurs over distance at most $\epsilon$ uniformly. Thus $h_{D_{at}}(u)\le q_u(at)\le h_{D_t}(u)+\epsilon$; the unit-ball inclusion proves (3).

## 3. Uniformly thick ellipsoids centered at conditional means

For each direction $u$, let $H_u=\{y:u\cdot y\ge q_u(t)\}$, and let $c(u)$ be the conditional mean on $H_u$. It is continuous in $u$ by the quantile continuity and dominated convergence. We claim there is a centered-at-$c(u)$ full-dimensional ellipsoid $E_u$ such that for a fixed $a>0$ independent of the law,
$$
 E_u\subset H_u\cap D_{a t}\subset W_t\cap D_{a t},
 \qquad f(y)\ge a\, t/|E_u|\quad(y\in E_u),
 \tag{4}
$$
where $f$ is the density of $\nu$ and $|\cdot|$ denotes volume.

Here are details. For any full-dimensional log-concave probability density $\rho=M e^{-\varphi}$ with $\min\varphi=0$, normalize the John ellipsoid of $\{\varphi\le1\}$ to the unit ball. Such a positive-density level is a convex body: integrability forces every nonempty superlevel with interior to be bounded, and upper semicontinuity gives attainment of the maximum; interpolation with a positive-volume level gives interior. For $j\ge1$ the level $\{\varphi\le j\}$ lies in the dilation of $\{\varphi\le1\}$ by $j$ about a minimizer. Consequently it lies in $CjB_2^d$, the maximum $M$ is comparable to one by integrating the layers, and the density is bounded below on $B_2^d$. Moreover
$$
 \int_{\{\varphi>J\}} |y|\rho(y)\,dy\lesssim
 \sum_{j\ge\lfloor J\rfloor}(1+j)^{d+1} e^{-j}.
$$
This also proves finiteness of the first moments used above, in any original affine coordinates. For $K=\{\varphi\le J\}$, $J$ a large dimension-only constant, the mean $\bar y$ satisfies $h_K(w)-w\cdot\bar y\ge b_d>0$ for every unit $w$. Indeed the integrand $h_K(w)-w\cdot y$ is at least $1/2$ on the half unit ball, nonnegative on the rest of $K$, and its negative part outside $K$ has arbitrarily small integral by the preceding bound. Thus the ball of radius $b_d$ about $\bar y$ lies in $K$ and its density is bounded below.

Apply this to the conditional probability on $H_u$. Take the ball of **half** that radius at the normalized mean, mapped back to the original coordinates. The larger ball lies in the halfspace and has conditional density bounded below in its chart; any halfspace containing a point of the smaller ball captures a fixed amount of conditional probability by a still-centered half-ball at that point. This gives the depth bound and the density estimate after undoing the affine change, proving (4).

## 4. Projected wet density

Let $\mathrm{pr}:\mathbb R^d\to\mathbb R^{d-1}$ drop the final coordinate, and $K=\mathrm{pr}(D_t)$. Each $x'\in\operatorname{int}K$ occurs as $\mathrm{pr}(c(u))$ for some $u$. Indeed choose $x\in\operatorname{int}D_t$ with this projection (linear projections take the interior of a convex body onto the interior of its image; here one can extend the projected ray slightly then contract toward the interior origin). By (2),
$$
 u\cdot(c(u)-x)>0\qquad(u\in S^{d-1}).
$$
The continuous map $u\mapsto(c(u)-x)/|c(u)-x|$ is homotopic to the identity by normalizing the straight interpolation, whose dot product with $u$ stays positive. It is therefore onto: omitting one point would make it null-homotopic. Take an inverse image of the last coordinate direction.

For any body $L$ in the projected space and point $y$ write $M_L(y)=L\cap(2y-L)$. The projected ellipsoid $\mathrm{pr}(E_u)$ corresponding to this $x'$ is centrally symmetric about $x'$ and lies in $(1+\epsilon) K$ by (3)–(4). Therefore
$$
 |\mathrm{pr}(E_u)|\le |M_{(1+\epsilon) K}(x')|.
$$
The vertical fiber through its center has length at least the volume of $E_u$ divided by its projected volume, since the central length is maximal by symmetry and convexity. The projected wet density hence satisfies
$$
 \int_{\mathbb R}\mathbf1_{W_t}(x',z) f(x',z)\,dz
 \ \ge\ \frac{a t}{|\mathrm{pr}(E_u)|}
 \ \ge\ \frac{a t}{|M_{(1+\epsilon)K}(x')|}.
 \tag{5}
$$
The inequality is pointwise for the specified representative. No measurable selection of a direction as a function of $x'$ is needed.

## 5. The Macbeath integral

The integral estimate below also follows from the uniform wet-part lower bound of [Bárány–Larman, surveyed in Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6), and [Vernicos, Theorem 2](https://arxiv.org/pdf/1207.1142#page=1). In fact, for uniform probability on $L$, symmetry gives $|M_L(y)|\le 2|L|v_L(y)$ by taking a minimum halfspace through $y$. Contraction discards a fraction at most $k\lambda$ of the volume. Thus for $s\in[\sqrt\lambda,s_0]$, the contracted region retains at least a constant times $s(\log(1/s))^{k-1}$ of normalized volume at depth at most $s$, for small $\lambda$. Integrating that bound against $ds/s^2$ proves (6). The new step here is the log-concave wet-density comparison (5) and its use with (3), not the uniform-body lower bound. For completeness, here is a direct volume argument. If $B_2^k\subset L\subset k B_2^k$ then for small $\lambda>0$
$$
 \int_{(1-\lambda)L}\frac{dy}{|M_L(y)|}
 \ \gtrsim_k\ (\log(1/\lambda))^k .
 \tag{6}
$$
The same conclusion holds with any fixed dimensional outer radius in place of $k$. We prove (6) by induction on $k$; the integrals are affine invariant provided contractions are about the transformed center. For $k=1$ integrate the reciprocal of twice the endpoint distance near either end.

Slice in the last coordinate at height $H-h$, where $H$ is its maximum on $L$ and $\sqrt\lambda\le h\le1/2$. Let $S_h$ be the slice and $b_h$ its John center. There is a full $k$-dimensional ball of radius $c_k h$ about $b_h$ in $L$. Indeed if $p$ is a highest point, then $(1-h/H)p$ is the center of such a ball by convexity and $B_2^k\subset L$. In the slice's John coordinates this latter center has norm at most $k-1$. Consequently $b_h$ is a convex combination with coefficient $1/k$ on that center and the rest on another point of the slice (reflect its vector divided by $k-1$ in the John ball). This transfers the inscribed ball with radius diminished by only a fixed factor.

Put $\lambda'=C_k\lambda/h$ with $C_k$ large. The contraction of $S_h$ about $b_h$ by factor $1-\lambda'$ lies in $(1-\lambda)L$: its points have a full ball of radius $c_k h\lambda'$ in $L$, so every unit supporting inequality has slack at least $\lambda$ times the fixed outer radius of $L$. Also for a point $y$ of the slice,
$$
 |M_L(y)|_k\le 2h\, |M_{S_h}(y)|_{k-1}.
$$
The last-coordinate span of this symmetric region is at most $2h$, and its central section is maximal by Brunn–Minkowski and symmetry. The induction hypothesis in the slice's John coordinates applies with $\lambda'\le C_k\sqrt\lambda$, so after integration over the contracted slice the lower bound is $\gtrsim_k h^{-1}(\log(1/\lambda))^{k-1}$. Integrating $h$ from $\sqrt\lambda$ to $1/2$ proves (6). Equivalently, the slice statement bounds the integral over the entire admissible section at each $h$, so no measurability choice of centers is needed.

Integrate (5) over $K$, and rescale $(1+\epsilon) K$ back to $K$. Since $B_2^{d-1}\subset K\subset d B_2^{d-1}$, (6) with $\lambda=\epsilon/(1+\epsilon)$ gives (1).

## 6. A matching fixed law

For $f(x)=c_d e^{-\|x\|_\infty}$ put $r=\|x\|_\infty$ and $a_i=r-|x_i|$. In the centered box of half-lengths $1+a_i$ the density is at least $c_d e^{-r-1}$. Every halfspace through the center contains half the box, so
$$
 v(x)\gtrsim_d e^{-r}\prod_i(1+a_i).
$$
Partition by the signs and the maximizing coordinate, ignoring ties; one $a_i$ is zero and the other $d-1$ vary in $[0,r]$, with Jacobian one together with $r$. Put $L=\log(1/t)$. The tail $r>2L$ costs $O_d(t^2 L^{d-1})$. For $r\le2L$ enlarge the ranges of all free $a_i$ to $[0,2L]$ and integrate first in $r$. For each tuple, wetness requires $e^{-r}\le C_d t/\prod_i(1+a_i)$, so integrating $e^{-r}$ on the admissible half-line costs at most that bound. This gives
$$
 w(t)\lesssim_d t^2 L^{d-1}+t\left(\int_0^{2L}\frac{da}{1+a}\right)^{d-1}
 \lesssim_d t(\log L)^{d-1}.
$$
Together with (1) this proves sharpness. In view of [the fluctuation proof](LOG-CONCAVE.md) the same minimum-order conclusion holds for the individual face variances and the variance of the scaled missing probability, in both sampling models. Those variance deductions depend on that companion, not on a general implication from first moments.
