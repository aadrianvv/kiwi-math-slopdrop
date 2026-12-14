# Sharp monic norms for exponentials of logarithmic potentials

Companion to [the complex endpoint Nikolskii inequality](PROOF.md). The weighted version admits a single deformation proof, replacing the separate interior and boundary variations. No regularity of the measure generating the potential is needed.

## Theorem

Let $\sigma$ be normalized arclength on the unit circle $\mathbb T$, and $\mu$ any finite positive Borel measure there of mass $S>0$. Put
$$
 w_\mu(z)=\exp\!\left(\int_{\mathbb T}\log|z-\xi|^2\,d\mu(\xi)\right)
 \quad (z\in\mathbb T)
$$
with $\exp(-\infty)=0$. For each integer $m\ge0$,
$$
 h_m(\mu):=
 \min_{\deg P=m,\ P\ {\rm monic}}\int |P|^2w_\mu\,d\sigma
 \ \le\
 \boxed{\displaystyle\frac{\Gamma(m+1)\Gamma(m+2S+1)}{\Gamma(m+S+1)^2}} .
 \tag{1}
$$
Equality holds precisely when $\mu=S\delta_\omega$ for some $\omega\in\mathbb T$.

This is equivalently a bound for the ratio of consecutive Toeplitz determinants $D_{m+1}(w_\mu)/D_m(w_\mu)$, where $D_k$ is the Gram determinant of $1,\ldots,z^{k-1}$ in the weighted norm, $D_0=1$: orthogonalization gives that identity. The one-point weight is classical, see [Szegő–Askey polynomials, DLMF (18.33.13)–(18.33.14)](https://dlmf.nist.gov/18.33.iv). The assertion here is the extremum of each **ratio**, not simply a bound for a determinant.

In particular (1) applies to
$$
 w(z)=\prod_j |z-\alpha_j|^{2s_j},\qquad |\alpha_j|\le 1,\quad s_j>0,\quad \sum_j s_j=S
$$
for any finite list. Use $s_j\delta_{\alpha_j}$ for a boundary point; for an interior point use $s_j$ times its harmonic measure on $\mathbb T$. Indeed the Poisson integral in $\xi$ of $\log |z-\xi|^2$ at $\alpha$ equals $\log|z-\alpha|^2$ for $|z|=1$ and $|\alpha|<1$ (apply the Poisson formula first to $\log|1-r\bar z\xi|^2$ and take $r\uparrow1$, using convergence in $L^1$ of the boundary data, immediate by domination near the logarithmic singularity). Thus equality in the product version requires every $\alpha_j$ to be the same unit point.

## Proof

The logarithmic kernel has uniformly bounded absolute integral in $z$ against $\sigma$, and mean zero. Hence $0<w_\mu\le 4^S$ almost everywhere with $\int\log w_\mu\,d\sigma=0$. The maximum $H_m$ of $h_m$ exists by weak compactness of the measures of mass $S$. Indeed, truncating the logarithm from below at $-A$ gives continuous potentials under weak convergence, and the $L^1(d\sigma)$ truncation error tends to zero uniformly in $\mu$ by rotation invariance and Fubini. Exponentiation is Lipschitz on $(-\infty,S\log4]$, so the weights are continuous in $L^1$; all fixed-order Gram matrices are continuous and positive definite.

For any fixed measure, let $\Phi_m$ be the minimizing monic polynomial, orthogonal to all lower degrees. Write $\langle\ ,\ \rangle$ for the weighted inner product linear in its first slot and abbreviate
$$
 h=h_m,\quad W=\Phi_m^*=z^m\overline{\Phi_m(1/\bar z)},\quad
 V=z\Phi_m,\quad b=V/W,\quad a=\Phi_{m+1}(0).
$$
All zeros of $\Phi_m$ are strictly inside the disk: with the other factors fixed, the optimal zero is the barycenter on the circle with weight $w_\mu$ times the squared modulus of those factors, positive a.e. Thus $b$ is smooth on the circle with modulus one. Both $V$ and $W$ are perpendicular to $z,\ldots,z^m$, have norm $\sqrt h$, and their constant terms are $0,1$. Consequently
$$
 \Phi_{m+1}=V+aW,\quad
 \langle1,W\rangle=h,\quad
 \langle z^{m+1},W\rangle=\langle V,W\rangle=-ah,\quad
 h_{m+1}=(1-|a|^2)h.
 \tag{2}
$$
Equivalently $W$ minimizes the norm among polynomials of degree at most $m$ with constant term one, by reversal.

### A common deformation

Take a maximizing measure for $H_m$. For a real smooth function $v$ on the circle consider the small real deformations $T_t(z)=z e^{itv(z)}$ and push $\mu$ forward by $T_t$. In the integral defining the minimum, simultaneously change variables from $T_t(z)$ to $z$. For $z\ne\xi$ the change of the log kernel is
$$
 \log\left|\frac{T_t(z)-T_t(\xi)}{z-\xi}\right|^2.
$$
The divided difference extends smoothly to the diagonal in circle coordinates and is uniformly close to one for small $t$. Thus the change and its $t$-derivative are bounded, and its derivative at zero is
$$
 i\,K_\xi(z)(v(z)-v(\xi)),\qquad K_\xi(z)=\frac{z+\xi}{z-\xi}.
$$
This argument applies almost everywhere to the potential, since the original log integral is finite for $\sigma$-almost every $z$, and suffices to differentiate the transformed weighted integrals by domination. In particular there is no differentiation of an isolated nonintegrable pole. The angular Jacobian is $1+t\,\partial_\theta v$. The minimum is differentiable since the finite Gram matrices are, and the derivative of the minimizing polynomial contributes zero by orthogonality (use the constant-one formulation).

With $D=(1/i)\partial_\theta$, which is $z\,d/dz$ on holomorphic functions, stationarity divided by $i$ gives
$$
 0=\int D(v|W|^2)\,w_\mu\,d\sigma
 +\iint K_\xi(z)(v(z)-v(\xi))|W(z)|^2w_\mu(z)\,d\sigma(z)\,d\mu(\xi).
 \tag{3}
$$
Equation (3) is complex linear in $v$, so we can take $v=b$ by using its real and imaginary parts. The first term is
$$
 \langle DV,W\rangle-\langle V,DW\rangle=-(m+1)ah
$$
by (2). In the double integral, $K_\xi(z)(V(z)-b(\xi)W(z))$ is monic of degree $m+1$ with constant term $b(\xi)$: the apparent pole cancels identically. Its inner product with $W$ is $(b(\xi)-a)h$. Thus
$$
 (m+1+S)a=\int b(\xi)\,d\mu(\xi),\qquad
 |a|\le\frac{S}{m+1+S}.
 \tag{4}
$$

### Backward iteration and equality

From (2)–(4),
$$
 H_{m+1}\ge h_{m+1}(\mu)
 \ge \left(1-\frac{S^2}{(m+1+S)^2}\right) H_m .
 \tag{5}
$$
We have $H_m\to1$. The lower bound $h_m\ge1$ is Jensen's inequality and the circle mean of $\log|P|$ for monic $P$. For the upper bound fix $0<r<1$ and use the constant-one formulation with the degree-$m$ Taylor truncation of
$$
 F_r(z)=\exp\!\left(-\int\log(1-r\bar\xi z)\,d\mu(\xi)\right),
$$
using the branch zero at $z=0$. The truncations converge uniformly on $\mathbb T$ uniformly in $\mu$, by the bound $(1-rR)^{-S}$ on $|z|=R$ for any fixed $1<R<1/r$. Since $|(1-u)/(1-ru)|\le2/(1+r)$ for $|u|=1$,
$$
 |F_r|^2w_\mu\le(2/(1+r))^{2S}.
$$
Take $m\to\infty$ then $r\uparrow1$. Now iteration of (5) gives
$$
 H_m\le\prod_{j=m+1}^\infty \frac{(j+S)^2}{j(j+2S)}
 =\frac{\Gamma(m+1)\Gamma(m+2S+1)}{\Gamma(m+S+1)^2},
$$
using the standard gamma-ratio limit.

For $\mu=S\delta_\omega$ every deformation merely rotates the point mass, so (3) still holds, giving equality in (4) at every degree. The same iteration with (2) yields (1) with equality. Conversely, a maximizer for $H_m$ must give equality in (5) and maximize the next norm as well. Thus $b$ and its next-degree counterpart must each be constant $\mu$-almost everywhere by (4). By (2) the latter function is $z(b(z)+a)/(1+\bar a b(z))$, forcing $z$ itself constant $\mu$-almost everywhere. This proves the claim.
