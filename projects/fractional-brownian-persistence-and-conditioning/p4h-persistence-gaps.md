# Strict monotonicity and spacings for integrated Brownian persistence

Let $W$ be standard Brownian motion. For $H>0$ put
$$
     R^H(t)=\int_0^t(t-s)^{H-1/2}\,dW(s),\qquad
     \Pr\{R^H(t)\le1,\ 0\le t\le T\}=T^{-\theta(H)+o(1)} .
$$
For $H=n+1/2$ this process is $n!$ times $n$-fold integrated Brownian motion. We strengthen [Aurzada and Dereich (2010 preprint), Theorem 1.4 and Corollaries 1.5–1.6](https://arxiv.org/pdf/1008.0485#page=5) in three ways.

* $\theta(H)$ is strictly decreasing throughout $(0,\infty)$. More precisely for any $h>0$ there is $c_h>0$ such that
$$
    \theta(H)-\theta(K)\ge c_h(H^{-1}-K^{-1}),\qquad h\le H<K\le\infty,
$$
where $\theta(\infty)=3/16$.
* For $h>1$ there is also a matching upper bound $C_h(H^{-1}-K^{-1})$. Thus the $n$-fold exponents approach $3/16$ with gap of order $1/n$, and successive gaps have order $1/n^2$.
* For $0<H<1$ we have
$$
                  \theta(H)\ge\frac12\sqrt{\frac{1-H}{H}}.
$$
This strictly exceeds the fractional Brownian exponent $1-H$ whenever $H\ne1/2$ by $4H(1-H)<1$.

## 1. A covariance formula

The exponent equals the stationary persistence rate below zero of $X_H(t)=\sqrt{2H}e^{-Ht}R^H(e^t)$, by the classical Lamperti correspondence, see [Aurzada and Kilian, §1 and §3](https://arxiv.org/abs/2007.01254). At $H=\infty$ use the stationary Gaussian process of covariance $\operatorname{sech}(t/2)$ whose persistence rate is $3/16$, see [FitzGerald, Tribe and Zaboronski, (17)–(21)](https://arxiv.org/pdf/2107.14504#page=13). All covariances below are positive, so Gaussian regression on the initial value removes any strict versus weak zero-level distinction on compact intervals.

Write $a=1/H$ and let $E$ have the mean-one exponential distribution. For $t\ge0$ the stationary covariance is
$$
 r_a(t)=\mathbf E\big(1+e^{aE}\sinh^2(t/2)\big)^{-1/2}.              \tag{1}
$$
Indeed with $z=e^{-t}$ the covariance at finite $H$ is
$$
 2H\sqrt z\int_0^1[(1-u)(1-zu)]^{H-1/2}du
   =H\int_0^1 y^{H-1}(1+\sinh^2(t/2)/y)^{-1/2}dy
$$
by $y=(1-u)(1-zu)$, using $(1+z-2zu)^2=(1-z)^2+4zy$. This gives (1) including the limit $a=0$.

## 2. Comparison with fractional Brownian motion

Let $0<H<1$. The normalized log-time covariance of fractional Brownian motion is
$$
 b(t)=\cosh(Ht)-\tfrac12(2\sinh(t/2))^{2H}.
$$
With $C(y)=\cosh((H-1/2)y)/\cosh(y/2)$, direct differentiation gives
$$
               b(t)-H^{-1}\tanh(t/2)b'(t)=C(t).
$$
Define $T(t,v)=2\operatorname{arsinh}(e^{v/(2H)}\sinh(t/2))$. For $t>0$, $\partial_v T=H^{-1}\tanh(T/2)$. Integrating the derivative of $e^{-v}b(T(t,v))$ gives
$$
           b(t)=\mathbf E C(T(t,E)),\qquad
           r_{1/H}(t)=\mathbf E\operatorname{sech}(T(t,E)/2).
$$
For $v\ge0$ we have $T(t,v)\ge t$ and $t\partial_tT=t\coth(t/2)\tanh(T/2)\le T$, since $x\coth(x/2)$ increases. Therefore $T(ut,v)\le uT(t,v)$ for $u\ge1$. The function $C$ decreases. Take $u=(4H(1-H))^{-1/2}$. Then
$$
       \cosh((H-1/2)uy)\cosh(y/2)\ge\cosh(uy/2)
$$
by writing the product as the average of two coshes and applying convexity of $x\mapsto\cosh\sqrt x$ to the squares of their arguments. Hence $b(ut)\ge r_{1/H}(t)$. Slepian comparison gives $\theta(H)\ge u(1-H)$ by the [fractional Brownian persistence rate](p4a-one-sided-survival.md), proving the last claim.

## 3. Quantitative comparison in reciprocal order

Fix $A=1/h$ and write $\lambda(a)=\theta(1/a)$, $0\le a\le A$. By (1) the function $r_a(t)$ decreases in both variables. Thus $\lambda$ is nondecreasing by Slepian. For $t>0$ put $x=e^{aE}\sinh^2(t/2)$ and $D(x)=x/(1+x)^{3/2}$. Differentiating (1) gives
$$
      \frac{\partial_a r_a(t)}{t\partial_t r_a(t)}
       =\frac{\mathbf E[E D(x)]}{t\coth(t/2)\mathbf E D(x)}
       \ge\frac{c_A}{1+t}.                                         \tag{2}
$$
Differentiation is valid by boundedness of $D$. To verify the bound, the contribution to $\mathbf E D(x)$ from $0\le E\le1$ is at most $e^{1+A/2}$ times that from $1\le E\le2$, by shifting $E$ by one. On $E\ge1$ the multiplier $E$ only increases the integral. When $A<1$ the ratio in (2) is also bounded above by a constant depending on $A$. In fact $D(x)$ lies between $e^{-aE/2}$ and $e^{aE}$ times $D(\sinh^2(t/2))$.

For $0\le b<a\le A$ set $\Delta=a-b$. In the case $A<1$ follow the curve
$$
                  s\mapsto r_{a-s}(e^{C_A s}t),\quad 0\le s\le\Delta .
$$
For $C_A$ an upper bound on the ratio, the curve is nonincreasing by the chain rule. Thus $r_a(t)\ge r_b(e^{C_A\Delta}t)$ and $\lambda(a)\le e^{C_A\Delta}\lambda(b)$, giving the required upper spacing bound.

For general $A$, fix $L\ge1$ and choose $\gamma=c'_A/(1+L)$ small enough that $u=e^{\gamma\Delta}\le2$ and $\gamma\le c_A/(1+2L)$. By (2) the same curve with $\gamma$ instead of $C_A$ is now nondecreasing for $0<t\le L$. Thus
$$
       r_a(t)\le r_b(ut),\quad 0\le t\le L.
$$
On $t>L$, use $r_a(t)\le r_b(t)$ and $|\partial_t r_b(t)|\le C e^{-t/2}$ there by the derivative formula and $D(x)\le x^{-1/2}$. Consequently
$$
       r_a(t)-r_b(ut)\le C(u-1)t e^{-t/2}.
$$
With $S(t)=\operatorname{sech}(t/4)$ the difference $S(t)-r_b(ut)$ is at least $S(t)-r_0(t)$, positive on $(0,\infty)$ and bounded below by $c e^{-t/4}$ for $t\ge1$. Thus for all lags
$$
         r_a(t)\le (1-\epsilon)r_b(ut)+\epsilon S(t),
              \qquad \epsilon=C'(u-1)e^{-L/8}.                      \tag{3}
$$

The [orthant perturbation bound, §3](p4b-integrated-persistence.md#3-perturbing-a-gaussian-orthant-probability) applies uniformly with $R(t)=r_b(ut)$ and this $S$. To recall why, for finite time grids let $p(y)$ be the probability of being below the vector $y$ under covariance matrix $R$, and let $\nu=\nabla\log p(0)\ge0$. Both covariance matrices on distinct times are nonsingular by exponential decay and the resulting continuous spectral densities positive on an open interval. Prékopa gives $p(y)\le p(0)e^{\nu\cdot y}$. The conditional Gaussian mean on the negative orthant is $-R\nu$ by differentiation, hence $\nu^\top R\nu\le2\log(1/p(0))$ by Jensen applied to the exponential of the negative scalar product with $\nu$. Also $\nu^\top S\nu\le C_A\nu^\top R\nu$, since on unit intervals the latter form dominates a constant times the sum of squared interval weight totals by $R(1)\ge r_A(2)>0$, and the former has exponential decay. Averaging the log-concavity bound at $y=\sqrt{\epsilon/(1-\epsilon)}Z$ for independent centered Gaussian $Z$ with covariance $S$ gives mixed probability at most $p(0)^{1-C_A'\epsilon}$ for $0\le\epsilon\le1/2$. Apply Slepian to (3) and take dense grids, followed by the large-time limit, to get
$$
          \lambda(a)\ge (1-C_A'\epsilon)u\lambda(b).
$$
Fix $L$ large enough depending only on $A$ that $C_A'\epsilon u\le(u-1)/2$ and $\epsilon\le1/2$. Since $u-1\ge\gamma\Delta$ and $\lambda(b)\ge3/16$, this gives the lower spacing bound.

By [Aurzada and Dereich, Theorem 1.4](https://arxiv.org/pdf/1008.0485#page=5), the conclusions for integration orders $\alpha=H-1/2\ge0$ transfer to their universality class of centered random walks and Lévy processes satisfying the stated moment assumptions, with their convention for fractional integration.

See the [literature and scope notes](supporting/fractional/order-prior.md) for prior results on strictness and the limiting exponent.
