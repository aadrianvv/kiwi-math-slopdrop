# The endpoint density at an absorbing wall and the fractional Brownian excursion

For standard fractional Brownian motion $B$ of Hurst index $0<H<1$ put $\alpha=(1-H)/H$. Write $p(x,y)$ for the density at $y$ of $x+B(1)$ with the path required to be nonnegative throughout $[0,1]$. Use the Gaussian bridge version of this density for $x,y>0$.

**Proposed theorem.** There exists $D_H\in(0,\infty)$ such that
$$
                 p(x,y)\sim D_H x^\alpha y^\alpha
                  \qquad(x,y\downarrow0) .                         \tag{1}
$$
There is no restriction on the ratio. Given these endpoints and survival, the path converges weakly in $C[0,1]$ to a common excursion law pinned at zero and strictly positive inside. The [meander](p4c-meander.md) has a continuous endpoint density on $(0,\infty)$ satisfying
$$
                 p_0(y)\sim (D_H/C_H)y^\alpha\qquad (y\downarrow0), \tag{2}
$$
with $C_H$ from [one-sided survival](p4a-one-sided-survival.md). This gives the fractional Brownian case of the scaling conjecture of [Zoia, Rosso and Majumdar (2008 preprint), equations (11)–(12) and the discussion on p. 3](https://arxiv.org/pdf/0811.1951#page=2). Time reversal by itself would give symmetry of $p$ but would leave the simultaneous limit in (1) to be justified.

## 1. Gaussian coordinates under a single wall

Let $U$ be standard fractional Brownian motion on $[0,1]$, $A_x=\{\min U\ge-x\}$. In its Gaussian linear span call a coordinate $V$ controlled if
$$
    \|V\|_2\le1,\qquad
    |\mathbf E[V U(t)]|\le t^\beta,\quad
    \beta=\min(2H,1)>H.
$$
Fixed multiples will also be used. Under conditioning by $A_x$ any finite collection of controlled coordinates converges in law as $x\downarrow0$. This includes joint convergence with the path, since each $U(s)$ is a bounded multiple of a controlled coordinate by its covariance, and path tightness follows from the meander theorem. Uniformly for the controlled unit class and $0<x\le1$,
$$
            \mathbf E[e^{c V^2}\mid A_x]\le C                         \tag{3}
$$
for constants depending only on $H$.

Indeed, for a linear combination $V$ with covariance function $h(t)=\mathbf E[V U(t)]$, its conditional moment generating function at one is
$$
       e^{\mathbf E V^2/2}
       \frac{\Pr\{U(t)+h(t)\ge-x,\ 0\le t\le1\}}{\Pr(A_x)} .
$$
We show the ratio has a limit. Set $T=x^{-1/H}$. In physical time through $T$ the new threshold is $-1-T^Hh(s/T)$. Suppose $|h(t)|\le M t^\beta$. In log time $u\in[0,\log T]$ its difference from the usual normalized threshold $-e^{-Hu}$ is at most $M e^{-(\beta-H)(\log T-u)}$.

For detail, partition $[0,\log T]$ backwards into unit intervals numbered $j=0,1,\ldots$ starting at the right, absorbing any leftover length into the leftmost interval. Divide each transition of duration $s$ by $q^s$ as in [the meander proof](p4c-meander.md). Relative to the constant physical barrier $-1$, the normalized operator difference on a block has norm at most
$$
          C\min(1,(M e^{-(\beta-H)j})^\delta)
$$
by the same minimum and kernel interpolation estimates. Indeed the minimum of the stationary output plus the deterministic normalized offset has a uniformly bounded density by regression on the first output. Products for the unperturbed physical barrier are bounded uniformly on all subintervals by comparison to the killed semigroup, summing exponentially decaying errors in distance from log time zero. The same holds for the perturbed products up to a factor $C(1+M)^C$. To see this use the product expansion outside the last $O(1+\log(1+M))$ blocks, where the errors have bounded sum, and the crude bound $q^{-s}$ per remaining block. The weight through physical time one has norm at most one. These bounds prove the polynomial upper bound for the ratio, since the denominator is asymptotic to $C_H T^{-\theta}$. Taking $V$ replaced by $\lambda V$ gives a uniform sub-Gaussian tail by Chernoff, proving (3).

For fixed $M$, discard the shift except on the last $l$ full blocks. By telescoping, the error in the ratio has limsup at most $C_M e^{-c l}$. This includes a vanishing error from the initial weight since $T^H h(s/T)\to0$ uniformly through physical time one. The minimum of $B$ has no atom at $-1$ by regression on $B(1)$ on compact subintervals away from zero and continuity at zero. For fixed $l$ the truncated ratio has a limit. Indeed survival to $T e^{-l}$ costs asymptotically $C_H (Te^{-l})^{-\theta}$ and the conditional state there tends in total variation to $g\,d\mu/\langle g,1\rangle$ by the product proof in [§3](p4c-meander.md), which permits a terminal state test. On the last $l$ blocks the normalized barrier tends uniformly to the fixed continuous function $-e^{-Hu}h(e^u)$, $-l\le u\le0$, in time measured from the right. Regression rules out a boundary atom under the stationary law and hence also the limiting start law. This proves convergence of the ratio. Convergence of moment generating functions gives the assertion for linear combinations and thus joint convergence.

## 2. Two disjoint end segments

Fix $a>0$ sufficiently small depending only on $H$. Take the two arms
$$
     U(t)=a^{-H}B(at),\qquad V(t)=a^{-H}(B(1-at)-B(1)),\quad 0\le t\le1,
$$
and let $Z=B(1)$. Compare their joint law with the product law of two independent standard motions and a standard normal. Work in the Gaussian linear span of this product, identifying a vector $u$ with a Gaussian variable $W(u)$. The covariance operator in the actual law is $I+D$. It has a representation
$$
 D=\sum_i d_i u_i\otimes v_i,\qquad \sum_i |d_i|=\epsilon_a\to0,          \tag{4}
$$
where the vectors are controlled unit-class coordinates of either arm or the last scalar unit vector.

For each integer $j\ge1$ a vector on the unit arm with covariance function $t^j$ has norm at most $C_H^j$, and one with covariance $t^{2H}$ has finite norm. To see this, realize evaluation by $c_H(e^{it\xi}-1)|\xi|^{-1/2-H}$ in the real Hilbert space of Hermitian functions in $L^2(\mathbb R)$, choosing the constant by the increment variance integral. By Fourier inversion a real extension $F$ vanishing at zero gives a representing vector of squared norm at most $C_H\int|\widehat F(\xi)|^2|\xi|^{1+2H}d\xi$ after projecting onto the closed span. For polynomials take a smooth cutoff supported in $[-2,2]$ and equal to one on $[0,1]$, then use the first two derivatives and Plancherel. For $t^{2H}$ take the same cutoff times $t_+^{2H}$. Its Fourier transform is $O_H((1+|\xi|)^{-1-2H})$ by splitting smoothly at $1/|\xi|$ and integrating three times by parts above that scale. Thus these vectors, divided by sufficiently large constants of the indicated sizes, are controlled.

The two cross covariances with $Z$ are opposite, the first being $((at)^{2H}+1-(1-at)^{2H})/(2a^H)$. The cross covariance of the arms is
$$
 \frac{(1-at)^{2H}+(1-as)^{2H}-1-(1-at-as)^{2H}}{2a^{2H}}.
$$
Expanding the analytic terms by the binomial series, the latter expression contains only mixed terms of degrees $i,j\ge1$. The sum of absolute coefficients after the preceding normalizations is $O_H(a^{2-2H})$ by geometric summation. The first expression costs $O_H(a^H+a^{1-H})$. Including transposes gives (4).

Write $D'=I-(I+D)^{-1}$. Its Neumann expansion has the same type of representation with coefficient sum at most $\epsilon_a/(1-\epsilon_a)$, since the inner products cost at most one. Under the product law the likelihood of the actual joint law is
$$
       L=\det(I+D)^{-1/2}\exp\left(\tfrac12 W D' W\right),             \tag{5}
$$
where a tensor $u\otimes v$ in the quadratic form denotes $W(u)W(v)$. Indeed approximate $D$ by finite symmetric partial sums of (4). The finite-dimensional Gaussian formula applies, the determinants converge by trace-norm convergence (or the trace series for $\log(I+D)$), and the quadratic forms converge in $L^1$ by absolute summation. The exponentials are uniformly integrable for small $a$, by Jensen with weights proportional to the absolute coefficients and $2|uv|\le u^2+v^2$. Thus (5) follows by testing finite-dimensional characteristic functions.

Set $Z=z=y-x$. The same expression with this substitution gives the density of the two arms conditional on $Z=z$, relative to the independent arms. Indeed the scalar marginal is unchanged. For every bounded range of $z$ the expression is continuous in $L^1$ by the same estimates, so the identity extends from almost every $z$ to every $z$ by Gaussian conditioning. Under the independent arm laws conditioned separately by
$$
                \min U\ge-x/a^H,\qquad \min V\ge-y/a^H,               \tag{6}
$$
(5) even has uniformly bounded second moment for small enough fixed $a$, by (3) and the very same Jensen bound. Here $x,y$ range in a bounded interval, with the estimate (3) for thresholds above one following directly from the unconditioned bound.

As $x,y\downarrow0$, (5) thus converges in distribution jointly with the arms and any fixed finite list of controlled coordinates, to a strictly positive finite variable. Indeed the quadratic series tails tend to zero in $L^1$ uniformly, and §1 handles finite sums. The same holds if only one of $x,y$ tends to zero and the other tends to a strictly positive value, by continuity of the minimum distribution away from zero. In either case the expectation converges to a positive finite constant.

## 3. Restoring the middle

For $a\le t\le1-a$ the conditional mean of $B(t)$ given the arms and $Z$ is $W((I+D)^{-1}b_t)$, where $b_t$ represents the linear functional
$$
      v\longmapsto \mathbf E_{\rm actual}[B(t)W(v)]
$$
in the product Hilbert space. Indeed its norm is bounded by the covariance comparison, and the formula gives exactly the required covariances. The residual is a centered Gaussian process independent of all the coordinates. We verify convergence of the conditional mean as a continuous path under the independent conditioned arms.

Each arm component of $b_t-b_s$ is $C_a |t-s|^H$ times a controlled vector. The norm bound follows by Cauchy–Schwarz. For the covariance bound with, say, $U(u)$, use Cauchy–Schwarz again on $u\ge1/2$. For $u<1/2$ the increment from $s$ to $t$ is separated from $[0,au]$ by $a/2$, so the mixed derivative of the covariance gives $O_a(u|t-s|)$. The same holds at the other end. For $b_t$ itself the bound $O_a(u^\beta)$ at small $u$ follows directly from the covariance formula. Applying $(I+D)^{-1}=I-D'$ preserves these assertions by the absolutely summable representation. Thus finite-dimensional convergence holds by §1, and all absolute moments of order $p$ of the mean increments are bounded by $C_{p,a}|t-s|^{pH}$ by (3), including after fixing $Z=z$ in a bounded interval. This proves tightness by Kolmogorov's criterion. It also justifies continuous versions under the original laws.

After fixing $Z=z$, the mean path depends continuously and affinely on $z$, with the same independent residual. Together with the $L^1$ continuity of (5), testing bounded continuous path functionals therefore extends the disintegration from almost every $z$ to every $z$.

Consequently, conditional on $Z=z$ and (6), the whole path $x+B$ has a weak limit. Indeed take the joint limit with the mean path and likelihood (5), reweight by that likelihood and normalize, and add the independent continuous residual in the middle. At the two joining points the residual vanishes. The heights there are strictly positive in the limit by the meander law, or by ordinary Gaussian continuity at a nonsingular end with positive starting height. Absolute continuity under the positive limiting likelihood preserves this property.

There is positive limiting probability of staying positive through the middle, and the middle minimum has no atom at zero. In fact a fixed smooth function supported on $[a,1-a]$ and strictly positive inside is a Cameron–Martin function of the residual. Its representing vector from the Fourier construction in §2 on the original full interval is orthogonal to both arms and $Z$, since all their evaluations on this function vanish. Separating this one Gaussian direction leaves, conditional on everything else, a continuous path with positive ends plus a nondegenerate normal multiple of the bump. Large enough multiples ensure strict positivity, and at most one multiple can give minimum zero. This argument also applies before the limit. Conditioning further on the middle constraint is therefore legitimate. At both vanishing ends it gives the claimed excursion, strictly positive away from the endpoints by the corresponding property of each limiting arm.

## 4. The densities

We have factored $p(x,y)$ into the standard normal density at $y-x$, the two independent probabilities of (6), the conditioned expectation of (5), and the conditional middle survival probability. All factors other than the two arm probabilities converge to strictly positive finite numbers. The left arm probability is asymptotic to $C_H(x/a^H)^\alpha$ as $x\downarrow0$, and similarly for the right. This proves (1).

For fixed $y>0$, $p(x,y)/(C_H x^\alpha)$ has a positive limit as $x\downarrow0$, with convergence locally uniform in $y$ and continuous limit by the same sequential argument for $y$ tending to any positive value. This identifies the limit with the endpoint density of the meander by testing continuous functions compactly supported in $(0,\infty)$, since the total mass before normalization is asymptotic to $C_H x^\alpha$ and the endpoint of the limiting path is positive almost surely. Taking the iterated limit in (1) now gives (2). For $H=1/2$ the classical reflected kernel gives $D_{1/2}=\sqrt{2/\pi}$ and $p_0(y)=y e^{-y^2/2}$, in agreement with (2).

See the [source comparison](supporting/fractional/conditioning-prior.md).
