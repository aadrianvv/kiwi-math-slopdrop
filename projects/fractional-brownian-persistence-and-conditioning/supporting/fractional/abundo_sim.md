# A persistence bound at a simulated integration order

Use [the notation and moving-average calculation here](../../p4j-fractional-integration.md). The [Abundo–Pirozzi conjecture](https://doi.org/10.3390/fractalfract7020107) predicts $0.4$ at the simulated order $\alpha=1/4$. We obtain
$$
     \theta(3/4)<0.3812.
$$
More generally
$$
      \theta(1/2+\alpha)<\frac{1}{2(1+\alpha)}
              \qquad(0<\alpha\le 3/10).
$$
The proof uses an integer interval calculation. The [checker](abundo_check.py) requires only Python 3.11 and its standard library.

## 1. Comparing spectral densities by Gaussian likelihoods

Fix $H=1/2+\alpha$, $0<\alpha\le1/4$, $d=1+\alpha$ and $u>1$. For process A take the stationary Lamperti transform of $R^H$. For process B take the same transform of the two-sided moving-average sum in [the spectral calculation](../../p4j-fractional-integration.md#the-two-halves-of-the-driving-noise), then accelerate time by $u$ and multiply amplitudes by $u^{-H}$. The rates below zero are $\theta(H)$ and $u(1-H)$, respectively. Their spectral densities are proportional with the **same** constant to
$$
 f(x)=\left|\frac{\Gamma(1/2+ix)}{\Gamma(1/2+d+ix)}\right|^2,
 \qquad g(x)=u^{-2d}f(x/u)\frac{1+\cosh(2\pi x/u)}{\cos(2\pi\alpha)+\cosh(2\pi x/u)}.
$$
The amplitude choice matches the leading high-frequency tails. Write
$$
 q=g/f,\qquad F(q)=-\log q-\tfrac1{12}\log(13-12q).
$$
We will verify $0<\inf q\le\sup q<13/12$ and $\int_0^\infty F(q(x))\,dx<\infty$ for the parameters used. Under these conditions
$$
 \theta(H)\le\frac{13}{12}u(1-H)
                   +\frac1{2\pi}\int_0^\infty F(q(x))\,dx.            \tag{1}
$$

To see this, sample at spacing $\tau>0$ for $m$ successive times and use $A,B$ also for the covariance matrices. With $p_A,p_B$ the negative orthant probabilities, Hölder's inequality and integration of Gaussian densities give
$$
 p_B^{13}\le p_A^{12}\int(dP_B/dP_A)^{13}dP_A
 =p_A^{12}\left(\frac{(\det A)^{13}}
                         {(\det B)^{12}\det(13A-12B)}\right)^{1/2}.
$$
Indeed $13A-12B$ is positive definite by the density bound, equivalently $13B^{-1}-12A^{-1}$ is positive definite. Divide logarithms by $12m\tau$ and take $m\to\infty$. The sampled exponential rates exist by Gaussian association and the sampled B rate is at most $u(1-H)$. The first Szegő limit theorem applies to all three determinants. Their symbols, up to a common factor, are $f_\tau,g_\tau,13f_\tau-12g_\tau$ with $f_\tau(v)=\sum_{k\in\mathbb Z} f((v+2k\pi)/\tau)$ and similarly for $g_\tau$. These are positive continuous periodic functions by Stirling's formula and the ratio bound. The cost added to $13u(1-H)/12$ is
$$
   \frac{1}{4\pi\tau}\int_{-\pi}^{\pi} F(g_\tau/f_\tau)\,dv .
$$
Here $g_\tau/f_\tau$ is a weighted average of the corresponding $q$ values. Since $F$ is convex with minimum zero at 1, the integrand is at most the unweighted sum of $F(q)$ over those frequencies. This gives the cost in (1) at every spacing.

For completeness the sampled A rates approach the continuous rate along $\tau=2^{-j}$. Normalize the variance to one. The [stationary covariance formula](../../p4h-persistence-gaps.md#1-a-covariance-formula) gives a positive correlation $r(t)\le2e^{-|t|/2}$. Retain $m$ sampled blocks of integer length $L$ (both endpoints included) with integer gaps $G=\lceil\sqrt L\rceil$. By Slepian their joint orthant probability is at most that of independent copies on the blocks, each multiplied by $\sqrt{1-\epsilon}$ and supplemented with $\sqrt\epsilon Z_i$ constant on block $i$, independent of the copies. Use $\epsilon=4e^{-G/2}$ and standard normal $Z_i$ of correlation $2^{-|i-j|}$. For large $L$, correlations dominate both within blocks and between them, since blocks $k$ apart are separated by at least $G+(k-1)L$.

If the single-block probability is $p$, its value at a constant wall $w$ is at most $p\exp(w\sum\nu_i)$ by [the log-concavity estimate](../../p4j-fractional-integration.md#comparing-gaussian-orthants), where $\nu\ge0$ and $\nu^\top R\nu\le2\log(1/p)$ for the single-block correlation matrix $R$. Grouping into unit intervals yields $(\sum\nu_i)^2\le 2(L+1)\log(1/p)/r(1)$. Integrate the product of those bounds at walls $-\sqrt{\epsilon/(1-\epsilon)}Z_i$. Since $\operatorname{Var}\sum Z_i\le3m$, the result is at most $p^{m(1-O(\epsilon L))}$ uniformly in the mesh. Thus the sampled A rate is at least $(1-O(\epsilon L))\log(1/p)/(L+G)$. First take $j\to\infty$ at fixed $L$, using path continuity, then $L\to\infty$. The reverse bound follows by inclusion. This proves (1).

## 2. Bounding the spectral integral

The table gives strict upper bounds. The rate column uses (1) and $\pi>3.14$.

| $\alpha$ | $u$ | $\int_0^{10}F(q(x))\,dx$ | $\theta(1/2+\alpha)$ |
|---:|---:|---:|---:|
| .125 | 1.048 | .010 | .4303 |
| .150 | 1.080 | .020 | .4156 |
| .200 | 1.167 | .068 | .3930 |
| .250 | 1.292 | .178 | .3812 |

For each row put
$$
 H_x(z)=\frac{1+x^2/z^2}{1+(x/u)^2/z^2},\qquad h(z)=\log H_x(z).
$$
Euler's gamma product gives
$$
 \log\frac{f(x/u)}{f(x)}
     =\sum_{j\ge0}\big[h(j+1/2)-h(j+1/2+d)\big].                  \tag{2}
$$

**Tail.** For $x\ge10$ the right side equals
$$
 h(1/2)+\int_0^\infty w(t)D(t+3/2)dt,
 \quad D(z)=-h'(z)=\frac{2z}{z^2+(x/u)^2}-\frac{2z}{z^2+x^2},
$$
where $w$ is the periodic indicator of $[0,\alpha)$ modulo one. Replacing $w$ by $\alpha$ costs at most
$$
 \tfrac18\left(D(3/2)+\int_0^\infty |D''(z)|dz\right).
$$
Indeed, a periodic primitive of $w-\alpha$ with mean zero has norm at most $\alpha(1-\alpha)/2\le1/8$ and its primitive starting at zero has norm at most $1/8$. Integrate by parts twice. The term $D(3/2)$ is at most $3(u^2-1)/x^2$. The integral is at most $5(1+u^2)/(2x^2)$ since the derivative of $2z/(z^2+a^2)$ falls from $2/a^2$ to $-1/(4a^2)$ then rises to zero. Also $0\le2\log u-h(z)\le(u^2-1)z^2/x^2$. Hence the replacement $h(1/2)+\alpha h(3/2)$ differs from $2d\log u$ by at most $(1/4+9\alpha/4)(u^2-1)/x^2$. The logarithm of the hyperbolic factor in $g$ is between zero and $2e^{-2\pi x/u}$. Together these give $|\log q|\le 2/x^2$ as $u<1.3$. In particular $|q-1|\le2.1/x^2$ and $F''\le24$ between 1 and $q$. Therefore
$$
      \int_{10}^\infty F(q(x))dx\le12(2.1)^2\int_{10}^\infty x^{-4}dx<.018 .
$$

**Compact interval.** [The integer checker](abundo_check.py) subdivides $[0,10]$ at step $1/200$. It uses the first $N=60$ terms of (2). The remaining product is between $H_x(N+1/2)$ and $H_x(N+1/2)H_x(N+3/2)$ by telescoping, since $h$ decreases and $1\le d\le2$. Each $H_x(z)$ increases with $x$ and the hyperbolic factor decreases. Thus endpoint evaluations give bounds for every point of each cell, using opposite ends for numerator and denominator products. The checker verifies $0<q\le1.06$ and sums cell lengths times the larger endpoint cost of each resulting **ratio interval**, valid by convexity.

Here are the rounding details for reproducing the certificate. The scale is $M=10^{20}$. Products of rational factors are exact. The two consecutive bounds for $M\pi$ follow for example from Machin's identity and the alternating series for arctangent. The cosine at $2\pi\alpha$ uses 20 Taylor terms with the lower approximation to $\pi$. The last term has magnitude below $1/M$ and the input change costs at most $1/M$. The hyperbolic cosine uses 121 terms rounded outwards at each step, with the last term again added to the upper bound since the remaining term ratios are below $1/2$. Rational powers of $u$ are enclosed by integer bisection. To bound $M\log y$ from below, round $z=(y-1)/(y+1)$ down to a multiple of $1/M$, check $|z|\le3/4$ and sum $2z\sum_{j=0}^{79}z^{2j}/(2j+1)$. Rounding down the coefficients and each Horner step costs at most $2/(1-(3/4)^2)$ scaled units before the final factor $2z$. The series tail costs less than one scaled unit, so subtracting 16 scaled units suffices. These lower bounds give an upper bound on $F$.

Finally [the original spectral comparison](../../p4j-fractional-integration.md) covers $0<\alpha\le1/8$. On each interval from a row of the table to the next, ending the last at $.30$, [nonincrease of the exponent](../../p4h-persistence-gaps.md#3-quantitative-comparison-in-reciprocal-order) bounds it by its left-end value. Each displayed bound is strictly below the conjectured value at the corresponding right endpoint.
