# A counterexample interval for the Abundo–Pirozzi conjecture

[Abundo and Pirozzi (2023), equations (3) and (9)](https://doi.org/10.3390/fractalfract7020107) conjecture that Brownian motion fractionally integrated to order $\alpha\in[0,1]$ has persistence exponent $1/[2(1+\alpha)]$. In the notation of [the order comparison](p4h-persistence-gaps.md) their process has exponent $\theta(H)$, $H=1/2+\alpha$. Indeed stochastic Fubini in their (4) gives $R^H/\Gamma(1+\alpha)$, and self-similarity removes the constant.

We propose the bound
$$
             \theta(H)\le (1-H)\csc^2(\pi H),\qquad 0<H<1.          \tag{1}
$$
In particular for $0<\alpha\le1/8$,
$$
      \theta(1/2+\alpha)\le\frac{1/2-\alpha}{\cos^2(\pi\alpha)}
                          <\frac1{2(1+\alpha)},
$$
since $\sin^2(\pi\alpha)\le\pi^2\alpha^2<\alpha+2\alpha^2$. This contradicts the conjecture throughout that interval. Combining (1) with the lower bound $(1-H)/\sqrt{4H(1-H)}$ of [the order comparison](p4h-persistence-gaps.md) also gives
$$
            \theta(H)-(1-H)\asymp (H-1/2)^2\quad(H\to1/2).
$$

## Comparing Gaussian orthants

For a positive definite covariance matrix $A$ write $p_A$ for the probability of the negative orthant. We claim that if $0\preceq B\preceq q A$ in positive semidefinite order, then
$$
                       p_{A+B}\le p_A^{1/(1+q)}.                    \tag{2}
$$
Use the argument of [the orthant estimate](p4b-integrated-persistence.md#3-perturbing-a-gaussian-orthant-probability). For $X\sim N(0,A)$ let $f(y)=\Pr(X\le y)$ and $\nu=\nabla\log f(0)$. Prékopa's theorem gives $f(y)\le p_A e^{\nu^\top y}$. Differentiation of the translated Gaussian density gives $\mathbf E[X\mid X\le0]=-A\nu$, so conditional Jensen for $\exp(-\nu^\top X)$ gives $\nu^\top A\nu\le 2\log(1/p_A)$. Integrating the bound for $f$ against independent $N(0,hB)$ gives $p_{A+hB}\le p_A^{1-hq}$.

Apply this last bound at $A+tB$ with $q$ replaced by $q/(1+tq)$, valid because $B\preceq qA$. For $m>q$ and $t=j/m$, $j=0,\ldots,m-1$, take $h=1/m$. Multiplication of the exponents gives
$$
        \prod_{j=0}^{m-1}\left(1-\frac{q}{m+jq}\right)
              =\frac{m-q}{m+(m-1)q}\longrightarrow\frac1{1+q}.
$$
This proves (2).

## The two halves of the driving noise

Set $\alpha=H-1/2\in(-1/2,1/2)$. Add to $R^H(t)$ the independent Gaussian process
$$
           \int_0^\infty ((t+s)^\alpha-s^\alpha)\,dW'(s).
$$
Their sum is a constant multiple of fractional Brownian motion, by the classical moving-average representation. Indeed the full kernel on the line is $(t-s)_+^\alpha-(-s)_+^\alpha$, taking powers zero off the positive half-line. It is square integrable by the parameter range. Translation and scaling give stationary increments and self-similarity of index $H$.

Under $t=e^u$, multiplication by $e^{-Hu}$ and the log change of noise coordinate $s=e^v$, the independent terms are stationary moving averages with kernels in $x=v-u$ given by
$$
    g(x)= e^{x/2}(1-e^x)_+^\alpha,\qquad
    j(x)= e^{x/2}\big((1+e^x)^\alpha-e^{\alpha x}\big).
$$
The Fourier transforms with sign $+$, writing $z=1/2+i\omega$, satisfy
$$
    \widehat g=\frac{\Gamma(z)\Gamma(1+\alpha)}
                        {\Gamma(1+\alpha+z)},\qquad
    \widehat j=\frac{\Gamma(z)\Gamma(-\alpha-z)}{\Gamma(-\alpha)}
                      \quad (\alpha\ne0).
$$
For the first identity substitute $y=e^x$ in the beta integral. For the second, write $(1+y)^\alpha-y^\alpha=\alpha\int_0^1(y+t)^{\alpha-1}\,dt$. Integrating first in $y$ gives $t^{z+\alpha-1}\Gamma(z)\Gamma(1-\alpha-z)/\Gamma(1-\alpha)$ before the factor $\alpha$. Both integrals converge absolutely since $0<\Re(z+\alpha)<1$. At $\alpha=0$ the second kernel vanishes.

Euler reflection gives
$$
       \frac{|\widehat j|^2}{|\widehat g|^2}
         =\frac{\sin^2(\pi\alpha)}{\cos^2(\pi\alpha)+\sinh^2(\pi\omega)}
         \le \tan^2(\pi\alpha).
$$
Consequently on any finite grid the two covariance matrices $A,B$ satisfy the hypothesis of (2) with $q=\tan^2(\pi\alpha)$ by integrating against the squared modulus of a trigonometric sum. The first is positive definite on distinct times since $|\widehat g|>0$. Pass to dense grids in (2) and then to the two stationary persistence rates by the [Lamperti correspondence](https://arxiv.org/abs/2007.01254). The rate for fractional Brownian motion is $1-H$ by [Molchan](https://doi.org/10.1007/s002200050669). Thus $1-H\ge\theta(H)/(1+q)$, proving (1).

See the [source comparison](supporting/fractional/order-prior.md#additional-comparisons).

The [likelihood comparison](supporting/fractional/abundo_sim.md) with its [integer certificate](supporting/fractional/abundo_check.py) extends the contradiction to every $0<\alpha\le3/10$.
