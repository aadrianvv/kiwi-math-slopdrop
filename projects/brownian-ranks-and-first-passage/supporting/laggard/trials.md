# A variational interval for the laggard coefficient

We sharpen the [two-rival lower](laggard-lower.md) and [upper](laggard-upper.md) estimates for the [Brownian laggard problem](../../p10a-laggard.md) to
$$
                          1.422<C<1.450 .
$$
We use twelve rivals in a pair of finite polynomial tests. The dimension in the Brownian problem still tends to infinity. Only the integrals of the resulting explicit polynomials require computation.

## Coordinates and moments

Use the quantile variables and $w$ in the [lower estimate](laggard-lower.md). Write $t$ for the tag and $y_1<\cdots<y_K$ for the smallest $K$ competitor quantiles with $K=12$. We work on $y_1<t$, with
$$
 u=y_1/t,\qquad r_i=y_i/y_{i+1}\quad(1\le i<K).
$$
Use $\mathcal E$ for expectation under independent variables with $u$ uniform on $(0,1)$ and $r_i$ of density $(i+1)r_i^i$ on $(0,1)$. Write $\mathcal E_r$ for the expectation in the ratios alone.

To see why these weights occur, use $N$ times the original probability measure. The factor $N$ removes the density of $t$. The joint density in the ordered $y$ variables is
$$
 \frac{(N-1)\cdots(N-K)}{N^K}(1-y_K/N)^{N-1-K},
$$
converging to $e^{-y_K}$ and bounded by $e^{-y_K/2}$ for large $N$. After the substitution $u=y_1/t$, the factor $u^2\,dt$ gives $y_1\,du$ in absolute value. Under $y_1e^{-y_K}\,dy_1\cdots dy_K$ the ratios have precisely the stated independent distributions, independent of $y_K$, which has density $z^K e^{-z}/K!$. This follows by successively writing $y_i=r_i y_{i+1}$. In particular the limiting weighted measure has total mass one.

## Upper test

Let $f=1-u+u(1-u)P(u,r)$ for a polynomial $P$, and extend by zero on $t\le y_1$. Put $D_i=r_i\partial_{r_i}$ for $1\le i<K$, $D_0=D_K=0$. Define
$$
 A_0=f_u,\qquad A_j=\mathbf1_{j=1} f_u+(D_j-D_{j-1})f/u
                       \quad(1\le j\le K).
$$
These are polynomials. We have
$$
                  C\le\mathcal E\sum_{j=0}^K A_j^2.                 \tag{1}
$$
In fact the test is continuous across ties and locally Lipschitz in the Gaussian coordinates. It vanishes on the absorbing set. The cutoff and approximation argument of the upper estimate applies by cutting off at infinity first, since $f$ is bounded and its gradient square integrable by the bounds below. Also $u\to0$ in probability, so $\mathbf E f^2\to1$.

The derivatives in the quantiles are $-u A_0/t$ and $u A_j/y_j$. Thus $N/b^2$ times the Gaussian gradient energy is integrated with the preceding $u^2$ weight, with each square multiplied by $(w(v)/v)^2$ for the corresponding quantile $v$. These factors tend to one at fixed positive quantiles. They are at most $O(1+\log^+(1/y_1))$ since $v\ge y_1$, the normal hazard is increasing and bounded by a constant times one plus the positive part of its argument, and $\overline\Phi^{-1}(y_1/N)$ when positive is at most $\sqrt{2\log(N/y_1)}$. This majorant is integrable against $y_1 e^{-y_K/2}$ on the ordered region. The Rayleigh quotient and dominated convergence give (1).

## Lower test

Define polynomials $B_0,\ldots,B_K$ initially by $B_0=1$, $B_j=0$ for $j>0$. For any $1\le i<K$, $p\ge1$ and monomial $R=\prod_{j=1}^{K-1}r_j^{e_j}$ set $h=i+1+p+e_i$. Add any real multiple of the following vector to $B$ and repeat finitely many times:
$$
 \begin{split}
 \Delta B_0 &= (u^p-1/(p+1))R\,[h-(h+1)r_i],\\
 \Delta B_j &= \mathbf1_{j\le i}\,p u^p R(1-r_i)\qquad(1\le j\le K).
 \end{split}
$$
Then
$$
 C\ \ge\
 \frac{(\mathcal E_r B_0(0,r))^2}{\mathcal E\sum_{j=0}^K B_j^2}.     \tag{2}
$$

To prove this take the vector field $J_t=y_1 B_0$, $J_j=y_j u B_j$. Here $J_K=0$. Each addition is divergence free. Indeed summing $\partial_{y_j}J_j$ for $1\le j\le i$ differentiates a simultaneous scaling of these $i$ variables, under which only $u$ and $r_i$ among the ratios scale. The result is $p u^{p+1}R[h-(h+1)r_i]$, canceled by the derivative in $t$. The centering term is independent of $t$. The components agree at every tie of successive rivals because of the factor $1-r_i$ when the tie separates an active and an inactive coordinate.

Repeat the flux argument of the [two-rival estimate](laggard-lower.md) on $y_K\le A$, $y_1<t<R_0$ with $R_0$ independently uniform on $[N/4,N/2]$. Freeze the identities of the first $K$ rivals, $y_K$ and the remaining coordinates. The faces of the ordered region have zero normal flux by the tie condition. On $t=y_1$ the eigenfunction has zero trace. The cutoff $y_1>\epsilon$ again loses a vanishing boundary term along a subsequence since $|J_1|\ll y_1$. On $t=R_0$ the replacement of the eigenfunction by one costs $o(1)$ for fixed $A$ by the same spectral gap and averaging argument, since $J_t$ is bounded there. The flux tends to
$$
             D_A\,\mathcal E_r B_0(0,r),\qquad
             D_A=\int_0^A z^K e^{-z}\,dz/K!.
$$
The limiting cost with reciprocal weights $1/w(v)^2$ is $D_A\mathcal E\sum_j B_j^2$. Indeed for $t\le\sqrt N$ the integrand is $O(u^2)$ by the bounds on $w$ in the lower estimate. For $t>\sqrt N$ it is $O(b^2 u^2)$ with integrated contribution $O_A(b^2/\sqrt N)$. Thus the moment substitution applies. Cauchy–Schwarz against the eigenfunction gradient and then $A\to\infty$ give (2).

## Exact tests

In [test.txt](test.txt) and [field.txt](field.txt) a row has the form
$$
                  i,\ e_0,\ e_1,\ldots,e_{K-1},\ c .
$$
For the upper test use $i=0$ and add $10^{-6}c u^{e_0}R$ to $P$, initially zero. For the lower test use $p=e_0+1$ and add $10^{-6}c\,\Delta B$. The coefficients were found by numerical quadratic optimization with a small diagonal regularization, then rounded to integers after scaling. No optimality assumption or numerical solver is used for verification.

Run [check.py](check.py) with Python 3.10 or later. It forms the vectors by integer arithmetic, with common scale $10^6\operatorname{lcm}(1,\ldots,11)$. For a monomial of exponent vector $a$ the moment is
$$
                       \prod_{j=0}^{K-1}\frac{j+1}{j+1+a_j}.
$$
Each component has individual degrees at most ten, so exponents after squaring fit in base 32 without carries. The moment denominator divides $\operatorname{lcm}(1,\ldots,K+20)^K$. The script computes (1) and (2) exactly. Rounded outwards to millionths the two endpoints are $1.422036$ and $1.449329$.
