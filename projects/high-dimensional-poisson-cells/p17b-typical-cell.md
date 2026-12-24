# A volume central limit theorem at linear distance exponent

Use the notation of [the Poisson zero-cell proof](p17a-zero-cell.md). Suppose $r/m=b>0$ is fixed, $k=1/b$, and define
$$
     v_m=\left(\frac{\Gamma(k+1/2)}{\Gamma(k)}\right)^2
            \sqrt{\frac{2(1+b)}{\pi r}}\,
            \frac{(q)_{r/2}}{(2q)_{r/2}},\qquad q=(m-1)/2.
$$
Then
$$
              \operatorname{Var}Y\sim v_m,\qquad
              \frac{Y-1}{\sqrt{v_m}}\Rightarrow N(0,1).
$$
In particular this holds for the **typical Poisson–Voronoi cell** in $m$ dimensions by taking $n=m=r$. Indeed put a nucleus at zero by the Poisson Palm construction. Each other point at position $2tu$ gives the inequality $\langle x,u\rangle\le t$, and polar coordinates yield precisely the intensity of that model. The variance here concerns volume divided by its mean. At $b=1$, Stirling gives
$$
          v_m\sim\frac{3\sqrt{6\pi}}{16\sqrt m}
                            \left(\frac{16}{27}\right)^{m/2}.
$$

## Angular localization

Use the shared forbidden intensity $I=I(x,y)$ and its equal-radius factor $J(s)$ from [§1](p17a-zero-cell.md#1-the-shared-forbidden-intensity). Again $U=(1+s)/2$ is beta with parameters $q,q$. When weighted by $U^{r/2}$ it is beta with parameters $q+r/2,q$ and concentrates exponentially near $u_*=(1+b)/(2+b)$, by the independent gamma representation and Chernoff's inequality. We have $J\le C\sqrt r\, U^{r/2}$ globally by bounding the numerator integral by its maximum times its domain length. On compact subintervals of $(0,1)$ the endpoint estimate
$$
      J=(1+O(1/r))\sqrt{2/(\pi r)}\,U^{r/2}\sqrt{U/(1-U)}
$$
still holds. Thus
$$
    \bar J\sim\sqrt{2(1+b)/(\pi r)}\,\frac{(q)_{r/2}}{(2q)_{r/2}},
    \qquad \mathbf E_s J^2=o(\bar J).
$$
Indeed outside any fixed neighborhood of $u_*$ the contribution to $\bar J$ is exponentially negligible, and inside a sufficiently small neighborhood $J$ is exponentially small.

For fixed radial intensities $X,X'>0$, uniformly when $U$ is near $u_*$,
$$
                     I/J\longrightarrow\sqrt{XX'}.
$$
To verify this let $a=\arccos(s)/2$ and measure the projected normal angle $t$ from the angular bisector. On $|t|<\pi/2-a$ the numerator of the angular representation for $I$ integrates
$$
       \min\{X\cos^r(a+t),\ X'\cos^r(a-t)\}.
$$
The denominator is the integral of a single positive-part cosine power on the circle. For $J$ use the same expression with $X=X'=1$. Put $h=rt\tan a$ and divide the integrand by $\cos^r a$. The resulting integrand tends to $\min(Xe^{-h},X'e^h)$ uniformly on bounded $h$ intervals since $a$ stays in a compact subinterval of $(0,\pi/2)$. It is dominated by $\max(X,X')e^{-|h|}$ by concavity of log cosine. Its integral thus tends to $2\sqrt{XX'}$, giving the ratio.

Since $I/J\le(X+X')/2$, averaging yields $\tau=\mathbf EI\sim(\mathbf E\sqrt X)^2\bar J\sim v_m$. Moreover
$$
  0\le \mathbf E Y^2-1-\tau
   \le C\mathbf E[(X+X')^2 e^{(X+X')/2}]\mathbf E_s J^2=o(\tau).
$$
This proves the variance equivalent and $\mathbf E(Y-W)^2=o(\tau)$ with the same product $W$ as in [§3](p17a-zero-cell.md#3-a-poisson-product-and-the-limiting-distributions).

## Normal approximation

It remains only to verify $\int w^3d\mu=o(\tau^{3/2})$ for that product argument. Set
$$
      F(c)=\tfrac12(c\log c-(1+c)\log(1+c)).
$$
The coordinate moment formula there gives $m^{-1}\log\mathbf E B^{cm}\to F(c)$ for any fixed $c>0$. Hence
$$
   \limsup m^{-1}\log\int w^3d\mu\le 3F(b/3)-F(b),
   \qquad \lim m^{-1}\log\tau=2F(b/2)-F(b)
$$
by Stirling applied also to $v_m$. The difference of the first upper bound and $3/2$ times the second limit is
$$
           3F(b/3)-3F(b/2)+F(b)/2 .
$$
It tends to zero as $b\downarrow0$ and has derivative
$$
      \tfrac14\log\frac{(b+2)^3}{(b+3)^2(b+1)}<0 .
$$
This gives the required exponential separation. The Poisson characteristic function calculation and linearization in §3 now establish the central limit theorem.

## Reviewed companion from the December campaign

PASS P17b/R070 upgrade k-order and functional only. Known scalar typical high-dimensional Poisson–Voronoi volume variance/CLT not new; Alishahi–Sharifitabar 2008 and Yao 2010,2014 radial profiles/variance order prior. New fixed finite list k, uniform topology in u∈[0,∞] rank-one Gaussian process Z L_k(u), uniform covariance, exact kth differences, exponential marginal Kolmogorov bound. Audited radial Poisson projection via add-one, overlap parameter covariance Taylor controlled second differences, split angular regions dot≤4/5 and >, gives exponentially small integrated L2 remainder. Laplace saddle q=1/sqrt3 and curvature −9 yield stated J_d; third integral exponentially smaller ratio; cap ratio for fixed s tends sqrt(s) in weighted L2 including tail bound. Dominated Minkowski integrated projection approximates full process uniformly, covariance transfer by L2. Poisson characteristic function cubic remainder Esseen and exponentially small L2 residual transfer rate. Keep only genuinely additional k/functional scope as companion. See [alishahi-sharifitabar-yao-voronoi-volume-functional-clt](supporting/alishahi-sharifitabar-yao-voronoi-volume-functional-clt.md).
