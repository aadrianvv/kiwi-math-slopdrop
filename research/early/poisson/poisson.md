# A logarithmic transition for the volumes of Poisson zero cells

Consider a Poisson process $\mathcal P$ of halfspaces $\{x:\langle u,x\rangle\le t\}$ in $\mathbb R^n$ with intensity
$$
      d\mu=2\gamma\,d\sigma(u) t^{r-1}dt,\qquad t>0 ,
$$
where $\sigma$ is uniform probability on the unit sphere, $r>0$ is the distance exponent and $\gamma>0$. Write $Z$ for their intersection. This is the zero cell of [Hörrmann, Hug, Reitzner and Thäle, (2.4)](https://arxiv.org/pdf/1403.8017#page=4), using positive offsets. For a deterministic $m$-dimensional linear subspace $L$ put
$$
     V=\operatorname{vol}_m(Z\cap L),\qquad Y=V/\mathbf EV .
$$
All results for $Y$ are independent of $\gamma$ and uniform in the ambient dimension $n\ge m$.

**Theorem.** Let $m\to\infty$ with $r\to\infty$ and $r=o(m)$. Put $q=(m-1)/2$, $(a)_s=\Gamma(a+s)/\Gamma(a)$ and
$$
        \lambda=\sqrt{2/\pi}\,\frac{m}{r^{3/2}}
                              \frac{(q)_{r/2}}{(2q)_{r/2}}.
$$
Then
$$
           \log\mathbf E Y^2\sim\lambda .
$$
Writing $G$ for a standard normal, we have the following limits.

* If $\lambda\to0$, then $\operatorname{Var}Y\sim\lambda$ and $(Y-1)/\sqrt\lambda\Rightarrow G$.
* If $\lambda\to a\in(0,\infty)$, then $Y\Rightarrow\exp(\sqrt a G-a/2)$.
* If $\lambda\to\infty$, then $Y\to0$ in probability.

For $r=o(\sqrt m)$ we have $\lambda\sim \sqrt{2/\pi}\,m r^{-3/2}2^{-r/2}$. The nondegenerate window thus has $r=(2\log m-3\log\log m)/\log 2+O(1)$. For $r\to0$ we also obtain
$$
             \log\mathbf E Y^2\sim (\log 4)m/r .
$$

This settles all ranges labeled open in [Corollary 3.16, pp. 11–12](https://arxiv.org/pdf/1403.8017#page=11). With $m=n-\ell$ for fixed nonnegative $\ell$ and $\gamma$ chosen for $\mathbf E\operatorname{vol}_n Z=1$, the section variance tends to zero for $r=b n^\alpha$, $b>0$, $0<\alpha\le1/2$, and diverges for $\alpha<0$, including positive codimension. Indeed, writing $\kappa_j$ for unit ball volume, radial integration gives
$$
  \mathbf EV=\kappa_m\Gamma(1+m/r)
             [\kappa_n\Gamma(1+n/r)]^{-m/n}.
$$
For $r\to\infty$, $r=o(n)$ this tends to $e^{\ell/2}$ by Stirling. For $r\to0$, its logarithm is $O_\ell(1+1/r)=o(m/r)$, again by Stirling (the terms involving $\log(n/r)$ with factor $m/r$ cancel).

## 1. The shared forbidden intensity

Let $A_x$ be the set of halfspaces excluding $x\in L$. Then $\mu(A_x)=c |x|^r$ for some $c>0$ by rotation and scaling. Denote by $P$ the probability measure on $L$ proportional to $e^{-\mu(A_x)}dx$. Under $P$ the direction is uniform and independent of $X=\mu(A_x)$, a gamma variable with shape $k=m/r$ and rate one. Thus $\mathbf EV=\kappa_m\Gamma(1+k)c^{-k}$ and for independent $x,y$ of law $P$,
$$
      \mathbf E Y^2=\mathbf E_{x,y} e^{I(x,y)},\qquad
      I(x,y)=\mu(A_x\cap A_y).
$$
This follows by integrating the Poisson void probability for $A_x\cup A_y$.

Write $X'=\mu(A_y)$ and $s$ for the scalar product of the two unit directions. Define
$$
      J(s)=\frac{\int_{\arccos(s)/2}^{\pi/2}\cos^r t\,dt}
                      {\int_0^{\pi/2}\cos^r t\,dt}.
$$
For equal radial intensities $X=X'$ one has $I=XJ(s)$. Indeed project the normal onto the plane of the two directions. Its radial factor cancels from the ratio, and the angular integral uses the smaller of the two positive-part cosine powers. In general $I$ is the integral of a minimum of two linear functions of $X,X'$. By monotonicity and symmetry plus concavity,
$$
         \min(X,X')J(s)\le I\le \tfrac12(X+X')J(s).
$$
In particular, writing $\tau=\mathbf E_{x,y}I$, $\bar J=\mathbf E_s J(s)$, we have for $k\to\infty$
$$
    \tau\sim k\bar J,\qquad
    e^\tau\le\mathbf E Y^2\le\mathbf E_s (1-J(s)/2)^{-2k}.           \tag{1}
$$
The equivalence uses $\mathbf E|X-k|\le\sqrt k$. The bounds are Jensen's inequality and the gamma transform.

## 2. Angular asymptotics

For $r\to\infty$, $r=o(m)$, we have
$$
    \bar J\sim\sqrt{\frac2{\pi r}}\,\frac{(q)_{r/2}}{(2q)_{r/2}}.
                                                                  \tag{2}
$$
Indeed $U=(1+s)/2$ has the beta law with parameters $q,q$. On $|s|\le 1/2$, endpoint integration gives uniformly
$$
    J(s)=(1+O(1/r))\sqrt{\frac2{\pi r}}\,U^{r/2}\sqrt{U/(1-U)} .
$$
For the numerator, integrate $-(\cos^r t)'/(r\tan t)$ by parts. The remainder is at most $O(1/r)$ times the original integral. The denominator follows by the beta integral and Stirling. After tilting by $U^{r/2}$ the beta law has parameters $q+r/2,q$ and concentrates at $1/2$. The omitted region has original probability $O(e^{-c_0m})$ for some $c_0>0$, negligible since $\mathbf E U^{r/2}\ge 2^{-r/2}/2$. This gives (2). The rising-factorial ratio is $2^{-r/2}\exp(O((r+r^2)/m))$ by Stirling, so $\log\lambda=o(m)$.

Suppose first $r\ge 20\log m$. On $|s|\le1/2$ we have $kJ(s)=o(1)$ uniformly, so $(1-J(s)/2)^{-2k}-1=(1+o(1))kJ(s)$. The rest costs $O(4^k e^{-c_0 m})=o(\lambda)$ since $k=o(m)$. Subtracting one in (1) proves the stated logarithmic equivalent here.

For $r<20\log m$ use $\Pr(|s|>v)\le C_0 e^{-c_0 m v^2}$ for $0<v<1$, immediate from the spherical density. On $|s|\le r^{-2}$ we have $J(s)\sim\bar J$ uniformly, so the upper integrand in (1) is at most $\exp((1+o(1))\lambda)$. On $r^{-2}<|s|\le B/\sqrt r$ for fixed large $B$, the uniform bound $J(s)\le e^{-c_1r}$ holds eventually. Hence this region contributes at most
$$
      C_0\exp(2k e^{-c_1 r}-c_0m/r^4)=o(\lambda).
$$
On $|s|> B/\sqrt r$ use $C_0 4^k e^{-c_0 B^2 m/r}=o(\lambda)$ by choosing $B$ large. Both errors are smaller than any inverse power of $m$, while $\lambda$ is at least an inverse power. This proves $\log\mathbf EY^2\sim\lambda$ also in this range.

For $r\to0$ the upper bound $4^k$ in (1) suffices. Fix $0<\delta<1$. Requiring $J(s)\ge1-\delta$ costs at most $e^{O_\delta(m)}$ as a reciprocal probability, by taking a fixed small angle and using the integral formula for $J$. Require both $X,X'$ in $[2k,2k+1]$ as well, each with probability $\exp(-(1-\log2+o(1))k)$ by the gamma density and Stirling. On this event $I\ge2k(1-\delta)$. Letting $\delta\downarrow0$ gives the asserted logarithmic equivalent.

## 3. A Poisson product and the limiting distributions

Return to $r\to\infty$, $r=o(m)$. Define a deterministic weight on halfspaces by
$$
    w(h)=P\{x:h\in A_x\},\qquad
    W=e^k\prod_{h\in\mathcal P}(1-w(h)).
$$
Then $0\le w\le 1/2$, $\int w\,d\mu=k$, $\int w^2d\mu=\tau$, by symmetry and Fubini, so the product converges almost surely. By the Poisson generating functional,
$$
  \mathbf EW=1,\quad \mathbf EW^2=e^\tau,\quad
  \mathbf E[YW]=\int\exp\left(\int_{A_x}w\,d\mu\right)dP(x)\ge e^\tau .
$$
The last identity uses $Y=\int e^{\mu(A_x)}\mathbf1_{\{\mathcal P(A_x)=0\}}dP(x)$. In particular
$$
         \mathbf E(Y-W)^2\le\mathbf E Y^2-e^\tau=o(\tau)
                              \qquad(\lambda=O(1)),                 \tag{3}
$$
by $\tau\sim\lambda$ and the preceding estimates.

To bound $\int w^3d\mu$, take three independent points of law $P$ and integrate the intensity of the common intersection of their three forbidden sets. After integrating the offset, bound the minimum of the three positive-part powers by their geometric mean. If $B$ denotes the positive part of the first coordinate of a uniform direction in $L$, this gives
$$
     \int w^3d\mu\le(\mathbf E X^{1/3})^3
               \frac{(\mathbf E B^{r/3})^3}{\mathbf E B^r}
         \le k\exp\left(-\tfrac12r\log3+o(r)\right).
$$
Indeed, condition on the halfspace normal. Its projection length onto $L$ occurs to power $r$ in both numerator and normalizing constant and cancels after integration. The remaining moments are
$$
   \mathbf E B^t=\frac{\Gamma(m/2)\Gamma((t+1)/2)}
                             {2\sqrt\pi\,\Gamma((m+t)/2)} .
$$
Stirling gives the exponent with error $O(\log r+(r+r^2)/m)$. By (2), $3>2^{3/2}$ implies $\int w^3d\mu=o(\tau^{3/2})$.

Consequently $\int w(d\mathcal P-d\mu)/\sqrt\tau\Rightarrow G$, by expanding the Poisson characteristic exponent to second order. For bounded $\tau$,
$$
       \log W=-\int w(d\mathcal P-d\mu)-\tau/2+o_P(\sqrt\tau).
$$
Indeed the integrated third-order remainder has expected absolute value $O(\int w^3d\mu)=o(\sqrt\tau)$, and $\operatorname{Var}(\int w^2d\mathcal P)=\int w^4d\mu=o(\tau)$. This expansion and (3) prove the first two distributional conclusions.

Finally suppose $\tau\to\infty$ and put $S=\int w(d\mathcal P-d\mu)$. Under the original law $S$ has mean zero and variance $\tau$. Under the probability law weighted by $Y$, first draw $x$ from $P$ and then condition the process on no points of $A_x$. The conditional mean of $S$ is $-\int_{A_x}w\,d\mu$, and its conditional variance is at most $\tau$. By the overlap bounds,
$$
   \int_{A_x}w\,d\mu=\mathbf E_y I(x,y)
                \ge \bar J\,\mathbf E_{X'}\min(X,X')\ge (1-o(1))\tau
$$
on the event $|X-k|\le k^{3/4}$, whose probability tends to one. Hence $E=\{S>-\tau/2\}$ satisfies $\Pr(E)\to1$ and $\mathbf E[Y\mathbf1_E]\to0$ by Chebyshev. This proves $Y\to0$ in probability.
