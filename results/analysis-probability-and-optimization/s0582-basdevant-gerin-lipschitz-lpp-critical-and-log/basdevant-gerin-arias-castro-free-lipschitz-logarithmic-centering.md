# Exact logarithmic centering for free-endpoint Lipschitz paths

[Basdevant–Gerin, Ann. IHP Probab. Stat. 58 (2022), 1849–1868](https://doi.org/10.1214/21-AIHP1220), [Theorem 5(ii) and concluding remarks, author PDF pp. 5 and 21](https://arxiv.org/pdf/2001.06290#page=21), show that the noncentral deviation from the shape is larger than $t^{1/3}$ and smaller than each $t^{1/3+\epsilon}$; they expressly leave its exact order open. They already use parallel independent corridors of width of order $t^{3/4}$ for divergence on the $t^{1/3}$ scale. We obtain the exact order and leading constant, including the original free Lipschitz graph experiment in [Arias–Castro–Donoho–Huo–Tovey §5.2](https://mathweb.ucsd.edu/~eariasca/papers/CTD-th.pdf#page=32) and [its 2006 normalization correction](https://doi.org/10.1239/aap/1151337086). The new upper bound uses a coarse endpoint covering with inexpensive random connectors; the matching lower sharpens the corridor count to the natural $t^{2/3+o(1)}$ width and uses the sharp moderate-deviation coefficient. The related [Hammond–Sarkar Poisson LPP moduli](https://arxiv.org/abs/1804.07843) and [Baslingker–Basu–Bhattacharjee–Krishnapur Airy-extrema limits](https://arxiv.org/abs/2406.11826) concern different statistics (temporal modulus / short-polymer displacement, and maxima of limiting Airy processes respectively). This is an exact correction to shape centering, not a theorem about the distribution centered by the true mean and standardized by the standard deviation.

## 1. Rectangle theorem and pointwise input

In a unit planar Poisson process let $M(T,W)$ be the largest count on a 1-Lipschitz graph spanning $[0,T]$ and lying in the box $[0,T]\times[0,W]$, both endpoint heights free. For $W=T^{\gamma+o(1)}$ with fixed finite $\gamma>2/3$, put
$$
a_T=T/\sqrt2,\qquad \sigma_T=a_T^{1/3},\qquad
b_T=\left(\tfrac34(\gamma-2/3)\log T\right)^{2/3}.
$$
Then
$$
\frac{M(T,W)-2a_T}{\sigma_T b_T}\ \longrightarrow\ 1
\quad\text{in probability and in every fixed }L^p,\ 1\le p<\infty .
\tag{1}
$$
In particular means and all medians have the same second-order equivalent.

In space–time coordinates $(t,y)$, write $(t,y)\preceq(t',y')$ if $t'-t\ge|y'-y|$, and $L((t,y),(t',y'))$ for full-plane Poisson last passage between such endpoints. A rotation/reflection to $(u,v)=((t+y)/\sqrt2,(t-y)/\sqrt2)$ is area preserving and sends $\preceq$ to coordinatewise increasing order. The passage count has the law of $Z(s)$, the usual point-to-point count in a unit-intensity square of side
$$
s={1\over\sqrt2}\sqrt{(t'-t)^2-(y'-y)^2};
\tag{2}
$$
an area-preserving diagonal rescaling of the rectangle in $(u,v)$ proves the law. A finite chain with endpoint heights in $[0,W]$ interpolates by a 1-Lipschitz polygonal graph in the box; an arbitrary chain in the box can also be extended horizontally before and after the first/last sampled point. All uses of concatenation across deterministic time levels are unaffected by boundary counts, since there are no Poisson points at those time levels.

The sharp uniform Poisson upper estimate of [Löwe–Merkl, Theorem 1.3](https://pure.tue.nl/ws/files/3380521/553767.pdf#page=7) and the [Löwe–Merkl–Rolles lower estimate, Theorem 1.2](https://pure.tue.nl/ws/files/2950557/548466.pdf#page=5) give
$$
\log\Pr\{Z(s)>2s+h s^{1/3}\}=-(4/3+o(1))h^{3/2},\qquad
\log\Pr\{Z(s)<2s-h s^{1/3}\}=-(1/12+o(1))h^3
\tag{3}
$$
when $h\to\infty$ and $h=o(s^{2/3})$. To see the normalization, the upper theorem uses $\vartheta=2s/\ell$ and $H=(\ell-2s)/\ell^{1/3}$. Its exponent is $2\ell(\sqrt{1-\vartheta^2}-\operatorname{arcosh}(1/\vartheta))$. Writing $\vartheta=\operatorname{sech}u$ gives $\tanh u-u\sim-u^3/3$; the prefactor has logarithm $O(\log h)$ in this regime. The lower theorem uses $H=(2s-\ell)/\ell^{1/3}\sim h/2^{1/3}$ and exponent $-H^3/6$. Integer threshold changes do not affect either equivalent.

We also use the following rough *aspect-uniform* upper consequence of the same Theorem 1.3: for each fixed $C$, all $0\le s\le CT$ and $v\ge T^{1/3}(\log T)^{1/2}$ at large $T$,
$$
\Pr\{Z(s)>2s+v\}\le
C'\exp\{-c v^{3/2}/\sqrt{T+v}\}.
\tag{4}
$$
Indeed, the theorem is uniform on $0<\vartheta<1$ as $H\to\infty$; with $\ell=\lfloor 2s+v\rfloor$ that condition holds uniformly here. The function $\operatorname{arcosh}(1/\vartheta)-\sqrt{1-\vartheta^2}$ is at least $c(1-\vartheta)^{3/2}$ on $(0,1)$, by the expansion at $1$ and positivity elsewhere. The prefactor is at most $C/[\ell(1-\vartheta^2)^{3/2}]\le C\ell^{1/2}/(\ell-2s)^{3/2}$, bounded in this range. The zero-area case is deterministic. This avoids any issue if a subrectangle in the proof is nearly degenerate.

## 2. Lower bound: disjoint corridors for the extremal tail

Write $w=T^{2/3}$ and $R=w\log T$. For a fixed height $y$, let $Z_y$ be the full-plane count from $(0,y)$ to $(T,y)$, and $Z_y^{\mathrm{strip}}$ the same with a restriction to $|z-y|\le R$. Except on probability $\exp(-c(\log T)^3)$, no path between these endpoints leaving the strip can collect as many as $2a_T-c_0 R^2/T$, for a fixed sufficiently small positive $c_0$.

Here is a direct proof. A possible departure point lies in the reachability diamond, of vertical and horizontal size $O(T)$. Enclose the point $(t,z)$ in the time order between two deterministic brackets $(\lfloor t\rfloor-2,\lfloor z\rfloor)$ and $(\lfloor t\rfloor+3,\lfloor z\rfloor)$, respectively before and after it. There are $O(T^2)$ bracket pairs (uniformly in $y$). A path through this point has score at most the sum of last passages from $(0,y)$ to the later bracket and from the earlier bracket to $(T,y)$; possible overlap only increases the bound. The two time differences sum to $T+5$, and their vertical displacements have common magnitude at least $R-1$. Formula (2), $\sqrt{u^2-d^2}\le u-d^2/(2u)$ for $0\le d\le u$, and the reciprocal sum bound $u_1^{-1}+u_2^{-1}\ge4/(T+5)$ show that the two shape values add to at most $2a_T-c_1 R^2/T$. Only comparable endpoints occur, and their square sides are $O(T)$. Apply (4) to each term with $v$ a small fixed multiple of $R^2/T=T^{1/3}(\log T)^2$, then union bound over the bracket pairs. Constants can absorb the polynomial count.

Consequently, for every fixed $0<\eta<1$, (3) and that superpolynomial error give
$$
\Pr\{Z_y^{\mathrm{strip}}>2a_T+(1-\eta)\sigma_T b_T\}
=T^{-(\gamma-2/3)(1-\eta)^{3/2}+o(1)}.
\tag{5}
$$
The equality holds because $Z_y$ has law $Z(a_T)$, and a high-valued unrestricted path must remain in the strip on the good event. Use centers at least $3R$ apart, with the strips fully inside $[0,W]$. This gives $T^{\gamma-2/3+o(1)}$ independent restricted scores, independent because they use disjoint Poisson restrictions. By (5) at least one succeeds with probability tending to one. The lower bound in (1) follows.

## 3. Upper bound: anchor padding without losing the log constant

Cover the endpoint height interval $[0,W]$ by $O(1+W/w)$ intervals of radius $w$, using a grid of centers with spacing $w$. Fix a small constant $\delta>0$. For a starting height in the interval centered at $p$ use the external anchor $(-\delta T,p)$; for an end height in the interval centered at $q$ use the anchor $((1+\delta)T,q)$. Extend the process outside the box independently. We first show that with superpolynomially high probability, **all** these connectors have score at least
$$
\sqrt2\,\delta T-O_\delta(T^{1/3})-\sigma_T(\log T)^{1/2}.
\tag{6}
$$
At the start, every height $z$ in a grid interval can be reached from its deterministic inner anchor $(-2,\lfloor z\rfloor)$ without using a point. The score up to that inner anchor is a lower bound for the full initial connector, and the time gap is $\delta T-2$ while vertical difference is at most $w+1$. The shape by (2) is at least $\sqrt2\delta T-O_\delta(T^{1/3})$. The same uses a deterministic inner anchor $(T+2,\lfloor z\rfloor)$ on the right. Only polynomially many deterministic center/inner-anchor pairs occur; (3) gives error $\exp(-c_\delta(\log T)^{3/2})$ per pair, proving (6) by a union bound. There is no independence requirement. In particular both connector losses beyond their common linear shapes are $o(\sigma_T b_T)$.

If an admissible graph attains more than $2a_T+(1+\eta)\sigma_T b_T$, where $\eta>0$ is fixed, superadditivity and (6) give some anchor-to-anchor full-plane passage greater than
$$
2a_T(1+2\delta)+(1+\eta-o(1))\sigma_T b_T .
\tag{7}
$$
Only pairs with $|p-q|\le T+2w$ can occur, since the original endpoints were comparable. Call a pair near if $|p-q|\le w\log T$. The number of near pairs is at most $C(1+W/w)(1+\log T)=T^{\gamma-2/3+o(1)}$. In every near pair the square-side parameter is at most $(1+2\delta)a_T$, so its upper tail at (7) is bounded by the upper tail of $Z((1+2\delta)a_T)$ by monotonicity in the square side. Formula (3) bounds this by
$$
T^{-(\gamma-2/3)(1+\eta-o(1))^{3/2}/\sqrt{1+2\delta}+o(1)}.
$$
Choose $\delta>0$ sufficiently small compared with $\eta$, so the exponent exceeds $\gamma-2/3$, and sum over near pairs. For farther pairs (2) reduces the shape by at least $c_\delta w^2(\log T)^2/T=c_\delta T^{1/3}(\log T)^2$ from $2a_T(1+2\delta)$. Formula (4) then gives $\exp(-c_\delta(\log T)^3)$ per pair, which beats even the square of the number of grid intervals. Combined with (6), this proves the upper bound in probability.

For uniform integrability of every fixed power, fix $\delta$, keep the connector good event, and replace $1+\eta$ by $u\ge u_0$ in (7). For all possible anchor pairs the square-side parameter is bounded by $(1+2\delta)a_T$, and (4) gives an upper bound $T^{O(1)}e^{-c u\log T}$ after summing, since $v\asymp u T^{1/3}(\log T)^{2/3}$ and $v^{3/2}/\sqrt{T+v}\ge c u\log T$ for $u\ge1$. The bad connector event has superpolynomial probability while the number of points of the original box has moments polynomially bounded in $T$, so Cauchy–Schwarz removes it in all fixed moments. For the negative part, use any one interior strip in §2. Except on a superpolynomial event, $Z_y\ge2a_T-\sigma_T(\log T)^{1/2}$ by (3), and there is no such near-shape path leaving the strip by the same departure estimate. Thus the negative normalized deviation is uniformly $o(1)$ there and the exceptional event contributes negligibly (the score is nonnegative). This completes (1).

## 4. Two named applications

**Arias–Castro–Donoho–Huo–Tovey.** For $\kappa>0$ fixed and intensity $n$ on the unit square, the map $(x,y)\mapsto(\sqrt{\kappa n}\,x,\sqrt{n/\kappa}\,y)$ yields intensity one on $(T,W)=(\sqrt{\kappa n},\sqrt{n/\kappa})$ and sends $\kappa$-Lipschitz graphs to 1-Lipschitz graphs. Thus $\gamma=1$, and the original maximum $N_n$ satisfies
$$
\frac{N_n-\sqrt{2\kappa n}}{n^{1/6}(\log n)^{2/3}}\ \longrightarrow\
2^{-13/6}\kappa^{1/6}.
\tag{8}
$$
This is also true for exactly $n$ iid uniform points, by monotonicity using Poisson means $n\pm\sqrt n\log n$ on a common iid list. The means straddle $n$ in count except with superpolynomial probability, and shift the leading center by only $O(\log n)$, negligible in (8). For moment transfer on the bad count event the fixed-count statistic is at most $n$, and Poisson moments have polynomial growth; on the good event the same sandwich bounds both tails. In particular (8) holds for the mean and median as well. This applies both to the literal 1-Lipschitz setting and to the constant-2 simulation corrected in 2006. It rules out a Tracy–Widom law on the ordinary $n^{1/6}$ scale **centered at the leading shape alone**, not their separate empirically mean-centered, standard-deviation-normalized claim.

**Basdevant–Gerin.** In their unit-Poisson rectangle $[0,at]\times[0,bt]$ let $0\le\alpha<\beta<\infty$, and write $m=(\alpha+\beta)/2$. For the high aspect noncentral regime $b/a>m$, the area-preserving map
$$
X=\sqrt{(\beta-\alpha)/2}\,x,\qquad
Y=\sqrt{2/(\beta-\alpha)}(y-mx)
$$
converts the cone $\alpha(x'-x)\le y'-y\le\beta(x'-x)$ to $|Y'-Y|\le X'-X$. The image parallelogram has horizontal extent $T=a t\sqrt{(\beta-\alpha)/2}$ and at $X$ its vertical interval is $[-cX,H-cX]$, with $c=2m/(\beta-\alpha)$ and $H=bt\sqrt{2/(\beta-\alpha)}$. Since $H-cT>0$, it is between the rectangles $[0,T]\times[0,H-cT]$ and $[0,T]\times[-cT,H]$, both of height $\Theta(T)$. Longest chains are monotone in the domain, so (1) squeezes both leading orders at the same $T$. In the low aspect regime $b/a<2/(1/\alpha+1/\beta)$ swap $x,y$ and use reciprocal slopes (this regime requires $\alpha>0$). This now gives $T=bt\sqrt{(1/\alpha-1/\beta)/2}$. In either strict regime set $f=f^{\alpha,\beta}(a,b)$ from their Theorem 2, so $2a_T=tf$. Their exact second-order correction is therefore
$$
\frac{L^{\alpha,\beta}(at,bt)-t f}{t^{1/3}(\log t)^{2/3}}
\ \longrightarrow\ 4^{-2/3}(f/2)^{1/3}
\tag{9}
$$
in probability and every fixed $L^p$. The monotone sandwich suffices for the moment statement since both normalized bounds converge in $L^p$ to the same constant. This supplies the exact order left open for their two strict noncentral regimes. Neither critical aspect equality nor the fluctuation distribution around the new second-order center is claimed.