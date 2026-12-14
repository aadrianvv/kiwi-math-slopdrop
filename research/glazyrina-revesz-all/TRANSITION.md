# The full boundary transition, uniformly in degree, width and power

Research draft; companion to the [universal width lower bound](WIDTH.md). Denote by $M_{n,q}(K)$ the infimum of $\|p'\|_q/\|p\|_q$ over degree-exactly-$n$ polynomials with all roots in a compact convex planar set $K$ of diameter $d>0$, minimum width $w\ge0$. Use arc length on $\partial K$ (ordinary length on a degenerate segment). Then, for every $n\ge1$ and $0<q\le\infty$,
$$
 \boxed{\displaystyle M_{n,q}(K)\asymp
 \frac nd\left(\frac wd+\sigma\right),\qquad
 \sigma=\min\left(1,\frac1{\sqrt{n\min(q,1)}}\right).}
 \tag{1}
$$
Both comparison constants are absolute. This is a simultaneous estimate, not an exact numerical constant. For $q=\infty$ this order is known: see [Komarov](https://arxiv.org/abs/2505.13285), combining the earlier lower estimates with a matching upper construction. The fixed-power interval orders are classical; see [Glazyrina–Révész, pp. 5–6](https://arxiv.org/pdf/2407.18404#page=5) for background. The width-scale upper constructions of [Glazyrina–Goryacheva–Révész](https://arxiv.org/abs/2306.14315) are also close precedents. Our upper bound again puts the roots at diameter endpoints.

## 1. The second lower bound

For the lower bound assume $d=1$, analytic boundary $\Gamma$, interior roots and finite $q$ as in the width proof. By that proof it suffices to show $\|p'\|_q\ge c n\sigma\|p\|_q$. Put $F=p'/(np)$, and write $\mathbb E$ for averaging over roots $a$. Fix $x\in\Gamma$ with $|F(x)|\le\kappa\sigma/2$, where $\kappa=1/100$. Write $b_y$ for the outward unit normal at $y\in\Gamma$. As in (2) of the width proof there is $0<H\le2\kappa\sigma$ with
$$
 |F(x+Hb_x)|=\kappa\sigma.
$$
We do not assume any interior disk at this scale.

**Unweighted estimate.** For every $\tau>0$,
$$
 |\{y\in\Gamma\cap B(x,H/16):|F(y)|\le\tau\sigma\}|
 \le C\sqrt\tau\,H.
 \tag{2}
$$
To see this, set $z_y=y+Hb_y$ and $A_y=\mathbb E|z_y-a|^{-2}$. Then $H A_y\le\operatorname{Re}(b_y F(z_y))$ by support. For $|y-x|\le H/16$, Cauchy–Schwarz gives
$$
 |F(z_y)-F(z_x)|\le3H\sqrt{A_y A_x}
 \le3\sqrt{|F(z_y)||F(z_x)|}.
$$
Hence $|F(z_y)|\asymp\kappa\sigma$. Partition the normals of the portion under consideration into eight sectors of angle $\pi/4$. In each nonempty class take a representative $y$. For every $\xi$ in the same class,
$$
 b_\xi\cdot(z_y-\xi)\ge H/\sqrt2-H/8\ge H/2 .
$$
Thus from the pole $z_y$ the exterior harmonic density on the class is at least $c/H$ by tangent half-plane comparison. The rest of §3 of the width proof applies verbatim with pole $z_y$ and threshold $\tau\sigma$: the disk $B(z_y,H)$ is exterior, so the same boundary-to-pole derivative estimate for the exterior map holds, and $|F(z_y)|\gtrsim\kappa\sigma$. This gives length $O(\sqrt\tau H)$ in each class and proves (2).

**Small and moderate powers, $0<q\le2$.** Let $J$ be a boundary arc starting at $x$ of length $H/100$. Then
$$
 \fint_J\log\frac{|p(y)|}{|p(x)|}\,ds(y)\ge -C n H\sigma .
 \tag{3}
$$
In fact the fraction of roots with $|a-x|<2H$ is at most $9H^2 A_x\le 9\kappa H\sigma$. For each such root the average log distance ratio is at least $-C$ by $|\Gamma\cap B(a,t)|\le 2\pi t$ and the length of $J$. For the remaining roots we have pointwise
$$
 \log\frac{|y-a|}{|x-a|}
 =\operatorname{Re}\frac{y-x}{z_x-a}+O\!\left(\frac{H^2}{|z_x-a|^2}\right).
$$
Indeed, expand first with denominator $x-a$ and then change it to $z_x-a$, using $|x-a|\ge2H$. The average over all roots of the linear term is bounded in modulus by $H|F(z_x)|$; deleting the near roots costs at most their fraction as $|z_x-a|\ge H$. This proves (3).

Since $qn H\sigma\le 2\kappa qn\sigma^2\le4\kappa$, Jensen now yields
$$
 |p(x)|^q\le C\left(\fint_J |p|^{q/2}\,ds\right)^2
 \le C' \big(M(|p|^{q/2})(u)\big)^2,\qquad u\in\Gamma\cap B(x,H/16),
$$
using the same radius-normalized maximal function as in the width proof. Applying §4 there with (2) and $\sigma$ instead of $w$ gives the claimed bound uniformly in these powers.

**Large powers, $q\ge2$.** Choose an absolute $\tau\le\kappa/2$ so small that (2) gives length at most $H/200$ on its left. At each $x$ with $|F(x)|\le\tau\sigma$ there is consequently a subset $J'$ of the above arc $J$, of at least half its length, where $|p|\le |p'|/(n\tau\sigma)$. Along $J$,
$$
 |p(x)|\le\fint_{J'}|p|\,ds+\int_J |p'|\,ds
 \le C\big(1/(n\sigma)+H\big) M(|p'|)(x)
 \le \frac{C'}{n\sigma} M(|p'|)(x),
$$
since here $\sigma=1/\sqrt n$. At the remaining points we already have $|p(x)|\le |p'(x)|/(n\tau\sigma)$. The maximal operator has absolute norm uniformly on $L^q$ for $q\ge2$ by its $L^2$ and $L^\infty$ bounds, concluding the proof.

## 2. Matching construction

Scale to $d=2$ and diameter endpoints $-1,1$. Write $z=x+iy$. We have $|x|\le1$, $|y|\le w$: any triangle formed by the diameter and $z$ has least altitude $|y|$, hence minimum width $|y|$ (equivalently use the triangle area and the fact that each projection length is at most two). Set $Q=nq$, $\ell=\max(1,q)$.

For any $n,q$, the polynomial $(z-1)^n$ gives an upper bound $C n$. Indeed $L(t)=\log\fint_\Gamma |z-1|^t\,ds$ is convex for $t\ge0$ with $L'(0+)\ge-C$ by the arc-length ball bound and the lower bound on total length. Thus $L((n-1)q)-L(nq)\le C q$. This suffices if $w\ge1/32$ or $\min(n,Q)<16$.

Otherwise $w<1/32$ and $\ell\le Q/16$, $\sigma=\sqrt{\ell/Q}$. Write $n=2m+r$ with $r\in\{0,1\}$, and take
$$
 p(z)=(1-z^2)^m(1+z)^r,\qquad
 h(z)=\left|\frac{p'(z)}{np(z)}\right|=\frac{|z-r/n|}{|1-z^2|}.
$$
Use the probability $d\nu=|p|^q ds/\|p\|_q^q$; it suffices to bound the $\ell$-th mean of $h$ by $C(w+\sigma)$, since $\ell\ge q$. On $|x|\le4w$ this holds pointwise. The denominator satisfies
$$
 \int_\Gamma |p|^q\,ds\ge c Q^{-1/2}2^{-q}
$$
by the part $|x|\le Q^{-1/2}$ of length at least $2Q^{-1/2}$, where $|1-z^2|\ge 1-x^2$ and $|1+z|\ge 1/2$.

For $|x|\ge4w$ we have
$$
 |1-z^2|^2=(1-x^2)^2+2(1+x^2)y^2+y^4
 \le 1-x^2+5 w^2\le 1-\tfrac12 x^2 .
$$
As $mq-\ell\ge Q/4$, this gives on that region
$$
 h^\ell |p|^q\le
 2^q(2|x|+1/n)^\ell e^{-cQ x^2}
 \le 2^q(C\sigma)^\ell e^{-c' Q|z|^2},
$$
using the elementary Gaussian maximum, $1/n\le\sigma$, and $|z|\le2|x|$. The last Gaussian integrates to $O(Q^{-1/2})$ by the boundary ball bound. Upon dividing by the denominator and taking the $\ell$-th root, the factors exponential in $q$ cost only an absolute constant. This proves the upper bound.

## 3. Limits

For the lower estimate remove the smooth and interior-root restrictions exactly as in §5 of the width proof. For a segment take ellipses collapsing onto it; arc integrals of continuous functions converge to twice their ordinary integrals on that segment by the standard ellipse parametrization and dominated convergence. The upper construction applies directly on the segment. The endpoint $q=\infty$ follows by taking limits for each polynomial (the upper construction is fixed for all sufficiently large $q$). Scaling gives (1).
