# A universal width bound for boundary Turán–Erőd inequalities

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r421.md). This is not peer review or formal verification.

Glazyrina and Révész ask for order $n$ on every compact convex domain, and more sharply for a lower constant proportional to the minimum width divided by the squared diameter. See [Conjectures 1 and 2 in §5 of their polygon paper](https://arxiv.org/pdf/2407.18404#page=18), which points to their [2018 paper](https://doi.org/10.1134/S0081543818080084) for the stronger conjecture; the first conjecture goes back to [their 2015 preprint](https://arxiv.org/pdf/1512.08268#page=30). The polygon case of the order conjecture and the earlier general logarithmic-loss result are important precedents; see the polygon paper and its references. The sup-norm width estimate is due to Halász and Révész. For upper constructions see also [Glazyrina, Goryacheva and Révész](https://arxiv.org/abs/2306.14315).

## Theorem

Suppose $K\subset\mathbb C$ is compact and convex, with diameter $d$ and minimum width $w>0$. Write $\Gamma=\partial K$ and $ds$ for arc length. If $p$ has exact degree $n\ge1$ and all its roots belong to $K$, then for $0<q\le\infty$,
$$
 \boxed{\displaystyle
 \|p'\|_{L^q(\Gamma,ds)}
 \ \ge\ c\,\frac{w}{d^2}\,n\,\|p\|_{L^q(\Gamma,ds)}}
 \tag{1}
$$
with an **absolute** $c>0$. In particular this gives the proposed width dependence with no large-degree cutoff.

We first take $d=1$, the boundary a regular analytic Jordan curve, the roots strictly interior, and $q$ finite. All constants below are numerical. Use
$$
 F(z)=\frac{p'(z)}{np(z)}=\mathbb E\frac1{z-a},
$$
where $a$ is uniformly drawn from the roots counted with multiplicity. Our aim is a bound for the lower tail of $|F|/w$ under the probability proportional to $|p|^q ds$. Small values of $|F|$ give two facts at a common local scale: an interior disk sees at least the boundary value of $|p|$, and the exterior harmonic measure controls the unweighted distribution of small values of $|F|$.

## 1. A scale determined from outside

Fix $\kappa=1/100$ and take a small absolute $\delta\in(0,\kappa)$ to be specified. At a point with $|F|\le\delta w$, translate and rotate so the point is $0$ and $K$ lies in the upper half-plane. Write $a=u+iv$, $r=|a|\le1$. Then
$$
 m:=\operatorname{Im}F(0)=\mathbb E\frac{v}{r^2}\le\delta w.
$$
There is an $H\in(0,2\kappa w]$ with
$$
 F(-iH)=R+iI,\quad |R+iI|=\kappa w,\qquad
 R=-\mathbb E\frac{u}{D},\qquad I=\mathbb E\frac{H+v}{D},
 \qquad D=|a+iH|^2.
 \tag{2}
$$
Indeed $\operatorname{Im}F(-it)\ge t/(1+t)^2$, so use continuity.

We claim $B(iH,H/4)\subset\operatorname{int} K$. Otherwise a separating supporting line gives a unit vector $b=(b_1,b_2)$ with
$$
 b\cdot y\le H b_2+H/4 \qquad(y\in K).
$$
Thus $b_2\ge-1/4$. If $|b_1|<w/4$, then $b_2>1/2$ and every point of $K$ has height at most $(5H/4+w/4)/b_2<w$, impossible. Hence $|b_1|\ge w/4$. But
$$
 |b_1|\mathbb E\frac{|u|}{D}
 \le 2\mathbb E\frac{(b_1u)_+}{D}+|b_1 R|
 \le 4I+|R|\le5\kappa w ,
$$
since $(b_1u)_+\le2H+v$. This contradicts
$\mathbb E(|u|/D)\ge\mathbb E D^{-1/2}-I\ge(1+H)^{-1}-I>1/2$.

## 2. Interior logarithmic gain

Let $\rho=1/32$, $s=\rho\,\operatorname{sgn}(R)$ and $z_*=H(s+i)$. For each root we have
$$
 \log\frac{\max(|z_*-a|,\rho H)}{r}
 \ \ge\ \frac14\frac{H^2}{D}
       -s\frac{Hu}{D}-C\frac{Hv}{r^2}.
 \tag{3}
$$
For details, set $N=r^2+H^2$, $Q=H^2/N$, $Y=Hu/N$, and $V=Hv/N$. The left side is
$$
 \tfrac12\log(N/r^2)
 +\tfrac12\log\max(1+s^2Q-2sY-2V,\rho^2 Q).
$$
The first term is at least $Q/2$. The second is at least
$\frac12\log(1-2sY)-C V$: for $V\le1/8$ the shifted argument stays bounded below, and for $V>1/8$ we have $Q\ge V^2>1/64$, so the cutoff gives this estimate as well. Since $|Y|\le\sqrt Q$ and $|s|\le1/32$, the latter bound is at least $-sY-Q/4-C V$. Replacing $N$ by $D=N(1+2V)$ in $Q/4-sY$ costs at most $C V$, proving (3).

By the circle mean formula for $\log|z-a|$, (3) implies
$$
 \frac1n\fint_{|z-z_*|=\rho H}
 \log\frac{|p(z)|}{|p(0)|}\,ds(z)
 \ \ge\ H\left(\frac{I-m}{4}+\rho |R|-C m\right)
 \ \ge\ 0
 \tag{4}
$$
if $\delta>0$ is chosen small enough, since $\mathbb E(v/D)\le m$ and $I+|R|\ge\kappa w$. Consequently at some $z\in B(iH,H/8)$ we have $|p(z)|\ge|p(0)|$.

Use the boundary maximal function
$$
 M f(y)=\sup_{t>0}\frac1t\int_{\Gamma\cap B(y,t)} |f|\,ds,
 \qquad y\in\Gamma .
$$
It is bounded on $L^2(ds)$ with absolute norm. Indeed $|\Gamma\cap B(y,t)|\le2\pi t$ by perimeter monotonicity for the intersection with the disk. This gives the $L^\infty$ bound and, by the disjoint-ball covering lemma with fivefold dilations, weak type $(1,1)$, hence the assertion.

For $f=|p|^{q/2}$, (4) gives, with an absolute constant,
$$
 |p(0)|^q\le C\, (Mf(y))^2\qquad(y\in\Gamma\cap B(0,H/16)).
 \tag{5}
$$
To prove this let $\omega_z$ be harmonic measure in $\operatorname{int}K$ from the point just obtained. Subharmonicity bounds $|p(0)|^{q/4}$ by $\int_\Gamma \sqrt f\,d\omega_z$. The density of $\omega_z$ at $\xi$ is at most $1/(\pi|z-\xi|)$ by comparison with the tangent half-plane: compare Green functions by domain inclusion and then their inward normal derivatives at the common boundary point. In particular it is $O(1/H)$ by the interior disk. On $|\xi|\le4H$ we thus have $\int f\,d\omega_z\le C Mf(y)$, and the same estimate holds on each annulus $t<|\xi|\le 2t$ for $t=2^j4H$, $j\ge0$, by the $O(1/t)$ density there. Moreover the harmonic mass of this annulus is $O(H/t)$, since one must reach the semicircle of radius $t$ before leaving the upper half-plane. Equivalently compare with the half-disk barrier $(2/\pi)\arg((t+z)/(t-z))$. Cauchy–Schwarz on each piece and the geometric sum now give $\int \sqrt f\,d\omega_z\le C\sqrt{Mf(y)}$, proving (5).

## 3. Local small-value bound from the exterior

We prove that at the **same** scale $H$, for every $\tau>0$,
$$
 \left|\{\xi\in\Gamma\cap B(0,H/16): |F(\xi)|\le\tau w\}\right|
 \ \le\ C\tau\,H .
 \tag{6}
$$
The length bars here denote arc length. For $|\xi|<H/16$ let $b$ be the outward unit normal at $\xi$. The interior disk gives $b\cdot(iH-\xi)\le-H/4$, so $b\cdot(-iH-\xi)\ge H/8$. Thus the exterior tangent half-plane contains the pole $-iH$ at depth at least $H/8$. Since that half-plane lies in the exterior $\Omega=\widehat{\mathbb C}\setminus K$, the Green function comparison now gives a **lower** bound
$$
 \frac{d\omega}{ds}(\xi)\ge c_0/H
 \tag{7}
$$
for harmonic measure $\omega$ of $\Omega$ from $-iH$.

Let $\Phi$ map the exterior disk conformally onto $\Omega$, with $\Phi(z)=b_0z+O(1)$ at infinity, $b_0>0$. The analytic boundary ensures conformal extension across the circle. Put $\Phi(z_0)=-iH$, $r_0=|z_0|>1$. Here $r_0$ is bounded absolutely. In fact $b_0\ge1/4$ by the Koebe quarter theorem applied to $1/(\Phi(1/z)-a_1)$ with $a_1,a_2$ diameter endpoints: the disk map has derivative $1/b_0$ at zero and omits $1/(a_2-a_1)$. Also $|\Phi(z)-b_0 z|\le 1+b_0$ on the exterior by its boundary values, giving $b_0 r_0\le H+1+b_0$.

By the exterior disk Poisson kernel,
$$
 \frac{d\omega}{ds}(\Phi(\lambda))
 =\frac{r_0^2-1}{2\pi|z_0-\lambda|^2|\Phi'(\lambda)|},
 \qquad |\lambda|=1 .
$$
Consequently, whenever $|\Phi(\lambda)|<H/16$,
$$
 |\Phi'(\lambda)|\le C H\frac{r_0+1}{r_0-1}
 \le C'|z_0\Phi'(z_0)|.
 \tag{8}
$$
For the last step use Schwarz–Pick on $B(-iH,H)\subset\Omega$ for the map $1/\Phi^{-1}$ into the disk. This gives $H\le(r_0^2-1)|\Phi'(z_0)|$.

The function
$$
 G(z)=z\Phi'(z) F(\Phi(z))
$$
is analytic on the exterior disk with $G(\infty)=1$ and positive real part. Indeed on the circle $z\Phi'(z)$ is a positive multiple of the outward normal, so every term $z\Phi'(z)/(\Phi(z)-a)$ has positive real part there. For any $\lambda>0$, the bounded harmonic function $\operatorname{Re}(\lambda/(\lambda+G))$ is nonnegative, is at least $1/4$ on $|G|\le\lambda$, and at the pole is at most $\lambda/|G(z_0)|$. The harmonic-measure mean-value identity therefore gives
$$
 \omega\{|G(\Phi^{-1}(\xi))|\le\lambda\}\le 4\lambda/|G(z_0)|.
$$
On the set in (6), (2) and (8) give $|G(\Phi^{-1}(\xi))|\le C\tau |G(z_0)|/\kappa$. Take this as $\lambda$ and use (7) to conclude (6).

## 4. Passing to weighted mass

Return to the original coordinates with diameter one. Write $E_\tau=\{x\in\Gamma:|F(x)|\le\tau w\}$ for $0<\tau\le\delta$. At every $x\in E_\tau$ we have constructed a scale $H_x$ with (5) and (6) in coordinates centered at $x$. Fix $t>0$. For all $x\in E_\tau$ with $|p(x)|^q>t$, take the balls $B(x,H_x/100)$ and extract a disjoint family $B_j$ whose fivefold dilations cover the centers. By (6) the length of $E_\tau$ in $5B_j$ is at most $C\tau$ times the radius of $B_j$. Each $B_j$ contains boundary length at least its radius by connectedness and diameter one, and all these boundary points satisfy $C(Mf)^2>t$ by (5). Thus
$$
 \left| E_\tau\cap\{|p|^q>t\}\right|
 \le C\tau\,\left|\{C(Mf)^2>t\}\right|.
$$
Integrating in $t$ and applying the maximal estimate gives
$$
 \int_{E_\tau}|p|^q\,ds\le C\tau \int_\Gamma |p|^q\,ds.
$$
With a larger absolute constant this holds for every $\tau>0$. Under the probability $d\nu=|p|^q ds/\|p\|_q^q$, integration of the bound at $\tau=e^{-s}$ for $s>0$ gives $\int\log^-(|F|/w)\,d\nu\le C$. More generally, for $0<s<1$ the same tail bound gives $\int(|F|/w)^{-s}\,d\nu\le 1+Cs/(1-s)$ by the layer-cake formula. Jensen yields
$$
 \frac{\|p'\|_q}{nw\|p\|_q}
 =\left(\int (|F|/w)^q\,d\nu\right)^{1/q}
 \ge\exp\int\log (|F|/w)\,d\nu\ge e^{-C},
$$
as desired, with no deterioration as $q$ decreases.

## 5. Removing normalizations

Scaling gives (1) at arbitrary diameter, and $q\to\infty$ gives the sup-norm endpoint. A general $K$ can be approximated from outside in Hausdorff distance by convex bodies with regular analytic boundaries containing $K$ strictly. For example smooth its support function by circular Poisson convolution and add a positive constant tending to zero larger than the uniform error. The resulting support function $h$ has $h+h''>0$ (the original support function has nonnegative distributional curvature measure), giving the usual regular analytic parametrization by outward normal angle. Width and diameter converge, and so do arc-length integrals of continuous functions on a common compact neighborhood. For the last assertion, place the origin inside $K$. The radial functions of the approximants are reciprocals of support functions of the polar bodies, which converge uniformly and have uniformly bounded Lipschitz constants. Their angular derivatives converge almost everywhere: at directions of differentiability of the limiting support function this follows by squeezing directional derivatives of the homogeneous convex extensions between difference quotients. The polar supports stay uniformly positive, so the same conclusions hold for the radial functions. Apply dominated convergence in the radial arc-length formula. This passes (1) to the limit for the original polynomial at each finite $q$, including when roots are on the boundary, and completes the proof.
