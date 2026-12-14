# A one-sided Turán inequality for exponential sums on arbitrary complex curves

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

No smoothness, bounded turning, or radial monotonicity is assumed. The result here is a finite-sum inequality, not by itself the assertion of Korevaar's Problem 9.9 in [Hayman–Lingham](https://arxiv.org/pdf/1809.07200) or the Macintyre conjecture. A [companion](RECTIFIABLE.md) treats reciprocal-summable systems on rectifiable arcs and a length obstruction for Macintyre paths.

**Theorem.** Suppose
$$
F(z)=\sum_{j=1}^k c_j e^{\lambda_j z},\qquad
0\le\lambda_1<\cdots<\lambda_k,
$$
with real exponents and complex coefficients. Let $\Gamma$ be the continuous image of a compact interval, of diameter $D>0$, and let $a=\min_{\Gamma}\Re z$. Then for $p$ with $\Re p\le a$,
$$
|F(p)|\ \le\
\left[C\left(1+\frac{\operatorname{dist}(p,\Gamma)}{D}\right)\right]^k
\sup_{\Gamma}|F|. \tag{1}
$$
Here $C$ is absolute, with no dependence on the exponents. In particular, on a logarithmic lift of any nonzero plane arc this applies to ordinary polynomials with $k$ nonzero terms; in the logarithmic coordinate the real part is the log radius. Factoring out the smallest exponential also yields the extra factor $e^{-\lambda_1(a-\Re p)}$ on the right of (1).

We use the classical real-line measurable-set Turán–Nazarov inequality in its purely oscillatory case, from F. L. Nazarov, [Local estimates for exponential polynomials and their applications to inequalities of the uncertainty principle type](https://www.mathnet.ru/eng/aa397), Algebra i Analiz 5:4 (1993), 3–66; St. Petersburg Math. J. 5:4 (1994), 663–717. We also use the standard $L^2$ maximal theorems for the Hardy–Littlewood maximal operator and the maximal truncated Hilbert transform.

## 1. Growth and argument variation

By translating, scaling by a positive real factor, and normalizing $F$ assume $D=1$, $0\in\Gamma$, and $\sup_\Gamma |F|=1$. The zero-function case is immediate. Write $z=x+iy$,
$$
u(x,y)=\log^+ |F(x+iy)|,\qquad
m(x)=\max_{|s|\le 4} u(x,s),\qquad
M(x)=\max_{a\le r\le x}m(r),\quad a\le x\le b=\max_\Gamma\Re z.
$$
Thus $u$ is nonnegative, locally Lipschitz and subharmonic. It is bounded on each left half-plane. For any fixed $x$, measurable $E\subset I\subset\mathbb R$ with $I$ a bounded interval and $|E|>0$, the real-line result bounds $\sup_{s\in I}|F(x+is)|$ by $(C |I|/|E|)^{k-1}\sup_{s\in E}|F(x+is)|$. Applied to sublevels on $[-4,4]$ and to expanding intervals, this gives
$$
\|(m(x)-u(x,\cdot)){\bf1}_{[-4,4]}\|_2\le Ck,
\qquad
u(x,s)\le m(x)+ C k\log(2+|s|). \tag{2}
$$
Indeed the relative measure with deficit at least $v>0$ is at most $C e^{-v/k}$. Poisson comparison in the half-plane to the left of $x=a$ gives
$$
u(p)\le m(a)+C k\log(2+|p|)\qquad(\Re p\le a),
$$
since the Cauchy density has a finite logarithmic moment. Thus it suffices to bound $m(a)$ by $Ck$.

A second estimate, in the orthogonal direction, is
$$
\int_{\mathbb R}|\partial_y u(x,s)|\,dx\le\pi(k-1)\qquad\text{for a.e. }s. \tag{3}
$$
On each open horizontal piece with $|F|>1$, the integrand is the absolute $x$-derivative of the argument by the Cauchy–Riemann equations. Count crossings of the argument modulo $\pi$ by one-dimensional coarea on these open pieces. For each generic $\theta\in[0,\pi)$ there are at most $k-1$ such crossings in all: the nonzero real sum
$$
\operatorname{Im}(e^{-i\theta}F(x+is))
=\sum_j \operatorname{Im}(c_j e^{i(\lambda_js-\theta)})e^{\lambda_j x}
$$
has at most $k-1$ real zeros by dividing by the smallest exponential, differentiating and applying Rolle inductively. At most one direction modulo $\pi$ gives an identically zero sum. No change of argument through a zero of $F$ is counted. Outside $|F|>1$ the derivatives of $u$ vanish a.e.

Use $H$ with kernel $1/(\pi y)$ so $H\partial_y=|D_y|$ (multiplier $|\xi|$ in angular frequency). For $h>0$, $u(x-h,\cdot)\le P_h*u(x,\cdot)$ with $P_h$ the Poisson kernel on the line. Hence $\partial_x u\ge H\partial_y u$ in distributions, or, for $l\le t$,
$$
u(l,\cdot)\ \le\ u(t,\cdot)- H A_t,\qquad
A_t(s)=\int_l^t \partial_y u(x,s)\,dx . \tag{4}
$$
For instance, integrate the Poisson inequality after subtracting $u(x,\cdot)$ and dividing by $h$ over $[l,t]$, then pass to the limit against smooth compactly supported tests. Here $H A_t$ is defined as $|D_y|$ of the bounded function $\int_l^t u(x,\cdot)dx$; convolution with a test can equivalently use integration by parts at infinity. By (3), $\|A_t\|_\infty\le\pi k$.

## 2. A geometric observation at a point of the curve

There are absolute constants $\sigma,\eta>0$, smaller than $1/16$, with this property. Suppose $z_0=t+iy\in\Gamma$, $0<d\le1$, and $u\le L$ on the ball of radius $d/2$ about $z_0$. Then
$$
u(t,s)\le (1-\eta)L \qquad (|s-y|\le \sigma d). \tag{5}
$$
Indeed the portion of the curve from $z_0$ to a first point at distance $d/32$ is a continuum $K$ contained in that smaller closed ball, since some point of $\Gamma$ is at least $1/2$ from $z_0$. The relevant subinterval may be taken in either direction. For a direct barrier, translate $z_0$ to zero, take a point $w_r\in K$ at each distance $0\le r\le d/32$ by first hitting times (measurable since monotone as times), and average $\log((d/3)/|z-w_r|)$ over this interval with normalized Lebesgue measure. This potential is nonpositive at radius $d/2$, bounded above by an absolute constant everywhere by $|z-w_r|\ge||z|-r|$, and bounded below by a positive absolute constant at $|z|\le d/32$. It is harmonic off $K$ and continuous by uniform integrability of the logarithmic singularities in $r$. Divide it by its uniform upper bound to get $v\le 1$. Since $u=0$ on $K$, comparison of $u$ with $L(1-v)$ proves (5).

## 3. A whole band of points, even when the curve returns

Fix $[l,T]\subset[a,b]$ with $m(l)=M(l)=m$, $M(T)\le(1+\varepsilon)m$, where $\varepsilon>0$ is a sufficiently small absolute constant. Assume $m\ge C_0 k$, with $C_0$ sufficiently large. Let
$$
Y=\{y:\ t+iy\in\Gamma\text{ for some }l\le t\le T\}.
$$
We claim
$$
|Y|+(T-l)\le C(k/m)^2. \tag{6}
$$
In using (6), the term $T-l$ needs only that the curve hits $x=l$, which holds by connectedness.

For any $t+iy\in\Gamma$ in the band let $d=T-t$. First suppose $d>0$. The ball in (5) has $l\le t\le T$ at its center, but its left part can cross $x=l$. Throughout that ball $u\le L=(1+\varepsilon)m+C k$: for $x\ge l$ this follows from the definition of $M$, and for $x<l$ from Poisson comparison at $l$ using (2) and distances at most 1. Hence for small $\varepsilon$ and large $C_0$, (5) gives a fixed loss
$$
u(t,s)\le (1-c)m \quad (|s-y|\le\sigma d) \tag{7}
$$
for some absolute $c>0$. In particular this uses no connectedness whatsoever of $\Gamma$ *within the band*.

Take $\phi$ smooth nonnegative of integral one supported on $[-1,1]$, and write $\phi_\rho(s)=\rho^{-1}\phi(s/\rho)$ with $\rho=\sigma d/4$. For every $y'$ with $|y'-y|\le\rho$, convolve (4) with $\phi_\rho$ at $y'$ and apply (7). We obtain
$$
cm\le C\mathcal M g(y') +|(\phi_\rho*H A_t)(y')|,
\quad
g(s)=(m-u(l,s)){\bf1}_{[-4,4]}(s), \tag{8}
$$
where $\mathcal M$ is the Hardy–Littlewood maximal operator.

The crucial point is that a **single** function $A_T$ controls the variable endpoint $t$. For a large fixed $R$ choose a smooth cutoff $\chi$ equal to one on $[-10R,10R]$, zero off $[-20R,20R]$, with derivative $O(1/R)$. Uniformly in $t,y'$ as above,
$$
|(\phi_\rho* H A_t)(y')|
\le H_*(\chi A_T)(y') + C_R k + C(m+k)/R, \tag{9}
$$
where $H_*$ denotes maximal truncation. Here are details. The kernel $K_\rho=H\phi_\rho$ satisfies
$$
|K_\rho(r)|\le C/(|r|+\rho),\quad
|K_\rho'(r)|\le C/(|r|+\rho)^2,\quad
K_\rho(r)=1/(\pi r)+O(\rho/r^2)\quad(|r|>2\rho).
$$
Replacing $A_t$ by $\chi A_T$ on $|s-y'|\le Rd$ costs at most $C_R k$ by (3) and $\rho=\sigma d/4$. In the remaining part decompose
$$
A_t-\chi A_T
=-\partial_s\int_t^T u(x,s)\,dx+(1-\chi)\partial_s\int_l^T u(x,s)\,dx.
$$
For the first term integrate by parts on the two tails $|s-y'|>Rd$. The primitive is bounded by $d((1+\varepsilon)m+C k\log(2+|s|))$ by (2). Boundary terms and derivative integrals therefore cost at most $C(m+k\log(2+R))/R$, since $d\le1$. For the second term the same integration by parts starts at distance at least $8R$, with $T-l\le1$ instead of $d$ and an extra cutoff derivative at $|s|\asymp R$. This gives the same bound. Finally $K_\rho$ differs from the Hilbert kernel truncated at $2\rho$ by a kernel of bounded $L^1$ norm, giving (9) after absorbing terms depending only on $R$ times $k$.

Choose $R$ large, then $C_0$ large. By (8)–(9), every $y'$ in this interval lies in the union of the superlevel sets at height $c' m$ of $\mathcal M g$ and $H_*(\chi A_T)$ for an absolute $c'>0$. By (2)–(3) and the $L^2$ maximal inequalities that union has measure at most $C(k/m)^2$. This covers all the $y$ in $Y$ with at least one witness $t<T$, and an interval of length $\sigma(T-l)/2$ by taking $t=l$ if $l<T$.

For points at $t=T$ only, apply (4) with $A_T$ and let $\rho\downarrow0$ at points where $u(T,y)=0$. The same tail cutoff estimate holds directly (no $A_t-A_T$ term), so these $y$ lie in the same exceptional set, with possibly adjusted absolute constants. This proves (6).

## 4. Summation

If $m(a)\ge C_0 k$, divide $[a,b]$ by first hits of the successive heights $(1+\varepsilon)^j m(a)$ of the continuous running maximum $M$. Stop with the final interval ending at $b$; a singleton is allowed. Each band starts where $m(l)=M(l)$, and there are only finitely many bands. Add (6) over them. The horizontal width plus vertical projection length of $\Gamma$ is at least 1 since both projections are intervals and its diameter is 1. Thus
$$
1\le C\sum_{j\ge0}\left(\frac{k}{(1+\varepsilon)^j m(a)}\right)^2
\le C'\left(\frac{k}{m(a)}\right)^2.
$$
This proves $m(a)\le C''k$ and establishes (1).
