# Uniform large-power integral comparison on the Chebyshev–Sobolev ball

Research draft, 14 December 2026. This is a partial answer to Bojanov's integral question in N. Naidenov, [Some Problems Posed by Borislav Bojanov, Problem 3, p. 408](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=8). The unrestricted convex-integrand question is **not** settled here.

## 1. Statement and previous results

Write $T=T_n$, $T(\cos\theta)=\cos n\theta$. Suppose $n\ge2$, $1\le k\le n-1$ and $f\in W^{n,\infty}[-1,1]$ is real, with
$$
\|f\|_\infty\le1,\qquad \|f^{(n)}\|_\infty\le 2^{n-1}n!=T^{(n)}.
\tag{1}
$$
Use the $C^{n-1,1}$ representative.

**Theorem.** There is an absolute $p_0<\infty$ such that for all real $p\ge p_0$ and every finite nondecreasing convex $\Phi$ on $[0,\infty)$,
$$
\int_{-1}^1 \Phi(|f^{(k)}(x)|^p)\,dx
\le
\int_{-1}^1 \Phi(|T^{(k)}(x)|^p)\,dx .
\tag{2}
$$
If $\Phi$ is strictly increasing, equality is possible only for $f=\pm T$. For $k=n-1$ the same conclusions hold for all $p\ge1$.

In particular, the power threshold for the ordinary $L^p$ inequality is bounded independently of the degree and derivative order. No optimal threshold is claimed. For $k\le n-2$ the proof even compares the integrals on every $[u,1]$ and $[-1,-u]$, $0\le u<1$.

Naidenov's problem list credits Bojanov–Naidenov with $n=2,3$. For the sharp **supremum** inequality with (1), see Eriksson as credited in A. Shadrin, [Landau–Kolmogorov inequality revisited, pp. 1–2 and Theorem 1.3](https://arxiv.org/pdf/1210.7708#page=2), [published paper](https://doi.org/10.3934/dcds.2014.34.1183). We use the classical sup bounds and Shadrin's quantitative estimates for stationary points, not an integral conclusion from those results. The nodal comparison used below is also prior work: see the proof of Shadrin's Lemma 7.3, p. 17. All numbered references to Shadrin below use that preprint.

## 2. Derivative nodes and interpolation

We use, for $0\le s\le n-1$,
$$
|f^{(s)}(x)|\le |T^{(s)}(x)|\quad
\text{when }x=\pm1\text{ or }T^{(s+1)}(x)=0.
\tag{3}
$$
For $s=0$ this is immediate at the extrema. A self-contained verification for $s\ge1$ is included in the appendix.

For $0\le s\le n-1$ put
$$
M=n-s,\qquad
B_s=\frac{T^{(s+1)}(1)}{T^{(s)}(1)}
=\frac{n^2-s^2}{2s+1}=\frac{M(M+2s)}{2s+1}\ge M .
$$
These identities follow from the equation
$$
(1-x^2)Z''-(2s+1)x Z'+(n^2-s^2)Z=0,\qquad Z=T^{(s)}.
$$
For the following interpolation assume $0\le s\le n-2$. In the coordinate $t=B_s(1-x)$ define
$$
v(t)=\frac{T^{(s)}(x)}{T^{(s)}(1)},\quad
Y(t)=\frac{f^{(s)}(x)}{T^{(s)}(1)},\quad
q(t)=-v'(t)=\frac{T^{(s+1)}(x)}{T^{(s+1)}(1)} .
$$
In formulas with argument $t$, derivatives are in $t$. Write $0<r_1<\dots<r_{M-1}$ for the roots of $q$ in this coordinate. The roots are simple by Rolle. Set
$$
q_j(t)=\frac{q(t)}{1-t/r_j},\qquad
d_j=\frac{2-r_j/B_s}{(2s+1)r_j},\qquad
\alpha=-q'(0)=\sum_j \frac1{r_j}
=\frac{2s+1}{2s+3}\left(1-\frac1{B_s}\right).
$$
In particular $r_1>1$. The ODE at $r_j$ gives $v(r_j)=r_j(2-r_j/B_s)q'(r_j)/(2s+1)$. Interpolate $Y$ at $0,r_1,\dots,r_{M-1}$. With $a=Y(0)$, $a_j=Y(r_j)/v(r_j)$, the formula is
$$
Y(t)=a q(t)-t\sum_j d_j a_j q_j(t)-\frac{t}{M}q(t)c(t),
\qquad |a|,|a_j|,|c(t)|\le1 .
\tag{4}
$$
Indeed the first bounds follow from (3). The last term is the interpolation remainder: $c(t)$ is the order-$M$ divided difference on these nodes together with $t$, divided by the leading coefficient of $v$. Since $-tq/M$ has that same leading coefficient, the formula is exact. By the Hermite–Genocchi formula, $c(t)$ is the expectation of $f^{(n)}(1-U/B_s)/T^{(n)}$ at a random convex combination $U$ of $0,r_1,\ldots,r_{M-1},t$ whose vector of coefficients is uniform on the simplex. This formula applies also with coincident arguments by continuity; for $W^{M,\infty}$ one may first smooth $Y$ after extending by its endpoint Taylor polynomials of order $M-1$, then pass to the limit by dominated convergence, since $U$ has a density and the only required repeated-node data are first derivatives. In particular $c(t)$ is bounded as asserted.

The formula for $v$ has $a=a_j=c=1$, so in particular $\alpha+\sum_j d_j+1/M=1$. Subtracting (4) gives the cumulative identity
$$
D(t):=v(0)-Y(0)-v(t)+Y(t)
=(1-a)(1-q(t))+t\sum_j d_j(1-a_j)q_j(t)
+\frac tM q(t)(1-c(t)).
\tag{5}
$$
All terms on the right are nonnegative on $[0,r_1]$. The same applies after negating $f$.

## 3. A uniform endpoint budget

For the remainder of Sections 3–6 suppose $m=n-k+1\ge3$. Use (4)–(5) with $s=k-1$, $M=m$, $B=B_{k-1}$, and put
$$
g(t)=-Y'(t)=f^{(k)}(1-t/B)/T^{(k)}(1).
$$
Thus $D(t)=\int_0^t(q-g)$, and in particular
$$
\left|\int_0^t g\right|\le\int_0^t q\qquad (0\le t\le1).
\tag{6}
$$
Throughout, $C,c_*$ in bounds denote absolute positive constants, not necessarily the same at each occurrence. By the sharp sup bounds under (1),
$$
|g|,|g'|,|g''|,\ |q|,|q'|,|q''|\le1,\qquad -q'(0)=\alpha\ge2/9.
\tag{7}
$$
Here $B_{j+1}/B_j<1$, so successive normalized derivatives cost at most one. The highest derivative if needed is understood a.e.

Fix $\tau=1/64$ and put
$$
\delta=(1-a)+\sum_j d_j(1-a_j)+\frac{1-c(\tau)}m \ge0.
$$
We claim
$$
D(t)\ge c_* \delta t\quad (0\le t\le\tau),
\qquad
\int_\tau^T |D'(t)|\,dt\le C\delta(1+T)^4
\quad(\tau\le T\le B).
\tag{8}
$$
In these local integral bounds $T$ denotes an upper limit rather than the Chebyshev polynomial.

To see the needed control of $c$, write $r_*=r_{m-1}>B$ (as $m\ge3$). Then
$$
(r_*-t)(1-c(t))\quad\text{is nonnegative and nonincreasing on }[0,B].
\tag{9}
$$
Indeed, condition the simplex formula in (4) on all coordinates except the ones belonging to the arguments $t,r_*$. Their remaining total weight $b$ is split uniformly, so $U$ is uniform on $[d+bt,d+br_*]$ for a fixed $d$. Multiplication by $r_*-t$ changes the conditional average of the nonnegative deficit $1-f^{(n)}/T^{(n)}$ into its integral on this shrinking interval divided by $b$. Here $b>0$ almost surely. Averaging proves (9).

For $0\le t\le\tau$, (9) gives $1-c(t)\ge (1-\tau/r_*)(1-c(\tau))$, the product formulas give $q,q_j\ge1-t$, and $1-q(t)\ge1-e^{-\alpha t}\ge c_*t$. This proves the first half of (8). For the second, observe from (7) that
$$
|q_j(t)|+|q_j'(t)|\le C(1+t),\qquad 0\le t\le B.
$$
For $t<r_j/2$ use the quotient formula directly. Otherwise use $q_j(t)=-r_j\int_0^1 q'(r_j+u(t-r_j))\,du$ and $r_j\le2t$; (7) for $q$ holds on the full interval $[0,2B]$. In (5) the last term is
$$
\frac{t q_{m-1}(t)}m\, (1-t/r_*)(1-c(t)).
$$
The second factor is nonnegative, nonincreasing, and bounded on $[\tau,T]$ by $1-c(\tau)$. The elementary product inequality for total variation now bounds this term by $C(1+T)^4(1-c(\tau))/m$. The other terms satisfy the corresponding bounds directly by differentiation. Since $D$ is absolutely continuous, this proves (8).

## 4. Decay on the interior scale

We will use
$$
|g(t)|+|q(t)|\le C(1+t)^{-1/4},\qquad 0\le t\le B .
\tag{10}
$$
We supply details because both the absolute constant and uniformity in $k$ matter.

First, let $R_N^\nu$ be the Gegenbauer polynomial (weight $(1-x^2)^{\nu-1/2}$) normalized to take the value one at $1$. For any fixed integer $d\ge1$ and integers $\nu\ge d$, $N\ge1$,
$$
|R_N^\nu(x)|\le C_d\left(1+\frac{N(N+2\nu)}{2\nu+1}(1-x^2)\right)^{-d/2}.
\tag{11}
$$
Use the Laplace representation as the average of $(x+i\sqrt{1-x^2}\,v)^N$ against the probability density proportional to $(1-v^2)^{\nu-1}$ on $[-1,1]$. To verify this representation, average the series $(1-y(x+i\sqrt{1-x^2}v))^{-2\nu}$ for small $y$; the beta integral gives $\mathbb E v^{2j}=(1/2)_j/(\nu+1/2)_j$ with rising factorials and zero odd moments. The averaged series sums to $(1-2xy+y^2)^{-\nu}$, giving the identity by coefficients.

If $\nu\ge N$, use the absolute value bound $\exp[-N(1-x^2)(1-v^2)/2]$ and $\mathbb E(1-v^2)^{-d/2}\le C_d$ (by the beta integral, largest at $\nu=d$). If $\nu<N$, integrate by parts $d$ times in $v$, taking antiderivatives of the power. The $d$th distributional derivative of the probability density extended by zero has total variation at most $C_d\nu^{d/2}$. Indeed, for $\nu\ge2d+1$, ordinary differentiation gives a sum of terms bounded before normalization by
$$
C_d \nu^j |v|^{2j-d}(1-v^2)^{\nu-1-j},\qquad
\lceil d/2\rceil\le j\le d.
$$
After integrating and normalizing these are $O_d(\nu^{d/2})$ by Gaussian bounds $(1-v^2)^{\nu-1-j}\le e^{-\nu v^2/3}$ and normalizing integral $\gtrsim\nu^{-1/2}$. For the finitely many smaller $\nu\ge d$ there are at most additional endpoint atoms. The resulting bound is $C_d(\sqrt{\nu}/(N\sqrt{1-x^2}))^d$, and the trivial bound one also holds, proving (11).

Apply (4) anew at $s=k$, in the coordinate $u=B_k(1-x)=\alpha t$. Write $R(u)=T^{(k+1)}(x)/T^{(k+1)}(1)$, with roots $u_j$ and factors $R_j=R/(1-u/u_j)$. We obtain
$$
|g(t)|\le |R|+2u\sum_j \frac{|R_j|}{u_j}+\frac{u}{m-1}|R|.
\tag{12}
$$
Here $R$ comes from $R_{m-2}^{k+1}$, as follows either from the differentiated ODE or the generating function. Let $d=\min(k+1,3)$. For $0\le u\le B_k$ and $i=0,1,2$,
$$
|R^{(i)}(u)|\le C(1+u)^{-(d+i)/2}.
\tag{13}
$$
Indeed, each differentiation increases the Gegenbauer parameter by one; its normalization at $u=0$ costs a factor at most one. If $m\ge6$, each of $B_{k+1}, B_{k+2}, B_{k+3}$ is bounded below by an absolute positive multiple of $B_k$ by the displayed formula for $B_s$, so (11) applies with order $d+i$. For $3\le m<6$, $B_k$ is bounded absolutely and the trivial sup bounds suffice.

Logarithmic differentiation, with continuation at the roots, gives
$$
\sum_j\frac{R_j(u)^2}{u_j}
=-RR'+u((R')^2-RR'')\le C(1+u)^{-d}.
$$
If $k\ge2$, $d=3$, so by Cauchy–Schwarz and $\sum 1/u_j\le1$ the middle term of (12) is $O((1+u)^{-1/2})$. For $k=1$, $d=2$ and the roots of $T''$ lie between consecutive roots of $T'$. Hence $u_j\ge B_1(1-\cos(j\pi/n))\ge c_*j^2$ in increasing $u$ order. For $u\ge1$ the terms with $u_j<u/2$ contribute at most $C\sqrt u |R|$, since $|R_j|\le 2u_j|R|/u$. For $u_j\ge u/2$, use $\sum_{u_j\ge u/2}1/u_j\le C/\sqrt u$ (split the indices at $\sqrt u$) in Cauchy–Schwarz. Their contribution is $O(u^{-1/4})$. The last term of (12) is $O((1+u)^{-1/2})$ in either case, since $B_k\le(m-1)^2$. This proves (10) for $g$, and $q$ is the case $f=T_n$.

## 5. A uniform gap away from the endpoint

For $0<\sigma\le\tau$ we claim
$$
\sup_{\sigma\le t\le B} |g(t)|\le 1-\sigma/10 .
\tag{14}
$$
At $t=\sigma$, average $g$ on $[0,2\sigma]$ and use (6) and Taylor's theorem with (7):
$$
|g(\sigma)|\le1-\alpha\sigma+\tfrac56\sigma^2\le1-\sigma/10.
$$

For $m\ge4$ we employ the following estimates from [Shadrin, pp. 5, 15–18](https://arxiv.org/pdf/1210.7708#page=5) at $\|f^{(n)}\|_\infty\le\sigma_n=2^{n-1}n!$, $1\le k\le n-3$. Let $\omega_k$ be the largest zero of $T_n^{(k+1)}$. In the original $x$ coordinate:

* On $[0,\omega_k]$, $|f^{(k)}|/T_n^{(k)}(1)$ is bounded by $1/2$ for $k=1$ and $3/(2k+1)$ for $k\ge2$ (Corollaries 7.5 and 7.2).
* On $[\omega_k,1]$ at points with $f^{(k+1)}=0$, the same ratio is bounded by
$$
\frac{n-1}{(k+1)(n-1+k)}
\left(4+\frac{2(k+1)}{n-k-1}\right)^{k/n}
$$
(Proposition 2.5, equivalently (6.4) of Proposition 6.2).

These bounds may be taken for the stated Sobolev regularity. If starting with smooth estimates, approximate by convolving $f$ after a slight contraction of the argument so that (1) is preserved. For stationary interior maxima one may instead apply the following maximum argument to each smooth approximant and pass to the limit. In particular no persistence of a prescribed stationary point is required.

The latter expression is at most $9/10$. Indeed put $l=n-k-1\ge2$. For $k=1$ the bound is at most $6^{1/4}/2$. For $k\ge2$ and $l\ge k$ use $\sqrt7/(k+1)$. For $2\le l<k$ use $(n-1)/(n-1+k)\le2/3$ and $(k+5)^{k/(k+3)}\le k+1$; the latter follows from $(k/3)\log(1+4/(k+1))<4/3<\log(k+1)$. This proves (14) for $m\ge4$: apart from $t=\sigma$, a maximizer is either in the central region or is stationary; in those cases the bound $9/10$ suffices.

For $m=3$ the normalized reference in $x$ is $(x^2-a^2)/(1-a^2)$ with $a^2=1/(2(k+1))\le1/4$. In the original coordinate put $G=f^{(k)}/T^{(k)}(1)$. We have $|G(0)|\le1/3$ by (3), $|G''|\le8/3$ by (1), and $B\le9$. At a stationary point $x\le3/5$ in the right half, $|G(x)|\le1/3+(4/3)x^2<9/10$. At a stationary $x>3/5$, let $h=1-x$. The cumulative comparison (5) applies on $[x,1]$ because $x>a$. It gives, using Taylor's theorem at $x$,
$$
|G(x)|\le \frac1h\int_x^1 \frac{y^2-a^2}{1-a^2}\,dy+\frac49 h^2
\le 1-h+\frac89 h^2 .
$$
In this range $h\ge \sigma/B$. To get the stated constant in (14) note that when $B\le6$ the last bound is at most $1-\sigma/10$. If $B>6$, then $k=1$ and $a^2=1/4$, so keep the exact first term $1-\tfrac43 h+\tfrac49 h^2$ to obtain the same conclusion. This proves (14), also for $q$.

## 6. Integral comparison for $m\ge3$

It suffices to work on $[0,T]$ in the $t$ coordinate for $0<T\le B$. For $p$ sufficiently large, $b\ge0$, define $F_b(y)=(y^p-b)_+$ for $y\ge0$. We show
$$
\int_0^T F_b(|q|)\,dt\ge \int_0^T F_b(|g|)\,dt .
\tag{15}
$$
After replacing $f$ by $-f$ if needed assume $g(0)\ge0$; all the estimates above apply to either choice. Put $\varepsilon=10^{-5}$.

If $g(0)\le1-\varepsilon$, (7) for $0\le t\le\varepsilon/2$ and (14) thereafter give $|g|\le \rho_0=1-\varepsilon/20$. For $b\ge \rho_0^p$ there is nothing to prove. For $b<\rho_0^p$ and $T\le1/p$, $q(t)\ge1-1/p>\rho_0$ for large $p$, so the inequality is strict. For $T>1/p$, the left side is at least $((1-1/p)^p-\rho_0^p)/p$, while the right side is at most $C\rho_0^{p-8}$ by integrating $|g|^8$ via (10). This is again strict for sufficiently large $p$, uniformly.

Now suppose $g(0)>1-\varepsilon$. On $[0,\tau]$ both $g$ and $q$ are positive and strictly decreasing, with $g',q'\le-1/6$. Indeed (6) at $\tau$ and Taylor's theorem give
$$
g'(0)\le-\alpha+2\varepsilon/\tau+2\tau/3,
$$
and we can use (7) to control the change of derivative. Put $\rho=1-\tau/10$ and $R=1-\tau/20>\rho$. On $[\tau,B]$ both absolute values are at most $\rho$ by (14).

Write $J=\min(T,\tau)$. On $[0,J]$, take the nonnegative nonincreasing right-continuous function
$$
W(t)=p\,g(t)^{p-1}\mathbf 1_{\{g(t)^p>b\}}.
$$
By the supporting-line inequality and integration by parts the gain on $[0,J]$ is at least
$$
\int_0^J W D'\,dt=W(J)D(J)+\int_{(0,J]}D\,d(-W)\ \ge 0 .
\tag{16}
$$
Here $D\ge0$ by (5). If $T\le\tau$ or $b\ge\rho^p$, this proves (15). In particular, if $D$ is not identically zero on $[0,J]$ there is strict gain there for all sufficiently small $b\ge0$, since then $W$ is strictly decreasing.

For $T>\tau$ and $b<\rho^p$, take $p$ large enough that $[1/(2p),1/p]\subset[0,\tau]$ and $g\ge1-\varepsilon-1/p\ge R$ there. On this small interval the integrand in the last term of (16) is at least
$$
c_*\delta t\,p(p-1) R^{p-2}/6
$$
by (8). The integrated gain is thus at least $c_*\delta R^{p-2}$ with an absolute positive constant.

For the tail $[\tau,T]$, set $H=\max(|q|,|g|)$. Since $D'=q-g$, the absolute difference of the two integrands is at most $p H^{p-1}|D'|$. Moreover,
$$
\int_\tau^T H^{20}|D'|\,dt\le C\delta.
$$
Indeed the initial part up to $1$ is bounded by (8); on $[2^j,2^{j+1}]$, $j\ge0$, apply (10) and (8) to obtain a bound $C\delta 2^{-5j}2^{4j}$, summable. The integrated loss is at most $C\delta p\rho^{p-21}$. It is strictly less than the endpoint gain if $\delta>0$ and $p$ is sufficiently large. For $\delta=0$ the tail difference vanishes by (8), and (16) suffices. This proves (15) and proves strictness for all sufficiently small $b\ge0$ unless, up to the chosen sign, $g=q$ on the whole interval: in the remaining case $\delta=0$, equality near $b=0$ requires $D=0$ on the initial part and $D'=0$ on the tail.

To conclude (2) on this half, take $\Psi(y)=\Phi(T_n^{(k)}(1)^p y)$. For $0\le y\le1$,
$$
\Psi(y)=\Psi(0)+\Psi'_+(0)y+\int_{(0,1)}(y-b)_+\,d\Psi'_+(b).
$$
Apply (15) to each hinge, including $b=0$. If $\Psi$ is strictly increasing, the linear coefficient is positive or the measure has positive mass arbitrarily near zero. Thus the asserted strictness follows. Reflection gives the other half. For equality on the entire interval the signs must agree: at $0$ either $T^{(k)}$ or its first derivative is nonzero and $f^{(k)}$ is $C^1$ when $m\ge3$. Hence $f^{(k)}=\pm T^{(k)}$ everywhere. Subtracting the signed $T$ leaves a polynomial of degree below $k$ with weak alternating inequalities at the $n+1$ Lobatto extrema. It vanishes there, since its order-$n$ divided difference is zero and all terms have the same weak sign. Therefore $f=\pm T$.

## 7. The last derivative, $m=2$

Here $k=n-1$ and $G(x)=f^{(k)}(x)/T^{(k)}(1)$ is $1$-Lipschitz, with reference function $x$. On the right half,
$$
\int_0^1 |G(x)|\,dx\le\frac12.
\tag{17}
$$
If $G$ has a zero $z$ there, use $|G(x)|\le|x-z|$. If it has no zero, use the signed comparison (5) for $s=n-2$ all the way to $x=0$, the only zero of $T^{(n-1)}$. The left half is the same by reflection.

For completeness, on either half the increasing rearrangement $U$ of $|G|$ on $[0,1]$ is still $1$-Lipschitz: for two values $a<b$ in the range, continuity and the slope bound give measure at least $b-a$ to the open inverse image of $(a,b)$, by taking a crossing between the levels. Passing to quantiles gives the assertion. Thus $U(x)-x$ is nonincreasing, and (17) implies $\int_y^1 U\le\int_y^1 x\,dx$ for every $y$. In particular each hinge $(U-b)_+$ has integral no larger than $(x-b)_+$, by taking the terminal interval on which $U>b$. This proves the comparison for all nondecreasing convex functions of $|G|$, and for strictly increasing ones equality requires (17) to be equality on both halves: a strict gap at $b=0$ persists for small $b$.

If equality in (17) occurs with a zero on the right half, it forces $|G(x)|=x$ or $1-x$ there, by the Lipschitz bound. We verify that the no-zero case cannot give equality. It would force equality in both nodal comparisons for $f^{(n-2)}$ at $1$ and $0$, because the respective reference values have opposite signs. For $n=2$, $|f(0)|=1$ already implies $f'(0)=0$. For $n\ge3$, put $F=T\pm f$ with the sign chosen so that $F^{(n-2)}(1)=0$. In the endpoint interpolation proof in the appendix, now with non-strict $F^{(n)}\ge0$, the interpolant and remainder have nonnegative derivatives of order $n-2$ at $1$ by passage to the limit $\varepsilon\downarrow0$. Thus every nodal value of $F$ on $\eta_0,\ldots,\eta_{n-1}$ is zero. Build successive lists of zeros by Rolle, starting with those $n$ points in increasing order and choosing one zero strictly between successive entries at the next derivative order. Thus $F^{(n-2)}$ has two selected interior zeros $u<v$ in addition to $1$. It is convex and hence identically zero on $[u,1]$. Each lower derivative has its largest selected zero to the right of $u$, by construction. Descending by integration therefore shows $F=0$ on $[u,1]$. Taylor integration at $1$ now gives
$$
0=F(\eta_{n-1})=\frac{(-1)^n}{(n-1)!}\int_{\eta_{n-1}}^1(y-\eta_{n-1})^{n-1}F^{(n)}(y)\,dy.
$$
This forces $F=0$ on $[\eta_{n-1},1]$, so $G(0)=0$, a contradiction.

Combining halves, a nonzero central value would give $|G(x)|=1-|x|$ on the whole interval with one sign. This is impossible because by (3)
$$
\left|\int_{-1}^1 G(x)\,dx\right|\le \frac{2T^{(n-2)}(1)}{T^{(n-1)}(1)}
=\frac{2n-3}{2n-2}<1.
$$
Otherwise $|G(x)|=|x|$, and the same integral bound excludes equal signs on the two open halves. Hence $G(x)=\pm x$ and the final polynomial argument from Section 6 applies.

## Appendix. Verification of (3)

For clarity the argument uses only the bounds at $\eta_i=\cos(i\pi/n)$ and the $n$th derivative bound, though the main proof uses the full hypothesis (1). This supplies a proof of the nodal input, not a priority claim.

### A.1. Rolle counting

Let $G\in C^{n-1,1}$ satisfy $G^{(n)}>0$ a.e., with $G$ having $n-1$ distinct zeros in $(-1,1)$. For $1\le j\le n-2$, $G^{(j)}$ has no multiple zero (no point where both it and its next derivative vanish).

Indeed $G^{(n-1)}$ is strictly increasing. Thus $G^{(j)}$ has at most $n-j$ distinct zeros by repeated Rolle and at least $N=n-j-1$ distinct zeros, one in each gap between $N+1$ selected zeros of $G^{(j-1)}$. If there are $N+1$ distinct zeros of $G^{(j)}$, even one multiple zero would give $N+1$ distinct zeros of $G^{(j+1)}$ by Rolle in the gaps together with that zero, exceeding its bound $N$. In the remaining case there is exactly one zero in each selected gap and no others. It is a sign change, since the integral of $G^{(j)}$ across that gap is zero. If $j=n-2$, strict convexity excludes a sign change at a stationary zero. For $j<n-2$, a sign change at a stationary zero forces $G^{(j+2)}$ to vanish there by Taylor's formula. But Rolle already gives $N-1$ zeros of $G^{(j+1)}$ in gaps and the stationary zero gives one more, hence $N$ in all, one of them multiple. This contradicts the bound $N-1$ for distinct zeros of $G^{(j+2)}$.

### A.2. Interior nodes

Put $\omega=T'$ and take $F=T\pm(1-\varepsilon)f$ for $0<\varepsilon<1$. Thus $F^{(n)}>0$ a.e. and $(-1)^i F(\eta_i)>0$. Interpolate $F$ on the $n-1$ interior nodes, writing
$$
F(x)=\sum_{i=1}^{n-1}\frac{F(\eta_i)}{\omega'(\eta_i)}\frac{\omega(x)}{x-\eta_i}+R(x).
$$
All coefficients in the sum are negative, since $\omega'(\eta_i)=-n^2T(\eta_i)/(1-\eta_i^2)$ by the Chebyshev equation.

Fix $1\le s\le n-2$ and a zero $\tau$ of $\omega^{(s)}$. For each $i$, the polynomial $A_i=\omega/(x-\eta_i)$ satisfies $A_i^{(s)}(\tau)/\omega^{(s+1)}(\tau)>0$. In fact, start with $A_i/\omega=1/(x-\eta_i)$, all residues nonnegative and one positive. If $A/B=\sum_l\gamma_l/(x-b_l)$, where $b_l$ are all the simple real zeros of $B$, $\gamma_l\ge0$ and some $\gamma_l>0$, then at any zero $u$ of $B'$
$$
\frac{A'(u)}{B''(u)}
=\frac{\sum_l\gamma_l/(u-b_l)^2}{\sum_l1/(u-b_l)^2}>0.
$$
This follows by differentiating $A/B$ and $B'/B$; the new denominator again has only simple real zeros by Rolle. Iterate $s$ times. At $\tau$ the signs of $\omega^{(s+1)}$ and $\omega^{(s-1)}=T^{(s)}$ are opposite, by the differentiated Chebyshev equation. Thus the whole differentiated sum has the sign of $T^{(s)}(\tau)$.

For every real $c$, the function $R+c\omega$ satisfies the hypotheses of A.1. Hence $R^{(s)}(\tau)\ne0$: otherwise choose $c=-R^{(s+1)}(\tau)/\omega^{(s+1)}(\tau)$, producing a multiple zero. The same argument works throughout the homotopy $(1-v)R+v x\omega$, $0\le v\le1$, since each function still vanishes at all interior nodes and has positive $n$th derivative a.e. Consequently $R^{(s)}(\tau)$ has the sign of $(x\omega)^{(s)}(\tau)=s\omega^{(s-1)}(\tau)$, as required. Apply both signs for $F$ and let $\varepsilon\downarrow0$.

### A.3. Endpoint nodes

Interpolate $F$ instead on the $n$ nodes $\eta_0,\ldots,\eta_{n-1}$, including $1$. The fundamental polynomial at $\eta_i$ is $\prod_{l\ne i}(x-\eta_l)/\prod_{l\ne i}(\eta_i-\eta_l)$ over these indices. Its $s$th derivative at $1$ has sign $(-1)^i$ for $1\le s\le n-1$: the numerator is a product of nonnegative linear factors at $1$ and at most one vanishes there, so its $s$th derivative is positive. Thus the interpolant has positive $s$th derivative at $1$.

The remainder $H$ has $n$ distinct zeros up to and including $1$, and $H^{(n)}>0$ a.e. Hence $H^{(n-1)}$ is strictly increasing and has a zero strictly before $1$ by Rolle. For each $j=n-2,\ldots,1$, $H^{(j)}$ has at least $n-j$ distinct interior zeros by Rolle, and its largest zero is to the right of every zero of $H^{(j+1)}$, since Rolle in the gaps already exhausts the latter's upper bound. Induction from $H^{(n-1)}$ thus gives $H^{(j)}(1)>0$. This proves (3) at $1$ after both signs and the limit; reflection treats $-1$.
