# Transcendental algebroid solutions of Hayman's second-order equation

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r518.md). This is not peer review or formal verification.

The meromorphic problem was solved by [Halburd–Wang, IMRN (2015), Theorem 1 and Corollary 1](https://arxiv.org/pdf/1411.1796#page=2), including the earlier constant-coefficient work they cite. The question treated here is a self-posed extension: classify a transcendental solution with **any finite number of sheets over the whole plane**. The extra families below have genuine ramification and arise by rational inversion of an exponential. We make no claim to the original single-valued result.

## 1. The classification

Consider
$$
 yy''-(y')^2=\alpha y+\beta y'+\gamma,\qquad
 \alpha,\beta,\gamma\in\mathbb C(z).
 \tag{1}
$$
Algebroid means algebraic over the field of meromorphic functions on $\mathbb C$; transcendental means not algebraic over $\mathbb C(z)$. We use the connected surface of a solution.

**Theorem.** Every transcendental algebroid solution is meromorphic, **except** for the following two lists. Both require constant coefficients, with $\alpha\ne0$, and two distinct nonzero roots of
$$
 r_i^2+\beta r_i+\gamma=0.
$$
Write $r=r_1$. In each list $x$ is any nonconstant solution of the indicated separable equation, interpreted by the rational inversion rule below.

**I. Opposite slopes.** Here $r_2=-r/2$. Set $D=3\alpha/r$ and take a nonzero constant $K$ such that $X^2(X-1)=K$ has three distinct rational roots. Then
$$
 x'=\frac{D(K+x^2-x^3)}{3x},\qquad
 y=\frac{3r}{2D}\frac{x^2}{K+x^2-x^3}.
 \tag{2}
$$

**II. Same-direction slopes.** Here $r_2=\rho r$, where $\rho=q/p$, $1\le q<p\le3$, $p,q$ relatively prime. Put $D=(1-\rho)\alpha/(\rho r)$. Take $C\ne0$ such that
$$
 (X+1)^q=C^qD^{p-q}X^p
 \tag{3}
$$
has $p$ distinct rational roots. Then
$$
 x'=\frac{x}{p-q}(D+x^q-Cx^p),\qquad
 y=\frac{r(1-\rho)}{Cx^p-x^q-D}.
 \tag{4}
$$

**Inversion rule.** With $x'=R(x)$ in either list, $dx/R(x)$ has only simple poles, with residues $L n_i$ at the finite poles $x_i$ for one $L\ne0$ and integers $n_i$, and no pole at infinity. The solutions in question are given by
$$
 \prod_i (x-x_i)^{n_i}=c_* e^{z/L},\qquad c_*\ne0 .
 \tag{5}
$$
For example in (2) take $K=-36/343$. The roots $(-2,3,6)/7$ give
$$
 \frac{(x+2/7)(x-3/7)^4}{(x-6/7)^5}=c_*\exp(20Dz/21).
$$
In (4) one can take $p=2,q=1$ and $CD=2$, giving roots $1,-1/2$ in (3). Thus genuine branching is possible even with constant coefficients. All solutions in the theorem have finite order, by (5) and the meromorphic result. As for the meromorphic reduction, a rational multiple of $y''$ on the right can first be removed by rational translation of $y$.

## 2. Analytic preliminaries

Use $T,m,N$ normalized by the number of sheets. For a finite list of functions take a common finite normal covering, with isolated exceptional points filled in by Puiseux coordinates. The circular mean averages over all lifts; each zero or pole of order $k$ in a local coordinate on the cover contributes $k$ divided by the cover degree to the counting multiplicity. Indeed for a point of ramification index $e$, multiplying the $e$ conjugates of a local factor $\zeta^k$ in coordinates $z-z_0=\zeta^e$ gives a factor of base order $k$. This norm gives Jensen's formula, with zeros and poles on different sheets counted separately before taking their difference. Sum, product, inversion and polynomial root bounds for $T$ follow as usual from pointwise bounds and valuations, the latter also giving
$$
 T(r,H)\le C\sum T(r,c_i)+O(1)
$$
for roots of a monic polynomial with coefficients $c_i$. Conversely the coefficients of the monic minimal polynomial over the meromorphic functions have $T=O(T(r,H)+1)$ by symmetric functions of the conjugates. In particular $T(r,y)/\log r\to\infty$ for transcendental $y$ by the meromorphic criterion.

For nonconstant $H$, outside a set of finite linear measure,
$$
 m(r,H'/H)=O_H(\log r+\log^+ T(r,H)),\qquad
 T(r,H')=O_H(T(r,H)+\log r).
 \tag{6}
$$
For the first estimate let $J(r)$ be the normalized integral over the preimage of the radius-$r$ disk of $w(H)|dH|^2$ (area density), with
$w(\xi)=|\xi|^{-2}(1+|\log|\xi||)^{-3}$. By change of variables with multiplicity and Jensen for $H-\xi$,
$$
 F(r)=1+\int_0^r J(t)\,\frac{dt}{t}\ \le\ O_H(1+T(r,H)).
$$
For almost every value $\xi$, Jensen applied to the norm of $H-\xi$ bounds its normalized counting function by $T(r,H)+\log(1+|\xi|)$ plus a fixed constant and the logarithmic singularities $\log^+1/|v-\xi|$ at the finitely many finite values $v$ above the base point zero. The norm's leading factor for a pole over zero is independent of $\xi$. Each error is integrable against $w(\xi)\,dA(\xi)$: at zero and infinity the radial integral with an absolute logarithmic factor is bounded by a constant times $\int^\infty (1+s)^{-2}ds$. This justifies the displayed bound for $F$ by integration in $\xi$.

Outside a finite-length set $F'\le F^2$ and $J'\le(1+J)^2$ by integration of the reciprocals. Thus $J'/r=O_H(r(1+T)^4)$ for $r\ge2$. In base polar coordinates $J'/r$ is a constant times the normalized circular mean of $w(H)|H'|^2$. Apply concavity of the logarithm to the circular means in
$|H'/H|^2=w(H)|H'|^2(1+|\log|H||)^3$, using that the circular mean of $|\log|H||$ is $m(r,H)+m(r,1/H)\ll T(r,H)+1$.

For the derivative characteristic, unramified poles of $H$ gain at most one order. At a ramified point with $z-z_0=\zeta^e$, differentiation is $(e\zeta^{e-1})^{-1}d/d\zeta$; it adds at most $e$ to an existing pole order, or creates only bounded pole order if $H$ was finite. Charge these extra terms at all branch values of $H$ on its own surface, including ramified poles. Those values lie among zeros of the discriminant and poles of the minimal-polynomial coefficients, of total counting function $O_H(T(r,H)+1)$ by the coefficient bound. Together with $m(r,H')\le m(r,H)+m(r,H'/H)$ this proves the second estimate.

Call a function small if its characteristic is $o(T(r,y))$ outside a set of finite linear measure. These functions are closed under field operations, derivatives and algebraic extensions by (6) and the root bound. In particular an element not small is transcendental over the small functions.

Write $\mu=y'/y$. Both $\mu,\mu'$ have small proximity by (6). If $\gamma\not\equiv0$, so does $1/y$, by the quadratic
$$
 \mu'=(\alpha+\beta\mu)/y+\gamma/y^2 .
$$
Away from a fixed finite exceptional set of coefficient points there are no poles of $y$, since a pole would give an unmatched double pole of $\mu'$. At an ordinary point with $y\ne0$, a leading nonconstant Puiseux exponent less than one is impossible: $yy''$ would have smaller order than every other term in (1). Hence $y'$ has a finite limit there and the regular analytic first-order system for $(y,y')$ gives a single-valued germ. When $\gamma\not\equiv0$ every zero outside the exceptional set is simple in the base time, by balancing the last display, with initial slope one of $r_i$. Here and below orders may be fractional and we enlarge finite exceptional sets as necessary.

## 3. The two slope variables and the ordinary product test

First dispose of $\gamma\equiv0$. If $\beta\not\equiv0$ the identity
$$
 ((y'+\beta)/y)'=(\alpha+\beta')/y
$$
gives a linear equation $y'=k y-\beta$ for constant $k$ when $\alpha+\beta'\equiv0$. In all linear equations $y'=k y+f$ below, $k$ is constant and $f$ rational; finite branching rules out logarithms of the primitive of $e^{-kz}f$, so the solution is meromorphic. Otherwise the zeros of $y$ away from coefficient exceptions are simple by dominant balance, and their nonzero residue on the right is impossible for a Puiseux derivative. Thus $\mu$ is small and $\mu'=(\alpha+\beta\mu)/y$ forces $\mu'=0$, again giving a meromorphic solution.

If also $\beta\equiv0$, the case $\alpha\equiv0$ is immediate. Otherwise $Y=y/\alpha$ satisfies
$$
 YY''-(Y')^2=Y-hY^2,\qquad h=(\alpha'/\alpha)' .
$$
A zero has initial term $-t^2/2$, $t$ the displacement in time. The linear coefficient at a correction $c t^{2+\nu}$ in the equation moved to the left is $-(\nu-2)(\nu+1)c/2$ at degree $2+\nu$; thus all corrections below degree four vanish and degree four forces $h=0$ at the zero. If $h\not\equiv0$, only finitely many zeros occur, and $(Y'/Y)'=1/Y-h$ contradicts transcendence by smallness. Otherwise $(Y'^2+2Y)/Y^2$ is constant by differentiation, so $Y$ satisfies a linear constant-coefficient second-order equation.

Assume $\gamma\not\equiv0$ henceforth. For either root $r_i$ and the other $r_j$ put
$$
 d_i=(\alpha-r_i')/r_j,\qquad
 W_i=(y'-r_i)/y-d_i,\qquad W_i'=-r_j W_i/y-d_i'.
 \tag{7}
$$
These variables have small proximity. At a zero of slope $r_i$, $W_i$ has order $>-1$. If its order $\nu$ is less than one, the differential equation forces $\nu=-r_j/r_i$ (order zero with nonzero constant term would be impossible). If the roots coincide identically this forces $W_i$ to have only finitely many poles, hence to be small. Then (7) gives $W_i=0$, $d_i'=0$, and a linear equation with rational data.

For distinct roots use
$$
 u=W_1,\quad v=W_2,\quad R_0=r_1-r_2,\quad
 \Delta=d_2-d_1,\quad A=d_1',\quad B=d_2',\quad
 a=-r_2/R_0,\quad b=r_1/R_0,\qquad a+b=1.
$$
The system is
$$
 \xi=v-u+\Delta=R_0/y,\qquad
 u'=a\xi u-A,\qquad v'=-b\xi v-B .
 \tag{8}
$$
In particular if either $W_i$ vanishes identically, $d_i$ is constant and $r_i'=\alpha+d_i(\beta+r_i)$. If $r_i$ were quadratic irrational its conjugate would solve the same linear equation, so their difference would be algebraic and a nonzero constant multiple of $e^{d_i z}$, forcing $d_i=0$ and the difference constant, a contradiction to irrationality. Thus $r_i$ is rational and $y$ is meromorphic. We exclude these cases hereafter.

**Ordinary product test.** If $G=uv$ is small then $y$ is meromorphic, including at the coefficient exceptions. Indeed $G\ne0$ and $u$ is not small by (8). Equating coefficients in
$$
 G'=(a-b)\xi G-A v-B u,\qquad v=G/u
$$
gives $A=(a-b)G$, $B=-A$, $G'=(a-b)\Delta G$. Thus $\Sigma=d_1+d_2$ and $k^2=G+\Delta^2/4$ are constant. Setting $w=u-\Delta/2$ gives
$$
 w'=a(k^2-w^2),\qquad y=\frac{R_0(w+\Delta/2)}{k^2-w^2}.
 \tag{9}
$$
If $k=0$ then $(1/w)'=a$; the primitive of an algebraic function with finite branching is algebraic. Indeed on the compact algebraic surface of the integrand every period vanishes since it would otherwise generate infinitely many values, and the local primitives are meromorphic including at infinity. This would make $y$ algebraic.

Otherwise $R_0'/R_0=(\Sigma-(a-b)\Delta)/2$, so $(R_0^2G)'=\Sigma R_0^2G$. If $a-b\not\equiv0$, then $G=A/(a-b)$ is algebraic; otherwise $G'=0$. In both cases $R_0^2G$ is algebraic and so is a nonzero constant. Now
$$
 E=\frac{k+w}{k-w}=c e^{kz}\sqrt{\frac{2k-\Delta}{2k+\Delta}},\qquad
 y=\frac{R_0}{4k^2}\big((k+\Delta/2)E+\Delta+(\Delta/2-k)/E\big)
$$
for a nonzero constant $c$, by logarithmic differentiation and (9). The two exponential coefficients are constant since $R_0^2G$ is constant, and $R_0\Delta$ is rational by symmetry under root interchange. This proves the test.

The product has small proximity. At a generic slope-$r_i$ zero of $y$, $W_j$ has a simple pole. Thus unless the ordinary test applies, there are infinitely many zeros with $-1<\nu=-r_j/r_i<1$. The possible rational numbers in this interval have bounded denominators by finite branching. A nonconstant algebraic root ratio takes any such value only finitely often, so after labelling the roots we must have
$$
 r_2/r_1=\pm q/p,\qquad 0<q<p,\qquad \gcd(p,q)=1.
 \tag{10}
$$
Both roots are now rational and the low orders occur at zeros of slope $r_1$.

## 4. Opposite slopes: the corrected product

Let $r_2=-q r_1/p$ and $\lambda=p/q>1$, so $b=a\lambda$. At a type-1 zero $u$ has order at least $1/\lambda$ by (7). At a type-2 zero $u$ has a simple pole and $v$ has order at least one. Up to order $\lambda$ the latter admits a universal correction
$$
 v-J(u)=O(t^\lambda),\qquad
 J(u)=\sum_{1\le k<\lambda} c_k(z)u^{-k}
 \tag{11}
$$
with rational $c_k$ and local displacement $t$. To see this, set $h=1/u$. Then
$$
 h'=a-a(v+\Delta)h+A h^2,\qquad
 v'=b v/h-b(v+\Delta)v-B .
$$
The derivative of $v-J$ minus $b(v-J)/h$ can be made $O(h^{\lceil\lambda\rceil-1})$ plus bounded analytic multiples of $v-J$, by successively canceling the coefficients of $h^{k-1}$ after substituting $v=J$. The coefficient multiplying $c_k$ in this cancellation is $b-ka\ne0$. Since $h\sim at$, a leading term of $v-J$ of smaller order than $\lambda$ is impossible by the indicial equation. This proves (11), also in the integer case without using the coefficient at resonance.

The expression $u^p(v-J)^q$ is a polynomial in $u,v$ over rational functions. It has small proximity, and has no poles except at finitely many points by (11) and the type-1 orders. So
$$
 v=J(u)+C u^{-\lambda}
$$
for a small algebroid $C$, possibly zero, taking roots in a finite extension. The variable $u$ cannot be small, or $v$ and $y$ would be too. Substituting into (8) gives the identity in rational powers of $u$
$$
 0=u^{-\lambda}\{C'+C(\lambda A/u+L)\}
       +J_z-AJ_u+B+L(J-u+\Delta),
 \qquad L=a\sum_{1\le k<\lambda}(\lambda-k)c_k u^{-k}.
 \tag{12}
$$
If $C=0$, the largest index $k$ of $J\ne0$ is at most one, since otherwise $LJ$ has an uncancelled $u^{-2k}$. This is the ordinary product test.

Suppose $C\ne0$. For noninteger $\lambda$ separate the fractional exponents; this gives $c_k=0$ for $k\ge2$ and $\lambda A+a(\lambda-1)c_1=0$. For integer $\lambda\ge3$ the same follows by descending from the largest $k\ge2$: the term $u^{-\lambda-k}$ cannot cancel since $2k<\lambda+k$. Then compare $u^{-\lambda-1}$. In both cases the coefficient of $u^{-2}$ gives $c_1(A+a(\lambda-1)c_1)=0$. Thus $c_1=A=0$ and then $B=C'=0$.

For $\lambda=2$ one gets instead
$$
 B=c_1/3,\qquad c_1'+\Delta c_1/3=0,\qquad
 C'=-c_1(A+c_1/3),\qquad 2A+c_1/3=0.
 \tag{13}
$$
If $B=0$ the same constant conclusion holds. Otherwise $\Delta'=3B/2$ and $\Delta''=-\Delta\Delta'/3$, whence $\Delta'=c-\Delta^2/6$ with constant $c$. A nonconstant rational solution requires $c=0$: for $c\ne0$ its ratio of differences from the two equilibria would be a nonconstant exponential. Thus for $t=z-z_0$,
$$
 \Delta=6/t,\qquad B=-4/t^2,\qquad A=2/t^2,\qquad C=C_0+8/t^3 .
$$
Putting $x=u-2/t$ in (8) gives
$$
 x'=\frac{C_0-x^3}{3(x+2/t)}.
 \tag{14}
$$
This residual case will be excluded in §5.

In the constant conclusion $A=B=0$ the roots are in a constant ratio. Their difference has constant logarithmic derivative by §3, hence is constant by rationality. Consequently $r_i,\alpha,\beta,\gamma$ are constants. Here $v=C u^{-p/q}$ with $C$ constant nonzero. Putting $u=x^q$ gives
$$
 x'=\frac{x}{p+q}(C x^{-p}-x^q+\Delta),\qquad
 y=\frac{R_0}{C x^{-p}-x^q+\Delta}.
 \tag{15}
$$

## 5. Autonomous obstructions, including the residual equation

We record three elementary principles for finite branching. The autonomous criterion in the first is already in [Halburd, Theorem 2.2](https://arxiv.org/pdf/2502.15103#page=8); we include the path argument since we need explicit finite tests on approximating equations.

1. If an autonomous rational equation $x'=R(x)$ has a nonconstant algebroid solution then its time form $\omega=dx/R(x)$ has either zero residues everywhere or **only simple poles with commensurable residues**. Commensurability here means all nonzero residues are rational multiples of one another.
2. Any contradiction obtained by more than $d$ different regular continuations at one time for a limiting system persists for nearby analytic systems and data, provided the chosen finite paths stay in regular charts. This follows by analytic dependence along compact arcs. The same applies to convergence of first variations separating the data. For a $d$-sheeted algebroid function the number of regular germs, including their derivatives, at any time is at most $d$.
3. For any transcendental algebroid $x$ and any prescribed finite $x_0$ there are regular continuation values $x(z_j)\to x_0$ with $|z_j|\to\infty$. Otherwise $1/(x-x_0)$ is bounded on all sheets in the exterior and its monic minimal-polynomial coefficients are meromorphic on the plane and bounded near infinity, hence rational.

For principle 1 continue a regular inverse of $\int\omega$ along arbitrary paths in the $x$-sphere avoiding zeros and poles of the form. Additive periods are $2\pi\mathrm i$ times sums of residues with integral multipliers. If this subgroup is nondiscrete, prepend loops with small distinct nonzero periods and make a short regular correction to the original time; the resulting values are distinct. If the periods span the plane over the reals, a simple pole gives the same contradiction: in a local coordinate $\zeta$ a primitive is $c+\beta\log\zeta$, and after prepending periods $P$ with $\operatorname{Re}(P/\beta)\to+\infty$ the starting time is reached on the logarithmic end with $\zeta\to0$. If there is a higher pole, its primitive locally has the form $H(\zeta)+\beta\log\zeta$ with $H$ having a pole. Any nonzero period suffices: multiples of it can be compensated at that end, since the primitive takes all sufficiently large values in a prescribed narrow sector on some fixed sectorial determination. This last fact follows by comparing the leading polar monomial with the lower terms and logarithm on small relative circles about a chosen leading inverse (Rouché). Thus a nonzero period requires all poles simple and the subgroup discrete of rank one. These constructions give arbitrarily many regular values starting from **any** ordinary nonequilibrium phase.

In (14), $C_0\ne0$, the translated equation at times tending to infinity limits to $x'=(C_0-x^3)/(3x)$. Its three equilibrium residues are $-1/x_i$ at $x_i^3=C_0$. Equivalently the autonomous obstruction is the $(r,s)=(1,3)$ case of [Halburd, Corollary 2.1](https://arxiv.org/pdf/2502.15103v1#page=9), after rescaling $x$ and time. Principles 1–3 transfer this obstruction to the stated nonautonomous equation and exclude a transcendental algebroid solution. When $C_0=0$ set $w=t x$ and use time $\tau=\log t$. Then
$$
 \frac{dw}{d\tau}=-\frac{w(w^2-3w-6)}{3(w+2)} .
$$
The resulting $w(\tau)$ is algebroid on the whole plane by exponential pullback. The time residues at $0$ and at $(3+\sqrt{33})/2$ are $1$ and an irrational real number, again impossible for a nonconstant solution. Constancy would make $u$ small. This disposes of (14).

For (15) the nonzero equilibria are roots of $x^{p+q}-\Delta x^p-C$. There is at least one simple root: a multiple root must satisfy $x^q=p\Delta/(p+q)$ and $x^p(x^q-\Delta)=C$, giving at most one such root by coprimality, of multiplicity two. Thus all roots must be simple and the residues
$$
 \frac{1}{p\Delta/(p+q)-x_i^q}
$$
commensurable. If $\Delta=0$ this fails by rotation. Otherwise $\sum x_i^q=q\Delta$ by Newton's identities. Summing the reciprocals of the residues therefore gives $(p-q)\Delta\ne0$, so all $X_i=x_i^q/\Delta$ are rational. They are distinct by coprimality and satisfy
$$
 X^p(X-1)^q=C^q/\Delta^{p+q}.
$$
A real polynomial with distinct real roots has derivative with simple roots. Applied to the last equation with right side moved to the left, this forces $p,q\le2$, so $p=2,\ q=1$. Now $\Delta=3\alpha/r$, and replacing $x$ by $\Delta x$ in (15) gives exactly (2). Nonconstant algebroid solutions in (15) must indeed be transcendental if $y$ is, by the second formula there.

## 6. Same-direction slopes: high-amplitude limits

Suppose $r_2=\rho r$, $r=r_1$, $\rho=q/p\in(0,1)$. This is the regime of a **fractional pole** rather than a zero of $u$, so the corrected product of §4 does not apply. Put
$$
 Y=y/r,\quad H=r'/r,\quad d=d_1-H,\quad D=d_1-d_2=(1-\rho)d.
$$
We have
$$
 \begin{aligned}
 Y'&=1+(d+u)Y,\qquad u'=-\rho u/Y-A,\qquad v'=-v/Y-B,\qquad
 v=u+D+(1-\rho)/Y,\\
 \mu_0'&=\frac{F}{Y}-\frac{(1+\rho)\mu_0}{Y}+\frac{\rho}{Y^2}-H',
 \qquad \mu_0=Y'/Y,\quad F=\alpha/r-(1+\rho)H=\rho d .
 \end{aligned}
 \tag{16}
$$
Scaling at $z_*$ with $z=z_*+L\tau$ replaces $Y,u,v,d,D,A,B$ in the first line by $Y/L,Lu,Lv,Ld,LD,L^2A,L^2B$ respectively.

When $A=B=0$ the first line is autonomous. If $u,v$ are not identically zero we can write
$$
 u=x^q,\qquad v=C x^p,\qquad C\ne0,\qquad
 x'=\frac{x}{p-q}(D+x^q-Cx^p),\qquad
 Y=\frac{1-\rho}{Cx^p-x^q-D}.
 \tag{17}
$$
Here the independent variable may also be scaled time. When $D=0$ the time form has a higher pole at zero and simple poles at nonzero equilibria; hence by §5 it produces arbitrarily many continuations. When $D\ne0$ the equilibrium at zero is simple. All other equilibria must therefore be simple for finite branching, and writing $x_i$ for these, the residues are
$$
 \frac{p-q}{D},\qquad -\frac{p-q}{(p-q)x_i^q+pD}.
$$
Commensurability forces $X_i=x_i^q/D$ rational. These are distinct by coprimality and solve (3). Substitution $h=(X+1)/X$ gives $h^q(h-1)^{p-q}=C^qD^{p-q}$, so again the simple-real-roots criterion gives $q,p-q\le2$, and $p\le3$ by coprimality. Conversely rationality in (3) gives commensurability. When using (17) in a limiting system, infinitely many regular $x$ values give infinitely many regular phase values by the rational formula for $Y$ and analytic continuation of the auxiliary variables. For $A=B=0$ in the original variables, $d_1,d_2$ constant implies $r$ constant as in §4. This yields the necessary conditions of list II.

### 6.1. The slow regime

If $d=O(1/z)$ at infinity, no transcendental algebroid $Y$ is possible. First, there is no sequence of regular points $z_j\to\infty$ such that
$$
 |z_j\mu_0(z_j)|\longrightarrow\infty,\qquad
 M/2\le |Y'(z_j)|\le 2M
 \tag{18}
$$
for any fixed large $M$. Scale with $L=1/\mu_0(z_j)=o(|z_j|)$. The scaled $d,D,A,B$ tend to zero locally uniformly since $d_i=O(1/z)$. The scaled $Y$ starts at $Y'(z_j)$, converging on a subsequence to a value $w$ in the indicated annulus. Then the limiting $u,v$ at the start are $(w-1)/w,(w-\rho)/w$, both nonzero. This is a regular nonequilibrium phase of (17) with $D=0$, contrary to §5 and finite branching. All transfers may avoid $x=0,\infty$ and the equilibria, so remain in regular charts with $Y\ne0$.

There cannot be such an escaping sequence with $|Y'(z_j)|\to\infty$ either. Denote the starting time by $z_*$ and $\mu_0(z_*)$ by $\mu_*$. Choose a unit direction $\zeta$ with
$$
 \operatorname{Re}(\zeta\mu_*)\le-|\mu_*|/2,\qquad
 |z_*+t\zeta|\ge c(|z_*|+t)\quad (t\ge0)
$$
for an absolute $c>0$, by keeping angle at least $\pi/3$ from $-z_*$. Along this ray continue until $|Y|=M/|\mu_*|$, temporarily requiring $|\mu_0-\mu_*|\le|\mu_*|/4$. The log modulus of $Y$ decreases at speed at least $|\mu_*|/4$. Integrating backwards from any point before the stopping level gives
$$
 \int |Y|^{-1}\,dt\le4/M,\qquad
 \int |Y|^{-2}\,dt\le 2|\mu_*|/M^2 .
$$
Since $F=O(1/z)$ and $H'=O(1/z^2)$, (16) gives total change of $\mu_0$ bounded by $O(|\mu_*|/M+1/|z_*|)$. Choose $M$ large, then $j$ large. The temporary bound is strict, and the solution remains regular until the stopping level by the ordinary continuation theorem applied to $Y,\mu_0$. There (18) holds, a contradiction.

It follows that $|Y'|\le C(1+|Y|/|z|)$ on all regular sheets in the exterior: a violating sequence with ratio tending to infinity would have both $|Y'|,|z\mu_0|\to\infty$. Integrate along radial rays avoiding the discrete exceptional values, starting on a fixed regular circle. Gronwall's inequality gives uniform polynomial growth. The monic minimal-polynomial coefficients are meromorphic, with at most finitely many poles by the pole balance, so the symmetric-function bound makes them rational, a contradiction.

### 6.2. Limits at the low-order branch points

It remains to consider $|zd|\to\infty$, the only other case for rational $d$. We show that $A=B=0$ is necessary if the ordinary product test fails. By §3 there are infinitely many type-1 zeros with $u$ of order $-\rho$. Choose such points $z_j\to\infty$ on the surface. Scale as in (16) with $L_j=1/d(z_j)$, writing $Y_j,u_j,\ldots$ for the scaled functions. On each compact scaled time set we have
$$
 d_j\longrightarrow1,\quad D_j\longrightarrow D_*=1-\rho,\quad A_j,B_j\longrightarrow0.
$$
Here $A_j,B_j$ denote the scaled $A,B$, not indexed derivatives. These statements follow from rationality, $L_j=o(|z_j|)$ and $d_1=d+H,\ d_2=\rho d+H$. If the original $A$ is not identically zero, $A_j(\tau)/A_j(0)\to1$ locally uniformly, and likewise for $B$.

Use $h=Y_j^{1/p}$, $w=h^q u_j$ at the zero. Dropping the indices temporarily, (16) gives
$$
 \frac{d\tau}{dh}=\frac{p h^{p-1}}{1+d h^p+w h^{p-q}},\qquad
 \frac{dw}{dh}=\frac{p h^{p-1}(\rho w(d+w h^{-q})-h^q A)}
                         {1+d h^p+w h^{p-q}} .
 \tag{19}
$$
This is analytic at $h=0$ for finite $w$, and the given germs are these solutions with $\tau=0,\ w=c_j\ne0$ at zero by local uniqueness (or the Puiseux recursion of this regular system). The chart and its inversions at small nonzero times vary analytically for bounded data. Under further time scaling by a positive factor $\eta$, $c_j$ is multiplied by $\eta^{1-\rho}$.

If $|c_j|\to\infty$ on a subsequence, take $\eta=|c_j|^{-1/(1-\rho)}$ and pass to a limit. Then (19) yields a nonzero coefficient of modulus one, with $d=D=A=B=0$ in the limiting equation. At any sufficiently small regular time $u,v$ are nonzero as $u$ has the fractional pole and $v$ a simple pole. This gives the forbidden $D=0$ case of (17). We can thus assume $c_j\to c$ finite.

**The limit cannot be zero.** Suppose $c=0$. Set
$$
 \epsilon_j=\max(|c_j|,|A_j(0)|),\qquad
 c_j/\epsilon_j\to c_0,\qquad A_j/\epsilon_j\to A_0
$$
along a subsequence, the last limit locally uniform and constant, with at least one of $c_0,A_0$ nonzero. Compare with the moving unbranched reference $Y_{0,j}'=1+d_j Y_{0,j}$, $Y_{0,j}(0)=0$, using $u_{0,j}=0$ and zero forcing in its $u$ equation. Its limit is $Y_0=e^\tau-1$. Then
$$
 V=\lim u_j/\epsilon_j,\qquad
 Z=\lim(Y_j-Y_{0,j})/\epsilon_j
$$
exist along fixed finite regular paths starting near zero and missing the zeros of $Y_0$. Indeed in (19) divide $w$ by $\epsilon_j$ and use $A_j/\epsilon_j$; for the $Y$ difference use analytic dependence on the multiplier of the resulting perturbation, with $d_j$ kept fixed, before inverting at a fixed small nonzero time. The limiting variations satisfy
$$
 V'=-\rho V/Y_0-A_0,\qquad Z'=Z+Y_0 V,\qquad
 V(1-e^{-\tau})^\rho=c_0-A_0\int_0^\tau (1-e^{-s})^\rho ds,
 \tag{20}
$$
with consistent initial roots. The last initial constant follows from (19) and $Y_0\sim\tau$.

If $A_0\ne0$, the monodromies of $V$ at $0$ and $2\pi\mathrm i$ are affine rotations of the integration constant with the same nonidentity multiplier and distinct centers. Indeed the integral between the zeros along the right half-plane is $2\pi\mathrm i$ on the determination tending to one for the integrand at positive real infinity. This follows by moving the connecting vertical line to large real part, the horizontal pieces canceling by periodicity. The ratio of the two rotations gives a nonzero translation. If $A_0=0$, then
$$
 (e^{-\tau}Z)'=c_0(1-e^{-\tau})^{1-\rho}.
$$
On $X^p=1-e^{-\tau}$ the differential on the right without $c_0$ is $X^{p-q}d\tau$, with $d\tau=pX^{p-1}dX/(1-X^p)$. Loops about two different $p$-th roots of unity, in opposite orientations, have combined $\tau$ period zero but nonzero period for this differential, by the distinct residues $-X^{p-q}$. These loops can avoid $X=0$ and give closed paths in time missing the zeros of $Y_0$. Thus in either case the limiting variations have infinitely many continuation values. Since the references are single-valued on any fixed bounded time disk for all large $j$, this contradicts principle 2 of §5.

Consequently $c\ne0$ and (17) gives a limiting nonequilibrium trajectory with $D=D_*\ne0$, $C\ne0$. The argument of §6 gives simple equilibria with commensurable time residues and $p=2$ or $3$.

### 6.3. Perturbing the finite-valued autonomous limit

Suppose $A,B$ are not both identically zero. Set $\delta_j=\max(|A_j(0)|,|B_j(0)|)$; pass to a subsequence with
$$
 A_j/\delta_j\to A_*,\qquad B_j/\delta_j\to B_*
$$
locally uniformly, for constants not both zero. Start at a fixed sufficiently small nonzero scaled time $\tau_0$ near the zero. Introduce $u=x^q$, $v=C x^p$, now with $C$ variable, and choose determinations converging to the limiting data at $\tau_0$. The exact scaled equations, suppressing indices, are
$$
 \begin{aligned}
 x'&=R(x;C,D)-A/(q x^{q-1}),\qquad
 R(x;C,D)=\frac{x}{p-q}(D+x^q-Cx^p),\\
 C'&=\frac{p C A}{q x^q}-\frac B{x^p},\qquad D'=A-B .
 \end{aligned}
 \tag{21}
$$
The bounded extra $q$-th root does not interfere with a uniform sheet bound. In the rest of this section unindexed $C,D$ in limiting expressions are the constants of (17).

Take any based loop in the $x$-plane avoiding zero and the equilibria with zero period of $dx/R$. Its limiting time projection is closed, and the solution returns to the same phase. In the perturbed system the increment of the variable $C$ on that time loop, divided by $\delta_j$, tends to
$$
 \oint \left(\frac{p C A_*}{q x^q}-\frac{B_*}{x^p}\right)\frac{dx}{R}.
 \tag{22}
$$
This must vanish: a fixed number of repetitions adds the same limiting increment each time by continuous dependence, and a nonzero increment gives more distinct values than the sheet bound for all sufficiently large $j$.

Since the time residues are commensurable, suitable nonzero integral combinations of a pair of simple loops have zero period. Thus the multiplier in (22) must take the same value at all nonzero equilibria. There, with $X=x^q$, it equals
$$
 C\left(\frac{p A_*}{q X}-\frac{B_*}{X+D}\right).
$$
There are $p$ distinct such $X$. For $p\ge3$ this forces $A_*=B_*=0$ by clearing denominators, a contradiction. For $p=2$, $q=1$, the roots satisfy $Cx^2=x+D$ and the equality gives
$$
 B_*=-2CD A_*,\qquad A_*\ne0 .
 \tag{23}
$$

We use one more period test, avoiding any assumption on the rate at which the starting phases approach their limit. Now $R=x(D+x-Cx^2)$. Let $\sigma_0,\sigma_1$ be based simple-pole loops about zero and one nonzero equilibrium, and follow their commutator in the order $\sigma_0,\sigma_1,\sigma_0^{-1},\sigma_1^{-1}$. Use the **fixed time path** projected by the limiting $dx/R$. The autonomous reference with data frozen at the **actual** starting $x_j,C_j,D_j$ at $\tau_0$ returns exactly to its initial phase along this path, for all large $j$. Indeed its lift is close to the limiting commutator, so closing it by a tiny arc gives a loop with zero winding about each nearby pole. The integral on this loop is zero, the projected time increment was zero, and the short closing arc must therefore have zero integral; the local primitive is injective. This argument works for all nearby initial data.

Compute the order-$\delta_j$ differences from this reference. Along the limiting path let $t=\tau-\tau_0$ and $x_0$ be the starting phase. By (21) and (23) the limiting differences divided by $\delta_j$ in $D,C$ are respectively
$$
 \dot D\, t,\qquad \dot C\, t-C A_*(x^{-2}-x_0^{-2}),\qquad
 \dot D=A_*-B_*,\quad \dot C=2C^2 A_* .
$$
For the second formula use $2C A_*/x-B_*/x^2=2C^2 A_*+2C A_* R/x^3$. For the $x$ difference divided by $\delta_j$, say $Z$, the variational equation gives
$$
 d(Z/R)=\big(t\,\dot R+G(x)\big)\frac{dx}{R^2},\qquad
 \dot R=R_C\dot C+R_D\dot D,\qquad
 G(x)=-R_C C A_*(x^{-2}-x_0^{-2})-A_*.
$$
These limits follow by ordinary differentiation of the regular equations on compact arcs, or the integral equations for their differences, since the normalized forcings converge uniformly. The rational differential $G\,dx/R^2$ integrates to zero on the commutator. Writing $\pi_i=\oint_{\sigma_i} dx/R$, the $t$ term integrates to
$$
 -\pi_0\dot\pi_1+\pi_1\dot\pi_0.
$$
Indeed each earlier loop shifts $t$ on the later ones by its period, and $\oint\dot R\,dx/R^2=-\dot\pi_i$ on the fixed contours.

This determinant is nonzero. For the equilibrium $x_1$ inside $\sigma_1$ we have
$$
 \pi_1/\pi_0=-1/(x_1/D+2),\qquad
 (CD)(x_1/D)^2=x_1/D+1 .
$$
The ratio has nonzero derivative with respect to $CD$ by simplicity and $x_1\ne0$, while
$$
 (CD)^{\boldsymbol{\cdot}}=C A_*(1+4CD)\ne0
$$
by (23) and the nonzero quadratic discriminant. Repeating the commutator adds the same first-order $x$ increment each time, since the frozen autonomous return is the identity throughout a neighborhood and the perturbed starting data still tend to the same limit. This again contradicts the finite number of sheets.

This proves $A=B=0$ in the fast regime. Together with §6.1 and (17) this finishes necessity in the same-direction case.

## 7. Inversion and genuine branching

In the two lists the residue calculations in §§5–6 show that all poles of $dx/R(x)$ are simple with commensurable residues; at infinity the differential is regular. Partial fractions give exactly (5). Conversely the inverse in (5) is algebroid, solves the stated separable equation, and hence gives $y$ solving (1). To check the last step explicitly, in list I set $u=D x,\ v=D K/x^2$, and in list II set $u=x^q,\ v=Cx^p$. They satisfy (8), with $A=B=0$, $y=R_0/\xi$. Differentiating this formula gives $y'=r_1+(u+d_1)y$, and (7) gives (1). The resulting $y$ is transcendental since $x$ is by (5) and $y$ is a nonconstant rational function of $x$.

Finally in list I the form $dx/R$ has a simple zero at $x=0$, accessible in finite time by a path avoiding all other singularities of the inverse. Thus $u=D x$ has a square-root branch. In list II at $x=\infty$ the time displacement has order $p$ in $1/x$, so $u=x^q$ has a fractional pole, again accessible in finite time. If $y$ were meromorphic then so would be $u$ by (7). The same accessibility argument starts on any regular inverse branch. Thus the lists give precisely the additional transcendental solutions allowing finitely many sheets, not just alternative representations of meromorphic functions.
