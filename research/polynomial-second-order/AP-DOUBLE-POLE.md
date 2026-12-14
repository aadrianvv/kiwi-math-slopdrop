# A bounded-time obstruction to the inverse-power branching test

Research draft. The statement addressed here is precisely [R. Halburd, *Global branching of solutions to ODEs and integrability*, arXiv:2502.15103v1, Definition 1.1](https://arxiv.org/pdf/2502.15103v1#page=3) and the hypotheses as printed in [Theorem 4.2(i)](https://arxiv.org/pdf/2502.15103v1#page=19) and [Theorem 4.4, case 1](https://arxiv.org/pdf/2502.15103v1#page=23). We use the stated analytic-coefficient scope and **no uniform bound across solutions**. This concerns the Laurent case, not the polynomial classification.

**Proposition.** There is an equation
$$
 y''=A(z)y+B(z)y^{-2}
 \tag{1}
$$
with $A,B$ analytic and nowhere zero on the unit disk, which has the algebro-Painlevé property in that definition, even though the order-two pole is excluded by both indicated tests. In fact every solution has finitely many sheets over its full coefficient domain, the unit disk, and no solution can be analytically continued through the unit circle. There is no uniform finite bound on the number of sheets.

For Theorem 4.2(i) the functions multiplying $(y')^2$ and $y'$ are zero, $l=0$, $n=2$, $N_0=B$, and $(n+1)/(n+2l-1)=3\notin X$. For Theorem 4.4 the lowest and highest exponents are $-2$ and $1$ with nonvanishing coefficients. In (35) a nonzero coefficient at exponent $-2$ requires a nonzero coefficient at $-3$, absent in (1).

## Proof

Choose
$$
 \phi(z)=e^z+\frac1{100}\sum_{k\ge1}2^{-3k}z^{2^k},
 \qquad T(z)=\int_0^z\phi(\zeta)^{-2}\,d\zeta,
 \qquad A=\phi''/\phi,\quad B=1/\phi .
$$
Both $\phi$ and $\phi''$ differ from $e^z$ by at most $1/100$ on the disk, so both stay bounded away from zero. Thus $T$ is bounded with nowhere vanishing derivative. The unit circle is a natural boundary for $\phi$: at each dyadic root of unity $\xi$, along $z=r\xi$ the tail of $\xi^3\phi'''(r\xi)$ is a sum of nonnegative terms whose limits as $r\uparrow1$ tend to $1/100$ as $k\to\infty$. These points are dense. The same boundary prevents continuation of $B$. Moreover, if any solution extended through the circle, on a subarc where it was nonzero the equation
$$
 \phi''=(y''/y)\phi-y^{-3}
$$
would continue $\phi$ by the regular linear ODE theorem, a contradiction. Such a nonzero subarc exists by the identity theorem.

Now $y(z)=\phi(z)Y(T(z))$ reduces (1) locally to $\ddot Y=Y^{-2}$, with dots denoting $T$ derivatives. This representation follows every continuation, since $T$ is locally univalent. No regular continuation can have $Y=0$ by the equation. The energy $E=\dot Y^2+2/Y$ is constant. If $E=0$, $\dot Y=v$ gives $\dot v=v^4/4$ and $Y=-2/v^2$, hence algebraic dependence on $T$.

Otherwise let $E=a^2\ne0$ and lift $(v-a)/(v+a)$ to $e^w$ along the continuation. This ratio is finite and nonzero at every regular point. Direct substitution gives
$$
 Y=(1-\cosh w)/a^2,\qquad
 F(w):=\sinh w-w=a^3T+C .
 \tag{2}
$$
Indeed $v=a(1+e^w)/(1-e^w)$ and $dT/dw=(\cosh w-1)/a^3$. The constant $C$ stays fixed along all lifts from the given starting determination.

For this solution $|F(w)|\le R$ with $R=|a|^3\sup|T|+|C|<\infty$. On each line $\operatorname{Im}w=k\pi$, $k\in\mathbb Z$, one has $\operatorname{Im}F(w)=-k\pi$. Thus the continuous lifts stay between two such lines chosen on either side of the initial $w$ with $|k\pi|>R$. The real part is bounded too, by $|\sinh w|\ge|\sinh(\operatorname{Re}w)|$ and $|\sinh w|\le R+|w|$. All lifts therefore stay in one compact rectangle. The equation $F(w)=a^3T+C$ has finitely many solutions there at any specified time. Even a common bound over all times **for this solution** follows by covering the rectangle by finitely many neighborhoods of finite valence for the nonconstant analytic $F$. This proves the asserted finite branching on the full disk.

Finally take a value $C\notin\pi i\mathbb Z$ with infinitely many preimages under $F$, possible by the great Picard theorem at infinity. All are regular, with distinct coshes: equality of coshes would give two arguments differing by $2\pi i k$ or summing to $2\pi i k$, precluded by equality of their $F$ values and the choice of $C$ for distinct arguments. Join a chosen preimage to any finite selection of the others by paths avoiding the critical points $2\pi i\mathbb Z$. Their images under $(F-C)/a^3$ are loops based at zero. For sufficiently large $|a|$ these lie in a single inverse chart of $T$ around $T(0)=0$. They give continuations of one germ at $z=0$ with as many distinct values as selected. This proves nonuniformity. $\square$

The untransformed equation $\ddot Y=Y^{-2}$ on the whole $T$-plane does **not** have this finite-branching property: in the last argument one may then use every preimage for a single fixed $a$. Thus the example pinpoints a distinction between pointwise finite branching for the analytic-coefficient problem and finite branching of its whole-plane rescaled equation. It says nothing contrary to a test requiring a uniform bound over the initial data or additional global restrictions on the coefficients.
