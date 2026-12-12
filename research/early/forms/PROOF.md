# Large gaps for binary quadratic forms as the discriminant varies

Let $-D$ be a negative fundamental discriminant, $\chi_D(n)=\left(\frac{-D}{n}\right)$, and $\sigma_D=1+1/\log D$. Set
$$
 B_D=\sqrt{\frac{D}{\varphi(D)} L(\sigma_D,\chi_D)\log D}.
$$
For a collection $\mathcal F$ of positive definite integral binary quadratic forms, let $G_{\mathcal F}(X)$ be the largest number of consecutive integers in $[X,2X]$ represented by none of them.

**Theorem.** For $C>0$, $X$ sufficiently large in terms of $C$, and $D\le(\log X)^C$, the family of **all** forms of discriminant $-D$ satisfies
$$
 G_{\mathcal F}(X)\gg_{C} \frac{\log X}{B_D}.
$$
For a union of $r\ge1$ genera at this discriminant we also have
$$
 G_{\mathcal F}(X)\gg_{C}
 \frac{2^{\omega(D)}}{r}\frac{\log X}{B_D}.
$$
In particular the latter bound with $r=1$ applies to every individual form.

For almost all negative fundamental discriminants, as $D\to\infty$, these bounds yield
$$
 \begin{aligned}
 G_{\rm all}(X)&\gg_{C}(\log D)^{-1/2-o(1)}\log X,\\
 G_{\rm one\ genus}(X)&\gg_{C}(\log D)^{\log 2-1/2-o(1)}\log X .
 \end{aligned}
$$
The second coefficient tends to infinity. The exceptional set is independent of $X$. For fixed $D$ these estimates are logarithmic in $X$, as in Richards's 1982 construction. The gain is in the discriminant aspect. The general published and preprint bounds discussed in [Żmija (2025), introduction and Theorem 1.1](https://arxiv.org/abs/2509.15365) give a coefficient of size $(\log D)^{-1+o(1)}$ (including the variant with a factor $D/\varphi(D)$) for the union at a single discriminant. The present argument does not treat unions across distinct discriminants.

## Surviving cofactors

Put $W=2^{\omega(D)}$. We use $1\ll B_D\ll(\log D)^2$ and $W=D^{o(1)}$. The bounds on $B_D$ follow from $\zeta(2\sigma)/\zeta(\sigma)\le L(\sigma,\chi_D)\le\zeta(\sigma)$ at $\sigma=\sigma_D$ and Mertens' estimate for $D/\varphi(D)$.

Call a prime inert if $\chi_D(p)=-1$. Every represented integer has even valuation at each inert prime. Indeed an integral form of this discriminant is anisotropic modulo such a prime, so divisibility forces both variables to be multiples of the prime, and we iterate. At an inert 2 we have $-D\equiv5\pmod8$, so all three coefficients are odd and anisotropy follows directly.

Take a large integer $Y$, assuming $D\le Y^{2C}$, and put $T=Y/W$. Choose a residue $b$ uniformly from the $\varphi(D)/2$ integers in $[1,D]$ with $\chi_D(b)=-1$. At all inert primes $p\le T$ prescribe
$$
 Du\equiv b\pmod{p^{1+\lfloor\log_p(2DY)\rfloor}}.
$$
This costs $O_C(\pi(T)\log(2DY))=O_C(T)$ in the logarithm of the modulus, since $T\ge Y^{1/2}$ for sufficiently large $Y$ uniformly in the stated range. Whenever $Dj+b$, $1\le j\le Y$, has odd valuation at one of these primes, so does $u+j$.

Since $\chi_D(Dj+b)=-1$, each remaining $j$ has
$$
 Dj+b=ap,\qquad p>T\text{ inert of odd valuation},\qquad a\le 2DW.
$$
Here $(a,D)=1$ and every inert valuation in $a$ at primes $\le T$ is even. This restriction saves an average factor of square-root logarithmic size. Denote the number of remaining positions by $R(b)$. The integers $Dj+b$ are distinct as $(j,b)$ varies. Thus ordinary prime counting and $2DY/a\ge T$ give
$$
 \mathbf E_b R(b)
 \le \frac{2}{\varphi(D)}\sum_{a\le 2DW}^{*}\pi(2DY/a)
 \ll_{C} \frac{DY}{\varphi(D)\log Y}\sum_{a\le 2DW}^{*}\frac1a,
$$
where the star denotes both restrictions on $a$.

Write $\sigma=\sigma_D$. As $2DW\le 2D^2$, the last sum is at most $e^3\sum_{a}^*a^{-\sigma}$ with the additional rule that no inert prime $>2DW$ divides $a$. Allowing unrestricted valuations at inert primes $T<p\le2DW$ increases the series relative to requiring even valuations everywhere inert by a factor at most
$$
 \prod_{T<p\le 2DW}(1+1/p)\ll_{C} 1
$$
by Mertens' estimate, since $D\le Y^{2C}$ and $T\ge\sqrt Y$. The square of the series with only even inert valuations equals
$$
 \zeta(\sigma)L(\sigma,\chi_D)
 \prod_{p\mid D}(1-p^{-\sigma})
 \prod_{\chi_D(p)=-1}(1-p^{-2\sigma})^{-1}.
$$
The last product is bounded. The preceding one is $\ll\varphi(D)/D$ since the logarithm of its ratio to $\varphi(D)/D$ is at most $\sum_{p\mid D}(\sigma-1)\log p/(p-1)\le1$. Consequently some $b$ gives
$$
 R=R(b)\ll_{C} B_D\,Y/\log Y. \tag{1}
$$

## Ramified primes and completing the interval

For a fixed genus the represented residues modulo $p^2$ for each odd $p\mid D$ occupy a fraction at most $(1+p^{-2})/2$. In fact all forms of the genus are equivalent over $\mathbb Z_p$, and diagonalization gives $a x^2+p b y^2$ with both coefficients $a,b$ units since $v_p(D)=1$. Among units only half the residues can occur, by reduction modulo $p$. Among nonzero multiples of $p$ only half can occur, since $x$ must vanish modulo $p$. Include zero to obtain the asserted fraction.

Choose the shift uniformly modulo the product of those $p^2$, independently of the inert prescriptions. For any one position the probability of passing all these tests for any of the $r$ genera is at most
$$
 \min\left(1,r\prod_{2<p\mid D}\frac{1+p^{-2}}2\right)\ll\min(1,r/W).
$$
Thus we can choose the shift residues so that $O(R/A)$ positions remain, where $A=\max(1,W/r)$ for $r$ genera and $A=1$ for the unrestricted family.

For each remaining position use its original inert prime $p>T$ and prescribe $Du\equiv b\bmod p^{1+\lfloor\log_p(2DY)\rfloor}$. The prescriptions agree even if the same prime serves several positions, and ensure the valuation agrees with that of $Dj+b$. By the Chinese remainder theorem the resulting residue class of $u$ has modulus $P$ with
$$
 \log P\ll_{C} \log D+T+(R/A)\log(DY)
 \ll_{C} B_DY/A,
$$
using (1), $A\le W$ and $B_D\gg1$. Set $Y=\lfloor c_C A\log X/B_D\rfloor$ with $c_C$ sufficiently small. Since $\log X/(\log\log X)^2\ll_C Y\le(\log X)^{1+o(1)}$, we have $D\le Y^{2C}$ for sufficiently large $X$ in the asserted range and $P\le\sqrt X$. Take a representative $u$ in $[X,X+P]$. The omitted interval $u+1,\ldots,u+Y$ lies in $[X,2X]$, proving the theorem.

## Typical discriminants

For completeness the mean estimate on $L$ needed here is elementary. On $U<D\le 2U$, replace $\sigma_D$ by $s=1+1/\log(2U)$ at constant multiplicative cost, by the Euler products and $|L'/L|(t,\chi_D)\le-\zeta'/\zeta(t)\ll1/(t-1)$. For every integer $D$ in this interval, $(-4D/\cdot)$ is a nonprincipal real Dirichlet character modulo $4D$. Its $L(s)$ is positive and for fundamental $-D$ differs from $L(s,\chi_D)$ by at most a factor two in either direction. Sum over all $D$ in the interval. Truncating each series at $n\le U$ costs $O(1)$ per discriminant by periodicity and partial summation. Even $n$ vanish, squares contribute $O(U)$ in total, and for odd nonsquares $n$ the character in $D$ has mean zero modulo $n$, hence interval sum $O(n)$. This contributes at most $O(\sum_{n\le U} n^{1-s})=O(U)$. Thus
$$
 \sum_{U<D\le2U,\ -D\ \mathrm{fundamental}} L(\sigma_D,\chi_D)\ll U.
$$
By Markov's inequality $L(\sigma_D,\chi_D)\le\log\log D$ outside a density-zero set. Now $D/\varphi(D)\ll\log\log D$ and $\omega(D)=(1+o(1))\log\log D$ for almost all integers by Hardy–Ramanujan, which also holds among fundamental discriminants since they have positive density. This proves both typical estimates.

## Sources

* I. Richards, [On the gaps between numbers which are sums of two squares](https://doi.org/10.1016/0001-8708%2882%2990051-2), Adv. Math. 46 (1982), 1–2.
* R. Dietmann, C. Elsholtz, A. Kalmynin, S. Konyagin and J. Maynard, [Longer gaps between values of binary quadratic forms](https://doi.org/10.1093/imrn/rnac130), IMRN 2023, 10313–10349. See [the earlier Dietmann–Elsholtz preprint](https://arxiv.org/abs/1810.03203) for the discriminant sieve.
* B. Żmija, [Large gaps between values of several binary quadratic forms](https://arxiv.org/abs/2509.15365), 2025.

Checks included both comparison repositories, searches on large gaps and the discriminant aspect, and dissertation records including [Raunjak (2025)](https://doi.org/10.3217/0b45n-je764) on the class number one setting. We found no matching uniform result in these searches. Priority remains subject to review.
