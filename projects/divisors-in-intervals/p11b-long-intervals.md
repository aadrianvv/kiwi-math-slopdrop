# A uniform order formula for fixed multiplicity in long intervals

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r029.md)

**Statement.** For $1\le y<z\le x$ let $\tau(n;y,z)=\#\{d\mid n:y<d\le z\}$ and
$H_r(x,y,z)=\#\{n\le x:\tau(n;y,z)=r\}$. Kevin Ford, [*The distribution of integers with a divisor in a given interval*, Ann. of Math. 168 (2008), 367–433](https://arxiv.org/pdf/math/0401223), asks in open problem (ii) of §1.6 for the order of $H_r(x,y,z)$ when $r\ge2$ and $z\ge y^C$, and in the Remarks at the end of §5 (p. 399) says that it should be possible to determine it for $y^{10}\le z\le x^{1/2}$ and fixed $r$, conjecturing a polynomial form. The theorem below gives, for each fixed $r\ge1$ and all $y\ge y_0(r)$, a two-sided estimate $H_r(x,y,z)\asymp_r x\,\Phi_r/\log z$ uniformly in that whole range, where $\Phi_r=B$ for $z<y^{100(r+2)}$ and $\Phi_r$ is the right side of (2) otherwise. It does not give an asymptotic formula.

Fix an integer $r\ge1$. Let $y$ be sufficiently large in terms of $r$ and
$$
                  y^{10}\le z\le\sqrt x.
$$
We propose a replacement for the polynomial in [Ford's conjecture](p11a-eleven-divisors.md). The answer uses a bounded list of elementary integrals over polytopes of bounded dimension, with bounds depending on $r$. It keeps the parameter $\log x/\log z$. There are no sums over primes or integers up to the input parameters in the formula.

**Earlier ranges.** At fixed $x=z^a$ with $a>\max(2,r-1)$ the order is already implied by earlier estimates. See the [detailed comparison](supporting/ford/PRIORITY.md) for what is covered, including the obstruction to polynomial dependence at ten divisors.

Put
$$
 Y=\log y,\quad L=\log z,\quad u=\log x/L,\quad \rho=Y/L,\quad
 K=\log(1/\rho),\quad v=v_2(r),\quad B=(\log Y)^{1+v}.
$$
For $z<y^{100(r+2)}$ the answer is $H_r(x,y,z)\asymp_r xB/L$ by [Ford, Theorems 1, 4 and 5](https://arxiv.org/pdf/math/0401223#page=10). For larger $z$ use the following rule.

## The formula

Choose $1\le D\le T\le r$. Write $A_{T,D}(y)$ for the [integral sum in the mass estimate](supporting/ford/mass.md), equivalently up to constants the reciprocal weight of $y$-smooth positive integers with $T$ divisors of which $D$ are at most $y$.

Choose an unordered list $E$ of integers $e\ge2$ (possibly empty), and an integer $k\ge1$, with $k+\sum_{e\in E}e\le r$. Write
$$
    W_E=\prod_{e\in E}\frac{y^{1-e}}{Y},\qquad R_E=\prod_{e\in E}(e+1).
$$
For $s=(s_1,\ldots,s_k)$ let $h(s)$ count all subsets with sum at most one, including the empty set. In both integrals below impose
$$
                      T R_E h(s)-D=r.                             \tag{1}
$$
* $V$ is the integral of $\prod_{i=1}^k ds_i/s_i$ over $[\rho,1]^k$ with $\sum s_i\le u-1$ and (1).
* $U$ is the integral of $\prod_{i<k} ds_i/s_i$ over $[\rho,1]^{k-1}$, putting $s_k=u-\sum_{i<k}s_i$ and requiring $\lambda\le s_k\le1$ and (1), with $\lambda=1/(10(r+1))$.

Then
$$
 \boxed{\quad \frac{L H_r(x,y,z)}x\asymp_r
       B+\sum_{T,D,E,k} A_{T,D}(y)\, W_E\, (V+U).\quad}               \tag{2}
$$
The slice term $U$ allows for the absence of a prime above $z$. The volume term $V$ accounts for a nontrivial factor with all primes above $z$. Both are uniform even as $u$ approaches two. For $r=11$ see the [explicit transition](supporting/ford/transition.md).

## Factoring the count

Ford's estimates cited above supply $\gg_r B$ on the left of (2) throughout, using (1.7) when $r\ge2$. All errors below are in units $x/L$. Write $n=abc$ according as prime factors lie in $[2,y],(y,z],(z,\infty)$. We may set aside $\tau(a)>r$ at cost $O_r(B)$ by [the transfer estimate](supporting/ford/largea.md). We have $a\le y^{r+1}$ by successive partial products, and $\Omega(b)\le r$ after dropping any integer with a prime power $p^m>z$, $m\ge2$, at cost $O(Lz^{-1/4})$ as in [the counterexample](p11a-eleven-divisors.md). In fact each successive power in $b$ then supplies a divisor. Now $b=1$ is impossible since $\tau(a)-D_y(a)<r$, where $D_y(a)$ counts divisors at most $y$.

Write $b=d p_1\cdots p_k$ with $d$ the powerful part (each exponent at least two), exponents $E$, and $p_i$ distinct singleton primes. We can drop $d>z^{1/20}$ at cost $O(Lz^{-1/60})$ by summing $1/d$ over powerful integers, using convergence of the sum of $d^{-2/3}$ over them. For the other $d$ set
$$
                   w=5(r+2)Y+2\log d+5\log L .
$$
Then $w/L\le0.16$ for large $y$. The reciprocal weight for $d$ is $\ll_r W_E$, also with a factor $1+\log d/Y$ inserted, by the prime number theorem and dyadic summation. Restricting its primes to $(y,2y]$ still gives $\gg_r W_E$ by the same theorem and then $d\le z^{1/20}$. The case $k=0$ requires $d>1$. It costs $O_r(1)$ since $ad<x$, in fact $ad<z$, the reciprocal weight of $a$ is at most $O(Y)$, and the number of $c>1$ is $O(x/(adL))$ by the rough-number bound below. A possible $c=1$ also fits this estimate since $x/(ad)>z$.

Write $s_i=\log p_i/L$. Away from a band
$$
             \left|\sum_{i\in I}s_i-1\right|\le w/L               \tag{3}
$$
for some nonempty subset $I$, every subset product below $z$ can be multiplied by all divisors of $ad$ while remaining below $z$. Since the divisors at most $y$ are exactly those of $a$ up to $y$, this gives (1) with $T=\tau(a), D=D_y(a)$.

## Exceptional smooth factors

Call a pair $(T,D)$ regular if either $2^{v+1}\nmid T$ or $2^{v+1}\nmid D$. For such a pair $A_{T,D}(y)\ll_r(\log Y)^v$, by the number of singleton primes if $2^{v+1}\nmid T$, and otherwise by [the mass estimate](supporting/ford/mass.md). Only regular pairs occur in (1). We first show that the actual count from irregular pairs costs $O_r(B)$.

We may discard $n\le x/L^2$. If $a$ has at most $v$ singleton primes its reciprocal weight is $O_r((\log Y)^v)$ but in an irregular pair it could still occur through higher powers. In this case (1) is impossible so (3) is necessary. For more singleton primes let $q$ be the product of the first $v+1$ in increasing order and $p$ the largest of these. Since $D$ is a multiple of $2^{v+1}$ and $r$ is not, the number of divisors of $ab$ at most $z$ is not a multiple of $2^{v+1}$. Thus there is a divisor $F$ of $ab/q$ with $z/q<F\le z$, by grouping divisors by their part outside $q$.

Here are the counting bounds for these bands. For (3) use $F=\prod_{i\in I}p_i$. In either case $F$ and $n/F$ each contain a singleton prime above $z^\lambda$ from $b$, except that $n/F$ can instead contain $c>1$. Indeed the logarithms to base $z$ of both factors are at least $0.8$, $ad\le z^{0.07}$, and there are at most $r$ singleton primes in $b$. With $a,d$ fixed, count $c>1$ last if present, or a singleton prime from the complement last otherwise. This costs $O_r(x/(mL))$ where $m$ is the product of all remaining factors, by the prime number theorem or the rough-number bound. Sum reciprocals for a large singleton prime in $F$ with all its other factors fixed. There are boundedly many divisor patterns and this costs $O_r(w/L)$ for (3), or $O_r((\log p)/L)$ in the $q$ case, by Mertens' estimate with error term. All other singleton positions of $b$ cost $O_r((1+K)^r)$ together.

In the $q$ case the sum over $a$ of $(\log p)/a$ is $\ll_r Y(\log Y)^v$. Indeed in the band $2^{-j-1}<(\log p)/Y\le2^{-j}$ the reciprocal mass for $p$ is bounded, the preceding $v$ primes cost $O_r((\log Y)^v)$ and the following ones cost $O_r((1+j)^r)$. Sum with the factor $2^{-j}Y$ since higher powers have bounded mass. In the other case use the given weight bound for $a$ and sum $w/d$ over $d$, obtaining $O_r(Y+\log L)$. Thus both costs are
$$
 \ll_r (\log Y)^v (1+K)^r (Y+\log L)/L\ll_r B,
$$
since $Y/L=e^{-K}$ and $\log L=K+\log Y$. The same estimate for (3) applies to all regular pairs.

## Comparing regular contributions with integrals

For $X>z$ there are $\ll X/L$ integers $1<c\le X$ with all prime factors above $z$, and $\gg X/L$ if $X\ge2z$. This is [Ford's Lemma 2.3](https://arxiv.org/pdf/math/0401223#page=15) with interval length $X$, subtracting one.

Fix regular $a,d$. Partition the interval $(Y,L]$ into intervals of lengths between one and two, using the same partition for all singleton primes. In any product box of such intervals the reciprocal mass of the prime tuples is comparable to the integral of $\prod ds_i/s_i$ in the scaled box. This follows by the prime number theorem, even requiring distinct primes avoiding $d$, since we exclude only boundedly many primes per position. Labeling positions costs bounded multiplicity.

In both comparisons we allow an additive error, in units $x/L$, of
$$
                   O_r\left(\frac{(1+K)^r w}{adL}\right)           \tag{4}
$$
per $a,d$. Its sum is $O_r(B)$ by the regular weight bound. For the ordinary coordinates of either integral the mass of boxes touching a band of width $O_r(w/L)$ around any subset sum equal to a specified number at least $1/2$ is $O_r((1+K)^r w/L)$. Indeed enlarge the band by the box diameter in sum coordinates, at most $2r/L$. If this width is at least $1/4$ use the full mass. Otherwise some involved coordinate is at least $1/(4r)$ and can be integrated last. This also covers any fixed bounded number of such bands. If $w/L\ge\lambda/4$ the full mass is already covered by (4).

For $c>1$ take all $k$ positions as ordinary coordinates. The count divided by $x/L$ is bounded above by a constant times the reciprocal mass divided by $ad$ when $\sum s_i\le u-1$, and below by a positive constant times that same weight when $\sum s_i\le u-1-w/L$, subject to the divisor test. This follows by taking $X=x/(ad\prod p_i)$ in the rough-number bound. Off boxes touching (3) or the band of width $w/L$ around $u-1$ for the total, all tests are exactly those in $V$ throughout each box. The remaining boxes cost (4) on either side. Thus the comparison is with $V/(ad)$.

For $c=1$ restrict the upper count to $n>x/L^2$ as before. There must be a singleton prime exceeding $z^{2\lambda}$ by size. Label one such prime last, and use the first $k-1$ as ordinary coordinates. Put
$$
        P_*=\frac{x}{ad\prod_{i<k}p_i},\qquad
        s_k^*=u-\sum_{i<k}s_i .
$$
The final prime lies in $(P_*/L^2,P_*]$ so its scaled logarithm differs from $s_k^*$ by at most $w/L$. Count it by $O_r(P_*/L)$ by the prime number theorem. For the lower count use primes in $(P_*/2,P_*]$ when $w/L<\lambda/4$ and $\lambda\le s_k^*\le1$. They have scaled logarithm at least $3\lambda/4>\rho$ and at most one, giving $\gg_r P_*/L$ choices even excluding the bounded list of already used primes. The labeling cost is bounded also for this construction.

The bands around $s_k^*=1,\lambda$ become bands around ordinary sums $u-1,u-\lambda$. A subset containing the last coordinate sums to $u$ minus an ordinary subset sum, so its band around one also comes from an ordinary sum near $u-1$. These targets are all at least one. Discard boxes meeting any of these bands or an ordinary subset band around one, using width $2w/L$. Their cost for either comparison is (4) by the final-prime upper bound and the box estimate. On the other boxes the last coordinate and every subset test agree with those of $U$, since the displacement by $w/L$ still leaves room for all divisors of $ad$. For $w/L\ge\lambda/4$ the trivial upper bound using the large final prime and the full integral both fit in (4). This proves the comparison with $U/(ad)$.

Summing the upper estimates over all retained $a,d$, and for the lower estimates over $a$ and the restricted choices of $d$ with primes in $(y,2y]$, gives (2). In the lower direction we only construct actual examples and need no exclusions on $c$ beyond roughness. The independent lower bound by a constant times $B$ absorbs the additive errors, since the integral sum is bounded by a constant times the normalized count plus $O_r(B)$. This completes the proof.

The [evaluation rules](supporting/ford/fixed.md) eliminate all integrals. At fixed powers $x=z^u$ the answer reduces to two lists of monomials, one for $u=2$ and one common to every fixed $u>2$. The final section there gives a bounded calculation uniform in $u$ as well.

## Prior work and what is new

* The problem and the range are Ford's (open problem (ii) of §1.6 and the Remarks at the end of §5 of the Annals paper cited above). The proof uses as black boxes Ford's Theorem 1 ($H(x,y,z)\asymp x$ for $z\ge y^2$), Theorem 4 (the case $r=1$), Theorem 5, (1.6) (the range $10y\le z\le y^C$, here with $C=100(r+2)$ and $C=10(r+2)$) and (1.7) (the lower bound $\gg_r xB/L$), and Lemma 2.3 (rough numbers in intervals). The [transfer estimate](supporting/ford/largea.md) also uses the prime number theorem in intervals $(T-T^{3/4},T]$ (Ingham's exponent suffices). The remaining estimates are the prime number theorem and Mertens' estimates.
* R. de la Bretèche, *Entiers ayant exactement $r$ diviseurs dans un intervalle donné*, in *Anatomy of integers*, CRM Proc. Lecture Notes 46 (2008), 19–45 ([doi:10.1090/crmp/046/02](https://doi.org/10.1090/crmp/046/02), [Zbl 1186.11058](https://zbmath.org/?q=an:1186.11058)) studies the same function. As reported in the zbMATH review (the full text was not consulted), he proves $H_r(x,y,z)\asymp_r x\,\mathfrak S_r(y,z)/\log z$ with $\mathfrak S_r=\sum_{r=sv-u}\sigma_{u,v}(y)(\log\log z-\log\log y)^{v_2(s)}$, where $\sigma_{u,v}(y)$ is $A_{v,u}(y)$ in the notation here; the upper bound needs $z\ge y^{2r+4}$ and $x\ge y^{r+1}z^{\max(1,r-1)}\log z$, the lower bound $z\ge y^{8r+9}$ and $x\ge z^{\max(2,r-1)}$. His terms with $s\ge2$ are those of the fixed-power rule for $u>2$ in the [evaluation rules](supporting/ford/fixed.md). Combined with Ford's Theorems 4–5 this already gives the order at every fixed $x=z^a$ with $a>\max(2,r-1)$ (see the [priority note](supporting/ford/PRIORITY.md)).
* **What this note adds:** a single two-sided order, with constants depending only on $r$, throughout $y^{10}\le z\le\sqrt x$, uniformly in $u=\log x/\log z\ge2$. This includes the range $z^2\le x<y^{r+1}z^{r-1}\log z$ not covered by the bounds above for $r\ge3$, and the uniform behaviour as $u\downarrow2$. The order is expressed through bounded-dimensional integrals; the [evaluation rules](supporting/ford/fixed.md) turn them into finite lists of monomials.

**Reproducibility.** The proof uses no computation and none is bundled.
