# The dense range and the upper quantile of the number of prime factors

Put $L=\log n$, $J=\log L$, $t=k-\pi(n)$. Let $r$ be the $t$th largest value, **with multiplicity**, of $\omega(a)$ for $1\le a\le n$, where $\omega$ counts distinct prime factors. For every fixed $C>0$, whenever $n/L^C\le t\le(1-\eta)n$ with fixed $\eta>0$, we obtain
$$
 r-1\le f(k,n)\le r+1+\lceil\log_2(4r)\rceil .
$$
Thus the error is $O(\log\log\log n)$, even when the excess is much smaller than the prime count. The proof uses repeated Cauchy–Schwarz on the large prime factors.

## Size and spacing of the quantiles

We have $J/2\le r\le C'J$ for a fixed $C'$ by normal order and $\sum_{a\le n}2^{\omega(a)}\ll nL$. For $m=r\pm1$ there are at least $n/L^D$ integers with exactly $m$ distinct prime factors for some fixed $D>C$. Indeed choose $m-1$ distinct primes in $[J^3,n^{1/(4m)}]$ and let $u$ be their product. Mertens' estimate gives reciprocal sum at least $J/2$ even after excluding $m$ primes. Complete by one prime in $(n/(2u),n/u]$ in $\gg n/(uL)$ ways by the prime number theorem. Summation gives the claim since $(J/2)^{m-1}/(m-1)!\ge e^{-O_C(J)}$.

Every number with at least $r-1$ factors has all primes at most $n/(r-2)!$, since the other factors have product at least $(r-2)!$. This bound is $o(n/L^D)$. Let $N$ count the primes up to that cutoff. There are at least $t+n/L^D$ numbers with $\omega\ge r-1$, so choose $t+N$ of them and add the singleton primes beyond the cutoff. Any family of positive excess must contain a nonsingleton, proving the lower bound.

## A box of choices

Write $d=\lceil\log_2(4r)\rceil$, $R=r+1+d$. In any input of size $k$ discard numbers with $\omega>r+1$. There are at most $t-n/L^D$ of these by the quantile spacing above. Call primes exceeding $X=\exp(J^4)$ large. Discard multiples of squares of large primes at cost $O(n/X)$. Let $\Omega_X$ count small prime factors with multiplicity. Discard numbers with at least $\lceil J/100\rceil$ **distinct** small prime factors and numbers with $\Omega_X>J^2$. The total discarded in these two steps is $o(n/L^D)$, by the bounds
$$
 n\frac{(O(\log J))^s}{s!},\qquad
 n(3/2)^{-J^2}\prod_{p\le X}(1-3/(2p))^{-1}
$$
respectively, where $s=\lceil J/100\rceil$. Use a union bound over squarefree divisors for the first, and expand $(3/2)^{\Omega_X}$ as a sum over divisors for the second. The Euler product is polynomial in $J$ by Mertens' estimate.

Suppose first that at least $n/(4L^D)$ remaining integers have two or more distinct large primes. Choose $h$ to be the smaller of $d$ and their number of large primes, restricting to a common $h$ by pigeonholing. Record the $h$ largest distinct primes in decreasing order, each in a dyadic interval $[P_i,2P_i)$, and the remaining cofactor after dividing by their product once. There are at most $(O(L))^h$ choices of intervals. For fixed intervals there are at most $n/\prod P_i$ choices of cofactor. Thus some fixed cofactor and intervals give a set of tuples of density
$$
 \delta\ge\exp(-O_D(J\log J))
$$
in the product of those intervals of **integers**. Here each $P_i\ge X/2$.

For $h=d$ sample two independent uniform entries in each coordinate. The probability that all $2^h$ tuples belong to the set is at least $\delta^{2^h}$. This follows by duplicating one coordinate at a time, conditioning on all others and using Jensen. The chance of a repeat within any coordinate is at most $2h/X$, negligible compared to this lower bound. We thus have $2^h>R$ distinct integers by unique factorization and the ordering of the chosen primes. The union of supports costs at most $r+1+h$, since replacing one choice per coordinate introduces at most $h$ additional primes.

For $2\le h<d$, all large primes have been recorded. Thus the cofactor has fewer than $J/100$ primes. Fix all but two coordinates, preserving density at least $\delta$. Sample $s'=\lceil\sqrt{R+1}\rceil$ entries independently in each of the two, obtaining a full box with probability at least $\delta^{(s')^2}$ by the same Jensen argument with power $s'$. The repeat probability is $O((s')^2/X)$, again negligible. These $(s')^2$ integers cost at most $J/100+d+2s'<R$ primes.

## One large prime

Discard squares of large primes throughout. Numbers with no large prime left are at most $X^{J^2}=n^{o(1)}$ in value. If the preceding many-prime case does not apply, at least $\pi(n)+n/(2L^D)$ remaining numbers have exactly one large prime. Pair them disjointly at that prime. There are at least $n/(4L^D)$ pairs, with only $n^{o(1)}$ possible pairs of cofactors. Some fixed pair therefore occurs with more than $R$ different large primes. Use $\lfloor R/2\rfloor+1$ such primes, getting more than $R$ integers with support size at most $\lfloor R/2\rfloor+1+2\lceil J/100\rceil<R$. In all cases pad the prime set to exactly $R$.

## Explicit form

Under the standing assumption $t\le(1-\eta)n$, if $\log(n/t)/J\to c\ge0$, then $f(k,n)\sim aJ$ where $a\ge1$ solves $a\log a-a+1=c$. Indeed for fixed $z>1$, the moment sum $\sum_{m\le n}z^{\omega(m)}\le n\prod_{p\le n}(1+(z-1)/p)$ bounds the upper tail at $zJ$ by $n\exp(-(z\log z-z+1)J+O_z(1))$. For the reverse estimate take $m=\lceil zJ\rceil$ in the prime construction above, using reciprocal sum $J-o(J)$ and Stirling's formula. For $c=0$ use also normal order.

The [upper endpoint argument](upper-end.md) goes all the way to $k/n\to1$ whenever the quantile diverges.
