# Nonnegative coefficients on a coprime regime

Partial result toward [Hopkins, Conjecture 5.10](https://arxiv.org/abs/2006.01568).
Write s=m+n+1. The conjectured product F(q) has nonnegative integer coefficients whenever gcd(2s,2n+1)=gcd(s+1,n+1)=1.

Indeed, elementary cancellation of q-factorials gives

```math
F(q)=\frac{\left[{2s\atop 2n+1}\right]_q}{[2s]_q}
\cdot\frac{\left[{s+1\atop n+1}\right]_{q^2}}{[s+1]_{q^2}}.
```

If gcd(N,K)=1 and 0<K<N, then the Gaussian binomial divided by [N]_q is the usual rational q-Catalan polynomial. Here is the positivity argument. For every d>1 dividing N, neither K nor N−K is a multiple of d, so the cyclotomic valuation floor(N/d)−floor(K/d)−floor((N−K)/d) is 1. This proves polynomiality of the quotient. Its coefficient of index j is the sum of b_(j-lN)−b_(j-lN-1) over l≥0, where b_i are the Gaussian binomial coefficients (zero at negative indices). In the first half of the quotient's degree these differences are all nonnegative by the standard symmetric unimodality of the Gaussian binomial. The second half follows by reciprocity. Therefore both factors are nonnegative polynomials under the two coprimality hypotheses. The two factors need not be polynomials individually outside these hypotheses.

## Positivity when either parameter is one

F is symmetric in n,m by the Gaussian-binomial identity above. It suffices to set n=1 and write a=m+1≥2. Direct cancellation yields

```math
F(q)=\left[{a+1\atop 2}\right]_{q^2}\frac{1-q^{2a+1}}{1-q^3}.
```

If a is 1 mod 3 the last ratio is a geometric sum. Otherwise 3 divides a(a+1), so the Gaussian binomial in t=q² is divisible by [3]_t (use its numerator exponents a,a+1 and denominator exponents 1,2). The quotient by [3]_t is nonnegative by the same symmetric unimodality argument above. Transferring this factor to the other ratio leaves

```math
[3]_{q^2}\frac{1-q^{2a+1}}{1-q^3}
=(1-q+q^2)[2a+1]_q,
```

which has nonnegative coefficients by direct multiplication. Therefore positivity holds for n=1 or m=1. Together with the fixed-point results, this proves all of Hopkins's asserted identities and positivity on these two parameter lines, not for general n,m.
