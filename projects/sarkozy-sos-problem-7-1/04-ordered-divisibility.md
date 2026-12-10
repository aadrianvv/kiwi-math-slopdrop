# Necessary conditions and the prime-carry divisor

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3b.md)

*Conventions (added in the verification campaign).* The question is [Sárközy–Sós (1997), Problem 7.1, p. 145](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=17). Coefficient lists are indexed, so repeated coefficients occupy different slots. $`R_A(n)=\#\{(a_1,\ldots,a_\ell)\in A^\ell:\sum_ik_ia_i=n\}`$ counts **ordered** tuples with repetition allowed, and $`A\subseteq\mathbb Z_{>0}`$ is infinite. $`v_p`$ is the $`p`$-adic valuation and $`m_k`$ the number of slots carrying the coefficient value $`k`$. The three conditions below are necessary only. The divisibility in (3) holds prime by prime: for **every** set $`A`$ and every target $`n`$ with $`p\nmid n`$ and $`R_A(n)<\infty`$, the $`p`$-part of $`C_0`$ divides $`R_A(n)`$. The proof below uses eventual constancy only to pick such an $`n`$.

Fix an indexed integer coefficient list with at least one positive coefficient. Write $`R_A(n)`$ for its ordered representation count by an infinite set $`A\subseteq\mathbb Z_{>0}`$. If $`R_A(n)=c`$ is finite and positive for every sufficiently large $`n`$, then:

1. The gcd of the coefficients is one.
2. There is no nonempty zero-sum sublist leaving a positive coefficient outside it. In particular a zero coefficient is excluded.
3. With $`m_k`$ the multiplicity of the nonzero coefficient $`k`$, one has

```math
C_0\mid c,\qquad
C_0=\prod_p p^{\min_{k:\,m_k>0,\ p\nmid k}v_p(m_k)} .
```

   The minimum is over a nonempty set by (1).

The first assertion follows from the represented targets being multiples of the gcd. For the second, fix the values outside the zero-sum sublist except in one positive slot, and let that value tend to infinity through $`A`$. At each resulting target, use the same freely varying element of $`A`$ throughout the zero-sum sublist. This gives infinitely many tuples at arbitrarily large targets.

For the third assertion, fix a prime $`p`$ and a sufficiently large $`n`$ not divisible by $`p`$. Divide the finite set of representing tuples into orbits by permuting the slots of each particular coefficient $`k`$. An orbit is specified by the multiplicities $`m_{k,u}`$ of each value $`u\in A`$ among those slots. Its size is

```math
\prod_k\binom{m_k}{(m_{k,u})_u}.
```

The equation $`n=\sum_{k,u}ku\,m_{k,u}`$ ensures there is a pair $`(k,u)`$ with $`p\nmid k`$ and $`p\nmid m_{k,u}`$. For that pair, peeling off one occurrence gives

```math
m_{k,u}\binom{m_k}{(m_{k,v})_v}
=m_k\binom{m_k-1}{(m_{k,v}-\mathbf 1_{v=u})_v}.
```

As $`m_{k,u}`$ is a $`p`$-unit, the orbit size is divisible by $`p^{v_p(m_k)}`$, hence by the $`p`$-part of $`C_0`$. Summing the orbits proves that this part divides $`c`$; do this for each prime. The product is finite since primes outside the factors of the multiplicities contribute exponent zero.

This is a necessary arithmetic condition, not an existence proof. In particular the opposite repeated-pair quartic can require stronger constraints than this divisor.

## Prior work and what is new (verification campaign)

Items (1) and (2) are elementary and folklore. Item (3) generalizes the classical symmetry/parity observation for $`a+a'`$: the ordered count is even at odd targets, which is the case $`(1,1)`$, $`p=2`$ (recalled in [Rué–Spiegel 2020, §1](https://arxiv.org/abs/1802.07597)). It is distinct from the analytic impossibility theorem of [Rué (2013), Theorem 1](https://doi.org/10.1016/j.ejc.2013.05.017) for positive lists whose multiplicities share a common factor. For positive admissible lists (distinct weights) $`C_0=1$. For zero-total lists $`C_0`$ is sharp for large constants, by the [zero-total theorem](01-ordered-total-zero.md). No earlier statement of the divisor $`C_0`$ in this generality was located.

## Reproducibility (verification campaign)

No computation is used. `python3 checks/p3b_zero_total_check.py` (SANITY-ONLY, Part 2; see [`checks/REPLAY-P3b.md`](checks/REPLAY-P3b.md)) tests $`p^{E_p}\mid R_A(n)`$ for $`p\nmid n`$ on random finite sets for seven lists.
