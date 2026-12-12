> **ID:** `Wave 60.8` · **Category:** Partial Theorem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2020
> **Target / Source:** [MathOverflow 372973](https://mathoverflow.net/q/372973)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Bowles (Oct–Nov 2026) for m log m - 2m log log m + O(m); retained contribution is removing the log-log loss and proving the typical-word lower bound.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-60-8.md)

---

# Stronger obstructions for divisor-word witnesses

**Original source:** Ilkka Törmä, [MathOverflow 372973 (September 2020)](https://mathoverflow.net/q/372973). The source asks for the growth of the maximum $`M(m)`$ and mean $`A(m)`$ of the smallest positive witnesses $`N(w)`$ over length-$`m`$ binary words under the divisibility indicator. Precisely (source conventions): for $`n\ge1`$ let $`d_n(x)=1`$ if $`x\mid n`$ and $`0`$ otherwise ($`x\ge1`$); a word $`w\in\{0,1\}^m`$ occurs in $`d_n`$ if $`d_n(k+i)=w(i)`$ for all $`0\le i<m`$ and some $`k\ge1`$; $`N(w)`$ is the least such $`n`$, $`M(m)=\max_{|w|=m}N(w)`$ and $`A(m)=2^{-m}\sum_{|w|=m}N(w)`$. Logarithms are natural. This is a substantial partial, not either exact growth rate. We obtain

```math
\begin{aligned}
\liminf_{m\to\infty}\frac{\log M(m)-m\log m}{m}&\ge 1-2\log 2,\\
\liminf_{m\to\infty}\frac{\log A(m)-m\log m}{m}&\ge 1-3\log 2 .
\end{aligned}
```

These improve the known respective lower bounds by $`2m\log\log m-O(m)`$. In addition, for a uniformly random binary word, with probability tending to one,

```math
\log N(w)\ge \tfrac12 m\log m-m\log\log m-O(m).
```

The upper bound $`\log M(m)\le(1+o(1))m(\log m)^2/\log\log m`$ from Bowles's 2026 note (see below) is unchanged.

## Preliminary divisibility facts

For a shift $`k`$ let $`I`$ be the set of one positions and $`D=\mathrm{lcm}\{k+i:i\in I\}`$. A word is realizable at this shift if and only if no zero position has its value dividing $`D`$. Indeed every witness is a multiple of $`D`$, while $`D`$ itself suffices in the absence of an obstruction.

Write $`L=\mathrm{lcm}(1,\ldots,m-1)`$. Conversely, any witness is bounded below by

```math
D\ \ge\  \frac{\prod_{i\in I}(k+i)}{(m-1)!},
\qquad
D\ \ge\ \prod_{i\in I}\frac{k+i}{\gcd(k+i,L)}. \qquad (1)
```

For the first inequality compare prime-power incidences: after subtracting one for the maximum exponent at each level, at most $`\lfloor(m-1)/p^a\rfloor`$ excess incidences remain. For the second, any power above the exponent in $`L`$ occurs at at most one position in the window, so the residual factors in the product are pairwise coprime and divide the indicated LCM.

## A dense word forbidding every shift below nearly $`m^2/4`$

Choose zero positions independently with probability $`\varepsilon=m^{-3/4}`$; all other positions are ones. With probability $`1-o(1)`$ the following two facts hold:

1. There are at most $`\sqrt m`$ zeros by Markov's inequality. For every prime power $`q\le m/3`$, every residue class modulo $`q`$ in the set of $`m`$ positions contains a one. Indeed each has at least three positions, there are at most $`m^2`$ classes in total, and the union-bound failure probability is at most $`m^2\varepsilon^3=o(1)`$. This condition works simultaneously for *all* shifts.
2. Fix $`0<\eta<1/3`$, put $`y=m/2`$, $`u=(1-\eta)y`$, and consider any window with $`k+m\le u^2`$. It contains $`\Omega_\eta(m/\log m)`$ distinct numbers divisible by a prime in $`(u,y]`$. In fact every such prime has at least two multiples in the window, and each number has at most one such prime divisor because it is at most $`u^2`$. The prime range has $`\Omega_\eta(m/\log m)`$ primes by the prime number theorem. Each candidate is a product of its indicated prime and a positive cofactor less than $`u`$; hence all of its prime-power divisors are at most $`y`$.

For each candidate position $`i`$ at a fixed shift $`k`$, and each of its maximal prime-power divisors $`q\in(m/3,y]`$, preselect a distinct-from-$`i`$ partner position divisible by the same $`q`$. Such a partner always exists since $`q\le m/2`$. There are at most two such large $`q`$'s per candidate: distinct members of this range with different primes are coprime and three would have product exceeding all numbers in the window for large $`m`$; two powers of the same prime cannot lie in this range. Require $`i`$ to be a zero and all those partner positions to be ones. This event has probability at least $`\varepsilon(1-\varepsilon)^2`$.

For fixed $`k`$, the event supports have size at most three. A position belongs to at most five supports, counting its own possible event plus at most two others for each of its at most two large prime-power divisors; each such divisor has at most three multiples in the window. Greedily choose a disjoint-support subfamily of size $`\Omega_\eta(m/\log m)`$. The selected events are independent, and the probability that none occurs is at most $`\exp(-\Omega_\eta(m^{1/4}/\log m))`$. A union bound over the $`O(m^2)`$ shifts proves that every such shift has a zero candidate with the prescribed one partners. Its small maximal prime powers are covered by fact 1, and its large ones by the partners. Hence this zero value divides the LCM of the ones, ruling out all the shifts simultaneously.

For a word with all these properties, any realization has $`k>u^2-m`$ and at least $`m-\sqrt m`$ ones. The first bound in (1) and Stirling's formula give, for fixed $`\eta`$,

```math
\log N(w)\ge m\log m+[1-2\log 2+2\log(1-\eta)]m-o_\eta(m).
```

Taking the liminf and then decreasing $`\eta`$ to zero proves the first assertion. The mean is at least $`2^{-m}`$ times the maximum, proving the second.

## A typical-word lower bound

Now choose independent fair bits instead. Put $`y=m/(10\log m)`$ and $`u=y/2`$. Every residue class for every prime power $`q\le y`$ has at least $`\lfloor10\log m\rfloor`$ positions, so with probability $`1-o(1)`$ all these classes contain a one, by the same union bound. For each window $`k+m\le u^2`$, use the primes in $`(u,y]`$; they give $`\Omega(m/\log m)`$ distinct candidate positions because each prime has at least $`\lfloor m/y\rfloor`$ multiples and no two primes in that range can divide the same candidate. Their cofactors are less than $`u`$, so every candidate is necessarily a one at a valid shift. The probability a fixed window has no zero candidate is $`\exp(-\Omega(m/\log m))`$. Hence $`k\ge u^2-m`$ at every valid shift, with probability $`1-o(1)`$.

Also $`|I|=m/2+O(\sqrt m\log m)`$ with probability tending to one. For each $`k\le m^4`$, put $`a_i(k)=\log\gcd(k+i,L)`$. Deterministically

```math
\sum_i a_i(k)
\le \sum_{p^j\le m-1}(\lfloor(m-1)/p^j\rfloor+1)\log p
=\log((m-1)!)+\log L
\le m\log m+O(m),
```

using $`\log L=O(m)`$ (Chebyshev suffices). These weights are uniformly $`O(\log m)`$ over the shifts considered. Hoeffding's inequality gives failure probability $`\exp(-\Omega(m/\log^2m))`$ for the selected sum exceeding half the full sum by $`m`$. A union bound makes this valid for all $`k\le m^4`$. The second inequality of (1) then proves
$`\log N(w)\ge \frac12m\log m-m\log\log m-O(m)`$ for these shifts, because $`\log(u^2-m)=2\log m-2\log\log m-O(1)`$. For $`k>m^4`$, use the first inequality of (1), which gives a stronger bound from the same size estimate on $`I`$.

## Prior work and what is new

The MathOverflow question has no answers (checked 2026-12-11); Törmä proves there $`\log M(m)=O(m^2\log m)`$ and $`M(m)\ge\binom{2m}{m}/2`$. [Bowles's October 2026 note](https://sulayman-bowles.dev/research/mathematics/divisibility-patterns-and-the-size-of-a-witness) and its PDF ["Lower bounds and position dependence in binary divisibility patterns" (19 Oct 2026)](https://sulayman-bowles.dev/research/math-2026-10-19/harder/Divisor_Word_Growth.pdf), Thm. 1, give the previous lower bounds $`\log M(m)\ge m\log m-2m\log\log m+(2\log2-1)m+o(m)`$ and $`\log A(m)\ge m\log m-2m\log\log m+(\log2-1)m+o(m)`$ (from the words $`0^p1^r`$), the upper bound credited above (Rankin's method), and the exact exponential rate for single-zero words $`1^a01^b`$. The first inequality in (1) is Bowles's Lemma 3, a variant of the consecutive-integer lcm bound of B. Farhi, *C. R. Math. Acad. Sci. Paris* 341 (2005) 469–474, Thm. 2.3, cited in the question. At [Left to Solve](https://lefttosolve.com/p/mo-372973) a Lean proof of the exact small values $`M(1),\dots,M(6)=1,3,20,168,660,3960`$ was accepted on 2026-12-05 (statement review pending); it contains no asymptotic statement. The new ingredient is the locally disjoint family of sparse zero obstructions across every polynomially bounded shift. Targeted searches and prior-wave checks did not locate the improved lower bounds or the typical-word estimate. No new upper bound is claimed. What this writeup adds: removal of the $`2m\log\log m`$ loss (lower bounds $`m\log m-O(m)`$ for both $`M`$ and $`A`$) and the typical-word lower bound. The proof is purely analytic; no computation is used (computation role: **NONE**).
