> **ID:** `Wave 49.3` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/444770)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-49-3.md)

---

# Reverse-complement windows: parity correction and a sharp exponential count

**49.03, exact follow-up.** [Zhen Li's 2023 question](https://mathoverflow.net/questions/444770/number-of-binary-string) asks to count binary words with no overlapping length-$`k`$ windows that are reverse-complements. Existing comments give the transfer-matrix route and an answer gives coarse exponential estimates. We correct the parity conversion for **distinct** windows and prove a new candidate uniform logarithmic asymptotic, not credit for a standard exact transfer-matrix count.

## Statements

For distinct overlapping windows, every word qualifies for $`k=1,2`$. For $`k\ge3`$, put $`r=\lfloor k/2\rfloor+1`$. The desired count is exactly the number $`F_{2,2r}(n)`$ of binary words of length $`n`$ with no length-$`2r`$ palindrome. If coincident windows are allowed, instead take $`r=\lceil k/2\rceil`$ for $`k\ge2`$; $`k=1`$ is unaffected.

For an alphabet of size $`q\ge2`$, let $`F_{q,L}(n)`$ count length-$`n`$ words with no palindrome of length $`L`$, where $`L=2r`$ or $`2r+1`$, $`p=q^{-r}`$, and $`M=(n-L+1)_+`$. Uniformly over $`n,q,r`$ with $`2Lp\le1/8`$,

```math
\left|\log\bigl(F_{q,L}(n)/q^n\bigr)+Mp\right|\le 8MLp^2 .
```

An entirely analogous simultaneous exclusion at lengths $`2r`$ and $`2r+1`$ has $`M=(n-2r+1)_++(n-2r)_+`$ and bound $`16M(2r+1)p^2`$, provided $`4(2r+1)p\le1/8`$. In particular, the logarithmic growth of $`F_{q,L}`$ is $`\log q-q^{-r}+O(rq^{-2r})`$; this rate exists by submultiplicativity. If $`Mq^{-r}\to\lambda`$ while $`r\to\infty`$, the avoidance probability tends to $`e^{-\lambda}`$. The error bound in the logarithm continues to apply when avoidance is exponentially rare, not just for bounded $`Mq^{-r}`$.

## Reduction for binary windows

Overlapping windows starting at $`i`$ and $`i+d`$ with $`0\le d<k`$ are reverse-complements exactly when their union is an antipalindrome, meaning reflection negates every bit. Its length is $`k+d`$; if odd, the central bit would negate itself. The smallest admissible length with $`d>0`$ is $`2\lfloor k/2\rfloor+2`$ for $`k\ge3`$. Any longer even antipalindrome contains one of that length in its center; every one of that smallest length is itself the union of an offending pair. With $`d=0`$ allowed, the argument gives $`2\lceil k/2\rceil`$ for $`k\ge2`$. In an even segment the reflected coordinates have opposite parity, so flipping all even positions turns antipalindromes into palindromes. This is a bijection on length-$`n`$ words.

An exact count under either convention uses the standard length-$`(2r-1)`$ suffix transfer matrix: start with each suffix once, and append one bit per transition unless the resulting $`2r`$ symbols are palindromic. If $`n<2r-1`$ there is nothing to exclude. This is equivalent to the original thread's transfer-matrix suggestion after choosing the correct forbidden length.

## Reflection independence and the uniform exponent

Occurrence at an interval of length $`2r`$ or $`2r+1`$ requires $`r`$ equalities $`X_s=X_t`$ along a matching of reflected pairs, with probability $`p`$ for independent uniform symbols. For two distinct centers the two matchings are edge-disjoint. Any cycle in their union would use alternating colors, but two distinct reflections compose to a nonzero translation of the integer line; iterating it cannot close a cycle. Thus the union is a forest with $`2r`$ edges, each component independently requiring all its symbols equal. The joint occurrence probability is $`p^2`$. This handles overlapping intervals too. In the case of two consecutive lengths the centers differ in type (vertex or gap), so there are no repeated centers between lengths.

Here is a self-contained logarithmic estimate for equal-probability events $`A_i`$ supported on independent coordinates. Each support intersects at most $`D`$ others ($`D\ge1`$), and every intersecting pair has joint probability at most $`p^2`$. Assume $`Dp\le1/8`$. Set $`t=Dp,\ x=p(1+2t)`$. Bernoulli's inequality yields

```math
x(1-x)^D\ge x(1-Dx)
=p\{1+t(1-4t-4t^2)\}\ge p.
```

Write $`B_S=\cap_{j\in S}\overline A_j`$. For any $`i\notin S`$, $`\Pr(A_i\mid B_S)\le x`$, by induction on $`|S|`$. Split $`S=F\cup N`$ into those with disjoint support from $`A_i`$ and its neighbors. The numerator conditional on $`B_F`$ is at most $`p`$ by independence, while $`\Pr(B_N\mid B_F)\ge(1-x)^{|N|}`$ by chaining the inductive bounds (when $`N`$ is empty independence suffices). Along the induction this also proves positivity of every conditioning event.

In the opposite direction,

```math
\Pr(A_i\mid B_S)\ge p-\sum_{j\in N}\Pr(A_i\cap A_j\mid B_F).
```

Indeed, condition on $`B_F`$, subtract bad neighbors by the union bound, and divide by $`\Pr(B_N\mid B_F)\le1`$ before the subtraction or use the trivial zero bound if the right-hand side is negative. Split $`F`$ again into supports disjoint from both $`A_i,A_j`$ and supports intersecting that of $`A_j`$, at most $`D`$ of the latter. Independence and the just-proved chain bound give $`\Pr(A_i\cap A_j\mid B_F)\le p^2(1-x)^{-D}\le2p^2`$. Consequently every conditional probability $`h`$ is within $`2Dp^2`$ of $`p`$. Since $`0\le h\le1.25p\le 5/32`$, the Taylor series gives $`|\log(1-h)+h|\le2p^2`$. Chaining all $`M`$ complements yields an error at most $`4MDp^2`$. A length-$`L`$ interval meets fewer than $`2L`$ other length-$`L`$ intervals. For two lengths bounded by $`2r+1`$, the total neighbors per interval are bounded by $`4(2r+1)`$. These give the stated estimates.

## Scope and precedent

The original thread's comment as written gives the smaller forbidden length also for even $`k`$, which is correct only when coincident windows are included. Its exact-count approach and reduction via alternate flips are credited, along with standard local-lemma conditioning and dependence-graph ideas; our claim is the specific uniform asymptotic and parity clarification. [Rubinchik–Shur](https://arxiv.org/abs/1505.08043), §§4–5, analyzes individual forbidden words in a calculation about expected distinct palindromes, not simultaneous exclusion of every palindrome at a length. Prior Poisson approximations for rare reflection events exist; the main advance here is the logarithmic error uniform in $`n`$, not the qualitative Poisson regime. Searches using the forum ID and reflection/avoidance terminology found no matching signed-off proof of that exact bound, not a proof of novelty. No claim to a new transfer-matrix method.

## Prior work and what is new (verification campaign)

Source: MathOverflow [444770](https://mathoverflow.net/q/444770) (Zhen Li, April 2023). In the comments, Claude Chaunier reduces the problem to avoiding factors $`u\overline u`$ with $`|u|=\ell`$ for $`k\in\{2\ell-1,2\ell\}`$ and M. Alekseyev proposes the De Bruijn-graph transfer matrix; the only answer (user "1001") converts self-reverse-complement factors into palindromes by flipping alternate letters, takes forbidden length $`2\lceil k/2\rceil`$, and proves $`f_\ell(n)=2^{n(1-2^{-\ell+o(\ell)})+O(2^\ell)}`$. All of this is credited above. For distinct windows and even $`k`$ the forbidden length is $`k+2`$, not $`k`$ (the thread's value is right when a window may be compared with itself); this was confirmed by brute force in the verification campaign. The two-sided conditional-probability estimate is the standard induction of the Lovász local lemma with a matching lower bound, in the spirit of L. Lu and L. A. Székely, [arXiv:0905.3983](https://arxiv.org/abs/0905.3983). What this writeup adds: the parity correction and the explicit uniform bound $`|\log(F_{q,L}(n)/q^n)+Mp|\le8MLp^2`$ (and its two-length version), which sharpens the answer's exponent $`1-2^{-\ell+o(\ell)}`$ to $`\log q-q^{-r}+O(rq^{-2r})`$. A search in December 2026 (arXiv, OEIS, Zenodo, the DNA secondary-structure-avoidance literature, which forbids non-overlapping reverse-complement pairs and is a different constraint) found no earlier statement of this bound.

**Reproducibility.** The proof uses no computation and none is bundled. The verification campaign checked the reduction by brute force for $`k\le7`$, $`n\le14`$ under both conventions, and evaluated $`\log(F_{q,L}(n)/q^n)`$ exactly by the transfer matrix for $`(q,L)\in\{(2,16),(2,17),(3,10),(3,11),(20,4),(20,5),(40,2),(40,3)\}`$ and the two-length cases $`(20;4,5)`$, $`(2;20,21)`$ up to $`n=3000`$: the error $`|\log(F/q^n)+Mp|`$ was between 0.8% and 3.2% of the stated bound in every case (see the review report).
