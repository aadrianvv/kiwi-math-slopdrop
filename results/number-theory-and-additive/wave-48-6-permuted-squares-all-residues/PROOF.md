> **ID:** `Wave 48.6` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2018
> **Target / Source:** [MathOverflow 316699](https://mathoverflow.net/q/316699)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/check-square-dot-residues.py`](checks/check-square-dot-residues.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** [She–Luo, Theorem 1.1](https://arxiv.org/html/2606.18311v1) already proves the odd cyclic-ring theorem, including composite moduli and prime fields. This packet retains the bounded-swap alternative and the quantitative odd finite-field threshold beyond the [2018 large-field argument](https://mathoverflow.net/a/316799).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-48-6.md)

---

# Permuted square dot products: alternative ring proof and exact field threshold

**Alternative proof and finite-field completion for [Zhi-Wei Sun, MathOverflow 316699 (2018)](https://mathoverflow.net/questions/316699/permutations-of-squares-and-finite-fields).** The cyclic-ring statement below is already [She–Luo, Theorem 1.1](https://arxiv.org/html/2606.18311v1). For every odd $`m\ge11`$, putting $`n=(m-1)/2`$ gives

```math
\left\{\sum_{i=1}^{n}i^2\pi(i)^2\bmod m:\ \pi\in S_n\right\}=\mathbb Z/m.
```

This includes arbitrary composite $`m=2n+1`$, not just prime $`m`$. Unrestricted odd finite fields have a different exact threshold: for the set $`Q`$ of nonzero squares of an odd finite field $`\mathbb F_q`$, the sums $`\sum_{a\in Q} a\,\pi(a)`$ cover $`\mathbb F_q`$ if and only if $`q\ge11`$. Thus the field conjecture as literally stated is false at $`q=5,7`$, even though it holds at every larger admissible field order.

## An elementary operation

Transposing positions $`i,j`$ in the identity permutation decreases the dot product by $`(i^2-j^2)^2`$. Changes from several disjoint transpositions add. The modular argument realizes any desired change by three such terms for all but an explicit finite family of moduli.

## Odd rings: at most three squares, then transpositions

Every residue $`t`$ modulo every odd $`m`$ is a sum of three squares. Over $`\mathbb F_p`$ for each odd $`p`$, the set of squares including zero has $`(p+1)/2`$ elements. This set intersects its reflected translate about any target, so two squares already represent any $`t`$. If $`t\ne0`$, one of the first two coordinates is nonzero modulo $`p`$; if $`t=0`$, take the third coordinate $`1`$ and represent $`-1`$ with the other two. Thus in either case there is a nonsingular ternary representation modulo $`p`$. Lift it one power at a time by changing a coordinate not divisible by $`p`$ (the derivative is twice that coordinate), and combine the three coordinates over prime-power factors by CRT.

For any nonzero $`x\in\mathbb Z/m`$, write it as a difference of two squares using a unit $`u`$, by setting $`v=x/u`$ and

```math
a=(v+u)/2,\qquad b=(v-u)/2.
```

These elements satisfy $`a^2-b^2=x`$ and $`a\ne\pm b`$ since $`x\ne0`$ and $`u`$ is a unit. If neither is zero, their classes modulo sign have distinct representatives in $`\{1,\ldots,n\}`$. In finding the third transposition, at most four representatives have been used. For each such representative $`r`$, the equalities $`a=\pm r`$ and $`b=\pm r`$ each forbid roots of one monic quadratic equation in $`u`$ (multiply by $`u`$ and change the sign of the polynomial if needed). The conditions $`a=0`$ and $`b=0`$ add two more monic quadratics. Thus at most 18 quadratic root sets must be avoided. A zero value of $`x`$ may simply be omitted.

Write

```math
R(p^e)=
\begin{cases}
p^{e/2}& e\text{ even},\\
2p^{(e-1)/2}& e\text{ odd}.
\end{cases}
```

This bounds the number of roots of any monic quadratic modulo an odd prime power $`p^e`$, even if roots are not required to be units. Complete the square. A zero right-hand side has $`p^{\lfloor e/2\rfloor}`$ roots. A nonzero right-hand side can only have roots if its valuation is $`2s<e`$, in which case there are at most $`2p^s`$, by the unit simple-root bound and lifts. Taking both cases gives the displayed $`R(p^e)`$. By CRT set $`R(m)=\prod_{p^e\Vert m}R(p^e)`$. If $`\varphi(m)>18R(m)`$, the 18 forbidden sets cannot cover the units. Hence the at most three nonzero squares in the desired change can be matched to disjoint transpositions one after another. This proves the claim without any computation for all such $`m`$.

### Finite certificate

> **Reproducible replay:** Run `python checks/check-square-dot-residues.py` from this entry directory (bundled in [`checks/check-square-dot-residues.py`](checks/check-square-dot-residues.py)). Note: the literal MathOverflow field clause fails at $`q=5,7`$ (exact field threshold is $`q\ge 11`$), distinct from the uniform all-odd-ring claim for $`m\ge 11`$.

For completeness the remaining moduli are finite and small: $`\varphi(m)/R(m)`$ is the product of the ratios

```math
r(p^e)=\frac{(p-1)p^{e-1}}{R(p^e)}.
```

Each ratio is at least one, increases strictly with $`e`$, and $`r(p)=(p-1)/2`$. Therefore if the product is at most 18 then every prime is at most 37. Enumerate these primes, allowing no factor or each successive positive exponent while the partial product remains at most 18. There are exactly 78 odd integers including $`1,3,5,7,9`$; the remaining 73 range from 11 to 1323. The included replay computes this list using rational arithmetic and finds a witness permutation for each of the 17,815 residue requirements on that list. Each found witness is evaluated again by the original dot-product formula. All witnesses can be taken as at most three disjoint swaps except residue 4 at $`m=15`$, for which $`(1,2,4,5,7,3,6)`$ works in one-line notation. The search for positive finite certificates is deterministic with a fixed seed; it accepts only when every residue has an exactly verified witness. Thus it is not probabilistic evidence for the theorem. The analytic argument covers all moduli outside this finite list.

## Odd fields: exact threshold

For a fixed nonzero $`x\in\mathbb F_q`$, there are exactly $`q-1`$ pairs $`(u,v)`$ with $`u^2-v^2=x`$, by specifying $`u-v\ne0`$ and then $`u+v`$. Excluding $`u=0`$ or $`v=0`$ removes at most four pairs. Passing to square values leaves at least $`(q-5)/4`$ ordered pairs $`(a,b)\in Q^2`$ with $`a-b=x`$, since each has four root pairs. For $`q\ge23`$ there are at least five such pairs. Given a first transposition, at most four pairs for a specified second difference meet one of its two endpoints: each endpoint occurs at most once as first coordinate and once as second. Since two squares (zeros allowed) represent every field element, at most two disjoint transpositions now suffice, regardless of the initial dot product at the identity. For odd field orders from 11 through 22, all $`q`$ are prime and are covered by the cyclic-ring result, where the labelled square values are unique. At $`q=3,5,7`$ direct enumeration gives support sizes 1, 2, and 4 (the latter two are also ruled out by permutation counts); at $`q=9`$ the five-value counterexample in the source is reproduced in the replay. This exhausts the odd field orders.

## Prior work and what is new

- **Cyclic rings (the source's Question 1), known.** Y.-F. She and X.-Q. Luo, *Proof of a conjecture on permutations*, [arXiv:2606.18311v1](https://arxiv.org/abs/2606.18311) (16 June 2026), Theorem 1.1: for every $`n>4`$, $`\{\sum_k k^2\tau(k)^2\}`$ contains a complete residue system modulo $`2n+1`$ (Sun's Conjecture 11.8 in *New conjectures in number theory and combinatorics*, 2021). This is exactly the ring statement above, for all odd $`m\ge11`$, prime or composite. Their proof uses the involutions $`\tau_I=\prod_{i\in I}(i,n+1-i)`$ (or $`(i,n-i)`$), whose values are $`C-4(n+1)^2x`$ (or $`C-4n^2x`$) with $`x`$ a subset sum of squares, and their Lemma 2.1 ($`[129,\Sigma_n-129]\subseteq A(n)`$ for $`n\ge10`$). The cases $`5\le n\le20`$ are "verified by direct computation", with no code published. Since $`1^2,\dots,n^2`$ are the nonzero squares modulo a prime $`p=2n+1`$, Theorem 1.1 also gives the field statement for every prime $`q\ge11`$.
- **Fields, partly known since 2018.** In the [2018 thread](https://mathoverflow.net/questions/316699/permutations-of-squares-and-finite-fields), answer [316780](https://mathoverflow.net/a/316780) gives the transposition identity $`-(a-b)^2`$ and reduces prime $`q\equiv3\pmod4`$ to representing every element as $`(a-b)^2+(c-d)^2`$ with $`a,b,c,d\in Q`$ distinct. Answer [316799](https://mathoverflow.net/a/316799) proves coverage for $`q\equiv1\pmod4`$ when $`q`$ is "large", via two disjoint transpositions and the count $`\ge(q-1)/4`$ of square pairs with a given difference. The order-nine exception is in the question.
- **What this writeup adds.** (i) A second proof of She–Luo's Theorem 1.1. It uses at most three disjoint transpositions for every target, except residue 4 at $`m=15`$, through the three-squares/unit-parametrization argument and the root count $`R(m)`$. A replayable exact certificate covers the 73 moduli where that count is too weak; this list includes She–Luo's computational range $`11\le m\le41`$. (ii) The field statement for every odd $`q\ge23`$ with no congruence condition and an explicit bound. This is the 2018 two-transposition argument made uniform, with $`\ge(q-5)/4`$ nonzero pairs. Together with the prime cases $`11\le q\le19`$ from (i) or She–Luo, and the failures at $`q=3,5,7,9`$, it gives the exact threshold. Relative to Sun's conjecture, which assumes characteristic $`>3`$: false at $`q=5,7`$ (only $`2!`$ and $`3!`$ permutations), true for every other admissible $`q`$. No other work stating the exact field threshold was found (negative search result, not a priority claim).

## Reproducibility

Role: **theorem-critical** for the 73 exceptional moduli $`11\le m\le1323`$ with $`\varphi(m)\le18R(m)`$. The analytic argument covers every other odd $`m`$. The field part for $`q\ge23`$ needs no computation, and the small-field facts ($`q=3,5,7,9`$) are recomputed by the script.

```
cd results/number-theory-and-additive/wave-48-6-permuted-squares-all-residues
python3 checks/check-square-dot-residues.py     # Python 3 standard library only; about 2 s
```

Expected output (exit 0):

```
non-involution exceptions 15 {4: (1, 2, 4, 5, 7, 3, 6)}
73 exceptional odd moduli from 11 through 1323; 17815 verified cyclic-ring permutation witnesses.
Small field 3 [1]
Small field 5 [2, 3]
Small field 7 [0, 3, 5, 6]
GF(9) has exactly 5 attainable sums
```

The script lists the exceptional moduli exactly with `Fraction` arithmetic and the recursion over prime powers $`p^e`$, $`p\le37`$. For each of them it finds a permutation for every residue (random products of at most three disjoint swaps with a fixed seed, then exhaustive search over $`S_n`$ when $`n\le9`$). It re-evaluates each witness with the original formula $`\sum_k k^2\pi(k)^2\bmod m`$ and asserts that all $`m`$ residues are hit. The verification campaign independently recomputed the exceptional list by factoring every odd $`m\le2\cdot10^6`$ (78 moduli, the largest 1323). It also checked that residue 4 at $`m=15`$ is not reachable with at most three disjoint swaps, and that the root bound $`R(p^e)`$ is attained but never exceeded for $`p^e\in\{3,9,27,81,5,25,125,7,49\}`$.
