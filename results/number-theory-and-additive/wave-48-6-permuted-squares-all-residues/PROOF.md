> **ID:** `Wave 48.6` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2018
> **Target / Source:** [MathOverflow 316699](https://mathoverflow.net/q/316699)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/check-square-dot-residues.py`](checks/check-square-dot-residues.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** [She–Luo, Theorem 1.1](https://arxiv.org/html/2606.18311v1) already proves the odd cyclic-ring theorem, including composite moduli and prime fields. This packet retains the bounded-swap alternative and the quantitative odd finite-field threshold beyond the [2018 large-field argument](https://mathoverflow.net/a/316799).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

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

**Prior scope.** [She–Luo, Theorem 1.1](https://arxiv.org/html/2606.18311v1) covers every odd cyclic modulus at least 11, so neither the composite case nor the prime-field case is a new answer here. Their proof also uses products of disjoint swaps and subset sums. This draft uses a uniform small number of swaps, with the single finite target exception stated above. For fields, the [2018 thread](https://mathoverflow.net/questions/316699/permutations-of-squares-and-finite-fields) already contains the transposition idea, large-field coverage in one congruence class, and the order-nine exception. The retained field contribution is the explicit bound and exact threshold, in particular the remaining nonprime coverage; no priority is inferred from a search miss.
