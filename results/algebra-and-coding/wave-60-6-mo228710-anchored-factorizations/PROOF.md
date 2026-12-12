> **ID:** `Wave 60.6` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2016
> **Target / Source:** [MathOverflow 228710](https://mathoverflow.net/q/228710)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. The original anchored-factorization listing is checked; the separate character-count formula is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Prior Nov 29, 2026 Lean PR #81858 verifies one example (marked mis-stated). Retained scope: all-input classification and character enumeration.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-60-6.md)

---

# A classification and character formula for the anchored factorizations

**Target.** Marcel's [MathOverflow 228710, January 2016](https://mathoverflow.net/q/228710): for prescribed permutations $`\pi_A,\pi_B`$ on disjoint blocks $`A=[n]`$ and $`B=[n+1,n+m]`$, find every ordered factorization $`\pi_A\pi_B=\tau_1\tau_2`$ in which each cycle of each factor contains precisely one element of $`A`$. The recursion below generates exactly those pairs, each once, for arbitrary inputs. The separate closed character formula counts them, with a subexponential evaluation bound. The original example has 150 ordered pairs, not just the exhibited one.

## Explicit complete list by deleting the largest free label

Use right-to-left composition. At level $`N=n+m`$, put $`z=N`$. Deleting $`z`$ from a factor cycle leaves a shorter anchored factor; no cycle can be a singleton $`z`$ when $`z\in B`$. Conversely, inserting after $`u\in[N-1]`$ in a shortened factor $`\alpha`$ means forming $`\alpha(u\,z)`$, with $`\alpha`$ extended by a fixed point at $`z`$. Thus every pair has unique insertions

```math
\tau_1=\alpha(u\,z),\qquad \tau_2=\beta(v\,z),\qquad
\tau_1\tau_2=\alpha\beta(a\,z)(b\,z),\quad a=\beta^{-1}(u),\ b=v.
```

For any target $`\pi\in S_N`$, not necessarily block-preserving in the recursive calls, the following algorithm lists its pairs:
1. If $`N=n`$, return $`(\mathrm{id},\mathrm{id})`$ when $`\pi=\mathrm{id}`$, and return an empty list otherwise.
2. If $`\pi(z)=z`$, loop over $`a=b\in[N-1]`$ and take $`\gamma=\pi|_{[N-1]}`$.
3. Otherwise set $`a=\pi^{-1}(z)`$, loop over $`b\in[N-1]\setminus\{a\}`$, and take $`\gamma=\big(\pi(b\,z)(a\,z)\big)|_{[N-1]}`$.
4. For each recursive pair $`(\alpha,\beta)`$ for $`\gamma`$, output $`\big(\alpha(\beta(a)\,z),\beta(b\,z)\big)`$.

For unequal $`a,b`$, the word $`g=(a\,z)(b\,z)`$ sends only $`a`$ to $`z`$. The condition that $`\pi g^{-1}=\alpha\beta`$ fix $`z`$ is precisely $`a=\pi^{-1}(z)`$; for equal $`a,b`$, it is precisely $`\pi(z)=z`$. This proves the branch condition. Deleting the last label in an output recovers both factors and both insertion positions, so no duplicate is emitted. Dropping the output formulas and summing the recursive counts gives a positive count recurrence. On the fixed-point branch this is $`(N-1)`$ times the previous count.

## Closed character sum

For $`\lambda\vdash n+m`$ let $`f^\lambda`$ be the dimension of the associated irreducible, and let $`\mathrm{ct}(i,j)=j-i`$. For $`\mu\vdash n`$ contained in $`\lambda`$, let $`\chi^{\lambda/\mu}`$ denote the skew character, for which $`\chi^{\lambda/\mu}=\sum_\nu c_{\mu\nu}^\lambda\chi^\nu`$. Then the number is

```math
\boxed{\displaystyle
\frac{1}{(n+m)!}\sum_{\lambda\vdash n+m} f^\lambda
\sum_{\substack{\mu\vdash n\\ \mu\subseteq\lambda}}
\chi^\mu(\pi_A)\chi^{\lambda/\mu}(\pi_B)
\prod_{\square\in\lambda/\mu}\mathrm{ct}(\square)^2.}
```

In the symmetric-group algebra set $`X=\sum_\tau\tau`$, summing over anchored factors. The canonical insertions above prove $`X=J_{n+1}\cdots J_{n+m}`$ for the ordinary Jucys–Murphy elements $`J_j=\sum_{i<j}(i\,j)`$: each expansion word represents exactly one such permutation and each anchored factor occurs once. The count is $`[\pi_A\pi_B]X^2`$. The regular-representation trace, divided by $`(n+m)!`$, extracts the identity coefficient, so multiplying by $`(\pi_A\pi_B)^{-1}`$ and decomposing the regular representation gives the outer $`f^\lambda`$ weight.

In Young's seminormal basis on standard tableaux of $`\lambda`$, the eigenvalue of $`J_j`$ is the content of the cell occupied by $`j`$. Consequently $`X^2`$ is the stated scalar on the $`S_n`$-isotypic subspace of type $`\mu`$: the cells occupied by $`1,\ldots,n`$ have exactly shape $`\mu`$, and the rest have shape $`\lambda/\mu`$ independent of their filling order. The restriction to $`S_n\times S_m`$ has character $`\chi^\mu\otimes\chi^{\lambda/\mu}`$ on this isotypic subspace by the Littlewood–Richardson rule. Taking its contribution to the trace gives the formula, since inverses have the same cycle types.

For evaluation, compute dimensions by the hook-length formula and skew characters by Murnaghan–Nakayama. For fixed cycle signatures, a rim-hook recurrence can memoize by the current ordinary outer shape, fixed inner shape, and index in the signature; transitions can simply loop over all partitions of the smaller size and test the rim-hook condition. There are $`2^{O(\sqrt{N})}`$ partitions of size at most $`N`$, by the elementary bound on partition numbers. The number of shape states, signature positions and tested transitions is therefore $`2^{O(\sqrt{N})}`$, and the relevant integer magnitudes have polynomial bit length (dimensions, content products and even sums of all rim-hook path contributions do). Hence the closed count can be evaluated in $`2^{O(\sqrt{N})}\mathrm{poly}(N)`$ bit operations. This is a counting bound, not a polynomial-delay listing claim.

## Prior work and what is new

**Origin of the problem.** These factorizations come from M. Novaes,
*Expansion of polynomial Lie group integrals in terms of certain maps on
surfaces, and factorizations of permutations*,
[arXiv:1601.08206](https://arxiv.org/abs/1601.08206) (posted eleven days after
the MO question), J. Phys. A 50 (2017) 075201. Its §1.2.2 and §3.3 define the
set F(π,χ) of factorizations `πρ = τ₁τ₂` with ρ a fixed-point-free complement
on {n+1,…,n+m} and every cycle of τ₁ and of τ₂ containing exactly one element
of {1,…,n}; Theorem 2 expresses the unitary Weingarten function as a signed
sum over these sets and eq. (9) gives a sum rule with monotone factorizations.
Novaes does not list or count them for a given target; the listing and the
character formula below are not in that paper. The identity
`X = J_{n+1}⋯J_{n+m}` is the same insertion argument as Jucys' classical
expansion `∏_k (x+J_k) = Σ_σ x^{#cycles(σ)} σ`, and the content eigenvalues in
Young's seminormal basis are classical (Jucys 1974; Murphy 1981).

The original 2016 thread contains no general answer. [The public Lean artifact](https://lefttosolve.com/p/mo-228710) verifies only the given example and is expressly labelled a mis-statement of the general question; its audit links [PR 81858](https://github.com/lefttosolve2/open-math-agents/pull/81858). The classical Jucys–Murphy eigenvalues, skew characters and related star-factorization machinery are prior; the exact anchor-restricted two-factor listing and the resulting character sum are the contribution. Targeted searches of the MO number, equivalent placement condition, Jucys/character wording and public agent repositories did not locate the full answer. The internal wave archive showed no previous target match. **What is new here:** the complete recursive listing (each pair once) for an
arbitrary target and the closed skew-character count; the value 150 for the
source example.

## Reproducibility

The listing and the character formula are proved by hand above (the listing is
also checked in Lean, `formalization/KiwiLean/Wave60_6.lean`,
`listing_exact_sameCycle`). The one computational claim is the count **150** for
the source example, obtained by the script's direct filter over all 8! candidate
first factors (THEOREM-CRITICAL for that sentence only); everything else in the
script is SANITY-ONLY.

```
python3 checks/anchored-permutation-factorizations.py   # standard library, < 1 s
```

It compares the direct cycle filter, the recursive listing/recurrence and the
skew-character sum on all 465 block-preserving inputs with n,m ≥ 1 and n+m ≤ 6, checks
that the MO example pair is among the solutions, and prints

```
465 small product cases checked by all three methods.
The original (123)(45678) example has 150 ordered factorizations.
```
