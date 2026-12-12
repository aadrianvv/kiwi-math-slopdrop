> **ID:** `Wave 56.1` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [arXiv:2408.12865](https://arxiv.org/abs/2408.12865)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-56-1.md)

---

# The four-record enumerator of alternating permutations

**Published target.** Tian Han, Sergey Kitaev and Philip B. Zhang, *Distribution of maxima and minima statistics on alternating permutations, Springer numbers, and avoidance of flat POPs*, JCTA 213 (2025), 106034, §7, ask for simultaneous control of three or all four record statistics in their Theorem 5.2 setting. [Journal](https://doi.org/10.1016/j.jcta.2025.106034) · [arXiv](https://arxiv.org/abs/2408.12865).

**Answer.** A finite transfer and finite-difference formula computes the complete four-variable distribution for either alternation and every length. The same formula works for any prescribed rise–fall signature, not just alternation. It runs in polynomial arithmetic time even for the full polynomial, rather than evaluating all permutations. This is a joint-enumeration answer; it does not claim elementary closed forms of the type known for some two-variable specializations.

## Exact transfer formula

Write $`F_\sigma(\mathbf z)=\sum_\pi z_1^{L_{\min}}z_2^{L_{\max}}z_3^{R_{\min}}z_4^{R_{\max}}`$, for permutations of $`[n]`$ with consecutive comparison signature $`\sigma\in\{<,>\}^{n-1}`$, using strict records. Let $`P_\sigma(q;\mathbf z)`$ be the same enumerator over words of length $`n`$ on the ordered alphabet $`[q]`$, with the same strict adjacent comparisons and strict records; letters may repeat at nonadjacent positions.

For a pair $`B=(l,h)`$ use $`B\sqcup x=(\min(l,x),\max(h,x))`$; the empty pair $`E=(+\infty,-\infty)`$ is allowed. At the boundary just before position $`i`$, keep the state $`(A,B,y)`$, where $`A`$ is the extrema pair of positions before $`i`$, $`B`$ is the extrema pair of positions $`i,\ldots,n`$, and $`y`$ is the previous value. No previous value or adjacent comparison is used at $`i=1`$. Initialize $`(E,B,*)`$ with weight 1 for each nonempty candidate pair $`B`$. The considered letters $`x`$ lie in $`B`$, and after $`i=1`$ must satisfy $`y\,\sigma_{i-1}\,x`$. For each permissible next suffix pair $`C`$, require $`B=C\sqcup x`$ and transfer to $`(A\sqcup x,C,x)`$ with weight

```math
z_1^{[x<A_l]} z_2^{[x>A_h]} z_3^{[x<C_l]} z_4^{[x>C_h]} .
```

Require $`C=E`$ exactly on the final step. Sum the final state weights. The initial fictitious pair and every later guessed suffix pair are uniquely forced on any accepted path: going backwards from $`E`$, $`B=C\sqcup x`$ inductively reconstructs the actual extremes of the word. The prefix values are correct by forward induction, so the four indicators count precisely the four desired records. Conversely every admissible word produces that unique path.

A word using exactly $`k`$ distinct letters is the image of a unique packed word on $`[k]`$ under a strictly increasing injection. Neither adjacent comparisons nor *strict* record bits change under the injection. Thus

```math
P_\sigma(q;\mathbf z)=\sum_{k=0}^n \binom{q}{k} A_{\sigma,k}(\mathbf z),
\qquad A_{\sigma,n}=F_\sigma.
```

Use the $`n`$th forward difference at 0 to obtain

```math
\boxed{F_\sigma(\mathbf z)=\sum_{j=0}^n (-1)^{n-j}\binom{n}{j}P_\sigma(j;\mathbf z).}
```

Here $`P_\sigma(0)=0`$ for $`n>0`$; the empty word has polynomial 1 for all $`j\ge0`$. Setting any of the four variables to 1 gives the triple and lower-dimensional marginals directly. Both alternations and both parities use the same formula.

## Complexity

For an alphabet of size $`q\ge1`$ there are $`O(q^5)`$ states per boundary. If the current $`B`$ has distinct endpoints, an interior $`x`$ forces $`C=B`$; either endpoint $`x`$ allows at most $`q`$ choices for the free endpoint of $`C`$. If $`B`$ is a singleton, the letter is forced and the pair is either the same singleton or empty as determined by the boundary. Hence there are $`O(q)`$ transitions total per state, not $`q^3`$. Each transition is a monomial shift and addition; each individual degree is at most $`n`$. This gives $`O(n^8)`$ scalar arithmetic operations for specified weights over all $`q\le n`$, or $`O(n^{12})`$ integer operations for the entire four-variable polynomial using direct coefficient arrays. For integer coefficients, the counting and finite-difference steps use integers with polynomial bit length. The rates are deliberately conservative.

## Verification

The replay [`checks/check_four_records.py`](checks/check_four_records.py) (added in the verification campaign; Python 3 standard library) implements the word transfer and the finite-difference formula literally and compares them with brute force: the word transfer against direct enumeration of words with repeated letters (all signatures, n ≤ 5, q ≤ 4), and the four-variable formula against literal permutation generation and prefix/suffix record tests for every signature with n ≤ 6 and both alternating signatures for n = 7, 8. `python3 checks/check_four_records.py` runs in about 2 s and ends with `all checks passed`; `python3 checks/check_four_records.py 8 9` (all signatures to n = 8, alternating to n = 9) takes about 30 s. The written proof, not the finite replay, establishes the unbounded result.

## Prior work and what is new

The question is the first direction in the concluding remarks (§7) of Han–Kitaev–Zhang: "exploring the simultaneous control of three or four maxima/minima statistics, akin to the approach in [5] for separable permutations" ([5] = Chen–Kitaev–Zhang, Discrete Appl. Math. 355 (2024) 169–179). Their Theorem 5.2 gives exponential generating functions for the joint pairs (lrmax, rlmax) and (lrmin, rlmin) on alternating permutations. The decomposition of words into a packed word and an increasing injection, and the recovery of the packed (here: permutation) term by finite differences, are standard. New here: an exact polynomial-time transfer computing the full four-variable record distribution for permutations with any prescribed up–down signature, alternating ones included. No generating function or closed form is given, so the answer is algorithmic rather than of the generating-function type of [5]. No earlier treatment of the four-record joint distribution was found. A later record, Z. He, Zenodo [10.5281/zenodo.25066846](https://doi.org/10.5281/zenodo.25066846) (created 2026-12-10 18:46 UTC, after this collection's public release), gives a different transfer for the same four-variable distribution on alternating permutations (at most four states per gap count) and extends it to the flat-POP avoiders of Han–Kitaev–Zhang's Figure 2; it does not treat general signatures.
