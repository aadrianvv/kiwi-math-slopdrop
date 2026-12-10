> **ID:** `Wave 53.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [Nathan Williams, OWR 2026, pp. 144–145 Problem 3(1)–(2)](https://doi.org/10.4171/OWR/2026/2)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/cyclic_labelings.cpp`](checks/cyclic_labelings.cpp), [`checks/cyclic_labelings_literal.cpp`](checks/cyclic_labelings_literal.cpp)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 53.02 | An exact recurrence for Williams's cyclic edge labels

**Original source.** Nathan Williams, Problem 3(1)–(2), pp. 144–145 of
[Oberwolfach Report 2/2026](https://doi.org/10.4171/OWR/2026/2). We give exact
enumeration and an algorithmic partial-label completion criterion. We do not
prove the separate braid correspondence or local-move connectivity conjectures;
no sharp asymptotic is claimed.

Let $`E=E(K_n)`$, $`N=|E|`$, and let $`X_n`$ be the admissible total edge
orders, read from label 1 to label $`N`$. For $`i<j<k`$, the restriction to
the three triangle edges must be a cyclic rotation of $`(ij,jk,ik)`$.
Changing the global orientation merely reverses all orders and does not
affect the counts.

## Recurrence and all-order proof

For an edge $`e\notin S\subseteq E`$, each triangle containing $`e`$
has two other edges: the predecessor $`p`$ and successor $`q`$ of $`e`$
in the required cyclic order. Set $`L(S,e)=1`$ if none of these triangle
tests has $`S\cap\{p,q\}=\{q\}`$, and set it to zero otherwise. Then

```math
D(\varnothing)=1,\qquad
D(S)=\sum_{e\in S} L(S\smallsetminus\{e\},e)D(S\smallsetminus\{e\})
```

The count is $`D(E)`$.

For clarity, fix a triangle and watch its three edges enter a growing
subset. The first and third insertions require no test for this triangle.
The order is cyclically correct exactly when the second edge follows the
first as successor in the prescribed 3-cycle. This is equivalent to passing
$`L`$ at the second step: the first edge is the predecessor, not the
successor, of the second. Thus the product of the tests over all insertions
is exactly the indicator of validity. After a successful prefix, the future
tests depend on its subset, not the order used to reach the subset. Summing
by final edge proves the recurrence. It uses at most $`O(nN2^N)`$ elementary
mask tests and $`O(2^N)`$ integer cells, not $`N!`$ full orders. One may keep
only adjacent cardinality levels, and skip zero states.

The same gives a completion criterion for **arbitrary injective assignments
of numerical labels to a subset of edges**. In the transition appending
the $`k`$-th edge, force the edge pinned to label $`k`$ if there is one.
If there is none, allow only edges without a pinned label. This is
necessary and sufficient along every chain, so a partially labeled
instance is completable exactly when its restricted $`D(E)>0`$.
A witness order is recovered by tracing a predecessor with nonzero count.
This is algorithmic; it makes no claim to a shorter structural
criterion or to a polynomial-time decision procedure.

For unrestricted counting, each cyclic orbit of edge orders has exactly
$`N`$ sequences, all valid or all invalid, and exactly one starts with any
chosen edge. Thus we can start at the singleton state $`\{e_0\}`$ with count 1
and multiply by $`N`$. This normalization must *not* be used for arbitrary
fixed numerical labels.

## Counts and checks

| $`n`$ | Number of cyclic labelings |
|---:|---:|
|3|3|
|4|48|
|5|5,150|
|6|4,218,480|
|7|29,491,019,922|
|8|1,989,939,413,819,392|

At $`n=6`$, the report gives 4,218,360 with a confidence caveat. The
subset recurrence and a separate literal triangle-testing traversal both
give 4,218,480 for the report's stated definition. For $`n\le 8`$,
the largest possible order count is $`28!<2^{128}`$, so all unsigned
arithmetic in the replay is exact. The orientation convention is
also cross-checked against the published $`n=3,4,5`$ counts. Both
programs are in `Checks/`; the $`n=7,8`$ counts use the subset recurrence.

For a simple lower estimate, sort edges $`(i,j)`$ by decreasing $`i+j`$;
equal-sum layers can be permuted freely since no triangle contains
two edges of the same sum. In any triangle $`i<j<k`$, the order is
$`(jk,ik,ij)`$, a permitted rotation. If $`b_s`$ is the size of layer $`s`$,
this yields $`\prod_s b_s!`$ admissible orders and hence
$`\log|X_n|\ge N\log n-O(N)`$ by convexity of $`b\log b`$ and the $`O(n)`$
layers. This estimate is not asserted to be asymptotically sharp.
