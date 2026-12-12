> **ID:** `Wave 53.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [Nathan Williams, OWR 2026, pp. 144–145 Problem 3(1)–(2)](https://doi.org/10.4171/OWR/2026/2)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/cyclic_labelings.cpp`](checks/cyclic_labelings.cpp), [`checks/cyclic_labelings_literal.cpp`](checks/cyclic_labelings_literal.cpp)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Exact subset recurrence, counts through n = 8, subset-DP completion test for partial numerical labels, and a product lower bound. The same recurrence, the counts through n = 7, the same lower bound and an equivalent completion test (plus an upper bound, polynomial special cases and disconnectedness of the local-move graph on K6) are in Z. He, Zenodo 10.5281/zenodo.24807904 (created 2026-12-04 01:53 UTC); the n = 8 count is not in that note.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.24807904](https://doi.org/10.5281/zenodo.24807904)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-53-2.md)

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
programs are in `checks/`; the $`n=7,8`$ counts use the subset recurrence.

For a simple lower estimate, sort edges $`(i,j)`$ by decreasing $`i+j`$;
equal-sum layers can be permuted freely since no triangle contains
two edges of the same sum. In any triangle $`i<j<k`$, the order is
$`(jk,ik,ij)`$, a permitted rotation. If $`b_s`$ is the size of layer $`s`$,
this yields $`\prod_s b_s!`$ admissible orders and hence
$`\log|X_n|\ge N\log n-O(N)`$ by convexity of $`b\log b`$ and the $`O(n)`$
layers. This estimate is not asserted to be asymptotically sharp.

## Prior work and what is new

- The problem, the definition of $`X_n`$, the counts $`|X_3|,|X_4|,|X_5| = 3, 48, 5150`$ and the
  tentative $`|X_6| = 4{,}218{,}360`$ are Williams's (Oberwolfach Report 2/2026, open problem
  session, §3 "The Full Twist", pp. 144–145; remark (i) also notes that reverse lexicographic order
  is a cyclic labeling; the endpoint-sum family used in the lower bound above is a different one).
- Defant and Williams, *Noncrossing combinatorics, the full twist, and decategorification of knot
  invariants*, [arXiv:2608.06225](https://arxiv.org/abs/2608.06225) (August 2026), §5.3, identify
  cyclic labelings with the EL-shelling reflection orders of the noncrossing partition lattice and
  record the same four counts (again with 4,218,360 for $`n=6`$); they give no recurrence.
- The same subset recurrence, the counts through $`n=7`$ (including the correction of the
  $`n=6`$ value to 4,218,480), the same endpoint-sum lower bound and an equivalent subset-DP
  completion criterion for partial numerical labels are in Z. He, *Cyclic edge labels: enumeration,
  completion and local moves*, Zenodo
  [10.5281/zenodo.24807904](https://doi.org/10.5281/zenodo.24807904) (created 2026-12-04 01:53 UTC).
  That note also gives an upper bound $`|X_n|/N! \le (|X_k|/m_k!)^{N/m_k}`$ for $`3\le k\le n`$, where $`m_k=\binom{k}{2}`$, polynomial criteria in two
  special cases, and a proof that the local-move graph of Problem (2) is disconnected on $`K_6`$; none
  of these is claimed here.
- Not in that note: the value $`|X_8| = 1{,}989{,}939{,}413{,}819{,}392`$. No other earlier work on
  these labelings was found (OEIS has no sequence beginning 3, 48, 5150).

## Reproducibility

Both checks are standard C++17 (tested with g++ 13):

```
g++ -O2 -std=c++17 -o cl checks/cyclic_labelings.cpp && for n in 3 4 5 6 7 8; do ./cl $n 2>/dev/null; done
g++ -O2 -std=c++17 -o cll checks/cyclic_labelings_literal.cpp && ./cll
```

The first prints the table above (n = 8 takes about 20 s and about 270 MB; per-level state counts go
to standard error). The second recounts n = 3,…,6 by direct triangle testing (about 14 s) and
asserts the same values. The counts are the content of the enumeration claim (theorem-critical for
the table); the recurrence and completion criterion are proved in the text.
