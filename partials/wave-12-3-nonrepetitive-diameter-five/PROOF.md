> **ID:** `Wave 12.3` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2017
> **Target / Source:** [Original or related source](https://sites.google.com/site/sophiespirkl/open-problems/2017-open-problems-for-the-barbados-graph-theory-workshop)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-12-3.md)

---

# Exact nonrepetitive coloring polynomial for all trees of diameter at most five

[Sivaraman's 2017 problem 5(4)](https://web.math.princeton.edu/~pds/barbados17/openproblems2017.html)
asks to compute the nonrepetitive coloring polynomial for trees.
Here is a finite partition formula on the full diameter-at-most-five
class, allowing unbounded size and degree. It extends the
diameter-three root analysis, but unrestricted diameter is open
in this draft. This is not a second result about the root locus.

Take a center edge $`ab`$ so that each vertex is within distance two
of the endpoint on its side. A tree of diameter five has such an
edge by the usual tree center property. For diameter at most four,
take an edge incident with a center (the one-vertex tree is trivial).
The direct neighbors $`i`$ of $`a`$ other than $`b`$ are the left
branches, and similarly for $`b`$ on the right. Every other vertex
is a leaf hanging off one branch; let $`d_i\ge0`$ be that leaf count.

Fix distinct colors $`A,B`$ on $`a,b`$. Choose special blocks
$`S_L,S_R`$, subsets of the left and right branches to receive
colors $`B,A`$ respectively; at most one special block is nonempty.
Partition the remaining branches, from both sides together, into
$`p`$ unlabeled blocks for $`p`$ distinct ordinary colors other
than $`A,B`$. For any ordinary block $`C`$, put

```math
a_C=|C\cap L|,\quad b_C=|C\cap R|,\quad
\ell_C=\sum_{i\in C\cap L}d_i,\quad r_C=\sum_{i\in C\cap R}d_i,\quad
X_C=z-1-[a_C\ge2],\quad Y_C=z-1-[b_C\ge2].
```

Its leaf factor is

```math
F_C=(X_C-1)^{\ell_C}Y_C^{r_C}
+X_C^{\ell_C}(Y_C-1)^{r_C}
-(X_C-1)^{\ell_C}(Y_C-1)^{r_C}.
```

The complete polynomial is

```math
z(z-1)\sum_{S_L,S_R,\mathcal P}
(z-2)_p\,(z-2)^{\sum_{i\in S_L\cup S_R}d_i}
\prod_{C\in\mathcal P} F_C .
```

An empty ordinary partition is permitted; exponents zero mean 1.

**Proof.** Properness requires distinct center colors and
disallows each branch's own parent-center color. A four-vertex
repetition not crossing the center edge happens exactly when two
branches on the same side share their color and a leaf on one of
them uses the center color. Thus in an ordinary block left leaves
have $`X_C`$ choices, right leaves $`Y_C`$. Four-vertex repetitions
crossing the center edge are exactly: (i) both special blocks are
nonempty (path branch–center–center–branch), or (ii) a leaf of a
special branch uses the adjacent center's color (path
leaf–branch–center–center). This explains the two special-block
conditions. No four-vertex paths avoid both centers.

A six-vertex path must have the form
left leaf–left branch–$`a`$–$`b`$–right branch–right leaf.
It repeats exactly when the two branches have the same ordinary
color, the left leaf has $`B`$, and the right leaf has $`A`$.
For a given shared ordinary color, forbid those two leaf
conditions from co-occurring. Inclusion–exclusion gives $`F_C`$:
the factor counts assignments with no $`B`$ on left leaves or no
$`A`$ on right leaves. If one side is empty the same expression
reduces to the unrestricted one-sided factor. The leaves of
special blocks cannot trigger a six-vertex repetition with another
branch, since the special color is prohibited on the opposite
side. There is no longer even-vertex path. The factor $`(z-2)_p`$
counts assignments of different actual colors to blocks. These
arguments hold for all sufficiently large positive integers $`z`$
and establish the polynomial identity.

**Computational scope.** This is an exact constructive polynomial
formula, with exponential-in-branch-count set partition enumeration
as written. It is not asserted to be polynomial time in arbitrary
trees, or even in the size of all diameter-five trees. The replay
[`checks/check_diameter5_polynomial.py`](checks/check_diameter5_polynomial.py)
(added in the verification campaign; the original replay was not bundled)
checks the formula against brute force over colour-class partitions
and all even-vertex paths. Targeted searches did not locate the
formula; prior work on the minimum number of colors is a different
problem.

## Statement and scope (verification campaign)

Source: V. Sivaraman, in *Open problems for the 2017 Barbados graph theory workshop* ([problem list](https://web.math.princeton.edu/~pds/barbados17/openproblems2017.html)), the nonrepetitive colouring problem, item (d): "Compute the nonrepetitive chromatic polynomial of trees. This should imply the known fact that every tree can be nonrepetitively 4-colored." Here $`P_T(z)`$ is the number of colourings $`V(T)\to\{1,\dots,z\}`$ such that no path with an even number of vertices has its first half coloured like its second half. The formula above computes $`P_T(z)`$ for **every tree of diameter at most five** (unbounded order and degrees); trees of diameter at least six, and the "imply 4-colourability" part of item (d), are not addressed. Nothing about roots is proved in this file.

## Prior work and what is new

No earlier computation of the nonrepetitive chromatic polynomial of any family of trees was found (verification campaign, December 2026): the survey D. R. Wood, *Nonrepetitive graph colouring*, Electron. J. Combin. DS24 (2021), arXiv [2009.02001](https://arxiv.org/abs/2009.02001), treats counting only through Rosenfeld's counting method for existence bounds. The colouring analysis (proper colouring plus the 4- and 6-vertex paths through the centre edge, inclusion–exclusion on leaf colours) is elementary. What this writeup adds: the closed partition formula for diameter at most five.

## Reproducibility

- **Role:** SANITY-ONLY (the proof above is complete without it).
- **Command:** `python3 checks/check_diameter5_polynomial.py [MAXN]` (needs `networkx`, `sympy`).
- **Expected output:** `all 75 trees of diameter <= 5 and order <= 9 : formula == brute-force polynomial` (about 5 s); with `MAXN=10`, 133 trees (about 40 s).
