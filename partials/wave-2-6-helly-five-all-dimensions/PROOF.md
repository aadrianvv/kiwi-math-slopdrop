> **ID:** `Wave 2.6` · **Category:** Partial Theorem
> **Field:** Discrete geometry and tilings · **Source Year:** 2016
> **Target / Source:** [Averkov et al., 2016 preprint](https://arxiv.org/abs/1602.07839)
> **Verification Status:** ✅ Fully verified in Lean 4 · [exact scope and replay](../../formalization/SCOPES.md)
> **Supporting Proofs:** [`supporting/06-Helly-five-dimension-four.md`](supporting/06-Helly-five-dimension-four.md), [`supporting/06b-Helly-five-dimension-lift.md`](supporting/06b-Helly-five-dimension-lift.md), [`supporting/06h-Helly-five-dimension-three.md`](supporting/06h-Helly-five-dimension-three.md)
> **Scope & Prior-Work Credit:** Known result: [H. Dong, Paper 28](https://github.com/Horace-Maxwell/ai4math-results/blob/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/papers/quantitative-helly-five/note.tex) (23 Nov 2026), proves both five-point quantities for every positive dimension, with Lean files. Dimension one is elementary; the planar value is due to Chestnut–Hildebrand–Zenklusen and Averkov et al. This separate verification includes an inequivalent 37-vertex witness in dimension four. No new exact value is claimed.
> **Epistemic Status:** Historical verification companion. The badge records formal coverage of the statement, not priority.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-2-6.md)

---

# The five-point quantitative lattice Helly number in every dimension

## Statement

**Definitions** (Averkov, González Merino, Henze, Paschke and Weltge,
[arXiv:1602.07839](https://arxiv.org/abs/1602.07839), Definition 1 and §1). For
$`S\subseteq\mathbb R^d`$ and $`k\in\mathbb N_0`$, the *quantitative Helly number*
$`c(S,k)`$ is the smallest $`t`$ such that whenever finitely many convex sets have exactly
$`k`$ common points of $`S`$, some at most $`t`$ of them already have exactly $`k`$ common
points of $`S`$. For a polytope $`P`$ with vertices in $`S`$ write
$`\mathrm{vert}(P)`$ for its vertices and call the points of $`(S\cap P)\setminus\mathrm{vert}(P)`$
its *nonvertex points*; then

```math
g(S,k)=\max\{|\mathrm{vert}(P)| : P\ \text{a polytope with vertices in } S,\ |(S\cap P)\setminus\mathrm{vert}(P)|=k\}.
```

Throughout $`S=\mathbb Z^d`$ and $`g_d(5)=g(\mathbb Z^d,5)`$; an affine lattice that is
integrally affinely isomorphic to $`\mathbb Z^d`$ (such as $`\{x\in\mathbb Z^5:\sum x_i=1\}`$
for $`d=4`$) may be used instead. Two facts from that paper are used:
Theorem 2, eq. (5): $`c(S,k)=\max\{c(S,k-1)-1,\ g(S,k)\}`$ for $`0<k\le|S|`$; and
Theorem 5: $`c(\mathbb Z^d,4)=2^{d+1}`$ for $`d\ge2`$.

**Theorem.**

| $`d`$ | 1 | 2 | 3 | $`\ge4`$ |
|---|---|---|---|---|
| $`g(\mathbb Z^d,5)`$ | 2 | 7 | 18 | $`2^{d+1}+5`$ |
| $`c(\mathbb Z^d,5)`$ | 2 | 7 | 18 | $`2^{d+1}+5`$ |

Here and below the exact values are prior work. [Dong, Paper 28](https://github.com/Horace-Maxwell/ai4math-results/blob/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/papers/quantitative-helly-five/note.tex) also gives the general charge bound, the five-point theorem and the opposite-orthant lift.
For $`d\ge2`$, $`c(\mathbb Z^d,5)=\max\{2^{d+1}-1,\ g_d(5)\}`$ by the two facts above,
so it suffices to determine $`g_d(5)`$.

**Where each part is proved.**
- Upper bound $`g_d(5)\le2^{d+1}+5`$ for every $`d`$: parity-class argument in
  [`supporting/06-Helly-five-dimension-four.md`](supporting/06-Helly-five-dimension-four.md), "Upper bound".
- $`d=3`$: $`g_3(5)\le18`$ in [`supporting/06h-Helly-five-dimension-three.md`](supporting/06h-Helly-five-dimension-three.md);
  the matching 18-vertex polytope is certified by the exact script
  [`checks/06h-Helly-five-dimension-three-replay.py`](checks/06h-Helly-five-dimension-three-replay.py)
  (theorem-critical, see *Reproducibility*).
- $`d=4`$: the 37-vertex polytope $`P`$ with exactly the five nonvertex points $`e_i`$, proved by
  hand in 06 ("Sharp four-dimensional construction").
- $`d\ge5`$: the opposite-orthant lift below.
- [`supporting/06b-Helly-five-dimension-lift.md`](supporting/06b-Helly-five-dimension-lift.md)
  is an earlier, failed lift with unimodular cubes (it shares two old vertices and gives
  seven nonvertex points); it is **not used**. The lift below is exactly the repair 06b
  asks for: lattice-empty subpolytopes with disjoint old vertices.

## Overview

The exact value of c(Z^d,5) is 2 for d=1, 7 for d=2, 18 for d=3,
and **2^(d+1)+5 for every d≥4**. Figure 3 of [Averkov et al. (2016)](https://arxiv.org/abs/1602.07839) already gives d=2, and Chestnut–Hildebrand–Zenklusen
proved c(Z^2,5)=7 by hand (Lemma 5.2 and Fig. 1). In d=1 the two extreme interval
bounds determine the common lattice interval, and two half-lines
are needed for a bounded nonempty intersection. The d=3 proof is
06h. The general upper bound and the d=4 witness P are in 06.
The higher-dimensional construction follows.

## Two 16-vertex empty subpolytopes of P

Work in the affine lattice H given by ∑x_i=1 in Z^5, indices 0,…,4.
Use P from 06 with the ±1 vertices having negative pairs {0,1}
and {2,3}. Its lattice points are its 37 vertices and the five
nonvertices e_i. We construct Q_+ and Q_- contained in P, each
with 16 lattice points, all vertices, and with no common vertex
of P. The five e_i are vertices of both Q's but are not vertices
of P, so their overlap is intentional.

Each Q takes all five e_i, one vertex of the form e_i+e_j−e_k
from each index triple, and its designated ±1 vertex. For triples
in this order:
    012 013 014 023 024 034 123 124 134 234
choose the following negated indices k:
    Q+: 0   0   0   0   0   0   1   1   1   2
    Q-: 1   3   1   3   2   3   2   2   3   3
The ±1 vertex of Q+ has negative pair {0,1}; for Q- use {2,3}.
All eleven selected P-vertices are still vertices of each smaller
hull, and the two selections of P-vertices are disjoint.

To expose e_i in either small hull, give coordinate i weight 81;
give the four other coordinates weights 1,3,9,27 in the listed
increasing order:
       i       Q+       Q-
       0       4321     4213
       1       4320     4032
       2       4310     4031
       3       4210     4120
       4       3210     0123
For each selected G=e_i+e_j−e_k containing +1 at i, coordinate
k is later than j in its row, so G has smaller weighted value
than e_i. Every G without +1 at i also has smaller value because
the other weights are at most 27. In the chosen ±1 vector, if
i is positive then the largest remaining weight belongs to a
negative coordinate and by itself exceeds the sum of the two
other positive weights; if i is negative the comparison is
immediate. The other e_j have smaller weights. Thus every e_i
is exposed. No unselected P vertex belongs to either subpolytope
because it was extreme in P; there are no other lattice points
in P. Consequently both Q's are lattice-empty (no nonvertices).

## Attach in opposite orthants

For r=d−4≥1, take the hull of
     P×{0},  Q+×[0,1]^r,  Q-×[-1,0]^r.
A point of its lattice with any last coordinate 1 comes entirely
from the positive-side product, since 1 is the maximum of that
coordinate. Likewise −1 uses only the negative-side product.
Thus the nonzero lattice layers are indexed by
{0,1}^r∖{0} or {-1,0}^r∖{0} (every last coordinate of a point of the hull lies in
[−1,1], and a point with some last coordinate 1 has all last coordinates ≥0, so no lattice
layer mixes 1 and −1); their sections are exactly Q+ or Q- (the x-part of a point with
some last coordinate 1 is a convex combination of points of Q+, and conversely
Q+×{z} lies in the hull).
The zero section is P, since both attached polytopes project
into P. Each nonzero lattice layer is an exposed vertex of the
projection to the last r coordinates: switch signs if necessary,
then assign last-coordinate weights 1 on its ones and −1/(2r)
on its zeros. So every one of its 16 lattice points is extreme
in the lifted hull.

For a P-vertex x at height zero, any convex decomposition of
(x,0) uses only points projecting to x, since x is extreme in P.
But x belongs to at most one Q. All nonzero fibers over it would
then have coordinates of a single sign and cannot average to 0.
Hence every original P-vertex remains extreme. The five e_i
remain nonvertices at zero height, and no new nonvertex lattice
point has been introduced. The number of vertices is
         37 + 2·16(2^r−1) = 2^(d+1)+5.
The upper bound in 06 is attained. By Theorems 2 and 5 of
Averkov et al., c(Z^d,5)=max(c(Z^d,4)−1,g_d(5)), and
c(Z^d,4)=2^(d+1); hence the stated Helly value follows.

This also gives a reusable lift: any lattice polytope with two
lattice-empty subpolytopes, each with a full 2^dimension vertices
and with disjoint old vertices, can be lifted by this construction,
preserving its number of nonvertex lattice points. The empty
subpolytopes need not be cubes. (More precisely, the argument above only uses that
Q± ⊆ P are lattice polytopes all of whose lattice points are vertices and that no vertex
of P lies in both; the lift then has |vert P| + (|Q+∩ℤ|+|Q−∩ℤ|)(2^r−1) vertices and the
same nonvertex lattice points as P.)

<a name="prior-work-and-what-is-new"></a>

## Prior work and what is distinct here

- **Definitions, recurrence and k ≤ 4.** G. Averkov, B. González Merino, M. Henze,
  I. Paschke and S. Weltge, *Tight bounds on discrete quantitative Helly numbers*,
  [arXiv:1602.07839v1](https://arxiv.org/pdf/1602.07839v1) (numbering used here; the [journal article](https://doi.org/10.1016/j.aam.2017.04.003) lists M. Schymura instead of M. Henze):
  Definition 1 ($`c(S,k)`$), the polytopal description $`g(S,k)`$ and recurrence (5) in
  Theorem 2, $`c(\mathbb Z^n,k)`$ for $`k\le4`$ in Theorem 5, Lemma 9 (used in 06h), and
  Figure 3 ($`g(\mathbb Z^2,k)=c(\mathbb Z^2,k)`$ for $`k\le30`$ from Castryck's polygon
  database, giving $`c(\mathbb Z^2,5)=7`$). The quantitative Helly number was introduced by
  Aliev, Bassett, De Loera and Louveaux ([arXiv:1405.2480](https://arxiv.org/abs/1405.2480)).
- **d = 2.** S. R. Chestnut, R. Hildebrand and R. Zenklusen, *Sublinear bounds for a
  quantitative Doignon–Bell–Scarf theorem*, SIAM J. Discrete Math. 32 (2018) 352–371
  ([arXiv:1512.07126](https://arxiv.org/abs/1512.07126)), Lemma 5.2 ($`c(2,5)\le7`$, by a
  parity-class/midpoint argument) and Fig. 1 (lower bound): $`c(\mathbb Z^2,5)=7`$, the
  first proof of non-monotonicity in $`k`$.
- **d = 1.** $`g(\mathbb Z,k)=2`$ for all $`k`$ (noted in the proof of Averkov et al.,
  Theorem 3), so $`c(\mathbb Z,5)=2`$ by (4) of Theorem 2.
- **All dimensions, including the formal statements.** [Horace Dong, Paper 28, Theorem 1](https://github.com/Horace-Maxwell/ai4math-results/blob/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/papers/quantitative-helly-five/note.tex) proves both exact quantities in every positive dimension. The [statement file](https://github.com/Horace-Maxwell/ai4math-results/blob/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/lean/Research/TaskT/HellyFive/Challenge.lean) and [proof entry points](https://github.com/Horace-Maxwell/ai4math-results/blob/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/lean/Research/TaskT/HellyFive/Proof.lean) include both extremal claims. The three-dimensional 18-point list is the same here, and both approaches use parity and midpoints, two empty 16-vertex subpolytopes and the opposite-orthant lift.
- **Different four-dimensional witness.** In each 37-vertex polytope the five nonvertex lattice points are the coordinate vectors. A lattice equivalence would have to permute them, hence act by that coordinate permutation on their affine span. Among the five vertices of the form $`2e_j-e_i`$, the multiplicities of the doubled coordinate, in decreasing order, are $`(4,1,0,0,0)`$ in Dong's list and $`(1,1,1,1,1)`$ in [06](supporting/06-Helly-five-dimension-four.md). Thus the two witnesses are inequivalent. This is a distinction between examples, not a new value of either extremal function.
- **Scope here.** The proof, exact certificates and [Lean files](../../formalization/KiwiLean/Wave2_6AllDimensions.lean) are retained as a separate verification. For the distinct attainment result with variable point count, see [P9b](../../projects/quantitative-helly-numbers/p9b-exact-small-counts.md).

## Reproducibility

Roles of the scripts (commands and verbatim output in [`checks/REPLAY.md`](checks/REPLAY.md)):

- [`checks/06h-Helly-five-dimension-three-replay.py`](checks/06h-Helly-five-dimension-three-replay.py)
  — **THEOREM-CRITICAL** for the lower bound $`g_3(5)\ge18`$: the 18-point polytope of 06h has
  no hand proof that its only nonvertex lattice points are the five listed ones. The script
  is an exact, complete certificate: it finds every facet plane through three generators
  with all generators on one side (integer arithmetic), tests all 48 lattice points of the
  bounding box against them, and exposes each generator by the sum of its tight facet
  normals.
- [`checks/06-Helly-five-replay.py`](checks/06-Helly-five-replay.py) — exact certificate for
  the $`d=4`$ witness $`P`$ (37 exposed vertices; the box $`\{-1,\dots,2\}^5\cap\{\sum x=1\}`$
  contains no lattice point of $`P`$ other than its vertices and the $`e_i`$). SANITY-ONLY:
  06 proves this by hand.
- [`checks/06-find-width-lift.py`](checks/06-find-width-lift.py) — exploratory search for the
  failed cube lift of 06b; **not used** by the proof.
- [`checks/independent_lift_replay.py`](checks/independent_lift_replay.py) (added in the
  verification campaign, numpy + scipy) — SANITY-ONLY independent replay: $`d=3`$ (a second
  certificate), $`d=4`$ ($`P`$, $`Q_\pm`$) and the lifted polytopes for $`d=5,6`$ (69 and 133
  vertices, exactly five nonvertex lattice points). Facet candidates come from qhull but
  every inequality is re-derived and checked in exact integer arithmetic, so the
  computation can only fail, never pass falsely, if qhull misses a facet.
