> **ID:** `Wave 34.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [MathOverflow 491249](https://mathoverflow.net/q/491249)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Two convex polyominoes with the same projections have different rook counts; the dimension classification is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Answers MO 491249 in the negative and classifies the board dimensions that admit a counterexample. The same 3×5 witness pair and the negative answer, with a column-dilation family, are in Z. He, Zenodo [10.5281/zenodo.25030476](https://doi.org/10.5281/zenodo.25030476) (created 10 Dec 2026, 03:23 UTC); the dimension classification and the general r₃-difference statistic are only here.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25030476](https://doi.org/10.5281/zenodo.25030476)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication. The accompanying Lean 4 formalization is original to this project.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (the 3×5 counterexample is also in a December 2026 Zenodo note, see Prior work) — [report](../../../review/reports/wave-34-8.md)

---

# Convex polyominoes with the same projections can have different rook polynomials

**Target.** [Chess, MathOverflow 491249](https://mathoverflow.net/questions/491249/is-the-rook-polynomial-of-a-convex-polyomino-determined)
asks how to compute the ordinary rook polynomial of a general convex
polyomino from its horizontal and vertical projections. Here rows and
columns are counted in their given order, and nonattacking means
at most one rook in each entire row and column. The answer for general
convex polyominoes is **no**. In fact, the dimensions permitting a
counterexample are exactly m,n≥3 with either min(m,n)≥4 or
max(m,n)≥5. The constructions below prove the infinite ranges;
the positive 3×3 and 3×4 assertions use a small exhaustive certificate.
This does not preclude reconstructing a board among instances whose
projections actually determine it uniquely.

**Statement.** A board is a finite set of cells of an $`m\times n`$ grid, every row and column
nonempty (so $`m\times n`$ is its bounding box); it is a convex polyomino if each row and each
column is an interval and the board is edge-connected. Its ordered projections are
$`h=(h_1,\dots,h_m)`$ and $`v=(v_1,\dots,v_n)`$, and $`r_k`$ counts $`k`$ cells no two in a row
or column. **Theorem.** (a) There are convex polyominoes with the same ordered projections and
different rook polynomials. (b) Such a pair with bounding box $`m\times n`$ exists if and only if
$`m,n\ge3`$ and ($`\min(m,n)\ge4`$ or $`\max(m,n)\ge5`$). (c) For two boards with the same
projections, $`r_0,r_1,r_2`$ agree and $`r_3`$ differs by the difference of
$`S=\sum_{(i,j)\ \text{occupied}}h_iv_j`$. The "if" part of (b) is by the explicit families below;
the "only if" part is trivial for a dimension at most 2 and is an exhaustive computation for
$`3\times3`$ and $`3\times4`$ (and their transposes).

## Two witnesses

Write a column of symbols 1 for cells and 0 for holes. The two
3×5 boards, presented as their successive rows, are

```math
A=(00111,11110,11000),\qquad B=(11100,11110,00011).
```

Their projections are (3,4,2) and (2,2,2,2,1); their rook polynomials
are 1+9t+22t²+14t³ and 1+9t+22t²+15t³, respectively.

For 4×4 use

```math
A=(0110,0111,1110,1000),\qquad
B=(1100,1110,0111,0010).
```

Both projections are (2,3,3,1), and the polynomials are
1+9t+22t²+16t³+2t⁴ and 1+9t+22t²+15t³+2t⁴, respectively.
In each board every row and column is a nonempty interval, and
consecutive rows overlap, so the boards are convex and edge-connected.

## The varying statistic and the infinite families

Use the bipartite graph of rows and columns; rooks are matching
edges. If two boards have the same projections, their numbers of
0-, 1- and 2-matchings agree. Their 3-matching difference equals
the difference of the statistic

```math
S=\sum_{i,j:\ (i,j)\ \mathrm{occupied}} h_i v_j.
```

To see this, count independent triples in the line graph via
inclusion–exclusion over its edges: the result is
$`\binom E3-(E-2)e+\sum_e\binom{\deg_L(e)}2-\#K_3(L)`$,
where E is the number of cells, e is the number of edges of the
line graph, and its vertices are indexed by the cells. Both E and e
depend only on the projections. The line-graph triangles arise
from a row or column star with 3 edges, because the original graph
is bipartite. Finally $`\deg_L(i,j)=h_i+v_j-2`$. Expanding the quadratic
term leaves only $`\sum h_i v_j`$ dependent on the occupied locations;
all linear and single-variable terms are fixed by the projections.

For the 3×5 pair, repeat the common third column any s≥0 times.
Its pattern is 110 in both boards. The projections remain equal,
the boards are still convex and connected, and the difference
in S becomes −(1+s). Indeed, over the original incidences the
row-by-row differences in the sum of column heights are (−1,0,1).
Each repeat increases the first two row lengths by one, and the
new column itself cancels in the difference.

For the 4×4 pair, repeat the common second column (1110)
any s≥0 times and prepend r≥0 rows consisting of a singleton
in the original second column. This preserves convexity and
connectedness and gives all (4+r)×(4+s) boxes. Original row
differences of the column-height sums are (1,−1,1,−1).
The first three row lengths all increase by s; the modified
second column and the new rows have identical incidences
in the two boards, so the change in its height cancels.
Thus the difference in S is 1+s, independent of r. Transpose
to obtain the opposite orientation of 3×n.

If a dimension is at most 2, no higher rook number exists, so the
projection always suffices. For $`3\times 3`$ and $`3\times 4`$, the bundled replay [`checks/rook_projections.py`](checks/rook_projections.py) enumerates
all ordered nonempty row intervals, rejects consecutive
disjoint rows and noninterval columns, and checks the polynomial
against the previously seen polynomial for exactly the same ordered
projections. This exhausts every convex board in those dimensions
(up to the irrelevant translation). This proves the claimed dimension
classification.

## Prior work and what is new

- **Source.** MO 491249 (Chess, 18 April 2025) asks for a method or reference to compute the rook polynomial of a convex polyomino from its projections, and its premise that a convex polyomino is uniquely defined by its projections is false: reconstruction from projections is in general not unique (Barcucci, Del Lungo, Nivat and Pinzani, *Reconstructing convex polyominoes from horizontal and vertical projections*, Theoret. Comput. Sci. 155 (1996); polynomial-time reconstruction of one compatible board: Chrobak and Dürr, Inform. Process. Lett. 69 (1999) 283–289, [arXiv:cs/9906021](https://arxiv.org/abs/cs/9906021)). Nonuniqueness alone does not show that rook polynomials differ; the witnesses here do.
- **The same counterexample elsewhere.** Z. He, *Ordered projections do not determine the rook polynomial of a convex polyomino*, Zenodo [10.5281/zenodo.25030476](https://doi.org/10.5281/zenodo.25030476) (created 10 Dec 2026, 03:23 UTC), has the same 3×5 pair $`A,B`$ (rows listed bottom to top there), the same polynomials $`1+9t+22t^2+14t^3`$ and $`1+9t+22t^2+15t^3`$, and the negative answer (Theorem 1). It also proves that replacing each column by $`s`$ copies gives $`r_3`$ values $`24s^3-10s^2`$ and $`24s^3-9s^2`$ (Theorem 2), and gives the subset dynamic programme for the rook polynomial of a known board and the reconstruction references above.
- **Only in this entry.** The exact classification of the dimensions admitting a counterexample (the 4×4 pair, the families $`3\times(5+s)`$ and $`(4+r)\times(4+s)`$ and transposes, and the exhaustive 3×3 and 3×4 check), and the identity reducing the $`r_3`$ difference to the statistic $`S`$ for any two boards with equal projections (an elementary line-graph inclusion–exclusion).

## Reproducibility

Computation role: MIXED. The witnesses and families are proved by hand (and the 3×5 pair is checked in Lean, see the status line); the "only if" part of (b) for 3×3 and 3×4 is THEOREM-CRITICAL computation. From the entry directory, `python3 checks/rook_projections.py` (Python 3.10+ for `int.bit_count`, standard library only, under 0.1 s) checks both witnesses by brute force and a mask DP, 7 members of the 3×5 family and 49 of the 4×4 family, and enumerates all convex boards with bounding box 3×3 and 3×4 (every row a nonempty interval, every column a nonempty interval, consecutive rows overlapping), asserting that equal ordered projections give equal rook polynomials. Expected output:

```
3 x 3 68 convex boards; 57 ordered projection pairs
3 x 4 222 convex boards; 190 ordered projection pairs
Both independently computed witnesses and 56 family members passed.
```
