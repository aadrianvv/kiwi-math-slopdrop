> **ID:** `Wave 34.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [MathOverflow 491249](https://mathoverflow.net/q/491249)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Two convex polyominoes with the same projections have different rook counts; the dimension classification is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Ordered projections for convex polyominoes (MO 491249; distinct from standard Ferrers rook equivalence).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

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
