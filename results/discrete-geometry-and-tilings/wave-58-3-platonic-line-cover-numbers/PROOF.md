> **ID:** `Wave 58.3` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2018
> **Target / Source:** [MathOverflow 302928](https://mathoverflow.net/q/302928)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/certificates/dodecahedron-nine-lines.json`](checks/certificates/dodecahedron-nine-lines.json), [`checks/dodecahedron-nine-lines-replay.py`](checks/dodecahedron-nine-lines-replay.py), [`checks/icosahedron-fifteen-witness-replay.py`](checks/icosahedron-fifteen-witness-replay.py), [`checks/icosahedron-pencil-lower-bound-replay.py`](checks/icosahedron-pencil-lower-bound-replay.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Dec 7 open-math-agents Lean bounds (13–15 and 9–10); retained scope is the rational dodecahedron witness and icosahedron endpoint lower bound.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-58-3.md)

---

# Exact planar line-cover numbers: dodecahedron 9, icosahedron 15

**Published target.** Wolff and Ravsky's Lviv Scottish Book problem
([MathOverflow 302928](https://mathoverflow.net/q/302928)) asks the
minimum number of straight lines covering a plane straight-line drawing
for the dodecahedron and for the icosahedron. The answer for the
**dodecahedron is nine, and the icosahedron is fifteen**. A new exact
rational drawing closes the former; a finite combinatorial exclusion
of fourteen lines, using pencil orders, closes the latter.

**Statement.** For a planar graph $`G`$, $`\rho^1_2(G)`$ is the least number of lines in the plane whose union contains all edges of some crossing-free straight-line drawing of $`G`$ ($`\rho^1_3`$: drawings and lines in $`\mathbb R^3`$). The source (MO 302928, posted 16 June 2018 by the Lviv Scottish Book account; no answers as of 11 Dec 2026) asks: "Find the minimum number of straight lines needed to cover a crossing-free straight-line drawing of the icosahedron $`(13\dots15)`$ and of the dodecahedron $`(9\dots10)`$ (in the plane)." The intervals are the bounds of Kryven–Ravsky–Wolff (Ravsky's comment on the question). **Theorem.** $`\rho^1_2(\text{dodecahedron})=9`$ and $`\rho^1_2(\text{icosahedron})=15`$; moreover $`\rho^1_3(\text{icosahedron})=15`$ (Section 3), and $`\rho^1_3(\text{dodecahedron})=9`$ follows from the same lower bound, which KRW prove for spatial drawings too.

## 1. Dodecahedron

The lower bound nine is the established
[Kryven–Ravsky–Wolff Proposition 4.1(d)](https://arxiv.org/html/1709.06965#S4) (Proposition 7(d) in the arXiv v3 PDF numbering; M. Kryven, A. Ravsky, A. Wolff, *Drawing graphs on few circles and few spheres*, J. Graph Algorithms Appl. 23(2) (2019) 371–391, doi:10.7155/jgaa.00495; it covers planar and spatial drawings).
Their listed best planar construction used ten lines. Thus it suffices to
give and verify a plane nine-line drawing.

### Exact coordinates

Use the usual generalized Petersen description $`G(10,2)`$. Vertices
$`0,\ldots,9`$ form a cycle, vertex $`i`$ joins $`10+i`$, and
$`10+i`$ joins $`10+((i+2)\bmod 10)`$. This is the dodecahedral graph.
Assign coordinates as follows.

| vertex | x | y | vertex | x | y |
|---:|---:|---:|---:|---:|---:|
| 0 | -38 | -152 | 10 | -138 | -652 |
| 1 | -19 | -57 | 11 | -3 | -9 |
| 2 | -12 | -22 | 12 | -112 | -222 |
| 3 | -11 | -17 | 13 | -8 | -14 |
| 4 | -26/5 | 12 | 14 | 608/91 | 6498/91 |
| 5 | 3 | 12 | 15 | 1 | 4 |
| 6 | 4 | 12 | 16 | 104 | 312 |
| 7 | 5 | 12 | 17 | 2 | 6 |
| 8 | 18 | 12 | 18 | 11650/361 | 9484/361 |
| 9 | -2 | -8 | 19 | 0 | 0 |

Six lines are $`y=5x+38,\ y=4x,\ y=3x,\ y=2x+2,\ y=x-6,\ y=12`$.
The three remaining lines are the sides of the triangle with vertices
10, 12, 16. The other fifteen points are exactly the pairwise
intersections of the six inner lines. The twenty internal graph edges
are selected segments between consecutive intersections on those lines.
The five outward edges run from the designated inner vertices along
extreme rays of the inner lines to the triangle. Vertices 14 and 18
subdivide two of the triangle sides, completing the outer pentagon
$`10,12,14,16,18`$.

### Certification

Run the standard-library verifier `checks/dodecahedron-nine-lines-replay.py`.
It uses exact fractions, verifies every edge against the nine support
lines, rejects any vertex on an edge to which it is not incident, and
uses the orientation determinant for every pair of disjoint edges.
Incident edges cannot overlap or meet again, since they are straight and
no graph vertex may lie on the other edge.

The discovery screen enumerated simple six-line sweep orders, found
arrangement graphs containing the dodecahedron minus a facial pentagon,
and selected outward rays in the required circular order. That search
is not needed for the proof: the displayed rational witness and the
published lower bound suffice.

**Novelty boundary.** The question and prior bounds are credited to the
original authors. The exact nine-line rational drawing is our contribution in this clause.
Indexed searches of the question, problem registry P2898, graph-drawing
literature, and public GitHub/Lean sources found no earlier nine-line
construction. This is an internally replayed result, not an external
priority determination.

## 2. Icosahedron

The upper bound fifteen is the published
[Kryven–Ravsky–Wolff drawing, Figure 6(a)](https://arxiv.org/pdf/1709.06965#page=8)
(Figure 5(a) in the experimental HTML numbering; Table 2 lists it as the upper bound for $`\rho^1_2`$ and $`\rho^1_3`$; KRW's lower bound 13 is Proposition 7(e) of the PDF).
We prove that no crossing-free straight-line drawing is covered by
fourteen lines. An exact finite replay tests a relaxation over line
incidences and oriented pencil rays only; it uses no numerical
geometry or unproved realizability assumptions.

### 2.1 Compulsory pencil lines and finite encoding

Write $`A,B,C`$ for the vertices of the outer face in counterclockwise
order. It is a triangle: the icosahedral graph is a 3-connected
triangulation with 12 vertices and 30 edges, and every plane embedding
has triangular faces by Euler's formula. Icosahedral symmetries
are transitive on its ordered faces. Its embedding is unique up
to reflection and choice of outer face by Whitney's theorem; the
specific rotation used in the replay is also reconstructed by
orienting neighboring triangular faces consistently.

The outer sides use three distinct lines and support no inner edge:
all other vertices lie strictly inside the outer triangle.
Each corner has three more incident edges, on three distinct
lines, because none can overlap another or leave the triangle.
No such line through one corner can also go through another corner
(the corresponding line is already an outer side).
Thus there are nine compulsory pencil lines, and at most two other
lines available to inner vertices if the total is fourteen.
The replay keeps two labeled extra lines even if a putative drawing
does not use both.

Label the pencils in the corner order $`A,B,C`$, giving each of
its three lines their counterclockwise order within the triangle.
For each inside vertex $`v`$, assign the set $`S_v`$ of support
lines of its incident edges. These assignments must satisfy:

1. Each of the five incident edges consumes a ray, so
   $`3\le |S_v|\le5`$. At most one line from each pencil can
   contain $`v`$. Spokes to the three corners give fixed members of
   $`S_v`$.
2. No pair of distinct interior vertices can have two distinct
   shared lines. If they are adjacent, their sets have exactly one
   shared line, which is the support of their edge.
3. At a vertex a line may support at most two incident edges.
   If a line supports two, they must be opposite rays, so their
   edges cannot be consecutive in the rotation of the five edges.
   Consecutive edges belong to a triangular face and cannot make
   a straight angle. If two lines each support two edges, their
   edges alternate in the rotation. Every member of $`S_v`$ must
   actually be used.

These are deliberately only necessary tests, not purported
sufficient conditions for a geometric drawing. The consecutive-edge
test uses the 5-cycle of neighbors (the five faces at a vertex).

### 2.2 The additional oriented-ray test

Direct each pencil line toward its corner, and give each extra line
either of its two orientations. Every supported edge has opposite
direction signs at its two interior endpoints. An outer spoke points
toward its corner when viewed from its interior endpoint. No two edges
at a vertex can use the same oriented ray of one line.

At any strictly interior point, the six directed pencil rays, if
present, have the following fixed counterclockwise order:

```math
A_{\mathrm{toward}},\quad C_{\mathrm{away}},\quad
B_{\mathrm{toward}},\quad A_{\mathrm{away}},\quad
C_{\mathrm{toward}},\quad B_{\mathrm{away}}.
```

To see this, the three rays toward $`A,B,C`$ appear in that order,
with each successive angle strictly smaller than $`\pi`$.
The positive barycentric coordinates give a positive relation
between the three displacement vectors to the corners, so the
ray opposite any one of them lies strictly between the other two.
This gives the indicated interlacing. Therefore the subsequence
of the vertex rotation formed by its edges on pencil lines must
agree, cyclically, with the corresponding subsequence of this
six-ray order. Edges on the extra lines are ignored in this rotation
test, but their endpoint directions must still be opposite.

### 2.3 Exact enumeration and scope

The standard-library replay `checks/icosahedron-pencil-lower-bound-replay.py` (run `python checks/icosahedron-pencil-lower-bound-replay.py 2` from this entry directory to exclude both extra lines; the default run without argument `2` does not)
generates the graph as the two pentagonal rings joined to a north and
a south pole. It takes the outer triangle to be the north pole and
two successive vertices of the first ring. It orients all 20 triangles
from the chosen outer triangle and reconstructs the five-neighbor
rotations and the three fixed spokes at each corner.

First enumerate all possible $`S_v`$ from conditions 1–3. During this
search, choices are excluded only for a pair of shared lines at distinct
points, an adjacent pair without its required shared line, or a failure
of one of the local line tests. All are monotone obstructions for a
partial assignment; at a complete assignment the script checks that
every member is used. It orders branching by the number of remaining
options and retains every option. This finds 432 assignments with two
extra lines (109,089 visited states, not 109,089 final drawings).
There are already zero with one extra line before the rotation test.

For each of those 432 assignments, enumerate the local direction
states (at most $`2^5`$ per vertex) satisfying the directed-pencil
order, the fixed spoke directions, and the distinct-ray condition.
Every candidate already has at least one vertex with no permissible
local direction state. Global endpoint sign matching is not needed
to reach the contradiction. Thus there cannot be a
fourteen-line drawing, and the published fifteen-line drawing is optimal.

The search covers all possible geometric drawings: the only
discretization is labeling the nine forced pencil lines and the two
arbitrary extra lines, and every elimination rule follows from the
necessary conditions just proved. In particular it allows concurrent
lines, incidental lines through unused vertices, parallel lines, and
any non-pseudoline realizability issues; none is silently assumed away.
Any drawing on fewer lines can be padded with unused extra lines.

A separate C++ incidence enumerator reproduced the 432 candidates,
and a separate Python state filter using the rotation of a Tutte
embedding gave zero survivors independently of the replay's face-based
rotation calculation. The results are computational combinatorial
certificates, not a heuristic placement search.

**Novelty boundary.** The previous published lower and upper bounds
were 13 and 15. The exclusion of 13 and 14 closes the gap. A March–July
2026 registry trail listed the question as unresolved; indexed searches
of the authors, problem number, graph-drawing literature and public
formalization repositories did not reveal a matching prior lower
bound. The published upper drawings are not claimed as new.

### 2.4 Independent exact upper certificate

In addition to the prior published upper bound, there is a small new
rational witness with the same graph numbering as the lower-bound replay.
Use these twelve coordinates and the edges defined in
`checks/icosahedron-fifteen-witness-replay.py`.

| vertex | x | y | vertex | x | y |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 6 | 7/19 | 84/209 |
| 1 | 1 | 0 | 7 | 14/107 | 77/107 |
| 2 | 0 | 1 | 8 | 7/29 | 14/29 |
| 3 | 14/135 | 77/135 | 9 | 21/73 | 28/73 |
| 4 | 7/43 | 14/43 | 10 | 77/181 | 56/181 |
| 5 | 77/221 | 56/221 | 11 | 119/339 | 140/339 |

The verifier checks all 30 edges, vertex-on-edge exclusions and
disjoint-edge crossings with rational arithmetic, and counts exactly
fifteen distinct edge support lines. This is also a positive control
for the lower-bound program: allowing three extra lines, the exact
witness passes both its incidence and directed pencil order tests.

## 3. The icosahedron also requires fifteen lines in three-space

This is a supplementary strengthening. Planar drawings are already
covered, so suppose a noncoplanar straight-line drawing is covered by
at most fourteen lines, and select four affinely independent extreme
points $`A,B,C,D`$ of its convex hull. At each extreme point its five
incident edges require five different lines: if a line supported two
incident edges on both rays, the vertex would not be extreme; on the
same ray the edges would overlap. A line supports incident edges at
at most two of these four points and their support sets can overlap
in at most one line per pair, the line joining them.

The resulting lower bound $`20-\binom42=14`$ is the counting argument
from Kryven–Ravsky–Wolff. Equality forces all six connector lines
between the selected corners to occur in both relevant corner support
sets. All fourteen lines are in those four sets. Apart from the six
connector lines, there are exactly two more lines at each corner.
There is no fifth extreme vertex: its five incident supports would
each have to join it to one of the four selected corners, giving at
most four different lines. Hence the convex hull is their tetrahedron.

A graph vertex in the relative interior of an edge $`AB`$ of the
tetrahedron is impossible. The only possible supports there are $`AB`$
and at most one line from each of $`C,D`$, since a line meeting two
points of $`AB`$ is $`AB`$ itself. A line other than $`AB`$ can have
an incident graph edge on only one ray at that vertex: a line having
points of the tetrahedron on both rays would have to lie in the two
supporting face planes through $`AB`$, hence in $`AB`$ itself.
The maximum number of edges at that vertex would therefore be four
(two from $`AB`$ and at most one each from $`C,D`$), not five.

Every one of the eight non-extreme graph vertices is consequently
off the six connector lines and needs at least three of the eight
remaining lines. These lines occur in four two-line pencils at the
corners. No two lines from one pencil meet again away from its corner.
There are exactly $`\binom42\cdot 2^2=24`$ pairs from different pencils.
Every non-extreme vertex consumes at least three such pairs, and
different vertices consume disjoint pairs, so all 24 pairs must
intersect. But the two lines at $`A`$ span a plane. Each line from
another corner intersects the two $`A`$-lines in distinct points,
so it lies in that plane. Therefore $`B,C,D`$ also lie in the plane,
contrary to affine independence. This rules out fourteen lines
in noncoplanar drawings as well. The planar fifteen-line witness
gives the matching upper bound.

## Prior work and what is new

- Bounds $`9\le\rho^1_2(D)\le10`$ and $`13\le\rho^1_2(I)\le15`$, the fifteen-line icosahedron drawing, the nine-line lower-bound argument for the dodecahedron and the $`20-\binom42`$ counting for spatial icosahedron drawings are Kryven–Ravsky–Wolff (JGAA 2019, arXiv:1709.06965), the source of the question; the intervals are repeated in Kryven's 2022 dissertation (Table 3.3).
- New here: the nine-line rational dodecahedron drawing (closing $`\rho^1_2(D)=9`$), the computer-assisted exclusion of 14 lines for planar icosahedron drawings, the rational fifteen-line icosahedron witness, and the spatial argument raising $`\rho^1_3(I)`$ from 14 to 15. Searches of arXiv, Zenodo, MathOverflow and the web (recorded in the review report) found no earlier determination of either value; this is a negative search result, not a priority certificate.

## Reproducibility

Theorem-critical computations (the proof depends on them): the exact check of the nine-line dodecahedron drawing and the icosahedron exclusion **with two extra lines**. The fifteen-line witness check is supplementary (the upper bound 15 is published). Standard library only; from this entry's directory:

| command | role | expected last line | time |
|---|---|---|---|
| `python3 checks/dodecahedron-nine-lines-replay.py` | THEOREM-CRITICAL (upper bound 9) | `All 540 edge–other-vertex and 375 disjoint-edge intersection tests passed.` | < 0.1 s |
| `python3 checks/icosahedron-pencil-lower-bound-replay.py 2` | THEOREM-CRITICAL (no drawing on ≤14 lines) | `extra lines=2; states=109089; candidates before radial rotation=432; survivors=0` | ≈ 20 s |
| `python3 checks/icosahedron-pencil-lower-bound-replay.py` | sanity (one extra line, i.e. ≤13 lines) | `extra lines=1; states=1994; candidates before radial rotation=0; survivors=0` | < 1 s |
| `python3 checks/icosahedron-fifteen-witness-replay.py` | sanity (rational 15-line witness) | prints `15 supports; all incidence and planarity checks passed` and the coordinates | < 0.1 s |

The C++ incidence enumerator and the Tutte-embedding filter mentioned in §2.3 are not bundled.

### Additional public formalization and source check

[Left to Solve's Lean theorem](https://lefttosolve.com/p/mo-302928) proves the existence of exact least values somewhere in the **already published intervals**, not that those values are 15 and 9. The original [statement pull request](https://github.com/lefttosolve2/open-math-agents/pull/122710) explicitly says the exact values remain open. Accordingly that merged Lean record is not an earlier solution to the exact numerical question. [Kryven's dissertation](https://myroslavkryven.gitlab.io/website/papers/kryven2022optimizing.pdf), Table 3.3 and Figures 3.5–3.6, still gives the same intervals and a 10-line dodecahedral drawing; one isolated extracted caption “9 segm. / lines” belongs to the octahedron. The calculation of exact values above is not a Lean formalization.
