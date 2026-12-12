---
id: Wave 58.3
rank: 132
path: results/discrete-geometry-and-tilings/wave-58-3-platonic-line-cover-numbers/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — bounds 9..10 and 13..15 from Kryven–Ravsky–Wolff JGAA 2019 (source of the question); no later determination found
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The line-cover numbers 9 (dodecahedron) and 15 (icosahedron, planar and spatial) are correct; the exact nine-line drawing and the 14-line exclusion were replayed (the latter needs argument 2, ~20 s), the exclusion code was read and its rotation convention checked against a real drawing; citations to KRW renumbered and the replay documented.
---

## 1. Statement reviewed

$\rho^1_2(G)$ = minimum number of lines covering a crossing-free straight-line plane drawing of $G$. Claim: $\rho^1_2(D)=9$, $\rho^1_2(I)=15$; supplementary $\rho^1_3(I)=15$. Source: MO 302928 (Lviv Scottish Book, 16 Jun 2018; problem of Wolff and Ravsky, 13 Oct 2017), opened via the SE API: asks exactly these two planar values, bounds $(13\dots15)$, $(9\dots10)$; no answers; comments only (Ravsky points to KRW). The entry answers the whole question. Statement block added to the file.

## 2. Correctness

- Dodecahedron: lower bound is KRW Prop. 7(d) (PDF v3; "4.1(d)" in the HTML rendering), read: planar cases (convex outer, nonconvex quadrilateral, pentagon) and spatial case all give $\ge9$. Upper bound: exact rational drawing; replay code read — checks the graph is $G(10,2)$, each edge lies on exactly one of the nine lines, no vertex on a non-incident edge (540 tests), no crossing/touching of disjoint edges (375 tests), exact `Fraction` arithmetic. This suffices for a crossing-free drawing (adjacent overlapping edges would put an endpoint on the other edge).
- Icosahedron lower bound (§2.1–2.3): read in full. Outer face is a triangle (unique embedding, all faces triangles); nine pencil lines are forced and distinct from the three sides and each other; ≤2 extra lines. Necessary conditions 1–3 and the six-ray order $A_t,C_a,B_t,A_a,C_t,B_a$ (checked by hand from positive barycentric coordinates) are valid. Code read: domains enumerate all $S_v$ (≤1 line per pencil, any subset of extras, size 3–5, spokes forced); search with MRV branching keeps every option; pruning rules are monotone; final check "every member used"; radial test enumerates all $2^5$ local sign patterns with spokes pointing to corners and distinct oriented rays. Labelling of the pencils is forced by the spoke order, not a WLOG. Reviewer check (scratch script, not bundled): the replay's combinatorial rotation `order[v]` coincides with the geometric counter-clockwise order of neighbours in the rational 15-line witness for all 12 vertices, so the orientation convention of the radial test is right. Automorphisms are transitive on ordered outer faces (both orientations), so fixing the outer face $(0,1,2)$ with $A,B,C$ counter-clockwise loses nothing.
- §3 (spatial): read in full; the equality analysis (all six connectors shared, no fifth extreme vertex, no graph vertex inside a tetrahedron edge via the tangent-wedge argument, 8 vertices × 3 pairs = 24 pairs forcing coplanarity) is correct.

## 3. Edge cases and hypotheses

Drawings with fewer than 14 lines are covered by padding (the search with two extras allows unused extras). Concurrent/parallel lines and lines through unused vertices are allowed by the relaxation. Dodecahedron in 3D: KRW's lower bound already covers spatial drawings, so $\rho^1_3(D)=9$ too (added to the statement).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 302928 | question | opened (API: body, comments) |
| Kryven–Ravsky–Wolff, arXiv:1709.06965v3 = JGAA 23(2) 371–391 (2019) | Prop. 7(d) lower bound 9; Prop. 7(e) 13; Table 2 / Fig. 6(a) 15-line drawing | opened PDF, proofs (d),(e) read; journal metadata via Crossref |
| Kryven dissertation (2022), Table 3.3 | intervals still open | opened PDF, grep of dodecahedron/icosahedron passages |
| Left to Solve mo-302928 (2026-12-07, agent of @julianibarz) | Lean statement only asserts existence within the published intervals | page opened; Lean statement quoted there matches the file's description. GitHub (PR link) not reachable from this environment; not checked |
| Whitney uniqueness of embedding | outer face is a triangle | standard |

## 5. Prior work

Queries. Zenodo API (newest, 25): `icosahedron AND lines AND drawing` (0), `dodecahedron AND "nine lines"` (0), `"line cover" AND icosahedron` (0), `"Lviv Scottish Book" AND icosahedron` (0), `"few lines" AND dodecahedron` (1, unrelated), `"line cover number"` (0), `"straight-line drawing" AND icosahedron` (0), `Ravsky AND Wolff` (1, unrelated), `icosahedron AND "fifteen lines"` (0), `icosahedron AND lines AND cover` (5, unrelated), `"Scottish Book" AND drawing` (1: Jambula, noncrossing layered drawings — unrelated), `"302928"` (3, unrelated), `title:icosahedron`, `title:dodecahedron` (nothing relevant). arXiv API (date-sorted): `abs:"few lines" AND abs:drawing`, `abs:icosahedron AND abs:lines AND abs:drawing`, `abs:dodecahedron AND abs:"line cover"`, `abs:"line cover number"`, `abs:"line cover"`, `au:Ravsky`, `au:Kryven`, `au:Wolff_Alexander AND abs:lines`, `abs:"segment number" AND abs:platonic`, `abs:"platonic" AND abs:"few lines"` — closest: Chaplick et al. 1607.01196, Biedl et al. "Line and plane cover numbers revisited" 1908.07647 (no Platonic values), Eppstein 1903.05256; none determines these values. Web: "line cover number icosahedron dodecahedron … Wolff Ravsky problem solved" — KRW poster/paper only. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

From the entry directory (times measured here): `python3 checks/dodecahedron-nine-lines-replay.py` → exit 0, 0.04 s, expected lines. `python3 checks/icosahedron-fifteen-witness-replay.py` → exit 0, 0.03 s. `python3 checks/icosahedron-pencil-lower-bound-replay.py` → exit 0, 0.28 s, `extra lines=1; states=1994; …; survivors=0` (this is the baseline run, i.e. only ≤13 lines). `python3 checks/icosahedron-pencil-lower-bound-replay.py 2` → exit 0, 19.7 s, `extra lines=2; states=109089; candidates before radial rotation=432; survivors=0` — the theorem-critical case. The no-argument default does not establish the claim; the file already said so and now has a replay table stating roles, commands and expected output. The C++ enumerator and the Tutte-embedding filter mentioned in §2.3 are not bundled (not needed).

## 7. Changes made

- c85541d [Wave 58.3] Quote the source, fix KRW citation numbering, add prior-work and replay sections

## 8. Open gaps and coordinator requests

No gap. `review/replay-baseline.tsv` runs the lower-bound script without argument; the theorem-critical command is `… icosahedron-pencil-lower-bound-replay.py 2` (≈20 s) — worth recording in `ARCHIVE-REQUESTS.md` §C / the replay harness. `catalog.tsv` scope column could read: "Answers MO 302928 (Wolff–Ravsky, Lviv Scottish Book): line-cover numbers 9 (dodecahedron, rational nine-line drawing) and 15 (icosahedron, computer-assisted exclusion of 14 lines; also 15 in 3-space). Bounds 9..10, 13..15 and the 15-line drawing: Kryven–Ravsky–Wolff, JGAA 2019." Rank looks fine.
