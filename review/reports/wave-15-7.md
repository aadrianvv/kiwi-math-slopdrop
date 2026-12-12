---
id: Wave 15.7
rank: 24
path: results/discrete-geometry-and-tilings/wave-15-7-disjoint-convex-curve-support/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: PARALLEL-WORK — same theorem in He, Zenodo 10.5281/zenodo.25036636 (created 10 Dec 2026), with a smaller size exponent; line–face obstruction prior (Cano–Tóth–Urrutia Obs. 1; Grünbaum–Walther; Chaplick et al. 2020)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: O(k^6) lines cut any k disjoint convex supports into cells where the hulls form a chain, so a recursively non-Hamiltonian triangulation with k+1 nested triangles per leaf has no drawing on k disjoint convex curves; the argument is correct, only exposition and credit were added.
---

## 1. Statement reviewed

CCCG 2025 open problems, Q5 (opened; PDF p. 4, verbatim): "Does there exist a constant $k$
such that every planar graph admits a straight-line plane drawing in which all vertices lie
on the union of $k$ pairwise disjoint convex curves?" Convex curve = connected subset of
the boundary of a convex set (Eppstein's definition in arXiv:2508.17549 minus smoothness).
Theorem: for every $k\ge1$ there is a simple maximal planar graph with $O(k^D)$ vertices,
$D=1+6\log45/\log(45/44)$, with no straight-line plane drawing whose vertices lie on $k$
pairwise disjoint convex curves. This answers Q5 "No". It does not address the version
with intersecting curves (Eppstein GD 2025 conclusion), as the file says.

## 2. Proof read

1. *Clipping to compact arcs and hulls.* OK. For a compact arc $A$ of $\partial C$
   ($C$ convex), $A\subset\partial\,\mathrm{conv}(A)$ and $\partial\,\mathrm{conv}(A)=A\cup$ chord
   (conv$(A)$ is $C$ cut by the chord line); collinear/one-point arcs replaced by lines;
   retained arcs remain disjoint; distinct arcs give distinct hulls.
2. *$I=\partial K_i\cap\partial K_j\subseteq$ chords; at most four points/segments.* OK
   (chord meeting the other hull's interior meets its boundary in ≤2 points; otherwise the
   intersection is convex). Added this justification.
3. *Claim (nested or interior-disjoint in each cell).* OK. Re-derived: the exit point lies
   in $\partial K_j\cap\mathrm{int}K_i\cap U$; $\partial S\setminus I$ splits into the relatively
   open sets $\partial S\cap\mathrm{int}K_j$, $\partial S\cap\mathrm{int}K_i$; two components ⇒ $I$
   has ≥2 components ⇒ the arc's endpoints $a\ne b$ are endpoints of pieces of $I$, so line
   $ab$ is in the arrangement; the two arcs of $\partial S$ cut by $a,b$ lie in opposite closed
   half-planes (or one lies on $ab$ when $ab$ supports $S$), and points of open cells avoid
   $ab$. Added the missing sentences.
4. *Separating lines; chain in refined cells; $L=O(k^6)$.* OK; nonempty clipped sets have
   interior because $K_i=\overline{\mathrm{int}K_i}$ and $U$ is open.
5. *Consequence (≤k nested triangles per cell).* OK. Largest hull containing a vertex of
   the outer triangle contains the triangle; interior points of the triangle within the cell
   are interior to it and all larger/equal clipped hulls; each further triangle descends a
   strict level.
6. *Tutte dual $H$ ($f=45$) and line obstruction.* OK. Recomputed Tutte graph counts
   (46 V, 69 E, 25 F; dual 25 V, 46 triangular faces). The line's face sequence (outer,
   $F_1..F_{45}$, outer) would be a Hamiltonian cycle in Tutte's graph. Perturbation keeps
   open intersections. This is Cano–Tóth–Urrutia Observation 1 (opened).
7. *Recursion and Whitney.* OK. Each copy of $H$ is drawn inside its outer triangle in at
   least the three bounded patches; a line meets ≤$(f-1)^d$ leaf interiors by induction.
8. *Nested insertion and the count.* OK; annulus triangulation with 6 triangles; graph stays
   simple maximal planar; size $O(kf^d)=O(k^{1+6\log f/\log(f/(f-1))})$ recomputed.

## 3. Edge cases and hypotheses

- Unbounded convex curves (lines, parabolas, two rays), closed curves, curves containing
  segments, curves through one assigned vertex: all handled by the clipping step.
- Two closed curves: $I=\emptyset$, hulls nested or disjoint — consistent with the Claim.
- Identical clipped sets in a cell: treated as one level.
- $k=1$ included. The constant $C$ in $L_*\le Ck^6$ is explicit (≤28 lines per pair, plus
  $O(k)$ chord lines; cells of an $m$-line arrangement ≤ $1+m+\binom m2$).
- The theorem needs only the vertices on the curves; edges arbitrary straight segments —
  matches Q5.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| CCCG 2025 Open Problems (Akitaya–Kamali–Seyed-Javadi), Q5 | the question | opened, text extracted |
| Eppstein, arXiv:2508.17549 (GD 2025) | curve definition, open problem, context | opened; §1, §2, conclusion read |
| Cano–Tóth–Urrutia, untangling PDF, Obs. 1 | line through faces gives dual cycle | opened |
| Tutte 1946 | non-Hamiltonian cubic 3-connected planar graph on 46 vertices | standard; DOI not opened |
| Whitney's theorem | unique embedding of 3-connected planar graphs | standard |
| Grünbaum–Walther 1973; Chaplick et al. 2020; Eppstein 2019/2021 | credit only | via Eppstein 2025 reference list and arXiv:1903.05256 abstract |

## 5. Prior work

Queries: "planar graphs cannot be drawn vertices on k convex curves disjoint universal
point set 2026", "lefttosolve CCCG 2025 open problems Eppstein convex curves question 5",
arXiv abstract lookups (2508.17549, 1903.05256), plus the Eppstein 2025 reference list.
Nothing resolving Q5 found (the closest 2026 item, arXiv:2609.10916 on universal point
set size, is unrelated). Classification NO-EARLIER-MATCH, with the line obstruction and
amplification credited as prior; the new ingredient is the disjoint-hull cell reduction.

## 6. Reproducibility

Computation role: SANITY-ONLY. Bundled `checks/replay_disjoint_convex_curves.py` read in
full: exact rational arithmetic; it tests the Claim's key step on random transversal
polygon pairs with disjoint "arcs" (degenerate touchings skipped). Ran: PASS, 9523 pairs,
34 s. Added `checks/REPLAY.md`. No further computation is needed.

## 7. Changes made

- d4c4d6e [Wave 15.7] Quote CCCG 2025 Q5 verbatim and spell out steps of the cell claim
- 724c9f8 [Wave 15.7] Credit the line obstruction precisely and scope the answer
- 7ba455a [Wave 15.7] Add REPLAY.md for the sanity replay
- (this report) [Wave 15.7] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. Requested catalog.tsv `credit_and_scope_notes` for Wave 15.7:

> Answers CCCG 2025 Q5 (pairwise disjoint convex curves) negatively for every fixed k, with O(k^D) vertices; the non-Hamiltonian line–face obstruction and recursive amplification are prior (Cano–Tóth–Urrutia Obs. 1; Grünbaum–Walther 1973; Chaplick et al. 2020; Eppstein 2021). The intersecting-curve version (Eppstein, GD 2025) is not settled.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25036636 (record created 10 December 2026, 07:04 UTC, after this
repository's first commit), Theorem 1, answers CCCG 2025 Q5 negatively by the same scheme (chord
closure, line cuts into cells with nested convex bodies, Tutte-based recursive triangulation). It uses
$O(k^2)$ cutting lines instead of $O(k^6)$, so its vertex bound $O(k^{1+2\gamma})$,
$\gamma=\log45/\log(45/44)$, is stronger than the entry's $O(k^{1+6\gamma})$. The verdict is unchanged;
the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
