---
id: Wave 47.3
rank: 107
path: results/discrete-geometry-and-tilings/wave-47-3-smooth-unit-edge-polygon-spectrum/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends the Left to Solve Lean-checked negative answer (2026-11-29) to MO 308307 to the full spectrum; fan classification (Oda; Bogart et al. 1010.3887; Lorenz 1001.0514) classical
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Smooth lattice polygons with all edges primitive exist with exactly k edges iff k ∉ {5,7,11}; the Hirzebruch-template reduction to X = 0, Z | Y is correct and the exhaustive integer enumeration (k = 5, 7, 11) covers every fan; edits were the source quotation, replay documentation and credit.
---

## 1. Statement reviewed

(i) For k ≥ 3, a smooth lattice polygon with k edges, every edge of lattice length 1, exists iff
k ∉ {5, 7, 11}. (ii) For prescribed cyclic lattice lengths b_1..b_k ≥ 1, existence is decided
(and a witness constructed) by finitely many tests X = 0, Z | Y over Hirzebruch templates and
cyclic placements (k = 3: all b_i equal).

Source: MO 308307 (Mellon, Aug 2018; fetched via the Stack Exchange API, no answers, one comment
by A. Dall, Aug 2018) asks exactly (i) and, "more generally", existence for prescribed edge
lattice-point counts a_i = b_i + 1. The entry answers (i) completely and (ii) by a finite
decision procedure; the file now quotes both questions and says the second answer is
algorithmic, not closed-form. The catalog phrase "answering both clauses" is fair with that
qualification.

## 2. Correctness

Read in full: closure/convexity criterion (positive multiples of the rays of a complete cyclic
unimodular fan that sum to 0 trace a strictly convex smooth polygon); reduction via the fan
classification; triple encoding (x, y, z) ↦ (x, y + az) and the four base-cone parametrizations
(checked against the code: (u,v,0), (−v,u,v), (−u,−v,u), (v,−u,0), each unimodular for every a);
Z > 0 so a = −Y/Z is forced; orientation normalization; paired insertion into opposite cones
(keeps closure, smoothness and an opposite pair); explicit 9- and 13-direction lists (recomputed:
sums 0, all adjacent determinants 1, angles wind once). The recursive enumeration of smooth
subdivisions of a unimodular cone (first inserted ray is (1,1), then the two sub-cones by the
maps (u,v) ↦ (u+v,v), (u,u+v)) is complete and unique, as asserted by the Catalan count check.

## 3. Edge cases and hypotheses

k = 3 handled separately (only the P² fan; unit triangle). k = 4: square. Negative a covered
since a ∈ Z is solved for. Reflections: the template family is closed under reflection up to
cyclic rotation, so rotations suffice in `realize`.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 308307 (Mellon 2018) and Dall's comment | source questions | opened (API) |
| Bogart et al., arXiv:1010.3887, items (1)–(2) before Lemma 24 | fan classification | opened, read p. 12 |
| Lorenz, arXiv:1001.0514 (Diplomarbeit), §3 "Theorem (Tadao Oda)" | fan classification, reconstruction | opened, §3 statement read |
| Left to Solve page mo-308307 / GitHub PR 73183 | prior negative answer | page opened: Lean statement `¬ ∀ k ≥ 3, ∃ smooth unit-edge polygon`, proof accepted 2026-11-29, statement under review. github.com is not reachable from this environment; the PR itself was not opened |

## 5. Prior work

Queries: arXiv API `abs:"smooth polygons"`, `abs:"smooth lattice polygons"`, `abs:"smooth
polygon" AND abs:edge`, toric-surface/"degree one"/"invariant curve" and "smooth toric surfaces"
ample polygon (nothing relevant); web searches "smooth lattice polygon all edges primitive …
number of edges 5 7 11 impossible" and "smooth toric surface ample line bundle degree one on every
torus-invariant curve classification" (Haase–Schicho triple classification, Castryck, Reider-type
results — none on this spectrum). In toric language the question asks for smooth projective
toric surfaces with an ample L of degree 1 on every invariant curve; no classification of these
was found. Closest: the Left to Solve negative answer. NEW-EXTENSION.

## 6. Reproducibility

`cd results/discrete-geometry-and-tilings/wave-47-3-smooth-unit-edge-polygon-spectrum && python3
checks/check-smooth-unit-polygons.py` → exit 0, 0.45 s, output as recorded in the file (matches
the table: 4/48/7072 templates, 0 closed for k = 5, 7, 11). Read the code: exact integers, no
coordinate bound, template count asserted equal to [t^{k−4}]C(t)^4, closure test is exactly
X = 0 and Y % Z == 0. THEOREM-CRITICAL for k = 11 (and 5, 7); sanity for the constructions.
Added a Reproducibility section with command, output and role.

## 7. Changes made

- 3047e46 [Wave 47.3] Quote both MO 308307 questions, document the theorem-critical replay, add credit section
- (this commit) [Wave 47.3] Add review report

## 8. Open gaps and coordinator requests

None. `catalog.tsv` scope/credit column replacement: "Both questions of MO 308307 (Mellon, 2018):
exact spectrum k ∉ {5,7,11} for smooth primitive-edge polygons, and a finite decision procedure
(one divisibility test per Hirzebruch template) for prescribed cyclic lengths. Credits the
Left to Solve Lean-checked negative answer (2026-11-29, PR 73183), Oda's fan classification (via
Bogart et al. arXiv:1010.3887 and Lorenz arXiv:1001.0514). Exhaustive exact replay bundled for
k = 5, 7, 11." Rank 107 looks reasonable.
