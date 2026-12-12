---
id: Wave 15.6
rank: 116
path: results/graphs-and-algorithms/wave-15-6-representative-map-spanning-trees/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — hardness and no-FPTAS gap imported from Fraser's vertical-pair 2-GMST (PhD thesis, Waterloo 2012, Thm 10.1); new is only the point-contact fan embedding into maps
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Correct and faithful answer to CCCG 2025 open problem Q6 (NP-hard, no FPTAS), but it is a short transfer — a common-apex fan makes all marked regions pairwise point-adjacent, so the map problem contains Fraser's Euclidean 2-GMST; credit made precise.
---

## 1. Statement reviewed

Map = rectangle subdivided by finitely many segments; special points in regions; G_m joins special
points of regions sharing a boundary point; minimize the Euclidean weight of a tree with exactly one
selected point per nonempty region and edges only between adjacent regions. Claim: the optimization
and threshold-decision versions are NP-hard (with inverse-polynomial promise gap, hence no FPTAS
unless P = NP) even when the subdivision is into convex polygons, every marked region is a triangle
with exactly two interior special points, and marked closures pairwise meet in a single common
vertex. Source: CCCG 2025 open problems, Question 6 (Rafiey), PDF page 5 (opened): "find a
representative spanning tree of minimum total weight. What is the computational complexity of this
problem?", with adjacency "share a boundary point". The entry answers the question as posed
(general maps, point contact) and explicitly does not cover side-only adjacency, bounded contact
multiplicity or unit squares (where the source notes a PTAS). Scope line accurate. The catalog
summary says "existence decision", which misdescribes the result (request below).

## 2. Correctness

Read in full. §1: perturbation — each point moves < g/(32N) (rational rounding plus a common
per-pair horizontal offset chosen among N+1 rationals avoiding the ≤ N−1 used abscissae), each
edge changes by < g/(16N), each tree by < g/16, so a threshold at the midpoint between consecutive
optimum values (separated by g = 1/n') still separates with margin ≥ 7g/16; when the baseline is
irrational any rational within g/16 of the midpoint serves (the baseline is a polynomial-size sum of
square roots, computable to polynomial precision) — implicit in the text, not an error. §2: the
fan — ray deviation |x_i|(B−y)/(H+y) < 2M²/(H−M) < ρ/2 by H > M + 4M²/ρ, so both points are
strictly inside R_i; bases (on the top side y = B = M of the rectangle) are disjoint, so the
triangles meet exactly at O; the subdivision consists of marked triangles, blank triangles and two
convex side quadrilaterals; O(N) segments, polynomial bit length. Point contact at O makes G_m
restricted to selections complete, so every selection's optimum is its Euclidean MST, i.e. the
2-GMST objective. No-FPTAS: ε < g/(16 max(1,U)) gives additive error < g/16. All correct.

## 3. Edge cases and hypotheses

N = 1 (ρ = 1, trivial); pairs sharing an abscissa in Fraser's construction (root column) are the
reason for the perturbation — handled. Within-pair distinctness preserved (vertical pairs, common
horizontal shift). Hypotheses of Fraser's Thm 10.1 (polynomial coordinates, gap 1/n', n' ≤ 2m)
checked in the thesis text.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| CCCG 2025 Open Problems, Q6 (Rafiey) | source | opened, PDF p. 5, full text of Q6 read |
| R. Fraser, PhD thesis, Waterloo 2012, Thm 10.1, §10.4 (p. 140) | imported reduction, gap 1/n' | opened (UWSpace PDF; the core.ac.uk link returns 403 here); theorem and gap paragraph read |
| Feremans–Grigoriev–Sitters, 4OR 4 (2006) 319–329 | distinction (complete graph) | 2004 Maastricht working paper opened: "We assume that the graph is complete"; journal version not accessed |
| Mirzanezhad–Rafiey, CCCG 2025 | adjacency model, PTAS | opened, §1 read; it describes FGS as hardness "even if non-empty clusters are connected", but FGS's model has the complete graph |
| Kachooei–Davoodi–Tayebi, ICCG 2018 | (added, as reported by Mirzanezhad–Rafiey) NP-hard/no FPTAS for 2-point clusters with equal y | not accessed |
| Bhattacharya–Čustić–Rafiey–Rafiey–Sokol, arXiv:1507.04438 | checked for map-model hardness | opened; complete-graph model only |

## 5. Prior work

Queries: arXiv `all:"generalized minimum spanning tree"`, `abs:"representative spanning tree"`,
`all:"spanning trees of maps"`, `au:Rafiey`, `au:Mirzanezhad`, `abs:"minimum spanning tree" AND
abs:clusters AND abs:NP-hard AND abs:adjacent` (by date to Dec 2026); web searches for the CCCG Q6
title/author and for solutions; Zenodo `"representative spanning tree"`, `"generalized minimum
spanning tree"`, `CCCG 2025 open problem`. No answer to Q6 found. The hardness itself is Fraser's
(and Kachooei et al.'s), and the map embedding is a one-step observation exploiting point contact.
Classification NEW-EXTENSION (extension of the 2-GMST hardness to the map model). Worth noting for
the coordinator: the source question likely intends maps of bounded contact (it mentions unit
squares); the entry's answer depends essentially on unbounded point-contact multiplicity, which it
states.

## 6. Reproducibility

No computation (pure proof). Nothing to run.

## 7. Changes made

- 68a1f71 [Wave 15.6] Make the imported-hardness credit precise and add a stable thesis link
- (this commit) [Wave 15.6] Add review report

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` scope text: replace "The stated existence decision is NP-hard via a convex-fan construction that preserves the required adjacencies." by "Minimum representative spanning tree is NP-hard with no FPTAS under the point-contact rule: a common-apex fan makes all marked regions pairwise adjacent, embedding Fraser's vertical-pair Euclidean 2-GMST hardness (thesis 2012, Thm 10.1); side-adjacency, bounded-contact and unit-square cases remain open."
- Rank 116 looks somewhat high for a one-step transfer of a known hardness result; suggest moving it down modestly (coordinator's call).
