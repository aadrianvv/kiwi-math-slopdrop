---
id: Wave 9.2
rank: 96
path: results/graphs-and-algorithms/wave-9-2-degree-monotone-asymptotic-proof/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — open clause of Caro–Lauri–Zarb Problem 7 (2014/2015), restated as Problem 14 in the 2021 DS19 survey; their lemmas and upper bound credited
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The lower bound h(n,5) ≥ (7n−15)/6 is correct (all structural exclusions and the charge count checked), so with the authors' Proposition 2.8 h(n,5) = 7n/6 + O(1), answering the asymptotic clause of Problem 7; statement, conventions and credits added.
---

## 1. Statement reviewed

mp(G) = maximum number of vertices of a degree-monotone path (degrees in the current graph);
G is 5-saturated if mp(G) ≤ 4 and mp(G+e) ≥ 5 for every nonedge e; h(n,5) is the minimum number of
edges. Claim: every 5-saturated graph on n vertices has ≥ (7n−15)/6 edges; with the authors'
Proposition 2.8 (≤ (7n+c)/6, c ≤ 35, n ≥ 8), h(n,5) = 7n/6 + O(1). Source: arXiv:1409.5213v1 §4,
Problem 7: "Determine h(n,5) exactly. In particular, is it true that h(n,5) = 7n(1+o(1))/6?"
(opened). The convention (vertices, not edges) was checked against the paper (mp(K_{1,n−1}) = 2,
mp(P_3□K_2) = 4) and the 2021 survey, which says "number of vertices". The entry answers the
"in particular" clause, not the exact value, and says so: the scope is accurate. The file had no
Scope & Prior-Work Credit line; added, with a quoted statement.

## 2. Correctness

No Lean. Read the whole argument and checked in full each exclusion:
- No component of order ≤ 2 (authors' argument, re-checked: joining to a global maximum-degree
  vertex w makes w the unique maximum, so any new monotone path ends at w with ≤ 3 vertices); no
  tree component of order ≥ 3 (an internal edit only changes that component, so it would be a
  saturated tree, hence a star by Cor. 2.3, and star + e has no 5-vertex path).
- Leaves: non-tree component with a leaf has Δ ≥ 3; Lemma 2.2 inside the component forces a
  unique maximum-degree vertex adjacent to the leaf; joining two leaves yields monotone paths of
  ≤ 3 vertices (the unique maxima stop every extension). n_1 ≤ 1.
- Degree-2 structure: cycle components (C_≥5 impossible, C_4 has an internal nonedge, at most
  one triangle: joined triangles give ≤ 4); run ends attach to degree ≥ 3 (a leaf's neighbour has
  degree ≥ 3); runs ≤ 3; two 3-runs excluded by joining centres (≤ 3-vertex paths).
- Exceptional cubics: two of them not attached to the 3-run, joined, give ≤ 4-vertex paths (at
  most two degree-2 predecessors; leaf predecessors only shorten; nothing continues past a
  degree-4 vertex). At most 2 + 1 = 3 exceptional cubics.
- Charging: non-exceptional cubic ≤ 2 incidences, no 3-run (2,2,2,3,≥3 would be monotone), so
  ≤ 4; exceptional ≤ 9; degree d ≥ 4 ≤ 2d, plus ≤ 2 excess from the 3-run; total
  n_2 ≤ 2n_3 + Σ_{d≥4} d n_d + 8.5 + 3 ≤ Σ_{d≥3}(3d−7)n_d + 11; then 6m − 7n = Σ(3d−7)n_d ≥ −4 − 11.
No issue found. The proof does not use n ≥ 8 (that is for the upper bound only).

## 3. Edge cases and hypotheses

Small n: by brute force over the networkx graph atlas (all graphs on 3–7 vertices, scratch
script, not bundled) the 26 5-saturated graphs all satisfy n_0 = 0, n_1 ≤ 1, the n_2 inequality,
≤ 3 exceptional cubics and 6m ≥ 7n − 15. Also re-checked by brute force that P_3□K_2, K_5−e, K_4
and every disjoint union of two of them are 5-saturated (Prop. 2.8's building blocks), so the
upper bound used is sound.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Caro–Lauri–Zarb, arXiv:1409.5213 (DMGT 35(3) (2015) 557–569, doi:10.7151/dmgt.1817) | Problem 7; Lemma 2.2; Cor. 2.3; Thm 2.4 argument; Prop. 2.8 | arXiv v1 opened, all read; journal data via Crossref and the survey (journal PDF not opened; numbering there not checked) |
| Currie–Faudree–Faudree–Schmitt, EJC DS19, 2nd ed. 2021 | Problem 14 restatement | opened, §Additional topics read |

## 5. Prior work

Queries: arXiv API `abs:"degree monotone"`, `all:"degree monotone path"`, `abs:"monotone path" AND
abs:saturat*`, `abs:"degree monotone" AND abs:saturation`; Crossref for the published version;
the DS19 survey (2021) section on degree-monotone saturation. Found only the CLZ trilogy (2014),
Ramsey numbers for degree monotone paths (2015/2017), and Caro–Tuza arXiv:2612.16388 (Dec. 2026,
Turán-type g(n, r+1), not saturation). The survey records the problem as open in 2021. No earlier
lower bound beyond h(n,k) ≥ n. NO-EARLIER-MATCH; all reused lemmas are the authors' and credited.

## 6. Reproducibility

No computation in the proof; nothing bundled; nothing to replay. Sanity probes above were run in
a scratch directory only.

## 7. Changes made

- b030af1 [Wave 9.2] Add statement with conventions, scope/credit line and prior-work section
- (this commit) [Wave 9.2] Add review report

## 8. Open gaps and coordinator requests

No gaps. Shared-file request — `catalog.tsv` credit column (currently empty): "Upper bound
7n/6 + O(1) (Prop. 2.8), leaf lemma, saturated-tree characterization and small-component step are
Caro–Lauri–Zarb's; new is the matching lower bound (7n−15)/6. Problem restated as Problem 14 in the
2021 DS19 survey; exact h(n,5) open." Rank 96 seems fine.
