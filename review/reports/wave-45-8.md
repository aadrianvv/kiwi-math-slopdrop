---
id: Wave 45.8
rank: 70
path: results/graphs-and-algorithms/wave-45-8-spanning-tree-leaf-cover/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — characterization = leaf-set/CDS correspondence + Kanté–Limouzy–Mary–Nourine (SIAM J. Discrete Math. 2014) Prop. 31; new are the linear necklace family and the chordal Θ(n^{1/k}) bound
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: All three sections are correct; the headline "exact characterization" is a direct reformulation of a 2014 proposition (connected dominating sets = transversals of minimal separators), now credited, while the fixed-min-degree linear family and the sharp chordal exponent 1/k are new.
---

## 1. Statement reviewed

For a finite connected simple graph G on ≥ 3 vertices with non-cut vertices X, the minimum number
of spanning trees such that every vertex of X is a leaf of one of them equals the weak chromatic
number of the hypergraph on X whose edges are the inclusion-minimal separators contained in X
(artificial edge X = V for complete G). (2) For every d ≥ 2 and every n ≥ 4d there are 2-connected
graphs of minimum degree d with cover number ⌊n/d⌋ (so Θ_d(n), with Zaimi's (n+1)/2 from the
thread as upper bound). (3) For k ≥ 2, d ≥ k, the worst case over connected chordal graphs with
connectivity ≥ k and minimum degree ≥ d is Θ_{k,d}(n^{1/k}). Source MO 99093 (Hongyang, 2012;
fetched via API, no answers): "find the minimum number N such that there exists N spanning trees
… [each non-articulation vertex] is a leaf in tree T_i"; comments (Zaimi) give N ≤ (|V|+1)/2 for
2-connected graphs with equality for odd cycles, and the asker clarifies the interest in minimum
degree. The entry's reading (exact characterization plus behaviour in terms of minimum degree) is
faithful; the source has no precise conjecture.

## 2. Correctness

Read in full (no Lean): §1 leaf-set lemma (order ≥ 3 tree: a leaf's neighbour is internal) and
both directions of "L valid ⇔ L ⊆ X contains no minimal separator" including L = V (complete and
non-complete cases) and hypergraphs without edges (trees: 1). §2: degrees (private d, connector
2d), 2-connectivity, every connector pair separates (r ≥ 4), the r explicit trees; intermediate
orders by enlarging one block. §3: realization graph (non-cut vertices, each e separates Q_e from
core∖e, weak colouring ⇒ trees since every e meets the complement of a class), chordality,
connectivity exactly k for k-uniform H, degrees with b = d−k+1, χ_w of complete k-uniform =
⌈r/(k−1)⌉ at order r + b·C(r,k); upper bound: ≤ n maximal cliques, minimal separators = clique-
tree edge intersections (Blair–Peyton Thm 4.1, checked), so ≤ n−1 hyperedges of size ≥ k;
random t-colouring with E[#mono] ≤ m t^{1−k} ≤ t, then fresh colours: ≤ 2t = O(n^{1/k}). All
correct.

## 3. Edge cases and hypotheses

K_1, K_2 excluded/explained; complete graphs handled by the artificial edge (cover number 2);
graphs with cut vertices: hyperedges never contain cut vertices (they are singletons {v} not ⊆ X).
§2 needs r ≥ 4 (for r = 3 the necklace has nonadjacent pairs absent; not claimed). §3 needs r ≥
k+1 and r large for core degrees ≥ d; asymptotic only.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 99093 | source | opened (API: question, comments) |
| Blair–Peyton, "An introduction to chordal graphs and clique trees" (ORNL 1992 / IMA 1993) | Thm 4.1 minimal separators = clique-tree edge intersections | opened (linked PDF), §4.1 read; matches |
| Lalou–Mbarek–Skender–Togni, arXiv:2610.08042 | distinction (CISTs) | abstract read; correctly distinguished |
| Kanté–Limouzy–Mary–Nourine, SIAM J. Discrete Math. 28 (2014) 1916–1929, arXiv:1407.2053 | (added) CDS = transversals of minimal separators | opened, Prop. 31 and proof read; journal data via Crossref |

## 5. Prior work

Queries: arXiv `abs:"spanning trees" AND abs:"as a leaf" AND abs:cover`, `abs:"leaf cover" AND
abs:"spanning tree"`, `abs:"connected dominating sets" AND abs:intersection AND abs:empty`,
`abs:"minimal separators" AND abs:hypergraph AND abs:coloring`, `abs:"connected dominating" AND
abs:"minimal separators"`, title search for Kanté et al.; web searches "minimum number of spanning
trees such that every non-cut vertex is a leaf …". Finding: KLMN Prop. 31 states exactly that the
connected dominating sets of a connected graph are the transversals of its minimal-separator
hypergraph; with the classical fact "L ⊆ leaves of a spanning tree ⇔ V∖L is a CDS" (max-leaf =
n − γ_c) this is the entry's §1 characterization. The covering number itself and the extremal
results were not found. `NEW-EXTENSION`: credited and stated in the scope line and in §1.

## 6. Reproducibility

`python3 checks/check-spanning-tree-leaf-cover.py`: exit 0, 0.28 s, "770 labeled connected graphs
through order 5; 54 clique necklaces with direct tree witnesses." (matches baseline). Code read:
brute-force spanning trees for n ≤ 5 vs the characterization; necklace properties for r ≤ 12,
d ≤ 7. SANITY-ONLY. Added a Reproducibility section.

## 7. Changes made

- 91d3725 [Wave 45.8] Credit the separator characterization to Kanté–Limouzy–Mary–Nourine
- (this commit) [Wave 45.8] Add review report — campaign header line

## 8. Open gaps and coordinator requests

No gaps. Shared-file requests:
- `catalog.tsv` scope/credit column: "MO 99093 comments give (n+1)/2 for 2-connected graphs
  (odd-cycle equality); the separator characterization is the leaf/CDS correspondence plus
  Kanté–Limouzy–Mary–Nourine (SIAM J. Discrete Math. 2014, Prop. 31); new: linear growth at
  fixed minimum degree (2-connected) and the sharp chordal exponent 1/k."
- `RANKING.md` blurb: "MathOverflow 99093: leaf-cover number = weak chromatic number of the
  minimal-separator hypergraph (a reformulation of Kanté et al. 2014); linear growth at fixed
  minimum degree even for 2-connected graphs, and sharp chordal worst-case exponent 1/k at fixed
  connectivity k and minimum degree."
- Rank 70 is somewhat high now that the headline characterization is known; the extremal parts
  are short constructions. Suggest moving it down modestly (coordinator's call).
