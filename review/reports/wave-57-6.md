---
id: Wave 57.6
rank: 179
path: self-posed/wave-57-6-inverse-gray-sequence-graph-planarity/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — sequence graph of Korssjoen–Li–Steinerberger–Tripathi–Zhang (arXiv:2012.04625 §2.12, picture only); torus/Chamanara embeddings for Kronecker/van der Corput (arXiv:2511.00311) do not treat Gray
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The recursive three-port gluing correctly shows every prefix of the inverse-Gray sequence graph is planar with treewidth ≤ 3, and the K4-minor certificates give exact treewidth min(N−1,3); no prior statement found.
---

## 1. Statement reviewed

For $N\ge1$, vertices $0..N-1$, $I$ = inverse Gray map (A006068: 0,1,3,2,7,6,4,5,15,…). Edges: $j\sim j+1$,
consecutive vertices in increasing $I$-order, and the two closing edges $0\sim N-1$ and (min $I$)$\sim$(max $I$);
loops/parallel edges suppressed. Claim: planar, and treewidth exactly $\min(N-1,3)$, for every $N$.

Source: arXiv:2012.04625 (Korssjoen–Li–Steinerberger–Tripathi–Zhang), §1.2 defines the 4-regular
sequence graph (two Hamiltonian cycles, multi-edges kept), §2.12 "Gray Encoding" shows the A006068 graph
in Fig. 12 with no stated conjecture. The entry's graph is exactly this graph for the first $N$ terms;
self-posed classification is accurate. No Lean badge.

## 2. Correctness

Read in full:
- **Recurrence** $I(L+j)=2L-1-I(j)$: follows from XOR-linearity of $I$ and $I(2^k)=2^{k+1}-1$; I added this
  one-line justification.
- **Gluing**: right-copy values all exceed left ones and reverse order; value path goes left copy
  ascending, then $b=p_L$ to the right vertex of largest $I(j)$ ($e$), then descending to $d=L$ (since $I(0)=0$).
  Chronological bridge $c=L-1\to d=L$. New ports $(0, L, N-1)$; closing edges $a d$ and $a f$. ✓
- **Planar host**: K4 on $a,d,e,f$ (outer $adf$; faces $ade,aef,def$); $b$ in $ade$, $c$ in $adb$ gives
  faces $adc, dbc, abc$; $abc$ and $def$ disjoint facial triangles containing bridges $cd, be$. Child hosts
  glued into the faces by their outer triangles. ✓
- **Tree decomposition**: bags $\{a,d,e,f\},\{a,d,e,b\},\{a,d,b,c\}$ cover all central edges; child
  attachments preserve the running-intersection property. ✓
- **Minor**: keep bridges, top closing edges and singleton triangles, contract the singleton triangles;
  repeated ports collapse harmlessly. Planarity and treewidth ≤ 3 are minor-closed. ✓
- **Lower bound**: treewidth ≥ 3 ⇔ K4 minor. Open $H_9$ is a minor of open $H_N$ (delete chronological
  tail, contract value-path runs; the coloured-copy device handles edges that are in both paths). ✓
  The K4 branch sets for N=4..9 were verified by the script (connectivity and pairwise adjacency).
- Independent check (scratch): networkx `check_planarity` on the literal closed simple graphs for all
  N ≤ 1024: all planar.
No error.

## 3. Edge cases and hypotheses

N=1,2,3: $K_N$, treewidth $N-1$ ✓. Prefixes that are not powers of two are covered by the largest-power
split ($R\ge1$). Multi-edges of the source do not affect planarity or treewidth.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| arXiv:2012.04625 §1.2, §2.12 | definition of the graph and sequence | PDF opened and read |
| OEIS A006068 (added) | XOR-linearity of $I$ | OEIS formula section read |
| Chowdhury–Clement–Horwitz, arXiv:2511.00311 (added) | context: surface embeddings of other sequence graphs | abstract and full-text grep (no Gray sequence) |
| "a Lean dossier" of inverse-Gray recurrences (original novelty sentence) | nothing | could not be resolved; wording left in place, not load-bearing |

## 5. Prior work

Semantic Scholar citations of arXiv:2012.04625: one (2511.00311, read: Kronecker → torus, van der Corput →
Chamanara surface; no Gray). arXiv API: `all:"sequence graph" AND all:Steinerberger` (0),
`abs:"van der Corput" AND abs:graph AND abs:planar` (0), `all:"2012.04625"` (0),
`abs:"Gray code" AND abs:planar AND abs:treewidth` (0), `abs:"structure in sequences" AND abs:graph` (noise).
Zenodo API: `"inverse Gray" planar`, `"sequence graph" "inverse Gray"`, `"2012.04625"` (0),
`A006068 graph planar treewidth`, `"Gray encoding" sequence graph Steinerberger` — no relevant record.
Classification NO-EARLIER-MATCH (negative search; self-posed question).

## 6. Reproducibility

`python3 checks/inverse-gray-sequence-graph-replay.py` from a temp dir: exit 0, 11.0 s, prints
`All 300 exact graph and width certificates plus six K4 minor certificates passed.` Code read: compares the
recursion's edge set with the literal sorted-value graph for N ≤ 300, checks bag sizes ≤ 4, the
decomposition tree, edge coverage and running intersection, and the K4 branch sets (N=9 on the open
graph, as in the text). Role MIXED: upper bounds proved by hand; the lower-bound K4 certificates are small
finite checks the proof uses (hand-checkable). Added a Reproducibility section.

## 7. Changes made

- 79a9b97 [Wave 57.6] Credit the sequence-graph source and related embeddings, justify the Gray recurrence, document the replay

## 8. Open gaps and coordinator requests

None. Requests:
- `catalog.tsv` credit column: "Sequence graph: Korssjoen–Li–Steinerberger–Tripathi–Zhang, arXiv:2012.04625 (§2.12 shows the Gray graph, no conjecture). Surface embeddings for Kronecker and van der Corput graphs: Chowdhury–Clement–Horwitz, arXiv:2511.00311. Gray recurrence standard (A006068)."
- Scope / blurb unchanged.
- Rank 179 is reasonable for a modest self-posed structural result.
