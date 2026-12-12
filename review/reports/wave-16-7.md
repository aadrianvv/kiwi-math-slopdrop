---
id: Wave 16.7
rank: 213
path: partials/wave-16-7-even-extremal-path-partitions/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — source Penev–Sandeep–Supraja–Taruni (arXiv 2505.19913) Qs 4.1–4.2; only algorithmic work on cographs (Chakraborty et al. 2024/2026)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Correct partial answer to Questions 4.1–4.2 (extremal even graphs for ipp/indpp = n − ν) on triangle-free, paw-free and 7-connected claw-free graphs; all three classifications and the packing lemma confirmed by an independent exact computation on small graphs; no earlier work found.
---

## 1. Statement reviewed

ipp/indpp = minimum number of vertex-disjoint isometric/induced paths covering V(G); the source
proves indpp ≤ ipp ≤ n − ν and asks (Questions 4.1, 4.2, §4 of arXiv:2505.19913v2, PDF opened)
which biconnected even graphs attain equality. The entry proves, for both parameters:
(1) a connected even triangle-free graph is extremal iff it is K₂ or C₄, via an explicit
exchange (two matching edges → isometric P₄, or three → two induced P₃), plus the deficit bound
ipp ≤ ⌊n/2 − (n/2)/(12Δ − 9)⌋ for connected triangle-free graphs with a perfect matching, n ≥ 6;
(2) connected even complete multipartite graphs: extremal iff largest part ≤ N and (2N ≤ 4 or at
most one non-singleton part, of size ≤ 3), hence (Olariu) the paw-free case is settled;
(3) even claw-free 7-connected graphs: extremal iff no two nonedges are disjoint; also for even
graphs with δ ≥ (n+6)/2.
These are subclasses of the source's questions; the scope line says the general questions
remain open — accurate. The file had no self-contained statement; I added one (all quantifiers,
definitions, source location). No Lean badge.

## 2. Correctness

Read in full: the triangle-free exchange (cross edges between matching blocks form a matching;
single-cross-edge case with distance 3 or a common neighbour z outside the two blocks; perfect
cross-matching case with a block of quotient degree ≥ 2; the two-block cases P₄, C₄), the
maximal-family counting for the deficit bound (selected ≤ 3k blocks, touched ≤ 6(Δ−1)k,
untouched blocks are leaves with distinct touched neighbours, so n/2 ≤ k(12Δ − 9)), the
complete multipartite count (paths have ≤ 3 vertices; #paths = N − (t − s)/2 with t triples and
s singletons, so two triples are needed), the packing lemma (exhaustive case split when the
complement of the first P₃ is a clique; each S-vertex has ≥ 4 neighbours in Q) and the
claw-free theorem (Sumner on the connected remainder; converse: an induced P₄ contains two
disjoint nonedges). Read for coherence: the case list for constructing two triples in complete
multipartite graphs (N ≥ 6, 5, 4, 3) — instead of checking every case by hand I verified the
theorem exhaustively (below). The connectivity remark at the end of §3 is phrased awkwardly but
correct (a component after deleting s ≤ 6 vertices has order ≥ δ − s + 1 ≥ (n − s)/2 + 1).
No error found.

Independent computation (scratch, not bundled; exact ipp and indpp by enumerating all
isometric/induced paths and subset DP):
- all connected even graphs on ≤ 6 vertices (networkx atlas): triangle-free ones extremal
  exactly for K₂, C₄ (46 checks); 600 random connected triangle-free graphs on 8 and 10 vertices:
  none extremal;
- all complete multipartite graphs of even order 2–14 (574 checks, both parameters): the
  classification of item (2) holds exactly, including the graphs without perfect matching;
- 1,458 checks on random 7-connected claw-free graphs (complements of sparse graphs) of order
  8, 10, 12: extremal iff no two disjoint nonedges;
- packing lemma on 627 random 6-connected graphs of order 7–10 with two disjoint nonedges: two
  disjoint induced P₃ always exist.
Runtime about 3 minutes in total. No mismatch.

## 3. Edge cases and hypotheses

n = 2 (K₂) and n = 4 (K₄, C₄, diamond = K_{2,1,1}) agree with the source's examples. The
triangle-free theorem needs |M| ≥ 3 for the exchange; P₄ and C₄ handled separately. The deficit
bound needs Δ ≥ 2 (automatic for n ≥ 6 connected). Prop. 2.2 necessity transfers to IndPP since
IndPP-extremal implies IPP-extremal (indpp ≤ ipp ≤ n − ν).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Penev–Sandeep–Supraja–Taruni, arXiv 2505.19913v2; DAM 392 (2026) 260–273 | upper bound, Prop. 2.2, Cor. 3.3–3.4, Questions 4.1–4.2 | PDF opened; Prop. 2.1–2.2 and §4 read |
| Olariu, IPL 28 (1988) 53–54 | paw-free ⇒ triangle-free or complete multipartite | Crossref metadata; statement is the standard one |
| Sumner, PAMS 42 (1974) 8–12 | connected even claw-free ⇒ perfect matching | Crossref metadata; standard theorem |
| Chakraborty–Müller–Ordyniak–Panolan–Rychlicki, MFCS 2024 / TCS 1075 (2026) 115910 | context (cograph algorithm) | abstract (OpenAlex), DOI resolved; earlier MFCS version added |
| Dirac; κ ≥ 2δ − n + 2 | minimum-degree variant | standard |

## 5. Prior work

arXiv (sorted newest): `abs:"isometric path partition"` (6: source, 2508.05448 and 2610.22010
parameterized complexity, 2610.41974 model checking, 1808.09097, 1807.10613),
`abs:"induced path partition"` (5, none on extremal graphs), `abs:"path partition" AND
abs:"matching number"` (source only), `abs:"IPP-extremal"` (0), `abs:cographs AND
abs:isometric` (2612.04442, Das–Santra 2 Dec 2026: algorithms on distance-hereditary/chain
graphs, no extremal classification). Semantic Scholar citations of 2505.19913: 2608.30894
(Cayley completion) and 2508.05448 — neither treats extremality. OpenAlex search `"induced path
partition" extremal`: nothing beyond these. Zenodo: `"isometric path partition"`,
`"induced path partition"`, `"2505.19913"`, `"IPP-extremal"`, `description:"paw-free" AND
description:path`, `description:"claw-free" AND description:"isometric"` (all 0);
`title:"path partitions"` (5) and `description:"path partition"` (4), `description:"isometric
path"` (2): unrelated (divisor graph, Meyniel, directed path partitions, total domination,
general position). Classification NO-EARLIER-MATCH. The complete multipartite part is a short
self-contained count; the cograph algorithm of Chakraborty et al. computes the invariant but does
not state the classification.

## 6. Reproducibility

The proof relies on no computation (computation_role NONE). The file describes an "exact replay"
(2,116 complete multipartite profiles, 584 triangle-free graphs, 2,200 packing instances) that is
not bundled; I said so in the file. My independent check is summarised in §2 and in the file's
new Reproducibility paragraph; scripts were kept in a scratch directory.

## 7. Changes made

- 0528d08 [Wave 16.7] Add statement, prior-work credits and reproducibility note
- [Wave 16.7] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `review/ARCHIVE-REQUESTS.md`: the replay described in Wave 16.7 ("2,116 complete multipartite
  profiles … 2,200 clique-remainder packing instances") is not bundled.
- `catalog.tsv` scope column: "Penev–Sandeep–Supraja–Taruni (2025/26), Questions 4.1–4.2:
  classify even biconnected path-partition extremal graphs. — Classified the extremal graphs for
  ipp and indpp among triangle-free (only K2, C4), complete multipartite (hence paw-free) and
  7-connected claw-free graphs, with a bounded-degree deficit bound for triangle-free graphs. All
  even biconnected graphs remain open."
- `catalog.tsv` credit column: "Upper bound, perfect-matching necessity and block reduction from
  the source (arXiv 2505.19913); Olariu (1988), Sumner (1974). Cograph algorithm (no
  classification): Chakraborty et al., MFCS 2024 / TCS 2026."
- Rank 213 looks right.
