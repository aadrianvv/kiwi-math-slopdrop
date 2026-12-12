---
id: Wave 16.3
rank: 168
path: partials/wave-16-3-weak-outerstring-hole-hardness/PROOF.md
date: 2026-12-12
verdict: VERIFIED-AFTER-REPAIR
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Barish's CCCG 2024 open problem; ingredients Marx ESA 2005 Thm 3, Keil et al. 2017; related XP-by-holes result for visibility segments (Brötzner et al., WADS 2025)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 1
open_gaps: 0
confidence: high
depends_on: none
summary: Independent set in supplied weak-outerstring models is W[1]-hard by holes (even holes + k) via a bounded-hole reduction from unit disks, with an N^O(h) algorithm in the companion; correct after fixing the Marx citation (Theorem 3, open unit-diameter disks) and adding the rescaling to the closed convention the reduction uses.
---

## 1. Statement reviewed

Input: rectangle with $`h`$ axis-parallel square holes, rational polygonal strings each meeting
the boundary exactly once, at an endpoint, and $`k`$. Deciding whether $`k`$ pairwise disjoint
strings exist is W[1]-hard parameterized by $`h+k`$ (so no $`f(h)\,\mathrm{poly}`$ algorithm unless
FPT = W[1]). Companion (`supporting/WEAK-OUTERSTRING-XP.md`): maximum-weight independent
set in the general model (arcs touching any boundary component anywhere) in $`N^{O(h+1)}`$.

Source: Barish, "Independent Set for Outer-String Graphs in a Polygon With Holes", Open
Problems from CCCG 2024, proceedings p. 170 (PDF page 180; opened). He asks, in the real RAM
model, for an FPT algorithm for MIS on $`h`$-weak-outerstring graphs with parameters depending
on $`h`$ "in an interesting way", and the same for recognition. Strings in his model have
"a point" on the outer boundary or a hole boundary; the entry's singly anchored strings are a
special case, so hardness transfers. The entry's caveats (conditional on FPT ≠ W[1], standard
model with rational input, no claim for real RAM, recognition not addressed) are accurate
and match the catalog line.

## 2. Correctness

Read in full: the reduction and the companion XP proof.
- **Marx input (repaired).** The file cited "Marx, Theorem 2". In the author's ESA 2005 PDF
  (opened) the disk result is Theorem 3 (Theorem 1: unit squares), for **open disks of
  diameter 1** (intersect iff distance $`<1`$). The reduction needs every nonedge at distance
  $`>2`$ in the radius-1 scale ("smallest positive squared-distance gap above 4"); with
  Marx's convention a nonedge can sit at distance exactly 2, where the polygons $`K_u`$ would
  not be separated. Repair added in the file: rescale centres by $`2/D'`$ with
  $`D'=(1+D_{\max}^2)/2`$, which preserves the graph and makes all nonedges strict. Nothing
  downstream changes.
- **Pigeonhole:** 16 colour classes of cells mod 4; distinct same-colour cells are ≥ 3 apart in
  a coordinate, so > 16(k−1) occupied cells give $`k`$ disjoint disks. ✓
- **Polygons $`K_u`$:** contain the squares at the cell centre and all midpoints with
  neighbours; contained in the radius-$`(1+\epsilon)`$ disk; adjacency and non-adjacency
  preserved. ✓
- **Holes, marks, anchors:** squares wholly inside or outside each $`K_u`$; each string's tree
  avoids every square inside its $`K_u`$ except its own edge squares (entered by a straight
  port-to-centre segment) and touches its own cell hole only at its anchor. Clipped
  regular-neighbourhood boundaries are Jordan arcs containing all their marks, with one
  boundary contact. Intersection graph = $`H`$; $`h\le16(k-1)`$. ✓
- **Companion XP:** forcing ≤ $`h`$ cluster-merging optimum arcs, ≤ $`h`$ shortest bridges (interiors
  avoid all obstacle components; candidates among $`O(N^2)`$ vertex–vertex/vertex–projection
  segments), ≤ $`2h`$ more forced arcs at bridge endpoints; cutting along the connected cut set
  leaves disks; Janson–Uzzell normalization and the Keil et al. disk algorithm per disk.
  Every guess yields a feasible solution; the witness guess is optimal. ✓
Read for coherence only: polynomial bit-length bookkeeping of the constructions.

## 3. Edge cases and hypotheses

$`k=1`$ trivial; no nonedges (gap undefined) handled by the file ("any constant"); no pair at
distance < 1 handled in the repair. Real-RAM caveat: a W[1]-hardness result for rational
inputs does not formally exclude a real-RAM FPT algorithm, and the entry says so.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Barish, CCCG 2024 open problems, p. 170 | the question | proceedings PDF opened, problem read |
| Marx, ESA 2005 | W[1]-hardness of unit-disk MIS | author PDF opened: Theorems 1 and 3 read; theorem number and convention corrected |
| Keil–Mitchell–Pradhan–Vatshelle, Comput. Geom. 60 (2017) | $`O(s^3)`$ outerstring MIS (companion) | via the 1903.07024 abstract and Barish's summary; not opened |
| Janson–Uzzell, sj291.pdf, Lemma A.2 | outerstring normalization (companion) | opened: Lemma A.2 (curves / simple / PL curves / path-connected sets touching ∂D give the same class) ✓ |
| Brötzner–Ganian–Hamm–Klute–Parada, WADS 2025 (added) | related XP-by-holes result | HTML page read via fetch summary |

## 5. Prior work

Queries: arXiv `abs:outerstring` (9, none on holes or Barish's question; closest 1903.07024
fine-grained MIS on outerstring relatives), `all:"weak-outerstring"` (0),
`all:outerstring AND all:holes` (1, unrelated). Zenodo: `outerstring`, `"weak-outerstring"`,
`outerstring AND holes`, `Barish AND outerstring`, `"CCCG 2024" AND "open problem"` (all 0).
Web: "maximum independent set outerstring graphs polygon with holes number of holes
parameterized W[1]-hard" → WADS 2025 paper on visibility-segment independent families (XP by
holes, FPT open; different objects, does not cite Barish). Classification NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 partials/wave-16-3-weak-outerstring-hole-hardness/checks/replay_weak_outerstring_hardness.py`
→ exit 0, 1.7 s, `70 exact disk models; 244 edge marks and 488 rational obstacle-avoiding
routes verified` (matches baseline). Code read: exact rational checks of the $`K_u`$ separation
and of anchor-to-mark routes on small random instances, using the closed radius-1 convention
(`d2<=4`). It does not build final strings or test the XP algorithm. SANITY-ONLY.
Reproducibility section added.

## 7. Changes made

- 8d40fa9 [Wave 16.3] Fix Marx citation and the open/closed disk convention; add credit and replay
- caf6ac2 [Wave 16.3] Separate the repair note from the following paragraph

## 8. Open gaps and coordinator requests

No open gap. Repair: the open-to-closed disk rescaling (one paragraph, flagged in the file).
`catalog.tsv` credit column (currently empty): "Reduction from Marx (ESA 2005, Thm 3, unit-disk MIS); companion XP uses Keil et al. 2017 and Janson–Uzzell Lemma A.2. Related: XP by holes for visibility-segment independent families, Brötzner et al. (WADS 2025)." Scope column unchanged. Rank 168 reasonable.
