---
id: Wave 54.3
rank: 135
path: partials/wave-54-3-3d-domatically-perfect-grids/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — no earlier classification of domatically perfect 3D grids found; γ(C4□Pc)=c lies in known cylinder computations; source full text not accessible
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The classification of domatically perfect P_a□P_b□P_c (a=b=2, or (2,3,4),(2,4,4),(2,4,5)) is correct; the tile certificates and the exact γ lower bounds for the three exceptional boxes replay and check what the proof needs; the source's problem statement could not be opened.
---

## 1. Statement reviewed

For $2\le a\le b\le c$, $G=P_a\square P_b\square P_c$ satisfies $d(G)\gamma(G)=abc$ iff $a=b=2$ or $(a,b,c)\in\{(2,3,4),(2,4,4),(2,4,5)\}$; then $d=4$, $\gamma=abc/4$.

Source: Matsumoto, *Domatically perfect graphs*, AKCE Int. J. Graphs Comb. 17(1) (2020) 242–251 (Crossref). **Full text not accessible** (tandfonline returns a Cloudflare challenge; ScienceDirect and the Elsevier API refused; DOAJ gives the abstract only, which confirms the definition $d(G)=n/\gamma(G)$). The wording of Problem 5.1 ("all dimensions $r\ge3$") and the content of Theorem 3.4 (2D path products) are therefore as reported by the entry and not checked; the scope line ("3D only, general d open") is consistent with that report. Zero citing papers on Semantic Scholar.

## 2. Correctness

Read in full: $d\le\delta+1=4$ and the observation that $\gamma<abc/4$ excludes perfection (since $d\gamma\le4\gamma<abc$); the $a=b=2$ case (Z₂²-colouring $(x,y)+(z\bmod2)(1,1)$ is domatic; layer argument: an empty layer forces $s_{i-1}+s_{i+1}\ge4$, excess charging gives $\sum s_i\ge c$); the tiling reduction (each axis split into intervals; the union of tile dominating sets dominates); case coverage — no side 2: every length $\ge3$ is a sum of 3,4,5 and all ten sorted tiles are strict; $a=2<b$: if $4\notin\{b,c\}$ a 3- or 5-piece exists on both long axes, giving a strict $(2,\{3,5\},\{3,5\})$ tile; $(2,4,n)$, $n\ge6$: one strict $2\times4\times m$ tile, $m\in\{6,7,8,9\}$, $m\equiv n\pmod 4$, plus $2\times4\times4$ tiles; remaining boxes exactly $(2,3,4),(2,4,4),(2,4,5)$. Exceptional boxes: colourings plus exhaustive lower bound. No error found.

## 3. Edge cases and hypotheses

$a=b=c=2$ ($Q_3$: $d=4$, $\gamma=2$) included. Sides of length 1 are excluded by hypothesis (those are 2D grids, Matsumoto's Theorem 3.4 by the entry's account). Orientation of tiles is free by symmetry.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Matsumoto, AKCE 17 (2020) 242–251, Problem 5.1, Thm 3.4 | the question; 2D case | could not access full text; abstract via DOAJ; metadata via Crossref |
| $d\le\delta+1$, $\gamma\le n/d$ | standard | — |
| cylinder domination numbers $\gamma(C_m\square P_n)$, small $m$ (Žerovnik; Crevals) | credit only (added) | reported in web-search summaries of recent cylinder papers; sources not opened |

## 5. Prior work

arXiv API: `ti:"domatically perfect"` (0), `abs:domatic AND abs:grid` (3: domatic game 2508.10754, product graphs 2103.10713 — opened, bounds for $d(G\square H)$ and tori, nothing on perfection of 3D grids — and distance domatic numbers of 2D grids 1911.13243), `abs:"domatically full" OR abs:"domatically perfect"` (0). Web search: Matsumoto's paper, Hiranuma–Kawatani–Matsumoto on domatically *full* products (different property), nothing on 3D grids; a second search on $\gamma(P_2\square P_m\square P_n)$ found only general product bounds (Tout, arXiv:2312.09208) and cylinder-domination results. Zenodo API: `"domatically perfect"` (0), `domatic grid three-dimensional`, `"domatic number" grid` (noise). Local He corpus: domatic-number notes on triangular discs, split graphs, edge-domatic, packing-domatic paths — none on grids. Classification NO-EARLIER-MATCH. The $a=b=2$ value $\gamma(C_4\square P_c)=c$ is a cylinder value within known computations; credited in the file.

## 6. Reproducibility

`python3 checks/domating_grid_3d.py` → exit 0, 0.21 s, last line `20 literal dominating tiles and all three exact lower-bound replays passed` (matches baseline); `python3 checks/domating-grid-tiles.py` → exit 0, no output (data module). Code read: asserts the tile set equals exactly the tiles used by the argument; checks each listed set dominates (bitmask closed neighbourhoods), distinctness, $4|D|\le$ volume and strictness for all but the three exceptional boxes; checks the three colourings are domatic; the lower bound is an exhaustive memoised branching on a mandatory neighbour of an uncovered vertex with the valid pruning $|U|>t\cdot\max_v|U\cap N[v]|$, run at budget $abc/4-1$ — sound and complete. THEOREM-CRITICAL, and it checks the stated claim. Replay section added to the file.

## 7. Changes made

- 0d6a6a8 [Wave 54.3] Add prior-work and replay sections; state the computation's role
- d9786a3 [Wave 54.3] Note that gamma(C4 x Pc) lies in the known cylinder tables

## 8. Open gaps and coordinator requests

No mathematical gap. Statement fidelity to Problem 5.1 is unverified because the source could not be opened; a reader with access should confirm that the problem concerns path grids $P_{a_1}\square\cdots\square P_{a_r}$, $r\ge3$, with the same definition. Requests:
- `catalog.tsv` credit column: append "The a=b=2 domination number is a known cylinder value; Problem 5.1 wording not checked by the campaign (source not accessible)."
- Rank 135 looks reasonable for a complete 3D case of a lightly studied problem.
