---
id: Wave 47.8
rank: 149
path: partials/wave-47-8-percolation-fixed-cycle-rank-poisson/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — refines the Lean-checked category thresholds (Left to Solve MO 108265, 5 Dec 2026); minimal shapes and their four-corner Ferrers count are Kurz 2008 / Harary–Harborth 1976
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The rank-by-rank Poisson windows (sparse p ~ L^{-2/e}, dense 1-p ~ L^{-1/m}, intensity nu = number of fixed minimum-perimeter polyominoes of size v) for square-box bond percolation are correct; the minimal-shape structure and generating function, previously uncredited, are Kurz's (2008) and are now credited.
---

## 1. Statement reviewed

Bond percolation with parameter $p$ on the free-boundary $L\times L$ grid; $C_r$ = number of
open components of cycle rank exactly $r$ (fixed $r\ge1$). With $m=2+\lceil2\sqrt r\rceil$,
$v=r+m-1$, $e=v+r-1$ and $\nu=\sum_{a+b=m,\,ab\ge v}[z^{ab-v}]\prod_j(1-z^j)^{-4}$:
$pL^{2/e}\to t$ ⇒ $C_r\to\mathrm{Poisson}(\nu t^e)$; $(1-p)L^{1/m}\to t$ ⇒
$C_r\to\mathrm{Poisson}(\nu t^{2m})$; $C_r\to0$ in probability below and $\to\infty$ above each
scale (parameter still tending to the endpoint).

Source: MO 108265 (J. de Beaudrap, 27 Sep 2012; fetched via the Stack Exchange API: 0 answers).
It asks, for square and cubic lattice boxes, about emergence and disappearance of components with
zero, one or more cycles, and whether there is literature. The entry treats the square box, each
fixed rank $r\ge1$, and says the cubic case and trees are not claimed. Partial, as labelled.
Prior Lean statement (lefttosolve.com/p/mo-108265, read): thresholds for the categories tree /
unicyclic / multicyclic in $d=2,3$ — credited in the header; accurate.

## 2. Correctness

Targeted read, every step checked:
- Extremal shapes: edges $\le2n-a-b$ with equality iff rows/columns are intervals; rank
  $\le\lfloor(j-2)^2/4\rfloor$ for side sum $j$, hence $j\ge m$ and $n\ge v$, equality only for
  side sum $m$; $v>\lfloor(m-1)^2/4\rfloor$ (I checked $v\ge\lfloor(m-1)^2/4\rfloor+2$) gives deficit
  smaller than the short side, full row and column, unique four-corner Ferrers decomposition, and
  any four diagrams of total size $<\min(a,b)$ fit. Recomputed $\nu$ for $r=1,\dots,4$ by hand
  ($1,2,6,1$: unit square; $2\times3$; $2\times4$ and $3\times3$ minus a corner; $3\times3$) and the
  formula for $r\le14$.
- Sparse mean: $\nu L^2+O(L)$ placements, each a component w.p. $p^e(1+O(p))$; non-minimal
  rank-$r$ components have $\ge e+1$ edges, $\le16^k$ rooted $k$-edge connected subgraphs.
- Dense mean: forced closures $\sum\deg_{\rm box}-I(S)-(|S|-1+r)$; interior lower bound
  $|S|+1-r+\lceil2\sqrt{|S|}\rceil$, strictly increasing, $=2m$ exactly on minimal shapes; side
  $\ge m+1$, corner $\ge m$ (bounded sizes); for all sizes, contacts $\le$ intervals $+$ full
  box lines gives $\ge|S|+1-r-2|S|/L\ge|S|/2+1-r$ ($L\ge4$), and the tail over $k\ge K(r)$ is
  $O(L^2q^{2m+1})$. Mean formula and its vanishing errors at $q\asymp L^{-1/m}$ checked.
- Poisson: finite-range dependence; clusters of $\ge2$ disjoint placements need $\ge e+1$ opens
  (sparse) or $\ge2m+1$ closures (dense; two disjoint finite sets cannot have the same edge
  boundary in $\mathbb Z^2$); hence non-separated tuples vanish and factorial moments converge.
- Above the scale: second-moment argument on minimal interior shapes, $C_r\ge$ that count.
No error found.

## 3. Edge cases and hypotheses

$r=1$: $m=v=e=4$, $\nu=1$; sparse scale $L^{-1/2}=n^{-1/4}$, matching the source's remark on
unicyclic components. Large components including the spanning cluster are covered by the
size-$\ge K$ tail bound. $L\ge4$ is used and harmless. Not claimed: trees ($r=0$), $d=3$,
fixed $p$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 108265 | the question | opened (API) |
| Left to Solve, MO 108265 Lean statement (5 Dec 2026) | prior coarse thresholds | page opened, Lean statement read |
| Harary–Harborth 1976 (made precise; was only an OEIS link) | $I\le2n-\lceil2\sqrt n\rceil$ | reference confirmed in Kurz's bibliography; also proved in the entry |
| Kurz, Ars Combin. 88 (2008), arXiv:math/0506428 (added) | extremal shapes = rectangle minus four corner Ferrers diagrams, $\prod(1-x^j)^{-1}$ per corner | opened (PDF), §2 read |
| OEIS A100092, A123663 | context | opened (A100092 JSON) |

## 5. Prior work

Queries: arXiv API `abs:percolation AND abs:"cycle rank"`, `abs:percolation AND
abs:cyclomatic`, `abs:percolation AND abs:unicyclic AND abs:lattice`, `abs:percolation AND
abs:Poisson AND abs:"minimum perimeter"` (all 0); Zenodo API `"108265"` (5, unrelated),
`percolation AND "cycle rank"` (2, unrelated), `percolation AND cyclomatic` (3, unrelated),
`percolation AND unicyclic` (0), `"square lattice" AND percolation AND Poisson AND components`
(1, unrelated He note); OEIS search "polyominoes minimal perimeter" → A027709, A100092, A123663;
Kurz's paper. No rank-specific Poisson law found. The minimal-shape enumeration that gives the
intensity was uncredited and is Kurz's; credited in the file. Classification NEW-EXTENSION
(refines the Lean prior's category thresholds to exact Poisson windows per rank).

## 6. Reproducibility

No computation used or bundled. $\nu$ values recomputed in scratch from the formula
(1, 2, 6, 1, 8, 2, 22, 6, 1, 30 for $r=1..10$); not bundled.

## 7. Changes made

- 8e34dd3 [Wave 47.8] Credit Kurz 2008 for the minimal-shape count and Harary-Harborth precisely

## 8. Open gaps and coordinator requests

No mathematical gap. Request: `catalog.tsv` credit column, append "Minimal shapes and the
four-corner Ferrers count behind the intensity: Harary–Harborth 1976, Kurz, Ars Combin. 88 (2008)
(arXiv:math/0506428); ν = number of fixed minimum-perimeter polyominoes of size v." Rank 149
looks right.
