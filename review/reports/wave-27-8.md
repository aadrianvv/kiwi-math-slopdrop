---
id: Wave 27.8
rank: 40
path: results/graphs-and-algorithms/wave-27-8-k-median-partial-cube-embedding/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — same theorem in a later record, He, Zenodo 10.5281/zenodo.25067709 (created 10 Dec 2026, after this collection's public release), Thm 3; radius-2 case is Brešar–Klavžar 2007 Lemma 6
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean's partial_cube_embedding is exactly the ranked claim (affirmative answer to Problem 2 of arXiv:2304.06453 / AMC 2025); edits add a precise statement, source theorem numbers, the published reference and credit for the radius-2 special case.
---

## 1. Statement reviewed

Every finite simple graph $G$ that is $K_{2,3}$-free (no two distinct vertices with three
common neighbours) and has a medico vertex $o$ ($|I(o,x)\cap I(o,y)\cap I(x,y)|=1$ for all
$x,y$) is a partial cube: there are finite sets $S_x$ with $d(x,y)=|S_x\triangle S_y|$.

**Source.** arXiv:2304.06453v1, end of §4: "Problem 2. Is every $K_{2,3}$-free $k$-median
graph an (isometric) subgraph of a median graph or a hypercube?" Published version (Ars Math.
Contemp. 25 (2025) P3.06, downloaded from amc-journal.eu): "… an (isometric) subgraph of a
hypercube?". A $k$-median graph has $k\ge1$ medico vertices (Def. 3.1), so the claim answers
Problem 2 in both wordings for every $k$. The source's graphs are finite and the source's
"$K_{2,3}$-free" means no induced $K_{2,3}$; since $k$-median graphs are bipartite (Prop. 4.2),
any $K_{2,3}$ subgraph is induced, so the two notions agree. Scope line in the header is accurate.

**Lean.** `KiwiLean.Wave27_8.partial_cube_embedding` (`formalization/KiwiLean/Wave27_8PartialCube.lean`):
`[Fintype V]`, `G.Connected`, `∀ x y, ∃! m, RootMedian G o x y m`, `NoK23 G` ⊢
`∃ f : V ↪ (V → Bool), ∀ x y, G.dist x y = hammingDist (f x) (f y)`. `RootMedian` is membership
in $I(o,x)\cap I(o,y)\cap I(x,y)$ written with distances; `NoK23` forbids two distinct vertices
with three distinct common neighbours. The extra hypothesis `G.Connected` is implied by the
medico condition (source Obs. 3.2), and uniqueness for the degenerate pairs ($x=y$, $x=o$) is
automatic, so the Lean statement is the entry's theorem. The companion
`partial_cube_labeling` adds $|S_x|=d(o,x)$. The writeup's extra remark that the coordinates are
exactly the non-root vertices with a unique predecessor is not in Lean; it is immediate from the
construction. Badge ✅ and the SCOPES.md "Checked scope" text are accurate.

## 2. Correctness

Basis `Lean`: I did not re-read line by line. I read the writeup for coherence with the Lean
proof: rank layering from $o$, union-of-predecessor labels, the three-predecessor
shared-core case excluded by a common lower neighbour (a $K_{2,3}$), and the distance step in
which median uniqueness forbids all deletions $a_p$ lying in $S_x$. This matches the Lean
outline (`union_of_two_predecessors`, `make_layer_label`, `new_layer_distance`,
`extend_layer`). No issue found.

## 3. Edge cases and hypotheses

Single vertex / trees: labels are root paths, fine. Connectedness and bipartiteness are taken
from the source (Obs. 3.2, Prop. 4.2), which I located in both versions; Lean does not need
bipartiteness. Finiteness is used for the induction on ranks (source assumes finite graphs).

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| Hellmuth–Thekkumpadan Puthiyaveedu, arXiv:2304.06453 / AMC 25 (2025) P3.06 | Def. 3.1, Obs. 3.2, Prop. 4.2, Problem 2 | opened and read both PDFs (relevant sections) |
| Brešar–Klavžar, SIAM J. Discrete Math. 21 (2007) 26–32, Lemma 6 | added credit: bipartite radius-2 graphs are partial cubes iff $K_{2,3}$-free | opened and read the lemma |
| Yan–Xie–Huang–Xu, arXiv:2612.06800 | added: later related work, does not answer Problem 2 | opened and read intro and §5 |

## 5. Prior work

Queries: arXiv API `all:"k-median graphs"`, `abs:"k-median graph"`, `all:"medico"`,
`all:"rooted median graph"`, `all:"partial cube" AND all:"K_{2,3}"`; Semantic Scholar and
OpenAlex citations of the source (4 citing works: 2612.06800; the Djoković–Winkler-complement
paper arXiv:2311.18284 / Discrete Math. 2025, which cites only Lemma 2.1; a Slovene thesis
abstract; nothing else); web search `"k-median graph" K2,3-free partial cube hypercube
embedding medico vertex`. GitHub not reachable from this environment, so the parallel
FlareZ123/sniper work could not be compared.

The December 2026 paper 2612.06800 solves Problem 1 and the regular case but lists Problem 2
nowhere as solved. The closest earlier result is Brešar–Klavžar Lemma 6 (radius 2), a special
case (medico vertex of eccentricity ≤ 2). Classification `NO-EARLIER-MATCH`.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave27_8Closure.lean` proves connectivity from unique root medians and packages the actual injective Hamming embedding with no extra connectivity hypothesis. `formalization/replays/check-wave27-8-partial-cube.sh` now rebuilds both modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 4 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE27-8-PARTIAL-CUBE-SCOPE.md`.

No bundled Python; computation role NONE.

## 7. Changes made

- f15b919 [Wave 27.8] Add precise statement and prior-work credit

## 8. Open gaps and coordinator requests

None. Optional `catalog.tsv` credit-column addition (append): " Radius-2 special case:
Brešar–Klavžar (SIAM J. Discrete Math. 2007) Lemma 6. Source published as Ars Math. Contemp.
25 (2025) P3.06." Rank 40 looks appropriate.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25067709 (record created 10 December 2026, 19:08 UTC, after this
collection's public release at 07:26 UTC), Theorem 3, states the same theorem (finite connected induced-$K_{2,3}$-free
graphs with a medico vertex are partial cubes) with essentially the same labelling argument, ordered
vertex by vertex. The catalog row's parallel note is quoted in the notes file. The verdict is
unchanged; the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
