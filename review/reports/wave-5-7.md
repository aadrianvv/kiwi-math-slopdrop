---
id: Wave 5.7
rank: 1749
path: partials/wave-5-7-steiner-sparsifiers-bounded-treewidth/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — PPSvL give a polynomial (exponent 142) planar Steiner sparsifier; bounded-treewidth quadratic bound not found
replay: formalization/replays/check-wave5-7-cold.sh — strict 31-module cold replay, 43 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For treewidth ≤ w, a tree-decomposition construction gives a Steiner sparsifier with ≤ 2k·C(w+1,2)+4k·2^{2w+2}·L edges (O_w(k²) for the planar boundary question), and a subdivided wheel of width 3 needs k²/8 edges; all steps check, only exposition and credits added.
---

## 1. Statement reviewed

Source (Barbados 2018, item 21 of the rendered list, Pilipczuk; page opened): G connected plane graph
whose outer face is bounded by a simple cycle ∂G; G' ⊆ G is a Steiner sparsifier if for every
A ⊆ V(∂G) some connected subgraph of G' containing A has the minimum number of edges among
connected subgraphs of G containing A. Is quadratic size in |∂G| always achievable, or is there a
superquadratic example? Claims: (i) for any graph of treewidth ≤ w and terminal set X (|X| = k)
spanned by a tree with ≤ L edges, there is a subgraph preserving st(A) for all A ⊆ X with at most
2k·C(w+1,2) + 4k·2^{2w+2}·L edges (planar case: L = k−1, O(4^w k²)); (ii) a planar width-3 family
needs k²/8 edges. The unrestricted planar question is explicitly left open. Scope matches the
catalog row.

## 2. Proof read

- Core nodes: home bags plus branching nodes of T₀; leaves of T₀ are home bags; |C| ≤ 2k (a tree with ℓ leaves has ≤ ℓ−2 branching nodes) — reason added. OK.
- Components of T − C have 1 or 2 core neighbours (three would create a branching node of T₀ inside the component); two-neighbour components ≤ |C|−1 (acyclicity); pieces < 4k. OK.
- Interfaces: running intersection ⇒ any vertex shared between a piece and the rest, and every terminal touching a piece edge, lies in an adjacent core bag; interface ≤ 2(w+1) vertices. OK.
- Size: ≤ |C|·C(w+1,2) core edges + per piece ≤ 2^{2w+2} subsets × ≤ L edges. OK.
- Correctness: any min Steiner tree for A ⊆ X has ≤ L edges; replace each component K of its piece-part by the retained minimum local tree on K ∩ interface (cost ≤ |E(K)| ≤ L, so it was retained); connectivity preserved because non-interface vertices of a piece only touch that piece's edges; components with ≤ 1 interface vertex are empty in a minimum tree (they would create a non-terminal leaf) — argument written out. OK.
- Planar specialization: ∂G minus an edge spans X with k−1 edges. Bodlaender TCS 209 (1998) Theorem 83 (tw ≤ 3k−1 for k-outerplanar) checked in the linked PDF. "Forest interiors" are 2-outerplanar, so tw ≤ 5. OK.
- Lower-bound family (k divisible by 8): opposite boundary vertices at cycle distance k/2, spoke route k/4, any other route longer; each spoke forced; k·(k/8) = k²/8. Treewidth ≤ 3 (wheel path decomposition, subdivisions keep width ≤ 3). OK; checked by computer (§6).
- 21-cycle example: boundary shortest paths never use the centre (8 > 7), Steiner optimum on the three spoke ends is 12. OK; checked by computer.

## 3. Edge cases and hypotheses

k = 1 (trivial, bound holds). Single home bag (|C| = 1). Repeated home bags. Terminals inside a piece (impossible: they are in core bags). L enters linearly; for planar boundary L = k−1. The bound is exponential in w (expected). Unweighted graphs only (as in the source).

## 4. Cited results

| citation | used for | how verified |
|---|---|---|
| Pilipczuk 2018 workshop problem | question, grid lower bound, PPSvL exponent | opened |
| PPSvL arXiv:1306.6593 | prior polynomial sparsifier | abstract / search snippets |
| Bodlaender TCS 209 (1998) Thm 83 | tw of k-outerplanar ≤ 3k−1 | opened (linked PDF), theorem read |
| Krauthgamer–Rika arXiv:1702.05951; Goranci–Henzinger–Peng arXiv:1702.01136 | related cut/distance sparsifiers (distinction) | arXiv metadata checked |

## 5. Prior work

Queries: workshop page; web "Steiner sparsifier planar graph terminals outer face quadratic size subgraph preserving Steiner trees all terminal subsets"; arXiv metadata. Closest: PPSvL (polynomial, all planar); O(k²) cut/flow sparsifiers for one-face terminals (not Steiner). No bounded-treewidth quadratic Steiner sparsifier found. NO-EARLIER-MATCH (technique standard, credited).

## 6. Reproducibility

- `checks/check_steiner_width.py`: PASS, 0.3 s, "Verified the construction on 70 tree decompositions and 1100 exact terminal subsets." Code review: implements the proof's construction literally (core, pieces grouped by core neighbours, retained local trees ≤ L) on random bag trees with all bag pairs as edges, and compares exact Steiner optima by brute force over Steiner-point sets. SANITY-ONLY.
- Independent (scratch, networkx): subdivided wheels k = 8, 16, 24, 32: unique shortest path between opposite vertices of length k/4, forced edges exactly k²/8, min-degree treewidth heuristic gives 3; 21-cycle example: no boundary shortest path uses the centre, 3-terminal optimum 12.
- Added `checks/REPLAY.md`.

## 7. Changes made

- c28f336 [Wave 5.7] Quote the source question and fill in two proof steps
- dda5b5b [Wave 5.7] Credit PPSvL, Bodlaender Thm 83 and related sparsifiers
- 68baa27 [Wave 5.7] Add replay instructions and label the check SANITY-ONLY

## 8. Open gaps and coordinator requests

None.

## Ranked-closure campaign audit (2026-12-25)

Added `wave5_7_ranked_closure`, packaging the general exact bounded-width upper bound, the outer-cycle specialization, and the explicit planar width-three wheel lower bound together with its bags, drawing, outer rim, and adjacency certificates. This avoids treating the general upper bound alone as the full ranked result.

The strict 31-module cold replay exited zero with 43 reports using only `propext`, `Classical.choice`, and `Quot.sound`. External brute-force checks remain sanity-only; arbitrary plane graphs of unbounded treewidth remain outside scope. See `formalization/WAVE5-7-SCOPE.md`.
