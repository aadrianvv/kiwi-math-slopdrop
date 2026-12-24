---
id: Wave 17.6
rank: 195
path: results/posets-and-topology/wave-17-6-crown-gamma-complex-obstruction/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — question posed in the Evidence Press preorder-polytope release (Zenodo 24235777, 15 Nov 2026); gamma formula there and in Zhong arXiv:2611.16858
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Correct answer to the release's "coherent flag or balanced" question: no flag complex has a crown's gamma vector (all crowns of size at least 6; Lean checks the coherent-choice version for the 6-crown), lexicographic matchings give a simplicial complex for every preorder, and it is balanced for height at most two; statement, Lean-coverage and prior-work sections added.
---

## 1. Statement reviewed

Source: Evidence Press release page (opened; dated 15 Nov 2026, package Zenodo 24235777 created 2026-11-15T00:24 UTC), "most valuable next projects" item 2: "Can the matchings be chosen coherently so that the complex whose faces count the gamma-coefficients is flag, or balanced?" With $\gamma_j$ = number of disjoint matchable $j$-pairs (release Theorem 3.4), the entry proves: (1) for every crown on $2k\ge6$ elements, $\gamma=M(C_{2k};q)-q^k$ is not the face vector of any flag complex (stronger than "no coherent flag choice"); (2) for every preorder, lexicographically least matchings form a simplicial complex with face vector $\gamma$; (3) for posets of height at most two that complex is balanced (Kőnig cover colouring). So the flag clause is answered negatively in general and the balanced clause positively for height at most two; balanced for general preorders is left open, as the entry says.

Lean (`formalization/KiwiLean/Wave17_6.lean`, statements read): `crown_counts` gives $\gamma=(1,6,9,1)$ for the 6-crown; `no_flag_representatives` gives that no family containing exactly one matching per matchable endpoint pair is flag (cliques of the one-skeleton are faces). The crown order is encoded correctly (lower 0,1,2; upper 3,4,5; $y\bmod3\in\{x,x+1\}$; comparability graph $C_6$). This is part of (1), in its weaker coherent-choice form, for $k=3$ only. The badge 🟡 and the SCOPES text ("coherent flag-choice clause fails on the six-element crown; this does not establish a general non-realizability claim for abstract flag complexes") describe the Lean part correctly. However, the last clause can be read as saying the entry does not prove the abstract claim, which it does in prose. Wording request in §8.

## 2. Correctness

Read in full the parts Lean does not cover. (1) Uniqueness of matchings on endpoint sets of size $<k$ (the symmetric difference would be a cycle of $C_{2k}$, i.e. all of it). Exactly two perfect matchings. $\gamma_2=\binom{2k}2-2k$. Flag argument: the complement graph $J$ has $2k$ edges and a unique independent $k$-set $A$ and none larger; each outside vertex has $\ge2$ neighbours in $A$ (0 neighbours enlarges $A$, 1 neighbour gives a swap); this uses $\ge2k$ edges, so $V\setminus A$ is independent, a second $k$-set. Correct; it uses only $f_0,f_1,f_{k-1},f_k$. The deduction from Aisbett–Volodin (γ-vectors of edge-subdivided cross-polytope boundaries are flag f-vectors) is valid. (2) Hereditary property: for equal-size edge sets, lex order on sorted lists is decided by the minimum of the symmetric difference; replacing a sub-matching $M'$ by a better $N'$ on the same endpoints leaves the rest $R$ disjoint from $N'$, so $(N'\cup R)\triangle M=N'\triangle M'$. Correct; bijection with endpoint pairs clear. (3) Height $\le2$: bipartite comparability graph, the degree of $\gamma$ equals $\nu$, a Kőnig cover of size $\nu$, colour each arrow by a cover endpoint; matchings get distinct colours. Correct.

## 3. Edge cases and hypotheses

$k\ge3$ needed ($k=2$ is not a crown: $C_4$ has no "non-adjacent" exception). In (2), equivalent elements allow both arrow directions; sources and targets of a matching are disjoint by definition. In (3) isolated elements are ignored. Balanced here means $\dim+1$ colours, without purity.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Evidence Press release / Zenodo 24235777 | question; γ formula (Thm 3.4) | release page opened and read in full (summary, technical account, next projects) |
| Zhong, arXiv:2611.16858 | γ formula (other form) | abstract; PDF grepped (no flag/balanced) |
| Athanasiadis–Chapoton, arXiv:2605.26916 | definitions, Conj. 5.1(d) | abstract; PDF grepped (Conj. 5.1(d) at l. 925) |
| Aisbett–Volodin, EJC 27(2) P2.43 (2020) | flag-complex realization for edge-subdivided cross polytopes | journal abstract page read; matches the use |
| Volodin, arXiv:1210.0398 | dual (2-truncated cubes) | abstract read |
| Kőnig's theorem | (3) | classical |

## 5. Prior work

Queries: arXiv `abs:"preorder polytope" OR abs:"preorder polytopes"` (all 2026 papers: 2605.26916, 2609.28507, 2611.11259, 2611.16858, 2611.35499, 2612.13283, 2612.13314; abstracts read; 2611.35499, 2611.16858 grepped for flag/balanced/crown: none), `abs:"gamma-vector" AND abs:"flag complex"`, `abs:"gamma-vectors" AND abs:flag AND abs:"f-vector"` (Park 2024 papers, general). Zenodo: `"preorder polytope"` (3: the release itself, Luo's ordinal-sum proof, a 10 Dec two-row vertex bijection), `"preorder polytopes"`, `"matchable pairs"`, `"Athanasiadis–Chapoton"`, `crown AND gamma AND flag AND preorder` (only the release and Luo), `crown AND "gamma vector"`, `2605.26916`, `"flag complex" AND "gamma-vector"` (0). No work answers the release's question. NO-EARLIER-MATCH. The arguments are short. The release's Proposition 5.7 is a different crown obstruction (triangulations) and is now distinguished in the file.

## 6. Reproducibility

`python3 results/posets-and-topology/wave-17-6-crown-gamma-complex-obstruction/checks/replay_crown_gamma_complex.py` → `7 crown gamma vectors; 300 canonical balanced complexes; 5005 six-vertex nine-edge graphs`, exit 0, under 1 s (matches the baseline). Code read: the checks match the claims (crown γ for $k\le9$, hereditary closure, cover colouring on random bipartite graphs, the $k=3$ graph obstruction). SANITY-ONLY. Replay section added. Lean not built (per brief).

## 7. Changes made

- 45ad88c [Wave 17.6] Add statement, Lean coverage, prior-work and replay sections
- 833a4ac [Wave 17.6] Make the Nevo-Petersen attribution precise

## 8. Open gaps and coordinator requests

No gap. Requests:
- `formalization/SCOPES.md` row and header text (owner's call): "Lean: for the six-element crown, γ = (1,6,9,1) and no coherent choice of matchings is flag. The prose extends this to all crowns and to arbitrary flag complexes (not in Lean)."
- `catalog.tsv` scope column: "Release next-projects #2: No for flag: no flag complex has the γ-vector of a crown (all sizes ≥ 6), so no coherent choice is flag; lexicographic matchings give a simplicial complex with face vector γ for every preorder, balanced for every poset of height ≤ 2. Balanced for general preorders and flag-sphere realization of crown H-polynomials are not addressed."
- Rank 195 is fine.
