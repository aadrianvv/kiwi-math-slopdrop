---
id: Wave 40.2
rank: 165
path: self-posed/wave-40-2-height-three-lattices-left-linear-nci/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: Amarilli–Monet–Suciu 2024 (no-zero and one-zero cases), Yang Zenodo 22082890 (24 Aug 2026, join-tree condition); height-4 counterexamples by Wilhelm 2026
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The left-linear construction for every lattice of height at most three (scheduling of shared atoms when the bottom cancels) is correct, so height four is the minimum height of an NCI counterexample; two untraceable credits ("Wave 39" explicit height-4 example, "Arévalo census") were replaced.
---

## 1. Statement reviewed

For every finite lattice $P$ with $\ge2$ elements and longest chain of length $\le3$, $P\setminus\{\top\}$ is obtained by a left-linear sequence of disjoint unions and subset complements of sets $S_v=\{u\le v\}$, $v\ne\top$, $\mu(v,\top)\ne0$ (a winning toggle sequence in Wilhelm's terms). Corollary: the minimum height of a lattice with no winning (left-linear or general) da-tree is 4. Self-posed; it bounds from below the height in Wilhelm's open question (arXiv:2608.27416 §9 asks for the smallest counterexample by size). Conventions checked against Wilhelm 2608.19414 §2–3 ($\mu(\top)=1$, $\mu(v)=-\sum_{u>v}\mu(u)$; $S_v$ = $v$ and its descendants) and 2608.27416 Def. 3.1: they match the entry.

## 2. Correctness

Read in full. Structure: every element other than $\top,\bot$, coatoms is an atom; $\mu$(coatom)$=-1$, $\mu(x)=r_x-1$ for a non-coatom atom; $\mu(\bot)=-(1-m+\sum_x(r_x-1))$. Recomputed $\sum_a w_a=\sum_x r_x-m=A-1$ when $\mu(\bot)=0$. Case $\mu(\bot)\ne0$: each step legal ({⊥} available; private parts disjoint). Case $\mu(\bot)=0$: invariant (bottom absent, $s(U)$ shared atoms held); the swap needs a missing atom outside $H[a]$, which exists because $|{\rm held}\cup H[a]|\le s(U)+d(a)-1\le A-1$; after adding the coatom there are $s(U\cup a)+1\ge1$ held atoms so the subtraction is legal; at the end $s+1=A$. Ordering lemma checked: a $-1$ is inserted only when $s+w_j>A-1\ge w_j$, so $s\ge1$; running out of $-1$'s would contradict total $A-1$; in fact no $-1$'s remain at the end (the "remainder" step is vacuous). $A=0$ forces $m=1$. Lattice condition (two coatoms share at most one atom, since their meet is an atom or ⊥) is implicitly used and holds. Corollary: Wilhelm's $P_{p,\mathfrak m}$ has levels ⊤, points, $c_{i,j,z}$, $b_{i,j}$, ⊥ (2608.19414 §8 count; 2608.27416 §2), height 4. No error.

## 3. Edge cases and hypotheses

Two-element lattice, chains of length 2 and 3, atoms that are also coatoms ($d=0$, $w=-1$), $A=1$ (all $w=0$): all covered.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Amarilli–Monet–Suciu, arXiv:2401.16210 | problem, partial results, census | opened; §1, §6 statement, §7 read |
| Wilhelm, arXiv:2608.19414 | lattice/toggle formulation, height-4 left-linear counterexample | opened; §2–3, §8, §9 read |
| Wilhelm, arXiv:2608.27416 (v2) | da-tree definition, general counterexample, §9 question | opened; §2–3, §8–9 read |
| "Wave 39's separate result … explicit height-four example" (original) | corollary's upper bound | **not resolvable**: no Wave 39.x NCI entry in `catalog.tsv`; no explicit height-4 counterexample exists in the literature (Wilhelm's is first-moment). Replaced. |
| "Arévalo's finite census … through 15 elements" (original) | context | **not resolvable** (arXiv, Zenodo and web search). Replaced by AMS §7 census (base sets ≤5). |
| Yang, Zenodo 22082890 | (added) closest sufficient condition | record and PDF read (abstract, grep) |

## 5. Prior work

Queries: arXiv `all:"non-cancelling"` (newest first: only AMS 2024 and Wilhelm's two 2026 papers relevant); web search "Arévalo non-cancelling intersections conjecture lattices census" (nothing); Zenodo `"non-cancelling intersections"` (1 hit: Yang 22082890, created 2026-08-24T14:44 UTC), `"non-cancelling"` (19, none other relevant), `"toggle game" AND lattice`, `"dot-algebra"`, `2401.16210`, `2608.27416`, `2608.19414` (0 each). Yang's join-tree condition is a different sufficient condition (no mention of height/atoms; fails when the cancelled bottom is a separator), so it does not contain the theorem. AMS settle no zeros (Fact 4.8) and one zero on Boolean lattices; height-3 lattices may have many zeros (private atoms and ⊥). Classification NO-EARLIER-MATCH.

## 6. Reproducibility

Proof is self-contained; the script is SANITY-ONLY. Ran from clean worktree: `python3 self-posed/wave-40-2-height-three-lattices-left-linear-nci/checks/height_three_nci.py` → `188255 small distinct linear incidence families replayed; 3465127 legal leaf moves`, exit 0, 3.0 s (baseline 13 s). Read the code: it implements both branches with legality assertions and checks the final state; leaves used have nonzero Möbius value by construction; enumerates labelled families with ≤6 coatoms (the word "distinct" means distinct labelled families, not isomorphism classes). Added a Reproducibility section.

## 7. Changes made

- 828dede [Wave 40.2] Replace two untraceable credits, add prior-work and replay sections

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Left-linear construction for all height <= 3 only. Height-4 counterexamples are Wilhelm's (arXiv 2608.19414, 2608.27416; non-explicit); conjecture and small-case search Amarilli–Monet–Suciu 2024."
- The phrase "finite census credited" in the current credit should go (the "Arévalo census" could not be traced). `ARCHIVE-REQUESTS.md`: ask the proof-development agent for the sources of "Wave 39's … explicit height-four example" and "Arévalo's finite census … through 15 elements".
- Rank 165 is fine.
