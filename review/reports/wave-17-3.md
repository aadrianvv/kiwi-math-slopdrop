---
id: Wave 17.3
rank: 173
path: results/graphs-and-algorithms/wave-17-3-cayley-completion-extremizers/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — source Fokam Souop–Bitjoka arXiv 2608.30894 (31 Aug 2026); the even-n step is a special case of Bollobás–Eldridge (1978) packing, now credited
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The γ+ half of Fokam Souop–Bitjoka's Conjecture 13 holds for even n and fails for every odd n ≥ 5 (star and broom tie, Lean-checked at n = 5), and the star is the unique γ△ maximizer for all n ≥ 4 with the broom the unique runner-up for n ≥ 7; correct, with the even-n step credited to Bollobás–Eldridge.
---

## 1. Statement reviewed

For connected $`G`$ on $`n\ge4`$ vertices with $`m`$ edges, $`\gamma^+(G)`$ = min insertions to
reach an abelian Cayley graph on the same vertex set, over $`m`$; $`\gamma_\triangle(G)`$ = min
insertions+deletions to reach a connected abelian Cayley graph, over $`m`$. Claims: (i) the
star is the unique $`\gamma^+`$ maximizer for even $`n`$; for odd $`n`$ the maximizers are
exactly the star and the broom $`B_n`$, both $`(n-2)/2`$; (ii) the star is the unique
$`\gamma_\triangle`$ maximizer, $`2-3/(n-1)`$; for $`n\ge7`$ the broom is the unique runner-up,
$`2-5/(n-1)`$.

Source (opened): arXiv 2608.30894 v1, 31 Aug 2026. Conjecture 13: the star is the unique
maximizer of $`\gamma^+`$ for $`n\ge4`$ and also of $`\gamma_\triangle`$. Problem 1: prove it;
for $`\gamma^+`$ it suffices that complements of non-star trees have a perfect matching (even
$`n`$) or a Hamiltonian cycle (odd $`n`$). Conventions (connected hosts for $`\gamma_\triangle`$,
Convention 23; normalization by $`m`$) match. The entry answers both halves; the catalog
scope line says so accurately.

**Lean.** `formalization/KiwiLean/Wave17_3.lean`, `insertion_uniqueness_false`: on 5
vertices, star and broom are connected and non-isomorphic, both have `gamma = 3/2`, and every
connected graph has `gamma ≤ 3/2`; `Cayley` = connected graph presented by a symmetric
zero-free connection set of some abelian group under a bijection. This is the $`n=5`$
instance of the odd-order refutation. Not covered: other $`n`$, the even case, and all of
the $`\gamma_\triangle`$ results. SCOPES row is accurate.

## 2. Correctness

Read in full (everything outside the Lean instance):
- **Odd $`n`$ tie:** odd-order abelian Cayley graphs have even degree; the broom has a vertex
  of degree $`n-2`$ (odd), so its only host is $`K_n`$; non-stars with $`\Delta=n-2`$ are exactly
  brooms. ✓
- **Odd $`n`$, $`\Delta\le n-3`$:** complement has $`\delta\ge2`$; $`j`$ vertices of complement degree
  ≤ $`j`$ would use $`j(n-2-j)>n-2`$ of the tree's degree excess (checked endpoints $`j=2`$,
  $`(n-1)/2`$ for $`n\ge7`$); Pósa applies; $`n=5`$ is $`P_5`$. Host $`K_n`$ minus a Hamiltonian
  cycle is connected (contains $`\pm2`$). ✓
- **Even $`n`$:** the augmenting-path argument (unmatched vertices form a tree clique; each
  matched edge lies in the neighbourhood of $`x`$ or of $`y`$; so the tree is a double star or a
  star; explicit perfect matching for the double star) is correct. ✓
- **$`\gamma_\triangle`$:** every connected non-star has a (not necessarily induced) $`P_4`$;
  cyclic labelling shares 3 edges: cost ≤ $`m+n-6`$; normalized below the star value for
  $`n\ge6`$ and below 1 for $`n=4,5`$. Star value from the source's Theorem 8 (re-derived:
  ≤ $`d`$ shared edges at the centre, $`d\ge2`$). Runner-up: non-trees strictly better for
  $`n\ge7`$; trees with a 4-edge linear forest (diameter ≥ 4, or double stars with ≥ 2 leaves at
  each centre) cost ≤ $`2n-9`$; brooms share ≤ $`d+1`$ edges, so cost ≥ $`2n-7`$, attained. ✓

## 3. Edge cases and hypotheses

$`n=4`$: even case (only star and $`P_4`$). $`n=5`$: Lean. $`n=6`$: runner-up not claimed. The
$`\gamma_\triangle`$ lower bounds need connected hosts ($`d\ge2`$), which is the source's
convention.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Fokam Souop–Bitjoka, arXiv 2608.30894 | definitions, Thm 8, Thm 12 + reduction, Conj. 13, Problem 1, Convention 23 | PDF opened and read |
| Pósa 1962, real.mtak.hu/201261 | Hamiltonicity criterion | repository record opened (title, journal, pages); statement standard |
| Bollobás–Eldridge, JCTB 25 (1978) (added) | even-n step as a packing special case | statement and the seven exceptional pairs read in Győri–Kostochka–McConvey–Yager, arXiv 1501.02488, Thm 4 |
| arXiv 2611.38607, 2611.38617 (same authors, 28 Nov 2026) | checked for overlap | PDFs opened; they mention the completion problem but not Conjecture 13 |

Removed from the file (untraceable credit), original wording kept here:
"The fixed-order Cayley edit question is distinct from the same authors' later induced
embedding into a group of variable order (arXiv:2611.38607), and from the Omega Institute's
later tracked induced-host double-star and odd-cycle results." — "Omega Institute" results
could not be identified.

## 5. Prior work

Queries: arXiv `all:"Cayley completion"` (3: source, 2609.01523 signal-processing follow-up
by the same authors, unrelated), `all:"Cayley edit distance"` (source only),
`au:Fokam_Souop` (10, later papers on induced/isometric embeddings). Zenodo:
`"Cayley completion"` (2: authors' census deposit 21944455 of 15 Aug 2026 and code deposit
24107912 of 10 Nov 2026, data/code only), `"Cayley edit distance"`, `"2608.30894"`,
`Cayley AND completion AND star AND broom`, `abelian AND Cayley AND "completion number"`
(all 0), `Fokam` (161, none on this question; 24803094 by Z. He, 3 Dec 2026, is on
degree-forcing for induced hosts, a different question). Web: Hamiltonian complements of
trees / tree–cycle packing (no characterization located); Bollobás–Eldridge packing
(found; covers the even case). Classification NO-EARLIER-MATCH for the theorem; the
even-$`n`$ step is a known special case and is now credited; the odd-$`n`$ tie is a two-line
parity observation that the source's census missed.

## 6. Reproducibility

`python3 results/graphs-and-algorithms/wave-17-3-cayley-completion-extremizers/checks/replay_cayley_extremizers.py`
→ exit 0, 0.55 s, `22 exact tree/Cayley host censuses; 1260 complement matching,
Hamiltonicity, or Pósa profile replays` (matches baseline). Code read: exact over all abelian
groups of order 4–7 for trees only; random-tree checks for $`8\le n<50`$. SANITY-ONLY. Lean not
built. Reproducibility section added.

## 7. Changes made

- 11f4d9d [Wave 17.3] Rewrite prior-work section with exact source items and packing credit

## 8. Open gaps and coordinator requests

No gap. `catalog.tsv` credit column (currently empty): "Source reductions and star values: Fokam Souop–Bitjoka (arXiv 2608.30894, Thm 8, Thm 12). Even-order complement matching is a case of Bollobás–Eldridge (1978); odd-order Hamiltonicity via Pósa." Scope column unchanged. Rank 173 reasonable (short arguments, but it settles a fresh conjecture in both directions).
