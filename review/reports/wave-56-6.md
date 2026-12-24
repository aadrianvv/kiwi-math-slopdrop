---
id: Wave 56.6
rank: 155
path: results/graphs-and-algorithms/wave-56-6-robust-chromatic-prescribed-unions/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends Bacsó–Patkós–Tuza–Vizer (2023/2024) Thm 5(iv) (factor-1 sharpness, coefficient 2k+1) and Wave 51.5 (b_k ≤ k) to every prescribed factor tuple
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: Wave 51.5 (b_k ≤ k lemma, reproved in the file)
summary: For every k ≥ 2 and prescribed robust chromatic numbers q_1..q_k of the factors, the attainable values of χ_1 of the union are exactly the integers in [max q_i, b_k·∏q_i]; the amplification and interpolation arguments are correct.
---

## 1. Statement reviewed

$`c=\chi_1`$ = least number of classes in a vertex partition into induced pseudoforests
(source Prop. 1(i)). $`b_k=\max\{c(X): E(X)`$ splits into $`k`$ pseudoforests$`\}`$. For $`k\ge2`$
and positive integers $`q_1..q_k`$, $`Q=\prod q_i`$:
$`\{c(G_1\cup\dots\cup G_k): V(G_i)=V,\ c(G_i)=q_i\}=[\max q_i,\,b_kQ]\cap\mathbb Z`$; also
$`\lceil(2k+1)/3\rceil\le b_k\le k`$, so $`b_2=2`$, $`b_3=3`$.

Source: Bacsó–Patkós–Tuza–Vizer, arXiv 2305.01923 v1 (3 May 2023), Graphs Combin. 40
(2024) art. 89 (Crossref). Problem 3 (arXiv numbering, opened): (i) matching bounds for the
union of $`k`$ graphs; (ii) for $`k,t\ge2`$ compare the union with $`\prod\chi_1(G_i)`$ when all
$`\chi_1(G_i)\ge t`$. The entry answers (ii) completely (below, equal and above the product
all occur, and exactly which values) and reduces (i) to $`b_k`$; the header says so
accurately. The published version was not accessible (Springer login), so the problem
numbering is checked against arXiv v1 only.

## 2. Correctness

Read in full (short):
- **Upper bound:** cells of the product of optimal partitions; each cell's union is a
  union of $`k`$ pseudoforests, so ≤ $`b_k`$ colours; disjoint palettes. ✓
- **$`b_k\le k`$:** peeling vertices of degree ≤ $`2k-1`$ leaves a $`2k`$-regular core (density
  $`e\le k|U|`$); greedy along a spanning tree with parents after children: nonroots have ≤
  $`2k-1`$ earlier neighbours, so some colour has ≤ 1; the root has $`2k`$, so some colour has
  ≤ 2; classes are forests until the root, then pseudoforests; reinsertion of peeled vertices
  adds vertices with ≤ 1 neighbour in their class. ✓ $`b_k\ge\lceil(2k+1)/3\rceil`$ from
  $`K_{2k+1}`$ and Example 1. ✓
- **Amplification:** checked $`c(G_i)\le q_i`$ (no $`G_i`$-edges between cells with the same
  $`i`$-th coordinate); union = complete join of cells. Primary-cell argument: a colour with
  ≥ 3 vertices in one cell and ≥ 2 in another contains $`K_{3,2}`$ (6 edges, 5 vertices); so
  in each cell non-primary colours cover ≤ $`2r`$ vertices; $`M=2b_kQ+1>2r`$ copies give a
  copy of $`X`$ coloured by primary colours only, needing $`b_k`$ of them; distinct primary
  colours across cells force $`r\ge b_kQ`$. ✓
- **Private blocks:** $`K_{3q_i}`$ has $`\chi_1=q_i`$ (Example 1); disjoint-union rule
  (Thm 5(ii)) gives $`c(G_i)=q_i`$ and does not raise the union above $`b_kQ\ge q_i`$. ✓
- **Interpolation:** monotone (Thm 5(i)), +1 per edge (singleton colour), factors fixed at
  $`q_i`$ throughout; starts at $`\max q_i`$. ✓

## 3. Edge cases and hypotheses

$`q_i=1`$ allowed (private block $`K_3`$); all $`q_i=1`$ recovers the source's factor-1 example.
$`k=1`$ is excluded and trivial. Edges lying in several $`G_i`$ are harmless.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Bacsó–Patkós–Tuza–Vizer, arXiv 2305.01923 | Prop. 1(i), Example 1, Thm 5(i),(ii),(iv), Problem 3 | opened (arXiv v1), read |
| Wave 51.5 companion | $`b_k\le k`$ | read in this repository; the argument is reproduced in the entry and checked above |
| 2305.01927, 2401.08324 (follow-ups) | none (searched for overlap) | abstracts via arXiv API |

## 5. Prior work

Queries: arXiv `abs:"robust chromatic"` (4: the source, its companion 2305.01927, planar
note 2401.08324, one unrelated), `all:"robust chromatic number"` (3, same),
`abs:"quasi-unicyclic"` (0), `abs:"1-removed"` (64, unrelated), pseudoforests+partition+vertex
(2, unrelated). Zenodo: `"robust chromatic"`, `"2305.01923"`, `"quasi-unicyclic"`,
`pseudoforest AND union AND chromatic`, `"robust coloring" AND union`,
`pseudoforests AND robust` (all 0), `Bacsó AND Tuza` (1, unrelated induced-tree note).
Web search on the union problem: only the source, the planar note (Kardoš–Lužar–Soták,
Opuscula 2025) and the companion (DMGT 2025); none treats unions with prescribed factors.
Classification NEW-EXTENSION: the source has the coefficient $`2k+1`$ and a factor-1 lower
example; Wave 51.5 has $`b_k\le k`$; new here is the exact attainable interval for every
prescribed tuple.

## 6. Reproducibility

`python3 results/graphs-and-algorithms/wave-56-6-robust-chromatic-prescribed-unions/checks/prescribed-robust-union-replay.py`
→ exit 0, < 0.1 s, six lines ending `(2, 2, 2): … sharp endpoints 2 and 24.` (matches
baseline). Code read: it checks the factor colourings and the pseudoforest decomposition of
$`K_5`$, $`K_7`$; the printed endpoints are not computed optima. SANITY-ONLY; said so in the
new Reproducibility section.

## 7. Changes made

- ce9ec51 [Wave 56.6] Add prior-work section, companion link and replay
- d3bf43c [Wave 56.6] State the source's Theorem 5(iv) bounds correctly in the credit

## 8. Open gaps and coordinator requests

No gap. Requested `catalog.tsv` credit column: "Source Thm 5(iv) (coefficient 2k+1, factor-1 example from K_{2k+1}); b_k ≤ k is the Wave 51.5 companion. New: exact attainable interval [max q_i, b_k·Q] for every prescribed factor tuple." Scope column unchanged. Rank 155 reasonable. This entry depends on the Wave 51.5 lemma, which is reproved inline, so the verdict does not wait on Wave 51.5's review.
