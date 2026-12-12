---
id: Wave 12.3
rank: 199
path: partials/wave-12-3-nonrepetitive-diameter-five/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Sivaraman's 2017 Barbados problem (d); no computation of nonrepetitive chromatic polynomials of tree families found
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The partition formula for the nonrepetitive colouring polynomial of every tree of diameter at most five is correct (proof read in full; an added brute-force replay agrees on all 133 such trees of order ≤ 10); the replay the text cited was missing and is now bundled, and the catalog's root claim is not in this file.
---

## 1. Statement reviewed

For a tree $`T`$ of diameter ≤ 5 with centre edge $`ab`$ (every vertex within distance 2 of its
side's endpoint), branches $`L,R`$ and leaf counts $`d_i`$: $`P_T(z)=z(z-1)\sum_{S_L,S_R,\mathcal P}
(z-2)_p(z-2)^{\sum_{S_L\cup S_R}d_i}\prod_C F_C`$ with at most one of $`S_L,S_R`$ nonempty and $`F_C`$
the inclusion–exclusion leaf factor. Source: Sivaraman's problem in the 2017 Barbados problem list
(page opened), item (d) "Compute the nonrepetitive chromatic polynomial of trees". The entry is a
partial answer (diameter ≤ 5), and says unrestricted diameter is open. I added a Statement and
scope section quoting item (d). The opening sentences refer to a "diameter-three root analysis"
that is not in the file, and the catalog scope line claims unbounded real parts of roots at
diameter three — nothing about roots is proved here (see §8).

## 2. Correctness

Read in full. Checked each class of even paths: 2-vertex (properness: centre colours distinct,
branch ≠ own centre colour, leaf ≠ branch colour); 4-vertex: leaf–branch–centre–other centre
gives (A,B,A,B) only for a leaf of a special branch coloured with the near centre colour;
leaf–branch–centre–branch forbids the centre colour on leaves when two same-side branches share a
colour (hence $`X_C=z-1-[a_C\ge2]`$; for special blocks already excluded); branch–a–b–branch gives
the "at most one special block" condition; all other 4-vertex paths cannot repeat because ordinary
colours differ from A, B. 6-vertex paths are exactly leaf–branch–a–b–branch–leaf and repeat iff the
branches share an ordinary colour, left leaf = B and right leaf = A; inclusion–exclusion gives
$`F_C`$ (B is among the left options and A among the right ones). Special-block leaves cannot
complete a 6-vertex repetition. No longer even paths. Distinct ordinary colours: $`(z-2)_p`$.
Centre-edge existence for diameter ≤ 4 and = 5: correct. No issue found.

## 3. Edge cases and hypotheses

One-vertex tree (z), $`K_2`$, stars (diameter 2) and empty partitions are handled; all are in the
replay.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Sivaraman, 2017 Barbados open problems (Princeton page) | problem statement | page opened, item (d) read |
| Wood, Nonrepetitive graph colouring, EJC DS24 (2021), arXiv 2009.02001 | added to prior-work section | PDF opened, searched for counting/polynomial |

## 5. Prior work

Queries: arXiv `abs:nonrepetitive AND abs:polynomial` (2, unrelated), `ti:nonrepetitive` (26
titles screened; 2308.13485 abstract read — walk/stroll chromatic numbers, not counting); Wood's
survey grepped for "polynomial"/"counting" (only Rosenfeld counting). Zenodo: `nonrepetitive`
(79, none on graph colouring polynomials), `"nonrepetitive" AND polynomial`, `"non-repetitive" AND
coloring`, `"nonrepetitive coloring"` (all: one record, 2026-12-09, online pattern paintability —
not about counting polynomials), `"nonrepetitive chromatic polynomial"`, `"nonrepetitive
colouring"`, `Sivaraman AND Barbados` (0), `nonrepetitive AND tree` (2, unrelated). Web: one search
(nothing). Classification NO-EARLIER-MATCH.

## 6. Reproducibility

The text cited a replay that was not bundled (no `checks/` folder). Added
`checks/check_diameter5_polynomial.py`: brute force over colour-class partitions (validity depends
only on the partition, so $`P_T(z)=\sum(z)_{\#\text{blocks}}`$ over nonrepetitive partitions),
testing every even-vertex path, compared with the formula as polynomials in sympy.
`python3 checks/check_diameter5_polynomial.py` → `all 75 trees of diameter <= 5 and order <= 9 :
formula == brute-force polynomial` (5.5 s); with argument 10 → 133 trees (40 s). SANITY-ONLY.
Status ⬜→⚙️ (header status line left as is, per brief).

## 7. Changes made

- 9a6a239 [Wave 12.3] Bundle the missing replay; add statement, scope and prior-work sections

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` scope column (current text claims root results not in the file): "Sivaraman (2017), Barbados nonrepetitive-colouring problem (d), compute the nonrepetitive chromatic polynomial of trees. — Exact partition formula for every tree of diameter at most five (unbounded order and degree). Larger diameters, the 4-colourability consequence and root questions are not addressed."
- `catalog.tsv` status: ⬜→⚙️ (check bundled in this review); `review/computation-roles.tsv`: ⚙️ SANITY-ONLY.
- `RANKING.md` blurb: "Sivaraman's Barbados problem: exact nonrepetitive chromatic polynomial for all trees of diameter at most five via a centre-edge partition formula; general trees open."
- The header source link points to a Google Sites mirror; the Princeton page linked in the text is the one I opened.
- Rank 199 looks about right.
