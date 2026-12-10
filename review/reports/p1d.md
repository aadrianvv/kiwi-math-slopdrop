---
id: P1d
rank: 53
path: projects/colorful-convex-partitions/01-clustered-majority.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — closest Biniaz–Maheshwari–Nandy–Smid 2017 (planar hemisphere case) and BRSZ 2019 Thm 4 (two minority colors)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (HKV Lemma 4 count criterion; Borsuk–Ulam; transportation duality)
summary: The central recursive cap theorem and the clustered-majority theorem with one quota of outliers check line by line; statements were made explicit and prior work credited.
---

# P1d — Clustered-majority theorem (01)

## 1. Statement reviewed

**Theorem A.** $`2n`$ nonzero vectors in $`\mathbb R^3`$ ($`n\ge2`$), any three linearly independent, each color $`\le n`$: some central plane avoiding them gives two nonempty even shores in which every color is at most half its shore; iterating gives $`n`$ bichromatic pairs via a binary hierarchy of central planes.

**Theorem B.** Fixed $`2n`$ minority points (any number of colors, each $`\le n`$) and center $`c_0`$ with all triples of vectors from $`c_0`$ linearly independent. There is $`\varepsilon>0`$ such that for every $`a\ge1`$ and every set of $`na`$ points of a majority color $`A`$, all but at most $`a`$ in $`B(c_0,\varepsilon)`$, whole input in general position, the input splits into $`n`$ colorful (3-color) groups of size $`a+2`$ with pairwise disjoint hulls; with no outliers, realisable by one strict power diagram.

## 2. Proof read

- **Ham-sandwich case (a color of size $`n`$).** Odd map $`S^2\to\mathbb R^2`$, zero by Borsuk–Ulam; limit plane has $`\le2`$ boundary vectors (any three independent), linearly independent so both signs can be prescribed by a normal perturbation. Bracketing strict $`\le n/2\le`$ strict+boundary (added). Odd $`n`$: shores $`n-1`$ and $`n+1`$; caps checked for designated and pooled colors. OK.
- **Markers.** If a chamber with both shores nonempty has no marker: even sizes ⇒ admissible; odd sizes ⇒ all excesses $`\le-1`$, a toggle changes excess by $`\pm1`$ (computation added), shores of size $`\ge3`$ (a size-1 shore has a marker). OK.
- **Empty chambers.** Hemisphere case: adjacent hull vertices of distinct colors give an admissible 2 vs $`2n-2`$ split (caps $`n-1`$). Otherwise all hull vertices color $`z`$; incident edges/squares involve only hull vertices (color $`z`$); the big shore ($`\ge2n-2`$) has no strict majority. Labels constant there. OK.
- **Edges.** A shore never shows two different markers across one toggle; a color cannot switch marker sign since $`\mathrm{exc}_-=2c-2n-\mathrm{exc}_+`$ forces a variation $`\ge4`$ (uses $`c\le n-1`$). OK.
- **Squares.** Rechecked both cases (distinct optional colors / same color $`x`$, where $`x`$ may gain $`+2`$ and become a marker beside the starting marker): at most three vertices, no color with both signs, so the boundary loop lies in a bipartite graph on $`\le3`$ vertices — a forest — and fills. OK.
- **Contradiction.** Free involutions on dual cells and on $`G`$ (edges $`(+,j)(-,k)`$, $`j\ne k`$, are not fixed); an equivariant $`S^2\to G`$ would map the generator of $`\pi_1(\mathbb{RP}^2)`$ to a nontrivial torsion element of a free group. OK.
- **Theorem B, clustered version.** Uniform $`\varepsilon`$ from strict minority signs; tilts break ties; offsets within $`\varepsilon`$; exact counts $`q_1a,q_2a`$ per child; leaves separated at their lowest common ancestor. Power-diagram realisation via lexicographic scores. OK.
- **Outliers.** Recomputed: clustered point in group $`i`$ gives $`b_j-b_i\le2M\varepsilon`$ for all $`j`$; only one group can lack clustered points and it holds all $`a`$ outliers; raising $`b_j`$ to $`\min_{i\ne j}b_i-2M\varepsilon`$ keeps all assignments weakly optimal ($`s_j\cdot(x-p)+b_j\le\min b-M\varepsilon\le s_i\cdot(x-p)+b_i`$); range $`\le4M\varepsilon`$; $`\varepsilon<\Delta/(4M)`$ keeps minority margins strict; slopes pairwise distinct since $`\Delta>0`$; general position gives disjoint hulls. OK. The "tube" remark was vague; I made the condition explicit ($`L=\bigcap\ker(s_i-s_l)\ne0`$) and checked it.

## 3. Edge cases and hypotheses

$`n=1`$ trivial; $`n=2`$ ham-sandwich case gives 2+2. Colors at cap $`n`$ only enter the ham-sandwich step; afterwards $`c\le n-1`$ is essential (used in the empty-chamber and sign-switch steps). Majority color must differ from minority colors (now stated). With two minority colors the profile has $`m=d=3`$ and is already covered by BRSZ Thm 4 (now stated).

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| Borsuk–Ulam (odd map $`S^2\to\mathbb R^2`$) | ham-sandwich step | standard |
| HKV arXiv:1602.02264 Lemma 4 | feasibility of the stock | opened and read |
| Biniaz–Maheshwari–Nandy–Smid, Comput. Geom. 2017 | planar hemisphere analogue | abstract / talk abstract only (no arXiv version found) |
| Kano–Kynčl arXiv:1503.06856, Thm 2 | planar multicolor matchings | opened and read |
| BRSZ arXiv:1705.03953 Thm 4 | two-minority case known | opened and read |
| Aurenhammer–Hoffmann–Aronov 1998 | assignment duality / power diagrams | not opened (classical LP duality suffices) |

## 5. Prior work

Queries as in the P1a report (shared literature search), plus arXiv `ti:"plane matchings in multipartite"` (0), `abs:"central" AND abs:"ham sandwich" AND abs:colored` (1, unrelated: arXiv:2408.14337), web search for the Biniaz et al. arXiv version (none found; thesis arXiv:1610.06457 covers related material). No earlier statement of Theorem A for rays in no common hemisphere, nor of Theorem B, was found. **NO-EARLIER-MATCH**, with explicit credit for the hemisphere/planar case and the two-minority case.

## 6. Reproducibility

No theorem-critical computation. `checks/colorful-central-rainbow-pair-tree-2026-12-05.py` (SANITY-ONLY) run from a clean worktree: `Exact successful ray partitions: 320`, exit 0, ~2.4 s. Coverage note: it searches central planes through two rays with all boundary assignments (exhaustive for central cuts by the cone argument) on random colorings. I additionally ran an independent adversarial test (not shipped; scratch) with profiles $`(n,n)`$, $`(n,n-1,1)`$, $`(n-1,n-1,2)`$, $`(n-1,n-1,1,1)`$, $`(n,1,\dots,1)`$, $`(2,\dots,2)`$ for $`n=2,\dots,8`$, half of them in a hemisphere: 630 instances, a full recursive cap tree found in all.

## 7. Changes made

- 494d220 [P1d] Add precise statements, prior work and replay notes to clustered majority

## 8. Open gaps and coordinator requests

None open. README register row for the clustered-majority theorem is accurate; suggested credit addition for RANKING/catalog: "two-minority-color profiles already follow from BRSZ 2019 Thm 4; new for ≥3 minority colors."
