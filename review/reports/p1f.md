---
id: P1f
rank: 258
path: projects/colorful-convex-partitions/19-characteristic-barrier.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — elementary obstructions to proof methods; ingredients classical (falling factorials, power-diagram/regular-triangulation duality, Hall/König)
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: P1a (02, context for 19); part-β files 09, 11, 12 (definitions of bad fair diagram and pooling used by 13/14)
summary: The cloning characteristic barrier, the first-contact obstruction, the anchored pooling obstruction and its valid-solution companion all check; definitions of pooling repair and the exact scope (anchors constructed, not computed) were added.
---

# P1f — Barriers to local repair (19, 20, 13, 14)

## 1. Statement reviewed

- **19.** For $`n>b\ge1`$ and a field of characteristic $`p`$, a coherent system of weights on injections $`F\to[b]`$ ($`F\subseteq[n]`$, $`|F|\le b`$; empty weight 1; each weight equals the sum over its one-row extensions) exists iff $`b<p`$. Barrier for local cap-one cloning in 02.
- **20.** A 3D motion of two groups of five (stock A6 B2 C2) with unique first contact after which no redistribution of only the four contact points yields a valid grouping.
- **13.** (Prop. 1) In a 3D power diagram with every cell full-dimensional, slopes affinely spanning, every 4 slopes and every 5 lifted scores affinely independent, no union of $`\ge2`$ but not all cells is convex. (Prop. 2) Anchors added to a bad fair diagram defeat every proper pooling repair, every repair freezing old A sets, and (with $`m`$ copies) every repair moving $`<m`$ majority points per row.
- **14.** The anchored inputs (built from the explicit 40-point base) still have a valid 2+3+3 regular partition.

## 2. Proof read

- **19.** Uniform weights $`1/(b)_{|F|}`$ satisfy the marginals (checked: $`(b-|F|)/(b)_{|F|+1}=1/(b)_{|F|}`$). For $`b\ge p`$: conditioning on a nonzero-weight injection of $`b-p`$ rows gives a normalized system on $`>p`$ rows and $`p`$ slots; singleton weights for a fixed slot sum to 1 over each $`p`$-set, hence all equal (swap argument, needs $`\ge p+1`$ rows — true since $`n>b`$), and $`p\cdot c=1`$ is impossible. OK. Matches the chain-map identity used in 02 (I added a context paragraph).
- **20.** All claims recomputed: contact determinant $`2t`$; at $`t>0`$ group 1 meets $`z=0`$ only at $`(-1,0,0)`$, group 2 in the B–C segment; at $`t<0`$ the origin is on the segment from $`(0,0,t/2)`$ to $`(0,0,1)`$ and in group 2's hull; forced assignment (each group exactly three A). OK, and checked on an explicit rational instance (§6).
- **13.** Regular-triangulation duality; first facet crossing; triangle closure (I added why no sector angle equals $`\pi`$: non-parallel bisector normals); propagation over the connected tetrahedral dual graph. Pooling obstruction is valid **under the definition that pools' point sets must have pairwise disjoint hulls** (this is how pooling is used in 10/11); I added that definition explicitly — without it, $`a_I,b_I`$ could sit in different groups of pool $`I`$ and there would be no contradiction. Freezing variant and $`m`$-copy robustness checked. Concrete data: genericity determinants (70, 56) and homogeneous coordinates with $`w>0`$ checked.
- **14.** Perfect matching of a 3-regular bipartite multigraph; balanced weakly connected digraph is strongly connected (source-SCC argument); anchor edge completed to a cycle plus loops = permutation; each padding point realised in an open old-cell ∩ new-cell neighbourhood. Macro + ε·local scores realise one power diagram. OK.

## 3. Edge cases and hypotheses

19 needs $`n>b`$ only in the $`b\ge p`$ direction. 20's general position holds for small $`|t|\ne0`$ only (stated). 13 requires every cell to have interior (true for the concrete data: three unique-cell A points per cell). 14's "explicit families" overstated: the anchors and padding points are produced by existence arguments; reworded to "built from an explicit base input".

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| Power diagram ↔ regular triangulation duality (CGAL docs, Aurenhammer 1987) | 13 Prop. 1 | standard; not opened |
| Hall/König for regular bipartite multigraphs | 14 | standard, proof sketched in file |
| Part-β notes 09–12 (bad fair zero, pooling, repair criterion) | setting of 13/14 | read for definitions only; their proofs are part β's |

## 5. Prior work

Same literature search as P1a/P1c. No statement of these specific obstructions found; PRIORITY.md already disclaims priority for Hall repair and contact-only counterexamples. **NO-EARLIER-MATCH** (elementary).

## 6. Reproducibility

- 13/14 rely on `checks/colorful-eight-two-chart-padding-exact-certificate-2026-12-05.py` for the concrete base-input facts (THEOREM-CRITICAL for the concrete instance; Props. 1–2 and the padding lemma are by hand). Run from a clean worktree: both expected lines printed, exit 0, ~2 s. Code review: exact integers/Fractions; checks tie sets equal stated eligibility for all 40 points, A masses 3 and minor mass 2 per cell, the signed functional $`-1/10`$ in every cell, the 11-point Hall witness with capacity 10, macro and local strict charts on all 40 points, connectivity of the 16-vertex incidence graph, 70 + 56 genericity determinants, and all $`\binom{40}{4}`$ base determinants. The `modular_rank` check of tie constraints is mod a prime (lower bound on rank, adequate for its purpose, not used by the proofs).
- 19, 20: no computation needed. Added `checks/check-first-contact-example.py` (SANITY-ONLY; explicit rational free coordinates; verifies the unique coplanar quadruple at $`t=0`$, general position and hull disjointness/intersection at $`t=\pm1/1000`$, and the forced redistribution). PASS, <1 s.

computation_role MIXED: THEOREM-CRITICAL for the concrete data in 13/14, none for 19, SANITY-ONLY for 20.

## 7. Changes made

- 5614e8b [P1f] Add an exact instance of the first-contact obstruction
- 68a5a61 [P1f] State the cloning barrier and first-contact obstruction precisely
- dc1f97b [P1f] Define pooling repair and scope the anchored obstructions

## 8. Open gaps and coordinator requests

None open. Requests:

1. `AUDIT.md` table: append `| check-first-contact-example.py | SANITY-ONLY exact instance of the first-contact obstruction (note 20). |`.
2. `README.md` register, row "Rounding and its limits": the phrase "valid solution in a different chart" is fine; if catalog text says "explicit families", change to "families built from an explicit base input (anchors constructed, not computed)".
3. Part β should confirm that 10/11 define pooling with pairwise disjoint pool hulls, matching the definition now written in 13.
