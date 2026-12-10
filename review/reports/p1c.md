---
id: P1c
rank: 66
path: projects/colorful-convex-partitions/06-three-group-obstruction-and-dimension-lift.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — closest Akopyan–Karasev 2012 and Bereg et al. 2017 (no proportional/balanced cut examples, stricter notion)
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (HKV Lemma 4 count criterion; 04 uses the dimension lift of 06)
summary: The explicit 15- and 40-point 3D instances with valid (regular) colorful partitions but no feasible first plane cut replay exactly and were independently re-verified; cloning and dimension transfers check; statements and ranges made explicit.
---

# P1c — First-cut obstructions (06, 04)

## 1. Statement reviewed

A *feasible first plane cut* of an instance feasible for $`n`$ groups of size $`k`$ in $`\mathbb R^d`$ is a hyperplane avoiding the points with $`qk`$ and $`(n-q)k`$ points on its open sides ($`1\le q\le n-1`$), each side feasible (HKV Lemma 4 count criterion) for its group count.

- (06a) A 15-point general-position instance in $`\mathbb R^3`$, stocks $`(9,2,2,2)`$, $`n=3,k=5`$: strictly regular colorful partition, no feasible first cut. (06b) $`n=3`$ is minimal. (06c) Same for $`k\in\{5\}\cup\{k\ge8\}`$. (06d) Every $`d\ge3`$, $`k\in\{d+2\}\cup\{k\ge d+5\}`$. (06e) In saturated profiles the lift transfers nonexistence of partitions upward.
- (04a) A 40-point instance, stocks $`(24,6,5,5)`$, $`n=8,k=5`$: two valid partitions (one strictly regular), no feasible first cut. (04b) $`k=3t+2`$ and $`k\ge19`$. (04c) every $`d\ge3`$, $`k\in\{d-1+3t\}\cup\{k\ge d+16\}`$.

Stated (and kept) as obstructions to recursive-cut proof methods, not counterexamples.

## 2. Proof read

- **Exhaustiveness of plane enumeration.** Cone of $`(u,b)`$ weakly realising a strict sign pattern: full-dimensional, pointed (points affinely span $`\mathbb R^3`$), the sum of signed evaluations is positive off $`0`$ so the slice is a compact polytope; a vertex has three independent tight point constraints, hence a plane through exactly three points (general position) with all others strictly on their sides. So enumerating planes through triples with all $`2^3`$ boundary assignments covers every strict cut. OK.
- **Feasibility test in the replays.** They test "$`3q`$ A points on the $`q`$-side and every minor color $`\le q`$ there and $`\le n-q`$ on the other side". Checked equivalent to the HKV count criterion here: each colorful 5-set has $`\le3`$ A, total A $`=3n`$, so a feasible $`q`$-side has exactly $`3q`$ A and $`2q`$ minor points, and $`\sum\min(\cdot,q)\ge3q`$ then means every minor $`\le q`$. Added this sentence to both files. Independently re-verified with the general criterion (§6).
- **Validity of the displayed partitions.** Weak separator through three points of the two groups + general position ⇒ disjoint hulls (boundary sets are disjoint subsets of $`\le3`$ affinely independent points). Regular scores: margins $`999935`$ (15 points) and $`7131`$ (40 points) recomputed by the replays. OK.
- **Minimality (06b).** Two disjoint compact convex hulls are strictly separable; both groups are feasible sides. OK.
- **Cloning.** Limit plane exists (unit normals compact, offsets bounded since both sides nonempty); strict A originals $`\le3q\le`$ available; boundary $`\le3`$ affinely independent points can be put on prescribed sides. Uneven cloning: recomputed deviations — per group $`+2/3`$ and $`-2/3`$ at most; totals $`2`$ (three groups) and $`16/3`$ (eight groups); thresholds $`a\ge7`$ and $`a\ge17`$. OK. Resulting ranges: $`\{3t+2\}\cup\{a\ge7\}`$ gives $`k\in\{5\}\cup\{k\ge8\}`$ for 06; $`\{3t+2\}\cup\{k\ge19\}`$ for 04.
- **Dimension lift.** The embedded configuration is not in general position (all old points in a $`d`$-flat) — the text relies on small generic perturbations; I made this explicit. Saturation forces each new color once per group (each group's $`d+r-1`$ non-A points have distinct colors and each new color has $`n`$ points). Limit normal $`(u,v)`$ with $`u=0`$ forces $`b=0`$ then $`v=0`$: contradiction. Restriction to $`\mathbb R^d`$ gives a forbidden original cut. Old-side feasibility checked ($`qa`$ A, $`q(d-1)`$ old non-A, each $`\le q`$). Regular extension via base point in the hull (scores at a convex combination). Upward transfer of nonexistence (06e): same height argument per pair; projected groups $`d`$-colorful of size $`k`$. OK.

## 3. Edge cases and hypotheses

"Minimum nonzero determinant" wording in 04/AUDIT suggested some zero determinants; actually all are nonzero (the script aborts on a zero) — reworded. Collinear triples would make some 4-point determinant vanish, so general position is fully checked. $`k=6,7`$ (06) and $`6\le k\le18`$, $`k\not\equiv2\pmod3`$ (04) are not covered; the statements now say so.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| HKV arXiv:1602.02264 Conj. 3, Lemma 4 | definitions, feasibility | opened and read |
| Akopyan–Karasev arXiv:1203.5591 | prior "no common fraction cut" | abstract/intro opened |
| Bereg et al. arXiv:1708.06062 §1 | prior planar no-balanced-line example | §1 opened |
| Separation theorem for disjoint compact convex sets | 06b | standard |

## 5. Prior work

Queries as in the P1a report plus arXiv `ti:"Balanced partitions of 3-colored"` (found arXiv:1708.06062). The known examples obstruct cuts with exact equal fractions of every color; the present notion (any feasible split size, flexible witness counts) is weaker as a requirement, so these instances are stronger obstructions. No earlier match. **NO-EARLIER-MATCH.**

## 6. Reproducibility

THEOREM-CRITICAL replays run from a clean worktree (Python 3.13.18, standard library):

| Script | Result | Time |
|---|---|---|
| `colorful-three-nonhierarchical-minimal-replay-2026-12-05.py` | `(1, {1: 15, 2: 15}, 0)`, margin `999935` | <0.1 s |
| `colorful-eight-nonhierarchical-exact-replay-2026-12-05.py` | min det 300, side-set counts `{1: 37, 2: 61, 3: 83, 4: 340, 5: 83, 6: 61, 7: 37}`, `feasible_count: 0`, 28 separators | 0.4 s |
| `colorful-eight-regular-exact-replay-2026-12-05.py` | same dict, margin `7131` | 0.4 s |

Code review: integer arithmetic throughout; no floating point; no hard-coded expected counts (the only asserted value is `feasible_count==0`); enumeration covers all triples and all 8 boundary assignments, both orientations via complement masks. Added `checks/check-first-cut-independent.py` (independent implementation; general count criterion on both sides; subset-first for the 15-point instance — all 2016 count-feasible side sets tested non-separable; plane-first for the 40-point instance — 3710 side patterns, none feasible; also re-verifies general position and both 40-point groupings). PASS, 12–36 s.

## 7. Changes made

- a8fa476 [P1c] Add an independent exact re-check of both first-cut obstructions
- 6307529 [P1c] State the first-cut obstructions precisely and document their replays

## 8. Open gaps and coordinator requests

None open. Requests:

1. `AUDIT.md`, table rows for the two eight-group scripts: replace "minimum four-point determinant 300" by "all four-point determinants nonzero (minimum absolute value 300)"; append row `| check-first-cut-independent.py | Independent re-check of both no-first-cut certificates with the general HKV count criterion. |`.
2. `README.md` register row "Plane recursion fails": optionally add the exact ranges "three groups: k∈{5}∪{k≥8} in R³, k∈{d+2}∪{k≥d+5} in R^d; eight groups: k=3t+2 or k≥19 in R³".
3. Cross-entry: 05 (majority replication, part β) uses the regular 40-point grouping verified here.
