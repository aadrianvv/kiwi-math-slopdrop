# Closure ledger for the exploratory geometry inventory

> **Verification campaign (2026-12):** VERIFIED (group P1e: rows checked against [15](15-connected-family-reduction.md), [16](16-fractional-three-region-reduction.md), [10b](10b-bridge-reduction.md) and the two-center replay; the first-contact row was reviewed in group P1f) — [report](../../review/reports/p1e.md)

| Entry | Verified scope | Not established |
|---|---|---|
| Continuation of bad fair diagrams | [Complete connected-family theorem](15-connected-family-reduction.md), using the diagonal wreath-group quotient to handle labels and a bound on normalized power weights. A hypothetical counterexample gives a connected family of failed witness flows with the stated endpoint concentration restrictions. | That this connected family contains a repairable member, or that excluding one type of isolated bad chart is sufficient. |
| Fractional three-region reduction | [Complete sufficient-condition proof](16-fractional-three-region-reduction.md). Signed equality forces every cap, and exact quotas at (2,3,3) then round. Equal-share continuous existence is separately proved by the cited fair partition theorem. | Existence of the unequal endpoint. Equal-share pieces cannot simply be rounded to integer group counts. |
| Nonsymmetric combinatorial bridge | [Complete support-level theorem](10b-bridge-reduction.md) for all stated even saturated stocks and all t∈(0,1) except 1/2, plus refinement **if** geometry separates the merged assignment. | A separating merger at every bad fair diagram. |
| First contact | [Complete explicit one-moving-point proof](20-first-contact-obstruction.md), with an A–A segment crossing a B–C segment and the local assignment uniquely forced by the stocks. | Failure of procedures allowed to move other points. |
| Two majority clusters | Exact replay of the three retained lowest-score decimal inputs, interpreted as exact rationals. A weighted-center model has eight admissible minor-side masks at each of the listed weights. | A theorem on real prescribed clusters, an exact exhaustive record of the exploratory search, or an example of a two-cluster obstruction. |

## Precise finite two-center calculation

The archived weighted-center search replaced the majority stock by two marked points of normalized weights (a,8−a), leaving sixteen individual minorities of stocks (6,5,5). A strict plane cut of actual clusters whose radii shrink to zero must have a limiting weak plane with the following property: on its q-group side, there are exactly 2q minor points after some boundary assignment, the minor color caps hold on both sides, and the number q of majority units falls between the total weight of centers strictly on that side and the weight of all available centers on its closed side. The last condition is only a bracket. It deliberately does not prescribe which points of an actual fixed cloud may be cut off.

The [exact replay](checks/check-two-center-samples.py) checks this weak-center model for the three saved coordinate lists, including that no four of the eighteen points are coplanar. For each oriented plane through three input points it enumerates all available minority boundary assignments, checks the weight bracket, and deduplicates a side mask with its complement. This enumeration captures any feasible weak separator: prescribe the signs of its non-boundary points and force each original boundary point to stay on the plane, then take an extreme ray of the corresponding pointed cone. The original boundary points remain boundary, so their available weights do not decrease, and new boundary points can retain their previously prescribed minority side. The extreme ray has three input points on its plane by affine general position. The checker uses rational decimal data scaled to integer coordinates, not floating tolerances.

| Center weights | Admissible side masks up to complement |
|---|---:|
| 2 and 6 | 8 |
| 3 and 5 | 8 |
| 4 and 4 | 8 |

The old search varied point positions with a randomized numerical heuristic. These three exact checks support only the limited report that the retained samples do not refute the weighted-center cut condition.

## Prior work and what is new

This file is a scope ledger, not a theorem. Each row's credit is in the linked note: the continuous fair-partition theorem used for equal shares is [Akopyan–Avvakumov–Karasev, Theorem 7.1](https://arxiv.org/abs/1804.03057) (an appendix result of the published version, Adv. Math. 2026); the binary-tree configuration space and its mod 2 Euler class are in [Karasev–Hubard–Aronov, §5.4 and §6.3](https://arxiv.org/abs/1306.2741); the Hall-type combination of two matchings in the bridge note is the Mendelsohn–Dulmage theorem. The two-center replay is `SANITY-ONLY`: it supports only the sentence in its row. Run from this directory with `python3 checks/check-two-center-samples.py` (standard library, under 1 s); expected output three lines, each reporting 8 exact admissible minor-side masks for the weights 2+6, 3+5 and 4+4. The script asserts the mask count 8 for each weight; it also asserts that no four of the eighteen points are coplanar (a zero plane value at any non-boundary point aborts the run).
