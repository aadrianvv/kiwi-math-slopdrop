---
id: P1b
rank: 36
path: projects/colorful-convex-partitions/README.md#theorem-register
read: first (partial — not completed)
date: 2026-12-10
verdict: NOT-REVIEWED (partial first read; no verdict issued — see §2 and §8)
scope_change: none
prior_work: NOT-ASSESSED
replay: NOT-RUN (time budget exhausted before the composite-count notes were refereed)
computation_role: NOT-ASSESSED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: low
depends_on: U1, U2, U3, U4, U5, U6, U7 (composite-count chain); 02-prime-groups.md (P1a); possibly U8
summary: Only the theorem register and the two checks left by the previous referee were done; the composite-count notes U1–U7 were not refereed line by line, so no verdict is issued and the entry needs a full first read.
---

## 1. Statement reviewed (as registered, not verified)

The register row "Three-dimensional count coverage" claims that the Holmsen–Kynčl–Valculescu partition statement holds in $`\mathbb R^3`$ in the following cases:

- for group counts 1–7, 10–15, 30, every prime and every twice-prime, at all group sizes;
- for group size three, at counts 1–15, 30, all primes and all twice-primes.

The proof chain named in the register is:

- [`U1-weighted-bisection.md`](../../projects/colorful-convex-partitions/U1-weighted-bisection.md): size four;
- [`U2`](../../projects/colorful-convex-partitions/U2-four-groups-all-sizes-and-eight-reduction.md): four groups at sizes ≥4, together with [`U3`](../../projects/colorful-convex-partitions/U3-four-rainbow-groups.md), four rainbow groups;
- [`U4`](../../projects/colorful-convex-partitions/U4-prime-supercells.md): twice-prime counts at sizes ≥4;
- [`U5`](../../projects/colorful-convex-partitions/U5-selective-slack.md): count fifteen;
- [`U6`](../../projects/colorful-convex-partitions/U6-factor-switching.md): the other listed composite reductions;
- [`U7`](../../projects/colorful-convex-partitions/U7-eight-rainbow-groups.md): eight rainbow groups.

The counts 1, 2, 3, 5, 7, 11 and 13 are trivial or prime (P1a). The register sentence explicitly says it is not a theorem for every composite count. I found no sentence in the register claiming one.

## 2. Proof read

**Not done.** I read the README register and the opening lines of U1, U2 and U4. I also searched U1–U8 for power-diagram and regularity claims. None of U1–U7 was read line by line, and no step of the composite-count proofs is verified by this report.

The two checks requested by the previous referee were done:

(a) **Pooling definitions.** Note 13 defines a pooling repair as a partition of the cells into blocks whose point sets have pairwise disjoint convex hulls.
- Note 11 does not use the word "pooling". Its combined set $`S`$ is a single nonsingleton block, and its separation hypotheses (weak separation of the support union of $`S`$ from each outside cell, plus the retained pairwise separators) give the disjoint-hull conclusion. So 11 is a special case of 13's notion, consistent with 13's own remark that 11 is a sufficient condition for one pool.
- Note 10 does **not** use 13's definition. Its "pooling" is purely combinatorial: one H row and one J row share eligibility and capacities. Note 10 says so explicitly ("Geometry is not asserted: the pooled group can intersect another group's convex hull") and points to the coarsening certificate that separates the two notions.

So the expectation that 10 and 11 define pooling the same way as 13 is **false for note 10**. This is a terminology difference, openly flagged in 10, not a mathematical error. Notes 10, 11 and 13 are not in the composite-count chain.

(b) **Use of the regular power-diagram upgrade (note 03).** None of U1–U7 claims that its partition comes from a single power diagram. U8 does not either; it is listed as a further sufficient condition, not in the count chain. U4 and U8 use the continuous site-indexed power-diagram equipartition only as an intermediate (smoothing) step. The register attaches the single-power-diagram conclusion only to the prime theorem. Hence no composite-count result relies on the 03 upgrade, and the two conditions stated in 03 have nothing to be checked against. Any future claim of strict regularity for a composite count would have to verify both conditions in its own file, as 03 itself requires.

## 3.–6.

Not done. Edge cases, cited results (HKV 2016 Lemmas 4 and 8, BRSZ Thm 4, Kano–Kynčl Thm 4, Karasev–Hubard–Aronov §2), prior work and the replays in `checks/` that bear on U1–U7 were not examined.

## 7. Changes made

None in the project directory. This report only.

## 8. Open gaps and coordinator requests

- **P1b needs a full first read** of U1–U7, plus U8 if it is counted. Until then the ledger should not carry a verdict for P1b.
- The verdict field above is deliberately outside the campaign vocabulary, so that it cannot be mistaken for a review outcome. The coordinator may want to map it to `NOT-RUN` or to omit the row.
- If the previous referee's report (`p1a.md`, `p1c.md`, `p1d.md` or `p1f.md`) states that notes 10 and 11 share note 13's pooling definition, that statement should be corrected for note 10 (see §2(a)).
