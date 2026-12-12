---
id: P1e
rank: 117
path: projects/colorful-convex-partitions/21-remainder-closure.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — 08 (and U8) extend BRSZ 2019 Thm 4 and Kano–Kynčl Thm 4 (k=d) to new palettes at k≥d+1 for every n via Akopyan–Avvakumov–Karasev Thm 7.1; the conditional and support-level notes have no earlier match
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: P1a (02 prime counts), P1b (3D counts 4–7 for note 11), P1f (pooling definition in 13); external: Akopyan–Avvakumov–Karasev Thm 7.1 (appendix, sketched proof), KHA Thm 1.10, §2, §5.4; BRSZ Thm 4 and §§2–3; Mendelsohn–Dulmage
summary: The stock-sensitive criteria (08, U8), the weighted Hall localization, one-pair pooling and bridge theorems (09, 10, 10b, 11), the exact bad zero (12), the connected-family and three-region reductions (15, 16) and the closure ledger (21) check; edits are credits, scope labels, one clarified sentence in 09 and one pinned citation in 15.
---

# P1e — Stock conditions, supercell rounding and bridge criteria

## 0. Which files are P1e

The ranking row links only the lead file. Other P1 groups cover: P1a 02, 03; P1b U1–U7 (U2 four-block half only); P1c 04, 06; P1d 01; P1f 13, 14, 19, 20. The remaining notes are 05, 08, 09, 10, 10b, 11, 12, 15, 16, 17, 18, 21, U8 and the eight-block half of U2.

I treated as P1e, and refereed: **21** (lead), **08** and **U8** ("stock-sensitive sufficient conditions"; README row "Further sufficient stock conditions"), **09, 10, 10b, 11, 12** ("fractional-to-integer constructions", "bridge and pooling"; README row "Rounding and its limits", minus 13 and 14, which P1f covered), **15, 16** (rows of the ledger 21). The replay `check-two-center-samples.py` is a row of 21.

Not treated: **05** (README row "Replication") and **17, 18, U2 eight-block section** (row "Saturated eight-group geometry"). These match neither the P1e title nor its blurb, and no ranking row names them. They have now been refereed by no group (see §8).

## 1. Statement reviewed

Setting: HKV Conjecture 3 (arXiv:1602.02264, p. 2). Points in general position in R^d, nk points, groups of size k with at least d colors, pairwise disjoint hulls; feasibility is Σ min(c_i,n) ≥ dn (HKV Lemma 4).

- **08.** Any n, any d. Exactly d−2 heavy colors (≥ n). Light colors c_i < n with S ≥ 2n, H = S/n − 1. Suppose there are thresholds h_i ≥ H whose caps ⌈c_i/h_i⌉−1 split into two packets of sum ≤ n−1 each, with Σ(⌈c_i/H⌉−1)(h_i−H) < 1. Then the conjecture holds for the profile, for every k. Families: light classes (n−1, x, y) with any j ≥ 0, or (n−2, x, y) with j > 0 coprime to n (total 2n+j). The stock (6,5,5) at n=8 is excluded (cost exactly 1).
- **U8.** Prime-power n, d−r heavy colors, r ≥ 2, the same criterion with r packets on simplex rays. The uniform family is r=2 with the same two families as 08.
- **09.** Eight-group-type saturated stocks (2r(k−2), 2r−2, r+1, r+1) in R^3, a two-weight fair division (AAK Thm 7.1), and its limit. The common value is ≤ 0. If it is negative there are r C-dominant and r D-dominant cells with overflows u, v ∈ (0, 1/r] and tu = (1−t)v. For u, v < 1/r, Hall failure forces (r−b_H)u + (r−b_J)v ≥ 1 with all cross-positive cells B-eligible. Consequences for t < 1/r, t > 1−1/r and t = 1/2. Finally, an abstract obstruction at r=4, u=v=1/5.
- **10.** At such a limit, either the support network rounds directly, or pooling one H row with one J row (support-level, color caps 2, total 4) makes it feasible. Geometry is explicitly not asserted.
- **10b.** For t ≠ 1/2, either direct rounding works, or there is a support assignment with one bridge cell (one C, one D), r−1 standalone groups and one merged r-group region with counts (r−1, r_H, r_J+1). Disjoint hulls follow only if the merged region is weakly separated (stated as a hypothesis).
- **11.** Suppose S contains all cross-positive cells and at least one cell of each type, with at most r−1 cells outside (at most r if u, v < 1/r). If the support of S is weakly separated from each outside support, the instance rounds to one group per outside cell plus a feasible q-group instance in S, with counts (q−2, q_H+1, q_J+1). At n=8 this completes a partition.
- **12.** An exact 40-point general-position example: a regular power diagram carrying a bad weighted zero (the 11-point Hall deficit), repaired by merging cells 0–4 under 11.
- **15.** For stock (8(k−2), 6, 5, 5) in R^3, a compact connected family of limiting power diagrams over t ∈ [0,1] that balance total and A mass and equalize F_t. It is recorded modulo the binary-tree group. On a counterexample: only C overfull at t=0, only D at t=1, u=1/4 for t<1/4, and so on.
- **16.** Conditional: suppose fractional convex (2,3,3)-quota partitions with equal F_i exist along smoothing scales. Then the stock (8(k−2), 6, 5, 5) has a colorful partition. Existence of the unequal endpoint is not claimed.
- **21.** The ledger of verified and unverified scope for 15, 16, 10b, 20 and the two-center sample replay.

All headline claims are labelled correctly as unconditional, conditional, support-level or example. The README and RANKING wording claims nothing beyond the notes. No Lean badge.

## 2. Correctness

Basis `targeted read`. Every P1e note is short. I read all of them in full, and checked each inference below. External theorems are black boxes, with hypotheses checked (§4).

- **08.** Marks are continuous functions of the light-color masses of a convex part. A deficient cell has at most one light color above 1, so at most one mark is active. A common positive value would put packet-1 marks in all n rows, against the packet's cap sum n−1, and likewise for a negative value. So all marks vanish. The shortfall of a deficient cell is m−H for its unique overflowing color. That color exceeds H in at most ⌈c/H⌉−1 rows, so the total loss is below 1, and the README flow rounds it (heavy colors contribute 1 each). Pairwise separators: the parts of an AAK partition are convex with disjoint interiors, and separators have bounded offsets inside K. Families: I rechecked the t=1 and t=2 arithmetic, using remainders in (0, H] that sum to t. The coprimality step: equal remainders 1 force n | b_x j with 0 < b_x < n. **Exact check:** all (n, x, y, j) with n ≤ 60, j < 2n, using the {B}/{x,y} packing. That is 17,545 cases with t=1 and 9,647 with t=2 coprime, all with total loss < 1. The minimal cost at n=8, stock (6,5,5) is exactly 1. Scratch script, not bundled.
- **U8.** The deficit bound is deficit ≤ Σ_{m_i>H}(m_i−H), using (r−1)(H−1) = T−r and at most r−1 colors above 1. I checked the unique normalized ray representation and the packet-cap contradiction. The test space is W_n^{⊕(d−r)} ⊕ W_n^{⊕(r−1)} = W_n^{⊕(d−1)}, which matches KHA Thm 1.10. **The uniform r=2 family is literally contained in 08's families, which hold for every n.** U8 adds only the general criterion with r ≥ 3 at prime powers (now stated in U8).
- **09.** The cut condition is max-flow min-cut for points → (cell, color) slots of capacity 1 → cells of capacity 2. I checked the count bounds: selected C ≤ a_C, unless all C points and a_C = r; B ≤ b−1. I also checked the "omit a color ⇒ no failure" step and |P| ≤ K+1, which forces full C and D, b−1 B points and B in every cross-positive row. The B-deficit identity 2−(r−b_H)u−(r−b_J)v holds, and so do both consequences: (r−1)(u+v) < 1 for t < 1/r, and b < r at t=1/2. The abstract r=4 example has capacity 10 against 11 points. **Clarified:** the sentence "At t=1/2 we have u=v<1/r" omitted that u=v=1/r is possible, in which case direct rounding fails outright. The bound comes from the section's standing assumption, and the text now says so. This is not a change in mathematics.
- **10.** Read in full. Points checked:
  - a deficient P contains a full color;
  - with B present and one full color there is no deficit;
  - with B absent and one full color, the color is saturated and no D lies in H;
  - with both full and Y ≠ ∅, Y is tight with N(Y) ⊇ U, and b < r when U ≠ ∅ (the equality analysis uses positive cross mass of the strict color);
  - unions of overlapping tight sets are tight, and maximal tight neighbourhoods are disjoint;
  - pair choice: if every pair H×J were covered, one tight neighbourhood would have size 2r, needing 2r−1 > 2r−2 B points;
  - pooled capacity is min(4, Σ min(2, n_c)), the correct cut value for a pooled node;
  - the case analysis "never loses / gains ≥ deficit" in both branches.
- **10b.** Case split (u, v < 1/r with Hall failure, giving |U| ≤ r−1; or one overflow 1/r, giving U on one side with |U| ≤ r). The merged set exists. Per-color Hall checks:
  - C: slots over mass;
  - forced C ≤ s(1+u)+(1−ru) ≤ s+1;
  - D: s(1+v) < s+1 because a J cell is merged;
  - B: a forced point eligible only at the bridge is excluded by the mass bound with s=0.
  The two matchings combine by Mendelsohn–Dulmage. Merged counts (r−1, r_H, r_J+1) are feasible. The refinement uses 08's first family (B = n−1; here j=0 and it fits with no relaxation), or BRSZ when the D count equals r.
- **11.** Outside cells are pure. The B and dominant-color counts are > s−1 and the forced counts are < s+1 under the outside-count bounds (s·max(u,v) < 1). Matchings combine as above. I recomputed the leftover counts. The q range at n=8 is 4 ≤ q ≤ 7 (with ≥ 5 when saturated), and the 3D counts 4–7 are P1b/P1a.
- **12.** I read the script (exact arithmetic, fixed seed, asserts everything stated) and recomputed the 11-point deficit. The (q_H, q_J) = (4, 1) subinstance has counts (3, 5, 2), as stated.
- **15.** Sites are distinct (λ < 1/3). The wreath action is free. W_n splits as the root sign line plus a child-sum bundle. The fibration M_h → RP^2 has fiber M_{h−1}^2, and the mod-2 fiber-integration induction gives w_top ≠ 0. This is KHA §5.4's argument for d=3; the note cited KHA §6.3 for it, and I pinned the citation to §5.4 (with §6.3). The continuation lemma (Whyburn separation, plus a transverse approximation whose 1-manifold has an odd boundary count) is correct. Recording in the diagonal quotient and the bounded intercept differences (from the winning inequality on K) make limits actual power diagrams. I checked the endpoint consequences against 09.
- **16.** Sign lemma: a common positive value needs B > 8; a common negative value forces one five-point color to overfill two regions, but pair sums are ≥ 5. Flow integrality with per-color caps q_i holds; each region is feasible for q_i groups; prime counts 2, 3 apply.
- **21.** Each row matches its note. The two-center script enumerates planes through triples with all boundary minority assignments. One orientation suffices, because the bracket and caps are symmetric under complement. The script also asserts no four points coplanar.

**Random abstract tests** (scratch, not bundled). Random eligibility supports satisfying exactly the mass hypotheses of 09/10/10b/11, for r ∈ {2,3,4}, with rational u, v including u=1/r, v=1/r and u=v=1/r, and with concentrated cross mass to provoke strict-overflow failures. Over about 10,000 instances there were about 3,600 direct Hall failures (≈170 with u, v < 1/r):
- 09: localization (|U| ≤ r−1) and the t < 1/r consequence were never violated;
- 10: a working opposite pair existed every time;
- 10b: every admissible bridge-and-merge choice (≈37,000 tested) gave a feasible support assignment;
- 11: every admissible S (≈42,000) worked.

No error found; no mathematical repair.

## 3. Edge cases and hypotheses

- 09/10: u = v = 1/r is possible only at t = 1/2. 10 covers it (tested). 10b excludes t = 1/2 only to rule it out; the argument also covers t = 1/2 when u = v < 1/r (noted in 10b).
- 08/U8 at k = d: the families have d+1 colors and are Kano–Kynčl Thm 4. At prime n they are P1a. They are never BRSZ-mergeable, since three light classes below n cannot form two supercolors ≥ n.
- 08 needs d ≥ 3 for the families as stated; d = 2 is HKV.
- 12's realization uses arbitrary local absolutely continuous smoothing, not uniform balls (stated in the note).
- The 12 script prints one-based outside cell numbers 6, 7, 8 for the note's cells 5, 6, 7; reconciled in the note.
- The docstring of the coarsening script ("one cross cell can be a bridge") is stale: its output has `separated: 0` for every single-pool key, including the 4-pool-plus-4-singletons shape of 10b. The note texts describe the output correctly. I did not edit the script.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Akopyan–Avvakumov–Karasev, arXiv:1804.03057 v14 (20 Mar 2026; Adv. Math. 2026), Thm 7.1 | 08, 09 (hence 10, 10b, 11, 15-endpoints), remark in 16 | opened; Thm 7.1 and its proof read (Appendix 7, pp. 25–26). Hypotheses: d−1 abs. continuous measures in a convex body, f Hausdorff-continuous, any m. Met here. The proof is a sketch ("essentially the same as the proof of Lemma 4.2"); used as a black box. |
| Karasev–Hubard–Aronov, arXiv:1306.2741, Thm 1.10, §2, §5.4, §6.3 | U8 zero; 15 Euler class, power diagrams | opened; Thm 1.10 statement (prime power, F_n(R^d) → α_n^{⊕(d−1)}) and §5.4/§6.3 binary-tree argument read |
| BRSZ, arXiv:1705.03953, Thm 4, §§2–3 | rounding; merged-region refinement | statement checked in P1a/P1b; not reopened |
| Kano–Kynčl, arXiv:1503.06856, Thm 4 | k = d cases of 08/U8 families | statement as checked in P1a |
| HKV, arXiv:1602.02264, Conj. 3, Lemma 4 | problem, feasibility | as in P1a |
| Mendelsohn–Dulmage, Canad. J. Math. 10 (1958) | matching combination in 10b, 11 | standard; proof is the alternating-path argument written in the notes; not opened |
| Blagojević–Sadovek, arXiv:2305.10711 | related iterated equipartitions (15) | abstract read |
| Pötzsche–Skiba (via PRIORITY.md) | continuation principle (15) | not opened; credit only |
| 02 (P1a), U1–U7 (P1b), 13 (P1f) | prime counts, 3D counts 4–7, pooling definition | refereed in those reports; hypotheses matched |

## 5. Prior work

Queries:
- arXiv full-text search, newest first: "colored point sets"; "colored point sets" "convex hulls"; "disjoint convex hulls" colorful; "convex fair partitions"; "near equipartitions"; Holmsen Kyncl; "colorful partitions"; "Kano-Suzuki"; "colored points" "convex partition"; "equipartitions" colored; "convex equipartitions"; "fair partitions" convex colored; "mass partition" "colored points"; "power diagram" "colored points"; "Nandakumar" "arbitrary number". The export API was rate-limited, so I used the search pages.
- Semantic Scholar citations of 1804.03057 (8 citations; latest: a 2026 districting survey and 2510.25186, a Bredon-cohomology reproof of the prime case) and of 1602.02264 (12; latest 2610.27956, planar necklaces).
- Zenodo API: "colored point sets"; "colorful" "convex hulls"; "Holmsen" "Valculescu"; 1602.02264; "near equipartitions"; "Kano-Suzuki"; title:(colorful AND partition); "disjoint convex hulls"; "colored points" AND partition AND convex; "convex fair partitions"; "rainbow simplices"; "colorful partition"; equipartition AND colored; "convex equipartition"; "fair partition" AND convex; "Nandakumar"; "power diagram" AND colored.
- MathOverflow API: "colored points convex hulls", "partition colored points convex", "equipartition convex pieces colors", "fair partition convex pieces arbitrary number".
- Web search (two queries, one extended), on the conjecture's follow-ups and on any application of the fair-partition theorem to colored points.

Results: no work, before or after 2 December 2026, states any P1e result.
- The closest Zenodo hit, "Fair fans from a finite exterior point have no uniform size bound" (created 2026-12-03T21:20:52 UTC), concerns fair fans, not colored partitions: unrelated.
- The ingredients are known and are now credited in each note: AAK Thm 7.1, KHA Thm 1.10, §2, §5.4, BRSZ rounding, Mendelsohn–Dulmage, the Whyburn continuation argument.
- KHA §5.4 already contains the Euler-class part of 15.
- The 08/U8 families at k = d are Kano–Kynčl Thm 4.

Classification **NEW-EXTENSION** for 08 and U8: new for k ≥ d+1, composite n, beyond BRSZ, Kano–Kynčl and P1a. **NO-EARLIER-MATCH** for the support-level, conditional and example notes 09, 10, 10b, 11, 12, 15, 16. 21 is a ledger.

## 6. Reproducibility

Proofs of 08, U8, 09, 10, 10b, 11, 15 and 16 use no computation. 12's example is THEOREM-CRITICAL for its data. 10's closing remark is THEOREM-CRITICAL for that remark only. 21's replay is SANITY-ONLY. Hence MIXED. Runs from a clean worktree, project directory, Python 3.13.18, standard library:

| Command | Exit | Time | Output |
|---|---|---|---|
| `python3 checks/check-two-center-samples.py` | 0 | 0.1 s | 8 masks for each of 2+6, 3+5, 4+4 |
| `python3 checks/colorful-eight-realized-bad-fair-zero-2026-12-05.py` | 0 | 1.0 s | general position; value −1/10; Hall 11 vs 10; three separators |
| `python3 checks/colorful-eight-all-coarsenings-exact-replay-2026-12-05.py` | 0 | 9.6 s | totals 4139 / 271249 / 155; single-pool keys all 0; 2+3+3 split; eight groups; five weights |

I read the code of all three. Arithmetic is exact (integers and Fractions); results are asserted rather than hard-coded, except the stated mask count 8 in the two-center script. Commands and expected outputs are now in 10, 12 and 21. `check-two-center-samples.py` is missing from the AUDIT table (§8).

Scratch checks, not bundled: `check_u8_families.py` (exact, under 1 min) and `test_pooling_bridge{,2,3}.py` (random supports, networkx max-flow, each run under ~5 min), as described in §2.

## 7. Changes made

- 6a94324 [P1e] Add review header, credits and replay command to the closure ledger
- 0c543c1 [P1e] Record the hypotheses of the fair-partition theorem and credit prior cases in 08
- 70e1605 [P1e] Clarify the non-mergeability remark in 08
- 6dff191 [P1e] Credit prior work in U8 and note that its r=2 family is contained in 08
- 658c00d [P1e] Clarify the t=1/2 case and credit prior work in 09
- 5de9afa [P1e] Scope the one-pair pooling theorem as support-level and document its certificate
- b01cdbf [P1e] Credit Mendelsohn-Dulmage and record the scope of the bridge theorem
- bd3ef33 [P1e] Credit prior work in 11 and document the exact replay of 12
- 1ddeec0 [P1e] Pin the binary-tree Euler class citation in 15 to KHA 5.4 and credit prior work
- 66fb31e [P1e] Name the authors of the iterated-equipartition reference in 15
- 7eb4728 [P1e] Mark the three-region reduction as conditional and credit prior work

No mathematical repairs.

## 8. Open gaps and coordinator requests

No open gaps in P1e. Requests:

1. **Unrefereed notes.** 05 (Replication), 17, 18 and the eight-block section of U2 (Saturated eight-group geometry) are in the README register but were refereed by no P1 group, including this one. They need a reviewer, or the register rows need a note that they are unreviewed.
2. `AUDIT.md`, table "Exact checks on this edition": append the row
   `| check-two-center-samples.py | SANITY-ONLY: three retained weighted-center samples admit 8 admissible minor-side masks each (ledger 21); not a theorem on real clusters. |`
3. `README.md`, register row "Further sufficient stock conditions": append "Uses Akopyan–Avvakumov–Karasev Theorem 7.1 (any n) and Karasev–Hubard–Aronov Theorem 1.10 (prime powers); the k=d cases are Kano–Kynčl Theorem 4, and the r=2 family of U8 is contained in the all-count families of 08."
4. `RANKING.md` row 117 blurb: replace "Stock-sensitive sufficient conditions, fractional-to-integer constructions and the exact scope of the bridge and pooling results." with "Stock-sensitive sufficient conditions (for every group count via Akopyan–Avvakumov–Karasev Thm 7.1; new beyond BRSZ Thm 4 and Kano–Kynčl Thm 4 for group size at least d+1), fractional-to-integer constructions and the exact scope of the bridge and pooling results, which are support-level or conditional on separation."
5. Rank: no change requested. Most of the group is conditional or support-level; its one unconditional new theorem (08's all-count families) is narrow.
6. Cross-entry: the AAK Theorem 7.1 black box (appendix, sketched proof) also underlies P1e's 09, 10b and 15-endpoint consequences. If the campaign tracks external black boxes, record it once for P1.
