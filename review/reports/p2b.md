---
id: P2b
rank: 21
path: projects/speyer-g-polynomial-and-panzer-n2/proofs/penultimate.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: Larson 2026 notes (d ≤ 3), Gao–Xie 2026 (split), Wang 2026 (paving), FSS v2 Thm 1.5 class
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: P2k (proofs/crowding.md at i=r−1); inputs/ray-and-full-loss-cut, positive-excess-grouping, specialization, receiver-lifting, boolean-lifted-cells; Berget–Fink Thm E and Cor 6.16; FSS v2 Thm 3.8, Lemma 4.1 (v2 sign), Cor 10.13, Prop 12.1
summary: The signed two-ray formula, positive-excess grouping, receiver lifting, occupation transfer and Boolean cancellation all check line by line and numerically (claim on all matroids with ≤ 7 elements, internals on all relevant connected matroids with ≤ 8); g_{d−1} ≥ 0 for every matroid with d ≥ 2 is proved, modulo the crowding entry P2k.
---

## 1. Statement reviewed

Let $`M`$ have $`n`$ elements, rank $`r`$, $`d=\min(r,n-r)\ge2`$. Then $`g_{d-1}(M)=[t^{d-1}]g_M\ge0`$ (Speyer's $`g`$, FSS normalisation). "Penultimate" is nominal: $`g_{d-1}`$ may be the actual leading coefficient when $`\omega=0`$. The top coefficient $`g_d\ge0`$ (Berget–Fink) is an input. No claim for other degrees.

## 2. Proof read

* **Reduction (§4 and §1 opening).** Duality ($`g_{M^*}=g_M`$) gives $`r\le n-r`$; loops/coloops give 0; for direct sums, $`\sum d_i\le d`$ and the degree bookkeeping (cases $`<d-1`$, $`=d-1`$, $`=d`$) is correct, with rank-/corank-one components contributing a zero constant term. OK.
* **No two disjoint bases.** Base packing gives $`X`$ with crowding $`\ge u+1`$, proper and nonempty (written out). The conclusion $`g_{r-1}=0`$ uses the all-degree crowding bound of `proofs/crowding.md` (P2k) at $`i=r-1`$ with threshold $`c-i=u+1`$, including the equality case for connected $`M`$ (a proper nonempty set is not a union of components). This is a genuine dependency on P2k, which I did not review; it is consistent with my data (all no-two-disjoint-bases cases have $`g_{r-1}=0`$). OK modulo P2k.
* **One-ray and two-ray formulas** (`inputs/ray-and-full-loss-cut.md` §1). $`g_{r-1}=\sum_F(r(F)-|I\cap F|)\,A(M|F)\,\omega^\circ(M/F)`$ for any basis $`I`$, from FSS Thm 3.8 and the **v2** Lemma 4.1 sign $`(-1)^{c(M_p)-1}`$ (the v1 sign would be wrong here); the identification of the first local factor with $`A(N)=\omega(N^+)`$ via projection from $`\mathrm{Berg}(N^+)`$ checked. Two-ray sum gives $`w=\delta+|R\cap F|`$. OK; numerically checked.
* **Grouping lemma** (`inputs/positive-excess-grouping.md`). Circuits of $`D(M|H)`$ lie in $`F`$; $`A(M|H)=A(M|F)`$ via BF Cor 6.16 and the coloop/activity bijection; $`\delta(X)\ge\delta(H)`$; proper tight sets are flats; the full-loss cut is nonempty, up-closed, closed under modular meets; the minimum $`K`$ exists in the cases $`d<0`$, $`d=0`$, $`d=1`$ (checked each); Möbius number from FSS Prop 12.1 / Props 10.4–10.5; bracket nonnegative. OK.
* **Receiver construction and Higgs lift.** $`L`$ lies in the receiver cut; the lift $`\min(r_N,r_{M/B}+r_N(H)-r_{M/B}(H)-1)`$ is an elementary quotient and the extension by $`p`$ is a valid modular cut, $`p`$ neither loop nor coloop. OK.
* **Specialization subdivision** (`inputs/specialization.md`): envelope, caps, interior zero-interface cells, top weights of interior cells are products of top coefficients, hence $`\ge0`$ by BF. Checked the proof and, numerically, the cell decomposition formula on every local subdivision occurring for $`n\le7`$. OK.
* **Receiver lifting** (`inputs/receiver-lifting.md`): the strict rank test for $`J\cup C`$, $`J=\varnothing`$, and marked unions. OK.
* **Occupation transfer (2).** Both directions re-derived: forward extension of a proper tight $`X\subsetneq L`$; converse via the cases $`L\cap G\ne\varnothing`$ / $`=\varnothing`$ with $`a<0`$, $`a=0`$, $`a=1`$ (parity), then $`L\cup G=H`$ from strict minimality of whole grounds of positive-excess components. OK.
* **Boolean lemma** (`inputs/boolean-lifted-cells.md`): downward closure and union closure (modular pair from the active-cut lattice, then $`r(Z)=z`$). OK. (The parenthetical "keep explicit component signs…" in that file is an editorial remnant with no mathematical content.)
* **Allocation (§3).** $`\sum_jw(H_j)=w(L)`$ from rank additivity in $`M/L`$; at each receiving cell the sums are $`w(H)[q=0]`$ and $`\eta_H/(q+1)`$. OK.

I found no error. Exposition gaps (undefined symbols, unattributed inputs) were filled in the file.

## 3. Edge cases and hypotheses

$`d=2`$ ($`g_1=\beta\ge0`$, consistent); $`u=0`$ ($`n=2r`$); groups with $`s=0`$ (weight zero since base deficit $`-u`$ and $`w\ge0`$, checked); local rank one in the specialization (free extension itself, one interior cell); disconnected $`M`$, rank-/corank-one components; matroids without two disjoint bases (crowding route). The proof needs FSS **v2** Lemma 4.1; v1's sign would invalidate the signed-ray formula.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Berget–Fink arXiv:2412.11759v2, Thm E | $`\omega\ge0`$ | opened and read |
| Eur–Fink–Larson arXiv:2510.05207v2, Cor 1.2 | second proof of $`\omega\ge0`$ | opened (abstract and v2 statement) |
| Berget–Fink Cor 6.16 | Dilworth truncation expected rank; $`A`$ as activity count | opened and read |
| FSS v2 Thm 3.8, Lemma 4.1 | signed flag weights | opened and read; v1/v2 diff checked |
| FSS v2 Cor 10.13, Props 10.4–10.5, 12.1 | crowding, Möbius/balanced case | opened and read |
| Edmonds base packing | two disjoint bases | standard; inequality written out |
| `proofs/crowding.md` (P2k) | $`g_{r-1}=0`$ without two disjoint bases | statement read; proof **not** reviewed (other group) |
| Higgs lift link (arXiv:1807.01375 p.5) | elementary quotient | standard construction; checked the rank formula directly |

## 5. Prior work

Same searches as for P2a (see `p2a.md` §5), plus "penultimate coefficient" and "next-to-leading coefficient" variants. Closest: Larson's 2026 notes ($`d\le3`$ via $`g_2=\beta+\omega-1`$ in rank three), Gao–Xie 2026 (split), Wang 2026 (paving), Ferroni–Schröter (sparse paving), Speyer 2009 (C-realizable), FSS v2 Thm 1.5 + BF (connected proper-flat contractions). None covers all matroids with $`d\ge4`$. Classification **NO-EARLIER-MATCH** (negative search, not a priority certificate). The method (signed ray formula, Möbius grouping, Boolean cancellation over specialization cells) was not found elsewhere.

## 6. Reproducibility

The proof relies on no computation (`SANITY-ONLY`). VERIFICATION.md cites "46 cases … 318 cells" from a replay that is not bundled. I added the independent replay `checks/verify-quadratic-penultimate-small.py` (shared with P2a) and `checks/REPLAY.md`.

**Commands run.**

* `python3 -I checks/verify-quadratic-penultimate-small.py 7`: **ALL CHECKS PASSED**, 55.8 s, with the following counts:
  * $`g_{d-1}\ge0`$ on all 407 matroids with $`d\ge2`$;
  * ray formula on 91 connected matroids with $`2\le r\le n-r`$;
  * 439 groups;
  * grouping formula and receiver totals on 89 matroids;
  * crowding zero on 2;
  * occupation transfer 6 times.
* **Scratch replays (not shipped)**, with my own code, which also simulates the specialization subdivision cell by cell:
  * **$`n\le7`$:** 436 receiver subdivisions and 442 local subdivisions; formula (2) of `specialization.md` was verified on each. 439 receiving cells; their Boolean sender families have $`q=0`$ (433) and $`q=1`$ (6). Per-cell sums are nonnegative. 0 failures.
  * **all 1724 matroids on 8 elements**, 935 connected with $`2\le r\le n-r`$:
    * A identity 6517;
    * ray formula 4675;
    * grouping formula 913;
    * receivers 6601, all nonnegative;
    * no two disjoint bases 22, all with $`g_{r-1}=0`$;
    * Möbius checks 65;
    * occupation checks 22;
    * cell simulation: 6601 receiver subdivisions, 6623 local subdivisions, 6612 receiving cells (Boolean $`q=0`$: 6590, $`q=1`$: 22).
    * 0 failures (671 s + 193 s).
    * These runs **completed**, so the P2b internals are fully covered for $`n=8`$ (connected, $`2\le r\le n-r`$).
    * For those 935 matroids, $`g_{r-1}\ge0`$ follows from the verified grouping formula and the nonnegative receiver totals, or from the crowding zero.
    * The separate direct check of $`g_{d-1}\ge0`$ on **all** 1724 matroids on 8 elements, including disconnected ones and the dual orientation, was part of an exhaustive pass. At the coordinator's request that pass was stopped after about 29 min, before it finished, with no failure printed.
    * For the direct check over all matroids, the largest $`n`$ fully covered is 7.
  * **12 random matroids on 8–10 elements and duals:** 14 penultimate internals and 63 receivers, 0 failures.

**Coverage review.** The bundled script tests every algebraic identity of §§1–2 and the receiver totals of §3, but not the cell-level Boolean structure; my scratch cell simulation covered that up to 8 elements. Boolean dimensions above 1 did not occur in this range, so the $`q\ge2`$ branch of the final sum is tested only as algebra.

## 7. Changes made

* `a547140` [P2b] Fix credit for omega positivity and the crowding inputs
* `b6ced56` [P2b] Make penultimate proof self-contained
* `e3d3d10` [P2b] Add prior-work credit, reproducibility section and campaign header
* `86ee9e9` [P2a] Add independent small-matroid replay for quadratic and penultimate (shared replay, also covers P2b)
* (this report) [P2b] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps in this entry. Requests and dependencies:

1. **Dependency on P2k.** The no-two-disjoint-bases case rests on `proofs/crowding.md` at $`i=r-1`$; the P2k reviewer should confirm that case (threshold equality for connected $`M`$).
2. **VERIFICATION.md line 7** — replace "The quick exact replay independently passed 46 cases, plus three crowding zeroes, testing 318 cells with Boolean dimensions 0–3. The wider rerun reached a time limit and is not claimed complete." by: "The bundled replay [`checks/verify-quadratic-penultimate-small.py`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/verify-quadratic-penultimate-small.py) (see [`checks/REPLAY.md`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/REPLAY.md)) checks $`g_{d-1}\ge0`$ and the ray, grouping, occupation and receiver identities on all matroids with at most seven elements; the earlier 46-case cell replay is not bundled."
3. **Inputs used by other entries** (an error in them would propagate): `inputs/specialization.md` is used by `balanced/*`, `rank-six/rank-six-verification-update-2026-12-09.md`, `rank-seven-conditional/…flag-expansion…`, `structured-abstract/disjoint-cap-transfer.md`, `structured-interfaces/shared-receiver-accounting.md`, `structured-interfaces/specialization-for-receivers.md`; `ray-and-full-loss-cut.md`, `receiver-lifting.md` and `boolean-lifted-cells.md` by `balanced/connected-prefix-lifts.md`; the penultimate theorem by `proofs/low-rank.md`, `proofs/clone-recursion.md`, `balanced/README.md`, `balanced/dense-cuts.md`, `rank-seven-conditional/README.md`. `inputs/ballot-kernels.md` and `inputs/cyclic-free-coextension.md` are not used by P2a/P2b; they feed `proofs/ordinary-flat.md` (P2e). I tested their displayed formulas numerically with my own code: ballot formula and compulsory-marker formula (1) in 679 cases each, and the cyclic-free convolution in 1358 cases, all generated from matroids on at most 7 elements, with 0 failures in 79 s. I did not referee them line by line; their reviewer should.

## Addendum (26 December 2026): unconditional strict cold closure

A fresh audit confirmed that `speyer_penultimate_nonnegative` has only the intended finite-matroid and `2 ≤ nominalDegree M` hypotheses, with `nominalDegree M = min(rank, corank)`. The apparently external top-coefficient input is discharged by `rankTop_nonneg` through `connectedExteriorSign_verified` and the actual Dilworth/chart development. The signed-flat, packed-connected, sender/receiver, and Boolean interfaces are likewise proved locally and do not remain as final-theorem premises.

Fifteen root-`Mathlib` utility imports were narrowed without changing any statement; explicit finset and matroid-minor imports fixed the resulting elaboration issues. The strict source-hashed 565-module cold replay then passed from an empty local olean directory with warnings as errors and `--error=hasSorry`. All 826 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound` (some computational reports use fewer), and the whole-closure scan found no `sorry`, `admit`, `native_decide`, or custom axioms. See `formalization/P2B-SCOPE.md` and `formalization/replays/check-speyer-p2b-cold.sh`.
